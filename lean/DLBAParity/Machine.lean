/-!
# DLBA parity: the machine model

Deterministic linear bounded automata (DLBAs) with two work symbols, in core Lean.

* The tape is a row of work cells between two permanent end markers. Cell 0 is the
  left end marker, cells `1 … k` are the work cells, cell `k + 1` is the right end
  marker. The head never leaves the cells `0 … k + 1`.
* Reading an end marker, a machine must write the same end marker back; reading a
  work cell, it must write a work symbol. Moving off the tape, writing the wrong
  kind of symbol, or an undefined entry all mean the machine has no next step: it
  halts.
* `BB` in this project: the busy beaver of n-state machines started in state 0 on
  `n` blank work cells. In `BB_DLBA n m` the tape length equals the state count `n`
  by convention; this is deliberate but unusual, so it is stated explicitly here.
* "Halts" below means eventual halting: some number of steps reaches a configuration
  with no next step. Being stuck at the current step alone is not enough.

Proposed by opfromthestart (pull request #24); ported to core Lean so the whole
repository builds with one toolchain and no Mathlib.
-/
namespace DLBAParity

/-- What a cell can hold: the left end marker, a work symbol (0 = blank), or the
right end marker. -/
inductive Cell
  | lend
  | work (a : Fin 2)
  | rend
  deriving DecidableEq, Repr

/-- Head moves: left or right (no staying put). -/
inductive Dir
  | L
  | R
  deriving DecidableEq, Repr

/-- A machine with `q` states. `none` is an undefined entry (the machine halts). -/
structure Machine (q : Nat) where
  δ : Fin q → Cell → Option (Fin q × Cell × Dir)

/-- A configuration: state, head cell (0 = left end marker), and the work cells. -/
structure Config (q : Nat) where
  state : Fin q
  head : Nat
  tape : List (Fin 2)
  deriving DecidableEq, Repr

/-- The cell under the head. -/
def read {q : Nat} (c : Config q) : Cell :=
  if c.head = 0 then .lend
  else match c.tape[c.head - 1]? with
    | some a => .work a
    | none => .rend

/-- One step, or `none` if the machine has no next step (it halts). -/
def step {q : Nat} (M : Machine q) (c : Config q) : Option (Config q) :=
  match M.δ c.state (read c) with
  | none => none
  | some (q', s, d) =>
    let tape? : Option (List (Fin 2)) :=
      match read c, s with
      | .lend, .lend => some c.tape
      | .rend, .rend => some c.tape
      | .work _, .work b => some (c.tape.set (c.head - 1) b)
      | _, _ => none
    match tape?, d with
    | none, _ => none
    | some t, .L => if c.head = 0 then none else some ⟨q', c.head - 1, t⟩
    | some t, .R => if c.head ≤ c.tape.length then some ⟨q', c.head + 1, t⟩ else none

/-- `t` steps, or `none` if the machine halted before taking them all. -/
def run {q : Nat} (M : Machine q) : Nat → Config q → Option (Config q)
  | 0, c => some c
  | t + 1, c => (step M c).bind (run M t)

/-- The machine halts after exactly `t` steps: it takes `t` steps and then has no
next step. -/
def HaltsAt {q : Nat} (M : Machine q) (c : Config q) (t : Nat) : Prop :=
  ∃ c', run M t c = some c' ∧ step M c' = none

/-- The machine eventually halts. -/
def Halts {q : Nat} (M : Machine q) (c : Config q) : Prop := ∃ t, HaltsAt M c t

/-- The start for the busy beaver: state 0, head on the first of `n` blank cells. -/
def bbStart (n : Nat) (h : 0 < n) : Config n := ⟨⟨0, h⟩, 1, List.replicate n 0⟩

/-- `v` is the busy beaver value for `n` states (`n ≥ 1`): some `n`-state machine
halts after exactly `v` steps from `bbStart`, and none halts later. -/
def IsBB (n v : Nat) : Prop :=
  ∃ h : 0 < n, (∃ M : Machine n, HaltsAt M (bbStart n h) v) ∧
    ∀ (M : Machine n) (t : Nat), HaltsAt M (bbStart n h) t → t ≤ v

/-- The busy beaver value for `n` states is odd. -/
def BBOdd (n : Nat) : Prop := ∃ v, IsBB n v ∧ v % 2 = 1

/-- The busy beaver value for `n` states is even. -/
def BBEven (n : Nat) : Prop := ∃ v, IsBB n v ∧ v % 2 = 0

/-- Unary input: `n` ones and two blanks, head on the first cell, state 0. -/
def unaryInput (q : Nat) (h : 0 < q) (n : Nat) : Config q :=
  ⟨⟨0, h⟩, 1, List.replicate n 1 ++ [0, 0]⟩

/-- A property of positive numbers is DLBA-decidable by halting: ONE machine (a fixed
number of states, any tape length) halts on the unary input `n` exactly when `f n`
holds, for every `n ≥ 1`. -/
def HaltDecides (f : Nat → Prop) : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q), ∀ n, 1 ≤ n → (Halts M (unaryInput q h n) ↔ f n)

end DLBAParity
