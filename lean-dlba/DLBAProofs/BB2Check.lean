import DLBAParity.Lemmas
/-!
Shared checker definitions for DP-005 `BB2` (see `BB2.lean`).

`collect M n c` walks `n` steps appending configs (shorter if the machine
halts). `ok2` is the finite predicate: starting from `bbStart 2`, the walk
of length 22 either halts within 19 steps (≤ 20 configs) or repeats a config.
Entries range over `{none} ∪ live` per cell kind (`optsLend`/`optsRend`/
`optsWork`); dead outcomes behave as `none` (see `BB2.lean`).
-/

namespace DLBAParity.Solved.BB2Check

open DLBAParity

/-- Machine from eight entries: state 0 (lend, work 0, work 1, rend), state 1. -/
def mkM8 (e00 e01 e02 e03 e10 e11 e12 e13 : Option (Fin 2 × Cell × Dir)) : Machine 2 :=
  ⟨fun s c => match s.val, c with
    | 0, .lend => e00 | 0, .work 0 => e01 | 0, .work 1 => e02 | 0, .rend => e03
    | 1, .lend => e10 | 1, .work 0 => e11 | 1, .work 1 => e12 | 1, .rend => e13
    | _, _ => none⟩

/-- Walk up to `n` steps from `c`, collecting configs (stops early on halt). -/
def collect {q : Nat} (M : Machine q) : Nat → Config q → List (Config q)
  | 0, c => [c]
  | n + 1, c => match step M c with
    | none => [c]
    | some c' => c :: collect M n c'

/-- Whether a list of configs has a repeat. -/
def hasRepeat : List (Config 2) → Bool
  | [] => false
  | c :: rest => rest.any (fun d => d == c) || hasRepeat rest

/-- Finite check: from `bbStart 2`, halt within 19 steps or repeat within 22. -/
def ok2 (e00 e01 e02 e03 e10 e11 e12 e13 : Option (Fin 2 × Cell × Dir)) : Bool :=
  let M := mkM8 e00 e01 e02 e03 e10 e11 e12 e13
  let cs := collect M 22 (bbStart 2 (by decide))
  cs.length ≤ 20 || hasRepeat cs

/-- Options for a lend entry: undefined, or write lend and move right. -/
def optsLend : List (Option (Fin 2 × Cell × Dir)) :=
  none :: (List.finRange 2).map (fun q' => some (q', .lend, .R))

/-- Options for a rend entry: undefined, or write rend and move left. -/
def optsRend : List (Option (Fin 2 × Cell × Dir)) :=
  none :: (List.finRange 2).map (fun q' => some (q', .rend, .L))

/-- Options for a work entry: undefined, or any state/write/move work outcome. -/
def optsWork : List (Option (Fin 2 × Cell × Dir)) :=
  none :: (List.finRange 2).flatMap (fun q' => [.work 0, .work 1].flatMap (fun w =>
    [.L, .R].map (fun d => some (q', w, d))))

end DLBAParity.Solved.BB2Check
