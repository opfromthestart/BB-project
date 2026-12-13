import DLBAParity.Machine
/-!
# DLBA parity: the targets

The question (proposed by opfromthestart): can ONE deterministic linear bounded
automaton, with a fixed number of states and any tape length, tell from `n` written
in unary whether the busy beaver value `BB_DLBA(n, 2)` is odd, by halting exactly
then? Halting here is eventual halting (`Halts`), and every parity/computability
question starts at `n ≥ 1` because `BB_DLBA 0 2 = 0`. In `BB_DLBA n m` the work
tape length equals the state count `n`; this is a deliberate, unusual convention.

Every champion found so far has an odd value: 3, 19, 81, 267, 831, 2045, 5115, 13841
for n = 1 … 8 (the first three are reported exact, the others are lower bounds).

A proof of target `T` is `theorem DLBAParity.Solved.T : DLBAParity.Targets.T` in
`lean/DLBAParity/Proofs/T.lean`. It is accepted automatically if Lean checks it.
-/
namespace DLBAParity
namespace Targets

/-! ## The busy beaver exists -/

/-- Task DP-001. A halting run from the busy beaver start takes fewer steps than there
are configurations: `n` states × `n + 2` head cells × `2ⁿ` tapes. -/
def HaltBound : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat),
    HaltsAt M (bbStart n h) t → t < n * (n + 2) * 2 ^ n

/-- Task DP-002. The busy beaver value exists for every `n ≥ 1`. -/
def BBExists : Prop := ∀ n, 1 ≤ n → ∃ v, IsBB n v

/-- Task DP-003. Bridge: the step bound gives `BBExists` (some machine halts at once,
and the halting times are bounded, so there is a largest one). -/
def BBExistsFromBound : Prop := HaltBound → BBExists

/-! ## Exact values -/

/-- Task DP-004. BB_DLBA(1, 2) = 3. -/
def BB1 : Prop := IsBB 1 3

/-- Task DP-005. BB_DLBA(2, 2) = 19. -/
def BB2 : Prop := IsBB 2 19

/-- Task DP-006. BB_DLBA(3, 2) = 81 (reported by opfromthestart's search). -/
def BB3 : Prop := IsBB 3 81

/-- Task DP-007. BB_DLBA(4, 2) is odd (the best machine known runs 267 steps). -/
def BB4Odd : Prop := BBOdd 4

/-! ## Deciding by halting -/

/-- Task DP-008. A property that is eventually constant can be decided by halting (one
machine counts up to the threshold and handles the finitely many small cases). -/
def EventuallyDecides : Prop :=
  ∀ (f : Nat → Prop) (N : Nat) (b : Prop), 1 ≤ N →
    (∀ n, N ≤ n → (f n ↔ b)) → HaltDecides f

/-- Task DP-009. Deciding by halting is closed under negation: from a machine that
halts exactly when `f n`, build one that halts exactly when not. (It has to notice
when the first machine runs forever, in the same linear space; Sipser's method for
space-bounded machines is one route.) -/
def NegationClosed : Prop :=
  ∀ f : Nat → Prop, HaltDecides f → HaltDecides (fun n => ¬ f n)

/-! ## The parity -/

/-- Task DP-010. The strong conjecture behind the data: BB_DLBA(n, 2) is odd for
every `n ≥ 1`. -/
def AlwaysOdd : Prop := ∀ n, 1 ≤ n → BBOdd n

/-- Task DP-011. Weaker: the parity of BB_DLBA(n, 2) is eventually constant. -/
def EventuallyConstantParity : Prop :=
  ∃ (N : Nat) (b : Prop), 1 ≤ N ∧ ∀ n, N ≤ n → (BBOdd n ↔ b)

/-- Task DP-012. MAIN: one machine halts on unary `n` exactly when BB_DLBA(n, 2) is odd. -/
def ParityDecider : Prop := HaltDecides BBOdd

/-- Task DP-013. The even version: one machine halts exactly when BB_DLBA(n, 2) is even. -/
def EvenParityDecider : Prop := HaltDecides BBEven

/-- Task DP-014. Bridge: eventual constancy of the parity gives the main target. -/
def ParityFromEventual : Prop :=
  EventuallyDecides → EventuallyConstantParity → ParityDecider

/-- Task DP-015. Bridge: closure under negation turns the odd decider into the even one
(each `n ≥ 1` has exactly one busy beaver value, so even means not odd). -/
def EvenFromOdd : Prop :=
  NegationClosed → BBExists → ParityDecider → EvenParityDecider

end Targets
end DLBAParity
