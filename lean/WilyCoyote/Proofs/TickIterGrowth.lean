import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.TickIterLength
import WilyCoyote.Proofs.TickIterCases
/-!
# Growth accounting along `tickIter`

The length of `tickIter n` is `3` plus the accumulated per-tick deltas, and
the only ticks that contribute are the extending ones (each `+1`, `+2`, or
`+4`). Hence the orbit length is trapped between the number of extending
ticks and four times that number: on the actual orbit there are very few
extending ticks (16 in the first 30,000), which is the empirical content of
extension rarity behind the logarithmic bounds WC-081/WC-082. Proving
rarity itself — that extending ticks are sparse — remains the open core,
shared with the split residual.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Accumulated length growth along the orbit (sum of tick deltas). -/
def tickGrowth : Nat → Nat
  | 0 => 0
  | n + 1 => tickGrowth n + ((tickIter (n + 1)).length - (tickIter n).length)

/-- Number of extending ticks among the first `n` ticks. -/
def tickExtCount : Nat → Nat
  | 0 => 0
  | n + 1 => tickExtCount n +
      (if (tickIter (n + 1)).length = (tickIter n).length then 0 else 1)

/-- Orbit length is `3` plus the accumulated growth. -/
theorem tickIter_length_eq (hres : SplitDeadcopyResidual) (n : Nat) :
    (tickIter n).length = 3 + tickGrowth n := by
  induction n with
  | zero => simp [tickIter, tickGrowth]
  | succ n ih =>
    have hle := (tickIter_length_step hres n).1
    have hsucc : tickGrowth (n + 1) =
        tickGrowth n + ((tickIter (n + 1)).length - (tickIter n).length) := rfl
    have hlen : (tickIter (n + 1)).length =
        (tickIter n).length + ((tickIter (n + 1)).length - (tickIter n).length) := by
      omega
    rw [hsucc]
    omega

/-- Every extending tick contributes at least 1 to the growth. -/
theorem tickExtCount_le_growth (hres : SplitDeadcopyResidual) (n : Nat) :
    tickExtCount n ≤ tickGrowth n := by
  induction n with
  | zero => simp [tickExtCount, tickGrowth]
  | succ n ih =>
    have hle := (tickIter_length_step hres n).1
    have hsuccG : tickGrowth (n + 1) =
        tickGrowth n + ((tickIter (n + 1)).length - (tickIter n).length) := rfl
    have hsuccE : tickExtCount (n + 1) = tickExtCount n +
        (if (tickIter (n + 1)).length = (tickIter n).length then 0 else 1) := rfl
    rw [hsuccG, hsuccE]
    by_cases heq : (tickIter (n + 1)).length = (tickIter n).length
    · rw [if_pos heq, heq]
      omega
    · rw [if_neg heq]
      have hdelta : 1 ≤ (tickIter (n + 1)).length - (tickIter n).length := by omega
      omega

/-- Every extending tick contributes at most 4 to the growth. -/
theorem growth_le_four_mul_extCount (hres : SplitDeadcopyResidual) (n : Nat) :
    tickGrowth n ≤ 4 * tickExtCount n := by
  induction n with
  | zero => simp [tickExtCount, tickGrowth]
  | succ n ih =>
    have hstep := tickIter_length_step hres n
    have hsuccG : tickGrowth (n + 1) =
        tickGrowth n + ((tickIter (n + 1)).length - (tickIter n).length) := rfl
    have hsuccE : tickExtCount (n + 1) = tickExtCount n +
        (if (tickIter (n + 1)).length = (tickIter n).length then 0 else 1) := rfl
    rw [hsuccG, hsuccE]
    by_cases heq : (tickIter (n + 1)).length = (tickIter n).length
    · rw [if_pos heq]
      have hdelta : (tickIter (n + 1)).length - (tickIter n).length = 0 := by omega
      omega
    · rw [if_neg heq]
      have hdelta : (tickIter (n + 1)).length - (tickIter n).length ≤ 4 := by
        omega
      omega

/-- If every tick up to `n` preserves length, the orbit word still has
length `3`: all growth comes from extending ticks. -/
theorem tickIter_length_eq_three_of_constant (n : Nat)
    (hconst : ∀ k, k < n → (tickIter (k + 1)).length = (tickIter k).length) :
    (tickIter n).length = 3 := by
  induction n with
  | zero => simp [tickIter]
  | succ n ih =>
    have hsteps : ∀ k, k < n → (tickIter (k + 1)).length = (tickIter k).length := by
      intro k hk
      exact hconst k (by omega)
    have hlast := hconst n (by omega)
    rw [ih hsteps] at hlast
    exact hlast

/-- An extending tick makes the accumulated growth positive. -/
theorem tickGrowth_pos_of_extends (n : Nat)
    (hext : (tickIter (n + 1)).length ≠ (tickIter n).length)
    (hle : (tickIter n).length ≤ (tickIter (n + 1)).length) :
    0 < tickGrowth (n + 1) := by
  have hsuccG : tickGrowth (n + 1) =
      tickGrowth n + ((tickIter (n + 1)).length - (tickIter n).length) := rfl
  rw [hsuccG]
  have hdelta : 0 < (tickIter (n + 1)).length - (tickIter n).length := by omega
  omega

end WilyCoyote.Solved
