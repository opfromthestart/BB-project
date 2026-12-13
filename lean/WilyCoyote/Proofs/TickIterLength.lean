import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxLengthExact
import WilyCoyote.Proofs.SplitResidualReduction
/-!
# Length bookkeeping along `tickIter`

From the split residual, every `tickIter` word is safe (round 7), so the
exact length classification applies at each step: the length is
non-decreasing, grows by at most 4 per tick, and is unchanged exactly for
deadcopy ticks. These are the bookkeeping facts any proof of the
logarithmic right-end bounds (WC-081/WC-082) will manipulate — the remaining
content there is extension rarity: most ticks are deadcopy.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Length step along the counter orbit: at most `+4`, never decreasing. -/
theorem tickIter_length_step (hres : SplitDeadcopyResidual) (n : Nat) :
    (tickIter n).length ≤ (tickIter (n + 1)).length ∧
      (tickIter (n + 1)).length ≤ (tickIter n).length + 4 := by
  have hsafe := tickIter_safe_of_split hres n
  obtain ⟨-, hnd, hne, -⟩ := hsafe
  have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
  rw [h2]
  cases tickWord_length_cases (tickIter n) hne hnd with
  | inl h => omega
  | inr hrest =>
    cases hrest with
    | inl h => omega
    | inr hrest' =>
      cases hrest' with
      | inl h => omega
      | inr h => omega

/-- Length is monotone along the orbit. -/
theorem tickIter_length_mono (hres : SplitDeadcopyResidual) {a b : Nat}
    (hab : a ≤ b) : (tickIter a).length ≤ (tickIter b).length := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (tickIter_length_step hres _).1

/-- Linear upper bound on orbit length. -/
theorem tickIter_length_le (hres : SplitDeadcopyResidual) (n : Nat) :
    (tickIter n).length ≤ 3 + 4 * n := by
  induction n with
  | zero => simp [tickIter]
  | succ n ih =>
    have hstep := (tickIter_length_step hres n).2
    omega

/-- A deadcopy visit preserves length. -/
theorem visitAux_deadcopy_length (p : List Sym) (y x : Sym) (t : List Sym)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3) :
    (visitAux 0 (p ++ y :: x :: t)).length = (p ++ y :: x :: t).length := by
  have hshape := visitAux_deadcopy_shape 0 p y x t halive hdeath
  rw [hshape]
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  rw [scanMids_length]
  omega

/-- `cStep` preserves length. -/
theorem cStep_length (v : List Sym) : (cStep v).length = v.length := by
  cases v with
  | nil => rfl
  | cons b r =>
    cases r with
    | nil => rfl
    | cons c r' => rfl

/-- Along the orbit, the length is unchanged at a tick iff that tick is a
deadcopy tick. -/
theorem tickIter_length_eq_iff (hres : SplitDeadcopyResidual) (n : Nat) :
    (tickIter (n + 1)).length = (tickIter n).length ↔
      ∃ p y x t, tickIter n = p ++ y :: x :: t ∧ AliveFrom 0 p ∧
        dangerStep (p.foldl dangerStep 0) y = 3 := by
  have hsafe := tickIter_safe_of_split hres n
  obtain ⟨-, hnd, hne, -⟩ := hsafe
  have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
  have hvlen_of : (∃ p y x t, tickIter n = p ++ y :: x :: t ∧ AliveFrom 0 p ∧
        dangerStep (p.foldl dangerStep 0) y = 3) →
      (tickWord (tickIter n)).length = (tickIter n).length := by
    intro hex
    obtain ⟨p, y, x, t, hw', halive, hdeath⟩ := hex
    have hclen : (tickWord (tickIter n)).length =
        (visitAux 0 (tickIter n)).length := by
      unfold tickWord visitWord
      exact cStep_length _
    rw [hclen, hw']
    exact visitAux_deadcopy_length p y x t halive hdeath
  constructor
  · intro heq
    rw [h2] at heq
    cases tickWord_length_cases (tickIter n) hne hnd with
    | inl h => omega
    | inr hrest =>
      cases hrest with
      | inl h => omega
      | inr hrest' =>
        cases hrest' with
        | inl h => omega
        | inr h =>
          obtain ⟨-, p, y, x, t, hw', halive, hdeath⟩ := h
          exact ⟨p, y, x, t, hw', halive, hdeath⟩
  · intro hex
    rw [h2]
    exact hvlen_of hex

end WilyCoyote.Solved
