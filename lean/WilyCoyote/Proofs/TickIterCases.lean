import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxLengthExact
import WilyCoyote.Proofs.SplitResidualReduction
/-!
# Case structure of orbit ticks

Under the split residual every `tickIter` word is safe, so the exact length
classification of `VisitAuxLengthExact` applies at every tick, with the
dangerous `−1` case excluded. Each tick is therefore one of:

- deadcopy: the visit dies mid-word and copies the rest (length unchanged);
- alive through the word with danger fold `0` (length `+1`);
- alive with danger fold `1` (length `+4`);
- dies on the last cell (length `+2`).

In particular an extending tick is exactly a non-deadcopy tick, and every
extending tick either stays alive through the whole word or dies on its
final cell — the structural form of extension rarity behind the log bounds.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Four-case structure of a tick along the counter orbit. -/
theorem tickIter_tick_cases (hres : SplitDeadcopyResidual) (n : Nat) :
    (∃ p y x t, tickIter n = p ++ y :: x :: t ∧ AliveFrom 0 p ∧
      dangerStep (p.foldl dangerStep 0) y = 3 ∧
      (tickIter (n + 1)).length = (tickIter n).length) ∨
    (AliveFrom 0 (tickIter n) ∧ (tickIter n).foldl dangerStep 0 = 0 ∧
      (tickIter (n + 1)).length = (tickIter n).length + 1) ∨
    (AliveFrom 0 (tickIter n) ∧ (tickIter n).foldl dangerStep 0 = 1 ∧
      (tickIter (n + 1)).length = (tickIter n).length + 4) ∨
    (∃ p y, tickIter n = p ++ [y] ∧ AliveFrom 0 p ∧
      dangerStep (p.foldl dangerStep 0) y = 3 ∧
      (tickIter (n + 1)).length = (tickIter n).length + 2) := by
  have hsafe := tickIter_safe_of_split hres n
  obtain ⟨-, hnd, hne, -⟩ := hsafe
  have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
  unfold tickWord visitWord at h2
  have hclen : ∀ v : List Sym, (cStep v).length = v.length := by
    intro v
    cases v with
    | nil => rfl
    | cons b r =>
      cases r with
      | nil => rfl
      | cons c r' => rfl
  cases visitAux_length_cases 0 (tickIter n) hne with
  | inl h =>
    obtain ⟨halive, hfold, hlen⟩ := h
    right; left
    refine ⟨halive, hfold, ?_⟩
    rw [h2, hclen]
    exact hlen
  | inr hrest =>
    cases hrest with
    | inl h =>
      obtain ⟨halive, hfold, hlen⟩ := h
      right; right; left
      refine ⟨halive, hfold, ?_⟩
      rw [h2, hclen]
      exact hlen
    | inr hrest' =>
      cases hrest' with
      | inl h =>
        obtain ⟨-, hfold, -⟩ := h
        exact absurd hfold hnd
      | inr hrest'' =>
        cases hrest'' with
        | inl h =>
          obtain ⟨p, y, hw', halive, hdeath, hlen⟩ := h
          right; right; right
          refine ⟨p, y, hw', halive, hdeath, ?_⟩
          rw [h2, hclen]
          exact hlen
        | inr h =>
          obtain ⟨p, y, x, t, hw', halive, hdeath, hlen⟩ := h
          left
          refine ⟨p, y, x, t, hw', halive, hdeath, ?_⟩
          rw [h2, hclen]
          exact hlen

end WilyCoyote.Solved
