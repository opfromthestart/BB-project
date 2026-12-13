import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
import WilyCoyote.Proofs.AdCycle
import WilyCoyote.Proofs.PatternFreeDeadcopySafe
import WilyCoyote.Proofs.SmallPrefixSafe
import WilyCoyote.Proofs.SmallPrefixSafe2
/-!
# Assembly: pattern-free deadcopy discharge

Bundles the word-level pattern-free deadcopy cases proved in the
preceding files into a single discharge lemma:

- `|p| ≥ 6`: the forced alternation makes the C-adjusted live fold hit
  `3` inside the live part (`PatternFreeDeadcopySafe`);
- `p = [s1, s1]` and `x = s1`: the copied region fold hits `3` at its
  second cell (`SmallPrefixSafe`);
- `p = [s1, s1]`, `x = s2`, `t = [s2, s2] ++ t'`: the region fold hits
  `3` at its fourth cell (`SmallPrefixSafe2`).

What remains of the pattern-free branch of the split residual is the
case `p = [s1, s1]`, `x = s2`, `t = s2 :: s1 :: ·`, whose region fold
ends at `3` on the counter orbit (over 100,000 ticks, including the two
non-straddle exceptions where it ends at `1`) — a suffix-fold property
of counter words — and the vacuity of pattern-free `|p| = 4` deadcopy
ticks on the orbit (none in 200,000 ticks).

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Pattern-free deadcopy discharge, assembled. -/
theorem not_dangerous_of_deadcopy_pattern_free (p : List Sym) (y x : Sym)
    (t : List Sym)
    (hw : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3)
    (hd : (adRun 0 0 p).2 ≠ 3)
    (hstart : ∃ r, p = s1 :: s1 :: r)
    (hcase : 6 ≤ p.length ∨
      (p = [s1, s1] ∧ (x = s1 ∨ (x = s2 ∧ ∃ t', t = s2 :: s2 :: t')))) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  cases hcase with
  | inl hlen =>
    exact not_dangerous_of_deadcopy_pattern_free_ge6 p y x t hw halive
      hdeath hd hlen hstart
  | inr hsmall =>
    obtain ⟨hp2, hx⟩ := hsmall
    subst hp2
    have hdeath2 : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) y = 3 :=
      hdeath
    cases hx with
    | inl hx1 =>
      subst hx1
      exact not_dangerous_of_deadcopy_one_one_x1 y t hw hdeath2
    | inr hx2 =>
      obtain ⟨hx2eq, t', ht'⟩ := hx2
      subst hx2eq
      subst ht'
      have hy : y ≠ s0 := hw y (by simp)
      have hy2 : y = s2 := by
        cases y with
        | s0 => exact absurd rfl hy
        | s1 =>
          exfalso
          simp [dangerStep] at hdeath2
        | s2 => rfl
      subst hy2
      have hword : ([s1, s1] : List Sym) ++ s2 :: s2 :: s2 :: s2 :: t' =
          [s1, s1] ++ s2 :: s2 :: (s2 :: s2 :: t') := rfl
      rw [hword]
      exact not_dangerous_of_deadcopy_one_one_x2_t22 t'

end WilyCoyote.Solved
