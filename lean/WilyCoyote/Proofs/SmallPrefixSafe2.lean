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
/-!
# The `|p| = 2`, `x = s2`, `t` starting `[s2, s2]` subcase

Companion to `SmallPrefixSafe` (`x = s1` case). For a deadcopy tick with
alive prefix `p = [s1, s1]`, death `y = s2`, and `x = s2`, the copied
region is `[s1, s1] ++ t` folded from the adjusted state `1`. If `t`
begins with `[s2, s2]`, the fold runs `1 → 2 → 0 → 2 → 3`, hitting the
absorbing state at the fourth region cell, whatever follows. Hence the
tick is safe by `not_dangerous_tickWord_of_deadcopy_copied_three`, at
word level.

Over the first 200,000 counter ticks, the `|p| = 2`, `x = s2`
pattern-free deadcopy ticks always have `t` starting with `s2`, and half
of them start with `[s2, s2]`; those are now closed word-level together
with the `x = s1` half of `SmallPrefixSafe`. The remaining
`t = s2 :: s1 :: ·` subcases need the fold property of counter-word
suffixes. Also over 200,000 ticks, pattern-free deadcopy ticks with
`|p| = 4` never occur.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Deadcopy safety at `|p| = 2`, `x = s2`, `t` beginning `[s2, s2]`: the
region fold hits `3` at its fourth cell, for any tail. -/
theorem not_dangerous_of_deadcopy_one_one_x2_t22 (t' : List Sym) :
    ¬ Dangerous (tickWord ([s1, s1] ++ s2 :: s2 :: s2 :: s2 :: t')) := by
  have hdeath : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by
    simp [dangerStep]
  apply not_dangerous_tickWord_of_deadcopy_copied_three [s1, s1] s2 s2
    (s2 :: s2 :: t') s2 s1 [] aliveFrom_one_one hdeath
  · -- (scanMids 0 [s1, s1]).map flipSym = s2 :: s1 :: []
    simp [scanMids, dangerStep, scanMid, flipSym]
  · -- region fold hits 3: [s1, s1, s2, s2] ++ t' from 1
    have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := by
      simp [dangerStep]
    rw [hfold]
    have hscan : scanLast 2 s2 = s2 := by
      simp [scanLast, scanMid]
    rw [hscan]
    simp only [List.nil_append, List.foldl_append]
    have h1 : dangerStep 1 (flipSym s1) = 1 := by
      simp [dangerStep, flipSym]
    rw [h1]
    have h2 : ([flipSym s2, flipSym s2] : List Sym).foldl dangerStep 1 = 0 := by
      simp [dangerStep, flipSym]
    rw [h2]
    simp only [List.foldl_cons, List.foldl_cons]
    have h3 : dangerStep (dangerStep 0 s2) s2 = 3 := by
      simp [dangerStep]
    rw [h3]
    exact foldl_three t'

end WilyCoyote.Solved
