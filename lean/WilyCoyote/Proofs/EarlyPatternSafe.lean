import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.DeepResidualReduction
import WilyCoyote.Proofs.SplitResidualReduction
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
import WilyCoyote.Proofs.AdCycle
import WilyCoyote.Proofs.AdjustedHitFive
/-!
# Early patterns: the `[s1, s2, s2]` prefix is safe at the live fold

For a first death pattern at cell index 1 (`p` starts `[s1, s2]`), the
live outputs begin `[s2, s2, …]` and the C-adjusted fold is at state
`2` after two cells. If the next cell is `s2`, its output is `s2` and
the adjusted fold hits `3` immediately — the tick is safe by the
live-part criterion, with no condition on the rest of the word.

This is the word-level part of the index-1 pattern case; the remaining
word-level subcase is the forced alternation `[s1, s2, s1, s2, …]`,
where the adjusted fold follows `(a, d_adj) = (1,2) → (2,0) → (0,2) →
(2,0) → …` and safety comes from the copied region instead.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- A deadcopy tick whose alive prefix starts `[s1, s2, s2]` is safe:
the adjusted live fold hits `3` at the third live output. -/
theorem not_dangerous_of_deadcopy_one_two_two (rest : List Sym) (y x : Sym)
    (t : List Sym)
    (halive : AliveFrom 0 ([s1, s2, s2] ++ rest))
    (hdeath : dangerStep (([s1, s2, s2] ++ rest).foldl dangerStep 0) y = 3) :
    ¬ Dangerous (tickWord (([s1, s2, s2] ++ rest) ++ y :: x :: t)) := by
  have hO : (scanMids 0 ([s1, s2, s2] ++ rest)).map flipSym =
      s2 :: s2 :: (s2 :: (scanMids 1 rest).map flipSym) := by
    rw [scanMids_append]
    simp [scanMids, dangerStep, scanMid, flipSym]
  exact not_dangerous_tickWord_of_deadcopy_live_hits
    ([s1, s2, s2] ++ rest) y x t s2 s2
    (s2 :: (scanMids 1 rest).map flipSym) [s2] ((scanMids 1 rest).map flipSym)
    halive hdeath hO rfl (by decide)

end WilyCoyote.Solved
