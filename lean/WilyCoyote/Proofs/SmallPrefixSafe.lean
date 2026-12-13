import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
import WilyCoyote.Proofs.AdCycle
import WilyCoyote.Proofs.PatternFreeDeadcopySafe
/-!
# The `|p| = 2`, `x = s1` pattern-free deadcopy case is word-level safe

For a deadcopy tick with alive prefix `p = [s1, s1]` (the only
pattern-free possibility at length 2 starting with `s1`), death at
`a = 2` with a zero-free cell forces `y = s2`. The live outputs are
`[s2, s1]`, so the C-adjusted live fold ends at `1`, and the copied
region begins `[flip (scanLast 2 s2), flip x] = [s1, flip x]`. When
`x = s1` the region begins `[s1, s2]`, whose fold from `1` is
`1 → 2 → 3`: it hits the absorbing state `3` at the second cell,
whatever the tail `t` is. Hence the tick is safe by
`not_dangerous_tickWord_of_deadcopy_copied_three`, at word level.

On the counter orbit, all 7,500 pattern-free `|p| = 2` deadcopy ticks
have region fold ending at `3`; the `x = s1` half is now word-level.
The `x = s2` half (region `[s1, s1] ++ t` from `1`) still needs the
orbit tail structure of `t`, and pattern-free `|p| = 4` deadcopy ticks
do not occur on the orbit at all in the first 30,000 ticks.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- `[s1, s1]` is alive from the start state. -/
theorem aliveFrom_one_one : AliveFrom 0 [s1, s1] := by
  intro u y t huv
  cases u with
  | nil =>
    cases y with
    | s0 => simp at huv
    | s1 => simp [dangerStep]
    | s2 => simp [dangerStep]
  | cons z u =>
    cases u with
    | nil =>
      cases z with
      | s0 => simp at huv
      | s1 =>
        cases y with
        | s0 => simp at huv
        | s1 => simp [dangerStep]
        | s2 => simp [dangerStep]
      | s2 =>
        cases y with
        | s0 => simp at huv
        | s1 => simp at huv
        | s2 => simp at huv
    | cons z' u =>
      have hlen := congrArg List.length huv
      simp at hlen

/-- Deadcopy safety at `|p| = 2` when the copied first cell is `x = s1`:
the region fold hits `3` immediately, for any tail. -/
theorem not_dangerous_of_deadcopy_one_one_x1 (y : Sym) (t : List Sym)
    (hw : ∀ z ∈ [s1, s1] ++ y :: s1 :: t, z ≠ s0)
    (hdeath : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) y = 3) :
    ¬ Dangerous (tickWord ([s1, s1] ++ y :: s1 :: t)) := by
  have hy : y ≠ s0 := hw y (by simp)
  have hy2 : y = s2 := by
    cases y with
    | s0 => exact absurd rfl hy
    | s1 =>
      exfalso
      simp [dangerStep] at hdeath
    | s2 => rfl
  subst hy2
  apply not_dangerous_tickWord_of_deadcopy_copied_three [s1, s1] s2 s1 t s2 s1 []
    aliveFrom_one_one hdeath
  · -- (scanMids 0 [s1, s1]).map flipSym = s2 :: s1 :: []
    simp [scanMids, dangerStep, scanMid, flipSym]
  · -- region fold hits 3: [s1, s2] ++ t from dangerStep 1 (flipSym s1) = 1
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
    have h2 : ([flipSym s2, flipSym s1] : List Sym).foldl dangerStep 1 = 3 := by
      simp [dangerStep, flipSym]
    rw [h2]
    exact foldl_three t

end WilyCoyote.Solved
