import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
/-!
# Fold-death criterion for deadcopy tick safety

Companion to `DeepResidualReduction`: in the residual deadcopy ticks of the
counter, the danger fold of the tick output does not merely avoid state 2 —
it dies (reaches state 3), permanently in the live-output part in all but a
 handful of observed cases. This file formalizes the criterion: once a fold
 over a prefix of the tick output reaches 3, the whole output folds to 3 and
is safe. Applied to the deadcopy decomposition, safety follows if the fold
 over the C-adjusted live outputs hits 3 at any prefix (a condition on the
alive prefix alone), or if the total fold over the copied region from there
ends at 3. The residual of `DeepResidualReduction` is thereby split into a
live-part condition and a copied-part condition.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The danger fold from state 3 stays at 3. -/
theorem foldl_three (u : List Sym) : u.foldl dangerStep 3 = 3 := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    simp only [List.foldl_cons]
    have hz : dangerStep 3 z = 3 := by cases z <;> rfl
    rw [hz]
    exact ih

/-- If a prefix fold ends at 3, the whole fold ends at 3. -/
theorem foldl_eq_three_of_prefix (a : Nat) (u v : List Sym)
    (hu : u.foldl dangerStep a = 3) :
    (u ++ v).foldl dangerStep a = 3 := by
  rw [List.foldl_append, hu, foldl_three]

/-- A word whose danger fold hits 3 on a prefix folds to 3, hence is safe. -/
theorem not_dangerous_of_fold_hits_three (w u v : List Sym) (hw : w = u ++ v)
    (hu : u.foldl dangerStep 0 = 3) :
    ¬ Dangerous w := by
  intro hdang
  unfold Dangerous dangerRun at hdang
  rw [hw, foldl_eq_three_of_prefix 0 u v hu] at hdang
  exact absurd hdang (by simp)

/-- Deadcopy safety by fold death in the live part: if the fold over the
C-adjusted live outputs (after the first two cells, which `cStep` rewrites)
hits 3 at some prefix, the tick is safe — whatever the copied region is. -/
theorem not_dangerous_tickWord_of_deadcopy_live_hits (p : List Sym) (y x : Sym)
    (t : List Sym) (o1 o2 : Sym) (O' pre post : List Sym)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hO : (scanMids 0 p).map flipSym = o1 :: o2 :: O')
    (hpre : O' = pre ++ post)
    (hhits : (pre.foldl dangerStep (dangerStep 1 (flipSym o2))) = 3) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  have hshape := visitAux_deadcopy_shape 0 p y x t hp hd
  have hvw : visitWord (p ++ y :: x :: t) =
      o1 :: o2 :: (O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t) := by
    unfold visitWord
    rw [hshape, hO]
    simp [List.append_assoc]
  unfold tickWord
  rw [hvw]
  show ¬ Dangerous (cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t)))
  simp only [cStep]
  apply not_dangerous_of_fold_hits_three _ (s1 :: flipSym o2 :: pre)
    (post ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t)
  · simp [hpre, List.append_assoc]
  · simp only [List.foldl_cons, List.foldl_cons]
    exact hhits

/-- Deadcopy safety by fold death in the copied region: if the fold over the
whole copied region, started from the state after the C-adjusted live outputs,
ends at 3, the tick is safe. -/
theorem not_dangerous_tickWord_of_deadcopy_copied_three (p : List Sym) (y x : Sym)
    (t : List Sym) (o1 o2 : Sym) (O' : List Sym)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hO : (scanMids 0 p).map flipSym = o1 :: o2 :: O')
    (hhits : ((O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t).foldl
      dangerStep (dangerStep 1 (flipSym o2))) = 3) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  have hshape := visitAux_deadcopy_shape 0 p y x t hp hd
  have hvw : visitWord (p ++ y :: x :: t) =
      o1 :: o2 :: (O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t) := by
    unfold visitWord
    rw [hshape, hO]
    simp [List.append_assoc]
  unfold tickWord
  rw [hvw]
  show ¬ Dangerous (cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t)))
  simp only [cStep]
  intro hdang
  unfold Dangerous dangerRun at hdang
  simp only [List.foldl_cons, List.foldl_cons] at hdang
  have h01 : dangerStep 0 s1 = 1 := rfl
  rw [h01, hhits] at hdang
  exact absurd hdang (by simp)

/-- Deadcopy safety by the total fold avoiding state 2: the exact
form of the copied-region criterion — the tick is dangerous iff the
total fold over the C-adjusted live outputs and the copied region
ends at 2. -/
theorem not_dangerous_tickWord_of_deadcopy_copied_ne_two (p : List Sym)
    (y x : Sym) (t : List Sym) (o1 o2 : Sym) (O' : List Sym)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hO : (scanMids 0 p).map flipSym = o1 :: o2 :: O')
    (hends : ((O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t).foldl
      dangerStep (dangerStep 1 (flipSym o2))) ≠ 2) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  have hshape := visitAux_deadcopy_shape 0 p y x t hp hd
  have hvw : visitWord (p ++ y :: x :: t) =
      o1 :: o2 :: (O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t) := by
    unfold visitWord
    rw [hshape, hO]
    simp [List.append_assoc]
  unfold tickWord
  rw [hvw]
  show ¬ Dangerous (cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t)))
  simp only [cStep]
  intro hdang
  unfold Dangerous dangerRun at hdang
  simp only [List.foldl_cons, List.foldl_cons] at hdang
  have h01 : dangerStep 0 s1 = 1 := rfl
  rw [h01] at hdang
  exact hends hdang

end WilyCoyote.Solved
