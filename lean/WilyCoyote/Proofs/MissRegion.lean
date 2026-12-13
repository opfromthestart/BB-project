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
import WilyCoyote.Proofs.EarlyPatternSafe
import WilyCoyote.Proofs.AdjCycle
import WilyCoyote.Proofs.AdjMissFp3
/-!
# Miss configurations reduce to explicit region folds

Combining the joint-state characterisations of the early adjusted
misses with the copied-region criterion:

- index-1 pattern (`p` starts `[s1, s2]`), adjusted fold missing `3`
  through the tail: the adjusted end state is `0`, so safety follows
  if the copied region `[s1, flip x] ++ t` folds from `0` to `3`;
- index-3 pattern (`p` starts `[s1, s1]`, tail length ≥ 2), adjusted
  fold missing `3`: the adjusted end state is `2`, so safety follows
  if the region folds from `2` to `3`.

On the counter orbit the region fold hits `3` in all but a handful of
these ticks (the exceptions carry killing tails and are safe by the
tail criterion); what remains for the orbit is exactly these two
region-fold facts about `tickIter` suffixes.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The danger fold of an alive word stays ≤ 2. -/
theorem fold_le_two_of_alive (w : List Sym) (a : Nat)
    (ha : a ≤ 2) (halive : AliveFrom a w) :
    w.foldl dangerStep a ≤ 2 := by
  induction w generalizing a with
  | nil => exact ha
  | cons y w ih =>
    obtain ⟨hstep, halive'⟩ := aliveFrom_cons_inv a y w halive
    exact ih _ hstep halive'

/-- Extend an alive word by two cells. -/
theorem aliveFrom_extend2 (c0 c1 : Sym) (w : List Sym) (a : Nat)
    (h0 : dangerStep a c0 ≤ 2) (h1 : dangerStep (dangerStep a c0) c1 ≤ 2)
    (hw : AliveFrom (dangerStep (dangerStep a c0) c1) w) :
    AliveFrom a (c0 :: c1 :: w) := by
  intro u y t h
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact h0
  | cons z u =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact h1
    | cons z2 u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, hw'⟩ := h
      exact hw u y t hw'

/-- At a zero-free death the danger fold is `2` and the death cell is
`s2`. -/
theorem death_eq_two_s2 (p : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3) :
    p.foldl dangerStep 0 = 2 ∧ y = s2 := by
  have hle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by simp) halive
  have hy0 : y ≠ s0 := hz y (by simp)
  cases y with
  | s0 => exact absurd rfl hy0
  | s1 =>
    have h3 : dangerStep (p.foldl dangerStep 0) s1 ≤ 2 := by
      cases hfold : p.foldl dangerStep 0 with
      | zero => decide
      | succ n =>
        cases n with
        | zero => decide
        | succ n =>
          cases n with
          | zero => decide
          | succ n => omega
    omega
  | s2 =>
    cases hfold : p.foldl dangerStep 0 with
    | zero =>
      rw [hfold] at hdeath
      exact absurd hdeath (by decide)
    | succ n =>
      cases n with
      | zero =>
        rw [hfold] at hdeath
        exact absurd hdeath (by decide)
      | succ n =>
        cases n with
        | zero => exact ⟨by omega, rfl⟩
        | succ n => omega

/-- Index-1 adjusted miss: safety from the region fold from `0`. -/
theorem not_dangerous_of_fp1_miss_region (w : List Sym) (y x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s2 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3)
    (hreg : ((s1 :: flipSym x :: t).foldl dangerStep 0) ≠ 2) :
    ¬ Dangerous (tickWord ((s1 :: s2 :: w) ++ y :: x :: t)) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
  have halive0 : AliveFrom 0 (s1 :: s2 :: w) :=
    aliveFrom_extend2 s1 s2 w 0 (by decide) (by decide) halive
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 (s1 :: s2 :: w) y x t hz halive0 hdeath
  subst hy2
  have hscan_eq : scanLast ((s1 :: s2 :: w).foldl dangerStep 0) s2 = s2 := by
    rw [hfold2]
    rfl
  have hO : (scanMids 0 (s1 :: s2 :: w)).map flipSym =
      s2 :: s2 :: (scanMids 1 w).map flipSym := by
    have e : scanMids 0 (s1 :: s2 :: w) =
        scanMids 0 [s1, s2] ++ scanMids 1 w := by
      show scanMids 0 ([s1, s2] ++ w) = _
      rw [scanMids_append]
      rfl
    rw [e]
    simp [scanMids, dangerStep, scanMid, flipSym]
  have hne : w ≠ [] := by
    intro hw
    subst hw
    simp [dangerStep] at hfold2
  obtain ⟨hendA0, hendD0⟩ := adj_cycle_from_one_two w hz' halive hmiss hne
  have hfoldw : w.foldl dangerStep 1 = 2 := hfold2
  have hpar : (w.length + 0) % 2 = 1 := by
    rw [hfoldw] at hendA0
    by_cases hpar : (w.length + 0) % 2 = 1
    · exact hpar
    · rw [if_neg hpar] at hendA0
      exact absurd hendA0 (by decide)
  have hend0 : ((scanMids 1 w).map flipSym).foldl dangerStep 2 = 0 := by
    rw [hendD0, if_pos hpar]
  apply not_dangerous_tickWord_of_deadcopy_copied_ne_two
    (s1 :: s2 :: w) s2 x t s2 s2 ((scanMids 1 w).map flipSym) halive0 hdeath hO
  rw [hscan_eq, List.append_assoc, List.foldl_append]
  have e2 : dangerStep 1 (flipSym s2) = 2 := rfl
  rw [e2, hend0]
  have e3 : [flipSym s2, flipSym x] ++ t = s1 :: flipSym x :: t := rfl
  rw [e3]
  exact hreg

/-- Index-3 adjusted miss: safety from the region fold from `2`. -/
theorem not_dangerous_of_fp3_miss_region (w : List Sym) (y x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s1 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 2 w)
    (hmiss : ∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 1) ≠ 3)
    (hlen : 2 ≤ w.length)
    (hdeath : dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3)
    (hreg : ((s1 :: flipSym x :: t).foldl dangerStep 2) ≠ 2) :
    ¬ Dangerous (tickWord ((s1 :: s1 :: w) ++ y :: x :: t)) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
  have halive0 : AliveFrom 0 (s1 :: s1 :: w) :=
    aliveFrom_extend2 s1 s1 w 0 (by decide) (by decide) halive
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 (s1 :: s1 :: w) y x t hz halive0 hdeath
  subst hy2
  have hscan_eq : scanLast ((s1 :: s1 :: w).foldl dangerStep 0) s2 = s2 := by
    rw [hfold2]
    rfl
  have hO : (scanMids 0 (s1 :: s1 :: w)).map flipSym =
      s2 :: s1 :: (scanMids 2 w).map flipSym := by
    have e : scanMids 0 (s1 :: s1 :: w) =
        scanMids 0 [s1, s1] ++ scanMids 2 w := by
      show scanMids 0 ([s1, s1] ++ w) = _
      rw [scanMids_append]
      rfl
    rw [e]
    simp [scanMids, dangerStep, scanMid, flipSym]
  obtain hends := adj_miss_fp3_end w hz' halive hmiss hlen
  have hfoldw : w.foldl dangerStep 2 = 2 := hfold2
  have hend2 : ((scanMids 2 w).map flipSym).foldl dangerStep 1 = 2 := by
    cases hends with
    | inl h => rw [hfoldw] at h; simp at h
    | inr h => exact h.2
  apply not_dangerous_tickWord_of_deadcopy_copied_ne_two
    (s1 :: s1 :: w) s2 x t s2 s1 ((scanMids 2 w).map flipSym) halive0 hdeath hO
  rw [hscan_eq, List.append_assoc, List.foldl_append]
  have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
  rw [e2, hend2]
  have e3 : [flipSym s2, flipSym x] ++ t = s1 :: flipSym x :: t := rfl
  rw [e3]
  exact hreg

end WilyCoyote.Solved
