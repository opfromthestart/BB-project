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
/-!
# The index-3 adjusted-miss trap

For a first death pattern at cell index 3, the alive prefix starts
`[s1, s1, s1, s1]`-ish and the C-adjusted fold is at state `1` after
the first two cells, with danger state `2`. While the adjusted fold
avoids `3`, the joint state `(a, d_adj)` stays in
`{(2, 1), (0, 1), (1, 1), (2, 2)}`, and after two steps it is trapped
in `{(1, 1), (2, 2)}` — the adjusted end state equals the danger
fold. In particular a pattern-index-3 adjusted-miss deadcopy prefix
with at least four cells has adjusted end state `2`, so its safety
comes from the copied region folded from state `2`, whose first cell
(`s1`, from the death at `(2, s2)`) moves the fold to `0`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Joint trap invariant for the index-3 adjusted fold: at length
≥ 2 the end state is `(1, 1)` or `(2, 2)`. -/
theorem adj_miss_fp3_aux (w : List Sym) (a da : Nat)
    (hstate : (a = 2 ∧ da = 1) ∨ (a = 0 ∧ da = 1) ∨ (a = 1 ∧ da = 1) ∨
      (a = 2 ∧ da = 2))
    (hz : ∀ z ∈ w, z ≠ s0)
    (halive : AliveFrom a w)
    (hmiss : ∀ pre post, (scanMids a w).map flipSym = pre ++ post →
      (pre.foldl dangerStep da) ≠ 3)
    (hlen : 2 ≤ w.length) :
    (w.foldl dangerStep a = 1 ∧
      ((scanMids a w).map flipSym).foldl dangerStep da = 1) ∨
    (w.foldl dangerStep a = 2 ∧
      ((scanMids a w).map flipSym).foldl dangerStep da = 2) := by
  induction w generalizing a da with
  | nil => simp at hlen
  | cons y w ih =>
    have hy0 : y ≠ s0 := hz y (by simp)
    have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
    obtain ⟨hstep, halive'⟩ := aliveFrom_cons_inv a y w halive
    have hscan : (scanMids a (y :: w)).map flipSym =
        flipSym (scanMid a y) :: (scanMids (dangerStep a y) w).map flipSym := rfl
    have hhead : dangerStep da (flipSym (scanMid a y)) ≠ 3 := by
      have h1 := hmiss [flipSym (scanMid a y)]
        ((scanMids (dangerStep a y) w).map flipSym) (by rw [hscan]; simp)
      simpa using h1
    have hmiss' : ∀ pre post, (scanMids (dangerStep a y) w).map flipSym = pre ++ post →
        (pre.foldl dangerStep (dangerStep da (flipSym (scanMid a y)))) ≠ 3 := by
      intro pre post hpre
      apply hmiss (flipSym (scanMid a y) :: pre) post
      rw [hscan, hpre]
      simp
    have hlenw : 1 ≤ w.length := by
      simp only [List.length_cons] at hlen
      omega
    -- five possible cycle steps (start state, head cell, next state)
    have steps :
        (a = 2 ∧ da = 1 ∧ y = s1 ∧ dangerStep a y = 0 ∧
          dangerStep da (flipSym (scanMid a y)) = 1) ∨
        (a = 0 ∧ da = 1 ∧ y = s1 ∧ dangerStep a y = 1 ∧
          dangerStep da (flipSym (scanMid a y)) = 1) ∨
        (a = 0 ∧ da = 1 ∧ y = s2 ∧ dangerStep a y = 2 ∧
          dangerStep da (flipSym (scanMid a y)) = 2) ∨
        (a = 1 ∧ da = 1 ∧ y = s1 ∧ dangerStep a y = 2 ∧
          dangerStep da (flipSym (scanMid a y)) = 2) ∨
        (a = 1 ∧ da = 1 ∧ y = s2 ∧ dangerStep a y = 1 ∧
          dangerStep da (flipSym (scanMid a y)) = 1) := by
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 =>
        cases hstate with
        | inl hst =>
          obtain ⟨rfl, rfl⟩ := hst
          exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
        | inr hst =>
          cases hst with
          | inl hst =>
            obtain ⟨rfl, rfl⟩ := hst
            exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
          | inr hst =>
            cases hst with
            | inl hst =>
              obtain ⟨rfl, rfl⟩ := hst
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
            | inr hst =>
              obtain ⟨rfl, rfl⟩ := hst
              simp [dangerStep, scanMid, flipSym] at hhead
      | s2 =>
        cases hstate with
        | inl hst =>
          obtain ⟨rfl, rfl⟩ := hst
          simp [dangerStep] at hstep
        | inr hst =>
          cases hst with
          | inl hst =>
            obtain ⟨rfl, rfl⟩ := hst
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
          | inr hst =>
            cases hst with
            | inl hst =>
              obtain ⟨rfl, rfl⟩ := hst
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))
            | inr hst =>
              obtain ⟨rfl, rfl⟩ := hst
              simp [dangerStep] at hstep
    by_cases hw2 : 2 ≤ w.length
    · -- long tail: IH at the next state, per branch
      cases steps with
      | inl hs =>
        obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
        have hih := ih 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hz' halive' hmiss' hw2
        have hfa : (s1 :: w).foldl dangerStep 2 = w.foldl dangerStep 0 := rfl
        have hfd : ((scanMids 2 (s1 :: w)).map flipSym).foldl dangerStep 1 =
            ((scanMids 0 w).map flipSym).foldl dangerStep 1 := by
          rw [hscan]
          simp only [List.foldl_cons]
          rw [show dangerStep 2 s1 = 0 from rfl,
            show dangerStep 1 (flipSym (scanMid 2 s1)) = 1 from rfl]
        rw [hfa, hfd]
        exact hih
      | inr hs =>
        cases hs with
        | inl hs =>
          obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
          have hih := ih 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hz' halive' hmiss' hw2
          have hfa : (s1 :: w).foldl dangerStep 0 = w.foldl dangerStep 1 := rfl
          have hfd : ((scanMids 0 (s1 :: w)).map flipSym).foldl dangerStep 1 =
              ((scanMids 1 w).map flipSym).foldl dangerStep 1 := by
            rw [hscan]
            simp only [List.foldl_cons]
            rw [show dangerStep 0 s1 = 1 from rfl,
              show dangerStep 1 (flipSym (scanMid 0 s1)) = 1 from rfl]
          rw [hfa, hfd]
          exact hih
        | inr hs =>
          cases hs with
          | inl hs =>
            obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
            have hih := ih 2 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hz' halive' hmiss' hw2
            have hfa : (s2 :: w).foldl dangerStep 0 = w.foldl dangerStep 2 := rfl
            have hfd : ((scanMids 0 (s2 :: w)).map flipSym).foldl dangerStep 1 =
                ((scanMids 2 w).map flipSym).foldl dangerStep 2 := by
              rw [hscan]
              simp only [List.foldl_cons]
              rw [show dangerStep 0 s2 = 2 from rfl,
                show dangerStep 1 (flipSym (scanMid 0 s2)) = 2 from rfl]
            rw [hfa, hfd]
            exact hih
          | inr hs =>
            cases hs with
            | inl hs =>
              obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
              have hih := ih 2 2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hz' halive' hmiss' hw2
              have hfa : (s1 :: w).foldl dangerStep 1 = w.foldl dangerStep 2 := rfl
              have hfd : ((scanMids 1 (s1 :: w)).map flipSym).foldl dangerStep 1 =
                  ((scanMids 2 w).map flipSym).foldl dangerStep 2 := by
                rw [hscan]
                simp only [List.foldl_cons]
                rw [show dangerStep 1 s1 = 2 from rfl,
                  show dangerStep 1 (flipSym (scanMid 1 s1)) = 2 from rfl]
              rw [hfa, hfd]
              exact hih
            | inr hs =>
              obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
              have hih := ih 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hz' halive' hmiss' hw2
              have hfa : (s2 :: w).foldl dangerStep 1 = w.foldl dangerStep 1 := rfl
              have hfd : ((scanMids 1 (s2 :: w)).map flipSym).foldl dangerStep 1 =
                  ((scanMids 1 w).map flipSym).foldl dangerStep 1 := by
                rw [hscan]
                simp only [List.foldl_cons]
                rw [show dangerStep 1 s2 = 1 from rfl,
                  show dangerStep 1 (flipSym (scanMid 1 s2)) = 1 from rfl]
              rw [hfa, hfd]
              exact hih
    · -- |w| = 1: direct computation per branch
      have hw1 : w.length = 1 := by omega
      obtain ⟨z, rfl⟩ : ∃ z, w = [z] := by
        cases w with
        | nil => simp at hw1
        | cons z w =>
          cases w with
          | nil => exact ⟨z, rfl⟩
          | cons z2 w => simp at hw1
      have hz2 : z ≠ s0 := hz' z (by simp)
      cases steps with
      | inl hs =>
        obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
        cases z with
        | s0 => exact absurd rfl hz2
        | s1 =>
          exact Or.inl ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩
        | s2 =>
          exact Or.inr ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩
      | inr hs =>
        cases hs with
        | inl hs =>
          obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
          cases z with
          | s0 => exact absurd rfl hz2
          | s1 =>
            exact Or.inr ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩
          | s2 =>
            exact Or.inl ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩
        | inr hs =>
          cases hs with
          | inl hs =>
            obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
            cases z with
            | s0 => exact absurd rfl hz2
            | s1 =>
              have h3 := hmiss [s1, s2] [] (by
                simp [scanMids, dangerStep, scanMid, flipSym])
              simp [dangerStep] at h3
            | s2 =>
              have hle := (aliveFrom_cons_inv 2 s2 [] halive').1
              have htmp : dangerStep 2 s2 = 3 := rfl
              rw [htmp] at hle
              omega
          | inr hs =>
            cases hs with
            | inl hs =>
              obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
              cases z with
              | s0 => exact absurd rfl hz2
              | s1 =>
                have h3 := hmiss [s1, s2] [] (by
                  simp [scanMids, dangerStep, scanMid, flipSym])
                simp [dangerStep] at h3
              | s2 =>
                have hle := (aliveFrom_cons_inv 2 s2 [] halive').1
                have htmp : dangerStep 2 s2 = 3 := rfl
                rw [htmp] at hle
                omega
            | inr hs =>
              obtain ⟨rfl, rfl, rfl, ha', hd'⟩ := hs
              cases z with
              | s0 => exact absurd rfl hz2
              | s1 =>
                exact Or.inr ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩
              | s2 =>
                exact Or.inl ⟨rfl, by simp [scanMids, dangerStep, scanMid, flipSym]⟩

/-- Specialisation to the index-3 start `(2, 1)`: an adjusted-miss
tail of length ≥ 2 ends at `(1, 1)` or `(2, 2)`; in particular a
death-compatible end (danger fold `2`) has adjusted end `2`. -/
theorem adj_miss_fp3_end (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (halive : AliveFrom 2 w)
    (hmiss : ∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 1) ≠ 3)
    (hlen : 2 ≤ w.length) :
    (w.foldl dangerStep 2 = 1 ∧
      ((scanMids 2 w).map flipSym).foldl dangerStep 1 = 1) ∨
    (w.foldl dangerStep 2 = 2 ∧
      ((scanMids 2 w).map flipSym).foldl dangerStep 1 = 2) :=
  adj_miss_fp3_aux w 2 1 (Or.inl ⟨rfl, rfl⟩) hz halive hmiss hlen

end WilyCoyote.Solved
