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
/-!
# The index-1 adjusted-miss cycle

For a first death pattern at cell index 1 (alive prefix starting
`[s1, s2]`), the C-adjusted fold is at state `2` after two cells,
with danger state `1`. While the adjusted fold avoids `3`, the joint
state `(a, d_adj)` is trapped in the cycle
`(1, 2) → (2, 0) → (0, 2) → (2, 0) → …`: any deviation (`s2` at
`(1, ·)`, `s1` at `(0, 2)`) drives the adjusted fold to `3`
immediately. In particular a pattern-index-1 adjusted-miss deadcopy
prefix has odd length, danger fold `2` and adjusted end state `0` —
the configuration of the orbit's remaining index-1 pattern ticks,
whose safety comes from the copied region folded from state `0`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Cycle invariant for the joint (danger, adjusted-fold) state.
The offset `c` records the phase: end state is `(2, 0)` exactly when
`(length + c)` is odd. -/
theorem adj_cycle_aux (w : List Sym) (a da c : Nat)
    (hstate : (a = 1 ∧ da = 2 ∧ c = 0) ∨ (a = 2 ∧ da = 0 ∧ c = 1) ∨
      (a = 0 ∧ da = 2 ∧ c = 0))
    (hz : ∀ z ∈ w, z ≠ s0)
    (halive : AliveFrom a w)
    (hmiss : ∀ pre post, (scanMids a w).map flipSym = pre ++ post →
      (pre.foldl dangerStep da) ≠ 3) :
    w ≠ [] →
      w.foldl dangerStep a = (if (w.length + c) % 2 = 1 then 2 else 0) ∧
      ((scanMids a w).map flipSym).foldl dangerStep da =
        (if (w.length + c) % 2 = 1 then 0 else 2) := by
  induction w generalizing a da c with
  | nil =>
    intro hne
    exact absurd rfl hne
  | cons y w ih =>
    intro _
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
    -- the three possible cycle steps; each instantiates the IH
    have steps :
        (a = 1 ∧ da = 2 ∧ c = 0 ∧ y = s1 ∧ dangerStep a y = 2 ∧
          dangerStep da (flipSym (scanMid a y)) = 0 ∧
          ((2 : Nat) = 2 ∧ (0 : Nat) = 0 ∧ (1 : Nat) = c + 1)) ∨
        (a = 2 ∧ da = 0 ∧ c = 1 ∧ y = s1 ∧ dangerStep a y = 0 ∧
          dangerStep da (flipSym (scanMid a y)) = 2 ∧
          ((0 : Nat) = 0 ∧ (2 : Nat) = 2 ∧ (0 : Nat) = c - 1 ∧ c = 1)) ∨
        (a = 0 ∧ da = 2 ∧ c = 0 ∧ y = s2 ∧ dangerStep a y = 2 ∧
          dangerStep da (flipSym (scanMid a y)) = 0 ∧
          ((2 : Nat) = 2 ∧ (0 : Nat) = 0 ∧ (1 : Nat) = c + 1)) := by
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 =>
        cases hstate with
        | inl hst =>
          obtain ⟨rfl, rfl, rfl⟩ := hst
          exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | inr hst =>
          cases hst with
          | inl hst =>
            obtain ⟨rfl, rfl, rfl⟩ := hst
            exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          | inr hst =>
            obtain ⟨rfl, rfl, rfl⟩ := hst
            simp [dangerStep, scanMid, flipSym] at hhead
      | s2 =>
        cases hstate with
        | inl hst =>
          obtain ⟨rfl, rfl, rfl⟩ := hst
          simp [dangerStep, scanMid, flipSym] at hhead
        | inr hst =>
          cases hst with
          | inl hst =>
            obtain ⟨rfl, rfl, rfl⟩ := hst
            simp [dangerStep] at hstep
          | inr hst =>
            obtain ⟨rfl, rfl, rfl⟩ := hst
            exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases steps with
    | inl hs1 =>
      obtain ⟨rfl, rfl, rfl, rfl, -, -, -⟩ := hs1
      by_cases hw : w = []
      · subst hw
        simp [dangerStep, scanMids, scanMid, flipSym]
      · have hih := ih 2 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hz' halive' hmiss'
        obtain ⟨hfa, hfd⟩ := hih hw
        have hpar : ((s1 :: w).length + 0) % 2 = (w.length + 1) % 2 := by
          simp only [List.length_cons]
        constructor
        · have e : (s1 :: w).foldl dangerStep 1 = w.foldl dangerStep (dangerStep 1 s1) := rfl
          have e2 : dangerStep 1 s1 = 2 := rfl
          rw [e, e2, hfa, hpar]
        · have e : (scanMids 1 (s1 :: w)).map flipSym =
              flipSym (scanMid 1 s1) :: (scanMids 2 w).map flipSym := rfl
          rw [e]
          simp only [List.foldl_cons]
          have htmp : dangerStep 2 (flipSym (scanMid 1 s1)) = 0 := rfl
          rw [htmp, hfd, hpar]
    | inr hs23 =>
      cases hs23 with
      | inl hs2 =>
        obtain ⟨rfl, rfl, rfl, rfl, -, -, -, -, -, -⟩ := hs2
        by_cases hw : w = []
        · subst hw
          simp [dangerStep, scanMids, scanMid, flipSym]
        · have hih := ih 0 2 0 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hz' halive' hmiss'
          obtain ⟨hfa, hfd⟩ := hih hw
          have hpar : ((s1 :: w).length + 1) % 2 = (w.length + 0) % 2 := by
            simp only [List.length_cons]
            omega
          constructor
          · have e : (s1 :: w).foldl dangerStep 2 = w.foldl dangerStep (dangerStep 2 s1) := rfl
            have e2 : dangerStep 2 s1 = 0 := rfl
            rw [e, e2, hfa, hpar]
          · have e : (scanMids 2 (s1 :: w)).map flipSym =
              flipSym (scanMid 2 s1) :: (scanMids 0 w).map flipSym := rfl
            rw [e]
            simp only [List.foldl_cons]
            have htmp : dangerStep 0 (flipSym (scanMid 2 s1)) = 2 := rfl
            rw [htmp, hfd, hpar]
      | inr hs3 =>
        obtain ⟨rfl, rfl, rfl, rfl, -, -, -⟩ := hs3
        by_cases hw : w = []
        · subst hw
          simp [dangerStep, scanMids, scanMid, flipSym]
        · have hih := ih 2 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hz' halive' hmiss'
          obtain ⟨hfa, hfd⟩ := hih hw
          have hpar : ((s2 :: w).length + 0) % 2 = (w.length + 1) % 2 := by
            simp only [List.length_cons]
          constructor
          · have e : (s2 :: w).foldl dangerStep 0 = w.foldl dangerStep (dangerStep 0 s2) := rfl
            have e2 : dangerStep 0 s2 = 2 := rfl
            rw [e, e2, hfa, hpar]
          · have e : (scanMids 0 (s2 :: w)).map flipSym =
              flipSym (scanMid 0 s2) :: (scanMids 2 w).map flipSym := rfl
            rw [e]
            simp only [List.foldl_cons]
            have htmp : dangerStep 2 (flipSym (scanMid 0 s2)) = 0 := rfl
            rw [htmp, hfd, hpar]

/-- Specialisation to the index-1 start `(1, 2)`: an adjusted-miss
word has danger fold `2` and adjusted end `0` at odd length, and
danger fold `0` with adjusted end `2` at even length. -/
theorem adj_cycle_from_one_two (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3) :
    w ≠ [] →
      w.foldl dangerStep 1 = (if (w.length + 0) % 2 = 1 then 2 else 0) ∧
      ((scanMids 1 w).map flipSym).foldl dangerStep 2 =
        (if (w.length + 0) % 2 = 1 then 0 else 2) :=
  adj_cycle_aux w 1 2 0 (Or.inl ⟨rfl, rfl, rfl⟩) hz halive hmiss

end WilyCoyote.Solved
