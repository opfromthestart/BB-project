import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# Length of a B-visit output, by ending

Companion to `VisitWordExtendsSafe`: the visit output length relative to the input
depends only on how the visit ends — `+1` (ends in danger state 0 on the last cell,
or empty word), `+4` (ends in state 1), `+2` (dies on the last cell), `-1` (ends in
state 2: the dangerous case, the last cell is dropped), `0` (dies early and copies
the rest). In particular a visit adds at most four cells. Progress toward WC-081
`RightEndLogUpper` (length growth of `tickIter`) and the WC-118 case analysis.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- A B-visit adds at most four cells. -/
theorem visitAux_length_le (a : Nat) (w : List Sym) :
    (visitAux a w).length ≤ w.length + 4 := by
  induction w generalizing a with
  | nil => simp [visitAux]
  | cons y rest ih =>
    cases rest with
    | nil =>
      by_cases hd : dangerStep a y = 0
      · simp only [visitAux, hd]
        simp
      · by_cases hd1 : dangerStep a y = 1
        · simp only [visitAux, hd1]
          simp
        · by_cases hd2 : dangerStep a y = 2
          · simp only [visitAux, hd2]
            simp
          · have hd3 : dangerStep a y = 3 := by
              have hle : dangerStep a y ≤ 3 := by
                cases a with
                | zero => cases y <;> simp [dangerStep]
                | succ a' =>
                  cases a' with
                  | zero => cases y <;> simp [dangerStep]
                  | succ a'' =>
                    cases a'' with
                    | zero => cases y <;> simp [dangerStep]
                    | succ _ => simp [dangerStep]
              omega
            simp only [visitAux, hd3]
            simp
    | cons x t =>
      by_cases hd : dangerStep a y ≤ 2
      · have hstep : visitAux a (y :: x :: t) =
            flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: t) := by
          by_cases h0 : dangerStep a y = 0
          · simp only [visitAux, h0]
          · by_cases h1 : dangerStep a y = 1
            · simp only [visitAux, h1]
            · have h2 : dangerStep a y = 2 := by omega
              simp only [visitAux, h2]
        rw [hstep]
        have := ih (a := dangerStep a y)
        simp only [List.length_cons] at this ⊢
        omega
      · have hstep : visitAux a (y :: x :: t) =
            flipSym (scanLast a y) :: flipSym x :: t := by
          have hd3 : dangerStep a y = 3 := by
            have hle : dangerStep a y ≤ 3 := by
              cases a with
              | zero => cases y <;> simp [dangerStep]
              | succ a' =>
                cases a' with
                | zero => cases y <;> simp [dangerStep]
                | succ a'' =>
                  cases a'' with
                  | zero => cases y <;> simp [dangerStep]
                  | succ _ => simp [dangerStep]
            omega
          simp only [visitAux, hd3]
        rw [hstep]
        simp

/-- If the visit ends in danger state 2 on the last cell (the dangerous case:
`dangerRun w = 2` from the visit's start state), the last cell is dropped:
the output is one cell shorter. -/
theorem visitAux_length_eq_of_end_two (a : Nat) (w : List Sym) (hw : w ≠ []) :
    (w.foldl dangerStep a = 2) →
    (visitAux a w).length = w.length - 1 ∧
      (visitAux a w).length ≠ w.length := by
  induction w generalizing a with
  | nil => exact absurd rfl hw
  | cons y rest ih =>
    intro hfold
    cases rest with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil] at hfold
      simp only [visitAux, hfold]
      simp
    | cons x t =>
      have hd : dangerStep a y ≤ 2 := by
        have hle : dangerStep a y ≤ 3 := by
          cases a with
          | zero => cases y <;> simp [dangerStep]
          | succ a' =>
            cases a' with
            | zero => cases y <;> simp [dangerStep]
            | succ a'' =>
              cases a'' with
              | zero => cases y <;> simp [dangerStep]
              | succ _ => simp [dangerStep]
        by_cases h3 : dangerStep a y = 3
        · exfalso
          have hfold3 : ∀ (u : List Sym), u.foldl dangerStep 3 = 3 := by
            intro u
            induction u with
            | nil => rfl
            | cons z u' ih =>
              simp only [List.foldl_cons]
              have hz : dangerStep 3 z = 3 := by cases z <;> rfl
              rw [hz]
              exact ih
          simp only [List.foldl_cons, h3] at hfold
          have hdx : dangerStep 3 x = 3 := by cases x <;> rfl
          rw [hdx, hfold3 t] at hfold
          exact absurd hfold (by simp)
        · omega
      have hstep : visitAux a (y :: x :: t) =
          flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: t) := by
        by_cases h0 : dangerStep a y = 0
        · simp only [visitAux, h0]
        · by_cases h1 : dangerStep a y = 1
          · simp only [visitAux, h1]
          · have h2 : dangerStep a y = 2 := by omega
            simp only [visitAux, h2]
      rw [hstep]
      simp only [List.foldl_cons] at hfold
      obtain ⟨hlen, _⟩ := ih (a := dangerStep a y) (by simp) hfold
      constructor
      · simp only [List.length_cons] at hlen ⊢
        omega
      · simp only [List.length_cons] at hlen ⊢
        omega

/-- One tick adds at most four cells. -/
theorem tickWord_length_le (w : List Sym) :
    (tickWord w).length ≤ w.length + 4 := by
  have h1 := visitAux_length_le 0 w
  unfold tickWord visitWord
  cases h2 : visitAux 0 w with
  | nil => simp [cStep] at h1 ⊢
  | cons x t =>
    cases t with
    | nil => simp [cStep] at h1 ⊢
    | cons b r => simp [cStep, h2] at h1 ⊢; omega

end WilyCoyote.Solved
