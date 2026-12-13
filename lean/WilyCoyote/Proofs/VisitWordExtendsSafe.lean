import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# Extending B-visits are safe

Progress toward WC-133 `IteratesSafe` (and WC-118 `DeepTicksSafe`): when a B-visit
*extends* the word (`length (visitWord w) > length w`), the visit output ends in
`[s2, s2]`, a killing tail (`WilyCoyote.killingTails`), and the following tick is
therefore not dangerous. This handles the extending branch of the counter; the
non-extending ("deep") ticks still need the machine-level carry invariant.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- If `visitAux a w` is longer than `w` (and `w` is nonempty), the output ends in
`[s2, s2]`; moreover its length is at least 3, unless it is exactly `[s2, s2]`. -/
theorem visitAux_extends_ends (a : Nat) (w : List Sym) (hw : w ≠ []) :
    w.length < (visitAux a w).length →
    (∃ u, visitAux a w = u ++ [s2, s2]) ∧
      (3 ≤ (visitAux a w).length ∨ visitAux a w = [s2, s2]) := by
  induction w generalizing a with
  | nil => exact absurd rfl hw
  | cons y rest ih =>
    intro hlen
    cases rest with
    | nil =>
      -- single cell: case on the new danger state
      simp only [List.length_cons, List.length_nil] at hlen
      by_cases hd : dangerStep a y = 0
      · have hays : a = 2 ∧ y = s1 := by
          cases a with
          | zero => cases y <;> simp [dangerStep] at hd
          | succ a' =>
            cases a' with
            | zero => cases y <;> simp [dangerStep] at hd
            | succ a'' =>
              cases a'' with
              | zero =>
                cases y with
                | s1 => exact ⟨rfl, rfl⟩
                | s0 => simp [dangerStep] at hd
                | s2 => simp [dangerStep] at hd
              | succ _ => simp [dangerStep] at hd
        obtain ⟨rfl, rfl⟩ := hays
        simp only [visitAux, hd]
        refine ⟨⟨[], rfl⟩, Or.inr rfl⟩
      · by_cases hd1 : dangerStep a y = 1
        · simp only [visitAux, hd1]
          exact ⟨⟨[s2, s1, s1], rfl⟩, Or.inl (by simp)⟩
        · by_cases hd2 : dangerStep a y = 2
          · simp only [visitAux, hd2] at hlen
            simp at hlen
          · have hd3 : dangerStep a y = 3 ∨ 3 < dangerStep a y := by omega
            cases hd3 with
            | inl hd3 =>
              simp only [visitAux, hd3]
              exact ⟨⟨[flipSym (scanLast a y)], rfl⟩, Or.inl (by simp)⟩
            | inr hd3 =>
              have hvv : visitAux a [y] = [flipSym (scanLast a y), s2, s2] := by
                cases a with
                | zero => cases y <;> simp [visitAux, dangerStep] at hd3 ⊢
                | succ a' =>
                  cases a' with
                  | zero => cases y <;> simp [visitAux, dangerStep] at hd3 ⊢
                  | succ a'' =>
                    cases a'' with
                    | zero => cases y <;> simp [visitAux, dangerStep] at hd3 ⊢
                    | succ _ => simp [visitAux, dangerStep] at hd3 ⊢
              rw [hvv]
              exact ⟨⟨[flipSym (scanLast a y)], rfl⟩, Or.inl (by simp)⟩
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
        rw [hstep] at hlen ⊢
        obtain ⟨⟨u, hu⟩, h3⟩ := ih (a := dangerStep a y) (by simp) (by
          simp only [List.length_cons] at hlen ⊢
          omega)
        refine ⟨⟨flipSym (scanMid a y) :: u, by simp [hu]⟩, ?_⟩
        cases h3 with
        | inl h3 => exact Or.inl (by simp only [List.length_cons]; omega)
        | inr h2 => exact Or.inl (by simp only [List.length_cons, h2]; omega)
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
        rw [hstep] at hlen
        simp at hlen

/-- An extending tick is safe: if `visitWord w` is longer than `w` (and `w` is
nonempty), then `tickWord w` is not dangerous. -/
theorem not_dangerous_tickWord_of_length_gt (w : List Sym) (hw : w ≠ []) :
    w.length < (visitWord w).length → ¬ Dangerous (tickWord w) := by
  intro hlen
  obtain ⟨⟨u, hu⟩, h3⟩ := visitAux_extends_ends 0 w hw hlen
  unfold visitWord at hlen
  have hlen3 : 3 ≤ (visitWord w).length := by
    unfold visitWord
    cases h3 with
    | inl h => exact h
    | inr h =>
      exfalso
      have hw1 : w.length = 1 := by
        have h2 : (visitAux 0 w).length = 2 := by rw [h]; rfl
        have hge : 1 ≤ w.length := by
          cases w with
          | nil => exact absurd rfl hw
          | cons _ _ => simp
        have hlt : w.length < 2 := by rw [← h2]; exact hlen
        omega
      obtain ⟨y, rfl⟩ : ∃ y, w = [y] := by
        match w, hw1 with
        | [y], _ => exact ⟨y, rfl⟩
      cases y <;> simp [visitWord, visitAux, dangerStep] at h
  unfold tickWord
  by_cases h4 : 4 ≤ (visitWord w).length
  · obtain ⟨x, b, u', hu'⟩ : ∃ x b u', u = x :: b :: u' := by
      match hwu : u with
      | [] =>
        unfold visitWord at h4
        rw [hu] at h4
        simp at h4
      | [_] =>
        unfold visitWord at h4
        rw [hu] at h4
        simp at h4
      | x :: b :: u' => exact ⟨x, b, u', rfl⟩
    have hvw : visitWord w = x :: b :: (u' ++ [s2, s2]) := by
      unfold visitWord
      rw [hu, hu']
      simp [List.append_assoc]
    have hkill := killingTails.1 (s1 :: flipSym b :: u')
    rw [hvw]
    show ¬ Dangerous (cStep (x :: b :: (u' ++ [s2, s2])))
    simp only [cStep]
    have hform : s1 :: flipSym b :: (u' ++ [s2, s2]) =
        (s1 :: flipSym b :: u') ++ [s2, s2] := by
      simp [List.append_assoc]
    rw [hform]
    exact hkill
  · have hlen_eq : (visitWord w).length = 3 := by omega
    obtain ⟨o, rfl⟩ : ∃ o, u = [o] := by
      match hwu : u with
      | [] =>
        unfold visitWord at hlen_eq
        rw [hu] at hlen_eq
        simp at hlen_eq
      | [o] => exact ⟨o, rfl⟩
      | _ :: _ :: _ =>
        unfold visitWord at hlen_eq
        rw [hu] at hlen_eq
        simp at hlen_eq
    unfold visitWord
    rw [hu]
    show ¬ Dangerous (cStep [o, s2, s2])
    simp only [cStep]
    intro hdang
    unfold Dangerous dangerRun at hdang
    simp [dangerStep, flipSym] at hdang

end WilyCoyote.Solved
