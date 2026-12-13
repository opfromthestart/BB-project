import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
/-!
# Exact length of a B-visit output, by ending

The length change of `visitAux a w` depends only on whether the danger
automaton stays alive through `w`, and if not, where it dies:

- alive through `w`, fold `0`: output is one cell longer;
- alive, fold `1`: four cells longer;
- alive, fold `2`: one cell shorter (the dangerous case);
- dies on the last cell: two cells longer;
- dies earlier (deadcopy): same length.

`cStep` preserves length, so the same holds for `tickWord`; under
`¬ Dangerous w` the `-1` case is excluded. Progress toward WC-081/WC-082
(length dynamics of `tickIter`).

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Five-way exact length classification of a visit. -/
theorem visitAux_length_cases (a : Nat) (w : List Sym) (hw : w ≠ []) :
    (AliveFrom a w ∧ w.foldl dangerStep a = 0 ∧ (visitAux a w).length = w.length + 1) ∨
    (AliveFrom a w ∧ w.foldl dangerStep a = 1 ∧ (visitAux a w).length = w.length + 4) ∨
    (AliveFrom a w ∧ w.foldl dangerStep a = 2 ∧ (visitAux a w).length = w.length - 1) ∨
    (∃ p y, w = p ++ [y] ∧ AliveFrom a p ∧
      dangerStep (p.foldl dangerStep a) y = 3 ∧
      (visitAux a w).length = w.length + 2) ∨
    (∃ p y x t, w = p ++ y :: x :: t ∧ AliveFrom a p ∧
      dangerStep (p.foldl dangerStep a) y = 3 ∧
      (visitAux a w).length = w.length) := by
  induction w generalizing a with
  | nil => exact absurd rfl hw
  | cons y rest ih =>
    cases rest with
    | nil =>
      by_cases hd0 : dangerStep a y = 0
      · left
        refine ⟨by
          intro u z v huv
          cases u with
          | nil =>
            simp only [List.nil_append] at huv
            rw [List.cons.injEq] at huv
            obtain ⟨rfl, hv⟩ := huv
            cases v with
            | nil => simp only [List.foldl_nil]; omega
            | cons _ _ => simp at hv
          | cons _ _ =>
            have hlen2 := congrArg List.length huv
            simp at hlen2, ?_, ?_⟩
        · simp only [List.foldl_cons, List.foldl_nil, hd0]
        · simp only [visitAux, hd0]
          simp
      · by_cases hd1 : dangerStep a y = 1
        · right; left
          refine ⟨by
          intro u z v huv
          cases u with
          | nil =>
            simp only [List.nil_append] at huv
            rw [List.cons.injEq] at huv
            obtain ⟨rfl, hv⟩ := huv
            cases v with
            | nil => simp only [List.foldl_nil]; omega
            | cons _ _ => simp at hv
          | cons _ _ =>
            have hlen2 := congrArg List.length huv
            simp at hlen2, ?_, ?_⟩
          · simp only [List.foldl_cons, List.foldl_nil, hd1]
          · simp only [visitAux, hd1]
            simp
        · by_cases hd2 : dangerStep a y = 2
          · right; right; left
            refine ⟨by
          intro u z v huv
          cases u with
          | nil =>
            simp only [List.nil_append] at huv
            rw [List.cons.injEq] at huv
            obtain ⟨rfl, hv⟩ := huv
            cases v with
            | nil => simp only [List.foldl_nil]; omega
            | cons _ _ => simp at hv
          | cons _ _ =>
            have hlen2 := congrArg List.length huv
            simp at hlen2, ?_, ?_⟩
            · simp only [List.foldl_cons, List.foldl_nil, hd2]
            · simp only [visitAux, hd2]
              simp
          · right; right; right; left
            have hle3 : dangerStep a y ≤ 3 := by
              cases a with
              | zero => cases y <;> simp [dangerStep]
              | succ a' =>
                cases a' with
                | zero => cases y <;> simp [dangerStep]
                | succ a'' =>
                  cases a'' with
                  | zero => cases y <;> simp [dangerStep]
                  | succ _ => simp [dangerStep]
            have hd3 : dangerStep a y = 3 := by omega
            refine ⟨[], y, by simp, ?_, by simpa using hd3, ?_⟩
            · intro u z v huv
              have hlen2 := congrArg List.length huv
              simp at hlen2
            · simp only [visitAux, hd3]
              simp
    | cons x t =>
      by_cases hd3 : dangerStep a y = 3
      · right; right; right; right
        exact ⟨[], y, x, t, rfl, by intro u z v huv; simp at huv,
          by simpa using hd3, by simp only [visitAux, hd3]; simp⟩
      · have hle2 : dangerStep a y ≤ 2 := by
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
        have hstep : visitAux a (y :: x :: t) =
            flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: t) :=
          visitAux_cons_cons a y x t hle2
        have halive_cons : ∀ {p : List Sym}, AliveFrom (dangerStep a y) p →
            AliveFrom a (y :: p) := by
          intro p hp u z v huv
          cases u with
          | nil =>
            simp only [List.nil_append] at huv
            rw [List.cons.injEq] at huv
            obtain ⟨rfl, -⟩ := huv
            simpa using hle2
          | cons u0 u' =>
            simp only [List.cons_append] at huv
            rw [List.cons.injEq] at huv
            obtain ⟨rfl, hpv⟩ := huv
            have h2 := hp u' z v hpv
            simp only [List.foldl_cons] at h2 ⊢
            exact h2
        cases ih (a := dangerStep a y) (by simp) with
        | inl h =>
          obtain ⟨halive, hfold, hlen⟩ := h
          left
          refine ⟨halive_cons halive, by simpa using hfold, ?_⟩
          rw [hstep]
          simp only [List.length_cons] at hlen ⊢
          omega
        | inr hrest =>
          cases hrest with
          | inl h =>
            obtain ⟨halive, hfold, hlen⟩ := h
            right; left
            refine ⟨halive_cons halive, by simpa using hfold, ?_⟩
            rw [hstep]
            simp only [List.length_cons] at hlen ⊢
            omega
          | inr hrest =>
            cases hrest with
            | inl h =>
              obtain ⟨halive, hfold, hlen⟩ := h
              right; right; left
              refine ⟨halive_cons halive, by simpa using hfold, ?_⟩
              rw [hstep]
              simp only [List.length_cons] at hlen ⊢
              omega
            | inr hrest =>
              cases hrest with
              | inl h =>
                obtain ⟨p, y', hw', halive, hdeath, hlen⟩ := h
                right; right; right; left
                refine ⟨y :: p, y', by simp [hw'], halive_cons halive, by simpa using hdeath, ?_⟩
                rw [hstep, hw']
                rw [hw'] at hlen
                simp only [List.length_cons, List.length_append, List.length_nil,
                  List.length_singleton] at hlen ⊢
                omega
              | inr h =>
                obtain ⟨p, y', x', t', hw', halive, hdeath, hlen⟩ := h
                right; right; right; right
                refine ⟨y :: p, y', x', t', by simp [hw'], halive_cons halive,
                  by simpa using hdeath, ?_⟩
                rw [hstep, hw']
                rw [hw'] at hlen
                simp only [List.length_cons, List.length_append, List.length_nil,
                  List.length_singleton] at hlen ⊢
                omega

/-- Tick length dynamics for safe inputs: the length changes by `0`, `+1`,
`+2`, or `+4`; it is unchanged exactly in the deadcopy case. -/
theorem tickWord_length_cases (w : List Sym) (hw : w ≠ [])
    (hnd : ¬ Dangerous w) :
    ((tickWord w).length = w.length + 1) ∨
    ((tickWord w).length = w.length + 4) ∨
    ((tickWord w).length = w.length + 2) ∨
    ((tickWord w).length = w.length ∧
      ∃ p y x t, w = p ++ y :: x :: t ∧ AliveFrom 0 p ∧
        dangerStep (p.foldl dangerStep 0) y = 3) := by
  have hclen : ∀ v : List Sym, (cStep v).length = v.length := by
    intro v
    cases v with
    | nil => rfl
    | cons b r =>
      cases r with
      | nil => rfl
      | cons c r' => rfl
  unfold tickWord visitWord Dangerous dangerRun at *
  cases visitAux_length_cases 0 w hw with
  | inl h =>
    obtain ⟨-, -, hlen⟩ := h
    left
    rw [hclen]
    omega
  | inr hrest =>
    cases hrest with
    | inl h =>
      obtain ⟨-, -, hlen⟩ := h
      right; left
      rw [hclen]
      omega
    | inr hrest =>
      cases hrest with
      | inl h =>
        obtain ⟨-, hfold, -⟩ := h
        exfalso
        exact hnd hfold
      | inr hrest =>
        cases hrest with
        | inl h =>
          obtain ⟨p, y, hw', -, -, hlen⟩ := h
          right; right; left
          rw [hclen]
          omega
        | inr h =>
          obtain ⟨p, y, x, t, hw', halive, hdeath, hlen⟩ := h
          right; right; right
          exact ⟨by rw [hclen]; omega, p, y, x, t, hw', halive, hdeath⟩

end WilyCoyote.Solved
