import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Once the danger automaton reads a zero it stays in its absorbing state 3,
so any word containing a zero is not dangerous. -/

namespace WilyCoyote.Solved
open Sym St

private theorem foldl_three (l : List Sym) : List.foldl dangerStep 3 l = 3 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a <;> simp [dangerStep, ih]

private theorem foldl_zero_mem (l : List Sym) (h : s0 ∈ l) :
    ∀ q : Nat, List.foldl dangerStep q l = 3 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      intro q
      simp at h
      rcases h with ha | hl
      · subst a
        cases q <;> simp [dangerStep, foldl_three]
      · have hil := ih hl (dangerStep q a)
        simpa [dangerStep] using hil

theorem dangerRun_eq_three_of_mem_zero (w : List Sym) (h : s0 ∈ w) : dangerRun w = 3 := by
  exact foldl_zero_mem w h 0

theorem not_dangerous_of_mem_zero (w : List Sym) (h : s0 ∈ w) : ¬ Dangerous w := by
  intro hd
  have h3 := dangerRun_eq_three_of_mem_zero w h
  unfold Dangerous at hd
  omega

theorem dangerRun_append (w u : List Sym) :
    dangerRun (w ++ u) = List.foldl dangerStep (dangerRun w) u := by
  simp [dangerRun]


theorem not_dangerous_counter_start : ¬ Dangerous [s1, s2, s2] := by
  unfold Dangerous dangerRun
  simp [dangerStep]


theorem dangerRun_cons_s1 (w : List Sym) :
    dangerRun (s1 :: w) = List.foldl dangerStep 1 w := by
  rfl

theorem dangerRun_cons_s2 (w : List Sym) :
    dangerRun (s2 :: w) = List.foldl dangerStep 2 w := by
  rfl

private theorem dangerStep_le_three : ∀ (n : Nat) (x : Sym), n ≤ 3 → dangerStep n x ≤ 3 := by
  intro n x hn
  cases n with
  | zero => cases x <;> simp [dangerStep]
  | succ n =>
      cases n with
      | zero => cases x <;> simp [dangerStep]
      | succ n =>
          cases n with
          | zero => cases x <;> simp [dangerStep]
          | succ n =>
              cases n with
              | zero => cases x <;> simp [dangerStep]
              | succ n => cases x <;> simp [dangerStep]

theorem foldl_le_three : ∀ (n : Nat) (w : List Sym), n ≤ 3 → List.foldl dangerStep n w ≤ 3 := by
  intro n w
  induction w generalizing n with
  | nil => intro hn; simpa using hn
  | cons a t ih =>
      intro hn
      simp [List.foldl]
      exact ih (dangerStep n a) (dangerStep_le_three n a hn)

theorem dangerRun_le_three : ∀ w : List Sym, dangerRun w ≤ 3 := by
  intro w
  unfold dangerRun
  exact foldl_le_three 0 w (by omega)

private theorem step3 : ∀ n : Nat, n ≤ 3 → List.foldl dangerStep n [s1, s1, s1] = n := by
  intro n hn
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl <;> rfl

theorem dangerRun_append_s1s1s1 (w : List Sym) :
    dangerRun (w ++ [s1, s1, s1]) = dangerRun w := by
  unfold dangerRun
  rw [List.foldl_append]
  exact step3 _ (dangerRun_le_three w)

theorem dangerous_append_s1s1s1_iff (w : List Sym) :
    Dangerous (w ++ [s1, s1, s1]) ↔ Dangerous w := by
  unfold Dangerous
  rw [dangerRun_append_s1s1s1]

private theorem replicate_add : ∀ (m n : Nat) (a : Sym),
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  intro m n a
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show m + 1 + n = m + n + 1 by omega]
      rw [List.replicate_succ, ih]
      simp [List.replicate_succ]

theorem dangerRun_append_s1_cycle (w : List Sym) : ∀ k : Nat,
    dangerRun (w ++ List.replicate (3 * k) s1) = dangerRun w := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ]
      rw [replicate_add]
      rw [← List.append_assoc]
      change dangerRun ((w ++ List.replicate (3 * k) s1) ++ [s1, s1, s1]) = dangerRun w
      rw [dangerRun_append_s1s1s1]
      exact ih

theorem dangerous_append_s1_cycle_iff (w : List Sym) (k : Nat) :
    Dangerous (w ++ List.replicate (3 * k) s1) ↔ Dangerous w := by
  unfold Dangerous
  rw [dangerRun_append_s1_cycle]

theorem dangerRun_append_s2_eq_two_iff (w : List Sym) :
    dangerRun (w ++ [s2]) = 2 ↔ dangerRun w = 0 := by
  unfold dangerRun
  rw [List.foldl_append]
  simp
  have hle := dangerRun_le_three w
  unfold dangerRun at hle
  have hc : List.foldl dangerStep 0 w = 0 ∨ List.foldl dangerStep 0 w = 1 ∨
      List.foldl dangerStep 0 w = 2 ∨ List.foldl dangerStep 0 w = 3 := by omega
  rcases hc with h | h | h | h <;> simp [dangerStep, h]

theorem dangerRun_append_s1_eq_two_iff (w : List Sym) :
    dangerRun (w ++ [s1]) = 2 ↔ dangerRun w = 1 := by
  unfold dangerRun
  rw [List.foldl_append]
  simp
  have hle := dangerRun_le_three w
  unfold dangerRun at hle
  have hc : List.foldl dangerStep 0 w = 0 ∨ List.foldl dangerStep 0 w = 1 ∨
      List.foldl dangerStep 0 w = 2 ∨ List.foldl dangerStep 0 w = 3 := by omega
  rcases hc with h | h | h | h <;> simp [dangerStep, h]
theorem foldl_append_s2_eq_two_iff (n : Nat) (w : List Sym) (hn : n ≤ 3) :
    List.foldl dangerStep n (w ++ [s2]) = 2 ↔ List.foldl dangerStep n w = 0 := by
  rw [List.foldl_append]
  simp
  have hle := foldl_le_three n w hn
  have hc : List.foldl dangerStep n w = 0 ∨ List.foldl dangerStep n w = 1 ∨
      List.foldl dangerStep n w = 2 ∨ List.foldl dangerStep n w = 3 := by omega
  rcases hc with h | h | h | h <;> simp [dangerStep, h]

theorem foldl_append_s1_eq_two_iff (n : Nat) (w : List Sym) (hn : n ≤ 3) :
    List.foldl dangerStep n (w ++ [s1]) = 2 ↔ List.foldl dangerStep n w = 1 := by
  rw [List.foldl_append]
  simp
  have hle := foldl_le_three n w hn
  have hc : List.foldl dangerStep n w = 0 ∨ List.foldl dangerStep n w = 1 ∨
      List.foldl dangerStep n w = 2 ∨ List.foldl dangerStep n w = 3 := by omega
  rcases hc with h | h | h | h <;> simp [dangerStep, h]
theorem foldl_prepend_s1_cycle (n : Nat) (w : List Sym) (hn : n ≤ 3) :
    List.foldl dangerStep n (s1 :: s1 :: s1 :: w) = List.foldl dangerStep n w := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp [dangerStep]

theorem dangerous_prepend_s1_cycle_iff (w : List Sym) :
    Dangerous (s1 :: s1 :: s1 :: w) ↔ Dangerous w := by
  unfold Dangerous dangerRun
  rw [foldl_prepend_s1_cycle 0 w (by omega)]

end WilyCoyote.Solved
