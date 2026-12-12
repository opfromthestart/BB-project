import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.KillingTails
namespace WilyCoyote.Solved
open Sym

theorem foldl_dangerStep_three (r : List Sym) : List.foldl dangerStep 3 r = 3 := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [List.foldl, dangerStep, ih]

theorem dangerous_cStep_iff (a b : Sym) (r : List Sym) :
    Dangerous (cStep (a :: b :: r)) ↔
      (b = s1 ∧ List.foldl dangerStep 1 r = 2) ∨
      (b = s2 ∧ List.foldl dangerStep 2 r = 2) := by
  cases b <;> simp [Dangerous, dangerRun, cStep, flipSym, dangerStep,
    foldl_dangerStep_three]
theorem kills_cStep_append (a b : Sym) (u s : List Sym) (hk : Kills s) :
    Kills (cStep (a :: b :: (u ++ s))) := by
  simp [cStep]
  exact kills_prepend (s1 :: flipSym b :: u) s hk

theorem not_dangerous_tick_of_visit_suffix (w' : List Sym) (a b : Sym)
    (u s : List Sym) (hk : Kills s)
    (h : ∃ v, v = a :: b :: (u ++ s) ∧ w' = cStep v) : ¬ Dangerous w' := by
  rcases h with ⟨v, hv, hw'⟩
  subst v
  subst w'
  have hk' := kills_cStep_append a b u s hk
  simpa using hk' []

end WilyCoyote.Solved
