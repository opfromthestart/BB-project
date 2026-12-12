import WilyCoyote.Targets
import WilyCoyote.Lemmas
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
end WilyCoyote.Solved
