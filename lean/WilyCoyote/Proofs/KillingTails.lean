import WilyCoyote.Targets
import WilyCoyote.Lemmas
namespace WilyCoyote.Solved
open Sym

theorem kills_s1s2s1s1 : Kills [s1, s2, s1, s1] := by
  intro u
  unfold Dangerous dangerRun
  rw [List.foldl_append]
  generalize List.foldl dangerStep 0 u = n
  rcases n with _ | _ | _ | n <;> simp [dangerStep]

theorem kills_s1s1s2s2 : Kills [s1, s1, s2, s2] := by
  intro u
  unfold Dangerous dangerRun
  rw [List.foldl_append]
  generalize List.foldl dangerStep 0 u = n
  rcases n with _ | _ | _ | n <;> simp [dangerStep]

theorem kills_s2s1s2s1 : Kills [s2, s1, s2, s1] := by
  intro u
  unfold Dangerous dangerRun
  rw [List.foldl_append]
  generalize List.foldl dangerStep 0 u = n
  rcases n with _ | _ | _ | n <;> simp [dangerStep]
end WilyCoyote.Solved
