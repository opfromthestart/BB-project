import WilyCoyote.Targets
import WilyCoyote.Lemmas
namespace WilyCoyote.Solved
open Sym

theorem kills_prepend (t s : List Sym) : Kills s → Kills (t ++ s) := by
  intro h u
  rw [← List.append_assoc]
  exact h (u ++ t)

theorem kills_ends_s2s2 (t : List Sym) : Kills (t ++ [s2, s2]) :=
  kills_prepend t [s2, s2] killingTails.1

theorem kills_ends_s2s1s1 (t : List Sym) : Kills (t ++ [s2, s1, s1]) :=
  kills_prepend t [s2, s1, s1] killingTails.2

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
