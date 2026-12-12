import WilyCoyote.Targets
import WilyCoyote.Lemmas
namespace WilyCoyote.Solved
open Sym

theorem dangerStep_le_three (n : Nat) (x : Sym) : dangerStep n x ≤ 3 := by
  rcases n with _ | _ | _ | n <;> cases x <;> simp [dangerStep]

theorem dangerFold_le_three_from (u : List Sym) (n : Nat) (hn : n ≤ 3) :
    List.foldl dangerStep n u ≤ 3 := by
  induction u generalizing n with
  | nil => exact hn
  | cons x u ih =>
    simp only [List.foldl_cons]
    exact ih _ (dangerStep_le_three n x)

theorem kills_iff (s : List Sym) : Kills s ↔ ∀ n, n ≤ 3 → List.foldl dangerStep n s ≠ 2 := by
  constructor
  · intro hk n hn hfold
    rcases n with _ | _ | _ | _ | n
    · exact hk [] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s1] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s2] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s0] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · omega
  · intro h u hd
    have hb := dangerFold_le_three_from u 0 (by decide)
    have := h (List.foldl dangerStep 0 u) hb
    unfold Dangerous dangerRun at hd
    rw [List.foldl_append] at hd
    exact this hd
end WilyCoyote.Solved
