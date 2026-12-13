import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# Killing suffixes characterized by the four danger states

`s` is a *killing suffix* (`Kills s`) when no word ending in `s` is
dangerous, whatever precedes it. Since the danger fold over a prefix
`u` from state `0` can only end in `0, 1, 2, 3`, this is equivalent
to: folding `s` from every initial state `≤ 3` avoids state `2`
(`kills_iff`). Prefixes preserve killing suffixes (`kills_prepend`),
and the two upstream tails `[s2, s2]`, `[s2, s1, s1]` therefore kill
whenever they occur as a suffix of the copied tail of a deadcopy
tick (`not_dangerous_tickWord_of_deadcopy` in
`WilyCoyote.Proofs.VisitAuxDeadcopy`).

This file is the `kills_iff` characterization ported from the
`prove-backward-shapes` branch (commits `691c9be`, `d067b60`),
adapted to the current branch.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

theorem dangerStep_le_three2 (n : Nat) (x : Sym) : dangerStep n x ≤ 3 := by
  rcases n with _ | _ | _ | n <;> cases x <;> simp [dangerStep]

theorem dangerFold_le_three_from2 (u : List Sym) (n : Nat) (hn : n ≤ 3) :
    List.foldl dangerStep n u ≤ 3 := by
  induction u generalizing n with
  | nil => exact hn
  | cons x u ih =>
    simp only [List.foldl_cons]
    exact ih _ (dangerStep_le_three2 n x)

/-- `s` kills iff folding it from every state `≤ 3` avoids `2`. -/
theorem kills_iff2 (s : List Sym) :
    Kills s ↔ ∀ n, n ≤ 3 → List.foldl dangerStep n s ≠ 2 := by
  constructor
  · intro hk n hn hfold
    rcases n with _ | _ | _ | _ | n
    · exact hk [] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s1] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s2] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · exact hk [s0] (by simpa [Dangerous, dangerRun, dangerStep] using hfold)
    · omega
  · intro h u hd
    have hb := dangerFold_le_three_from2 u 0 (by decide)
    have := h (List.foldl dangerStep 0 u) hb
    unfold Dangerous dangerRun at hd
    rw [List.foldl_append] at hd
    exact this hd

/-- Prefixing a killing suffix keeps it killing. -/
theorem kills_prepend2 (t s : List Sym) : Kills s → Kills (t ++ s) := by
  intro h u
  rw [← List.append_assoc]
  exact h (u ++ t)

theorem kills_ends_s2s2_2 (t : List Sym) : Kills (t ++ [s2, s2]) :=
  kills_prepend2 t [s2, s2] killingTails.1

theorem kills_ends_s2s1s1_2 (t : List Sym) : Kills (t ++ [s2, s1, s1]) :=
  kills_prepend2 t [s2, s1, s1] killingTails.2

end WilyCoyote.Solved
