import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.WidthMono
namespace WilyCoyote.Solved
open Sym St

theorem width_lower_bound_small_at : ∀ n c p, At n c p → n ≤ 30 →
    2 * n ≤ 3 * c.width ^ 2 := by
  intro n c p h hn
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  by_cases h25 : 25 ≤ n
  · have hw := width_ge_eight_at n c p h h25
    have hw2 : 8 * 8 ≤ c.width * c.width := Nat.mul_le_mul hw hw
    have hmul : 3 * (8 * 8) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
    omega
  · have hn25 : n < 25 := by omega
    by_cases h17 : 17 ≤ n
    · have hw := width_ge_six_at n c p h h17
      have hw2 : 6 * 6 ≤ c.width * c.width := Nat.mul_le_mul hw hw
      have hmul : 3 * (6 * 6) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
      omega
    · have hn17 : n < 17 := by omega
      by_cases h7 : 7 ≤ n
      · have hw := width_ge_five_at n c p h h7
        have hw2 : 5 * 5 ≤ c.width * c.width := Nat.mul_le_mul hw hw
        have hmul : 3 * (5 * 5) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
        omega
      · have hn7 : n < 7 := by omega
        by_cases h3 : 3 ≤ n
        · have hw := width_ge_three_at n c p h h3
          have hw2 : 3 * 3 ≤ c.width * c.width := Nat.mul_le_mul hw hw
          have hmul : 3 * (3 * 3) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
          omega
        · have hn3 : n < 3 := by omega
          by_cases h1 : 1 ≤ n
          · have hcfg : runP 1 (init, 0) = some (⟨B, [s1], s0, []⟩, 1) := by decide
            unfold At at h
            have hdecomp : 1 + (n - 1) = n := by omega
            rcases runP_split 1 (n - 1) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
            rw [hcfg] at hd
            cases hd
            have hge := width_runP_ge (n - 1) ⟨B, [s1], s0, []⟩ 1 c p hrest
            have hw2 : 2 * 2 ≤ c.width * c.width := Nat.mul_le_mul hge hge
            have hmul : 3 * (2 * 2) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
            omega
          · omega
end WilyCoyote.Solved
