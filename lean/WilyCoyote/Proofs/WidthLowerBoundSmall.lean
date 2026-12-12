import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.WidthMono
namespace WilyCoyote.Solved
open Sym St

theorem width_lower_bound_small_at : ∀ n c p, At n c p → n ≤ 294 →
    2 * n ≤ 3 * c.width ^ 2 := by
  intro n c p h hn
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  by_cases h96 : 96 ≤ n
  · have hw := width_ge_of_runWidth 96 14 n c p (by decide) h h96
    have hw2 : 14 * 14 ≤ c.width * c.width := Nat.mul_le_mul hw hw
    have hmul : 3 * (14 * 14) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
    omega
  · have hn96 : n < 96 := by omega
    by_cases h77 : 77 ≤ n
    · have hw := width_ge_of_runWidth 77 13 n c p (by decide) h h77
      have hw2 : 13 * 13 ≤ c.width * c.width := Nat.mul_le_mul hw hw
      have hmul : 3 * (13 * 13) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
      omega
    · have hn77 : n < 77 := by omega
      by_cases h54 : 54 ≤ n
      · have hw := width_ge_of_runWidth 54 12 n c p (by decide) h h54
        have hw2 : 12 * 12 ≤ c.width * c.width := Nat.mul_le_mul hw hw
        have hmul : 3 * (12 * 12) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
        omega
      · have hn54 : n < 54 := by omega
        by_cases h41 : 41 ≤ n
        · have hw := width_ge_of_runWidth 41 11 n c p (by decide) h h41
          have hw2 : 11 * 11 ≤ c.width * c.width := Nat.mul_le_mul hw hw
          have hmul : 3 * (11 * 11) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
          omega
        · have hn41 : n < 41 := by omega
          by_cases h31 : 31 ≤ n
          · have hw := width_ge_of_runWidth 31 10 n c p (by decide) h h31
            have hw2 : 10 * 10 ≤ c.width * c.width := Nat.mul_le_mul hw hw
            have hmul : 3 * (10 * 10) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
            omega
          · have hn31 : n < 31 := by omega
            by_cases h30 : 30 ≤ n
            · have hw := width_ge_of_runWidth 30 9 n c p (by decide) h h30
              have hw2 : 9 * 9 ≤ c.width * c.width := Nat.mul_le_mul hw hw
              have hmul : 3 * (9 * 9) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
              omega
            · have hn30 : n < 30 := by omega
              by_cases h25 : 25 ≤ n
              · have hw := width_ge_of_runWidth 25 8 n c p (by decide) h h25
                have hw2 : 8 * 8 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                have hmul : 3 * (8 * 8) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                omega
              · have hn25 : n < 25 := by omega
                by_cases h17 : 17 ≤ n
                · have hw := width_ge_of_runWidth 17 6 n c p (by decide) h h17
                  have hw2 : 6 * 6 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                  have hmul : 3 * (6 * 6) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                  omega
                · have hn17 : n < 17 := by omega
                  by_cases h7 : 7 ≤ n
                  · have hw := width_ge_of_runWidth 7 5 n c p (by decide) h h7
                    have hw2 : 5 * 5 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                    have hmul : 3 * (5 * 5) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                    omega
                  · have hn7 : n < 7 := by omega
                    by_cases h3 : 3 ≤ n
                    · have hw := width_ge_of_runWidth 3 3 n c p (by decide) h h3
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
