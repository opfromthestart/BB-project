import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.WidthMono
import WilyCoyote.Proofs.RunWidthCert115000
import WilyCoyote.Proofs.RunWidthCert120000
import WilyCoyote.Proofs.RunWidthCert135000
import WilyCoyote.Proofs.RunWidthCert150000
import WilyCoyote.Proofs.RunWidthCert100000
import WilyCoyote.Proofs.RunWidthCert88000
import WilyCoyote.Proofs.RunWidthCert87000
import WilyCoyote.Proofs.RunWidthCert76000
import WilyCoyote.Proofs.RunWidthCert66000
import WilyCoyote.Proofs.RunWidthCert56000
import WilyCoyote.Proofs.RunWidthCert48000
set_option maxRecDepth 100000000
set_option maxHeartbeats 1000000000
namespace WilyCoyote.Solved
open Sym St

theorem width_lower_bound_small_at : ∀ n c p, At n c p → n ≤ 170353 →
    2 * n ≤ 3 * c.width ^ 2 := by
  intro n c p h hn
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  by_cases h150000 : 150000 ≤ n
  · have hw := width_ge_of_runWidth 150000 337 n c p (runWidth_cert_150000) h h150000
    have hw2 : 337 * 337 ≤ c.width * c.width := Nat.mul_le_mul hw hw
    have hmul : 3 * (337 * 337) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
    omega
  · have hn150000 : n < 150000 := by omega
    by_cases h135000 : 135000 ≤ n
    · have hw := width_ge_of_runWidth 135000 321 n c p (runWidth_cert_135000) h h135000
      have hw2 : 321 * 321 ≤ c.width * c.width := Nat.mul_le_mul hw hw
      have hmul : 3 * (321 * 321) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
      omega
    · have hn135000 : n < 135000 := by omega
      by_cases h120000 : 120000 ≤ n
      · have hw := width_ge_of_runWidth 120000 304 n c p (runWidth_cert_120000) h h120000
        have hw2 : 304 * 304 ≤ c.width * c.width := Nat.mul_le_mul hw hw
        have hmul : 3 * (304 * 304) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
        omega
      · have hn120000 : n < 120000 := by omega
        by_cases h115000 : 115000 ≤ n
        · have hw := width_ge_of_runWidth 115000 298 n c p (runWidth_cert_115000) h h115000
          have hw2 : 298 * 298 ≤ c.width * c.width := Nat.mul_le_mul hw hw
          have hmul : 3 * (298 * 298) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
          omega
        · have hn115000 : n < 115000 := by omega
          by_cases h100000 : 100000 ≤ n
          · have hw := width_ge_of_runWidth 100000 279 n c p (runWidth_cert_100000) h h100000
            have hw2 : 279 * 279 ≤ c.width * c.width := Nat.mul_le_mul hw hw
            have hmul : 3 * (279 * 279) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
            omega
          · have hn100000 : n < 100000 := by omega
            by_cases h88000 : 88000 ≤ n
            · have hw := width_ge_of_runWidth 88000 263 n c p (runWidth_cert_88000) h h88000
              have hw2 : 263 * 263 ≤ c.width * c.width := Nat.mul_le_mul hw hw
              have hmul : 3 * (263 * 263) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
              omega
            · have hn88000 : n < 88000 := by omega
              by_cases h87000 : 87000 ≤ n
              · have hw := width_ge_of_runWidth 87000 262 n c p (runWidth_cert_87000) h h87000
                have hw2 : 262 * 262 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                have hmul : 3 * (262 * 262) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                omega
              · have hn87000 : n < 87000 := by omega
                by_cases h76000 : 76000 ≤ n
                · have hw := width_ge_of_runWidth 76000 242 n c p (runWidth_cert_76000) h h76000
                  have hw2 : 242 * 242 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                  have hmul : 3 * (242 * 242) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                  omega
                · have hn76000 : n < 76000 := by omega
                  by_cases h66000 : 66000 ≤ n
                  · have hw := width_ge_of_runWidth 66000 227 n c p (runWidth_cert_66000) h h66000
                    have hw2 : 227 * 227 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                    have hmul : 3 * (227 * 227) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                    omega
                  · have hn66000 : n < 66000 := by omega
                    by_cases h56000 : 56000 ≤ n
                    · have hw := width_ge_of_runWidth 56000 210 n c p (runWidth_cert_56000) h h56000
                      have hw2 : 210 * 210 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                      have hmul : 3 * (210 * 210) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                      omega
                    · have hn56000 : n < 56000 := by omega
                      by_cases h48000 : 48000 ≤ n
                      · have hw := width_ge_of_runWidth 48000 196 n c p (runWidth_cert_48000) h h48000
                        have hw2 : 196 * 196 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                        have hmul : 3 * (196 * 196) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                        omega
                      · have hn48000 : n < 48000 := by omega
                        by_cases h40000 : 40000 ≤ n
                        · have hw := width_ge_of_runWidth 40000 180 n c p (by decide) h h40000
                          have hw2 : 180 * 180 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                          have hmul : 3 * (180 * 180) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                          omega
                        · have hn40000 : n < 40000 := by omega
                          by_cases h34000 : 34000 ≤ n
                          · have hw := width_ge_of_runWidth 34000 168 n c p (by decide) h h34000
                            have hw2 : 168 * 168 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                            have hmul : 3 * (168 * 168) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                            omega
                          · have hn34000 : n < 34000 := by omega
                            by_cases h30000 : 30000 ≤ n
                            · have hw := width_ge_of_runWidth 30000 159 n c p (by decide) h h30000
                              have hw2 : 159 * 159 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                              have hmul : 3 * (159 * 159) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                              omega
                            · have hn30000 : n < 30000 := by omega
                              by_cases h26000 : 26000 ≤ n
                              · have hw := width_ge_of_runWidth 26000 149 n c p (by decide) h h26000
                                have hw2 : 149 * 149 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                have hmul : 3 * (149 * 149) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                omega
                              · have hn26000 : n < 26000 := by omega
                                by_cases h20000 : 20000 ≤ n
                                · have hw := width_ge_of_runWidth 20000 133 n c p (by decide) h h20000
                                  have hw2 : 133 * 133 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                  have hmul : 3 * (133 * 133) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                  omega
                                · have hn20000 : n < 20000 := by omega
                                  by_cases h16000 : 16000 ≤ n
                                  · have hw := width_ge_of_runWidth 16000 120 n c p (by decide) h h16000
                                    have hw2 : 120 * 120 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                    have hmul : 3 * (120 * 120) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                    omega
                                  · have hn16000 : n < 16000 := by omega
                                    by_cases h12000 : 12000 ≤ n
                                    · have hw := width_ge_of_runWidth 12000 107 n c p (by decide) h h12000
                                      have hw2 : 107 * 107 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                      have hmul : 3 * (107 * 107) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                      omega
                                    · have hn12000 : n < 12000 := by omega
                                      by_cases h7826 : 7826 ≤ n
                                      · have hw := width_ge_of_runWidth 7826 90 n c p (by decide) h h7826
                                        have hw2 : 90 * 90 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                        have hmul : 3 * (90 * 90) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                        omega
                                      · have hn7826 : n < 7826 := by omega
                                        by_cases h5382 : 5382 ≤ n
                                        · have hw := width_ge_of_runWidth 5382 76 n c p (by decide) h h5382
                                          have hw2 : 76 * 76 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                          have hmul : 3 * (76 * 76) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                          omega
                                        · have hn5382 : n < 5382 := by omega
                                          by_cases h2890 : 2890 ≤ n
                                          · have hw := width_ge_of_runWidth 2890 60 n c p (by decide) h h2890
                                            have hw2 : 60 * 60 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                            have hmul : 3 * (60 * 60) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                            omega
                                          · have hn2890 : n < 2890 := by omega
                                            by_cases h1330 : 1330 ≤ n
                                            · have hw := width_ge_of_runWidth 1330 44 n c p (by decide) h h1330
                                              have hw2 : 44 * 44 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                              have hmul : 3 * (44 * 44) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                              omega
                                            · have hn1330 : n < 1330 := by omega
                                              by_cases h558 : 558 ≤ n
                                              · have hw := width_ge_of_runWidth 558 30 n c p (by decide) h h558
                                                have hw2 : 30 * 30 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                have hmul : 3 * (30 * 30) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                omega
                                              · have hn558 : n < 558 := by omega
                                                by_cases h509 : 509 ≤ n
                                                · have hw := width_ge_of_runWidth 509 29 n c p (by decide) h h509
                                                  have hw2 : 29 * 29 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                  have hmul : 3 * (29 * 29) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                  omega
                                                · have hn509 : n < 509 := by omega
                                                  by_cases h446 : 446 ≤ n
                                                  · have hw := width_ge_of_runWidth 446 28 n c p (by decide) h h446
                                                    have hw2 : 28 * 28 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                    have hmul : 3 * (28 * 28) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                    omega
                                                  · have hn446 : n < 446 := by omega
                                                    by_cases h403 : 403 ≤ n
                                                    · have hw := width_ge_of_runWidth 403 27 n c p (by decide) h h403
                                                      have hw2 : 27 * 27 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                      have hmul : 3 * (27 * 27) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                      omega
                                                    · have hn403 : n < 403 := by omega
                                                      by_cases h356 : 356 ≤ n
                                                      · have hw := width_ge_of_runWidth 356 26 n c p (by decide) h h356
                                                        have hw2 : 26 * 26 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                        have hmul : 3 * (26 * 26) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                        omega
                                                      · have hn356 : n < 356 := by omega
                                                        by_cases h319 : 319 ≤ n
                                                        · have hw := width_ge_of_runWidth 319 25 n c p (by decide) h h319
                                                          have hw2 : 25 * 25 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                          have hmul : 3 * (25 * 25) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                          omega
                                                        · have hn319 : n < 319 := by omega
                                                          by_cases h295 : 295 ≤ n
                                                          · have hw := width_ge_of_runWidth 295 24 n c p (by decide) h h295
                                                            have hw2 : 24 * 24 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                            have hmul : 3 * (24 * 24) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                            omega
                                                          · have hn295 : n < 295 := by omega
                                                            by_cases h294 : 294 ≤ n
                                                            · have hw := width_ge_of_runWidth 294 23 n c p (by decide) h h294
                                                              have hw2 : 23 * 23 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                              have hmul : 3 * (23 * 23) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                              omega
                                                            · have hn294 : n < 294 := by omega
                                                              by_cases h246 : 246 ≤ n
                                                              · have hw := width_ge_of_runWidth 246 22 n c p (by decide) h h246
                                                                have hw2 : 22 * 22 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                have hmul : 3 * (22 * 22) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                omega
                                                              · have hn246 : n < 246 := by omega
                                                                by_cases h215 : 215 ≤ n
                                                                · have hw := width_ge_of_runWidth 215 21 n c p (by decide) h h215
                                                                  have hw2 : 21 * 21 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                  have hmul : 3 * (21 * 21) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                  omega
                                                                · have hn215 : n < 215 := by omega
                                                                  by_cases h195 : 195 ≤ n
                                                                  · have hw := width_ge_of_runWidth 195 20 n c p (by decide) h h195
                                                                    have hw2 : 20 * 20 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                    have hmul : 3 * (20 * 20) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                    omega
                                                                  · have hn195 : n < 195 := by omega
                                                                    by_cases h194 : 194 ≤ n
                                                                    · have hw := width_ge_of_runWidth 194 19 n c p (by decide) h h194
                                                                      have hw2 : 19 * 19 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                      have hmul : 3 * (19 * 19) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                      omega
                                                                    · have hn194 : n < 194 := by omega
                                                                      by_cases h189 : 189 ≤ n
                                                                      · have hw := width_ge_of_runWidth 189 18 n c p (by decide) h h189
                                                                        have hw2 : 18 * 18 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                        have hmul : 3 * (18 * 18) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                        omega
                                                                      · have hn189 : n < 189 := by omega
                                                                        by_cases h188 : 188 ≤ n
                                                                        · have hw := width_ge_of_runWidth 188 17 n c p (by decide) h h188
                                                                          have hw2 : 17 * 17 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                          have hmul : 3 * (17 * 17) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                          omega
                                                                        · have hn188 : n < 188 := by omega
                                                                          by_cases h154 : 154 ≤ n
                                                                          · have hw := width_ge_of_runWidth 154 16 n c p (by decide) h h154
                                                                            have hw2 : 16 * 16 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                            have hmul : 3 * (16 * 16) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                            omega
                                                                          · have hn154 : n < 154 := by omega
                                                                            by_cases h129 : 129 ≤ n
                                                                            · have hw := width_ge_of_runWidth 129 15 n c p (by decide) h h129
                                                                              have hw2 : 15 * 15 ≤ c.width * c.width := Nat.mul_le_mul hw hw
                                                                              have hmul : 3 * (15 * 15) ≤ 3 * (c.width * c.width) := Nat.mul_le_mul_left 3 hw2
                                                                              omega
                                                                            · have hn129 : n < 129 := by omega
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
