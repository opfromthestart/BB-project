import WilyCoyote.Targets
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.LeftRegionAlternates
/-!
# Width monotonicity helper

The visited width `c.width = c.left.length + 1 + c.right.length` never
decreases, increases by at most one per Coyote step, and is therefore at most
`n + 1` after `n` steps. Useful for the square-root law (WC-079/WC-080).

Contributed by an AI agent (DeepSeek Harness; model qwen4-35b-a3b) for @opfromthestart.
-/

namespace WilyCoyote.Solved
open Sym St

private theorem width_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.width ≤ c'.width := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.width] <;> omega

private theorem width_step_le_one (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c'.width ≤ c.width + 1 := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp [Config.width] <;> omega

theorem width_run_le : ∀ n c p, At n c p → c.width ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, Config.width]
  | succ k ih =>
      intro c p h
      unfold At at h
      rw [runP_succ_last] at h
      cases hk : runP k (init, 0) with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          rcases b with ⟨c', p'⟩
          have hb := ih c' p' hk
          have hs := width_step_le_one c' c p' p h
          omega

private def lo' (c : Config) (p : Int) : Int := p - (c.left.length : Int)

theorem width_eq_span (c : Config) (p : Int) :
    (c.width : Int) = c.hiCell p - lo' c p + 1 := by
  simp [Config.width, Config.hiCell, lo']
  omega

private theorem width_stepP_ge (c d : Config) (p q : Int)
    (h : stepP (c, p) = some (d, q)) : c.width ≤ d.width := by
  rcases c with ⟨s, l, x, r⟩
  rcases d with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hpq⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    simp [Config.width]
    try omega

theorem width_runP_ge : ∀ k c p d q, runP k (c, p) = some (d, q) → c.width ≤ d.width := by
  intro k
  induction k with
  | zero =>
      intro c p d q h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      omega
  | succ k ih =>
      intro c p d q h
      rw [runP_succ_last] at h
      cases hk : runP k (c, p) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨e, r⟩
          simp only [hk, Option.bind_some] at h
          have hle := ih c p e r hk
          exact Nat.le_trans hle (width_stepP_ge e d r q h)

private theorem width_stepP_le_one (c d : Config) (p q : Int)
    (h : stepP (c, p) = some (d, q)) : d.width ≤ c.width + 1 := by
  rcases c with ⟨s, l, x, r⟩
  rcases d with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move, Config.width] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hpq⟩
    rcases hcfg with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    simp [Config.width]
    try omega

theorem width_runP_le_add : ∀ m c p d q, runP m (c, p) = some (d, q) →
    d.width ≤ c.width + m := by
  intro m
  induction m with
  | zero =>
      intro c p d q h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      omega
  | succ m ih =>
      intro c p d q h
      rw [runP_succ_last] at h
      cases hk : runP m (c, p) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨e, r⟩
          simp only [hk, Option.bind_some] at h
          have hle := ih c p e r hk
          have hstep := width_stepP_le_one e d r q h
          omega

theorem width_ge_three_at : ∀ n c p, At n c p → 3 ≤ n → 3 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 3 + (n - 3) = n := by omega
  rcases runP_split 3 (n - 3) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd3 : runP 3 (init, 0) = some (⟨A, [], s0, s2 :: s2 :: []⟩, -1) := by
    simp [runP, stepP, coyote, move, init]
  rw [hd3] at hd
  cases hd
  have hge := width_runP_ge (n - 3) ⟨A, [], s0, s2 :: s2 :: []⟩ (-1) c p hrest
  simp [Config.width] at hge
  exact hge

theorem width_ge_four_at : ∀ n c p, At n c p → 6 ≤ n → 4 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 6 + (n - 6) = n := by omega
  rcases runP_split 6 (n - 6) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd6 : runP 6 (init, 0) = some (⟨A, s2 :: s2 :: s1 :: [], s0, []⟩, 2) := by
    simp [runP, stepP, coyote, move, init]
  rw [hd6] at hd
  cases hd
  have hge := width_runP_ge (n - 6) ⟨A, s2 :: s2 :: s1 :: [], s0, []⟩ 2 c p hrest
  exact hge

theorem width_ge_five_at : ∀ n c p, At n c p → 7 ≤ n → 5 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 7 + (n - 7) = n := by omega
  rcases runP_split 7 (n - 7) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd7 : runP 7 (init, 0) = some (⟨B, s1 :: s2 :: s2 :: s1 :: [], s0, []⟩, 3) := by
    simp [runP, stepP, coyote, move, init]
  rw [hd7] at hd
  cases hd
  have hge := width_runP_ge (n - 7) ⟨B, s1 :: s2 :: s2 :: s1 :: [], s0, []⟩ 3 c p hrest
  exact hge

theorem width_ge_six_at : ∀ n c p, At n c p → 17 ≤ n → 6 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 17 + (n - 17) = n := by omega
  rcases runP_split 17 (n - 17) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd17 : runP 17 (init, 0) = some (⟨B, s1 :: s2 :: s1 :: [], s1, s2 :: s2 :: []⟩, 1) := by
    simp [runP, stepP, coyote, move, init]
  rw [hd17] at hd
  cases hd
  have hge := width_runP_ge (n - 17) ⟨B, s1 :: s2 :: s1 :: [], s1, s2 :: s2 :: []⟩ 1 c p hrest
  exact hge

theorem width_ge_seven_at : ∀ n c p, At n c p → 24 ≤ n → 7 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 24 + (n - 24) = n := by omega
  rcases runP_split 24 (n - 24) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd24 : runP 24 (init, 0) = some (⟨A, s0 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩, 4) := by
    decide
  rw [hd24] at hd
  cases hd
  have hge := width_runP_ge (n - 24) ⟨A, s0 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩ 4 c p hrest
  exact hge

theorem width_ge_eight_at : ∀ n c p, At n c p → 25 ≤ n → 8 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 25 + (n - 25) = n := by omega
  rcases runP_split 25 (n - 25) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd25 : runP 25 (init, 0) = some (⟨B, s1 :: s0 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩, 5) := by
    decide
  rw [hd25] at hd
  cases hd
  have hge := width_runP_ge (n - 25) ⟨B, s1 :: s0 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩ 5 c p hrest
  exact hge

def widthThreshold : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | 6 => 17
  | 7 => 24
  | 8 => 25
  | 9 => 30
  | _ + 10 => 0

theorem width_ge_nine_at : ∀ n c p, At n c p → 30 ≤ n → 9 ≤ c.width := by
  intro n c p h hn
  unfold At at h
  have hdecomp : 30 + (n - 30) = n := by omega
  rcases runP_split 30 (n - 30) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hd30 : runP 30 (init, 0) = some (⟨A, s2 :: s2 :: s1 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩, 6) := by
    decide
  rw [hd30] at hd
  cases hd
  have hge := width_runP_ge (n - 30) ⟨A, s2 :: s2 :: s1 :: s1 :: s1 :: s1 :: s2 :: s1 :: [], s0, []⟩ 6 c p hrest
  exact hge

theorem width_ge_of_le_nine : ∀ w n c p, w ≤ 9 → widthThreshold w ≤ n →
    At n c p → w ≤ c.width := by
  intro w n c p hw hn hat
  have hc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hcfg : runP 1 (init, 0) = some (⟨B, [s1], s0, []⟩, 1) := by decide
    unfold At at hat
    have hn1 : 1 ≤ n := by simpa [widthThreshold] using hn
    have hdecomp : 1 + (n - 1) = n := by omega
    rcases runP_split 1 (n - 1) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
    rw [hcfg] at hd
    cases hd
    have hge := width_runP_ge (n - 1) ⟨B, [s1], s0, []⟩ 1 c p hrest
    exact Nat.le_trans (by omega : 1 ≤ 2) hge
  · exact Nat.le_trans (by omega : 2 ≤ 3) (width_ge_three_at n c p hat (by simpa [widthThreshold] using hn))
  · exact width_ge_three_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_four_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_five_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_six_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_seven_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_eight_at n c p hat (by simpa [widthThreshold] using hn)
  · exact width_ge_nine_at n c p hat (by simpa [widthThreshold] using hn)

def runWidth (k : Nat) : Nat := match runP k (init, 0) with
  | some (c, _) => c.width
  | none => 0

theorem width_ge_of_runWidth (k w n : Nat) (c : Config) (p : Int) (hkw : runWidth k = w)
    (h : At n c p) (hkn : k ≤ n) : w ≤ c.width := by
  unfold At at h
  have hdecomp : k + (n - k) = n := by omega
  rcases runP_split k (n - k) (init, 0) c p (by rwa [hdecomp]) with ⟨d, q, hd, hrest⟩
  have hwd : runWidth k = d.width := by
    unfold runWidth
    rw [hd]
  have hdw : d.width = w := by
    rw [← hwd]
    exact hkw
  have hge := width_runP_ge (n - k) d q c p hrest
  omega

end WilyCoyote.Solved
