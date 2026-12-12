import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.LeftRegionAlternates
namespace WilyCoyote.Solved
open Sym St Dir

theorem hiCell_move_ge (c : Config) (p : Int) (w : Sym) (d : Dir) (q : St) :
    c.hiCell p ≤ (move c w d q).hiCell
      (match d with | .L => p - 1 | .R => p + 1) := by
  rcases c with ⟨st, l, x, r⟩
  cases d with
  | L =>
    cases l with
    | nil => simp [Config.hiCell, move] <;> omega
    | cons x l => simp [Config.hiCell, move] <;> omega
  | R =>
    cases r with
    | nil => simp [Config.hiCell, move] <;> omega
    | cons x r => simp [Config.hiCell, move] <;> omega

theorem hi_stepP_ge (c d : Config) (p q : Int)
    (h : stepP (c, p) = some (d, q)) : c.hiCell p ≤ d.hiCell q := by
  unfold stepP at h
  cases hc : coyote c.state c.head with
  | none => simp [hc] at h
  | some r =>
    simp [hc] at h
    rcases h with ⟨rfl, rfl⟩
    exact hiCell_move_ge c p r.write r.dir r.next

theorem hi_runP_mono_from : ∀ k (e : Config) (r : Int) (d : Config) (q : Int),
    runP k (e, r) = some (d, q) → e.hiCell r ≤ d.hiCell q := by
  intro k
  induction k with
  | zero =>
    intro e r d q h
    simp [runP] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | succ k ih =>
    intro e r d q h
    rw [runP_succ_last] at h
    cases hk : runP k (e, r) with
    | none => simp [hk] at h
    | some b =>
      simp only [hk, Option.bind_some] at h
      rcases b with ⟨f, s⟩
      have h1 := ih e r f s hk
      have h2 := hi_stepP_ge f d s q h
      omega

theorem hi_run_mono_between : ∀ n m (c : Config) (p : Int) (d : Config) (q : Int),
    At n c p → At m d q → n ≤ m → c.hiCell p ≤ d.hiCell q := by
  intro n m c p d q hn hm hnm
  let k := m - n
  have hnk : n + k = m := by omega
  have hm' : runP (n + k) (init, 0) = some (d, q) := by
    rw [hnk]
    exact hm
  obtain ⟨e, r, he, hk⟩ := runP_split n k (init, 0) d q hm'
  have heq := at_unique n c p e r hn he
  rcases heq with ⟨rfl, rfl⟩
  exact hi_runP_mono_from k c p d q hk

end WilyCoyote.Solved

