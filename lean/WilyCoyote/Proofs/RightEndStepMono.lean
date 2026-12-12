import WilyCoyote.Targets
import WilyCoyote.Lemmas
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

end WilyCoyote.Solved
