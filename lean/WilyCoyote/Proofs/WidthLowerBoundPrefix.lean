import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.GrowsFromParts
import WilyCoyote.Proofs.WidthLowerBoundSmall
namespace WilyCoyote.Solved
open Sym St

theorem width_lower_bound_prefix : ∀ n c, run coyote n init = some c →
    n ≤ 170353 → 2 * n ≤ 3 * c.width ^ 2 := by
  intro n c h hn
  obtain ⟨p, hp⟩ := runP_of_run n init c 0 h
  exact width_lower_bound_small_at n c p hp hn
end WilyCoyote.Solved
