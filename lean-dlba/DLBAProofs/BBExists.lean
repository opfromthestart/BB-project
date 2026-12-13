import DLBAParity.Lemmas
import DLBAProofs.BBExistsFromBound
import DLBAProofs.HaltBound
/-!
# DP-002 `BBExists`: the busy beaver value exists for every `n ≥ 1`

Follows from the configuration-count bound (`HaltBound`, DP-001) through the
bridge (`BBExistsFromBound`, DP-003): some machine halts at once, and the
bound caps all halting times, so the greatest halting time is the busy
beaver value.

Machine facts originate from the Busy Beaver Challenge community
(https://gamer6969795.github.io/BB-project/).
-/

namespace DLBAParity.Solved

theorem BBExists : DLBAParity.Targets.BBExists :=
  DLBAParity.Solved.BBExistsFromBound DLBAParity.Solved.HaltBound

end DLBAParity.Solved
