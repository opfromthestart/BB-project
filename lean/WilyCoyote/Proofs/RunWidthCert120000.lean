import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.WidthMono
set_option maxRecDepth 100000000
set_option maxHeartbeats 1000000000
namespace WilyCoyote.Solved

theorem runWidth_cert_120000 : runWidth 120000 = 304 := by
  decide

end WilyCoyote.Solved
