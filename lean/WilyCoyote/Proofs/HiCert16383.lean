import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.HiCertificates
set_option maxRecDepth 100000000
set_option maxHeartbeats 1000000000
namespace WilyCoyote.Solved

theorem runHi_cert_16383 : runHi 16383 = 21 := by
  decide

end WilyCoyote.Solved
