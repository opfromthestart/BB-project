import WilyCoyote.Targets
import WilyCoyote.Lemmas
set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
namespace WilyCoyote.Solved

def runHi (k : Nat) : Int :=
  match runP k (init, 0) with
  | some (c, p) => c.hiCell p
  | none => 0

theorem runHi_cert_1 : runHi 1 = 1 := by decide
theorem runHi_cert_3 : runHi 3 = 1 := by decide
theorem runHi_cert_7 : runHi 7 = 3 := by decide
theorem runHi_cert_15 : runHi 15 = 3 := by decide
theorem runHi_cert_31 : runHi 31 = 7 := by decide
theorem runHi_cert_63 : runHi 63 = 7 := by decide
theorem runHi_cert_127 : runHi 127 = 7 := by decide
theorem runHi_cert_255 : runHi 255 = 11 := by decide
theorem runHi_cert_511 : runHi 511 = 13 := by decide
theorem runHi_cert_1023 : runHi 1023 = 17 := by decide

theorem at_of_runHi_pos (k val : Nat) (hcert : runHi k = (val : Int)) (hpos : 0 < val) :
    ∃ c p, At k c p := by
  unfold runHi at hcert
  cases h : runP k (init, 0) with
  | none => simp [h] at hcert; omega
  | some cp => exact ⟨cp.1, cp.2, h⟩

end WilyCoyote.Solved
