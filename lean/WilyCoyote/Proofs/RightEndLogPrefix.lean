import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.RightEndStepMono
import WilyCoyote.Proofs.HiCertificates
import WilyCoyote.Proofs.HiCert2047
import WilyCoyote.Proofs.HiCert4095
import WilyCoyote.Proofs.HiCert8191
import WilyCoyote.Proofs.HiCert16383
import WilyCoyote.Proofs.HiCert32767
import WilyCoyote.Proofs.HiCert65535
namespace WilyCoyote.Solved
open Sym St

theorem log_upper_of_interval (n k m val : Nat) (c : Config) (p : Int)
    (hn : 1 ≤ n) (hnk : n ≤ k) (hlo : 2 ^ m ≤ n) (hhi : n < 2 ^ (m + 1))
    (hcert : runHi k = (val : Int)) (hpos : 0 < val) (hval : val ≤ 2 * m + 1)
    (hAt : At n c p) : c.hiCell p ≤ 2 * (Nat.log2 n : Int) + 1 := by
  obtain ⟨d, q, hdq⟩ := at_of_runHi_pos k val hcert hpos
  have hmono := hi_run_mono_between n k c p d q hAt hdq hnk
  have hcertv : d.hiCell q = (val : Int) := by
    unfold runHi at hcert
    rw [hdq] at hcert
    exact hcert
  have hloglo : m ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 hlo
  have hloghi : Nat.log2 n < m + 1 := (Nat.log2_lt (by omega)).2 hhi
  omega

theorem right_end_log_upper_prefix : ∀ n c p, At n c p → 1 ≤ n → n ≤ 65535 →
    c.hiCell p ≤ 2 * (Nat.log2 n : Int) + 1 := by
  intro n c p h hn hn1023
  by_cases h1 : n < 2
  · exact log_upper_of_interval n 1 0 1 c p hn (by omega) (by omega)
      (by simpa using h1) runHi_cert_1 (by decide) (by omega) h
  by_cases h2 : n < 4
  · exact log_upper_of_interval n 3 1 1 c p hn (by omega) (by omega)
      (by simpa using h2) runHi_cert_3 (by decide) (by omega) h
  by_cases h3 : n < 8
  · exact log_upper_of_interval n 7 2 3 c p hn (by omega) (by omega)
      (by simpa using h3) runHi_cert_7 (by decide) (by omega) h
  by_cases h4 : n < 16
  · exact log_upper_of_interval n 15 3 3 c p hn (by omega) (by omega)
      (by simpa using h4) runHi_cert_15 (by decide) (by omega) h
  by_cases h5 : n < 32
  · exact log_upper_of_interval n 31 4 7 c p hn (by omega) (by omega)
      (by simpa using h5) runHi_cert_31 (by decide) (by omega) h
  by_cases h6 : n < 64
  · exact log_upper_of_interval n 63 5 7 c p hn (by omega) (by omega)
      (by simpa using h6) runHi_cert_63 (by decide) (by omega) h
  by_cases h7 : n < 128
  · exact log_upper_of_interval n 127 6 7 c p hn (by omega) (by omega)
      (by simpa using h7) runHi_cert_127 (by decide) (by omega) h
  by_cases h8 : n < 256
  · exact log_upper_of_interval n 255 7 11 c p hn (by omega) (by omega)
      (by simpa using h8) runHi_cert_255 (by decide) (by omega) h
  by_cases h9 : n < 512
  · exact log_upper_of_interval n 511 8 13 c p hn (by omega) (by omega)
      (by simpa using h9) runHi_cert_511 (by decide) (by omega) h
  by_cases h10 : n < 1024
  · exact log_upper_of_interval n 1023 9 17 c p hn (by omega) (by omega)
      (by simpa using h10) runHi_cert_1023 (by decide) (by omega) h
  by_cases h11 : n < 2048
  · exact log_upper_of_interval n 2047 10 19 c p hn (by omega) (by omega)
      (by simpa using h11) runHi_cert_2047 (by decide) (by omega) h
  by_cases h12 : n < 4096
  · exact log_upper_of_interval n 4095 11 19 c p hn (by omega) (by omega)
      (by simpa using h12) runHi_cert_4095 (by decide) (by omega) h
  by_cases h13 : n < 8192
  · exact log_upper_of_interval n 8191 12 21 c p hn (by omega) (by omega)
      (by simpa using h13) runHi_cert_8191 (by decide) (by omega) h
  by_cases h14 : n < 16384
  · exact log_upper_of_interval n 16383 13 21 c p hn (by omega) (by omega)
      (by simpa using h14) runHi_cert_16383 (by decide) (by omega) h
  by_cases h15 : n < 32768
  · exact log_upper_of_interval n 32767 14 21 c p hn (by omega) (by omega)
      (by simpa using h15) runHi_cert_32767 (by decide) (by omega) h
  by_cases h16 : n < 65536
  · exact log_upper_of_interval n 65535 15 21 c p hn (by omega) (by omega)
      (by simpa using h16) runHi_cert_65535 (by decide) (by omega) h
  omega
end WilyCoyote.Solved
