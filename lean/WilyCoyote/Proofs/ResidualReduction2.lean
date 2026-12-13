import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.DeepResidualReduction
import WilyCoyote.Proofs.SplitResidualReduction
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
import WilyCoyote.Proofs.AdCycle
import WilyCoyote.Proofs.PatternFreeDeadcopySafe
import WilyCoyote.Proofs.SmallPrefixSafe
import WilyCoyote.Proofs.SmallPrefixSafe2
import WilyCoyote.Proofs.PatternFreeDischarge
/-!
# The split residual reduced to two explicit `tickIter` facts

After the word-level discharges of the preceding files, the safety of
deadcopy ticks of counter words reduces to two explicit facts about
`tickIter` words, packaged here as hypotheses of the orbit induction:

- `Hpat`: pattern-ful deadcopy ticks of `tickIter` words are safe. (The
  output fold already died inside the alive prefix; transferring that to
  the C-adjusted fold is false for arbitrary words — 23 counterexamples
  of length ≤ 11 — but holds on the orbit in all observed straddle
  cases, whose first death patterns occur at cell indices 1, 3, 5, 9,
  17.)
- `Hfree`: the two remaining pattern-free shapes are safe on the orbit:
  `|p| = 4` (never observed in 200,000 ticks), and `p = [s1, s1]` with
  `x = s2` and `t` not starting `[s2, s2]` (region fold ending at `3`
  on the orbit, with hit depths 7–41).

`tickIter_safe_of_assumptions` replays the round-7 induction: extending
ticks by length, deadcopy ticks by the case split above — pattern-ful
by `Hpat`; pattern-free by parity (`pattern_free_deadcopy_even` excludes
odd lengths), the `|p| ≥ 6` live-fold discharge, and the `|p| = 2`
region discharges, with `|p| = 4` and the `t = s2 :: s1 :: ·` tails
delegated to `Hfree`. `counterSafe_of_assumptions` then gives
`CounterSafe` (WC-112) from `Hpat` and `Hfree` alone, via the proved
bridges.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The orbit induction from the two remaining `tickIter` facts. -/
theorem tickIter_safe_of_assumptions
    (Hpat : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (adRun 0 0 p).2 = 3 →
      ¬ Dangerous (tickWord (tickIter n)))
    (Hfree : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (adRun 0 0 p).2 ≠ 3 →
      (p.length = 4 ∨ (p = [s1, s1] ∧ x = s2 ∧ ¬ ∃ t', t = s2 :: s2 :: t')) →
      ¬ Dangerous (tickWord (tickIter n)))
    (n : Nat) :
    Counter (tickIter n) ∧ ¬ Dangerous (tickIter n) ∧ tickIter n ≠ [] ∧
      (∃ r, tickIter n = s1 :: r) := by
  induction n with
  | zero =>
    refine ⟨Counter.start, ?_, by simp [tickIter], ⟨[s2, s2], rfl⟩⟩
    simp [tickIter, Dangerous, dangerRun, dangerStep]
  | succ n ih =>
    obtain ⟨hc, hnd, hne, hhead⟩ := ih
    have hz : ∀ z ∈ tickIter n, z ≠ s0 := CounterZeroFree _ hc
    have htick : Tick (tickIter n) (tickIter (n + 1)) :=
      ⟨visitWord (tickIter n), VisitWordCorrect _ hz hnd, rfl⟩
    have hcounter : Counter (tickIter (n + 1)) := Counter.tick hc htick
    have hfoldne : (tickIter n).foldl dangerStep 0 ≠ 2 := by
      intro hf
      exact hnd hf
    have hsafe : ¬ Dangerous (tickIter (n + 1)) := by
      show ¬ Dangerous (tickWord (tickIter n))
      cases visitAux_ending_cases 0 (tickIter n) hne with
      | inl hext =>
        exact not_dangerous_tickWord_of_length_gt (tickIter n) hne hext
      | inr hrest =>
        cases hrest with
        | inl hdc =>
          obtain ⟨p, y, x, t, hw', halive, hdeath⟩ := hdc
          by_cases hpat : (adRun 0 0 p).2 = 3
          · exact Hpat n p y x t hw' halive hdeath hpat
          · -- pattern-free deadcopy tick
            have hz' : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
              intro z hzmem
              apply hz
              rw [hw']
              exact hzmem
            have hplen : 2 ≤ p.length := by
              by_cases hge : 2 ≤ p.length
              · exact hge
              · exfalso
                have hy0 : y ≠ s0 := hz' y (by simp)
                match p, hw', hdeath with
                | [], _, hdeath =>
                  simp only [List.foldl_nil] at hdeath
                  cases y with
                  | s0 => exact hy0 rfl
                  | s1 => simp [dangerStep] at hdeath
                  | s2 => simp [dangerStep] at hdeath
                | [z], hw', hdeath =>
                  obtain ⟨r, hr⟩ := hhead
                  have hz1 : z = s1 := by
                    rw [hr] at hw'
                    simp at hw'
                    exact hw'.1.symm
                  subst hz1
                  simp only [List.foldl_cons, List.foldl_nil] at hdeath
                  have h1 : dangerStep 0 s1 = 1 := rfl
                  rw [h1] at hdeath
                  cases y with
                  | s0 => exact hy0 rfl
                  | s1 => simp [dangerStep] at hdeath
                  | s2 => simp [dangerStep] at hdeath
                | _ :: _ :: _, _, _ => simp at hge
            have hphead : ∃ r, p = s1 :: r := by
              obtain ⟨r, hr⟩ := hhead
              cases p with
              | nil => simp at hplen
              | cons z p' =>
                have hz1 : z = s1 := by
                  rw [hr] at hw'
                  simp at hw'
                  exact hw'.1.symm
                subst hz1
                exact ⟨p', rfl⟩
            have hstart : ∃ r, p = s1 :: s1 :: r :=
              pattern_free_prefix_one_one p
                (fun z hzmem => hz' z (by simp [hzmem])) halive hpat hphead hplen
            have hpar : p.length % 2 = 0 := by
              have heven := pattern_free_deadcopy_even p y x t hz' halive
                hdeath hpat hstart
              exact heven.1
            rw [hw']
            by_cases h4 : p.length = 4
            · have hfree := Hfree n p y x t hw' halive hdeath hpat (Or.inl h4)
              rwa [hw'] at hfree
            · by_cases hge6 : 6 ≤ p.length
              · exact not_dangerous_of_deadcopy_pattern_free p y x t hz'
                  halive hdeath hpat hstart (Or.inl hge6)
              · -- |p| = 2, so p = [s1, s1]
                have hp2 : p = [s1, s1] := by
                  obtain ⟨r, hr⟩ := hstart
                  have : r.length = 0 := by
                    have hlen : p.length = r.length + 2 := by rw [hr]; simp
                    omega
                  cases r with
                  | nil => rw [hr]
                  | cons z r => simp at this
                subst hp2
                cases x with
                | s0 => exact absurd rfl (hz' s0 (by simp))
                | s1 =>
                  exact not_dangerous_of_deadcopy_pattern_free [s1, s1] y s1 t hz'
                    halive hdeath hpat hstart
                    (Or.inr ⟨rfl, Or.inl rfl⟩)
                | s2 =>
                  by_cases ht22 : ∃ t', t = s2 :: s2 :: t'
                  · exact not_dangerous_of_deadcopy_pattern_free [s1, s1] y s2 t hz'
                      halive hdeath hpat hstart
                      (Or.inr ⟨rfl, Or.inr ⟨rfl, ht22⟩⟩)
                  · have hfree := Hfree n [s1, s1] y s2 t hw' halive hdeath hpat
                      (Or.inr ⟨rfl, rfl, ht22⟩)
                    rwa [hw'] at hfree
        | inr hfold =>
          exfalso
          exact hnd hfold
    have hne' : tickIter (n + 1) ≠ [] := by
      intro hnil
      have hfold : (tickIter n).foldl dangerStep 0 = 2 := by
        have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
        rw [h2] at hnil
        exact tickWord_eq_nil_imp (tickIter n) hne hnil
      exact hnd hfold
    have hhead' : ∃ r, tickIter (n + 1) = s1 :: r :=
      tickWord_head_s1 (tickIter n) hne hfoldne
    exact ⟨hcounter, hsafe, hne', hhead'⟩

/-- `CounterSafe` (WC-112) from the two remaining `tickIter` facts, via
the proved bridges. -/
theorem counterSafe_of_assumptions
    (Hpat : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (adRun 0 0 p).2 = 3 →
      ¬ Dangerous (tickWord (tickIter n)))
    (Hfree : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (adRun 0 0 p).2 ≠ 3 →
      (p.length = 4 ∨ (p = [s1, s1] ∧ x = s2 ∧ ¬ ∃ t', t = s2 :: s2 :: t')) →
      ¬ Dangerous (tickWord (tickIter n))) :
    Targets.CounterSafe :=
  CounterSafeFromIterates VisitWordCorrect
    (fun n => (tickIter_safe_of_assumptions Hpat Hfree n).2.1)

end WilyCoyote.Solved
