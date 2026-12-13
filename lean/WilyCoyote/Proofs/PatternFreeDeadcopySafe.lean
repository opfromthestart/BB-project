import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
import WilyCoyote.Proofs.AdCycle
/-!
# Pattern-free deadcopy prefixes of length at least six are safe

Let `p` be a pattern-free alive prefix (output fold never dies) of a
deadcopy tick, starting with `[s1, s1]`. By the forced 2-cycle of
`AdCycle`, long pattern-free prefixes begin with the forced alternation
`[s1, s1, s1, s2, s1, s2]`, whose live outputs begin
`[s2, s1, s2, s1, s2, s1]`. The C-adjusted live-output fold over the
first cells is `0 → 1 → 1 → 1 → 2 → 3`, hitting `3` already inside the
live part; by `not_dangerous_tickWord_of_deadcopy_live_hits` the tick is
safe, whatever the copied region is.

Exhaustive checking over all zero-free words of length ≤ 11 confirms the
bound is sharp in the word-level sense: pattern-free deadcopy ticks can
still be dangerous for `|p| ∈ {2, 4}` (e.g. `[s1,s1] ++ [s2,s2,s2]`-shaped
outputs), while no counterexamples occur for `|p| ≥ 5` (length 5 being
vacuous for zero-free death by parity). Discharging the `|p| ∈ {2, 4}`
cases for counter ticks needs the tail structure of the previous tick
and remains open.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- From transducer state `(2, 0)`, an `s2` continuation kills `a` and an
`s1` continuation (after the forced `s2` from `(0, 2)`) ... packaged as:
the first cell after `[s1, s1]` in a pattern-free alive word is `s1`,
the second is `s2`, and so on. This lemma extracts the forced prefix
`[s1, s1, s1, s2, s1, s2]` from the hypotheses. -/
theorem pattern_free_prefix_six (p : List Sym)
    (hw : ∀ z ∈ p, z ≠ s0) (halive : AliveFrom 0 p)
    (hd : (adRun 0 0 p).2 ≠ 3)
    (hstart : ∃ r, p = s1 :: s1 :: r) (hlen : 6 ≤ p.length) :
    ∃ r, p = s1 :: s1 :: s1 :: s2 :: s1 :: s2 :: r := by
  obtain ⟨r, hr⟩ := hstart
  -- helper: if a prefix w₀ of p has (adRun 0 0 w₀).2 = 3 then contradiction
  have habsorb : ∀ (w₀ v : List Sym), p = w₀ ++ v → (adRun 0 0 w₀).2 = 3 → False := by
    intro w₀ v hpw h3
    apply hd
    rw [hpw]
    exact adRun_snd_eq_three_of_prefix 0 0 w₀ v h3
  have hrlen : 4 ≤ r.length := by
    have : p.length = r.length + 2 := by rw [hr]; simp
    omega
  -- r = z1 :: r1
  cases r with
  | nil => simp at hrlen
  | cons z1 r1 =>
    cases z1 with
    | s0 => exact absurd rfl (hw s0 (by rw [hr]; simp))
    | s1 =>
      -- now state (0, 2); next cell must be s2 (s1 kills the output fold)
      cases r1 with
      | nil => simp at hrlen
      | cons z2 r2 =>
        cases z2 with
        | s0 => exact absurd rfl (hw s0 (by rw [hr]; simp))
        | s2 =>
          -- state (2, 0) again; next cell must be s1 (s2 kills a)
          cases r2 with
          | nil => simp at hrlen
          | cons z3 r3 =>
            cases z3 with
            | s0 => exact absurd rfl (hw s0 (by rw [hr]; simp))
            | s2 =>
              exfalso
              have hal := halive
              rw [hr] at hal
              obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 s1 (s1 :: s1 :: s2 :: s2 :: r3) hal
              obtain ⟨-, h2⟩ := aliveFrom_cons_inv 1 s1 (s1 :: s2 :: s2 :: r3) h1
              obtain ⟨h3le, h3⟩ := aliveFrom_cons_inv 2 s1 (s2 :: s2 :: r3) h2
              obtain ⟨h4le, h4⟩ := aliveFrom_cons_inv 0 s2 (s2 :: r3) h3
              obtain ⟨h5le, h5⟩ := aliveFrom_cons_inv 2 s2 r3 h4
              simp [dangerStep] at h5le
            | s1 =>
              -- state (0, 2); next cell must be s2
              cases r3 with
              | nil => simp at hrlen
              | cons z4 r4 =>
                cases z4 with
                | s0 => exact absurd rfl (hw s0 (by rw [hr]; simp))
                | s1 =>
                  exfalso
                  apply habsorb [s1, s1, s1, s2, s1, s1] r4
                  · rw [hr]; rfl
                  · simp [adRun, adStep, dangerStep, scanMid, flipSym]
                | s2 => exact ⟨r4, by rw [hr]⟩
        | s1 =>
          exfalso
          apply habsorb [s1, s1, s1, s1] r2
          · rw [hr]; rfl
          · simp [adRun, adStep, dangerStep, scanMid, flipSym]
    | s2 =>
      exfalso
      have hal := halive
      rw [hr] at hal
      obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 s1 (s1 :: s2 :: r1) hal
      obtain ⟨-, h2⟩ := aliveFrom_cons_inv 1 s1 (s2 :: r1) h1
      obtain ⟨h3le, h3⟩ := aliveFrom_cons_inv 2 s2 r1 h2
      simp [dangerStep] at h3le

/-- Deadcopy safety for pattern-free alive prefixes of length at least
six: the C-adjusted live fold hits `3` inside the live part. -/
theorem not_dangerous_of_deadcopy_pattern_free_ge6 (p : List Sym) (y x : Sym)
    (t : List Sym)
    (hw : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3)
    (hd : (adRun 0 0 p).2 ≠ 3)
    (hlen : 6 ≤ p.length)
    (hstart : ∃ r, p = s1 :: s1 :: r) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  have hz : ∀ z ∈ p, z ≠ s0 := fun z hzmem => hw z (by simp [hzmem])
  obtain ⟨r, hr⟩ := pattern_free_prefix_six p hz halive hd hstart hlen
  apply not_dangerous_tickWord_of_deadcopy_live_hits p y x t s2 s1
    ([s2, s1, s2, s1] ++ (scanMids 2 r).map flipSym) [s2, s1, s2]
    ([s1] ++ (scanMids 2 r).map flipSym) halive hdeath
  · -- (scanMids 0 p).map flipSym = s1 :: s1 :: O'
    have hfold : ([s1, s1, s1, s2, s1, s2] : List Sym).foldl dangerStep 0 = 2 := by
      simp [dangerStep]
    have hscan : scanMids 0 ([s1, s1, s1, s2, s1, s2] : List Sym) =
        [s1, s2, s1, s2, s1, s2] := by
      simp [scanMids, dangerStep, scanMid, flipSym]
    have hr' : p = [s1, s1, s1, s2, s1, s2] ++ r := hr
    rw [hr', scanMids_append, hfold, hscan]
    simp [List.map_append, flipSym, List.append_assoc]
  · rfl
  · -- fold over [s2, s1, s2] from dangerStep 1 (flipSym s1) = 1 hits 3
    simp [dangerStep, flipSym]

end WilyCoyote.Solved
