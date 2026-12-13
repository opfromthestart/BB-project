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
import WilyCoyote.Proofs.ResidualReduction2
/-!
# Pattern-free through five cells implies the adjusted fold is already dead

Joint simulation of the raw output fold (`d`) and the C-adjusted output
fold (the one in `not_dangerous_tickWord_of_deadcopy_live_hits`) along a
zero-free alive word: after two pattern-free cells the joint state
`(a, d_raw, d_adj)` is `(0, 1, 2)` or `(2, 0, 1)`, and any
pattern-free alive continuation reaches `d_adj = 3` within three more
cells. In fact there are only three zero-free pattern-free alive words
of length five — `[s1,s1,s1,s2,s1]`, `[s2,s1,s1,s2,s1]` and
`[s2,s1,s1,s2,s2]` — and in each the adjusted fold hits `3`.

Consequence: pattern-ful deadcopy ticks whose first death pattern
occurs at cell index ≥ 5 are safe, by the live-part criterion. This
discharges the pattern-ful hypothesis `Hpat` of `ResidualReduction2`
for late patterns; the remaining pattern positions are 1 and 3.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- If the alive prefix is pattern-free through its first five cells,
the C-adjusted live fold hits `3` within those cells. -/
theorem adjusted_fold_hits_of_pattern_free_five (p : List Sym) (o1 o2 : Sym)
    (O' : List Sym)
    (halive : AliveFrom 0 p) (hz : ∀ z ∈ p, z ≠ s0)
    (hO : (scanMids 0 p).map flipSym = o1 :: o2 :: O')
    (hlen : 5 ≤ p.length)
    (hpf : (adRun 0 0 (p.take 5)).2 ≠ 3) :
    ∃ pre post, O' = pre ++ post ∧
      (pre.foldl dangerStep (dangerStep 1 (flipSym o2))) = 3 := by
  obtain ⟨c0, c1, c2, c3, c4, rest, rfl⟩ :
      ∃ c0 c1 c2 c3 c4 rest, p = c0 :: c1 :: c2 :: c3 :: c4 :: rest := by
    cases p with
    | nil => simp at hlen
    | cons c0 p =>
      cases p with
      | nil => simp at hlen
      | cons c1 p =>
        cases p with
        | nil => simp at hlen
        | cons c2 p =>
          cases p with
          | nil => simp at hlen
          | cons c3 p =>
            cases p with
            | nil => simp at hlen
            | cons c4 rest => exact ⟨c0, c1, c2, c3, c4, rest, rfl⟩
  have htake : (c0 :: c1 :: c2 :: c3 :: c4 :: rest).take 5 = [c0, c1, c2, c3, c4] := rfl
  rw [htake] at hpf
  obtain ⟨hle0, h1⟩ := aliveFrom_cons_inv 0 c0 (c1 :: c2 :: c3 :: c4 :: rest) halive
  obtain ⟨hle1, h2⟩ := aliveFrom_cons_inv (dangerStep 0 c0) c1 (c2 :: c3 :: c4 :: rest) h1
  obtain ⟨hle2, h3⟩ := aliveFrom_cons_inv (dangerStep (dangerStep 0 c0) c1) c2
    (c3 :: c4 :: rest) h2
  obtain ⟨hle3, h4⟩ := aliveFrom_cons_inv
    (dangerStep (dangerStep (dangerStep 0 c0) c1) c2) c3 (c4 :: rest) h3
  obtain ⟨hle4, h5⟩ := aliveFrom_cons_inv
    (dangerStep (dangerStep (dangerStep (dangerStep 0 c0) c1) c2) c3) c4 rest h4
  have hc0 : c0 ≠ s0 := hz c0 (by simp)
  have hc1 : c1 ≠ s0 := hz c1 (by simp)
  have hc2 : c2 ≠ s0 := hz c2 (by simp)
  have hc3 : c3 ≠ s0 := hz c3 (by simp)
  have hc4 : c4 ≠ s0 := hz c4 (by simp)
  -- finite case analysis on the five cells
  cases c0 with
  | s0 => exact absurd rfl hc0
  | s1 =>
    cases c1 with
    | s0 => exact absurd rfl hc1
    | s2 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
    | s1 =>
      cases c2 with
      | s0 => exact absurd rfl hc2
      | s2 => revert hle2; simp [dangerStep]
      | s1 =>
        cases c3 with
        | s0 => exact absurd rfl hc3
        | s1 =>
          cases c4 with
          | s0 => exact absurd rfl hc4
          | s1 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
          | s2 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
        | s2 =>
          cases c4 with
          | s0 => exact absurd rfl hc4
          | s2 => revert hle4; simp [dangerStep]
          | s1 =>
            -- survivor [s1,s1,s1,s2,s1]: outs begin [s2,s1,s2,s1,s2]
            have e1 : (scanMids 0 (s1 :: s1 :: s1 :: s2 :: s1 :: rest)).map flipSym =
                [s2, s1, s2, s1, s2] ++ (scanMids 0 rest).map flipSym := by
              simp [scanMids, dangerStep, scanMid, flipSym]
            rw [e1] at hO
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hO
            obtain ⟨ho1, ho2, hO2⟩ := hO
            subst ho1
            subst ho2
            refine ⟨[s2, s1, s2], (scanMids 0 rest).map flipSym, hO2.symm, ?_⟩
            simp [dangerStep, flipSym]
  | s2 =>
    cases c1 with
    | s0 => exact absurd rfl hc1
    | s2 => revert hle1; simp [dangerStep]
    | s1 =>
      cases c2 with
      | s0 => exact absurd rfl hc2
      | s1 =>
        cases c3 with
        | s0 => exact absurd rfl hc3
        | s1 =>
          cases c4 with
          | s0 => exact absurd rfl hc4
          | s1 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
          | s2 => revert hle4; simp [dangerStep]
        | s2 =>
          cases c4 with
          | s0 => exact absurd rfl hc4
          | s1 =>
            -- survivor [s2,s1,s1,s2,s1]: outs begin [s1,s2,s2,s2,s1]
            have e1 : (scanMids 0 (s2 :: s1 :: s1 :: s2 :: s1 :: rest)).map flipSym =
                [s1, s2, s2, s2, s1] ++ (scanMids 2 rest).map flipSym := by
              simp [scanMids, dangerStep, scanMid, flipSym]
            rw [e1] at hO
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hO
            obtain ⟨ho1, ho2, hO2⟩ := hO
            subst ho1
            subst ho2
            refine ⟨[s2, s2, s1], (scanMids 2 rest).map flipSym, hO2.symm, ?_⟩
            simp [dangerStep, flipSym]
          | s2 =>
            -- survivor [s2,s1,s1,s2,s2]: outs begin [s1,s2,s2,s2,s2]
            have e1 : (scanMids 0 (s2 :: s1 :: s1 :: s2 :: s2 :: rest)).map flipSym =
                [s1, s2, s2, s2, s2] ++ (scanMids 1 rest).map flipSym := by
              simp [scanMids, dangerStep, scanMid, flipSym]
            rw [e1] at hO
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hO
            obtain ⟨ho1, ho2, hO2⟩ := hO
            subst ho1
            subst ho2
            refine ⟨[s2, s2, s2], (scanMids 1 rest).map flipSym, hO2.symm, ?_⟩
            simp [dangerStep, flipSym]
      | s2 =>
        cases c3 with
        | s0 => exact absurd rfl hc3
        | s1 =>
          cases c4 with
          | s0 => exact absurd rfl hc4
          | s1 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
          | s2 => simp [dangerStep, adRun, adStep, scanMid, flipSym] at hpf
        | s2 => revert hle3; simp [dangerStep]

/-- Pattern-ful deadcopy ticks whose first death pattern occurs at cell
index ≥ 5 are safe: pattern-freeness through five cells makes the
adjusted fold hit `3` inside the live part. -/
theorem not_dangerous_of_deadcopy_pattern_late (p : List Sym) (y x : Sym)
    (t : List Sym) (o1 o2 : Sym) (O' : List Sym)
    (hw : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3)
    (hO : (scanMids 0 p).map flipSym = o1 :: o2 :: O')
    (hlen : 5 ≤ p.length)
    (hpf : (adRun 0 0 (p.take 5)).2 ≠ 3) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  obtain ⟨pre, post, hpre, hhits⟩ :=
    adjusted_fold_hits_of_pattern_free_five p o1 o2 O' halive
      (fun z hzmem => hw z (by simp [hzmem])) hO hlen hpf
  exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t o1 o2 O' pre post
    halive hdeath hO hpre hhits

end WilyCoyote.Solved
