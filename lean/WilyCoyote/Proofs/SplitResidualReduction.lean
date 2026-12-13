import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitWordExtendsSafe
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.DeepResidualReduction
import WilyCoyote.Proofs.CounterZeroFree
import WilyCoyote.Proofs.VisitWordCorrect
import WilyCoyote.Proofs.CounterSafeFromIterates
/-!
# Split residual for `CounterSafe`: live fold-death or copied fold-death

Refinement of `DeepResidualReduction`: the residual ticks of `tickIter` words
start with `s1` (every non-dying visit output has at least two cells, so the
C-visit puts `s1` at the head), and they are zero-free; hence a deadcopy
alive prefix has length at least 2 (length 0 or 1 would force the death cell
to be `s0`). The `|p| < 2` branch of the earlier residual is vacuous. The
remaining hypothesis is the disjunction from `DeadcopyFoldThree`: in every
straddling deadcopy tick of a `tickIter` word, either the danger fold over
the C-adjusted live outputs hits 3, or the fold over the copied region ends
at 3. From this split hypothesis alone, `CounterSafe` follows.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The split residual: every straddling deadcopy tick of a `tickIter` word
dies in the live part or ends at 3 in the copied part. -/
def SplitDeadcopyResidual : Prop :=
  ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
    tickIter n = p ++ y :: x :: t →
    AliveFrom 0 p →
    dangerStep (p.foldl dangerStep 0) y = 3 →
    (¬ ∃ s u, Kills s ∧ t = u ++ s) →
    (∃ (o1 o2 : Sym) (O' pre post : List Sym),
       (scanMids 0 p).map flipSym = o1 :: o2 :: O' ∧ O' = pre ++ post ∧
       pre.foldl dangerStep (dangerStep 1 (flipSym o2)) = 3) ∨
    (∃ (o1 o2 : Sym) (O' : List Sym),
       (scanMids 0 p).map flipSym = o1 :: o2 :: O' ∧
       ((O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t).foldl
         dangerStep (dangerStep 1 (flipSym o2))) = 3)

/-- A tick of a nonempty word whose danger fold does not end in 2 starts
with `s1`: the visit output has at least two cells, so `cStep` fires. -/
theorem tickWord_head_s1 (w : List Sym) (hw : w ≠ [])
    (hfold : w.foldl dangerStep 0 ≠ 2) :
    ∃ r, tickWord w = s1 :: r := by
  unfold tickWord visitWord
  cases visitAux_ending_cases 0 w hw with
  | inl hext =>
    obtain ⟨o1, o2, r, hr⟩ : ∃ o1 o2 r, visitAux 0 w = o1 :: o2 :: r := by
      match h : visitAux 0 w with
      | [] => rw [h] at hext; simp at hext
      | [_] =>
        exfalso
        rw [h] at hext
        simp only [List.length_singleton] at hext
        have hw1 : w.length = 0 := by omega
        cases w with
        | nil => exact hw rfl
        | cons _ _ => simp at hw1
      | o1 :: o2 :: r => exact ⟨o1, o2, r, rfl⟩
    exact ⟨flipSym o2 :: r, by rw [hr]; simp [cStep]⟩
  | inr hrest =>
    cases hrest with
    | inl hdc =>
      obtain ⟨p, y, x, t, hw', halive, hdeath⟩ := hdc
      have hshape := visitAux_deadcopy_shape 0 p y x t halive hdeath
      obtain ⟨o1, o2, r, hr⟩ : ∃ o1 o2 r, visitAux 0 w = o1 :: o2 :: r := by
        rw [hw', hshape]
        match hO : (scanMids 0 p).map flipSym with
        | [] =>
          refine ⟨flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x, t, ?_⟩
          simp [hO, List.append_assoc]
        | [a] =>
          refine ⟨a, flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x :: t, ?_⟩
          simp [hO, List.append_assoc]
        | o1 :: o2 :: O' =>
          refine ⟨o1, o2, O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t, ?_⟩
          simp [hO, List.append_assoc]
      exact ⟨flipSym o2 :: r, by rw [hr]; simp [cStep]⟩
    | inr hfold2 =>
      exact absurd hfold2 hfold

/-- Safety of every `tickIter` word from the split residual alone, tracking
the `s1` head invariant that kills the short-prefix cases. -/
theorem tickIter_safe_of_split (hres : SplitDeadcopyResidual) (n : Nat) :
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
          have hplen : 2 ≤ p.length := by
            by_cases hge : 2 ≤ p.length
            · exact hge
            · exfalso
              have hy0 : y ≠ s0 := hz y (by rw [hw']; simp)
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
          by_cases hex : ∃ s u, Kills s ∧ t = u ++ s
          · obtain ⟨s, u, hs, ht⟩ := hex
            rw [hw']
            exact not_dangerous_tickWord_of_deadcopy p y x t u s halive hdeath hplen hs ht
          · rw [hw']
            cases hres n p y x t hw' halive hdeath hex with
            | inl hcase =>
              obtain ⟨o1, o2, O', pre, post, hO, hpre, hhits⟩ := hcase
              exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t o1 o2 O' pre post
                halive hdeath hO hpre hhits
            | inr hcase =>
              obtain ⟨o1, o2, O', hO, hhits⟩ := hcase
              exact not_dangerous_tickWord_of_deadcopy_copied_three p y x t o1 o2 O'
                halive hdeath hO hhits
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

/-- `CounterSafe` from the split residual alone, via the proved bridges. -/
theorem counterSafe_of_split (hres : SplitDeadcopyResidual) :
    Targets.CounterSafe :=
  CounterSafeFromIterates VisitWordCorrect
    (fun n => (tickIter_safe_of_split hres n).2.1)

end WilyCoyote.Solved
