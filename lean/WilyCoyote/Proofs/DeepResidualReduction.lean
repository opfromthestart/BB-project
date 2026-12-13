import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitWordExtendsSafe
import WilyCoyote.Proofs.VisitAuxLength
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.CounterZeroFree
import WilyCoyote.Proofs.VisitWordCorrect
import WilyCoyote.Proofs.CounterSafeFromIterates
/-!
# Reduction of `CounterSafe` to one explicit deadcopy residual

The B-visit on any (zero-free) word ends in exactly one of three ways:
extending (output longer than input), deadcopy (the automaton dies mid-word
after an alive prefix), or dying exactly at the end in danger state 2 (the
input was dangerous). Extending ticks are safe (`VisitWordExtendsSafe`),
deadcopy ticks whose copied tail still ends in a killing suffix are safe
(`VisitAuxDeadcopy`), and the end-in-2 case is excluded by the induction
hypothesis. Hence `IteratesSafe` — and, by the proved bridge
`CounterSafeFromIterates`, `CounterSafe` — follows from the single residual
below, about deadcopy ticks of `tickIter` words whose copied tail is short
or contains no killing suffix. This residual is the remaining core of
WC-118 `DeepTicksSafe` / WC-133 `IteratesSafe`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The one residual fact needed: every "straddling" deadcopy tick of a
`tickIter` word — death after an alive prefix `p`, either fewer than two live
cells emitted, or the copied tail `t` containing no killing suffix — is safe.
Here `AliveFrom` and the death condition are from `VisitAuxDeadcopy`. -/
def DeadcopyResidualSafe : Prop :=
  ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
    tickIter n = p ++ y :: x :: t →
    AliveFrom 0 p →
    dangerStep (p.foldl dangerStep 0) y = 3 →
    (p.length < 2 ∨ ¬ ∃ s u, Kills s ∧ t = u ++ s) →
    ¬ Dangerous (tickWord (tickIter n))

/-- Three-way classification of a visitAux run on a nonempty word. -/
theorem visitAux_ending_cases (a : Nat) (w : List Sym) (hw : w ≠ []) :
    w.length < (visitAux a w).length ∨
    (∃ p y x t, w = p ++ y :: x :: t ∧ AliveFrom a p ∧
      dangerStep (p.foldl dangerStep a) y = 3) ∨
    w.foldl dangerStep a = 2 := by
  induction w generalizing a with
  | nil => exact absurd rfl hw
  | cons y rest ih =>
    cases rest with
    | nil =>
      by_cases hd0 : dangerStep a y = 0
      · left
        simp only [visitAux, hd0]
        simp
      · by_cases hd1 : dangerStep a y = 1
        · left
          simp only [visitAux, hd1]
          simp
        · by_cases hd2 : dangerStep a y = 2
          · right; right
            simp only [List.foldl_cons, List.foldl_nil, hd2]
          · left
            have hd3 : dangerStep a y = 3 := by
              have hle : dangerStep a y ≤ 3 := by
                cases a with
                | zero => cases y <;> simp [dangerStep]
                | succ a' =>
                  cases a' with
                  | zero => cases y <;> simp [dangerStep]
                  | succ a'' =>
                    cases a'' with
                    | zero => cases y <;> simp [dangerStep]
                    | succ _ => simp [dangerStep]
              omega
            simp only [visitAux, hd3]
            simp
    | cons x t =>
      by_cases hd3 : dangerStep a y = 3
      · right; left
        exact ⟨[], y, x, t, rfl, by intro u z v huv; simp at huv, by simpa using hd3⟩
      · have hle2 : dangerStep a y ≤ 2 := by
          have hle : dangerStep a y ≤ 3 := by
            cases a with
            | zero => cases y <;> simp [dangerStep]
            | succ a' =>
              cases a' with
              | zero => cases y <;> simp [dangerStep]
              | succ a'' =>
                cases a'' with
                | zero => cases y <;> simp [dangerStep]
                | succ _ => simp [dangerStep]
          omega
        have hstep : visitAux a (y :: x :: t) =
            flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: t) :=
          visitAux_cons_cons a y x t hle2
        cases ih (a := dangerStep a y) (by simp) with
        | inl hext =>
          left
          rw [hstep]
          simp only [List.length_cons] at hext ⊢
          omega
        | inr hrest =>
          cases hrest with
          | inl hdc =>
            obtain ⟨p, y', x', t', hw', halive, hdeath⟩ := hdc
            right; left
            refine ⟨y :: p, y', x', t', by simp [hw'], ?_, by simpa using hdeath⟩
            intro u z v huv
            cases u with
            | nil =>
              simp only [List.nil_append] at huv
              rw [List.cons.injEq] at huv
              obtain ⟨rfl, hpv⟩ := huv
              simpa using hle2
            | cons u0 u' =>
              simp only [List.cons_append] at huv
              rw [List.cons.injEq] at huv
              obtain ⟨rfl, hpv⟩ := huv
              have h2 := halive u' z v hpv
              simp only [List.foldl_cons] at h2 ⊢
              exact h2
          | inr hfold =>
            right; right
            simp only [List.foldl_cons]
            exact hfold

/-- If the visit output is empty, the danger fold ends in 2: every live step
emits a cell and a death-copy emits cells, so emptiness forces a single final
cell ending in state 2. -/
theorem visitAux_eq_nil_imp (a : Nat) (w : List Sym) (hw : w ≠ []) :
    visitAux a w = [] → w.foldl dangerStep a = 2 := by
  induction w generalizing a with
  | nil => exact absurd rfl hw
  | cons y rest ih =>
    cases rest with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hd0 : dangerStep a y = 0
      · simp only [visitAux, hd0] at *
        intro hcontra; simp at hcontra
      · by_cases hd1 : dangerStep a y = 1
        · simp only [visitAux, hd1] at *
          intro hcontra; simp at hcontra
        · by_cases hd2 : dangerStep a y = 2
          · intro _
            exact hd2
          · intro hemp
            exfalso
            have hd3 : dangerStep a y = 3 := by
              have hle : dangerStep a y ≤ 3 := by
                cases a with
                | zero => cases y <;> simp [dangerStep]
                | succ a' =>
                  cases a' with
                  | zero => cases y <;> simp [dangerStep]
                  | succ a'' =>
                    cases a'' with
                    | zero => cases y <;> simp [dangerStep]
                    | succ _ => simp [dangerStep]
              omega
            simp only [visitAux, hd3] at hemp
            simp at hemp
    | cons x t =>
      by_cases hd3 : dangerStep a y = 3
      · simp only [visitAux, hd3]
        intro hcontra; simp at hcontra
      · have hle2 : dangerStep a y ≤ 2 := by
          have hle : dangerStep a y ≤ 3 := by
            cases a with
            | zero => cases y <;> simp [dangerStep]
            | succ a' =>
              cases a' with
              | zero => cases y <;> simp [dangerStep]
              | succ a'' =>
                cases a'' with
                | zero => cases y <;> simp [dangerStep]
                | succ _ => simp [dangerStep]
          omega
        have hstep : visitAux a (y :: x :: t) =
            flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: t) :=
          visitAux_cons_cons a y x t hle2
        rw [hstep]
        intro hcontra
        simp at hcontra

/-- If a tick output is empty, the danger fold of the input ends in 2. -/
theorem tickWord_eq_nil_imp (w : List Sym) (hw : w ≠ []) :
    tickWord w = [] → w.foldl dangerStep 0 = 2 := by
  intro hnil
  unfold tickWord visitWord at hnil
  cases hv : visitAux 0 w with
  | nil => exact visitAux_eq_nil_imp 0 w hw hv
  | cons b r =>
    cases r with
    | nil =>
      rw [hv] at hnil
      simp [cStep] at hnil
    | cons c r' =>
      rw [hv] at hnil
      simp [cStep] at hnil

/-- Safety of every `tickIter` word, assuming only the deadcopy residual. -/
theorem tickIter_safe_of_residual (hres : DeadcopyResidualSafe) (n : Nat) :
    Counter (tickIter n) ∧ ¬ Dangerous (tickIter n) ∧ tickIter n ≠ [] := by
  induction n with
  | zero =>
    refine ⟨Counter.start, ?_, by simp [tickIter]⟩
    simp [tickIter, Dangerous, dangerRun, dangerStep]
  | succ n ih =>
    obtain ⟨hc, hnd, hne⟩ := ih
    have hz : ∀ z ∈ tickIter n, z ≠ s0 := CounterZeroFree _ hc
    have htick : Tick (tickIter n) (tickIter (n + 1)) :=
      ⟨visitWord (tickIter n), VisitWordCorrect _ hz hnd, rfl⟩
    have hcounter : Counter (tickIter (n + 1)) := Counter.tick hc htick
    have hsafe : ¬ Dangerous (tickIter (n + 1)) := by
      show ¬ Dangerous (tickWord (tickIter n))
      cases visitAux_ending_cases 0 (tickIter n) hne with
      | inl hext =>
        exact not_dangerous_tickWord_of_length_gt (tickIter n) hne hext
      | inr hrest =>
        cases hrest with
        | inl hdc =>
          obtain ⟨p, y, x, t, hw', halive, hdeath⟩ := hdc
          by_cases h2 : 2 ≤ p.length
          · by_cases hex : ∃ s u, Kills s ∧ t = u ++ s
            · obtain ⟨s, u, hs, ht⟩ := hex
              rw [hw']
              exact not_dangerous_tickWord_of_deadcopy p y x t u s halive hdeath h2 hs ht
            · exact hw' ▸ hres n p y x t hw' halive hdeath (Or.inr hex)
          · exact hw' ▸ hres n p y x t hw' halive hdeath (Or.inl (by omega))
        | inr hfold =>
          exfalso
          exact hnd hfold
    have hne' : tickIter (n + 1) ≠ [] := by
      intro hnil
      have hfold : (tickIter n).foldl dangerStep 0 = 2 :=
        tickWord_eq_nil_imp (tickIter n) hne hnil
      exact hnd hfold
    exact ⟨hcounter, hsafe, hne'⟩

/-- `IteratesSafe` from the residual alone. -/
theorem iteratesSafe_of_residual (hres : DeadcopyResidualSafe) :
    Targets.IteratesSafe :=
  fun n => (tickIter_safe_of_residual hres n).2.1

/-- `CounterSafe` from the residual alone, via the proved bridges. -/
theorem counterSafe_of_residual (hres : DeadcopyResidualSafe) :
    Targets.CounterSafe :=
  CounterSafeFromIterates VisitWordCorrect (iteratesSafe_of_residual hres)

end WilyCoyote.Solved
