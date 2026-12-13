import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
import WilyCoyote.Proofs.PatternFreePrefix
/-!
# The forced 2-cycle of pattern-free `(a, d)` trajectories

From state `(2, 0)` the only zero-free symbol that keeps the danger
automaton alive is `s1` (which moves to `(0, 2)`), and from `(0, 2)` the
only one that keeps the output fold alive is `s2` (which moves back to
`(2, 0)`; `s1` there is a death pattern). Hence a pattern-free alive
trajectory reaching `(2, 0)` — in particular every pattern-free alive
word starting with `[s1, s1]` — is forced to alternate, ending at
`(2, 0)` after an even number of further steps and at `(0, 2)` after an
odd number.

Consequence for deadcopy ticks: if the alive prefix is pattern-free and
the next cell kills the automaton with a zero-free symbol, the prefix
must have even length (relative to the `[s1, s1]` start) and end at
`(2, 0)` — an `(0, 2)` ending has `a = 0`, from which only `s0` kills.
On the counter orbit this matches the observed pattern-free prefixes,
which all end at `(2, 0)`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The 2-cycle: pattern-free alive continuations from `(2, 0)` or
`(0, 2)` alternate between the two states. -/
theorem adRun_cycle (u : List Sym) (s : Nat × Nat)
    (hs : s = (2, 0) ∨ s = (0, 2))
    (hz : ∀ z ∈ u, z ≠ s0) (halive : AliveFrom s.1 u)
    (hd : (u.foldl adStep s).2 ≠ 3) :
    (u.length % 2 = 0 → u.foldl adStep s = s) ∧
      (u.length % 2 = 1 → u.foldl adStep s =
        (if s = (2, 0) then (0, 2) else (2, 0))) := by
  induction u generalizing s with
  | nil =>
    simp only [List.length_nil]
    constructor
    · intro _
      rfl
    · intro hcon
      omega
  | cons z u ih =>
    have hz0 : z ≠ s0 := hz z (by simp)
    have hz' : ∀ t ∈ u, t ≠ s0 := fun t ht => hz t (by simp [ht])
    obtain ⟨ha2, halive'⟩ := aliveFrom_cons_inv s.1 z u halive
    have hstep : (z :: u).foldl adStep s = u.foldl adStep (adStep s z) := rfl
    have hd' : (u.foldl adStep (adStep s z)).2 ≠ 3 := by
      rw [← hstep]
      exact hd
    have hlen : (z :: u).length % 2 = (u.length % 2 + 1) % 2 := by simp
    cases hs with
    | inl hs20 =>
      subst hs20
      have hz1 : z = s1 := by
        cases z with
        | s0 => exact absurd rfl hz0
        | s1 => rfl
        | s2 =>
          exfalso
          simp [dangerStep] at ha2
      subst hz1
      have hs' : adStep (2, 0) s1 = (0, 2) := by
        simp [adStep, dangerStep, scanMid, flipSym]
      rw [hs'] at hd'
      have halive0 : AliveFrom (0, 2).1 u := halive'
      obtain ⟨ihE, ihO⟩ := ih (s := (0, 2)) (Or.inr rfl) hz' halive0 hd'
      rw [hstep, hs']
      constructor
      · intro hpar
        have hpar' : u.length % 2 = 1 := by omega
        have h := ihO hpar'
        simp at h ⊢
        exact h
      · intro hpar
        have hpar' : u.length % 2 = 0 := by omega
        have h := ihE hpar'
        simp at h ⊢
        exact h
    | inr hs02 =>
      subst hs02
      have hz2 : z = s2 := by
        cases z with
        | s0 => exact absurd rfl hz0
        | s1 =>
          exfalso
          have hdstep : (adStep (0, 2) s1).2 = 3 := by
            simp [adStep, dangerStep, scanMid, flipSym]
          have hsplit := adRun_snd (adStep (0, 2) s1).1 (adStep (0, 2) s1).2 u
          unfold adRun at hsplit
          rw [hdstep] at hsplit
          apply hd
          rw [hstep]
          have hpair : (adStep (0, 2) s1) =
              ((adStep (0, 2) s1).1, (adStep (0, 2) s1).2) := (Prod.eta _).symm
          rw [hpair, hdstep, hsplit]
          exact foldl_three _
        | s2 => rfl
      subst hz2
      have hs' : adStep (0, 2) s2 = (2, 0) := by
        simp [adStep, dangerStep, scanMid, flipSym]
      rw [hs'] at hd'
      have halive2 : AliveFrom (2, 0).1 u := halive'
      obtain ⟨ihE, ihO⟩ := ih (s := (2, 0)) (Or.inl rfl) hz' halive2 hd'
      rw [hstep, hs']
      constructor
      · intro hpar
        have hpar' : u.length % 2 = 1 := by omega
        have h := ihO hpar'
        simp at h ⊢
        exact h
      · intro hpar
        have hpar' : u.length % 2 = 0 := by omega
        have h := ihE hpar'
        simp at h ⊢
        exact h

/-- Pattern-free alive words starting with `[s1, s1]`: the end state is
`(2, 0)` at even total length and `(0, 2)` at odd total length. -/
theorem adRun_pattern_free_of_one_one (w : List Sym)
    (hw : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 0 w)
    (hd : (adRun 0 0 w).2 ≠ 3)
    (hstart : ∃ r, w = s1 :: s1 :: r) :
    (w.length % 2 = 0 → adRun 0 0 w = (2, 0)) ∧
      (w.length % 2 = 1 → adRun 0 0 w = (0, 2)) := by
  obtain ⟨r, hr⟩ := hstart
  have hz' : ∀ z ∈ r, z ≠ s0 := by
    intro z hzmem
    apply hw
    rw [hr]
    simp [hzmem]
  have halive' : AliveFrom 2 r := by
    have h := halive
    rw [hr] at h
    obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 s1 (s1 :: r) h
    obtain ⟨-, h2⟩ := aliveFrom_cons_inv _ s1 r h1
    have hstep1 : dangerStep 0 s1 = 1 := rfl
    have hstep2 : dangerStep 1 s1 = 2 := rfl
    rw [hstep1] at h2
    rw [hstep2] at h2
    exact h2
  have hd' : (r.foldl adStep (2, 0)).2 ≠ 3 := by
    intro hd3
    apply hd
    rw [hr]
    unfold adRun
    have h15 : (s1 :: s1 :: r).foldl adStep (0, 0) =
        r.foldl adStep (2, 0) := by
      have e1 : adStep (adStep (0, 0) s1) s1 = (2, 0) := by
        simp [adStep, dangerStep, scanMid, flipSym]
      simp [List.foldl_cons, e1]
    rw [h15]
    exact hd3
  obtain ⟨ihE, ihO⟩ := adRun_cycle r (2, 0) (Or.inl rfl) hz' halive' hd'
  have h15 : ∀ u : List Sym, adRun 0 0 (s1 :: s1 :: u) = u.foldl adStep (2, 0) := by
    intro u
    unfold adRun
    have e1 : adStep (adStep (0, 0) s1) s1 = (2, 0) := by
      simp [adStep, dangerStep, scanMid, flipSym]
    simp [List.foldl_cons, e1]
  constructor
  · intro hpar
    rw [hr, h15]
    have hpar' : r.length % 2 = 0 := by
      have : w.length = r.length + 2 := by rw [hr]; simp
      omega
    exact ihE hpar'
  · intro hpar
    rw [hr, h15]
    have hpar' : r.length % 2 = 1 := by
      have : w.length = r.length + 2 := by rw [hr]; simp
      omega
    exact ihO hpar'

/-- If a pattern-free alive prefix is followed by a zero-free death cell,
the prefix has even length and ends at `(2, 0)` (relative to a `[s1, s1]`
start): an `(0, 2)` ending cannot die on a zero-free symbol. -/
theorem pattern_free_deadcopy_even (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 0 p)
    (hdeath : dangerStep (p.foldl dangerStep 0) y = 3)
    (hd : (adRun 0 0 p).2 ≠ 3)
    (hstart : ∃ r, p = s1 :: s1 :: r) :
    p.length % 2 = 0 ∧ adRun 0 0 p = (2, 0) := by
  have hz : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    apply hw
    simp [hzmem]
  have hy : y ≠ s0 := hw y (by simp)
  obtain ⟨hE, hO⟩ := adRun_pattern_free_of_one_one p hz halive hd hstart
  have hf1 : (adRun 0 0 p).1 = p.foldl dangerStep 0 := adRun_fst 0 0 p
  by_cases hpar : p.length % 2 = 0
  · exact ⟨hpar, hE hpar⟩
  · have hpar1 : p.length % 2 = 1 := by omega
    exfalso
    have hend := hO hpar1
    rw [hend] at hf1
    simp only [] at hf1
    rw [← hf1] at hdeath
    cases y with
    | s0 => exact hy rfl
    | s1 => simp [dangerStep] at hdeath
    | s2 => simp [dangerStep] at hdeath

end WilyCoyote.Solved
