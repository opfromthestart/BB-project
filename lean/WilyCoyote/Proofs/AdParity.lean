import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
/-!
# Parity restriction of pattern-free `(a, d)` trajectories

If a zero-free word is alive throughout and its `(a, d)` transducer
trajectory never kills the output fold (`d` never reaches `3`), then the
end state is tightly restricted by the parity of the length: even lengths
land in `{(0,0), (0,1), (1,1), (2,0), (2,2)}` and odd lengths in
`{(0,2), (1,1), (2,2), (1,2), (2,1)}`. The two sets are closed under the
transducer step (modulo the two excluded outcomes: `a` dying, which is
`AliveFrom`, and `d` dying, which is the pattern of `LiveFoldPatterns`).

On the counter orbit, pattern-free alive prefixes in fact always end at
`(2, 0)`; that refinement is orbit-specific and not formalized here.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- The reachable `(a, d)` states at even length along pattern-free paths. -/
def AdEven (s : Nat × Nat) : Prop :=
  s = (0, 0) ∨ s = (0, 1) ∨ s = (1, 1) ∨ s = (2, 0) ∨ s = (2, 2)

/-- The reachable `(a, d)` states at odd length along pattern-free paths. -/
def AdOdd (s : Nat × Nat) : Prop :=
  s = (0, 2) ∨ s = (1, 1) ∨ s = (2, 2) ∨ s = (1, 2) ∨ s = (2, 1)

/-- `AliveFrom` steps: the tail of an alive word is alive from the next state. -/
theorem aliveFrom_cons_inv (a : Nat) (z : Sym) (w : List Sym)
    (h : AliveFrom a (z :: w)) :
    dangerStep a z ≤ 2 ∧ AliveFrom (dangerStep a z) w := by
  constructor
  · have h1 := h [] z w (by simp)
    simpa using h1
  · intro u y t huv
    have h2 := h (z :: u) y t (by simp [huv])
    simpa using h2

/-- The `d`-component after a suffix, from a dead start, stays dead. -/
theorem adRun_snd_of_three (a0 : Nat) (u : List Sym) :
    ((u.foldl adStep (a0, 3))).2 = 3 := by
  have h := adRun_snd a0 3 u
  unfold adRun at h
  rw [h]
  exact foldl_three _

/-- Parity restriction, mutual form: from an even-set start, even-length
pattern-free continuations stay in the even set and odd-length ones land in
the odd set; symmetrically from an odd-set start. -/
theorem adRun_parity (w : List Sym) (s : Nat × Nat)
    (hz : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom s.1 w)
    (hd : (w.foldl adStep s).2 ≠ 3) :
    (AdEven s → (w.length % 2 = 0 → AdEven (w.foldl adStep s)) ∧
      (w.length % 2 = 1 → AdOdd (w.foldl adStep s))) ∧
    (AdOdd s → (w.length % 2 = 0 → AdOdd (w.foldl adStep s)) ∧
      (w.length % 2 = 1 → AdEven (w.foldl adStep s))) := by
  induction w generalizing s with
  | nil =>
    simp only [List.length_nil]
    constructor
    · intro hsE
      exact ⟨fun _ => hsE, by intro hcon; omega⟩
    · intro hsO
      exact ⟨fun _ => hsO, by intro hcon; omega⟩
  | cons z w ih =>
    have hz0 : z ≠ s0 := hz z (by simp)
    have hz' : ∀ u ∈ w, u ≠ s0 := fun u hu => hz u (by simp [hu])
    obtain ⟨ha2, halive'⟩ := aliveFrom_cons_inv s.1 z w halive
    have hstep : (z :: w).foldl adStep s = w.foldl adStep (adStep s z) := rfl
    -- the next state is in the opposite parity set, given it does not die
    have key : ∀ t : Nat × Nat, dangerStep t.1 z ≤ 2 → (adStep t z).2 ≠ 3 →
        (AdEven t → AdOdd (adStep t z)) ∧ (AdOdd t → AdEven (adStep t z)) := by
      intro t ha2 hd2
      have hz2 : z = s1 ∨ z = s2 := by
        cases z with
        | s0 => exact absurd rfl hz0
        | s1 => exact Or.inl rfl
        | s2 => exact Or.inr rfl
      constructor
      · intro hE
        obtain (rfl | rfl | rfl | rfl | rfl) := hE
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdOdd] at ha2 hd2 ⊢
      · intro hO
        obtain (rfl | rfl | rfl | rfl | rfl) := hO
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
        · cases hz2 with
          | inl hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
          | inr hz2 => subst hz2; simp [adStep, dangerStep, scanMid, flipSym, AdEven] at ha2 hd2 ⊢
    -- the successor's d-component is not 3 (else the whole fold's would be)
    have hdstep : (adStep s z).2 ≠ 3 := by
      intro hd3
      apply hd
      rw [hstep]
      have hsplit := adRun_snd (adStep s z).1 (adStep s z).2 w
      unfold adRun at hsplit
      rw [hd3] at hsplit
      have hpair : (adStep s z) = ((adStep s z).1, (adStep s z).2) := (Prod.eta _).symm
      rw [hpair, hd3, hsplit]
      exact foldl_three _
    have hd' : (w.foldl adStep (adStep s z)).2 ≠ 3 := by
      rw [← hstep]
      exact hd
    obtain ⟨ihE, ihO⟩ := ih (adStep s z) hz' halive' hd'
    have hlen : (z :: w).length % 2 = (w.length % 2 + 1) % 2 := by simp
    constructor
    · intro hsE
      have hs' : AdOdd (adStep s z) := (key s ha2 hdstep).1 hsE
      obtain ⟨hEO, hEE⟩ := ihO hs'
      rw [hstep]
      constructor
      · intro hpar
        have hpar' : w.length % 2 = 1 := by omega
        exact hEE hpar'
      · intro hpar
        have hpar' : w.length % 2 = 0 := by omega
        exact hEO hpar'
    · intro hsO
      have hs' : AdEven (adStep s z) := (key s ha2 hdstep).2 hsO
      obtain ⟨hOE, hOO⟩ := ihE hs'
      rw [hstep]
      constructor
      · intro hpar
        have hpar' : w.length % 2 = 1 := by omega
        exact hOO hpar'
      · intro hpar
        have hpar' : w.length % 2 = 0 := by omega
        exact hOE hpar'

/-- Specialization from `(0, 0)`: a zero-free alive word whose output fold
does not die ends in the parity-appropriate set. -/
theorem adRun_parity_zero (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 0 w)
    (hd : (w.foldl adStep (0, 0)).2 ≠ 3) :
    (w.length % 2 = 0 → AdEven (w.foldl adStep (0, 0))) ∧
      (w.length % 2 = 1 → AdOdd (w.foldl adStep (0, 0))) :=
  (adRun_parity w (0, 0) hz halive hd).1 (Or.inl rfl)

end WilyCoyote.Solved
