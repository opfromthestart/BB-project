import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.SplitResidualReduction
/-!
# The `(a, d)` transducer and its death patterns

Reading an alive prefix `p`, the danger automaton state `a` advances by
`dangerStep`, while the fold `d` over the live outputs advances by the
flipped `scanMid` outputs. The combined transducer has states
`(a, d) ∈ {0,1,2} × {0,1,2}` before death, and the `d`-fold dies exactly on
the transitions `(a, d, y) = (0, 2, s1)`, `(1, 2, s2)`, `(2, 2, s1)` — in
each case the output is `s2` while `d = 2`. This file formalizes the
transducer and proves: if the trajectory over an alive prefix ever takes
one of these transitions, the raw live-output fold hits `3` (a prefix fold
ends at `3`).

On the counter orbit, every straddling deadcopy tick's alive prefix takes
such a transition (16 of 16 in the first 30,000 ticks), which is the first
disjunct of the split residual in transducer form. What remains open is
proving that Counter alive prefixes always do — an orbit-specific
property, false for arbitrary words.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- One step of the combined `(a, d)` transducer over an alive prefix:
`a` follows the danger automaton, `d` follows the fold over live outputs. -/
def adStep (ad : Nat × Nat) (y : Sym) : Nat × Nat :=
  (dangerStep ad.1 y, dangerStep ad.2 (flipSym (scanMid ad.1 y)))

/-- Run the `(a, d)` transducer over a word from `(a₀, d₀)`. -/
def adRun (a0 d0 : Nat) (w : List Sym) : Nat × Nat :=
  w.foldl adStep (a0, d0)

/-- The `a`-component of the transducer run is the danger fold. -/
theorem adRun_fst (a0 d0 : Nat) (w : List Sym) :
    (adRun a0 d0 w).1 = w.foldl dangerStep a0 := by
  induction w generalizing a0 d0 with
  | nil => rfl
  | cons y w ih =>
    simp only [adRun, List.foldl_cons, adStep]
    exact ih (dangerStep a0 y) (dangerStep d0 (flipSym (scanMid a0 y)))

/-- The `d`-component of the transducer run is the fold over live outputs
(the outputs of `visitAux` along the alive prefix). -/
theorem adRun_snd (a0 d0 : Nat) (w : List Sym) :
    (adRun a0 d0 w).2 = ((scanMids a0 w).map flipSym).foldl dangerStep d0 := by
  induction w generalizing a0 d0 with
  | nil => rfl
  | cons y w ih =>
    simp only [adRun, List.foldl_cons, adStep, scanMids, List.map_cons]
    exact ih (dangerStep a0 y) (dangerStep d0 (flipSym (scanMid a0 y)))

/-- Death transitions of the output fold: from `d = 2`, these `(a, y)`
pairs emit `s2` and kill the fold. -/
theorem adStep_dies (a : Nat) (y : Sym) (ha : a ≤ 2) (hy : y ≠ s0) :
    (dangerStep 2 (flipSym (scanMid a y)) = 3) ↔
      (a = 0 ∧ y = s1) ∨ (a = 1 ∧ y = s2) ∨ (a = 2 ∧ y = s1) := by
  have hcases : ∀ y : Sym, y ≠ s0 →
      (dangerStep 2 (flipSym (scanMid 0 y)) = 3 ↔ y = s1) ∧
      (dangerStep 2 (flipSym (scanMid 1 y)) = 3 ↔ y = s2) ∧
      (dangerStep 2 (flipSym (scanMid 2 y)) = 3 ↔ y = s1) := by
    intro y hy
    cases y with
    | s0 => exact absurd rfl hy
    | s1 => simp [dangerStep, scanMid, flipSym]
    | s2 => simp [dangerStep, scanMid, flipSym]
  cases a with
  | zero =>
    obtain ⟨h0, -, -⟩ := hcases y hy
    simp [h0]
  | succ a' =>
    cases a' with
    | zero =>
      obtain ⟨-, h1, -⟩ := hcases y hy
      simp [h1]
    | succ a'' =>
      cases a'' with
      | zero =>
        obtain ⟨-, -, h2⟩ := hcases y hy
        simp [h2]
      | succ a''' => omega

/-- `scanMids` over an append: outputs split at the boundary, with the
second segment started from the danger fold of the first. -/
theorem scanMids_append (a : Nat) (pre u : List Sym) :
    scanMids a (pre ++ u) = scanMids a pre ++ scanMids (pre.foldl dangerStep a) u := by
  induction pre generalizing a with
  | nil => rfl
  | cons y pre ih =>
    simp only [scanMids, List.cons_append, List.foldl_cons]
    rw [ih]

/-- If the transducer trajectory over an alive prefix takes a death
transition, the live-output fold hits `3` at that prefix. -/
theorem live_fold_hits_three_of_pattern (p pre : List Sym) (z : Sym)
    (post : List Sym) (hp : p = pre ++ z :: post)
    (hpat : (adRun 0 0 pre).1 ≤ 2 ∧ (adRun 0 0 pre).2 = 2 ∧
      ((adRun 0 0 pre).1 = 0 ∧ z = s1 ∨ (adRun 0 0 pre).1 = 1 ∧ z = s2 ∨
        (adRun 0 0 pre).1 = 2 ∧ z = s1)) :
    ∃ pre' post' : List Sym, (scanMids 0 p).map flipSym = pre' ++ post' ∧
      pre'.foldl dangerStep 0 = 3 := by
  obtain ⟨ha2, hd2, hcases⟩ := hpat
  have hz0 : z ≠ s0 := by
    cases hcases with
    | inl h => rw [h.2]; simp
    | inr hrest =>
      cases hrest with
      | inl h => rw [h.2]; simp
      | inr h => rw [h.2]; simp
  have hdie : dangerStep 2 (flipSym (scanMid (adRun 0 0 pre).1 z)) = 3 :=
    (adStep_dies (adRun 0 0 pre).1 z ha2 hz0).2 hcases
  have hpre_out : (scanMids 0 (pre ++ z :: post)).map flipSym =
      ((scanMids 0 pre).map flipSym) ++
        [flipSym (scanMid (adRun 0 0 pre).1 z)] ++
        (scanMids (dangerStep (adRun 0 0 pre).1 z) post).map flipSym := by
    have hf1 : (pre.foldl dangerStep 0) = (adRun 0 0 pre).1 := (adRun_fst 0 0 pre).symm
    rw [scanMids_append, hf1]
    simp [scanMids, List.append_assoc]
  refine ⟨((scanMids 0 pre).map flipSym) ++
    [flipSym (scanMid (adRun 0 0 pre).1 z)],
    (scanMids (dangerStep (adRun 0 0 pre).1 z) post).map flipSym, ?_, ?_⟩
  · rw [hp, hpre_out]
  · rw [List.foldl_append]
    have hpre_fold : ((scanMids 0 pre).map flipSym).foldl dangerStep 0 = 2 := by
      have h := adRun_snd 0 0 pre
      rw [← h]
      exact hd2
    rw [hpre_fold]
    simp only [List.foldl_cons, List.foldl_nil, hdie]

end WilyCoyote.Solved
