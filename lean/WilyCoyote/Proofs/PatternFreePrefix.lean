import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.VisitAuxDeadcopy
import WilyCoyote.Proofs.DeadcopyFoldThree
import WilyCoyote.Proofs.LiveFoldPatterns
import WilyCoyote.Proofs.AdParity
/-!
# Prefix structure of pattern-free alive words

On the counter orbit, every pattern-free alive prefix starts with `[s1, s1]`
and ends at transducer state `(2, 0)`. The first-cell part is word-level:
reading `[s1, s2]` from the start state already kills the output fold
(the step-2 transition is the death pattern `(1, 2)` on `s2`), and since
state `3` is absorbing for the output fold, no pattern-free alive word can
have prefix `[s1, s2]`. Reading `[s1, s1]` reaches `(2, 0)`.

The remaining orbit-specific facts — pattern-free Counter alive prefixes
have even length and end at `(2, 0)`, never at the other parity-set states
with `a = 2` — are not word-level and remain open.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Reading `[s1, s1]` from the start reaches `(2, 0)`. -/
theorem adRun_one_one : adRun 0 0 [s1, s1] = (2, 0) := by
  simp [adRun, adStep, dangerStep, scanMid, flipSym]

/-- Reading `[s1, s2]` from the start already kills the output fold. -/
theorem adRun_one_two_snd : (adRun 0 0 [s1, s2]).2 = 3 := by
  simp [adRun, adStep, dangerStep, scanMid, flipSym]

/-- The output fold of a concatenation, from a dead start, stays dead. -/
theorem adRun_snd_eq_three_of_prefix (a0 d0 : Nat) (pre post : List Sym)
    (hpre : (adRun a0 d0 pre).2 = 3) :
    (adRun a0 d0 (pre ++ post)).2 = 3 := by
  have h2 := adRun_snd a0 d0 pre
  have hsplit := adRun_snd a0 d0 (pre ++ post)
  unfold adRun at hsplit h2 hpre ⊢
  rw [scanMids_append] at hsplit
  simp only [List.map_append] at hsplit
  rw [hsplit, List.foldl_append, ← h2, hpre]
  exact foldl_three _

/-- A pattern-free alive word starting with `s1` cannot have second cell
`s2`: the output fold would already be dead after two cells. -/
theorem not_one_two_prefix_of_pattern_free (w : List Sym) (r : List Sym)
    (hw : w = s1 :: s2 :: r)
    (hd : (adRun 0 0 w).2 ≠ 3) : False := by
  apply hd
  have hw' : w = [s1, s2] ++ r := by rw [hw]; rfl
  rw [hw']
  exact adRun_snd_eq_three_of_prefix 0 0 [s1, s2] r adRun_one_two_snd

/-- A pattern-free alive word of length at least two starting with `s1`
therefore starts with `[s1, s1]`. -/
theorem pattern_free_prefix_one_one (w : List Sym)
    (hw : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 0 w)
    (hd : (adRun 0 0 w).2 ≠ 3)
    (hhead : ∃ r, w = s1 :: r) (hlen : 2 ≤ w.length) :
    ∃ r, w = s1 :: s1 :: r := by
  obtain ⟨r, hr⟩ := hhead
  cases r with
  | nil => simp [hr] at hlen
  | cons z r =>
    cases z with
    | s0 => exact absurd rfl (hw s0 (by rw [hr]; simp))
    | s1 => exact ⟨r, hr⟩
    | s2 => exact (not_one_two_prefix_of_pattern_free w r hr hd).elim

end WilyCoyote.Solved
