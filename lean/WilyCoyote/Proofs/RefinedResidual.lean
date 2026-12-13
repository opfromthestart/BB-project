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
import WilyCoyote.Proofs.AdjustedHitFive
import WilyCoyote.Proofs.EarlyPatternSafe
import WilyCoyote.Proofs.AdjCycle
import WilyCoyote.Proofs.AdjMissFp3
import WilyCoyote.Proofs.MissRegion
import WilyCoyote.Proofs.KillsIff2
import WilyCoyote.Proofs.TickIterLength
/-!
# First death patterns, and the pattern-ful case reduced to misses

If the output fold of a zero-free alive word dies (`(adRun 0 0 p).2 = 3`),
there is a first death-pattern cell: a shortest pattern-free prefix
`pre` (output fold not yet `3`), a cell `z` at a death pattern
`(a, 2, z)`, and a tail. In the `tickIter` induction the pattern
position `|pre|` then splits:
even positions are impossible (pattern-free `s1`-starting words end
at `(2, 0)` at even length, never at second component `2`), positions
`≥ 5` are safe by the five-cell adjusted-fold lemma, and positions
`1` and `3` are the two miss configurations — safe by the live fold
when it hits, by the region fold when it ends at `3`
(`MissRegion`), and otherwise delegated to the two remaining
hypotheses `H1`/`H3` about `tickIter` miss ticks. Together with
`Hfree` this gives `CounterSafe`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- Death from a live state on a nonzero cell forces state `2`, cell `s2`. -/
theorem dangerStep_eq_three_imp (a : Nat) (y : Sym) (ha : a ≤ 2) (hy : y ≠ s0)
    (h : dangerStep a y = 3) : a = 2 ∧ y = s2 := by
  cases y with
  | s0 => exact absurd rfl hy
  | s1 =>
    cases a with
    | zero => simp [dangerStep] at h
    | succ n =>
      cases n with
      | zero => simp [dangerStep] at h
      | succ n =>
        cases n with
        | zero => simp [dangerStep] at h
        | succ _ => omega
  | s2 =>
    cases a with
    | zero => simp [dangerStep] at h
    | succ n =>
      cases n with
      | zero => simp [dangerStep] at h
      | succ n =>
        cases n with
        | zero => exact ⟨rfl, rfl⟩
        | succ _ => omega

/-- A bad deadcopy configuration: the visit dies mid-word, the
C-adjusted live fold misses state `3` on every prefix, the copied
region fold ends at `2`, and the copied tail carries no killing
suffix. The miss hypotheses `H1`/`H3`/`Hfree2` below are exactly the
bad configurations of the respective pattern shapes. -/
def BadConfig (w : List Sym) : Prop :=
  ∃ p y x t o1 o2 O',
    w = p ++ y :: x :: t ∧
    AliveFrom 0 p ∧
    dangerStep (p.foldl dangerStep 0) y = 3 ∧
    (scanMids 0 p).map flipSym = o1 :: o2 :: O' ∧
    (∀ pre post, O' = pre ++ post →
      (pre.foldl dangerStep (dangerStep 1 (flipSym o2))) ≠ 3) ∧
    ((O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t).foldl
      dangerStep (dangerStep 1 (flipSym o2))) = 2 ∧
    (¬ ∃ u s, Kills s ∧ t = u ++ s)

/-- The starting word `[s1, s2, s2]` is not a bad configuration: its
only possible alive prefixes are `[]` and `[s1]`, neither of which
dies. -/
theorem not_badConfig_start : ¬ BadConfig [s1, s2, s2] := by
  rintro ⟨p, y, x, t, o1, o2, O', hw, halive, hd, -⟩
  have hlen : p.length ≤ 1 := by
    have h2 := congrArg List.length hw
    simp at h2
    omega
  have hfold : p.foldl dangerStep 0 ≤ 2 := fold_le_two_of_alive p 0 (by simp) halive
  have hymem : y ∈ p ++ y :: x :: t := by simp
  rw [← hw] at hymem
  have hy0 : y ≠ s0 := by
    simp at hymem
    rcases hymem with rfl | rfl | rfl <;> simp
  have hkey := dangerStep_eq_three_imp (p.foldl dangerStep 0) y hfold hy0 hd
  obtain ⟨hfold2, hy2⟩ := hkey
  subst hy2
  cases p with
  | nil => simp at hfold2
  | cons c p' =>
    cases p' with
    | nil =>
      simp at hw
      obtain ⟨rfl, rfl, -⟩ := hw
      simp [dangerStep] at hfold2
    | cons _ _ => simp at hlen

/-- `cStep` on a word with at least two cells before the tail only
rewrites the head pair; the tail survives. -/
theorem cStep_append_tail (H t : List Sym) (hH : 2 ≤ H.length) :
    ∃ Q, cStep (H ++ t) = Q ++ t ∧ Q.length = H.length := by
  cases H with
  | nil => simp at hH
  | cons a H =>
    cases H with
    | nil => simp at hH
    | cons b r =>
      exact ⟨s1 :: flipSym b :: r, by simp [cStep], by simp⟩

/-- Killing-suffix inheritance along a deadcopy tick: if the input
copied tail has a killing suffix and the output alive prefix is no
longer than the input alive prefix, then the output copied tail
still has a killing suffix (the input tail is a suffix of it), so
the output is not bad. -/
theorem not_badConfig_tickWord_of_deadcopy_inherit
    (p : List Sym) (y x : Sym) (t : List Sym) (u s : List Sym)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hs : Kills s) (ht : t = u ++ s)
    (p2 : List Sym) (y2 x2 : Sym) (t2 : List Sym)
    (hw2 : tickWord (p ++ y :: x :: t) = p2 ++ y2 :: x2 :: t2)
    (hp2 : AliveFrom 0 p2)
    (hd2 : dangerStep (p2.foldl dangerStep 0) y2 = 3)
    (hlen2 : p2.length ≤ p.length) :
    ¬ BadConfig (tickWord (p ++ y :: x :: t)) := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hdeath', -, -, -, hnokill⟩
  -- the output alive prefix is unique: the bad witness p' equals p2
  have hp'eq : p' = p2 := by
    have heq : p' ++ (y' :: x' :: t') = p2 ++ (y2 :: x2 :: t2) := by
      rw [← hw', ← hw2]
    rcases (List.append_eq_append_iff.mp heq) with h | h
    · obtain ⟨as, hQ, hB⟩ := h
      cases as with
      | nil =>
        simp at hQ
        exact hQ.symm
      | cons z as' =>
        exfalso
        have hz : z = y' := by
          have e := congrArg List.head? hB
          simp at e
          exact e.symm
        have hle := hp2 p' z as' (by rw [hQ])
        rw [hz] at hle
        omega
    · obtain ⟨bs, hA, hC⟩ := h
      cases bs with
      | nil =>
        simp at hA
        exact hA
      | cons z bs' =>
        exfalso
        have hz : z = y2 := by
          have e := congrArg List.head? hC
          simp at e
          exact e.symm
        have hle := halive' p2 z bs' (by rw [hA])
        rw [hz] at hle
        omega
  have hshape := visitAux_deadcopy_shape 0 p y x t hp hd
  have hvw : visitWord (p ++ y :: x :: t) =
      (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t := hshape
  have hOO : ((scanMids 0 p).map flipSym).length = p.length := by
    rw [List.length_map, scanMids_length]
  have hHlen : 2 ≤ ((scanMids 0 p).map flipSym ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).length := by
    simp [hOO]
  obtain ⟨Q, hQ, hQlen⟩ := cStep_append_tail
    ((scanMids 0 p).map flipSym ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]) t hHlen
  have htw : tickWord (p ++ y :: x :: t) = Q ++ t := by
    unfold tickWord
    rw [hvw]
    have e : (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t =
        ((scanMids 0 p).map flipSym ++
          [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]) ++ t := by
      simp [List.append_assoc]
    rw [e]
    exact hQ
  have hlenQ : Q.length = p.length + 2 := by
    rw [hQlen]
    simp [hOO]
  have happ : p' ++ (y' :: x' :: t') = Q ++ t := by
    have e1 : tickWord (p ++ y :: x :: t) = p' ++ y' :: x' :: t' := hw'.symm ▸ rfl
    rw [htw] at e1
    exact e1.symm
  have hp'len2 : p'.length + 2 ≤ Q.length := by
    rw [hp'eq]
    omega
  obtain ⟨v, hv⟩ : ∃ v, (y' :: x' :: t') = v ++ t := by
    rcases (List.append_eq_append_iff.mp happ) with h1 | h2
    · obtain ⟨as, -, hB⟩ := h1
      exact ⟨as, hB⟩
    · obtain ⟨bs, hA, hC⟩ := h2
      have hlenA : p'.length = Q.length + bs.length := by
        have e := congrArg List.length hA
        simp only [List.length_append] at e
        exact e
      have hb0 : bs.length = 0 := by omega
      have hbs : bs = [] := by
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hb0
      refine ⟨[], ?_⟩
      simp only [List.nil_append]
      rw [hbs] at hC
      simp at hC
      exact hC.symm
  have ht' : ∃ u', t' = u' ++ s := by
    have hv2 : (y' :: x' :: t') = v ++ (u ++ s) := by rw [hv, ht]
    have hlenv : v.length + t.length = t'.length + 2 := by
      have e := congrArg List.length hv
      simp only [List.length_append, List.length_cons] at e
      omega
    have htlen : t.length = u.length + s.length := by
      rw [ht]; simp
    have hapos : (p' ++ y' :: x' :: t').length = (Q ++ t).length := by rw [happ]
    simp only [List.length_append, List.length_cons] at hapos
    have ht'len : t.length ≤ t'.length := by omega
    have hle2 : (u ++ s).length ≤ t'.length := by
      have e2 : (u ++ s).length = u.length + s.length := by simp
      omega
    have h1 := hv2
    have e : (y' :: x' :: t') = [y', x'] ++ t' := rfl
    rw [e] at h1
    rcases (List.append_eq_append_iff.mp h1) with h2 | h3
    · obtain ⟨as, -, hB⟩ := h2
      exact ⟨as ++ u, by rw [hB, List.append_assoc]⟩
    · obtain ⟨bs, hA, hC⟩ := h3
      have hlenA : (2 : Nat) = v.length + bs.length := by
        have ee := congrArg List.length hA
        simp only [List.length_append, List.length_cons, List.length_nil] at ee
        omega
      have hlenC : (u.length + s.length) = bs.length + t'.length := by
        have ee := congrArg List.length hC
        simp only [List.length_append] at ee
        exact ee
      have hlen2 : (u ++ s).length = u.length + s.length := by simp
      have hf : u.length + s.length ≤ t'.length := by omega
      have hfbs : bs.length = 0 := by omega
      have hbs : bs = [] := by
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hfbs
      rw [hbs] at hC
      simp at hC
      exact ⟨u, hC.symm⟩
  obtain ⟨u', hu'⟩ := ht'
  exact hnokill ⟨u', s, hs, hu'⟩

/-- Bridge: an H1-configuration (index-1 pattern, adjusted miss,
region fold ending at `2`, no killing suffix in the tail) is a bad
configuration. -/
theorem badConfig_of_fp1 (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s2 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3)
    (hreg : ((s1 :: flipSym x :: t).foldl dangerStep 0) = 2)
    (hnokill : ¬ ∃ u s, Kills s ∧ t = u ++ s) :
    BadConfig ((s1 :: s2 :: w) ++ y :: x :: t) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
  have halive0 : AliveFrom 0 (s1 :: s2 :: w) :=
    aliveFrom_extend2 s1 s2 w 0 (by decide) (by decide) halive
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 (s1 :: s2 :: w) y x t hz halive0 hdeath
  subst hy2
  have hscan_eq : scanLast ((s1 :: s2 :: w).foldl dangerStep 0) s2 = s2 := by
    rw [hfold2]
    rfl
  have hO : (scanMids 0 (s1 :: s2 :: w)).map flipSym =
      s2 :: s2 :: (scanMids 1 w).map flipSym := by
    have e : scanMids 0 (s1 :: s2 :: w) =
        scanMids 0 [s1, s2] ++ scanMids 1 w := by
      show scanMids 0 ([s1, s2] ++ w) = _
      rw [scanMids_append]
      rfl
    rw [e]
    simp [scanMids, dangerStep, scanMid, flipSym]
  have hne : w ≠ [] := by
    intro hw
    subst hw
    simp [dangerStep] at hfold2
  obtain ⟨hendA0, hendD0⟩ := adj_cycle_from_one_two w hz' halive hmiss hne
  have hfoldw : w.foldl dangerStep 1 = 2 := hfold2
  have hpar : (w.length + 0) % 2 = 1 := by
    rw [hfoldw] at hendA0
    by_cases hpar : (w.length + 0) % 2 = 1
    · exact hpar
    · rw [if_neg hpar] at hendA0
      exact absurd hendA0 (by decide)
  have hend0 : ((scanMids 1 w).map flipSym).foldl dangerStep 2 = 0 := by
    rw [hendD0, if_pos hpar]
  refine ⟨s1 :: s2 :: w, s2, x, t, s2, s2, (scanMids 1 w).map flipSym,
    rfl, halive0, hdeath, hO, ?_, ?_, hnokill⟩
  · intro pre post hpre
    have e2 : dangerStep 1 (flipSym s2) = 2 := rfl
    rw [e2]
    exact hmiss pre post hpre
  · rw [hscan_eq, List.append_assoc, List.foldl_append]
    have e2 : dangerStep 1 (flipSym s2) = 2 := rfl
    rw [e2, hend0]
    have e3 : [flipSym s2, flipSym x] ++ t = s1 :: flipSym x :: t := rfl
    rw [e3]
    exact hreg

/-- Bridge: an H3-configuration (index-3 pattern, adjusted miss,
region fold ending at `2`, no killing suffix in the tail) is a bad
configuration. -/
theorem badConfig_of_fp3 (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s1 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 2 w)
    (hmiss : ∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 1) ≠ 3)
    (hlen : 2 ≤ w.length)
    (hdeath : dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3)
    (hreg : ((s1 :: flipSym x :: t).foldl dangerStep 2) = 2)
    (hnokill : ¬ ∃ u s, Kills s ∧ t = u ++ s) :
    BadConfig ((s1 :: s1 :: w) ++ y :: x :: t) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
  have halive0 : AliveFrom 0 (s1 :: s1 :: w) :=
    aliveFrom_extend2 s1 s1 w 0 (by decide) (by decide) halive
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 (s1 :: s1 :: w) y x t hz halive0 hdeath
  subst hy2
  have hscan_eq : scanLast ((s1 :: s1 :: w).foldl dangerStep 0) s2 = s2 := by
    rw [hfold2]
    rfl
  have hO : (scanMids 0 (s1 :: s1 :: w)).map flipSym =
      s2 :: s1 :: (scanMids 2 w).map flipSym := by
    have e : scanMids 0 (s1 :: s1 :: w) =
        scanMids 0 [s1, s1] ++ scanMids 2 w := by
      show scanMids 0 ([s1, s1] ++ w) = _
      rw [scanMids_append]
      rfl
    rw [e]
    simp [scanMids, dangerStep, scanMid, flipSym]
  obtain hends := adj_miss_fp3_end w hz' halive hmiss hlen
  have hfoldw : w.foldl dangerStep 2 = 2 := hfold2
  have hend2 : ((scanMids 2 w).map flipSym).foldl dangerStep 1 = 2 := by
    cases hends with
    | inl h => rw [hfoldw] at h; simp at h
    | inr h => exact h.2
  refine ⟨s1 :: s1 :: w, s2, x, t, s2, s1, (scanMids 2 w).map flipSym,
    rfl, halive0, hdeath, hO, ?_, ?_, hnokill⟩
  · intro pre post hpre
    have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
    rw [e2]
    exact hmiss pre post hpre
  · rw [hscan_eq, List.append_assoc, List.foldl_append]
    have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
    rw [e2, hend2]
    have e3 : [flipSym s2, flipSym x] ++ t = s1 :: flipSym x :: t := rfl
    rw [e3]
    exact hreg

/-- Bridge: an Hfree2-configuration (`p = [s1, s1]`, death cell `s2`,
region fold ending at `2`, no killing suffix in the tail) is a bad
configuration. -/
theorem badConfig_of_one_one (x : Sym) (t : List Sym)
    (hdeath : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3)
    (hmiss : ∀ pre post, ([] : List Sym) = pre ++ post →
      (pre.foldl dangerStep (dangerStep 1 (flipSym s1))) ≠ 3)
    (hreg : ((([] : List Sym) ++ [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2), flipSym x] ++ t).foldl
      dangerStep (dangerStep 1 (flipSym s1))) = 2)
    (hnokill : ¬ ∃ u s, Kills s ∧ t = u ++ s) :
    BadConfig ([s1, s1] ++ s2 :: x :: t) := by
  have hO : (scanMids 0 [s1, s1]).map flipSym = s2 :: s1 :: [] := by
    simp [scanMids, dangerStep, scanMid, flipSym]
  exact ⟨[s1, s1], s2, x, t, s2, s1, [], rfl, aliveFrom_one_one, hdeath, hO,
    hmiss, hreg, hnokill⟩

/-- The output of a non-`s0` cell is never `s0`. -/
theorem flip_scanMid_ne_s0 (a : Nat) (y : Sym) (hy : y ≠ s0) :
    flipSym (scanMid a y) ≠ s0 := by
  cases y with
  | s0 => exact absurd rfl hy
  | s1 =>
    cases a with
    | zero => simp [scanMid, flipSym]
    | succ n =>
      cases n with
      | zero => simp [scanMid, flipSym]
      | succ n =>
        cases n with
        | zero => simp [scanMid, flipSym]
        | succ n => simp [scanMid, flipSym]
  | s2 =>
    cases a with
    | zero => simp [scanMid, flipSym]
    | succ n =>
      cases n with
      | zero => simp [scanMid, flipSym]
      | succ n =>
        cases n with
        | zero => simp [scanMid, flipSym]
        | succ n => simp [scanMid, flipSym]

/-- `dangerStep` from a state `≤ 2` on a non-`s0` cell is `≤ 3`,
and is `≠ 3` unless `d = 2` and `(a, y)` is a death pattern
(rephrased via `adStep_dies` for the `d = 2` case). -/
theorem dangerStep_ne_three_of_not_pattern (a d : Nat) (y : Sym)
    (ha : a ≤ 2) (hd : d ≤ 2) (hy : y ≠ s0)
    (hnotpat : ¬ ((a = 0 ∧ d = 2 ∧ y = s1) ∨ (a = 1 ∧ d = 2 ∧ y = s2) ∨
      (a = 2 ∧ d = 2 ∧ y = s1))) :
    dangerStep d (flipSym (scanMid a y)) ≠ 3 := by
  have ho : flipSym (scanMid a y) ≠ s0 := flip_scanMid_ne_s0 a y hy
  cases hd0 : d with
  | zero =>
    cases ho' : flipSym (scanMid a y) with
    | s0 => exact absurd ho' ho
    | s1 => simp [dangerStep]
    | s2 => simp [dangerStep]
  | succ d =>
    cases d with
    | zero =>
      cases ho' : flipSym (scanMid a y) with
      | s0 => exact absurd ho' ho
      | s1 => simp [dangerStep]
      | s2 => simp [dangerStep]
    | succ d =>
      cases d with
      | zero =>
        have hiff := (adStep_dies a y ha hy).mp
        intro h3
        apply hnotpat
        have hpat := hiff h3
        cases hpat with
        | inl h => exact Or.inl ⟨h.1, by omega, h.2⟩
        | inr h =>
          cases h with
          | inl h => exact Or.inr (Or.inl ⟨h.1, by omega, h.2⟩)
          | inr h => exact Or.inr (Or.inr ⟨h.1, by omega, h.2⟩)
      | succ d => omega

/-- First death pattern of the output fold, from a general start
state `(a, d)` with `a, d ≤ 2`. -/
theorem exists_first_pattern_aux (w : List Sym) (a d : Nat)
    (ha : a ≤ 2) (hd : d ≤ 2)
    (hz : ∀ z ∈ w, z ≠ s0)
    (halive : AliveFrom a w)
    (h3 : (adRun a d w).2 = 3) :
    ∃ pre z post, w = pre ++ z :: post ∧ (adRun a d pre).2 ≠ 3 ∧
      (((adRun a d pre).1 = 0 ∧ (adRun a d pre).2 = 2 ∧ z = s1) ∨
       ((adRun a d pre).1 = 1 ∧ (adRun a d pre).2 = 2 ∧ z = s2) ∨
       ((adRun a d pre).1 = 2 ∧ (adRun a d pre).2 = 2 ∧ z = s1)) := by
  induction w generalizing a d with
  | nil =>
    simp [adRun] at h3
    omega
  | cons y w ih =>
    have hy0 : y ≠ s0 := hz y (by simp)
    have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
    obtain ⟨hstep, halive'⟩ := aliveFrom_cons_inv a y w halive
    by_cases hpaty : (a = 0 ∧ d = 2 ∧ y = s1) ∨ (a = 1 ∧ d = 2 ∧ y = s2) ∨
        (a = 2 ∧ d = 2 ∧ y = s1)
    · refine ⟨[], y, w, rfl, by simp [adRun]; omega, ?_⟩
      cases hpaty with
      | inl h =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨rfl, rfl, rfl⟩
      | inr h =>
        cases h with
        | inl h =>
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        | inr h =>
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · have hd'ne : dangerStep d (flipSym (scanMid a y)) ≠ 3 :=
        dangerStep_ne_three_of_not_pattern a d y ha hd hy0 hpaty
      have hd'le : dangerStep d (flipSym (scanMid a y)) ≤ 2 := by
        have hle3 : ∀ (e : Nat) (z : Sym), e ≤ 2 → z ≠ s0 →
            dangerStep e z ≤ 3 := by
          intro e z he hz0
          cases z with
          | s0 => exact absurd rfl hz0
          | s1 =>
            cases e with
            | zero => decide
            | succ e =>
              cases e with
              | zero => decide
              | succ e =>
                cases e with
                | zero => decide
                | succ e => omega
          | s2 =>
            cases e with
            | zero => decide
            | succ e =>
              cases e with
              | zero => decide
              | succ e =>
                cases e with
                | zero => decide
                | succ e => omega
        have h3' := hle3 d (flipSym (scanMid a y)) hd
          (flip_scanMid_ne_s0 a y hy0)
        omega
      have hstep_a : dangerStep a y ≤ 2 := hstep
      have h3w : (adRun (dangerStep a y) (dangerStep d (flipSym (scanMid a y))) w).2 = 3 := h3
      obtain ⟨pre', z, post, hw_eq, hpre'_ne, hpat'⟩ :=
        ih _ _ hstep_a hd'le hz' halive' h3w
      refine ⟨y :: pre', z, post, by rw [hw_eq]; rfl, ?_, ?_⟩
      · have e : (adRun a d (y :: pre')).2 =
            (adRun (dangerStep a y) (dangerStep d (flipSym (scanMid a y))) pre').2 := rfl
        rw [e]
        exact hpre'_ne
      · have e1 : (adRun a d (y :: pre')).1 =
            (adRun (dangerStep a y) (dangerStep d (flipSym (scanMid a y))) pre').1 := rfl
        have e2 : (adRun a d (y :: pre')).2 =
            (adRun (dangerStep a y) (dangerStep d (flipSym (scanMid a y))) pre').2 := rfl
        rw [e1, e2]
        exact hpat'

/-- First death pattern of the output fold from `(0, 0)`. -/
theorem exists_first_pattern (p : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (halive : AliveFrom 0 p)
    (h3 : (adRun 0 0 p).2 = 3) :
    ∃ pre z post, p = pre ++ z :: post ∧ (adRun 0 0 pre).2 ≠ 3 ∧
      (((adRun 0 0 pre).1 = 0 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1) ∨
       ((adRun 0 0 pre).1 = 1 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s2) ∨
       ((adRun 0 0 pre).1 = 2 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1)) :=
  exists_first_pattern_aux p 0 0 (by simp) (by simp) hz halive h3

/-- A pattern-free, zero-free, alive, `s1`-headed word of length 4 is
forced to `[s1, s1, s1, s2]`: the `[s1, s1]` start from
`pattern_free_prefix_one_one`, the third cell must be `s1` (a second
`s2` dies from danger state 2), and the fourth must be `s2` (pattern-
freeness at `(0, 2)`). -/
theorem pattern_free_prefix_four (w : List Sym)
    (hw : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 0 w)
    (hd : (adRun 0 0 w).2 ≠ 3)
    (hhead : ∃ r, w = s1 :: r) (hlen : w.length = 4) :
    w = [s1, s1, s1, s2] := by
  have hge2 : 2 ≤ w.length := by omega
  obtain ⟨r, hr⟩ := pattern_free_prefix_one_one w hw halive hd hhead hge2
  obtain ⟨c2, c3, rfl⟩ : ∃ c2 c3, r = [c2, c3] := by
    cases r with
    | nil => simp [hr] at hlen
    | cons c2 r =>
      cases r with
      | nil => simp [hr] at hlen
      | cons c3 r =>
        cases r with
        | nil => exact ⟨c2, c3, rfl⟩
        | cons c4 r => simp [hr] at hlen
  have hw' : w = [s1, s1, c2, c3] := hr
  have hc2 : c2 ≠ s0 := hw c2 (by rw [hw']; simp)
  have hc3 : c3 ≠ s0 := hw c3 (by rw [hw']; simp)
  have halive' : AliveFrom 0 [s1, s1, c2, c3] := by rw [← hw']; exact halive
  have h1 : AliveFrom 1 [s1, c2, c3] :=
    (aliveFrom_cons_inv 0 s1 [s1, c2, c3] halive').2
  have h2 : AliveFrom 2 [c2, c3] :=
    (aliveFrom_cons_inv 1 s1 [c2, c3] h1).2
  have hstep : dangerStep 2 c2 ≤ 2 := (aliveFrom_cons_inv 2 c2 [c3] h2).1
  have hc2eq : c2 = s1 := by
    cases c2 with
    | s0 => exact absurd rfl hc2
    | s1 => rfl
    | s2 => exact absurd hstep (by decide)
  subst hc2eq
  have hc3eq : c3 = s2 := by
    cases c3 with
    | s0 => exact absurd rfl hc3
    | s1 =>
      have h3 : (adRun 0 0 [s1, s1, s1, s1]).2 = 3 := by decide
      rw [hw'] at hd
      exact absurd h3 hd
    | s2 => rfl
  subst hc3eq
  exact hr

/-- The orbit induction with the pattern-ful case discharged by the
first-pattern analysis: even pattern positions are impossible,
positions ≥ 5 fall to the five-cell lemma, and positions 1 and 3
fall to the live fold, the region fold, or the miss hypotheses
`H1`/`H3`. -/
theorem tickIter_safe_of_miss
    (H1 : ∀ (n : Nat) (w : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = (s1 :: s2 :: w) ++ y :: x :: t →
      AliveFrom 0 (s1 :: s2 :: w) →
      dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3 →
      (∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
        (pre.foldl dangerStep 2) ≠ 3) →
      ((s1 :: flipSym x :: t).foldl dangerStep 0) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) →
      ¬ Dangerous (tickWord (tickIter n)))
    (H3 : ∀ (n : Nat) (w : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = (s1 :: s1 :: w) ++ y :: x :: t →
      AliveFrom 0 (s1 :: s1 :: w) →
      dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3 →
      (∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
        (pre.foldl dangerStep 1) ≠ 3) →
      ((s1 :: flipSym x :: t).foldl dangerStep 2) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) →
      ¬ Dangerous (tickWord (tickIter n)))
    (Hfree4 : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s1, s1, s2] ++ s2 :: x :: t → False)
    (Hfree2 : ∀ (n : Nat) (t : List Sym),
      tickIter n = [s1, s1] ++ s2 :: s2 :: t →
      (([s1, s1] ++ t).foldl dangerStep 1) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) → False)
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
          · -- pattern-ful deadcopy tick: first-pattern analysis
            have hz' : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
              intro z hzmem
              apply hz
              rw [hw']
              exact hzmem
            have hz_p : ∀ z ∈ p, z ≠ s0 :=
              fun z hzmem => hz' z (by simp [hzmem])
            obtain ⟨pre, z, post, hp_eq, hpre_ne, hpatz⟩ :=
              exists_first_pattern p hz_p halive hpat
            have hpre_alive : AliveFrom 0 pre := by
              intro u c v huv
              exact halive u c (v ++ z :: post) (by rw [hp_eq, huv]; simp [List.append_assoc])
            have hpre_hz : ∀ zz ∈ pre, zz ≠ s0 :=
              fun zz hzmem => hz_p zz (by rw [hp_eq]; simp [hzmem])
            by_cases hge5 : 5 ≤ pre.length
            · -- late pattern: five-cell adjusted-fold lemma
              rw [hw']
              have hlenp : 2 ≤ p.length := by
                have hlen1 : p.length = pre.length + (post.length + 1) := by
                  rw [hp_eq]; simp [List.length_append]
                omega
              have hO : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
                cases p with
                | nil => simp at hlenp
                | cons c0 p =>
                  cases p with
                  | nil => simp at hlenp
                  | cons c1 p =>
                    exact ⟨flipSym (scanMid 0 c0),
                      flipSym (scanMid (dangerStep 0 c0) c1),
                      (scanMids (dangerStep (dangerStep 0 c0) c1) p).map flipSym, rfl⟩
              obtain ⟨o1, o2, O', hO⟩ := hO
              have hpf5 : (adRun 0 0 (p.take 5)).2 ≠ 3 := by
                obtain ⟨pre5, preR, hpre5, hpre5len⟩ :
                    ∃ a b, pre = a ++ b ∧ a.length = 5 :=
                  ⟨pre.take 5, pre.drop 5, (List.take_append_drop 5 pre).symm, by
                    rw [List.length_take]
                    exact Nat.min_eq_left hge5⟩
                have hp_eq2 : p = pre5 ++ (preR ++ z :: post) := by
                  rw [hp_eq, hpre5]
                  simp [List.append_assoc]
                have htake_pre : p.take 5 = pre5 := by
                  rw [hp_eq2, ← hpre5len]
                  exact List.take_left
                intro h3take
                apply hpre_ne
                rw [htake_pre] at h3take
                have h3full := adRun_snd_eq_three_of_prefix 0 0 pre5 preR h3take
                rw [← hpre5] at h3full
                exact h3full
              have hlen5 : 5 ≤ p.length := by
                have hlen1 : p.length = pre.length + (post.length + 1) := by
                  rw [hp_eq]; simp [List.length_append]
                omega
              exact not_dangerous_of_deadcopy_pattern_late p y x t o1 o2 O' hz'
                halive hdeath hO hlen5 hpf5
            · -- |pre| ≤ 4: parity excludes even; enumerate 1 and 3
              by_cases heven : pre.length % 2 = 0
              · exfalso
                by_cases hpre0 : pre.length = 0
                · cases pre with
                  | nil =>
                    have h2ne : (adRun 0 0 ([] : List Sym)).2 ≠ 2 := by decide
                    cases hpatz with
                    | inl h => exact h2ne h.2.1
                    | inr h =>
                      cases h with
                      | inl h => exact h2ne h.2.1
                      | inr h => exact h2ne h.2.1
                  | cons c0 pre' => simp at hpre0
                · have hpre2 : 2 ≤ pre.length := by omega
                  have hphead : ∃ r, pre = s1 :: r := by
                    obtain ⟨r, hr⟩ := hhead
                    cases pre with
                    | nil => simp at hpre2
                    | cons c0 pre' =>
                      have hhead_eq : tickIter n = c0 :: (pre' ++ z :: post ++ y :: x :: t) := by
                        rw [hw', hp_eq]
                        simp [List.append_assoc]
                      rw [hr] at hhead_eq
                      have hc0 : s1 = c0 := by
                        simp only [List.cons.injEq] at hhead_eq
                        exact hhead_eq.1
                      subst hc0
                      exact ⟨pre', rfl⟩
                  have hstart : ∃ r, pre = s1 :: s1 :: r :=
                    pattern_free_prefix_one_one pre hpre_hz hpre_alive hpre_ne
                      hphead hpre2
                  have hend := (adRun_pattern_free_of_one_one pre hpre_hz
                    hpre_alive hpre_ne hstart).1 heven
                  cases hpatz with
                  | inl h => exact absurd h.2.1 (by rw [hend]; decide)
                  | inr h =>
                    cases h with
                    | inl h => exact absurd h.2.1 (by rw [hend]; decide)
                    | inr h => exact absurd h.2.1 (by rw [hend]; decide)
              · -- odd |pre| ∈ {1, 3} since ≤ 4
                have hpar : pre.length % 2 = 1 := by omega
                by_cases hpre1 : pre.length = 1
                · -- fp = 1: pre = [s1], z = s2
                  obtain ⟨c0, rfl⟩ : ∃ c0, pre = [c0] := by
                    cases pre with
                    | nil => simp at hpre1
                    | cons c0 pre =>
                      cases pre with
                      | nil => exact ⟨c0, rfl⟩
                      | cons c1 pre =>
                        simp only [List.length_cons] at hpre1
                        omega
                  have hc0 : c0 ≠ s0 := hpre_hz c0 (by simp)
                  have hz2 : z ≠ s0 := hz' z (by rw [hp_eq]; simp)
                  have hstate1 : (adRun 0 0 [c0]).1 = 1 ∧ (adRun 0 0 [c0]).2 = 2 ∧ z = s2 := by
                    cases c0 with
                    | s0 => exact absurd rfl hc0
                    | s1 =>
                      cases hpatz with
                      | inl h => exact absurd h.1 (by decide)
                      | inr h =>
                        cases h with
                        | inl h => exact h
                        | inr h => exact absurd h.1 (by decide)
                    | s2 =>
                      cases hpatz with
                      | inl h => exact absurd h.2.1 (by decide)
                      | inr h =>
                        cases h with
                        | inl h => exact absurd h.2.1 (by decide)
                        | inr h => exact absurd h.2.1 (by decide)
                  have hc0s1 : c0 = s1 := by
                    cases c0 with
                    | s0 => exact absurd rfl hc0
                    | s1 => rfl
                    | s2 => exact absurd hstate1.1 (by decide)
                  subst hc0s1
                  obtain ⟨-, -, rfl⟩ := hstate1
                  have hpform : p = s1 :: s2 :: post := by
                    rw [hp_eq]
                    rfl
                  have halive1 : AliveFrom 1 post := by
                    have h1 : AliveFrom 1 (s2 :: post) :=
                      (aliveFrom_cons_inv 0 s1 (s2 :: post) (by
                        rw [← hpform]; exact halive)).2
                    exact (aliveFrom_cons_inv 1 s2 post h1).2
                  by_cases hhit : ∃ pre' post',
                      (scanMids 1 post).map flipSym = pre' ++ post' ∧
                      (pre'.foldl dangerStep 2) = 3
                  · obtain ⟨pre', post', hpre', hhit3⟩ := hhit
                    rw [hw']
                    have hO : (scanMids 0 p).map flipSym =
                        s2 :: s2 :: (scanMids 1 post).map flipSym := by
                      rw [hpform]
                      have e : scanMids 0 (s1 :: s2 :: post) =
                          scanMids 0 [s1, s2] ++ scanMids 1 post := by
                        show scanMids 0 ([s1, s2] ++ post) = _
                        rw [scanMids_append]
                        rfl
                      rw [e]
                      simp [scanMids, dangerStep, scanMid, flipSym]
                    exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t
                      s2 s2 ((scanMids 1 post).map flipSym) pre' post' halive
                      hdeath hO hpre' (by
                        have e2 : dangerStep 1 (flipSym s2) = 2 := rfl
                        rw [e2]; exact hhit3)
                  · have hmiss : ∀ pre' post',
                        (scanMids 1 post).map flipSym = pre' ++ post' →
                        (pre'.foldl dangerStep 2) ≠ 3 :=
                      fun pre' post' hpre' heq => hhit ⟨pre', post', hpre', heq⟩
                    by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                    · obtain ⟨u, s, hs, ht⟩ := hkill
                      rw [hw']
                      have hres := not_dangerous_tickWord_of_deadcopy p y x t u s
                        halive hdeath (by rw [hpform]; simp) hs ht
                      exact hpform.symm ▸ hres
                    · by_cases hreg2 : ((s1 :: flipSym x :: t).foldl dangerStep 0) = 2
                      · exact H1 n post y x t (by rw [← hpform]; exact hw')
                          (by rw [hpform] at halive; exact halive) (by
                            rw [hpform] at hdeath; exact hdeath) hmiss hreg2 hkill
                      · rw [hw']
                        have hres := not_dangerous_of_fp1_miss_region post y x t
                          (by rw [hpform] at hz'; exact hz') halive1 hmiss (by
                            rw [hpform] at hdeath; exact hdeath) hreg2
                        exact hpform.symm ▸ hres
                · -- fp = 3: pre = [s1, s1, s1], z = s1
                  have hpre3 : pre.length = 3 := by omega
                  obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2, pre = [c0, c1, c2] := by
                    cases pre with
                    | nil => simp at hpre3
                    | cons c0 pre =>
                      cases pre with
                      | nil => simp at hpre3
                      | cons c1 pre =>
                        cases pre with
                        | nil => simp at hpre3
                        | cons c2 pre =>
                          cases pre with
                          | nil => exact ⟨c0, c1, c2, rfl⟩
                          | cons c3 pre =>
                            simp only [List.length_cons] at hpre3
                            omega
                  have hc0 : c0 ≠ s0 := hpre_hz c0 (by simp)
                  have hc1 : c1 ≠ s0 := hpre_hz c1 (by simp)
                  have hc2 : c2 ≠ s0 := hpre_hz c2 (by simp)
                  have hz2 : z ≠ s0 := hz' z (by rw [hp_eq]; simp)
                  have hc0s1 : c0 = s1 := by
                    obtain ⟨r, hr⟩ := hhead
                    have hhead_eq : tickIter n = c0 :: (c1 :: c2 :: z :: post ++ y :: x :: t) := by
                      rw [hw', hp_eq]
                      simp [List.append_assoc]
                    rw [hr] at hhead_eq
                    simp only [List.cons.injEq] at hhead_eq
                    exact hhead_eq.1.symm
                  subst hc0s1
                  cases c1 with
                  | s0 => exact absurd rfl hc1
                  | s2 => simp [adRun, adStep, dangerStep, scanMid, flipSym] at hpre_ne
                  | s1 =>
                    cases c2 with
                    | s0 => exact absurd rfl hc2
                    | s2 =>
                      have h1 : AliveFrom 1 [s1, s2] :=
                        (aliveFrom_cons_inv 0 s1 [s1, s2] hpre_alive).2
                      have h2 : AliveFrom 2 [s2] :=
                        (aliveFrom_cons_inv 1 s1 [s2] h1).2
                      have hle := (aliveFrom_cons_inv 2 s2 ([] : List Sym) h2).1
                      exact absurd hle (by decide)
                    | s1 =>
                      have hstate3 : (adRun 0 0 [s1, s1, s1]).1 = 0 ∧
                          (adRun 0 0 [s1, s1, s1]).2 = 2 ∧ z = s1 := by
                        cases hpatz with
                        | inl h => exact h
                        | inr h =>
                          cases h with
                          | inl h => exact absurd h.1 (by decide)
                          | inr h => exact absurd h.1 (by decide)
                      obtain ⟨-, -, rfl⟩ := hstate3
                      have hpform : p = s1 :: s1 :: (s1 :: s1 :: post) := by
                        rw [hp_eq]
                        rfl
                      have halive2 : AliveFrom 2 (s1 :: s1 :: post) := by
                        have h1 : AliveFrom 1 (s1 :: s1 :: s1 :: post) :=
                          (aliveFrom_cons_inv 0 s1 (s1 :: s1 :: s1 :: post) (by
                            rw [← hpform]; exact halive)).2
                        have h2 : AliveFrom 2 (s1 :: s1 :: post) :=
                          (aliveFrom_cons_inv 1 s1 (s1 :: s1 :: post) h1).2
                        exact h2
                      by_cases hhit : ∃ pre' post',
                          (scanMids 2 (s1 :: s1 :: post)).map flipSym = pre' ++ post' ∧
                          (pre'.foldl dangerStep 1) = 3
                      · obtain ⟨pre', post', hpre', hhit3⟩ := hhit
                        rw [hw']
                        have hO : (scanMids 0 p).map flipSym =
                            s2 :: s1 :: (scanMids 2 (s1 :: s1 :: post)).map flipSym := by
                          rw [hpform]
                          have e : scanMids 0 (s1 :: s1 :: (s1 :: s1 :: post)) =
                              scanMids 0 [s1, s1] ++ scanMids 2 (s1 :: s1 :: post) := by
                            show scanMids 0 ([s1, s1] ++ (s1 :: s1 :: post)) = _
                            rw [scanMids_append]
                            rfl
                          rw [e]
                          simp [scanMids, dangerStep, scanMid, flipSym]
                        exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t
                          s2 s1 ((scanMids 2 (s1 :: s1 :: post)).map flipSym) pre' post'
                          halive hdeath hO hpre' (by
                            have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
                            rw [e2]; exact hhit3)
                      · have hmiss : ∀ pre' post',
                            (scanMids 2 (s1 :: s1 :: post)).map flipSym = pre' ++ post' →
                            (pre'.foldl dangerStep 1) ≠ 3 :=
                          fun pre' post' hpre' hheq => hhit ⟨pre', post', hpre', hheq⟩
                        by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                        · obtain ⟨u, s, hs, ht⟩ := hkill
                          rw [hw']
                          have hres := not_dangerous_tickWord_of_deadcopy p y x t u s
                            halive hdeath (by rw [hpform]; simp) hs ht
                          exact hpform.symm ▸ hres
                        · by_cases hreg2 : ((s1 :: flipSym x :: t).foldl dangerStep 2) = 2
                          · exact H3 n (s1 :: s1 :: post) y x t (by
                              rw [← hpform]; exact hw') (by
                              rw [hpform] at halive; exact halive) (by
                              rw [hpform] at hdeath; exact hdeath) hmiss hreg2 hkill
                          · rw [hw']
                            have hres := not_dangerous_of_fp3_miss_region (s1 :: s1 :: post) y x t
                              (by
                                have hzz := hz'
                                rw [hpform] at hzz
                                exact hzz) halive2 hmiss (by
                                simp only [List.length_cons]; omega) (by
                                rw [hpform] at hdeath; exact hdeath) hreg2
                            exact hpform.symm ▸ hres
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
            by_cases h4 : p.length = 4
            · have hp4 : p = [s1, s1, s1, s2] :=
                pattern_free_prefix_four p
                  (fun z hzmem => hz' z (by simp [hzmem])) halive hpat hphead h4
              subst hp4
              have hy2 : y = s2 := by
                have hfold : ([s1, s1, s1, s2] : List Sym).foldl dangerStep 0 = 2 := rfl
                rw [hfold] at hdeath
                cases y with
                | s0 => exact absurd rfl (hz' s0 (by simp))
                | s1 => simp [dangerStep] at hdeath
                | s2 => rfl
              subst hy2
              exact absurd (Hfree4 n x t hw') (by simp)
            rw [hw']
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
                  have hy2 : y = s2 := by
                    have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := rfl
                    rw [hfold] at hdeath
                    cases y with
                    | s0 => exact absurd rfl (hz' s0 (by simp))
                    | s1 => simp [dangerStep] at hdeath
                    | s2 => rfl
                  subst hy2
                  by_cases ht22 : ∃ t', t = s2 :: s2 :: t'
                  · exact not_dangerous_of_deadcopy_pattern_free [s1, s1] s2 s2 t hz'
                      halive hdeath hpat hstart
                      (Or.inr ⟨rfl, Or.inr ⟨rfl, ht22⟩⟩)
                  · by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                    · obtain ⟨u, s, hs, ht⟩ := hkill
                      exact not_dangerous_tickWord_of_deadcopy [s1, s1] s2 s2 t u s
                        aliveFrom_one_one hdeath (by simp) hs ht
                    · by_cases hreg2 : (([s1, s1] ++ t).foldl dangerStep 1) = 2
                      · exact absurd (Hfree2 n t hw' hreg2 hkill) (by simp)
                      · -- region from 1 over [s1, s1] ++ t ends ≠ 2: copied_ne_two
                        have hdeath' : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by
                          simp [dangerStep]
                        have hres := not_dangerous_tickWord_of_deadcopy_copied_ne_two
                          [s1, s1] s2 s2 t s2 s1 [] aliveFrom_one_one hdeath'
                          (by simp [scanMids, dangerStep, scanMid, flipSym]) (by
                            have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := rfl
                            rw [hfold]
                            have hscan : scanLast 2 s2 = s2 := rfl
                            rw [hscan]
                            have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
                            rw [e2]
                            have e3 : ([] ++ [flipSym s2, flipSym s2] ++ t) =
                                ([s1, s1] ++ t) := by
                              simp [flipSym, List.append_assoc]
                            -- fold over [] ++ [s1, s1] ++ t from 1: defeq to hreg2's negand
                            simpa [flipSym, dangerStep] using hreg2)
                        exact hres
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

/-- `CounterSafe` (WC-112) from the two miss hypotheses and `Hfree`,
via the proved bridges. -/
theorem counterSafe_of_miss
    (H1 : ∀ (n : Nat) (w : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = (s1 :: s2 :: w) ++ y :: x :: t →
      AliveFrom 0 (s1 :: s2 :: w) →
      dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3 →
      (∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
        (pre.foldl dangerStep 2) ≠ 3) →
      ((s1 :: flipSym x :: t).foldl dangerStep 0) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) →
      ¬ Dangerous (tickWord (tickIter n)))
    (H3 : ∀ (n : Nat) (w : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = (s1 :: s1 :: w) ++ y :: x :: t →
      AliveFrom 0 (s1 :: s1 :: w) →
      dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3 →
      (∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
        (pre.foldl dangerStep 1) ≠ 3) →
      ((s1 :: flipSym x :: t).foldl dangerStep 2) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) →
      ¬ Dangerous (tickWord (tickIter n)))
    (Hfree4 : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s1, s1, s2] ++ s2 :: x :: t → False)
    (Hfree2 : ∀ (n : Nat) (t : List Sym),
      tickIter n = [s1, s1] ++ s2 :: s2 :: t →
      (([s1, s1] ++ t).foldl dangerStep 1) = 2 →
      (¬ ∃ u s, Kills s ∧ t = u ++ s) → False) :
    Targets.CounterSafe :=
  CounterSafeFromIterates VisitWordCorrect
    (fun n => (tickIter_safe_of_miss H1 H3 Hfree4 Hfree2 n).2.1)

/-- The `tickIter` induction of `tickIter_safe_of_miss`, with the
four miss hypotheses replaced by the single global hypothesis that no
iterate is a bad configuration: the former hypothesis applications
become `BadConfig` witnesses contradicting `Hbad`. -/
theorem tickIter_safe_of_notBad
    (Hbad : ∀ n, ¬ BadConfig (tickIter n)) (n : Nat) :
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
          · -- pattern-ful deadcopy tick: first-pattern analysis
            have hz' : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
              intro z hzmem
              apply hz
              rw [hw']
              exact hzmem
            have hz_p : ∀ z ∈ p, z ≠ s0 :=
              fun z hzmem => hz' z (by simp [hzmem])
            obtain ⟨pre, z, post, hp_eq, hpre_ne, hpatz⟩ :=
              exists_first_pattern p hz_p halive hpat
            have hpre_alive : AliveFrom 0 pre := by
              intro u c v huv
              exact halive u c (v ++ z :: post) (by rw [hp_eq, huv]; simp [List.append_assoc])
            have hpre_hz : ∀ zz ∈ pre, zz ≠ s0 :=
              fun zz hzmem => hz_p zz (by rw [hp_eq]; simp [hzmem])
            by_cases hge5 : 5 ≤ pre.length
            · -- late pattern: five-cell adjusted-fold lemma
              rw [hw']
              have hlenp : 2 ≤ p.length := by
                have hlen1 : p.length = pre.length + (post.length + 1) := by
                  rw [hp_eq]; simp [List.length_append]
                omega
              have hO : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
                cases p with
                | nil => simp at hlenp
                | cons c0 p =>
                  cases p with
                  | nil => simp at hlenp
                  | cons c1 p =>
                    exact ⟨flipSym (scanMid 0 c0),
                      flipSym (scanMid (dangerStep 0 c0) c1),
                      (scanMids (dangerStep (dangerStep 0 c0) c1) p).map flipSym, rfl⟩
              obtain ⟨o1, o2, O', hO⟩ := hO
              have hpf5 : (adRun 0 0 (p.take 5)).2 ≠ 3 := by
                obtain ⟨pre5, preR, hpre5, hpre5len⟩ :
                    ∃ a b, pre = a ++ b ∧ a.length = 5 :=
                  ⟨pre.take 5, pre.drop 5, (List.take_append_drop 5 pre).symm, by
                    rw [List.length_take]
                    exact Nat.min_eq_left hge5⟩
                have hp_eq2 : p = pre5 ++ (preR ++ z :: post) := by
                  rw [hp_eq, hpre5]
                  simp [List.append_assoc]
                have htake_pre : p.take 5 = pre5 := by
                  rw [hp_eq2, ← hpre5len]
                  exact List.take_left
                intro h3take
                apply hpre_ne
                rw [htake_pre] at h3take
                have h3full := adRun_snd_eq_three_of_prefix 0 0 pre5 preR h3take
                rw [← hpre5] at h3full
                exact h3full
              have hlen5 : 5 ≤ p.length := by
                have hlen1 : p.length = pre.length + (post.length + 1) := by
                  rw [hp_eq]; simp [List.length_append]
                omega
              exact not_dangerous_of_deadcopy_pattern_late p y x t o1 o2 O' hz'
                halive hdeath hO hlen5 hpf5
            · -- |pre| ≤ 4: parity excludes even; enumerate 1 and 3
              by_cases heven : pre.length % 2 = 0
              · exfalso
                by_cases hpre0 : pre.length = 0
                · cases pre with
                  | nil =>
                    have h2ne : (adRun 0 0 ([] : List Sym)).2 ≠ 2 := by decide
                    cases hpatz with
                    | inl h => exact h2ne h.2.1
                    | inr h =>
                      cases h with
                      | inl h => exact h2ne h.2.1
                      | inr h => exact h2ne h.2.1
                  | cons c0 pre' => simp at hpre0
                · have hpre2 : 2 ≤ pre.length := by omega
                  have hphead : ∃ r, pre = s1 :: r := by
                    obtain ⟨r, hr⟩ := hhead
                    cases pre with
                    | nil => simp at hpre2
                    | cons c0 pre' =>
                      have hhead_eq : tickIter n = c0 :: (pre' ++ z :: post ++ y :: x :: t) := by
                        rw [hw', hp_eq]
                        simp [List.append_assoc]
                      rw [hr] at hhead_eq
                      have hc0 : s1 = c0 := by
                        simp only [List.cons.injEq] at hhead_eq
                        exact hhead_eq.1
                      subst hc0
                      exact ⟨pre', rfl⟩
                  have hstart : ∃ r, pre = s1 :: s1 :: r :=
                    pattern_free_prefix_one_one pre hpre_hz hpre_alive hpre_ne
                      hphead hpre2
                  have hend := (adRun_pattern_free_of_one_one pre hpre_hz
                    hpre_alive hpre_ne hstart).1 heven
                  cases hpatz with
                  | inl h => exact absurd h.2.1 (by rw [hend]; decide)
                  | inr h =>
                    cases h with
                    | inl h => exact absurd h.2.1 (by rw [hend]; decide)
                    | inr h => exact absurd h.2.1 (by rw [hend]; decide)
              · -- odd |pre| ∈ {1, 3} since ≤ 4
                have hpar : pre.length % 2 = 1 := by omega
                by_cases hpre1 : pre.length = 1
                · -- fp = 1: pre = [s1], z = s2
                  obtain ⟨c0, rfl⟩ : ∃ c0, pre = [c0] := by
                    cases pre with
                    | nil => simp at hpre1
                    | cons c0 pre =>
                      cases pre with
                      | nil => exact ⟨c0, rfl⟩
                      | cons c1 pre =>
                        simp only [List.length_cons] at hpre1
                        omega
                  have hc0 : c0 ≠ s0 := hpre_hz c0 (by simp)
                  have hz2 : z ≠ s0 := hz' z (by rw [hp_eq]; simp)
                  have hstate1 : (adRun 0 0 [c0]).1 = 1 ∧ (adRun 0 0 [c0]).2 = 2 ∧ z = s2 := by
                    cases c0 with
                    | s0 => exact absurd rfl hc0
                    | s1 =>
                      cases hpatz with
                      | inl h => exact absurd h.1 (by decide)
                      | inr h =>
                        cases h with
                        | inl h => exact h
                        | inr h => exact absurd h.1 (by decide)
                    | s2 =>
                      cases hpatz with
                      | inl h => exact absurd h.2.1 (by decide)
                      | inr h =>
                        cases h with
                        | inl h => exact absurd h.2.1 (by decide)
                        | inr h => exact absurd h.2.1 (by decide)
                  have hc0s1 : c0 = s1 := by
                    cases c0 with
                    | s0 => exact absurd rfl hc0
                    | s1 => rfl
                    | s2 => exact absurd hstate1.1 (by decide)
                  subst hc0s1
                  obtain ⟨-, -, rfl⟩ := hstate1
                  have hpform : p = s1 :: s2 :: post := by
                    rw [hp_eq]
                    rfl
                  have halive1 : AliveFrom 1 post := by
                    have h1 : AliveFrom 1 (s2 :: post) :=
                      (aliveFrom_cons_inv 0 s1 (s2 :: post) (by
                        rw [← hpform]; exact halive)).2
                    exact (aliveFrom_cons_inv 1 s2 post h1).2
                  by_cases hhit : ∃ pre' post',
                      (scanMids 1 post).map flipSym = pre' ++ post' ∧
                      (pre'.foldl dangerStep 2) = 3
                  · obtain ⟨pre', post', hpre', hhit3⟩ := hhit
                    rw [hw']
                    have hO : (scanMids 0 p).map flipSym =
                        s2 :: s2 :: (scanMids 1 post).map flipSym := by
                      rw [hpform]
                      have e : scanMids 0 (s1 :: s2 :: post) =
                          scanMids 0 [s1, s2] ++ scanMids 1 post := by
                        show scanMids 0 ([s1, s2] ++ post) = _
                        rw [scanMids_append]
                        rfl
                      rw [e]
                      simp [scanMids, dangerStep, scanMid, flipSym]
                    exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t
                      s2 s2 ((scanMids 1 post).map flipSym) pre' post' halive
                      hdeath hO hpre' (by
                        have e2 : dangerStep 1 (flipSym s2) = 2 := rfl
                        rw [e2]; exact hhit3)
                  · have hmiss : ∀ pre' post',
                        (scanMids 1 post).map flipSym = pre' ++ post' →
                        (pre'.foldl dangerStep 2) ≠ 3 :=
                      fun pre' post' hpre' heq => hhit ⟨pre', post', hpre', heq⟩
                    by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                    · obtain ⟨u, s, hs, ht⟩ := hkill
                      rw [hw']
                      have hres := not_dangerous_tickWord_of_deadcopy p y x t u s
                        halive hdeath (by rw [hpform]; simp) hs ht
                      exact hpform.symm ▸ hres
                    · by_cases hreg2 : ((s1 :: flipSym x :: t).foldl dangerStep 0) = 2
                      · exfalso
                        apply Hbad n
                        rw [hw', hpform]
                        exact badConfig_of_fp1 post y x t
                          (by rw [← hpform]; exact hz') halive1 hmiss (by
                            rw [hpform] at hdeath; exact hdeath) hreg2 hkill
                      · rw [hw']
                        have hres := not_dangerous_of_fp1_miss_region post y x t
                          (by rw [hpform] at hz'; exact hz') halive1 hmiss (by
                            rw [hpform] at hdeath; exact hdeath) hreg2
                        exact hpform.symm ▸ hres
                · -- fp = 3: pre = [s1, s1, s1], z = s1
                  have hpre3 : pre.length = 3 := by omega
                  obtain ⟨c0, c1, c2, rfl⟩ : ∃ c0 c1 c2, pre = [c0, c1, c2] := by
                    cases pre with
                    | nil => simp at hpre3
                    | cons c0 pre =>
                      cases pre with
                      | nil => simp at hpre3
                      | cons c1 pre =>
                        cases pre with
                        | nil => simp at hpre3
                        | cons c2 pre =>
                          cases pre with
                          | nil => exact ⟨c0, c1, c2, rfl⟩
                          | cons c3 pre =>
                            simp only [List.length_cons] at hpre3
                            omega
                  have hc0 : c0 ≠ s0 := hpre_hz c0 (by simp)
                  have hc1 : c1 ≠ s0 := hpre_hz c1 (by simp)
                  have hc2 : c2 ≠ s0 := hpre_hz c2 (by simp)
                  have hz2 : z ≠ s0 := hz' z (by rw [hp_eq]; simp)
                  have hc0s1 : c0 = s1 := by
                    obtain ⟨r, hr⟩ := hhead
                    have hhead_eq : tickIter n = c0 :: (c1 :: c2 :: z :: post ++ y :: x :: t) := by
                      rw [hw', hp_eq]
                      simp [List.append_assoc]
                    rw [hr] at hhead_eq
                    simp only [List.cons.injEq] at hhead_eq
                    exact hhead_eq.1.symm
                  subst hc0s1
                  cases c1 with
                  | s0 => exact absurd rfl hc1
                  | s2 => simp [adRun, adStep, dangerStep, scanMid, flipSym] at hpre_ne
                  | s1 =>
                    cases c2 with
                    | s0 => exact absurd rfl hc2
                    | s2 =>
                      have h1 : AliveFrom 1 [s1, s2] :=
                        (aliveFrom_cons_inv 0 s1 [s1, s2] hpre_alive).2
                      have h2 : AliveFrom 2 [s2] :=
                        (aliveFrom_cons_inv 1 s1 [s2] h1).2
                      have hle := (aliveFrom_cons_inv 2 s2 ([] : List Sym) h2).1
                      exact absurd hle (by decide)
                    | s1 =>
                      have hstate3 : (adRun 0 0 [s1, s1, s1]).1 = 0 ∧
                          (adRun 0 0 [s1, s1, s1]).2 = 2 ∧ z = s1 := by
                        cases hpatz with
                        | inl h => exact h
                        | inr h =>
                          cases h with
                          | inl h => exact absurd h.1 (by decide)
                          | inr h => exact absurd h.1 (by decide)
                      obtain ⟨-, -, rfl⟩ := hstate3
                      have hpform : p = s1 :: s1 :: (s1 :: s1 :: post) := by
                        rw [hp_eq]
                        rfl
                      have halive2 : AliveFrom 2 (s1 :: s1 :: post) := by
                        have h1 : AliveFrom 1 (s1 :: s1 :: s1 :: post) :=
                          (aliveFrom_cons_inv 0 s1 (s1 :: s1 :: s1 :: post) (by
                            rw [← hpform]; exact halive)).2
                        have h2 : AliveFrom 2 (s1 :: s1 :: post) :=
                          (aliveFrom_cons_inv 1 s1 (s1 :: s1 :: post) h1).2
                        exact h2
                      by_cases hhit : ∃ pre' post',
                          (scanMids 2 (s1 :: s1 :: post)).map flipSym = pre' ++ post' ∧
                          (pre'.foldl dangerStep 1) = 3
                      · obtain ⟨pre', post', hpre', hhit3⟩ := hhit
                        rw [hw']
                        have hO : (scanMids 0 p).map flipSym =
                            s2 :: s1 :: (scanMids 2 (s1 :: s1 :: post)).map flipSym := by
                          rw [hpform]
                          have e : scanMids 0 (s1 :: s1 :: (s1 :: s1 :: post)) =
                              scanMids 0 [s1, s1] ++ scanMids 2 (s1 :: s1 :: post) := by
                            show scanMids 0 ([s1, s1] ++ (s1 :: s1 :: post)) = _
                            rw [scanMids_append]
                            rfl
                          rw [e]
                          simp [scanMids, dangerStep, scanMid, flipSym]
                        exact not_dangerous_tickWord_of_deadcopy_live_hits p y x t
                          s2 s1 ((scanMids 2 (s1 :: s1 :: post)).map flipSym) pre' post'
                          halive hdeath hO hpre' (by
                            have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
                            rw [e2]; exact hhit3)
                      · have hmiss : ∀ pre' post',
                            (scanMids 2 (s1 :: s1 :: post)).map flipSym = pre' ++ post' →
                            (pre'.foldl dangerStep 1) ≠ 3 :=
                          fun pre' post' hpre' hheq => hhit ⟨pre', post', hpre', hheq⟩
                        by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                        · obtain ⟨u, s, hs, ht⟩ := hkill
                          rw [hw']
                          have hres := not_dangerous_tickWord_of_deadcopy p y x t u s
                            halive hdeath (by rw [hpform]; simp) hs ht
                          exact hpform.symm ▸ hres
                        · by_cases hreg2 : ((s1 :: flipSym x :: t).foldl dangerStep 2) = 2
                          · exfalso
                            apply Hbad n
                            rw [hw', hpform]
                            exact badConfig_of_fp3 (s1 :: s1 :: post) y x t
                              (by rw [← hpform]; exact hz') halive2 hmiss
                              (by simp only [List.length_cons]; omega) (by
                                rw [hpform] at hdeath; exact hdeath) hreg2 hkill
                          · rw [hw']
                            have hres := not_dangerous_of_fp3_miss_region (s1 :: s1 :: post) y x t
                              (by
                                have hzz := hz'
                                rw [hpform] at hzz
                                exact hzz) halive2 hmiss (by
                                simp only [List.length_cons]; omega) (by
                                rw [hpform] at hdeath; exact hdeath) hreg2
                            exact hpform.symm ▸ hres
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
            by_cases h4 : p.length = 4
            · have hp4 : p = [s1, s1, s1, s2] :=
                pattern_free_prefix_four p
                  (fun z hzmem => hz' z (by simp [hzmem])) halive hpat hphead h4
              subst hp4
              have hy2 : y = s2 := by
                have hfold : ([s1, s1, s1, s2] : List Sym).foldl dangerStep 0 = 2 := rfl
                rw [hfold] at hdeath
                cases y with
                | s0 => exact absurd rfl (hz' s0 (by simp))
                | s1 => simp [dangerStep] at hdeath
                | s2 => rfl
              subst hy2
              by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
              · obtain ⟨u, s, hs, ht⟩ := hkill
                rw [hw']
                exact not_dangerous_tickWord_of_deadcopy [s1, s1, s1, s2] s2 x t u s
                  halive hdeath (by simp) hs ht
              · by_cases hreg2 : ((flipSym x :: t).foldl dangerStep 0) = 2
                · exfalso
                  apply Hbad n
                  rw [hw']
                  have hO : (scanMids 0 [s1, s1, s1, s2]).map flipSym =
                      s2 :: s1 :: [s2, s1] := by
                    simp [scanMids, dangerStep, scanMid, flipSym]
                  have hmiss1112 : ∀ pre post, ([s2, s1] : List Sym) = pre ++ post →
                      (pre.foldl dangerStep (dangerStep 1 (flipSym s1))) ≠ 3 := by
                    intro pre post hpre
                    have hlen : pre.length ≤ 2 := by
                      have hcc := congrArg List.length hpre
                      simp at hcc
                      omega
                    have hda : dangerStep 1 (flipSym s1) = 1 := rfl
                    rw [hda]
                    cases pre with
                    | nil => decide
                    | cons c0 pre =>
                      cases pre with
                      | nil =>
                        simp only [List.cons_append, List.nil_append,
                          List.cons.injEq] at hpre
                        obtain ⟨h0, -⟩ := hpre
                        subst h0
                        decide
                      | cons c1 pre =>
                        cases pre with
                        | nil =>
                          simp only [List.cons_append, List.nil_append,
                            List.cons.injEq] at hpre
                          obtain ⟨h0, h1, -⟩ := hpre
                          subst h0
                          subst h1
                          decide
                        | cons c2 pre => simp at hlen
                  have hred : (([s2, s1] ++ [flipSym (scanLast (([s1, s1, s1, s2] : List Sym).foldl dangerStep 0) s2), flipSym x] ++ t).foldl
                      dangerStep (dangerStep 1 (flipSym s1))) =
                      ((flipSym x :: t).foldl dangerStep 0) := by
                    have h1 : dangerStep 1 (flipSym s1) = 1 := rfl
                    have h2 : scanLast (([s1, s1, s1, s2] : List Sym).foldl dangerStep 0) s2 = s2 := rfl
                    rw [h1, h2]
                    simp only [flipSym, List.foldl_append, List.foldl_cons,
                      List.foldl_nil]
                    rfl
                  exact ⟨[s1, s1, s1, s2], s2, x, t, s2, s1, [s2, s1], rfl, halive,
                    hdeath, hO, hmiss1112, by rw [hred]; exact hreg2, hkill⟩
                · rw [hw']
                  have hO : (scanMids 0 [s1, s1, s1, s2]).map flipSym =
                      s2 :: s1 :: [s2, s1] := by
                    simp [scanMids, dangerStep, scanMid, flipSym]
                  have hred : (([s2, s1] ++ [flipSym (scanLast (([s1, s1, s1, s2] : List Sym).foldl dangerStep 0) s2), flipSym x] ++ t).foldl
                      dangerStep (dangerStep 1 (flipSym s1))) =
                      ((flipSym x :: t).foldl dangerStep 0) := by
                    have h1 : dangerStep 1 (flipSym s1) = 1 := rfl
                    have h2 : scanLast (([s1, s1, s1, s2] : List Sym).foldl dangerStep 0) s2 = s2 := rfl
                    rw [h1, h2]
                    simp only [flipSym, List.foldl_append, List.foldl_cons,
                      List.foldl_nil]
                    rfl
                  exact not_dangerous_tickWord_of_deadcopy_copied_ne_two
                    [s1, s1, s1, s2] s2 x t s2 s1 [s2, s1] halive hdeath hO
                    (by rw [hred]; exact hreg2)
            rw [hw']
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
                  have hy2 : y = s2 := by
                    have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := rfl
                    rw [hfold] at hdeath
                    cases y with
                    | s0 => exact absurd rfl (hz' s0 (by simp))
                    | s1 => simp [dangerStep] at hdeath
                    | s2 => rfl
                  subst hy2
                  by_cases ht22 : ∃ t', t = s2 :: s2 :: t'
                  · exact not_dangerous_of_deadcopy_pattern_free [s1, s1] s2 s2 t hz'
                      halive hdeath hpat hstart
                      (Or.inr ⟨rfl, Or.inr ⟨rfl, ht22⟩⟩)
                  · by_cases hkill : ∃ u s, Kills s ∧ t = u ++ s
                    · obtain ⟨u, s, hs, ht⟩ := hkill
                      exact not_dangerous_tickWord_of_deadcopy [s1, s1] s2 s2 t u s
                        aliveFrom_one_one hdeath (by simp) hs ht
                    · by_cases hreg2 : (([s1, s1] ++ t).foldl dangerStep 1) = 2
                      · exfalso
                        apply Hbad n
                        rw [hw']
                        have hdeath' : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by
                          simp [dangerStep]
                        have hmiss1 : ∀ pre post, ([] : List Sym) = pre ++ post →
                            (pre.foldl dangerStep (dangerStep 1 (flipSym s1))) ≠ 3 := by
                          intro pre post hpre
                          cases pre with
                          | nil => decide
                          | cons c pre => simp at hpre
                        have hreg : ((([] : List Sym) ++ [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2), flipSym s2] ++ t).foldl
                            dangerStep (dangerStep 1 (flipSym s1))) = 2 := by
                          have h2 : scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2 = s2 := rfl
                          have hda : dangerStep 1 (flipSym s1) = 1 := rfl
                          rw [h2, hda]
                          have e3 : (([] : List Sym) ++ [flipSym s2, flipSym s2] ++ t) = ([s1, s1] ++ t) := by
                            simp [flipSym, List.append_assoc]
                          rw [e3]
                          exact hreg2
                        exact badConfig_of_one_one s2 t hdeath' hmiss1 hreg hkill
                      · -- region from 1 over [s1, s1] ++ t ends ≠ 2: copied_ne_two
                        have hdeath' : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by
                          simp [dangerStep]
                        have hres := not_dangerous_tickWord_of_deadcopy_copied_ne_two
                          [s1, s1] s2 s2 t s2 s1 [] aliveFrom_one_one hdeath'
                          (by simp [scanMids, dangerStep, scanMid, flipSym]) (by
                            have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := rfl
                            rw [hfold]
                            have hscan : scanLast 2 s2 = s2 := rfl
                            rw [hscan]
                            have e2 : dangerStep 1 (flipSym s1) = 1 := rfl
                            rw [e2]
                            have e3 : ([] ++ [flipSym s2, flipSym s2] ++ t) =
                                ([s1, s1] ++ t) := by
                              simp [flipSym, List.append_assoc]
                            -- fold over [] ++ [s1, s1] ++ t from 1: defeq to hreg2's negand
                            simpa [flipSym, dangerStep] using hreg2)
                        exact hres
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

/-- `CounterSafe` (WC-112) from the global no-bad-configuration
hypothesis on the iterates, via the proved bridges. -/
theorem counterSafe_of_notBad (Hbad : ∀ n, ¬ BadConfig (tickIter n)) :
    Targets.CounterSafe :=
  CounterSafeFromIterates VisitWordCorrect
    (fun n => (tickIter_safe_of_notBad Hbad n).2.1)
end WilyCoyote.Solved

