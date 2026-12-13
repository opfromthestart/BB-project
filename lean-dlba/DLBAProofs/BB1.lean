import DLBAParity.Lemmas
/-!
# DP-004 `BB1`: BB_DLBA(1, 2) = 3

Lower bound: `champion1` halts in exactly 3 steps (`DLBAParity.champion1_halts`).

Upper bound: no 1-state machine halts later than 3 steps. Suppose one halted
at `t > 3`. Then the first 4 steps succeed and the configs `c0, …, c4` are all
defined. A 1-state machine's run from `bbStart 1` depends only on its four
transition entries, each `none` or `some (0, w, d)` (9 outcomes; the next state
is forced to `0 : Fin 1`). The finite kernel checks below (9 chunks of
9×9×9, one per outcome of the lend entry) verify that for every entry tuple,
either `run 4` halts or some `c_j = c_k` (`j < k ≤ 4`) repeats. A repeat with
halting at `t` contradicts determinism (periodicity via `run_add`), in the
same style as `haltsAt_unique`.

Compiled without Mathlib on purpose: the kernel `decide` checks stay within a
4 GB memory cap (they were verified chunk by chunk under `lean -M 4096`).

Machine facts originate from the Busy Beaver Challenge community
(https://gamer6969795.github.io/BB-project/).
-/

namespace DLBAParity.Solved

open DLBAParity

/-- A machine built from four entries (lend, work 0, work 1, rend). -/
private def mkMachine (e0 e1 e2 e3 : Option (Fin 1 × Cell × Dir)) : Machine 1 where
  δ _ c := match c with
    | .lend => e0
    | .work 0 => e1
    | .work 1 => e2
    | .rend => e3

/-- `Fin 2` cases, core only. -/
private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have h := a.isLt
  have hv : a.val = 0 ∨ a.val = 1 := by omega
  rcases hv with hv | hv
  · exact Or.inl (Fin.ext hv)
  · exact Or.inr (Fin.ext hv)

/-- Every 1-state machine equals `mkMachine` of its four entries. -/
private theorem machine_eq_mk (M : Machine 1) :
    M = mkMachine (M.δ 0 .lend) (M.δ 0 (.work 0)) (M.δ 0 (.work 1)) (M.δ 0 .rend) := by
  cases M with
  | mk δ =>
    congr 1
    funext s c
    have hs : s = 0 := Subsingleton.elim _ _
    subst hs
    cases c with
    | lend => rfl
    | rend => rfl
    | work a =>
      rcases fin2_cases a with rfl | rfl
      · rfl
      · rfl

/-- The 9 possible outcomes of one entry of a 1-state machine. -/
private def outcomes1 : List (Option (Fin 1 × Cell × Dir)) :=
  none ::
    (List.finRange 1).flatMap (fun q' =>
      [.lend, .work 0, .work 1, .rend].flatMap (fun w =>
        [.L, .R].map (fun d => some (q', w, d))))

/-- Every entry of a 1-state machine is in `outcomes1`. -/
private theorem mem_outcomes1 (o : Option (Fin 1 × Cell × Dir)) : o ∈ outcomes1 := by
  cases o with
  | none => simp [outcomes1]
  | some r =>
    obtain ⟨q, w, d⟩ := r
    have hq : q = 0 := Subsingleton.elim _ _
    subst hq
    cases w with
    | lend => cases d <;> simp [outcomes1]
    | work a =>
      rcases fin2_cases a with rfl | rfl <;> cases d <;> simp [outcomes1]
    | rend => cases d <;> simp [outcomes1]

/-- Boolean: entry tuple `tp` either halts within 4 steps from `bbStart 1`,
    or some config among `c1, c2, c3, c4` repeats an earlier one. -/
private def okTuple (tp : Option (Fin 1 × Cell × Dir) × Option (Fin 1 × Cell × Dir) ×
    Option (Fin 1 × Cell × Dir) × Option (Fin 1 × Cell × Dir)) : Bool :=
  match run (mkMachine tp.1 tp.2.1 tp.2.2.1 tp.2.2.2) 1 (bbStart 1 (by decide)),
        run (mkMachine tp.1 tp.2.1 tp.2.2.1 tp.2.2.2) 2 (bbStart 1 (by decide)),
        run (mkMachine tp.1 tp.2.1 tp.2.2.1 tp.2.2.2) 3 (bbStart 1 (by decide)),
        run (mkMachine tp.1 tp.2.1 tp.2.2.1 tp.2.2.2) 4 (bbStart 1 (by decide)) with
  | none, _, _, _ => true
  | _, none, _, _ => true
  | _, _, none, _ => true
  | _, _, _, none => true
  | some c1, some c2, some c3, some c4 =>
    (c1 == bbStart 1 (by decide)) || (c2 == bbStart 1 (by decide)) ||
    (c2 == c1) || (c3 == bbStart 1 (by decide)) || (c3 == c1) ||
    (c3 == c2) || (c4 == bbStart 1 (by decide)) || (c4 == c1) ||
    (c4 == c2) || (c4 == c3)

set_option maxHeartbeats 8000000 in
private theorem chunk_none : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (none, e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_lendR : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .lend, .R), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_lendL : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .lend, .L), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_work0R : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .work 0, .R), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_work0L : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .work 0, .L), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_work1R : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .work 1, .R), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_work1L : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .work 1, .L), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_rendR : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .rend, .R), e1, e2, e3) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chunk_rendL : ∀ e1 ∈ outcomes1, ∀ e2 ∈ outcomes1, ∀ e3 ∈ outcomes1, okTuple (some (0, .rend, .L), e1, e2, e3) = true := by decide +kernel


/-- Step-success prefix: if `run M (a+b) s = some` then `run M a s = some`. -/
private theorem run_prefix {q : Nat} (M : Machine q) (a b : Nat)
    (s c : Config q) (h : run M (a + b) s = some c) :
    ∃ d, run M a s = some d := by
  rw [run_add] at h
  cases ha : run M a s with
  | none => simp [ha] at h
  | some d => exact ⟨d, rfl⟩

/-- Periodicity contradiction: if the run halts at `c'` (step `none`) in `t`
    steps and `c_j = c_k` (`j < k ≤ t`) along it, we get a contradiction by
    going around the loop once more. -/
private theorem repeat_contra {q : Nat} (M : Machine q) (s c' cj : Config q) (t j k : Nat)
    (hjk : j < k) (hkt : k ≤ t)
    (hrun : run M t s = some c') (hstep : step M c' = none)
    (hj : run M j s = some cj) (hk : run M k s = some cj) : False := by
  have hfromj : run M (t - j) cj = some c' := by
    have hsplit : t = j + (t - j) := by omega
    have h := hrun
    rw [hsplit, run_add, hj] at h
    simpa using h
  have hbig : run M (t + (k - j)) s = some c' := by
    have hsplit : t + (k - j) = k + (t - j) := by omega
    rw [hsplit, run_add, hk]
    simpa using hfromj
  have hnone : ∀ m, run M (t + (m + 1)) s = none := by
    intro m
    rw [run_add, hrun]
    simp [run, hstep]
  have hcontra := hnone ((k - j) - 1)
  rw [show t + ((k - j) - 1 + 1) = t + (k - j) by omega] at hcontra
  rw [hbig] at hcontra
  exact absurd hcontra (by simp)

theorem BB1 : DLBAParity.Targets.BB1 := by
  refine ⟨by decide, ⟨champion1, champion1_halts⟩, ?_⟩
  intro M t ht
  by_cases hgt : t ≤ 3
  · exact hgt
  have hgt' : 3 < t := Nat.lt_of_not_ge hgt
  exfalso
  obtain ⟨c', hrun, hstep⟩ := ht
  -- The first 4 steps succeed since t > 3.
  have h4 : ∃ c4, run M 4 (bbStart 1 (by decide)) = some c4 := by
    obtain ⟨k, hk⟩ : ∃ k, t = 4 + k := ⟨t - 4, by omega⟩
    subst hk
    rw [run_add] at hrun
    cases h4run : run M 4 (bbStart 1 (by decide)) with
    | none => simp [h4run] at hrun
    | some c4 => exact ⟨c4, rfl⟩
  obtain ⟨c4, hc4⟩ := h4
  obtain ⟨c1, hc1⟩ : ∃ c1, run M 1 (bbStart 1 (by decide)) = some c1 := by
    have h := run_prefix M 1 3 _ _ (by
      have : (4 : Nat) = 1 + 3 := rfl
      rw [this] at hc4
      exact hc4)
    exact h
  obtain ⟨c2, hc2⟩ : ∃ c2, run M 2 (bbStart 1 (by decide)) = some c2 := by
    have h := run_prefix M 2 2 _ _ (by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this] at hc4
      exact hc4)
    exact h
  obtain ⟨c3, hc3⟩ : ∃ c3, run M 3 (bbStart 1 (by decide)) = some c3 := by
    have h := run_prefix M 3 1 _ _ (by
      have : (4 : Nat) = 3 + 1 := rfl
      rw [this] at hc4
      exact hc4)
    exact h
  -- Apply the finite check to M's entries.
  have hm0 := mem_outcomes1 (M.δ 0 .lend)
  have hm1 := mem_outcomes1 (M.δ 0 (.work 0))
  have hm2 := mem_outcomes1 (M.δ 0 (.work 1))
  have hm3 := mem_outcomes1 (M.δ 0 .rend)
  have hok : okTuple (M.δ 0 .lend, M.δ 0 (.work 0), M.δ 0 (.work 1), M.δ 0 .rend) = true := by
    -- dispatch on the lend entry:
    cases h0 : M.δ 0 .lend with
    | none =>
      exact chunk_none _ hm1 _ hm2 _ hm3
    | some r =>
      obtain ⟨q, w, d⟩ := r
      have hq : q = 0 := Subsingleton.elim _ _
      subst hq
      cases w with
      | lend => cases d with
        | L => exact chunk_lendL _ hm1 _ hm2 _ hm3
        | R => exact chunk_lendR _ hm1 _ hm2 _ hm3
      | work a =>
        rcases fin2_cases a with rfl | rfl
        · cases d with
          | L => exact chunk_work0L _ hm1 _ hm2 _ hm3
          | R => exact chunk_work0R _ hm1 _ hm2 _ hm3
        · cases d with
          | L => exact chunk_work1L _ hm1 _ hm2 _ hm3
          | R => exact chunk_work1R _ hm1 _ hm2 _ hm3
      | rend => cases d with
        | L => exact chunk_rendL _ hm1 _ hm2 _ hm3
        | R => exact chunk_rendR _ hm1 _ hm2 _ hm3
  -- Unfold okTuple at M's entries; runs 1..4 are all `some`, so a repeat holds.
  have hok2 : okTuple (M.δ 0 .lend, M.δ 0 (.work 0), M.δ 0 (.work 1), M.δ 0 .rend) = true := hok
  unfold okTuple at hok2
  rw [machine_eq_mk M] at hc1 hc2 hc3 hc4
  rw [hc1, hc2, hc3, hc4] at hok2
  simp only [Bool.or_eq_true, beq_iff_eq] at hok2
  have hok := hok2
  -- Each repeat case contradicts halting via repeat_contra (after rewriting M back).
  rw [← machine_eq_mk M] at hc1 hc2 hc3 hc4
  have hs0 : run M 0 (bbStart 1 (by decide)) = some (bbStart 1 (by decide)) := rfl
  rcases hok with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact repeat_contra M _ c' (bbStart 1 (by decide)) t 0 1 (by omega) (by omega) hrun hstep hs0 (h ▸ hc1)
  · exact repeat_contra M _ c' (bbStart 1 (by decide)) t 0 2 (by omega) (by omega) hrun hstep hs0 (h ▸ hc2)
  · exact repeat_contra M _ c' c1 t 1 2 (by omega) (by omega) hrun hstep hc1 (h.symm ▸ hc2)
  · exact repeat_contra M _ c' (bbStart 1 (by decide)) t 0 3 (by omega) (by omega) hrun hstep hs0 (h ▸ hc3)
  · exact repeat_contra M _ c' c1 t 1 3 (by omega) (by omega) hrun hstep hc1 (h.symm ▸ hc3)
  · exact repeat_contra M _ c' c2 t 2 3 (by omega) (by omega) hrun hstep hc2 (h.symm ▸ hc3)
  · exact repeat_contra M _ c' (bbStart 1 (by decide)) t 0 4 (by omega) (by omega) hrun hstep hs0 (h ▸ hc4)
  · exact repeat_contra M _ c' c1 t 1 4 (by omega) (by omega) hrun hstep hc1 (h.symm ▸ hc4)
  · exact repeat_contra M _ c' c2 t 2 4 (by omega) (by omega) hrun hstep hc2 (h.symm ▸ hc4)
  · exact repeat_contra M _ c' c3 t 3 4 (by omega) (by omega) hrun hstep hc3 (h.symm ▸ hc4)

end DLBAParity.Solved
