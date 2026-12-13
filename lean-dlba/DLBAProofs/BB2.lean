import DLBAParity.Lemmas
import DLBAProofs.BB2Check
import DLBAProofs.BB2Chunks1
import DLBAProofs.BB2Chunks2
import DLBAProofs.BB2Chunks3
/-!
# DP-005 `BB2`: BB_DLBA(2, 2) = 19

Lower bound: `champion2` halts in exactly 19 steps (`DLBAParity.champion2_halts`).

Upper bound: no 2-state machine halts later than 19 steps from `bbStart 2`.
Dead outcomes (writing the wrong kind of symbol, moving off the tape,
undefined entries) all make `step` return `none` when read, so replacing
them by `none` (`normMachine`) does not change any step or run. The
normalized machine's entries lie in `{none} ∪ live` per cell kind
(lend: write lend, move right; rend: write rend, move left; work: any
work outcome) — `3 · 9 · 9 · 3` options per state, `531441` tuples.
The finite kernel check (`ok2_all`, dispatching to the 243 chunk lemmas in
`BB2Chunks1/2/3.lean`) verifies that every such machine, walking 22 steps
from `bbStart 2`, either halts within 19 steps or repeats a configuration.
A repeat along a run halting after step 19 contradicts determinism
(periodicity, `repeat_contra2`).

Checker definitions live in `BB2Check.lean`. The chunk kernel checks stay
within a 4 GB memory cap when compiled chunk by chunk (`lean -M 4096`);
targeted imports only.

Machine facts originate from the Busy Beaver Challenge community
(https://gamer6969795.github.io/BB-project/).
-/

namespace DLBAParity.Solved

open DLBAParity DLBAParity.Solved.BB2Check

private theorem head_eq_zero_of_read_lend {q : Nat} {c : Config q} (h : DLBAParity.read c = .lend) : c.head = 0 := by
  unfold DLBAParity.read at h
  by_cases h0 : c.head = 0
  · exact h0
  · rw [if_neg h0] at h
    cases h2 : c.tape[c.head - 1]? with
    | none => rw [h2] at h; exact absurd h (by simp)
    | some a => rw [h2] at h; exact absurd h (by simp)
private theorem tape_lt_head_of_read_rend {q : Nat} {c : Config q} (h : DLBAParity.read c = .rend) :
    c.tape.length < c.head := by
  unfold DLBAParity.read at h
  by_cases h0 : c.head = 0
  · rw [if_pos h0] at h; exact absurd h (by simp)
  · rw [if_neg h0] at h
    cases h2 : c.tape[c.head - 1]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at h2
      omega
    | some a => rw [h2] at h; exact absurd h (by simp)

private def normEntry (c : Cell) (o : Option (Fin 2 × Cell × Dir)) : Option (Fin 2 × Cell × Dir) :=
  match c, o with
  | .lend, some (q', .lend, .R) => some (q', .lend, .R)
  | .rend, some (q', .rend, .L) => some (q', .rend, .L)
  | .work _, some (q', .work b, d) => some (q', .work b, d)
  | _, _ => none
private def normMachine (M : Machine 2) : Machine 2 :=
  ⟨fun s c => normEntry c (M.δ s c)⟩
-- key: δ-normalization preserves step because dead outcomes give none step either way.
-- Prove by showing both steps reduce under each δ case (simp with hr, hd):
private theorem step_norm {M : Machine 2} (c : Config 2) : step (normMachine M) c = step M c := by
  unfold step
  cases hr : read c with
  | lend =>
    cases hd : M.δ c.state .lend with
    | none => simp [normMachine, normEntry, hr, hd]
    | some r =>
      obtain ⟨q', s, d⟩ := r
      cases s with
      | lend =>
        cases d with
        | L =>
          have hh : c.head = 0 := head_eq_zero_of_read_lend hr
          simp [normMachine, normEntry, hd, hh]
        | R => simp [normMachine, normEntry, hd]
      | work a => simp [normMachine, normEntry, hr, hd]
      | rend => simp [normMachine, normEntry, hr, hd]
  | rend =>
    cases hd : M.δ c.state .rend with
    | none => simp [normMachine, normEntry, hr, hd]
    | some r =>
      obtain ⟨q', s, d⟩ := r
      cases s with
      | rend =>
        cases d with
        | R =>
          have hh : c.tape.length < c.head := tape_lt_head_of_read_rend hr
          simp [normMachine, normEntry, hd, hh]
        | L => simp [normMachine, normEntry, hd]
      | lend => simp [normMachine, normEntry, hr, hd]
      | work a => simp [normMachine, normEntry, hr, hd]
  | work a =>
    cases hd : M.δ c.state (.work a) with
    | none => simp [normMachine, normEntry, hr, hd]
    | some r =>
      obtain ⟨q', s, d⟩ := r
      cases s with
      | work b => cases d <;> simp [normMachine, normEntry, hr, hd]
      | lend => simp [normMachine, normEntry, hr, hd]
      | rend => simp [normMachine, normEntry, hr, hd]

private theorem collect_get {q : Nat} (M : Machine q) (n i : Nat) (c d : Config q)
    (hi : i ≤ n) (h : (collect M n c)[i]? = some d) : run M i c = some d := by
  induction n generalizing c i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    have hcd : c = d := by simpa [collect] using h
    simp [run, hcd]
  | succ n ih =>
    simp only [collect] at h
    cases hs : step M c with
    | none =>
      rw [hs] at h
      cases i with
      | zero =>
        have hcd : c = d := by simpa using h
        simp [run, hcd]
      | succ i => simp at h
    | some c' =>
      rw [hs] at h
      cases i with
      | zero =>
        have hcd : c = d := by simpa using h
        simp [run, hcd]
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have h2 : run M (i + 1) c = run M i c' := by
          show (step M c).bind (run M (i + 1 - 1)) = run M i c'
          rw [hs]
          simp
        rw [show i + 1 = i + 1 from rfl] at *
        -- run (i+1) c unfolds to bind; use h2 directly:
        have h3 : (collect M n c')[i]? = some d := h
        have h4 := ih i c' (by omega) h3
        rw [h2] at *
        exact h4
private theorem run_collect {q : Nat} (M : Machine q) (n i : Nat) (c d : Config q)
    (hi : i ≤ n) (h : run M i c = some d) : (collect M n c)[i]? = some d := by
  induction n generalizing c i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [run] at h
    subst h
    simp [collect]
  | succ n ih =>
    cases i with
    | zero =>
      simp [run] at h
      subst h
      simp only [collect]
      cases step M c <;> simp
    | succ i =>
      have hstep : ∃ c', step M c = some c' ∧ run M i c' = some d := by
        have h' : run M (i + 1) c = some d := h
        change (step M c).bind (run M i) = some d at h'
        cases hs : step M c with
        | none => simp [hs] at h'
        | some c' =>
          rw [hs] at h'
          simp only [Option.bind_some] at h'
          exact ⟨c', rfl, h'⟩
      obtain ⟨c', hs, hrun'⟩ := hstep
      simp only [collect]
      rw [hs]
      simp only [List.getElem?_cons_succ]
      exact ih i c' (by omega) hrun'

private theorem collect_length_le {q : Nat} (M : Machine q) (n : Nat) (c : Config q) :
    (collect M n c).length ≤ n + 1 := by
  induction n generalizing c with
  | zero => simp [collect]
  | succ n ih =>
    simp only [collect]
    cases step M c with
    | none => simp
    | some c' =>
      simp only [List.length_cons]
      have := ih c'
      omega

private theorem hasRepeat_ex (l : List (Config 2)) (h : hasRepeat l = true) :
    ∃ i j, i < j ∧ j < l.length ∧ l[i]? = l[j]? := by
  induction l with
  | nil => simp [hasRepeat] at h
  | cons c rest ih =>
    simp only [hasRepeat] at h
    have hcases : rest.any (fun d => d == c) = true ∨ hasRepeat rest = true := by
      have h2 : (rest.any (fun d => d == c) || hasRepeat rest) = true := h
      rw [Bool.or_eq_true] at h2
      exact h2
    rcases hcases with hr | hrest
    · rw [List.any_eq_true] at hr
      obtain ⟨x, hxmem, hxc⟩ := hr
      have hcc : x = c := beq_iff_eq.mp hxc
      rw [hcc] at hxmem
      obtain ⟨⟨j', hj'len⟩, hj'eq⟩ := List.mem_iff_get.mp hxmem
      have hj'q : rest[j']? = some c := by
        rw [List.getElem?_eq_getElem hj'len]
        have hget : rest[j'] = c := hj'eq
        rw [hget]
      refine ⟨0, j' + 1, by omega, by simp [hj'len], ?_⟩
      show (c :: rest)[0]? = (c :: rest)[j' + 1]?
      rw [List.getElem?_cons_succ]
      show some c = rest[j']?
      exact hj'q.symm
    · obtain ⟨i, j, hij, hjlen, heq⟩ := ih hrest
      refine ⟨i + 1, j + 1, by omega, by simp [hjlen], ?_⟩
      simp [heq]

private theorem run_norm {M : Machine 2} (n : Nat) (c : Config 2) :
    run (normMachine M) n c = run M n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    change (step (normMachine M) c).bind (run (normMachine M) n) =
      (step M c).bind (run M n)
    rw [step_norm]
    cases hs : step M c with
    | none => rfl
    | some c' => exact ih c'

/-- The finite check over all normalized tuples: dispatch on the first three
    entries to the 243 chunk lemmas in `BB2Chunks1/2/3`. -/
theorem ok2_all (e00 : Option (Fin 2 × Cell × Dir)) (he00 : e00 ∈ optsLend)
    (e01 : Option (Fin 2 × Cell × Dir)) (he01 : e01 ∈ optsWork)
    (e02 : Option (Fin 2 × Cell × Dir)) (he02 : e02 ∈ optsWork)
    (e03 : Option (Fin 2 × Cell × Dir)) (he03 : e03 ∈ optsRend)
    (e10 : Option (Fin 2 × Cell × Dir)) (he10 : e10 ∈ optsLend)
    (e11 : Option (Fin 2 × Cell × Dir)) (he11 : e11 ∈ optsWork)
    (e12 : Option (Fin 2 × Cell × Dir)) (he12 : e12 ∈ optsWork)
    (e13 : Option (Fin 2 × Cell × Dir)) (he13 : e13 ∈ optsRend) :
    ok2 e00 e01 e02 e03 e10 e11 e12 e13 = true := by
  simp [optsLend, optsWork] at he00 he01 he02
  rcases he00 with rfl | rfl | rfl <;> rcases he01 with rfl | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> rcases he02 with rfl | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact chunk_none_none_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_none_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q0work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_none_q1work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_none_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q0work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q0lendR_q1work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_none_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q0work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work0R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1L_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_none _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q0work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q0work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q0work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q0work1R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q1work0L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q1work0R _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q1work1L _ he03 _ he10 _ he11 _ he12 _ he13
  · exact chunk_q1lendR_q1work1R_q1work1R _ he03 _ he10 _ he11 _ he12 _ he13

/-- Normalized entry membership: normalizing any entry for cell kind `c`
    lands in the corresponding options list. -/
private theorem mem_normEntry_lend (o : Option (Fin 2 × Cell × Dir)) :
    normEntry .lend o ∈ optsLend := by
  cases o with
  | none => simp [normEntry, optsLend]
  | some r =>
    obtain ⟨q', s, d⟩ := r
    cases s with
    | lend =>
      cases d with
      | L => simp [normEntry, optsLend]
      | R => simp [normEntry, optsLend]
    | work a => simp [normEntry, optsLend]
    | rend => simp [normEntry, optsLend]

private theorem mem_normEntry_rend (o : Option (Fin 2 × Cell × Dir)) :
    normEntry .rend o ∈ optsRend := by
  cases o with
  | none => simp [normEntry, optsRend]
  | some r =>
    obtain ⟨q', s, d⟩ := r
    cases s with
    | rend =>
      cases d with
      | L => simp [normEntry, optsRend]
      | R => simp [normEntry, optsRend]
    | lend => simp [normEntry, optsRend]
    | work a => simp [normEntry, optsRend]

private theorem mem_normEntry_work (a : Fin 2) (o : Option (Fin 2 × Cell × Dir)) :
    normEntry (.work a) o ∈ optsWork := by
  cases o with
  | none => simp [normEntry, optsWork]
  | some r =>
    obtain ⟨q', s, d⟩ := r
    cases s with
    | work b =>
      have hq : q' = 0 ∨ q' = 1 := by
        have hv : q'.val = 0 ∨ q'.val = 1 := by have := q'.isLt; omega
        rcases hv with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      have hb : b = 0 ∨ b = 1 := by
        have hv : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
        rcases hv with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      rcases hq with rfl | rfl <;> rcases hb with rfl | rfl <;> cases d <;>
        simp [normEntry, optsWork]
    | lend => simp [normEntry, optsWork]
    | rend => simp [normEntry, optsWork]

/-- Periodicity contradiction (as in `BB1`/`HaltBound`): a repeat `c_j = c_k`
    along a halting run contradicts halting. -/
private theorem run_after_halt_none {q : Nat} (M : Machine q) (s c' : Config q) (t m : Nat)
    (hrun : run M t s = some c') (hstep : step M c' = none) :
    run M (t + m) s = none ∨ m = 0 := by
  cases m with
  | zero => right; rfl
  | succ m =>
    left
    rw [run_add, hrun]
    simp [run, hstep]

private theorem repeat_contra2 {q : Nat} (M : Machine q) (s c' cj : Config q) (t j k : Nat)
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

theorem BB2 : DLBAParity.Targets.BB2 := by
  refine ⟨by decide, ⟨champion2, champion2_halts⟩, ?_⟩
  intro M t ht
  by_cases hle : t ≤ 19
  · exact hle
  have ht19 : 19 < t := Nat.lt_of_not_ge hle
  obtain ⟨c', hrun, hstep⟩ := ht
  -- Normalize M (dead outcomes → none); steps/runs unchanged.
  have hstep' : step (normMachine M) c' = none := by rw [step_norm]; exact hstep
  have hrun' : run (normMachine M) t (bbStart 2 (by decide)) = some c' := by
    rw [run_norm]; exact hrun
  -- collect has at least 21 configs (runs 0..20 all succeed):
  have hcollen : 21 ≤ (collect (normMachine M) 22 (bbStart 2 (by decide))).length := by
    have h20 : ∃ d, run (normMachine M) 20 (bbStart 2 (by decide)) = some d := by
      have hsplit : t = 20 + (t - 20) := by omega
      have h := hrun'
      rw [hsplit, run_add] at h
      cases ha : run (normMachine M) 20 (bbStart 2 (by decide)) with
      | none => simp [ha] at h
      | some d => exact ⟨d, rfl⟩
    obtain ⟨d20, hd20⟩ := h20
    have hmem := run_collect (normMachine M) 22 20 _ d20 (by omega) hd20
    by_cases hlt : 21 ≤ (collect (normMachine M) 22 (bbStart 2 (by decide))).length
    · exact hlt
    have hlen : (collect (normMachine M) 22 (bbStart 2 (by decide))).length ≤ 20 := by omega
    have hnone : (collect (normMachine M) 22 (bbStart 2 (by decide)))[20]? = none :=
      List.getElem?_eq_none hlen
    rw [hmem] at hnone
    exact absurd hnone (by simp)

  -- collect length > 20, so the checker's repeat disjunct must hold:
  have hok : ok2 ((normMachine M).δ 0 .lend) ((normMachine M).δ 0 (.work 0)) ((normMachine M).δ 0 (.work 1)) ((normMachine M).δ 0 .rend)
      ((normMachine M).δ 1 .lend) ((normMachine M).δ 1 (.work 0)) ((normMachine M).δ 1 (.work 1)) ((normMachine M).δ 1 .rend) = true := by
    apply ok2_all
    · show normEntry .lend (M.δ 0 .lend) ∈ optsLend; exact mem_normEntry_lend _
    · show normEntry (.work 0) (M.δ 0 (.work 0)) ∈ optsWork; exact mem_normEntry_work 0 _
    · show normEntry (.work 1) (M.δ 0 (.work 1)) ∈ optsWork; exact mem_normEntry_work 1 _
    · show normEntry .rend (M.δ 0 .rend) ∈ optsRend; exact mem_normEntry_rend _
    · show normEntry .lend (M.δ 1 .lend) ∈ optsLend; exact mem_normEntry_lend _
    · show normEntry (.work 0) (M.δ 1 (.work 0)) ∈ optsWork; exact mem_normEntry_work 0 _
    · show normEntry (.work 1) (M.δ 1 (.work 1)) ∈ optsWork; exact mem_normEntry_work 1 _
    · show normEntry .rend (M.δ 1 .rend) ∈ optsRend; exact mem_normEntry_rend _
  -- unfold ok2 at (normMachine M) entries; (normMachine M) = mkM8 of its entries:
  have hMM : (normMachine M) = BB2Check.mkM8 ((normMachine M).δ 0 .lend) ((normMachine M).δ 0 (.work 0)) ((normMachine M).δ 0 (.work 1)) ((normMachine M).δ 0 .rend)
      ((normMachine M).δ 1 .lend) ((normMachine M).δ 1 (.work 0)) ((normMachine M).δ 1 (.work 1)) ((normMachine M).δ 1 .rend) := by
    cases hMeq : (normMachine M) with
    | mk δ =>
      congr 1
      funext s c
      have hs01 : s.val = 0 ∨ s.val = 1 := by
        have h := s.isLt
        omega
      have hs : s = 0 ∨ s = 1 := by
        rcases hs01 with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hs with rfl | rfl
      · cases c with
        | lend => rfl
        | rend => rfl
        | work a =>
          have ha : a = 0 ∨ a = 1 := by
            have h := a.isLt
            have hv : a.val = 0 ∨ a.val = 1 := by omega
            rcases hv with hv | hv
            · exact Or.inl (Fin.ext hv)
            · exact Or.inr (Fin.ext hv)
          rcases ha with rfl | rfl
          · rfl
          · rfl
      · cases c with
        | lend => rfl
        | rend => rfl
        | work a =>
          have ha : a = 0 ∨ a = 1 := by
            have h := a.isLt
            have hv : a.val = 0 ∨ a.val = 1 := by omega
            rcases hv with hv | hv
            · exact Or.inl (Fin.ext hv)
            · exact Or.inr (Fin.ext hv)
          rcases ha with rfl | rfl
          · rfl
          · rfl
  unfold ok2 at hok
  rw [← hMM] at hok
  -- hok : (collect (normMachine M) 22 start).length ≤ 20 ∨ hasRepeat (collect (normMachine M) 22 start) 
  have hrep_cases : (collect (normMachine M) 22 (bbStart 2 (by decide))).length ≤ 20 ∨
      hasRepeat (collect (normMachine M) 22 (bbStart 2 (by decide))) = true := by
    have h2 : (((collect (normMachine M) 22 (bbStart 2 (by decide))).length ≤ 20) ||
        hasRepeat (collect (normMachine M) 22 (bbStart 2 (by decide)))) = true := hok
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (of_decide_eq_true h2)
    · exact Or.inr h2
  rcases hrep_cases with hlen | hrep
  · omega
  · obtain ⟨i, j, hij, hjlen, hEq⟩ := hasRepeat_ex _ hrep
    -- configs at i and j are equal, both ≤ 22 and ≥ ... run i = run j configs:
    have hlen23 : (collect (normMachine M) 22 (bbStart 2 (by decide))).length ≤ 23 :=
      collect_length_le (normMachine M) 22 _
    have hi_len : i < (collect (normMachine M) 22 (bbStart 2 (by decide))).length := by omega
    have hj_len : j < (collect (normMachine M) 22 (bbStart 2 (by decide))).length := by omega
    obtain ⟨ci, hci⟩ : ∃ ci, (collect (normMachine M) 22 (bbStart 2 (by decide)))[i]? = some ci :=
      ⟨(collect (normMachine M) 22 (bbStart 2 (by decide)))[i]'hi_len,
        List.getElem?_eq_getElem hi_len⟩
    obtain ⟨cj, hcj⟩ : ∃ cj, (collect (normMachine M) 22 (bbStart 2 (by decide)))[j]? = some cj :=
      ⟨(collect (normMachine M) 22 (bbStart 2 (by decide)))[j]'hj_len,
        List.getElem?_eq_getElem hj_len⟩
    have hEq' : ci = cj := by
      have h1 : (collect (normMachine M) 22 (bbStart 2 (by decide)))[i]? =
          (collect (normMachine M) 22 (bbStart 2 (by decide)))[j]? := hEq
      rw [hci, hcj] at h1
      exact Option.some.inj h1
    have hri : run (normMachine M) i (bbStart 2 (by decide)) = some ci :=
      collect_get (normMachine M) 22 i _ ci (by omega) hci
    have hrj : run (normMachine M) j (bbStart 2 (by decide)) = some cj :=
      collect_get (normMachine M) 22 j _ cj (by omega) hcj
    subst hEq'
    have hjt : j ≤ t := by
      by_cases hj : j ≤ t
      · exact hj
      · have hjt' : t < j := by omega
        obtain ⟨m, hm⟩ : ∃ m, j = t + (m + 1) := ⟨j - t - 1, by omega⟩
        subst hm
        have hnone := run_after_halt_none (normMachine M) _ c' t (m + 1) hrun' hstep'
        rcases hnone with hnone | hzero
        · rw [hrj] at hnone
          exact absurd hnone (by simp)
        · omega
    exact (repeat_contra2 (normMachine M) _ c' ci t i j hij hjt hrun' hstep' hri hrj).elim

end DLBAParity.Solved
