import DLBAParity.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
/-!
# DP-001 `HaltBound`: halting runs are shorter than the configuration count

If `M` halts at `t` from `bbStart n`, the `t + 1` configs `c₀, …, c_t`
along the run are pairwise distinct: a repeat `c_j = c_k` (`j < k`) would let
the run loop around once more and reach `c_t` after `t + (k - j)` steps,
contradicting `step c_t = none` (same periodicity argument as `BB1`).
Each `c_i` has tape length `n` (steps preserve tape length; `List.set`
does not change length) and head `≤ n + 1` (moving right off the last work
cell lands on the right end marker; the model forbids moving further).
Hence `encode` injects `Fin (t + 1)` into
`Fin n × Fin (n + 2) × (Fin n → Fin 2)`, of cardinality `n * (n + 2) * 2 ^ n`,
so `t + 1 ≤ n * (n + 2) * 2 ^ n` and `t < n * (n + 2) * 2 ^ n`.

Only targeted Mathlib imports are used (full `Mathlib` exceeds the 4 GB
`lean -M 4096` cap during kernel checking).

Machine facts originate from the Busy Beaver Challenge community
(https://gamer6969795.github.io/BB-project/).
-/

namespace DLBAParity.Solved

open DLBAParity

private theorem step_length {q : Nat} (M : Machine q) (c c' : Config q)
    (h : step M c = some c') : c'.tape.length = c.tape.length := by
  unfold step at h
  rcases hd : M.δ c.state (read c) with _ | ⟨q', s, d⟩
  · simp [hd] at h
  · rw [hd] at h
    cases hr : read c with
    | lend =>
      rw [hr] at h
      cases s with
      | lend =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            rfl
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            rfl
          · simp [hh] at h
      | work a => simp at h
      | rend => simp at h
    | rend =>
      rw [hr] at h
      cases s with
      | rend =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            rfl
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            rfl
          · simp [hh] at h
      | lend => simp at h
      | work a => simp at h
    | work a =>
      rw [hr] at h
      cases s with
      | work b =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp
          · simp [hh] at h
      | lend => simp at h
      | rend => simp at h
-- head invariant for one step: c'.head ≤ c'.tape.length + 1 given c.head ≤ c.tape.length + 1
private theorem step_head {q : Nat} (M : Machine q) (c c' : Config q)
    (h : step M c = some c') (hc : c.head ≤ c.tape.length + 1) :
    c'.head ≤ c'.tape.length + 1 := by
  unfold step at h
  rcases hd : M.δ c.state (read c) with _ | ⟨q', s, d⟩
  · simp [hd] at h
  · rw [hd] at h
    cases hr : read c with
    | lend =>
      rw [hr] at h
      cases s with
      | lend =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp only []
            omega
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp only []
            omega
          · simp [hh] at h
      | work a => simp at h
      | rend => simp at h
    | rend =>
      rw [hr] at h
      cases s with
      | rend =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp only []
            omega
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            simp only []
            omega
          · simp [hh] at h
      | lend => simp at h
      | work a => simp at h
    | work a =>
      rw [hr] at h
      cases s with
      | work b =>
        cases d with
        | L =>
          by_cases hh : c.head = 0
          · simp [hh] at h
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            show c.head - 1 ≤ (c.tape.set (c.head - 1) b).length + 1
            rw [List.length_set]
            omega
        | R =>
          by_cases hh : c.head ≤ c.tape.length
          · simp [hh] at h
            obtain ⟨rfl⟩ := h
            show c.head + 1 ≤ (c.tape.set (c.head - 1) b).length + 1
            rw [List.length_set]
            omega
          · simp [hh] at h
      | lend => simp at h
      | rend => simp at h
-- run preserves tape length and head bound (joint induction):
private theorem run_props {q : Nat} (M : Machine q) (c c' : Config q) (i : Nat)
    (h : run M i c = some c') (hc : c.head ≤ c.tape.length + 1) :
    c'.tape.length = c.tape.length ∧ c'.head ≤ c'.tape.length + 1 := by
  induction i generalizing c c' with
  | zero =>
    simp [run] at h
    subst h
    exact ⟨rfl, hc⟩
  | succ i ih =>
    simp only [run] at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some c1 =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have hlen := step_length M c c1 hs
      have hhead1 := step_head M c c1 hs hc
      obtain ⟨hlen2, hhead2⟩ := ih c1 c' h hhead1
      exact ⟨by rw [hlen2, hlen], hhead2⟩
-- config extraction: run i start exists for i ≤ t given run t = some
private theorem run_prefix2 {q : Nat} (M : Machine q) (a b : Nat) (s c : Config q)
    (h : run M (a + b) s = some c) : ∃ d, run M a s = some d := by
  rw [run_add] at h
  cases ha : run M a s with
  | none => simp [ha] at h
  | some d => exact ⟨d, rfl⟩
-- repeat contradiction (generalized from BB1):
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
-- Encoding a config with tape length n and head ≤ n+1:
private noncomputable def encode {n : Nat} (c : Config n) : Fin n × Fin (n + 2) × (Fin n → Fin 2) :=
  (c.state, ⟨min c.head (n + 1), by omega⟩, fun i => c.tape.getD i.val 0)
private theorem encode_injective {n : Nat} {a b : Config n}
    (ha : a.tape.length = n ∧ a.head ≤ n + 1)
    (hb : b.tape.length = n ∧ b.head ≤ n + 1)
    (h : encode a = encode b) : a = b := by
  have hst : a.state = b.state := congrArg Prod.fst h
  have hhd : (⟨min a.head (n + 1), by omega⟩ : Fin (n + 2)) = ⟨min b.head (n + 1), by omega⟩ :=
    congrArg (fun x => x.2.1) h
  have htp : (fun i : Fin n => a.tape.getD i.val 0) = (fun i : Fin n => b.tape.getD i.val 0) :=
    congrArg (fun x => x.2.2) h
  have hhead : a.head = b.head := by
    have h1 : min a.head (n + 1) = min b.head (n + 1) := Fin.mk.injEq .. |>.mp hhd
    omega
  have htape : a.tape = b.tape := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · have hiA : i < a.tape.length := by omega
      have hiB : i < b.tape.length := by omega
      have h1 : a.tape[i]? = some (a.tape[i]) := List.getElem?_eq_getElem hiA
      have h2 : b.tape[i]? = some (b.tape[i]) := List.getElem?_eq_getElem hiB
      have e1 : a.tape.getD i 0 = a.tape[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]
        rfl
      have e2 : b.tape.getD i 0 = b.tape[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB]
        rfl
      have h3 : a.tape.getD i 0 = b.tape.getD i 0 := congrFun htp ⟨i, hi⟩
      rw [e1, e2] at h3
      rw [h1, h2, h3]
    · have hna : a.tape[i]? = none :=
        List.getElem?_eq_none (by omega : a.tape.length ≤ i)
      have hnb : b.tape[i]? = none :=
        List.getElem?_eq_none (by omega : b.tape.length ≤ i)
      rw [hna, hnb]
  cases a with | mk sa ha' ta =>
  cases b with | mk sb hb' tb =>
  simp only [Config.mk.injEq]
  exact ⟨hst, hhead, htape⟩
theorem HaltBound : DLBAParity.Targets.HaltBound := by
  intro n hn M t ht
  obtain ⟨c', hrun, hstep⟩ := ht
  -- configs c_i for i ≤ t:
  have hex : ∀ i, i ≤ t → ∃ c, run M i (bbStart n hn) = some c := by
    intro i hi
    obtain ⟨k, hk⟩ : ∃ k, t = i + k := ⟨t - i, by omega⟩
    subst hk
    rw [run_add] at hrun
    cases ha : run M i (bbStart n hn) with
    | none => simp [ha] at hrun
    | some d => exact ⟨d, rfl⟩
  -- choose configs:
  choose cfg hcfg using hex
  -- invariants for each cfg i (i ≤ t):
  have hinv : ∀ i, ∀ (hi : i ≤ t), (cfg i hi).tape.length = n ∧ (cfg i hi).head ≤ n + 1 := by
    intro i hi
    have h := hcfg i hi
    have hstart : (bbStart n hn).tape.length = n ∧ (bbStart n hn).head ≤ (bbStart n hn).tape.length + 1 := by
      constructor <;> simp [bbStart]
    obtain ⟨hlen, hhead⟩ := run_props M _ _ i h hstart.2
    refine ⟨?_, ?_⟩
    · rw [hlen]
      exact hstart.1
    · omega
  -- distinctness:
  have hdist : ∀ i j, ∀ (hi : i ≤ t) (hj : j ≤ t), i < j → cfg i hi ≠ cfg j hj := by
    intro i j hi hj hij hEq
    have h1 : run M i (bbStart n hn) = some (cfg i hi) := hcfg i hi
    have h2 : run M j (bbStart n hn) = some (cfg j hj) := hcfg j hj
    rw [hEq] at h1
    exact repeat_contra2 M _ c' (cfg j hj) t i j hij hj hrun hstep h1 h2
  -- encode injection from Fin (t+1):
  classical
  have hinj : Function.Injective (fun i : Fin (t + 1) =>
      encode (cfg i.val (Nat.lt_succ_iff.mp i.isLt))) := by
    intro a b hab
    have ha := hinv a.val (Nat.lt_succ_iff.mp a.isLt)
    have hb := hinv b.val (Nat.lt_succ_iff.mp b.isLt)
    have hcfgEq : cfg a.val (Nat.lt_succ_iff.mp a.isLt) = cfg b.val (Nat.lt_succ_iff.mp b.isLt) :=
      encode_injective ha hb hab
    by_contra hne
    have hlt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt with hlt | hlt
    · exact hdist a.val b.val (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hlt hcfgEq
    · exact hdist b.val a.val (Nat.lt_succ_iff.mp b.isLt) (Nat.lt_succ_iff.mp a.isLt) hlt hcfgEq.symm
  have hcard : t + 1 ≤ n * (n + 2) * 2 ^ n := by
    have h1 := Fintype.card_le_of_injective _ hinj
    have h2 : Fintype.card (Fin n × Fin (n + 2) × (Fin n → Fin 2)) = n * (n + 2) * 2 ^ n := by
      simp [Fintype.card_prod, Nat.mul_assoc]
    rw [h2] at h1
    have h3 : Fintype.card (Fin (t + 1)) = t + 1 := Fintype.card_fin _
    rw [h3] at h1
    exact h1
  omega

end DLBAParity.Solved
