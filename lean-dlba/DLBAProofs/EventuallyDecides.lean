import DLBAParity.Lemmas
/-!
# DP-008 `EventuallyDecides`: an eventually constant property is decided by halting

Machine: `N + 3` states. States `0 … N` sweep right across the unary input,
counting ones (erasing each `1` to `0`; the counter saturates at `N`). At the
first trailing blank the machine is in state `min n N` reading `work 0`:
if `n < N` it halts exactly when `f n` holds (the entry for each small `k`
is chosen by cases on `f k`); if `n ≥ N` it halts exactly when `b` holds.
When the answer is false it enters two bouncing states that shuttle between
the last work cell and the right end marker forever, hence never halt.
Eventual constancy (`∀ n ≥ N, f n ↔ b`) then gives
`Halts M (unaryInput … n) ↔ f n` for all `n ≥ 1`.

Only targeted imports (none needed beyond the core lemmas); compiles under a
4 GB memory cap.
-/

namespace DLBAParity.Solved

open DLBAParity

open Classical in
/-- The counting machine for `EventuallyDecides`. -/
noncomputable def ecMachine (f : Nat → Prop) (N : Nat) (b : Prop) : Machine (N + 3) where
  δ s c :=
    let k := s.val
    if k ≤ N then
      match c with
      | .work 1 => some (⟨min (k + 1) N, by omega⟩, .work 0, .R)
      | .work 0 =>
        if h : k < N then
          if f k then none else some (⟨N + 1, by omega⟩, .work 0, .R)
        else
          if b then none else some (⟨N + 1, by omega⟩, .work 0, .R)
      | _ => none
    else if k = N + 1 then
      match c with
      | .work 0 => some (⟨N + 2, by omega⟩, .work 0, .R)
      | .rend => some (⟨N + 1, by omega⟩, .rend, .L)
      | _ => none
    else
      match c with
      | .rend => some (⟨N + 1, by omega⟩, .rend, .L)
      | _ => none

private theorem ec_delta_work1 (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3)) (hs : s.val ≤ N) :
    (ecMachine f N b).δ s (.work 1) = some (⟨min (s.val + 1) N, by omega⟩, .work 0, .R) := by
  unfold ecMachine
  simp [hs]

private theorem ec_delta_work0_lt (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val < N) (hf : f s.val) :
    (ecMachine f N b).δ s (.work 0) = none := by
  unfold ecMachine
  simp [show s.val ≤ N by omega, hs, hf]

private theorem ec_delta_work0_lt_loop (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val < N) (hf : ¬ f s.val) :
    (ecMachine f N b).δ s (.work 0) = some (⟨N + 1, by omega⟩, .work 0, .R) := by
  unfold ecMachine
  simp [show s.val ≤ N by omega, hs, hf]

private theorem ec_delta_work0_eq (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N) (hb : b) :
    (ecMachine f N b).δ s (.work 0) = none := by
  unfold ecMachine
  simp [hs, hb]

private theorem ec_delta_work0_eq_loop (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N) (hb : ¬ b) :
    (ecMachine f N b).δ s (.work 0) = some (⟨N + 1, by omega⟩, .work 0, .R) := by
  unfold ecMachine
  simp [hs, hb]

private theorem ec_delta_bounce_work0 (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N + 1) :
    (ecMachine f N b).δ s (.work 0) = some (⟨N + 2, by omega⟩, .work 0, .R) := by
  unfold ecMachine
  simp [hs, show ¬ (N + 1 ≤ N) by omega]

private theorem ec_delta_bounce_rend1 (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N + 1) :
    (ecMachine f N b).δ s .rend = some (⟨N + 1, by omega⟩, .rend, .L) := by
  unfold ecMachine
  simp [hs, show ¬ (N + 1 ≤ N) by omega]

private theorem ec_delta_bounce_rend2 (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N + 2) :
    (ecMachine f N b).δ s .rend = some (⟨N + 1, by omega⟩, .rend, .L) := by
  unfold ecMachine
  simp [hs, show ¬ (N + 2 ≤ N) by omega, show ¬ (N + 2 = N + 1) by omega]

/-- One sweep step: in a counting state reading `1`, erase it and move right. -/
private theorem step_ec_work1 (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3)) (hs : s.val ≤ N)
    (tape : List (Fin 2)) (h : Nat)
    (hread : DLBAParity.read (⟨s, h, tape⟩ : Config (N + 3)) = .work 1)
    (hhead : h ≤ tape.length) :
    step (ecMachine f N b) ⟨s, h, tape⟩ =
      some ⟨⟨min (s.val + 1) N, by omega⟩, h + 1, tape.set (h - 1) 0⟩ := by
  unfold step
  rw [hread, ec_delta_work1 f N b s hs]
  simp [hhead]

/-- End of sweep, halting case: undefined entry on `work 0`. -/
private theorem step_ec_end_none (f : Nat → Prop) (N : Nat) (b : Prop)
    (s : Fin (N + 3)) (hdec : (ecMachine f N b).δ s (.work 0) = none)
    (tape : List (Fin 2)) (h : Nat)
    (hread : DLBAParity.read (⟨s, h, tape⟩ : Config (N + 3)) = .work 0) :
    step (ecMachine f N b) ⟨s, h, tape⟩ = none := by
  unfold step
  rw [hread, hdec]

/-- End of sweep, looping case: enter the first bouncing state. -/
private theorem step_ec_end_loop (f : Nat → Prop) (N : Nat) (b : Prop)
    (s : Fin (N + 3))
    (hdec : (ecMachine f N b).δ s (.work 0) = some (⟨N + 1, by omega⟩, .work 0, .R))
    (tape : List (Fin 2)) (h : Nat)
    (hread : DLBAParity.read (⟨s, h, tape⟩ : Config (N + 3)) = .work 0)
    (hhead : h ≤ tape.length) :
    step (ecMachine f N b) ⟨s, h, tape⟩ =
      some ⟨⟨N + 1, by omega⟩, h + 1, tape.set (h - 1) 0⟩ := by
  unfold step
  rw [hread, hdec]
  simp [hhead]

/-- Bounce step on `work 0` in state `N + 1`. -/
private theorem step_bounce_work0 (f : Nat → Prop) (N : Nat) (b : Prop) (tape : List (Fin 2)) (h : Nat)
    (hread : DLBAParity.read (⟨⟨N + 1, by omega⟩, h, tape⟩ : Config (N + 3)) = .work 0)
    (hhead : h ≤ tape.length) :
    step (ecMachine f N b) ⟨⟨N + 1, by omega⟩, h, tape⟩ =
      some ⟨⟨N + 2, by omega⟩, h + 1, tape.set (h - 1) 0⟩ := by
  unfold step
  rw [hread, ec_delta_bounce_work0 f N b ⟨N + 1, by omega⟩ rfl]
  simp [hhead]

/-- Bounce step on `rend` in either bouncing state. -/
private theorem step_bounce_rend (f : Nat → Prop) (N : Nat) (b : Prop) (s : Fin (N + 3))
    (hs : s.val = N + 1 ∨ s.val = N + 2)
    (tape : List (Fin 2)) (h : Nat) (hh0 : h ≠ 0)
    (hread : DLBAParity.read (⟨s, h, tape⟩ : Config (N + 3)) = .rend) :
    step (ecMachine f N b) ⟨s, h, tape⟩ =
      some ⟨⟨N + 1, by omega⟩, h - 1, tape⟩ := by
  unfold step
  rw [hread]
  rcases hs with hs | hs
  · rw [ec_delta_bounce_rend1 f N b s hs]
    simp [hh0]
  · rw [ec_delta_bounce_rend2 f N b s hs]
    simp [hh0]

private theorem rep_append_cons (k : Nat) (X : List (Fin 2)) :
    List.replicate k (0 : Fin 2) ++ (0 : Fin 2) :: X =
    (0 : Fin 2) :: (List.replicate k 0 ++ X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [ih]

/-- Zeroing the `k`-th cell of a partially erased input extends the zero prefix. -/
private theorem zero_step (k n : Nat) (hk : k < n) :
    (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]).set k 0 =
    List.replicate (k + 1) (0 : Fin 2) ++ List.replicate (n - (k + 1)) 1 ++ [0, 0] := by
  have h1 : List.replicate (n - k) (1 : Fin 2) = 1 :: List.replicate (n - k - 1) 1 := by
    cases h : n - k with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  have h2k : n - (k + 1) = n - k - 1 := by omega
  rw [h1, h2k]
  have hsplit : (List.replicate k (0 : Fin 2) ++ (1 : Fin 2) :: List.replicate (n - k - 1) 1 ++ [0, 0]) =
      (List.replicate k 0 ++ ((1 : Fin 2) :: List.replicate (n - k - 1) 1)) ++ [0, 0] := by
    simp [List.append_assoc]
  have hside : k < (List.replicate k (0 : Fin 2) ++ ((1 : Fin 2) :: List.replicate (n - k - 1) 1)).length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [hsplit, List.set_append_left k 0 hside]
  have hkk : ¬ k < (List.replicate k (0 : Fin 2)).length := by simp
  simp only [List.set_append]
  rw [if_neg hkk]
  have hidx : k - (List.replicate k (0 : Fin 2)).length = 0 := by simp
  rw [hidx]
  simp only [List.set_cons_zero, List.replicate_succ]
  rw [rep_append_cons]
  simp [List.append_assoc]

private theorem get_sweep_one (k n : Nat) (hk : k < n) :
    (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0])[k]? = some 1 := by
  have hsplit : (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]) =
      List.replicate k 0 ++ (List.replicate (n - k) 1 ++ [0, 0]) := by
    simp [List.append_assoc]
  rw [hsplit]
  have hlen : (List.replicate k (0 : Fin 2)).length ≤ k := by simp
  rw [List.getElem?_append_right hlen]
  have hk0 : 0 < n - k := by omega
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  rw [hm]
  simp [List.replicate_succ]

private theorem read_sweep_one {q : Nat} (s : Fin q) (k n : Nat) (hk : k < n) :
    DLBAParity.read (⟨s, k + 1, List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]⟩ : Config q) = .work 1 := by
  unfold DLBAParity.read
  rw [if_neg (by omega : ¬ (k + 1 = 0))]
  have hidx : (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0])[k + 1 - 1]? = some 1 := by
    show (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0])[k]? = some 1
    exact get_sweep_one k n hk
  rw [hidx]

private theorem get_sweep_zero (n : Nat) :
    (List.replicate n (0 : Fin 2) ++ [0, 0])[n]? = some 0 := by
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem read_sweep_zero {q : Nat} (s : Fin q) (n : Nat) :
    DLBAParity.read (⟨s, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config q) = .work 0 := by
  unfold DLBAParity.read
  rw [if_neg (by omega : ¬ (n + 1 = 0))]
  have hidx : (List.replicate n (0 : Fin 2) ++ [0, 0])[n + 1 - 1]? = some 0 := by
    show (List.replicate n (0 : Fin 2) ++ [0, 0])[n]? = some 0
    exact get_sweep_zero n
  rw [hidx]

private theorem read_sweep_end {q : Nat} (s : Fin q) (tape : List (Fin 2)) (h : Nat)
    (hh : h = tape.length + 1) :
    DLBAParity.read (⟨s, h, tape⟩ : Config q) = .rend := by
  unfold DLBAParity.read
  subst hh
  rw [if_neg (by omega : ¬ (tape.length + 1 = 0))]
  have hnone : tape[tape.length + 1 - 1]? = none := by
    rw [show tape.length + 1 - 1 = tape.length from rfl]
    exact List.getElem?_eq_none (Nat.le_refl _)
  rw [hnone]

/-- The sweep: from counting state `s` at cell `k + 1` with `k` ones erased,
after `n - k` steps the machine is in state `min (s + (n - k)) N` at the
first trailing blank, with all ones erased. -/
private theorem sweep_run (f : Nat → Prop) (N : Nat) (b : Prop) (n s : Nat) (hsN : s ≤ N)
    (k : Nat) (hk : k ≤ n) :
    run (ecMachine f N b) (n - k)
      ⟨⟨s, by omega⟩, k + 1, List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]⟩ =
    some ⟨⟨min (s + (n - k)) N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ := by
  -- induction on d = n - k, generalizing k and s
  have key : ∀ (d k s : Nat) (hsN : s ≤ N) (hkdn : k + d = n),
      run (ecMachine f N b) d
        ⟨⟨s, by omega⟩, k + 1, List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]⟩ =
      some ⟨⟨min (s + d) N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ := by
    intro d
    induction d with
    | zero =>
      intro k s hsN hkdn
      have hkn : k = n := by omega
      subst hkn
      have hmin0 : min s N = s := Nat.min_eq_left hsN
      simp [run, hmin0]
    | succ d ih =>
      intro k s hsN hkdn
      have hmk : k < n := by omega
      have hstep : step (ecMachine f N b)
          (⟨⟨s, by omega⟩, k + 1, List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]⟩ : Config (N + 3)) =
          some ⟨⟨min (s + 1) N, by omega⟩, k + 2,
            List.replicate (k + 1) (0 : Fin 2) ++ List.replicate (n - (k + 1)) 1 ++ [0, 0]⟩ := by
        have hread := read_sweep_one (⟨s, by omega⟩ : Fin (N + 3)) k n hmk
        have hlen : k + 1 ≤ (List.replicate k (0 : Fin 2) ++ List.replicate (n - k) 1 ++ [0, 0]).length := by
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
          omega
        rw [step_ec_work1 f N b ⟨s, by omega⟩ hsN _ (k + 1) hread hlen]
        have h1 : k + 1 - 1 = k := by omega
        rw [h1, zero_step k n hmk]
      have hsplit : d + 1 = 1 + d := by omega
      rw [hsplit, run_add]
      simp only [run]
      rw [hstep]
      simp only [Option.bind_some]
      have hih := ih (k + 1) (min (s + 1) N) (by omega) (by omega)
      have hmin : min (min (s + 1) N + d) N = min (s + (d + 1)) N := by
        by_cases hle : s + 1 ≤ N
        · rw [Nat.min_eq_left hle]
          have h2 : s + d + 1 ≤ N + d := by omega
          by_cases hle2 : s + (d + 1) ≤ N
          · rw [Nat.min_eq_left hle2, Nat.min_eq_left (by omega : s + 1 + d ≤ N)]
            omega
          · rw [Nat.min_eq_right (by omega : N ≤ s + (d + 1)), Nat.min_eq_right (by omega : N ≤ s + 1 + d)]
        · rw [Nat.min_eq_right (by omega : N ≤ s + 1)]
          have h3 : N + d ≥ N := by omega
          rw [Nat.min_eq_right h3, Nat.min_eq_right (by omega : N ≤ s + (d + 1))]
      rw [hih]
      congr 2
      have hmin' : min (min (s + 1) N + d) N = min (s + (1 + d)) N := by
        have : (1 + d) = d + 1 := by omega
        rw [this]
        exact hmin
      exact Fin.ext hmin'
  exact key (n - k) k s hsN (by omega)

/-- Two bounce steps from state `N + 1` at the last work cell return to a
bounce configuration with the last cell written `0`. -/
private theorem bounce_two (f : Nat → Prop) (N : Nat) (b : Prop) (tape : List (Fin 2))
    (h1 : 1 ≤ tape.length) (hlast : tape[tape.length - 1]'(by omega) = 0) :
    run (ecMachine f N b) 2 ⟨⟨N + 1, by omega⟩, tape.length, tape⟩ =
      some ⟨⟨N + 1, by omega⟩, tape.length, tape.set (tape.length - 1) 0⟩ := by
  have hlen : (tape.set (tape.length - 1) 0).length = tape.length := List.length_set
  have hread0 : DLBAParity.read (⟨⟨N + 1, by omega⟩, tape.length, tape⟩ : Config (N + 3)) = .work 0 := by
    unfold DLBAParity.read
    rw [if_neg (by omega : ¬ (tape.length = 0))]
    have hget : tape[tape.length - 1]? = some (tape[tape.length - 1]'(by omega)) :=
      List.getElem?_eq_getElem _
    rw [hget, hlast]
  have hstep1 := step_bounce_work0 f N b tape tape.length hread0 (Nat.le_refl _)
  have hread1 : DLBAParity.read (⟨⟨N + 2, by omega⟩, tape.length + 1, tape.set (tape.length - 1) 0⟩ : Config (N + 3)) = .rend :=
    read_sweep_end (⟨N + 2, by omega⟩ : Fin (N + 3)) (tape.set (tape.length - 1) 0) (tape.length + 1) (by rw [hlen])
  have hstep2 := step_bounce_rend f N b ⟨N + 2, by omega⟩ (Or.inr rfl) (tape.set (tape.length - 1) 0) (tape.length + 1)
    (by omega) hread1
  simp only [run]
  rw [hstep1]
  simp only [Option.bind_some, run]
  rw [hstep2]
  simp [hlen]

/-- Reading the last cell of a bounce tape. -/
private theorem read_bounce_last (f : Nat → Prop) (N : Nat) (b : Prop) (T : List (Fin 2))
    (h1 : 1 ≤ T.length) (hlast : T[T.length - 1]'(by omega) = 0) :
    DLBAParity.read (⟨⟨N + 1, by omega⟩, T.length, T⟩ : Config (N + 3)) = .work 0 := by
  unfold DLBAParity.read
  rw [if_neg (by omega : ¬ (T.length = 0))]
  have hget : T[T.length - 1]? = some (T[T.length - 1]'(by omega)) :=
    List.getElem?_eq_getElem _
  rw [hget, hlast]

/-- The bounce never halts. -/
private theorem bounce_never_halts (f : Nat → Prop) (N : Nat) (b : Prop) (tape : List (Fin 2))
    (h1 : 1 ≤ tape.length) (hlast : tape[tape.length - 1]'(by omega) = 0) :
    ¬ Halts (ecMachine f N b) ⟨⟨N + 1, by omega⟩, tape.length, tape⟩ := by
  intro hhal
  obtain ⟨t, c', hrun, hstep⟩ := hhal
  have hper : ∀ m, ∃ T : List (Fin 2),
      run (ecMachine f N b) (2 * m) ⟨⟨N + 1, by omega⟩, tape.length, tape⟩ =
        some ⟨⟨N + 1, by omega⟩, T.length, T⟩ ∧ T.length = tape.length ∧
        T[T.length - 1]? = some 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨tape, by simp [run], rfl, ?_⟩
      have hget : tape[tape.length - 1]? = some (tape[tape.length - 1]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [hget, hlast]
    | succ m ih =>
      obtain ⟨T, hT, hTlen, hTlast⟩ := ih
      have hTlen1 : 1 ≤ T.length := by omega
      have hTlast' : T[T.length - 1]'(by omega) = 0 := by
        have h1 : T[T.length - 1]? = some (T[T.length - 1]'(by omega)) :=
          List.getElem?_eq_getElem _
        rw [h1] at hTlast
        exact Option.some.inj hTlast
      have h2 := bounce_two f N b T hTlen1 hTlast'
      have hsplit : 2 * (m + 1) = 2 * m + 2 := by omega
      refine ⟨T.set (T.length - 1) 0, ?_, ?_, ?_⟩
      · rw [hsplit, run_add, hT]
        simp only [Option.bind_some]
        rw [h2]
        congr 2
        rw [List.length_set, hTlen]
      · rw [List.length_set, hTlen]
      · have hlen2 : (T.set (T.length - 1) 0).length = T.length := List.length_set
        have hidx : (T.set (T.length - 1) 0).length - 1 = T.length - 1 := by rw [hlen2]
        rw [hidx, List.getElem?_set]
        simp
        omega
  have hevodd : (∃ m, t = 2 * m) ∨ (∃ m, t = 2 * m + 1) := by
    have h2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases h2 with h | h
    · exact Or.inl ⟨t / 2, by omega⟩
    · exact Or.inr ⟨t / 2, by omega⟩
  rcases hevodd with ⟨m, rfl⟩ | ⟨m, hm⟩
  · obtain ⟨T, hT, hTlen, hTlast⟩ := hper m
    have hTlen1 : 1 ≤ T.length := by omega
    have hTlast' : T[T.length - 1]'(by omega) = 0 := by
      have h1 : T[T.length - 1]? = some (T[T.length - 1]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [h1] at hTlast
      exact Option.some.inj hTlast
    have hs := step_bounce_work0 f N b T T.length (read_bounce_last f N b T hTlen1 hTlast') (Nat.le_refl _)
    rw [hT] at hrun
    have hcontra : c' = ⟨⟨N + 1, by omega⟩, T.length, T⟩ := (Option.some.inj hrun).symm
    subst hcontra
    rw [hs] at hstep
    simp at hstep
  · subst hm
    obtain ⟨T, hT, hTlen, hTlast⟩ := hper m
    have hTlen1 : 1 ≤ T.length := by omega
    have hTlast' : T[T.length - 1]'(by omega) = 0 := by
      have h1 : T[T.length - 1]? = some (T[T.length - 1]'(by omega)) :=
        List.getElem?_eq_getElem _
      rw [h1] at hTlast
      exact Option.some.inj hTlast
    have hs1 := step_bounce_work0 f N b T T.length (read_bounce_last f N b T hTlen1 hTlast') (Nat.le_refl _)
    have hlenT : (T.set (T.length - 1) 0).length = T.length := List.length_set
    have hread1 : DLBAParity.read (⟨⟨N + 2, by omega⟩, T.length + 1, T.set (T.length - 1) 0⟩ : Config (N + 3)) = .rend :=
      read_sweep_end (⟨N + 2, by omega⟩ : Fin (N + 3)) (T.set (T.length - 1) 0) (T.length + 1) (by rw [hlenT])
    have hs2 := step_bounce_rend f N b ⟨N + 2, by omega⟩ (Or.inr rfl) (T.set (T.length - 1) 0) (T.length + 1)
      (by omega) hread1
    have hrott : run (ecMachine f N b) (2 * m + 1) ⟨⟨N + 1, by omega⟩, tape.length, tape⟩ =
        (run (ecMachine f N b) (2 * m) ⟨⟨N + 1, by omega⟩, tape.length, tape⟩).bind
          (fun c => step (ecMachine f N b) c) := by
      rw [run_add]
      simp only [run]
      congr 1
      funext x
      cases step (ecMachine f N b) x <;> simp
    rw [hrott, hT] at hrun
    simp only [Option.bind_some] at hrun
    have hcontra : c' = ⟨⟨N + 2, by omega⟩, T.length + 1, T.set (T.length - 1) 0⟩ := by
      rw [hs1] at hrun
      exact (Option.some.inj hrun).symm
    subst hcontra
    rw [hs2] at hstep
    simp at hstep


/-- If the end-of-sweep answer is false, the step from the end configuration
enters the first bouncing state, writing `0` and moving right. -/
private theorem step_cend_loop (f : Nat → Prop) (N : Nat) (b : Prop) (n : Nat)
    (hfalse : ¬ ((n < N ∧ f n) ∨ (¬ n < N ∧ b)))
    (hhead_len : n + 1 ≤ (List.replicate n (0 : Fin 2) ++ [0, 0]).length) :
    step (ecMachine f N b) ⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ =
      some ⟨⟨N + 1, by omega⟩, n + 2, (List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0⟩ := by
  by_cases hnN : n < N
  · have hmin : min n N = n := Nat.min_eq_left (by omega)
    have hcfg : (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
        (⟨⟨n, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
      congr 1
      exact Fin.ext hmin
    have hf : ¬ f n := fun hf => hfalse (Or.inl ⟨hnN, hf⟩)
    rw [hcfg]
    exact step_ec_end_loop f N b ⟨n, by omega⟩
      (ec_delta_work0_lt_loop f N b ⟨n, by omega⟩ hnN hf) _ (n + 1)
      (read_sweep_zero (⟨n, by omega⟩ : Fin (N + 3)) n) hhead_len
  · have hmin : min n N = N := Nat.min_eq_right (by omega)
    have hcfg : (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
        (⟨⟨N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
      congr 1
      exact Fin.ext hmin
    have hb : ¬ b := fun hb => hfalse (Or.inr ⟨hnN, hb⟩)
    rw [hcfg]
    exact step_ec_end_loop f N b ⟨N, by omega⟩
      (ec_delta_work0_eq_loop f N b ⟨N, by omega⟩ rfl hb) _ (n + 1)
      (read_sweep_zero (⟨N, by omega⟩ : Fin (N + 3)) n) hhead_len

theorem EventuallyDecides : DLBAParity.Targets.EventuallyDecides := by
  intro f N b hev
  refine ⟨N + 3, by omega, ecMachine f N b, ?_⟩
  intro n hn
  have hsweep0raw := sweep_run f N b n 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hstate : (min (0 + (n - 0)) N) = min n N := by simp
  have hcfg_eq : (⟨⟨min (0 + (n - 0)) N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
      (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
    congr 1
    exact Fin.ext hstate
  rw [hcfg_eq] at hsweep0raw
  have hstart : (unaryInput (N + 3) (by omega) n) =
      (⟨⟨0, by omega⟩, 0 + 1, List.replicate 0 (0 : Fin 2) ++ List.replicate (n - 0) 1 ++ [0, 0]⟩ : Config (N + 3)) := by
    unfold unaryInput
    simp
  rw [← hstart] at hsweep0raw
  -- hsweep0raw : run M (n - 0) (unaryInput …) = some cend; normalize n - 0 = n
  have hsweep0' : run (ecMachine f N b) n (unaryInput (N + 3) (by omega) n) =
      some (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
    simpa using hsweep0raw
  have hread_e : DLBAParity.read (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) = .work 0 :=
    read_sweep_zero _ n
  have hhead_len : n + 1 ≤ (List.replicate n (0 : Fin 2) ++ [0, 0]).length := by simp
  -- The end step is `none` iff (n < N ∧ f n) or (N ≤ n ∧ b) or (n = N ∧ b)… unify:
  have hend : step (ecMachine f N b) ⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ = none ↔
      (n < N ∧ f n) ∨ (¬ n < N ∧ b) := by
    by_cases hnN : n < N
    · have hmin : min n N = n := Nat.min_eq_left (by omega)
      have hcfg : (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
          (⟨⟨n, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
        congr 1
        exact Fin.ext hmin
      rw [hcfg]
      constructor
      · intro hstep
        left
        refine ⟨hnN, ?_⟩
        by_cases hf : f n
        · exact hf
        · exfalso
          have hdec := ec_delta_work0_lt_loop f N b ⟨n, by omega⟩ hnN hf
          have h1 := step_ec_end_loop f N b ⟨n, by omega⟩ hdec _ (n + 1)
            (read_sweep_zero (⟨n, by omega⟩ : Fin (N + 3)) n) hhead_len
          rw [h1] at hstep
          exact absurd hstep (by simp)
      · rintro (⟨-, hf⟩ | ⟨hge, -⟩)
        · exact step_ec_end_none f N b ⟨n, by omega⟩
            (ec_delta_work0_lt f N b ⟨n, by omega⟩ hnN hf) _ (n + 1)
            (read_sweep_zero (⟨n, by omega⟩ : Fin (N + 3)) n)
        · omega
    · have hmin : min n N = N := Nat.min_eq_right (by omega)
      have hcfg : (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
          (⟨⟨N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) := by
        congr 1
        exact Fin.ext hmin
      rw [hcfg]
      constructor
      · intro hstep
        right
        refine ⟨hnN, ?_⟩
        by_cases hb : b
        · exact hb
        · exfalso
          have hdec := ec_delta_work0_eq_loop f N b ⟨N, by omega⟩ rfl hb
          have h1 := step_ec_end_loop f N b ⟨N, by omega⟩ hdec _ (n + 1)
            (read_sweep_zero (⟨N, by omega⟩ : Fin (N + 3)) n) hhead_len
          rw [h1] at hstep
          exact absurd hstep (by simp)
      · rintro (⟨hlt, -⟩ | ⟨-, hb⟩)
        · omega
        · exact step_ec_end_none f N b ⟨N, by omega⟩
            (ec_delta_work0_eq f N b ⟨N, by omega⟩ rfl hb) _ (n + 1)
            (read_sweep_zero (⟨N, by omega⟩ : Fin (N + 3)) n)
  -- Halting = end step is none (the sweep reaches cend in n steps; halting must occur there or later;
  -- but after cend, either step = none (halt at n) or we are in the bounce (never halts)).
  constructor
  · intro hhal
    obtain ⟨t, c', hrun, hstep⟩ := hhal
    by_cases htn : n ≤ t
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htn
      rw [run_add, hsweep0'] at hrun
      simp only [Option.bind_some] at hrun
      by_cases hm0 : m = 0
      · subst hm0
        simp only [run] at hrun
        have hceq : c' = ⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ :=
          (Option.some.inj hrun).symm
        subst hceq
        have hdec := hend.mp hstep
        rcases hdec with ⟨-, hf⟩ | ⟨hge, hb⟩
        · exact hf
        · exact (hev n (by omega)).mpr hb
      · exfalso
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hform : run (ecMachine f N b) (m' + 1)
            (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) =
            (step (ecMachine f N b) ⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩).bind
              (run (ecMachine f N b) m') := rfl
        rw [hform] at hrun
        cases hst : step (ecMachine f N b) (⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩ : Config (N + 3)) with
        | none =>
          rw [hst] at hrun
          simp at hrun
        | some cb =>
          rw [hst] at hrun
          simp only [Option.bind_some] at hrun
          have hfalse : ¬ ((n < N ∧ f n) ∨ (¬ n < N ∧ b)) := by
            intro htrue
            have hnone := hend.mpr htrue
            rw [hnone] at hst
            exact absurd hst (by simp)
          have hcb := step_cend_loop f N b n hfalse hhead_len
          have hcb_eq : cb = ⟨⟨N + 1, by omega⟩, n + 2, (List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0⟩ :=
            Option.some.inj (hst.symm.trans hcb)
          subst hcb_eq
          have hsetlen : ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length = n + 2 := by
            rw [List.length_set]
            simp
          have hlast0 : ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0)[((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length - 1]'(by have hsetlen' := hsetlen; omega) = 0 := by
            have hq : ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0)[((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length - 1]? = some 0 := by
              rw [hsetlen]
              have hidx2 : n + 2 - 1 = n + 1 := by omega
              rw [hidx2, List.getElem?_set]
              simp [List.getElem?_append_right]
            have h1 := List.getElem?_eq_getElem (l := (List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0)
              (i := ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length - 1)
              (h := by have hsetlen' := hsetlen; omega)
            rw [hq] at h1
            exact Option.some.inj h1.symm
          have hnever := bounce_never_halts f N b ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0)
            (by omega) hlast0
          apply hnever
          refine ⟨m', ⟨c', ?_, hstep⟩⟩
          have hheadeq : (n + 2) = ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length := hsetlen.symm
          have hcfg3 : (⟨⟨N + 1, by omega⟩, n + 2, (List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0⟩ : Config (N + 3)) =
              (⟨⟨N + 1, by omega⟩, ((List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0).length,
                (List.replicate n (0 : Fin 2) ++ [0, 0]).set n 0⟩ : Config (N + 3)) := by
            rw [hheadeq]
          rw [← hcfg3]
          exact hrun
    · exfalso
      have hle : t < n := by omega
      obtain ⟨m, hm⟩ : ∃ m, n = t + (m + 1) := ⟨n - t - 1, by omega⟩
      rw [hm] at hsweep0' hrun
      rw [run_add, hrun] at hsweep0'
      simp only [Option.bind_some] at hsweep0'
      have hm1 : run (ecMachine f N b) (m + 1) c' =
          (step (ecMachine f N b) c').bind (run (ecMachine f N b) m) := rfl
      rw [hstep] at hm1
      simp only [Option.bind_none] at hm1
      rw [hm1] at hsweep0'
      simp at hsweep0'
  · intro hfn
    have hnone : (n < N ∧ f n) ∨ (¬ n < N ∧ b) := by
      by_cases hnN : n < N
      · exact Or.inl ⟨hnN, hfn⟩
      · exact Or.inr ⟨hnN, (hev n (by omega)).mp hfn⟩
    exact ⟨n, ⟨⟨min n N, by omega⟩, n + 1, List.replicate n (0 : Fin 2) ++ [0, 0]⟩, hsweep0', hend.mpr hnone⟩

end DLBAParity.Solved
