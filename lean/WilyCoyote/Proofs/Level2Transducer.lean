import WilyCoyote.Proofs.RefinedResidual

/- Joint level-1 / level-2 transducer (toward WC-112 `CounterSafe`)

For a deadcopy tick `w = p ++ y :: x :: t`, whether `tickWord w` is a
bad configuration (see `BadConfig` in `RefinedResidual.lean`) depends
on the *level-2* adjusted fold: the fold over the C-adjusted outputs
of the live outputs. This file tracks both scan levels simultaneously
with a finite transducer `jStep` over the cells of `p`:

* `(a, d)`: level-1 danger fold and raw output fold (`adRun`),
* `(a2, d2)`: level-2 danger fold over the adjusted live outputs
  (`adjlive`) and its raw output fold,
* `e`: the level-2 *adjusted* output fold (the one appearing in
  `BadConfig` for the output word),
* `ph`: emission phase (0, 1, then ≥2) for the C-adjustment,
* `hit`: whether the `e` fold has hit state 3,
* `fp`: first-pattern index + 1 (0 = none yet, capped at 6),
* `idx`: number of cells processed, capped at 6.

Only 137 states are reachable from the initial state over alive
zero-free cells; `jGoodList` enumerates them and closure is checked
by kernel computation (`rfl`). Two filters on reachable states are
used below: `a = 2 ∧ a2 = 2 ∧ ph = 2 → hit` (fp3/free4/fold0
predecessors) and `a = 2 ∧ a2 = 1 ∧ ph = 2 ∧ idx ≥ 3 → hit`
(extdead predecessors with `|p| ≥ 3`). -/

open WilyCoyote Sym

namespace WilyCoyote.Solved

/-- Joint level-1/level-2 transducer state. -/
abbrev JState := Nat × Nat × Nat × Nat × Nat × Nat × Bool × Nat × Nat

/-- The initially emitted adjusted cell for output `o` at phase `ph`:
cell 1 is `s1`, cell 2 is `flipSym o`, later cells are `o` itself. -/
def jEmit (ph : Nat) (o : Sym) : Sym :=
  match ph with
  | 0 => s1
  | 1 => flipSym o
  | _ => o

/-- Whether `(a, d, y)` is a first-pattern transition of the output
fold (death from state 2): `(0, s1)`, `(1, s2)` or `(2, s1)`. -/
def jIsPattern (a d : Nat) (y : Sym) : Bool :=
  (d == 2) && ((a == 0 && y == s1) || (a == 1 && y == s2) || (a == 2 && y == s1))

/-- One joint step over input cell `z`. -/
def jStep (s : JState) (z : Sym) : JState :=
  let a := s.1
  let d := s.2.1
  let a2 := s.2.2.1
  let d2 := s.2.2.2.1
  let e := s.2.2.2.2.1
  let ph := s.2.2.2.2.2.1
  let hit := s.2.2.2.2.2.2.1
  let fp := s.2.2.2.2.2.2.2.1
  let idx := s.2.2.2.2.2.2.2.2
  let o := flipSym (scanMid a z)
  let adj := jEmit ph o
  let lo := flipSym (scanMid a2 adj)
  let adjlo := jEmit ph lo
  let ne := dangerStep e adjlo
  (dangerStep a z, dangerStep d o, dangerStep a2 adj, dangerStep d2 lo, ne,
    if ph < 2 then ph + 1 else 2, hit || (ne == 3),
    if fp == 0 && jIsPattern a d z then min (idx + 1) 6 else fp,
    min (idx + 1) 6)

/-- The joint run over a word. -/
def jRun (s : JState) (w : List Sym) : JState :=
  w.foldl jStep s

/-- All joint states reachable from the initial state over alive
zero-free cells (computed by BFS; closure checked below). -/
def jGoodList : List JState := [(0, 0, 0, 0, 0, 0, false, 0, 0), (0, 1, 2, 0, 1, 2, false, 0, 2), (0, 2, 1, 3, 3, 2, true, 0, 3), (0, 2, 3, 3, 3, 2, true, 0, 5), (0, 2, 3, 3, 3, 2, true, 0, 6), (0, 3, 2, 0, 2, 2, false, 2, 4), (0, 3, 2, 0, 2, 2, false, 4, 4), (0, 3, 2, 0, 3, 2, true, 2, 6), (0, 3, 2, 0, 3, 2, true, 4, 6), (0, 3, 3, 0, 2, 2, false, 2, 6), (0, 3, 3, 0, 2, 2, false, 4, 6), (0, 3, 3, 0, 2, 2, false, 6, 6), (0, 3, 3, 0, 3, 2, true, 2, 6), (0, 3, 3, 0, 3, 2, true, 4, 6), (0, 3, 3, 0, 3, 2, true, 5, 6), (0, 3, 3, 0, 3, 2, true, 6, 6), (0, 3, 3, 2, 0, 2, false, 2, 6), (0, 3, 3, 2, 0, 2, false, 4, 6), (0, 3, 3, 2, 0, 2, false, 6, 6), (0, 3, 3, 2, 3, 2, true, 2, 5), (0, 3, 3, 2, 3, 2, true, 2, 6), (0, 3, 3, 2, 3, 2, true, 4, 6), (0, 3, 3, 2, 3, 2, true, 5, 5), (0, 3, 3, 2, 3, 2, true, 5, 6), (0, 3, 3, 2, 3, 2, true, 6, 6), (0, 3, 3, 3, 0, 2, false, 2, 6), (0, 3, 3, 3, 0, 2, false, 4, 6), (0, 3, 3, 3, 0, 2, false, 6, 6), (0, 3, 3, 3, 2, 2, false, 2, 6), (0, 3, 3, 3, 2, 2, false, 4, 6), (0, 3, 3, 3, 2, 2, false, 6, 6), (0, 3, 3, 3, 3, 2, true, 2, 6), (0, 3, 3, 3, 3, 2, true, 4, 6), (0, 3, 3, 3, 3, 2, true, 5, 6), (0, 3, 3, 3, 3, 2, true, 6, 6), (1, 1, 3, 0, 1, 2, false, 0, 5), (1, 1, 3, 0, 1, 2, false, 0, 6), (1, 1, 3, 1, 2, 2, false, 0, 3), (1, 1, 3, 1, 2, 2, false, 0, 6), (1, 1, 3, 2, 0, 2, false, 0, 4), (1, 1, 3, 2, 0, 2, false, 0, 6), (1, 2, 1, 2, 1, 1, false, 0, 1), (1, 3, 1, 3, 3, 2, true, 4, 4), (1, 3, 1, 3, 3, 2, true, 4, 5), (1, 3, 1, 3, 3, 2, true, 4, 6), (1, 3, 2, 0, 1, 2, false, 2, 2), (1, 3, 3, 0, 1, 2, false, 2, 5), (1, 3, 3, 0, 1, 2, false, 2, 6), (1, 3, 3, 0, 1, 2, false, 4, 6), (1, 3, 3, 0, 1, 2, false, 6, 6), (1, 3, 3, 0, 2, 2, false, 2, 6), (1, 3, 3, 0, 2, 2, false, 4, 6), (1, 3, 3, 0, 2, 2, false, 6, 6), (1, 3, 3, 0, 3, 2, true, 2, 6), (1, 3, 3, 0, 3, 2, true, 4, 6), (1, 3, 3, 0, 3, 2, true, 5, 6), (1, 3, 3, 0, 3, 2, true, 6, 6), (1, 3, 3, 1, 0, 2, false, 2, 5), (1, 3, 3, 1, 0, 2, false, 2, 6), (1, 3, 3, 1, 0, 2, false, 4, 5), (1, 3, 3, 1, 0, 2, false, 4, 6), (1, 3, 3, 1, 0, 2, false, 6, 6), (1, 3, 3, 1, 2, 2, false, 2, 3), (1, 3, 3, 1, 2, 2, false, 2, 6), (1, 3, 3, 1, 2, 2, false, 4, 6), (1, 3, 3, 1, 2, 2, false, 6, 6), (1, 3, 3, 1, 3, 2, true, 2, 6), (1, 3, 3, 1, 3, 2, true, 4, 6), (1, 3, 3, 1, 3, 2, true, 5, 6), (1, 3, 3, 1, 3, 2, true, 6, 6), (1, 3, 3, 2, 0, 2, false, 2, 4), (1, 3, 3, 2, 0, 2, false, 2, 6), (1, 3, 3, 2, 0, 2, false, 4, 6), (1, 3, 3, 2, 0, 2, false, 6, 6), (1, 3, 3, 2, 1, 2, false, 2, 6), (1, 3, 3, 2, 1, 2, false, 4, 6), (1, 3, 3, 2, 1, 2, false, 6, 6), (1, 3, 3, 2, 3, 2, true, 2, 6), (1, 3, 3, 2, 3, 2, true, 4, 6), (1, 3, 3, 2, 3, 2, true, 5, 6), (1, 3, 3, 2, 3, 2, true, 6, 6), (1, 3, 3, 3, 0, 2, false, 2, 6), (1, 3, 3, 3, 0, 2, false, 4, 6), (1, 3, 3, 3, 0, 2, false, 6, 6), (1, 3, 3, 3, 1, 2, false, 2, 6), (1, 3, 3, 3, 1, 2, false, 4, 6), (1, 3, 3, 3, 1, 2, false, 6, 6), (1, 3, 3, 3, 2, 2, false, 2, 6), (1, 3, 3, 3, 2, 2, false, 4, 6), (1, 3, 3, 3, 2, 2, false, 6, 6), (1, 3, 3, 3, 3, 2, true, 2, 6), (1, 3, 3, 3, 3, 2, true, 4, 6), (1, 3, 3, 3, 3, 2, true, 5, 6), (1, 3, 3, 3, 3, 2, true, 6, 6), (2, 0, 1, 3, 2, 2, false, 0, 2), (2, 0, 2, 3, 3, 2, true, 0, 4), (2, 0, 3, 3, 3, 2, true, 0, 6), (2, 1, 1, 2, 1, 1, false, 0, 1), (2, 2, 0, 2, 1, 2, false, 0, 3), (2, 2, 3, 1, 3, 2, true, 0, 4), (2, 2, 3, 1, 3, 2, true, 0, 6), (2, 2, 3, 2, 1, 2, false, 0, 6), (2, 2, 3, 3, 2, 2, false, 0, 5), (2, 2, 3, 3, 2, 2, false, 0, 6), (2, 3, 0, 2, 1, 2, false, 2, 3), (2, 3, 0, 2, 3, 2, true, 2, 5), (2, 3, 0, 2, 3, 2, true, 2, 6), (2, 3, 0, 2, 3, 2, true, 4, 5), (2, 3, 0, 2, 3, 2, true, 4, 6), (2, 3, 2, 3, 3, 2, true, 4, 5), (2, 3, 2, 3, 3, 2, true, 4, 6), (2, 3, 3, 1, 2, 2, false, 2, 6), (2, 3, 3, 1, 2, 2, false, 4, 6), (2, 3, 3, 1, 2, 2, false, 6, 6), (2, 3, 3, 1, 3, 2, true, 2, 4), (2, 3, 3, 1, 3, 2, true, 2, 6), (2, 3, 3, 1, 3, 2, true, 4, 6), (2, 3, 3, 1, 3, 2, true, 5, 6), (2, 3, 3, 1, 3, 2, true, 6, 6), (2, 3, 3, 2, 1, 2, false, 2, 6), (2, 3, 3, 2, 1, 2, false, 4, 6), (2, 3, 3, 2, 1, 2, false, 6, 6), (2, 3, 3, 2, 3, 2, true, 2, 6), (2, 3, 3, 2, 3, 2, true, 4, 6), (2, 3, 3, 2, 3, 2, true, 5, 6), (2, 3, 3, 2, 3, 2, true, 6, 6), (2, 3, 3, 3, 1, 2, false, 2, 6), (2, 3, 3, 3, 1, 2, false, 4, 6), (2, 3, 3, 3, 1, 2, false, 6, 6), (2, 3, 3, 3, 2, 2, false, 2, 5), (2, 3, 3, 3, 2, 2, false, 2, 6), (2, 3, 3, 3, 2, 2, false, 4, 6), (2, 3, 3, 3, 2, 2, false, 6, 6), (2, 3, 3, 3, 3, 2, true, 2, 6), (2, 3, 3, 3, 3, 2, true, 4, 6), (2, 3, 3, 3, 3, 2, true, 5, 6), (2, 3, 3, 3, 3, 2, true, 6, 6)]

/-- The initial joint state is reachable. -/
theorem jGood_init : (0, 0, 0, 0, 0, 0, false, 0, 0) ∈ jGoodList := by
  simp [jGoodList]

set_option maxRecDepth 8192 in
/-- One-step closure of the reachable set, by kernel computation. -/
theorem jGoodList_closed : jGoodList.all (fun s => [s1, s2].all (fun z =>
    (3 ≤ dangerStep s.1 z) || (jStep s z ∈ jGoodList))) = true := rfl

/-- Joint step stays in the reachable set over non-`s0` cells that do
not kill the level-1 fold. -/
theorem jStep_mem (s : JState) (hs : s ∈ jGoodList) (z : Sym) (hz : z ≠ s0)
    (hle : dangerStep s.1 z ≤ 2) : jStep s z ∈ jGoodList := by
  have hall := List.all_eq_true.mp jGoodList_closed s hs
  have hzmem : z ∈ ([s1, s2] : List Sym) := by
    cases z with
    | s0 => exact absurd rfl hz
    | s1 => simp
    | s2 => simp
  have hz2 := List.all_eq_true.mp hall z hzmem
  have hnot : ¬ (3 ≤ dangerStep s.1 z) := by omega
  rw [decide_eq_false hnot, Bool.false_or] at hz2
  exact of_decide_eq_true hz2

set_option maxRecDepth 8192 in
/-- Filter F2 on reachable states: `a = 2`, `a2 = 2`, `ph = 2` forces
the level-2 adjusted fold to have hit 3. -/
theorem jGood_hit_of_a2eq2 : jGoodList.all (fun s =>
    !(s.1 == 2 && s.2.2.1 == 2 && s.2.2.2.2.2.1 == 2) ||
      s.2.2.2.2.2.2.1) = true := rfl

theorem jHit_of_fst_eq_two_snd_eq_two (s : JState) (hs : s ∈ jGoodList)
    (ha : s.1 = 2) (ha2 : s.2.2.1 = 2) (hph : s.2.2.2.2.2.1 = 2) :
    s.2.2.2.2.2.2.1 = true := by
  have hall := List.all_eq_true.mp jGood_hit_of_a2eq2 s hs
  rw [ha, ha2, hph] at hall
  simp at hall
  exact hall

set_option maxRecDepth 8192 in
/-- Filter F3 on reachable states: `a = 2`, `a2 = 1`, `ph = 2`,
`idx ≥ 3` forces the level-2 adjusted fold to have hit 3. -/
theorem jGood_hit_of_a2eq1 : jGoodList.all (fun s =>
    !(s.1 == 2 && s.2.2.1 == 1 && s.2.2.2.2.2.1 == 2 &&
      (3 ≤ s.2.2.2.2.2.2.2.2)) ||
      s.2.2.2.2.2.2.1) = true := rfl

theorem jHit_of_fst_eq_two_snd_eq_one (s : JState) (hs : s ∈ jGoodList)
    (ha : s.1 = 2) (ha2 : s.2.2.1 = 1) (hph : s.2.2.2.2.2.1 = 2)
    (hidx : 3 ≤ s.2.2.2.2.2.2.2.2) :
    s.2.2.2.2.2.2.1 = true := by
  have hall := List.all_eq_true.mp jGood_hit_of_a2eq1 s hs
  rw [ha, ha2, hph] at hall
  have h3 : (3 ≤ s.2.2.2.2.2.2.2.2) := hidx
  rw [decide_eq_true h3] at hall
  simp at hall
  exact hall

/-- The adjusted live outputs emitted during a joint run: the cells
the level-2 scan sees. Threaded by `jStep` alongside the run. -/
def jAdjLive (s : JState) : List Sym → List Sym
  | [] => []
  | y :: t => jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) ::
      jAdjLive (jStep s y) t

/-- The adjusted level-2 outputs emitted during a joint run: what the
level-2 adjusted fold reads. -/
def jAdjOut (s : JState) : List Sym → List Sym
  | [] => []
  | y :: t => jEmit s.2.2.2.2.2.1
        (flipSym (scanMid s.2.2.1
          (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) ::
      jAdjOut (jStep s y) t

/-- `jRun` unfolds one step. -/
theorem jRun_cons (s : JState) (y : Sym) (t : List Sym) :
    jRun s (y :: t) = jRun (jStep s y) t := rfl

theorem jStep_fst (s : JState) (y : Sym) :
    (jStep s y).1 = dangerStep s.1 y := rfl

theorem jStep_a2 (s : JState) (y : Sym) :
    (jStep s y).2.2.1 =
      dangerStep s.2.2.1 (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))) := rfl

theorem jStep_e (s : JState) (y : Sym) :
    (jStep s y).2.2.2.2.1 =
      dangerStep s.2.2.2.2.1 (jEmit s.2.2.2.2.2.1
        (flipSym (scanMid s.2.2.1
          (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)))))) := rfl

/-- The `a` component of a joint run is the level-1 danger fold. -/
theorem jRun_fst (s : JState) (w : List Sym) :
    (jRun s w).1 = w.foldl dangerStep s.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    rw [jRun_cons, ih, jStep_fst]
    rfl

/-- The `a2` component of a joint run is the danger fold over the
emitted adjusted live outputs. -/
theorem jRun_a2 (s : JState) (w : List Sym) :
    (jRun s w).2.2.1 = (jAdjLive s w).foldl dangerStep s.2.2.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    have h1 : (jRun s (y :: t)).2.2.1 = (jRun (jStep s y) t).2.2.1 := rfl
    rw [h1, ih]
    have h2 : jAdjLive s (y :: t) =
        jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) ::
          jAdjLive (jStep s y) t := rfl
    rw [h2]
    simp only [List.foldl_cons]
    rw [jStep_a2]

/-- The `e` component of a joint run is the danger fold over the
emitted adjusted level-2 outputs. -/
theorem jRun_e (s : JState) (w : List Sym) :
    (jRun s w).2.2.2.2.1 = (jAdjOut s w).foldl dangerStep s.2.2.2.2.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    have h1 : (jRun s (y :: t)).2.2.2.2.1 = (jRun (jStep s y) t).2.2.2.2.1 := rfl
    rw [h1, ih]
    have h2 : jAdjOut s (y :: t) =
        jEmit s.2.2.2.2.2.1
          (flipSym (scanMid s.2.2.1
            (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) ::
          jAdjOut (jStep s y) t := rfl
    rw [h2]
    simp only [List.foldl_cons]
    rw [jStep_e]

/-- Reachability: the joint run over an alive zero-free word stays in
the reachable set. -/
theorem jRun_mem (s : JState) (hs : s ∈ jGoodList) (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom s.1 w) :
    jRun s w ∈ jGoodList := by
  induction w generalizing s with
  | nil => exact hs
  | cons y t ih =>
    have hy0 : y ≠ s0 := hz y (by simp)
    have hstep : dangerStep s.1 y ≤ 2 := halive [] y t rfl
    obtain ⟨-, halive'⟩ := aliveFrom_cons_inv s.1 y t halive
    have hz' : ∀ z ∈ t, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
    have hmem : jStep s y ∈ jGoodList := jStep_mem s hs y hy0 hstep
    have ha1 : AliveFrom (jStep s y).1 t := by
      rw [jStep_fst]
      exact halive'
    rw [jRun_cons]
    exact ih (jStep s y) hmem hz' ha1

/-- The phase component of a joint run: it counts emitted cells,
capped at 2. -/
theorem jRun_ph (w : List Sym) (s : JState) (hsph : s.2.2.2.2.2.1 ≤ 2) :
    (jRun s w).2.2.2.2.2.1 = min (s.2.2.2.2.2.1 + w.length) 2 := by
  induction w generalizing s with
  | nil =>
    simp only [jRun, List.foldl_nil, List.length_nil, Nat.add_zero, Nat.min_eq_left hsph]
  | cons y t ih =>
    rw [jRun_cons]
    have h1 : (jStep s y).2.2.2.2.2.1 =
        if s.2.2.2.2.2.1 < 2 then s.2.2.2.2.2.1 + 1 else 2 := rfl
    have hle : (jStep s y).2.2.2.2.2.1 ≤ 2 := by
      rw [h1]
      split <;> omega
    have h2 := ih (s := jStep s y) hle
    rw [h2, h1]
    simp only [List.length_cons]
    split <;> omega

/-- The phase component after a run from the initial state. -/
theorem jRun_ph_init (w : List Sym) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) w).2.2.2.2.2.1 =
      min w.length 2 := by
  have h := jRun_ph w (0, 0, 0, 0, 0, 0, false, 0, 0) (by decide)
  simpa using h

/-- Hit-prefix extraction: if the joint run reports a hit, either the
starting state already had it, or the adjusted output fold hits 3 at
some prefix. -/
theorem jRun_hit_prefix (s : JState) (w : List Sym)
    (hhit : (jRun s w).2.2.2.2.2.2.1 = true) :
    s.2.2.2.2.2.2.1 = true ∨
      ∃ pre post, jAdjOut s w = pre ++ post ∧
        (pre.foldl dangerStep s.2.2.2.2.1) = 3 := by
  induction w generalizing s with
  | nil =>
    exact Or.inl hhit
  | cons y t ih =>
    rw [jRun_cons] at hhit
    cases ih (jStep s y) hhit with
    | inl hstep_hit =>
      have h1 : (jStep s y).2.2.2.2.2.2.1 =
          (s.2.2.2.2.2.2.1 || (
            ((jStep s y).2.2.2.2.1 == 3))) := rfl
      rw [h1] at hstep_hit
      cases hsc : s.2.2.2.2.2.2.1 with
      | true => exact Or.inl rfl
      | false =>
        rw [hsc] at hstep_hit
        simp only [Bool.false_or] at hstep_hit
        have hne3 : (jStep s y).2.2.2.2.1 = 3 := by
          rw [← beq_iff_eq] at *
          exact hstep_hit
        refine Or.inr ⟨[jEmit s.2.2.2.2.2.1
            (flipSym (scanMid s.2.2.1
              (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)))))],
          jAdjOut (jStep s y) t, rfl, ?_⟩
        have h2 : jAdjOut s (y :: t) =
            jEmit s.2.2.2.2.2.1
              (flipSym (scanMid s.2.2.1
                (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) ::
              jAdjOut (jStep s y) t := rfl
        rw [jStep_e] at hne3
        simp only [List.foldl_cons, List.foldl_nil]
        exact hne3
    | inr hex =>
      obtain ⟨pre, post, hsplit, hfold3⟩ := hex
      refine Or.inr ⟨jEmit s.2.2.2.2.2.1
          (flipSym (scanMid s.2.2.1
            (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) :: pre,
        post, ?_, ?_⟩
      · have h2 : jAdjOut s (y :: t) =
            jEmit s.2.2.2.2.2.1
              (flipSym (scanMid s.2.2.1
                (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) ::
              jAdjOut (jStep s y) t := rfl
        rw [h2, hsplit]
        rfl
      · simp only [List.foldl_cons]
        rw [← jStep_e]
        exact hfold3

/-- From phase 2 on, the emitted adjusted live outputs are exactly the
flipped `scanMids` outputs. -/
theorem jAdjLive_ph2 (s : JState) (hs : s.2.2.2.2.2.1 = 2) (w : List Sym) :
    jAdjLive s w = (scanMids s.1 w).map flipSym := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    have hph : (jStep s y).2.2.2.2.2.1 = 2 := by
      have hh : (jStep s y).2.2.2.2.2.1 =
          if s.2.2.2.2.2.1 < 2 then s.2.2.2.2.2.1 + 1 else 2 := rfl
      rw [hh, hs]
      simp
    have h1 : jAdjLive s (y :: t) =
        flipSym (scanMid s.1 y) :: jAdjLive (jStep s y) t := by
      show jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) :: _ = _
      rw [hs]
      rfl
    rw [h1, ih (jStep s y) hph]
    rfl

/-- From phase 2 on, the emitted adjusted level-2 outputs are the
flipped level-2 `scanMids` outputs over the adjusted live outputs. -/
theorem jAdjOut_ph2 (s : JState) (hs : s.2.2.2.2.2.1 = 2) (w : List Sym) :
    jAdjOut s w = (scanMids s.2.2.1 (jAdjLive s w)).map flipSym := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    have hph : (jStep s y).2.2.2.2.2.1 = 2 := by
      have hh : (jStep s y).2.2.2.2.2.1 =
          if s.2.2.2.2.2.1 < 2 then s.2.2.2.2.2.1 + 1 else 2 := rfl
      rw [hh, hs]
      simp
    have h1 : jAdjOut s (y :: t) =
        flipSym (scanMid s.2.2.1 (flipSym (scanMid s.1 y))) ::
          jAdjOut (jStep s y) t := by
      show jEmit s.2.2.2.2.2.1 _ :: _ = _
      rw [hs]
      rfl
    have h2 : jAdjLive s (y :: t) =
        flipSym (scanMid s.1 y) :: jAdjLive (jStep s y) t := by
      show jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) :: _ = _
      rw [hs]
      rfl
    rw [h1, h2, ih (jStep s y) hph]
    have ha2 : (jStep s y).2.2.1 =
        dangerStep s.2.2.1 (flipSym (scanMid s.1 y)) := by
      rw [jStep_a2, hs]
      rfl
    rw [ha2]
    rfl

/-- The adjusted live outputs from the initial state over a word of
length ≥ 2. -/
theorem jAdjLive_init (y z : Sym) (t : List Sym) :
    jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (y :: z :: t) =
      s1 :: flipSym (flipSym (scanMid (dangerStep 0 y) z)) ::
        (scanMids (dangerStep (dangerStep 0 y) z) t).map flipSym := by
  have h1 : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (y :: z :: t) =
      s1 :: jAdjLive (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) (z :: t) := rfl
  have hph2 : (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y)
      z).2.2.2.2.2.1 = 2 := rfl
  have ha2 : (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z).1 =
      dangerStep (dangerStep 0 y) z := rfl
  have htail := jAdjLive_ph2 (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z)
    hph2 t
  rw [ha2] at htail
  rw [h1]
  show s1 :: jEmit (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.2.2.2.1
      (flipSym (scanMid (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).1 z)) ::
      jAdjLive (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z) t = _
  rw [htail]
  rfl

/-- The adjusted level-2 outputs from the initial state over a word of
length ≥ 2, in terms of the adjusted live outputs modulo their first
two cells. -/
theorem jAdjOut_init (y z : Sym) (t : List Sym) :
    jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) (y :: z :: t) =
      s1 :: flipSym (flipSym (scanMid (dangerStep 0 s1)
          (flipSym (flipSym (scanMid (dangerStep 0 y) z))))) ::
        (scanMids (dangerStep (dangerStep 0 s1)
            (flipSym (flipSym (scanMid (dangerStep 0 y) z))))
          ((scanMids (dangerStep (dangerStep 0 y) z) t).map flipSym)).map
          flipSym := by
  have hstep1 : (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.1 =
      dangerStep 0 s1 := rfl
  have hstep1ph : (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.2.2.2.1 =
      1 := rfl
  have hstep1a : (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).1 =
      dangerStep 0 y := rfl
  have hph2 : (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y)
      z).2.2.2.2.2.1 = 2 := rfl
  have ha2 : (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z).2.2.1 =
      dangerStep (dangerStep 0 s1)
        (flipSym (flipSym (scanMid (dangerStep 0 y) z))) := rfl
  have ha1 : (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z).1 =
      dangerStep (dangerStep 0 y) z := rfl
  have htail := jAdjOut_ph2 (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z)
    hph2 t
  rw [ha2] at htail
  have htlive := jAdjLive_ph2 (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z)
    hph2 t
  rw [ha1] at htlive
  have h1 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) (y :: z :: t) =
      s1 :: jAdjOut (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) (z :: t) := rfl
  have h2 : jAdjOut (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) (z :: t) =
      jEmit (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.2.2.2.1
        (flipSym (scanMid (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.1
          (jEmit (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).2.2.2.2.2.1
            (flipSym (scanMid (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y).1 z))))) ::
        jAdjOut (jStep (jStep (0, 0, 0, 0, 0, 0, false, 0, 0) y) z) t := rfl
  rw [h1, h2, htail, htlive, hstep1ph, hstep1, hstep1a]
  rfl

end WilyCoyote.Solved



