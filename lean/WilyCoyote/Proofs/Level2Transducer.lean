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

/-- Generic level-2-hit predecessor lemma: if the joint run over the
alive prefix `p` of a deadcopy tick reports a level-2 hit, and the
adjusted live outputs never fold to 3, then the tick output is not a
bad configuration (the hitting prefix contradicts the output's
adjusted-miss component). -/
theorem not_badConfig_tickWord_of_jHit
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: t)) := by
  -- hit-prefix extraction, independent of the output decomposition
  have hex : ∃ pre post,
      jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post ∧
        (pre.foldl dangerStep 0) = 3 := by
    have h := jRun_hit_prefix (0, 0, 0, 0, 0, 0, false, 0, 0) p hhit
    cases h with
    | inl h0 => simp at h0
    | inr h0 => exact h0
  match p, hex with
  | [], hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have h1 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) ([] : List Sym) = [] := rfl
    rw [h1] at hsplit
    cases pre with
    | nil => simp at hfold3
    | cons c pre => simp at hsplit
  | [z0], hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have h1 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) [z0] = [s1] := rfl
    rw [h1] at hsplit
    have hz0 : z0 ≠ s0 := hz z0 (by simp)
    cases pre with
    | nil => simp at hfold3
    | cons c pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, -⟩ := hsplit
        simp [dangerStep] at hfold3
      | cons c2 pre => simp at hsplit
  | y0 :: z0 :: t0, hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have hz0 : z0 ≠ s0 := hz z0 (by simp)
    have hadj2 : flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ≠ s0 := by
      have h1 : flipSym (scanMid (dangerStep 0 y0) z0) ≠ s0 :=
        flip_scanMid_ne_s0 _ _ hz0
      cases hc : flipSym (scanMid (dangerStep 0 y0) z0) with
      | s0 => exact absurd hc h1
      | s1 => simp [flipSym]
      | s2 => simp [flipSym]
    have hlo2 : flipSym (scanMid (dangerStep 0 s1)
        (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ≠ s0 :=
      flip_scanMid_ne_s0 _ _ hadj2
    -- the output word as adjlive ++ copied region
    have hshape := visitAux_deadcopy_shape 0 (y0 :: z0 :: t0) y x t hp hd
    have hO : (scanMids 0 (y0 :: z0 :: t0)).map flipSym =
        flipSym (scanMid 0 y0) :: flipSym (scanMid (dangerStep 0 y0) z0) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym := rfl
    have htw : tickWord ((y0 :: z0 :: t0) ++ y :: x :: t) =
        (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym) ++
          [flipSym (scanLast ((y0 :: z0 :: t0).foldl dangerStep 0) y),
            flipSym x] ++ t := by
      unfold tickWord visitWord
      rw [hshape, hO]
      show cStep (flipSym (scanMid 0 y0) ::
          flipSym (scanMid (dangerStep 0 y0) z0) ::
          ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym ++
            [flipSym (scanLast ((y0 :: z0 :: t0).foldl dangerStep 0) y),
              flipSym x] ++ t)) = _
      show s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym ++
            [flipSym (scanLast ((y0 :: z0 :: t0).foldl dangerStep 0) y),
              flipSym x] ++ t) = _
      simp [List.append_assoc]
    rintro ⟨p', y', x', t', o1', o2', O'', hw', halive', hdeath', hO', hmiss',
      -, hnokill⟩
    -- adjlive is a prefix of the output alive prefix p'
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (y0 :: z0 :: t0) =
        s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym :=
      jAdjLive_init y0 z0 t0
    have hpre : ∃ Rpre, p' =
        (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym) ++
          Rpre := by
      have heq : (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym) ++
            ([flipSym (scanLast ((y0 :: z0 :: t0).foldl dangerStep 0) y),
              flipSym x] ++ t) =
          p' ++ (y' :: x' :: t') := by
        rw [← hw', htw]
        simp [List.append_assoc]
      rcases (List.append_eq_append_iff.mp heq) with h | h
      · obtain ⟨bs, hA, -⟩ := h
        exact ⟨bs, hA⟩
      · obtain ⟨bs, hQ, hB⟩ := h
        cases bs with
        | nil =>
          simp only [List.append_nil] at hQ
          exact ⟨[], by rw [hQ]; simp⟩
        | cons z bs' =>
          exfalso
          have hz' : z = y' := by
            have e := congrArg List.head? hB
            simp at e
            exact e.symm
          have hmiss := hmissAdj (p' ++ [z]) bs' (by
            rw [hadj, hQ]
            simp [List.append_assoc])
          have hfold : ((p' ++ [z]).foldl dangerStep 0) =
              dangerStep (p'.foldl dangerStep 0) z := by
            rw [List.foldl_append]
            simp
          rw [hfold, hz'] at hmiss
          exact hmiss hdeath'
    obtain ⟨Rpre, hp'eq⟩ := hpre
    -- output outputs: identify o2' and O''
    have hscanadj : (scanMids 0
        (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
        flipSym =
        flipSym (scanMid 0 s1) ::
          flipSym (scanMid (dangerStep 0 s1)
            (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ::
          (scanMids (dangerStep (dangerStep 0 s1)
              (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
            ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
            flipSym := rfl
    have hO'' : ∃ more, O'' =
        (scanMids (dangerStep (dangerStep 0 s1)
            (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
          ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
          flipSym ++ more ∧
        o2' = flipSym (scanMid (dangerStep 0 s1)
          (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) := by
      have h1 : (scanMids 0 p').map flipSym =
          (scanMids 0
            (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
            flipSym ++
          (scanMids (((s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym).foldl
                dangerStep 0)) Rpre).map flipSym := by
        rw [hp'eq, scanMids_append, List.map_append]
      rw [hscanadj] at h1
      rw [h1] at hO'
      have hO'2 : flipSym (scanMid 0 s1) ::
            flipSym (scanMid (dangerStep 0 s1)
              (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ::
            ((scanMids (dangerStep (dangerStep 0 s1)
                (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
              ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
              flipSym ++
            (scanMids (((s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
                (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym).foldl
                  dangerStep 0)) Rpre).map flipSym) =
          o1' :: o2' :: O'' := hO'
      simp only [List.cons.injEq] at hO'2
      obtain ⟨-, ho2, hoO⟩ := hO'2
      exact ⟨_, hoO.symm, ho2.symm⟩
    obtain ⟨more, hOeq, ho2eq⟩ := hO''
    -- analyze the hitting prefix
    rw [jAdjOut_init y0 z0 t0] at hsplit
    have hda : ∀ c : Sym, c ≠ s0 → dangerStep 1 c ≠ 3 := by
      intro c hc
      cases c with
      | s0 => exact absurd rfl hc
      | s1 => simp [dangerStep]
      | s2 => simp [dangerStep]
    cases pre with
    | nil => simp at hfold3
    | cons c1 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, -⟩ := hsplit
        simp [dangerStep] at hfold3
      | cons c2 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl, -⟩ := hsplit
          simp only [List.foldl_cons, List.foldl_nil] at hfold3
          have e1 : dangerStep 0 s1 = 1 := rfl
          rw [e1] at hfold3
          exact hda _ (by
            have h1 : flipSym (flipSym (scanMid (dangerStep 0 s1)
                (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))) ≠ s0 := by
              cases hc2 : flipSym (scanMid (dangerStep 0 s1)
                  (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) with
              | s0 => exact absurd hc2 hlo2
              | s1 => simp [flipSym]
              | s2 => simp [flipSym]
            exact h1) hfold3
        | cons c3 pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl, hsplit'⟩ := hsplit
          have hmiss := hmiss' (c3 :: pre'') (post ++ more) (by
            rw [hOeq, hsplit']
            simp [List.append_assoc])
          rw [ho2eq] at hmiss
          simp only [List.foldl_cons, List.foldl_cons] at hfold3
          have e1 : dangerStep 0 s1 = 1 := rfl
          rw [e1] at hfold3
          exact hmiss hfold3

/-- FP3-miss predecessor: a deadcopy tick whose alive prefix has first
pattern at index 3 and whose adjusted live fold misses 3 cannot
produce a bad configuration (the level-2 hit at the `a = 2, a2 = 2`
filter contradicts the output miss). -/
theorem not_badConfig_tickWord_of_fp3miss (w : List Sym) (y x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s1 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 2 w)
    (hmiss : ∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 1) ≠ 3)
    (hlen : 2 ≤ w.length)
    (hdeath : dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3) :
    ¬ BadConfig (tickWord ((s1 :: s1 :: w) ++ y :: x :: t)) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by
    apply List.mem_append_left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzmem))
  have hz_p : ∀ z ∈ (s1 :: s1 :: w), z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  have halive0 : AliveFrom 0 (s1 :: s1 :: w) :=
    aliveFrom_extend2 s1 s1 w 0 (by decide) (by decide) halive
  obtain ⟨hfold2, -⟩ := death_eq_two_s2 (s1 :: s1 :: w) y x t hz halive0 hdeath
  obtain hends := adj_miss_fp3_end w hz' halive hmiss hlen
  have hfoldw : w.foldl dangerStep 2 = 2 := hfold2
  have hend2 : ((scanMids 2 w).map flipSym).foldl dangerStep 1 = 2 := by
    cases hends with
    | inl h => rw [hfoldw] at h; simp at h
    | inr h => exact h.2
  -- adjusted live form
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s1 :: w) =
      s1 :: s2 :: (scanMids 2 w).map flipSym := by
    rw [jAdjLive_init]
    simp [dangerStep, scanMid, flipSym]
  apply not_badConfig_tickWord_of_jHit (s1 :: s1 :: w) y x t hz_p halive0
    hdeath
  · -- hit from the F2 filter
    have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s1 :: w) ∈
        jGoodList :=
      jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init (s1 :: s1 :: w)
        hz_p halive0
    apply jHit_of_fst_eq_two_snd_eq_two _ hmem
    · rw [jRun_fst]
      exact hfold2
    · rw [jRun_a2, hadj]
      simp only [List.foldl_cons, List.foldl_cons]
      have e1 : dangerStep 0 s1 = 1 := rfl
      have e2 : dangerStep 1 s2 = 1 := rfl
      rw [e1, e2]
      exact hend2
    · rw [jRun_ph_init]
      have h2len : 2 ≤ (s1 :: s1 :: w).length := by
        simp only [List.length_cons, List.length_cons]
        omega
      omega
  · -- adjusted miss
    intro pre post hpre
    rw [hadj] at hpre
    cases pre with
    | nil => simp
    | cons c1 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
        obtain ⟨rfl, -⟩ := hpre
        simp [dangerStep]
      | cons c2 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, -⟩ := hpre
          simp [dangerStep]
        | cons c3 pre' =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, hpre'⟩ := hpre
          have h1 := hmiss (c3 :: pre') post hpre'
          simp only [List.foldl_cons, List.foldl_cons]
          have e1 : dangerStep 0 s1 = 1 := rfl
          have e2 : dangerStep 1 s2 = 1 := rfl
          rw [e1, e2]
          exact h1

/-- The `[s1, s1, s1, s2]` predecessor: a deadcopy tick with this
alive prefix has a level-2 hit (by concrete computation), so its
output is not bad. -/
theorem not_badConfig_tickWord_of_1112 (y x : Sym) (t : List Sym)
    (hdeath : dangerStep (([s1, s1, s1, s2] : List Sym).foldl dangerStep 0)
      y = 3) :
    ¬ BadConfig (tickWord (([s1, s1, s1, s2] : List Sym) ++ y :: x :: t)) := by
  have hp2 : AliveFrom 2 [s1, s2] := by
    apply aliveFrom_extend2 s1 s2 [] 2 (by decide) (by decide)
    intro u c tt h
    cases u with
    | nil => simp at h
    | cons z u => simp at h
  have hp : AliveFrom 0 [s1, s1, s1, s2] :=
    aliveFrom_extend2 s1 s1 [s1, s2] 0 (by decide) (by decide) hp2
  have hz_p : ∀ z ∈ ([s1, s1, s1, s2] : List Sym), z ≠ s0 := by
    intro z hzmem
    simp at hzmem
    rcases hzmem with rfl | rfl | rfl | rfl <;> simp
  apply not_badConfig_tickWord_of_jHit [s1, s1, s1, s2] y x t hz_p hp hdeath
  · rfl
  · intro pre post hpre
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1, s1, s2] =
        [s1, s2, s2, s1] := rfl
    rw [hadj] at hpre
    have hcc : pre.length ≤ 4 := by
      have e := congrArg List.length hpre
      simp at e
      omega
    cases pre with
    | nil => simp
    | cons c0 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
        obtain ⟨rfl, -⟩ := hpre
        simp [dangerStep]
      | cons c1 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, -⟩ := hpre
          simp [dangerStep]
        | cons c2 pre =>
          cases pre with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
            obtain ⟨rfl, rfl, rfl, -⟩ := hpre
            simp [dangerStep]
          | cons c3 pre =>
            cases pre with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
              obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hpre
              simp [dangerStep]
            | cons c4 pre =>
              simp only [List.length_cons, List.length_cons, List.length_cons,
                List.length_cons, List.length_cons] at hcc
              omega

/- Filter F5 on reachable states. -/
set_option maxRecDepth 8192 in
theorem jGood_hit_of_fp_ge5 : jGoodList.all (fun s =>
    !(s.1 == 2 && (s.2.2.1 == 0 || s.2.2.1 == 1 || s.2.2.1 == 2) &&
      s.2.2.2.2.2.1 == 2 && (5 ≤ s.2.2.2.2.2.2.2.1)) ||
      s.2.2.2.2.2.2.1) = true := rfl

theorem jHit_of_fst_eq_two_fp_ge5 (s : JState) (hs : s ∈ jGoodList)
    (ha : s.1 = 2) (ha2 : s.2.2.1 ≤ 2) (hph : s.2.2.2.2.2.1 = 2)
    (hfp : 5 ≤ s.2.2.2.2.2.2.2.1) :
    s.2.2.2.2.2.2.1 = true := by
  have hall := List.all_eq_true.mp jGood_hit_of_fp_ge5 s hs
  have ha2' : (s.2.2.1 == 0 || s.2.2.1 == 1 || s.2.2.1 == 2) = true := by
    cases h0 : s.2.2.1 with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ k => omega
  rw [ha, hph, ha2', decide_eq_true hfp] at hall
  simp at hall
  exact hall

/-- The `fp` component is preserved by a joint run once nonzero
(first pattern already seen). -/
theorem jRun_fp_of_ne (w : List Sym) (s : JState)
    (hs : s.2.2.2.2.2.2.2.1 ≠ 0) :
    (jRun s w).2.2.2.2.2.2.2.1 = s.2.2.2.2.2.2.2.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    rw [jRun_cons]
    have h1 : (jStep s y).2.2.2.2.2.2.2.1 = s.2.2.2.2.2.2.2.1 := by
      show (if s.2.2.2.2.2.2.2.1 == 0 && jIsPattern s.1 s.2.1 y
          then min (s.2.2.2.2.2.2.2.2 + 1) 6
          else s.2.2.2.2.2.2.2.1) = _
      have h0 : (s.2.2.2.2.2.2.2.1 == 0) = false := by
        cases hfp : s.2.2.2.2.2.2.2.1 with
        | zero => exact absurd hfp hs
        | succ n => rfl
      rw [h0]
      simp
    rw [ih (jStep s y) (by rw [h1]; exact hs), h1]

/-- Ending shape: a fold-1 ending of a visit emits the constant block. -/
theorem visitWord_append_single_fold1 (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1) :
    visitWord (p ++ [y]) =
      (scanMids 0 p).map flipSym ++ [s2, s1, s1, s2, s2] := by
  unfold visitWord
  rw [visitAux_append_alive 0 p [y] (by simp) hp]
  have e : visitAux (p.foldl dangerStep 0) [y] = [s2, s1, s1, s2, s2] := by
    show visitAux (p.foldl dangerStep 0) [y] = _
    simp only [visitAux, hd]
  rw [e]

/-- Ending shape: a fold-0 ending of a visit. -/
theorem visitWord_append_single_fold0 (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0) :
    visitWord (p ++ [y]) = (scanMids 0 p).map flipSym ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2] := by
  unfold visitWord
  rw [visitAux_append_alive 0 p [y] (by simp) hp]
  have e : visitAux (p.foldl dangerStep 0) [y] =
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2] := by
    show visitAux (p.foldl dangerStep 0) [y] = _
    simp only [visitAux, hd]
  rw [e]

/-- Uniform level-2-hit core: if `tickWord w = adjlive ++ R` where
`adjlive = jAdjLive init p` for the alive prefix `p` of `w`, the
adjusted fold misses 3 over `adjlive`, and the joint run hits at
level 2, then the output is not bad. The deadcopy predecessor lemma
is the instance with the copied tail as `R`; the extending case has
the ending cells as `R`. -/
theorem not_badConfig_of_jHit_core
    (p : List Sym) (w R : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3)
    (hTw : tickWord w =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++ R) :
    ¬ BadConfig (tickWord w) := by
  have hex : ∃ pre post,
      jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post ∧
        (pre.foldl dangerStep 0) = 3 := by
    have h := jRun_hit_prefix (0, 0, 0, 0, 0, 0, false, 0, 0) p hhit
    cases h with
    | inl h0 => simp at h0
    | inr h0 => exact h0
  match p, hex with
  | [], hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have h1 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) ([] : List Sym) = [] := rfl
    rw [h1] at hsplit
    cases pre with
    | nil => simp at hfold3
    | cons c pre => simp at hsplit
  | [z0], hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have h1 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0) [z0] = [s1] := rfl
    rw [h1] at hsplit
    cases pre with
    | nil => simp at hfold3
    | cons c pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, -⟩ := hsplit
        simp [dangerStep] at hfold3
      | cons c2 pre => simp at hsplit
  | y0 :: z0 :: t0, hex =>
    obtain ⟨pre, post, hsplit, hfold3⟩ := hex
    have hz0 : z0 ≠ s0 := hz z0 (by simp)
    have hadj2 : flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ≠ s0 := by
      have h1 : flipSym (scanMid (dangerStep 0 y0) z0) ≠ s0 :=
        flip_scanMid_ne_s0 _ _ hz0
      cases hc : flipSym (scanMid (dangerStep 0 y0) z0) with
      | s0 => exact absurd hc h1
      | s1 => simp [flipSym]
      | s2 => simp [flipSym]
    have hlo2 : flipSym (scanMid (dangerStep 0 s1)
        (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ≠ s0 :=
      flip_scanMid_ne_s0 _ _ hadj2
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (y0 :: z0 :: t0) =
        s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym :=
      jAdjLive_init y0 z0 t0
    rw [hadj] at hTw
    rintro ⟨p', y', x', t', o1', o2', O'', hw', halive', hdeath', hO', hmiss',
      -, hnokill⟩
    rw [hTw] at hw'
    have hpre : ∃ Rpre, p' =
        (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym) ++
          Rpre := by
      have heq : (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym) ++
            R =
          p' ++ (y' :: x' :: t') := by
        rw [← hw']
      rcases (List.append_eq_append_iff.mp heq) with h | h
      · obtain ⟨bs, hA, -⟩ := h
        exact ⟨bs, hA⟩
      · obtain ⟨bs, hQ, hB⟩ := h
        cases bs with
        | nil =>
          simp only [List.append_nil] at hQ
          exact ⟨[], by rw [hQ]; simp⟩
        | cons z bs' =>
          exfalso
          have hz' : z = y' := by
            have e := congrArg List.head? hB
            simp at e
            exact e.symm
          have hmiss := hmissAdj (p' ++ [z]) bs' (by
            rw [hadj, hQ]
            simp [List.append_assoc])
          have hfold : ((p' ++ [z]).foldl dangerStep 0) =
              dangerStep (p'.foldl dangerStep 0) z := by
            rw [List.foldl_append]
            simp
          rw [hfold, hz'] at hmiss
          exact hmiss hdeath'
    obtain ⟨Rpre, hp'eq⟩ := hpre
    have hscanadj : (scanMids 0
        (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
          (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
        flipSym =
        flipSym (scanMid 0 s1) ::
          flipSym (scanMid (dangerStep 0 s1)
            (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ::
          (scanMids (dangerStep (dangerStep 0 s1)
              (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
            ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
            flipSym := rfl
    have hO'' : ∃ more, O'' =
        (scanMids (dangerStep (dangerStep 0 s1)
            (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
          ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
          flipSym ++ more ∧
        o2' = flipSym (scanMid (dangerStep 0 s1)
          (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) := by
      have h1 : (scanMids 0 p').map flipSym =
          (scanMids 0
            (s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
            flipSym ++
          (scanMids (((s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym).foldl
                dangerStep 0)) Rpre).map flipSym := by
        rw [hp'eq, scanMids_append, List.map_append]
      rw [hscanadj] at h1
      rw [h1] at hO'
      have hO'2 : flipSym (scanMid 0 s1) ::
            flipSym (scanMid (dangerStep 0 s1)
              (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) ::
            ((scanMids (dangerStep (dangerStep 0 s1)
                (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))
              ((scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym)).map
              flipSym ++
            (scanMids (((s1 :: flipSym (flipSym (scanMid (dangerStep 0 y0) z0)) ::
                (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym).foldl
                  dangerStep 0)) Rpre).map flipSym) =
          o1' :: o2' :: O'' := hO'
      simp only [List.cons.injEq] at hO'2
      obtain ⟨-, ho2, hoO⟩ := hO'2
      exact ⟨_, hoO.symm, ho2.symm⟩
    obtain ⟨more, hOeq, ho2eq⟩ := hO''
    rw [jAdjOut_init y0 z0 t0] at hsplit
    have hda : ∀ c : Sym, c ≠ s0 → dangerStep 1 c ≠ 3 := by
      intro c hc
      cases c with
      | s0 => exact absurd rfl hc
      | s1 => simp [dangerStep]
      | s2 => simp [dangerStep]
    cases pre with
    | nil => simp at hfold3
    | cons c1 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
        obtain ⟨rfl, -⟩ := hsplit
        simp [dangerStep] at hfold3
      | cons c2 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl, -⟩ := hsplit
          simp only [List.foldl_cons, List.foldl_nil] at hfold3
          have e1 : dangerStep 0 s1 = 1 := rfl
          rw [e1] at hfold3
          exact hda _ (by
            have h1 : flipSym (flipSym (scanMid (dangerStep 0 s1)
                (flipSym (flipSym (scanMid (dangerStep 0 y0) z0))))) ≠ s0 := by
              cases hc2 : flipSym (scanMid (dangerStep 0 s1)
                  (flipSym (flipSym (scanMid (dangerStep 0 y0) z0)))) with
              | s0 => exact absurd hc2 hlo2
              | s1 => simp [flipSym]
              | s2 => simp [flipSym]
            exact h1) hfold3
        | cons c3 pre'' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl, hsplit'⟩ := hsplit
          have hmiss := hmiss' (c3 :: pre'') (post ++ more) (by
            rw [hOeq, hsplit']
            simp [List.append_assoc])
          rw [ho2eq] at hmiss
          simp only [List.foldl_cons, List.foldl_cons] at hfold3
          have e1 : dangerStep 0 s1 = 1 := rfl
          rw [e1] at hfold3
          exact hmiss hfold3

/-- Extending predecessor, fold-1 ending: if the alive prefix `p`
has a level-2 hit and adjusted miss, and the input ends in fold 1,
the output is not bad. -/
theorem not_badConfig_tickWord_of_extend_fold1
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have h2 : 2 ≤ p.length := by
    cases p with
    | nil =>
      cases y with
      | s0 =>
        have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
        have e : dangerStep 0 s0 = 3 := rfl
        rw [ef, e] at hd
        exact absurd hd (by decide)
      | s1 =>
        have ef : (jRun (0,0,0,0,0,0,false,0,0) ([] : List Sym)).2.2.2.2.2.2.1 =
            false := rfl
        rw [ef] at hhit
        simp at hhit
      | s2 =>
        have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
        have e : dangerStep 0 s2 = 2 := rfl
        rw [ef, e] at hd
        exact absurd hd (by decide)
    | cons z1 p =>
      cases p with
      | nil =>
        have hz1 : z1 ≠ s0 := hz z1 (by simp)
        have hfold : dangerStep 0 z1 = 1 ∨ dangerStep 0 z1 = 2 := by
          cases z1 with
          | s0 => exact absurd rfl hz1
          | s1 => exact Or.inl rfl
          | s2 => exact Or.inr rfl
        simp only [List.foldl_cons, List.foldl_nil] at hd
        cases z1 with
        | s0 => exact absurd rfl hz1
        | s1 =>
          have e : dangerStep 0 s1 = 1 := rfl
          rw [e] at hd
          -- y = s2 is the live fold-1 case; derive False from hhit
          cases y with
          | s0 =>
            have e2 : dangerStep 1 s0 = 3 := rfl
            rw [e2] at hd
            exact absurd hd (by decide)
          | s1 =>
            have e2 : dangerStep 1 s1 = 2 := rfl
            rw [e2] at hd
            exact absurd hd (by decide)
          | s2 =>
            have e2 : (jRun (0,0,0,0,0,0,false,0,0) [s1]).2.2.2.2.2.2.1 = false := rfl
            rw [e2] at hhit
            simp at hhit
        | s2 =>
          have e : dangerStep 0 s2 = 2 := rfl
          rw [e] at hd
          cases y with
          | s0 =>
            have e2 : dangerStep 2 s0 = 3 := rfl
            rw [e2] at hd
            exact absurd hd (by decide)
          | s1 =>
            have e2 : dangerStep 2 s1 = 0 := rfl
            rw [e2] at hd
            exact absurd hd (by decide)
          | s2 =>
            have e2 : dangerStep 2 s2 = 3 := rfl
            rw [e2] at hd
            exact absurd hd (by decide)
      | cons z2 p => simp
  obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have hlen : ((scanMids 0 p).map flipSym).length = p.length := by
      rw [List.length_map, scanMids_length]
    cases hcases : (scanMids 0 p).map flipSym with
    | nil => rw [hcases] at hlen; simp at hlen; omega
    | cons a1 rest =>
      cases rest with
      | nil => rw [hcases] at hlen; simp at hlen; omega
      | cons a2 rest => exact ⟨a1, a2, rest, rfl⟩
  have hTw : tickWord (p ++ [y]) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++ [s2, s1, s1, s2, s2] := by
    have hshape : visitWord (p ++ [y]) =
        o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2]) := by
      rw [visitWord_append_single_fold1 p y hp hd, hO]
      simp [List.append_assoc]
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      cases p with
      | nil =>
        simp only [List.length_nil] at h2
        omega
      | cons y0 p =>
        cases p with
        | nil =>
          simp only [List.length_cons, List.length_nil] at h2
          omega
        | cons z0 t0 =>
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (y0 :: z0 :: t0)).map flipSym =
              flipSym (scanMid 0 y0) :: flipSym (scanMid (dangerStep 0 y0) z0) ::
                (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 y0) z0) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 y0) z0) t0).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
    unfold tickWord
    rw [hshape, hadj]
    rfl
  exact not_badConfig_of_jHit_core p (p ++ [y]) [s2, s1, s1, s2, s2] hz hhit
    hmissAdj hTw

/-- Extending predecessor, fold-0 ending: if the alive prefix `p`
has a level-2 hit and adjusted miss, and the input ends in fold 0,
the output is not bad (the ending cell either kills the level-2
fold — extdead-kind, no copied tail — or survives into the ending
block, where the hit already contradicts the miss). -/
theorem not_badConfig_tickWord_of_extend_fold0
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have hld : dangerStep (p.foldl dangerStep 0) y = 0 := hd
    cases p with
    | nil =>
      cases y with
      | s0 =>
        have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
        have e : dangerStep 0 s0 = 3 := rfl
        rw [ef, e] at hld
        exact absurd hld (by decide)
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
        rw [ef, e] at hld
        exact absurd hld (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
        rw [ef, e] at hld
        exact absurd hld (by decide)
    | cons z1 p =>
      cases p with
      | nil =>
        have hz1 : z1 ≠ s0 := hz z1 (by simp)
        simp only [List.foldl_cons, List.foldl_nil] at hld
        cases z1 with
        | s0 => exact absurd rfl hz1
        | s1 =>
          have e : dangerStep 0 s1 = 1 := rfl
          rw [e] at hld
          cases y with
          | s0 =>
            have e2 : dangerStep 1 s0 = 3 := rfl
            rw [e2] at hld
            exact absurd hld (by decide)
          | s1 =>
            have e2 : dangerStep 1 s1 = 2 := rfl
            rw [e2] at hld
            exact absurd hld (by decide)
          | s2 =>
            have e2 : dangerStep 1 s2 = 1 := rfl
            rw [e2] at hld
            exact absurd hld (by decide)
        | s2 =>
          have e : dangerStep 0 s2 = 2 := rfl
          rw [e] at hld
          cases y with
          | s0 =>
            have e2 : dangerStep 2 s0 = 3 := rfl
            rw [e2] at hld
            exact absurd hld (by decide)
          | s1 =>
            have e2 : dangerStep 2 s1 = 0 := rfl
            rw [e2] at hld
            -- live fold-0 case p=[s2], y=s1; hhit must fail
            have ef : (jRun (0,0,0,0,0,0,false,0,0) [s2]).2.2.2.2.2.2.1 = false := rfl
            rw [ef] at hhit
            simp at hhit
          | s2 =>
            have e2 : dangerStep 2 s2 = 3 := rfl
            rw [e2] at hld
            exact absurd hld (by decide)
      | cons z2 p =>
        have h1 : (scanMids 0 (z1 :: z2 :: p)).map flipSym =
            flipSym (scanMid 0 z1) ::
              flipSym (scanMid (dangerStep 0 z1) z2) ::
              (scanMids (dangerStep (dangerStep 0 z1) z2) p).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
  have hTw : tickWord (p ++ [y]) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), s2] := by
    have hshape : visitWord (p ++ [y]) =
        o1 :: o2 :: (O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), s2]) := by
      rw [visitWord_append_single_fold0 p y hp hd, hO]
      simp [List.append_assoc]
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      obtain ⟨z1, z2, t0, rfl⟩ : ∃ z1 z2 t0, p = z1 :: z2 :: t0 := by
        cases p with
        | nil =>
          cases y with
          | s0 =>
            have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
            have e : dangerStep 0 s0 = 3 := rfl
            rw [ef, e] at hd
            exact absurd hd (by decide)
          | s1 =>
            have ef : (jRun (0,0,0,0,0,0,false,0,0) ([] : List Sym)).2.2.2.2.2.2.1 =
                false := rfl
            rw [ef] at hhit
            simp at hhit
          | s2 =>
            have ef : List.foldl dangerStep 0 ([] : List Sym) = 0 := rfl
            have e : dangerStep 0 s2 = 2 := rfl
            rw [ef, e] at hd
            exact absurd hd (by decide)
        | cons z1 p =>
          cases p with
          | nil =>
            have hz1 : z1 ≠ s0 := hz z1 (by simp)
            simp only [List.foldl_cons, List.foldl_nil] at hd
            cases z1 with
            | s0 => exact absurd rfl hz1
            | s1 =>
              have e : dangerStep 0 s1 = 1 := rfl
              rw [e] at hd
              cases y with
              | s0 =>
                have e2 : dangerStep 1 s0 = 3 := rfl
                rw [e2] at hd
                exact absurd hd (by decide)
              | s1 =>
                have e2 : dangerStep 1 s1 = 2 := rfl
                rw [e2] at hd
                exact absurd hd (by decide)
              | s2 =>
                have e2 : dangerStep 1 s2 = 1 := rfl
                rw [e2] at hd
                exact absurd hd (by decide)
            | s2 =>
              have e : dangerStep 0 s2 = 2 := rfl
              rw [e] at hd
              cases y with
              | s0 =>
                have e2 : dangerStep 2 s0 = 3 := rfl
                rw [e2] at hd
                exact absurd hd (by decide)
              | s1 =>
                have e2 : dangerStep 2 s1 = 0 := rfl
                rw [e2] at hd
                have ef : (jRun (0,0,0,0,0,0,false,0,0) [s2]).2.2.2.2.2.2.1 = false := rfl
                rw [ef] at hhit
                simp at hhit
              | s2 =>
                have e2 : dangerStep 2 s2 = 3 := rfl
                rw [e2] at hd
                exact absurd hd (by decide)
          | cons z2 p => exact ⟨z1, z2, p, rfl⟩
      rw [jAdjLive_init]
      have hO2 : (scanMids 0 (z1 :: z2 :: t0)).map flipSym =
          flipSym (scanMid 0 z1) ::
            flipSym (scanMid (dangerStep 0 z1) z2) ::
            (scanMids (dangerStep (dangerStep 0 z1) z2) t0).map flipSym := rfl
      have ho2 : o2 = flipSym (scanMid (dangerStep 0 z1) z2) := by
        have e := congrArg List.tail hO
        rw [hO2] at e
        simp at e
        exact e.1.symm
      have hoO : O' =
          (scanMids (dangerStep (dangerStep 0 z1) z2) t0).map flipSym := by
        have e := congrArg List.tail (congrArg List.tail hO)
        rw [hO2] at e
        simp at e
        exact e.symm
      rw [ho2, hoO]
    unfold tickWord
    rw [hshape, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2])) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2]) = _
    simp [List.append_assoc]
  exact not_badConfig_of_jHit_core p (p ++ [y])
    [flipSym (scanLast (p.foldl dangerStep 0) y), s2] hz hhit hmissAdj hTw

/-- FP1-miss predecessor, hit subcase: if a deadcopy tick's alive
prefix has first pattern at index 1 with adjusted miss (so its
adjusted end state is 0), yet the level-2 run hits, the output is
not bad; the copied-region fold from the adjusted end state 0, if
it ends at 2, still hits in the copied cells or the output is safe
by the copied-ne-two criterion. (The remaining no-hit fp1 words are
exactly the even-length pattern-free continuation family, handled
by the killing-tail argument.) -/
theorem not_badConfig_tickWord_of_fp1miss_hit
    (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s2 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w)).2.2.2.2.2.2.1 =
      true) :
    ¬ BadConfig (tickWord ((s1 :: s2 :: w) ++ y :: x :: t)) := by
  have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by
    apply List.mem_append_left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzmem))
  have hz_p : ∀ z ∈ (s1 :: s2 :: w), z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  have halive0 : AliveFrom 0 (s1 :: s2 :: w) :=
    aliveFrom_extend2 s1 s2 w 0 (by decide) (by decide) halive
  have hOpre : (scanMids 0 (s1 :: s2 :: w)).map flipSym =
      s2 :: s2 :: (scanMids 1 w).map flipSym := by
    have e : scanMids 0 (s1 :: s2 :: w) =
        scanMids 0 [s1, s2] ++ scanMids 1 w := by
      show scanMids 0 ([s1, s2] ++ w) = _
      rw [scanMids_append]
      rfl
    rw [e]
    simp [scanMids, dangerStep, scanMid, flipSym]
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w) =
      s1 :: s1 :: (scanMids 1 w).map flipSym := by
    rw [jAdjLive_init]
    have e2 : dangerStep (dangerStep 0 s1) s2 = 1 := rfl
    have hcell : flipSym (flipSym (scanMid (dangerStep 0 s1) s2)) = s1 := rfl
    rw [e2, hcell]
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w) = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 := by
    intro pre post hpre
    rw [hadj] at hpre
    cases pre with
    | nil => simp
    | cons c1 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
        obtain ⟨rfl, -⟩ := hpre
        simp [dangerStep]
      | cons c2 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, -⟩ := hpre
          simp [dangerStep]
        | cons c3 pre' =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, hpre'⟩ := hpre
          have h1 := hmiss (c3 :: pre') post hpre'
          simp only [List.foldl_cons, List.foldl_cons]
          have e1 : dangerStep 0 s1 = 1 := rfl
          have e2 : dangerStep 1 s1 = 2 := rfl
          rw [e1, e2]
          exact h1
  have hshape := visitAux_deadcopy_shape 0 (s1 :: s2 :: w) y x t halive0 hdeath
  have hO : (scanMids 0 (s1 :: s2 :: w)).map flipSym =
      s2 :: s2 :: (scanMids 1 w).map flipSym := hOpre
  have hTw : tickWord ((s1 :: s2 :: w) ++ y :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w) ++
        ([flipSym (scanLast ((s1 :: s2 :: w).foldl dangerStep 0) y),
          flipSym x] ++ t) := by
    have hvw : visitWord ((s1 :: s2 :: w) ++ y :: x :: t) =
        s2 :: s2 :: ((scanMids 1 w).map flipSym ++
          [flipSym (scanLast ((s1 :: s2 :: w).foldl dangerStep 0) y),
            flipSym x] ++ t) := by
      unfold visitWord
      rw [hshape, hO]
      simp [List.append_assoc]
    unfold tickWord
    rw [hvw, hadj]
    show cStep (s2 :: s2 :: ((scanMids 1 w).map flipSym ++
      [flipSym (scanLast ((s1 :: s2 :: w).foldl dangerStep 0) y),
        flipSym x] ++ t)) = _
    show s1 :: flipSym s2 :: ((scanMids 1 w).map flipSym ++
      [flipSym (scanLast ((s1 :: s2 :: w).foldl dangerStep 0) y),
        flipSym x] ++ t) = _
    have ef : flipSym s2 = s1 := rfl
    rw [ef]
    simp [List.append_assoc]
  exact not_badConfig_of_jHit_core (s1 :: s2 :: w)
    ((s1 :: s2 :: w) ++ y :: x :: t)
    ([flipSym (scanLast ((s1 :: s2 :: w).foldl dangerStep 0) y), flipSym x] ++ t)
    hz_p hhit hmissAdj hTw

/-- Free-2 small shape: a deadcopy tick with alive prefix
`[s1, s1]` and death cell `s2` whose copied region ends at 2 with
no killing suffix in the tail — the output is bad only through the
level-2 fold over the copied tail; if the level-2 adjusted fold
over `[s1, s1] ++ copied` hits, the output is safe. This is the
`x = s1` and `t` starting `[s2, s2]` cases already discharged
elsewhere; here we record the contrapositive shape used by the
induction: such a tick with hit is handled by the core lemma. -/
theorem not_badConfig_tickWord_of_one_one_hit (x : Sym) (t : List Sym)
    (hdeath : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1]).2.2.2.2.2.2.1 =
      true) :
    ¬ BadConfig (tickWord (([s1, s1] : List Sym) ++ s2 :: x :: t)) := by
  have hp : AliveFrom 0 [s1, s1] := aliveFrom_one_one
  have hz_p : ∀ z ∈ ([s1, s1] : List Sym), z ≠ s0 := by
    intro z hzmem
    simp at hzmem
    rcases hzmem with rfl | rfl <;> simp
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 := by
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] =
        [s1, s2] := rfl
    intro pre post hpre
    rw [hadj] at hpre
    cases pre with
    | nil => simp
    | cons c1 pre =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
        obtain ⟨rfl, -⟩ := hpre
        simp [dangerStep]
      | cons c2 pre =>
        cases pre with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
          obtain ⟨rfl, rfl, -⟩ := hpre
          simp [dangerStep]
        | cons c3 pre => simp at hpre
  have hshape := visitAux_deadcopy_shape 0 [s1, s1] s2 x t hp hdeath
  have hO : (scanMids 0 [s1, s1]).map flipSym = s2 :: s1 :: [] := by
    simp [scanMids, dangerStep, scanMid, flipSym]
  have hTw : tickWord (([s1, s1] : List Sym) ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] ++
        [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2),
          flipSym x] ++ t := by
    have hvw : visitWord (([s1, s1] : List Sym) ++ s2 :: x :: t) =
        s2 :: s1 :: (([] : List Sym) ++
          [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2),
            flipSym x] ++ t) := by
      unfold visitWord
      rw [hshape, hO]
      simp [List.append_assoc]
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] =
        s1 :: flipSym s1 :: [] := rfl
    unfold tickWord
    rw [hvw, hadj]
    show cStep (s2 :: s1 :: (([] : List Sym) ++
      [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2),
        flipSym x] ++ t)) = _
    show s1 :: flipSym s1 :: (([] : List Sym) ++
      [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2),
        flipSym x] ++ t) = _
    simp [List.append_assoc]
  exact not_badConfig_of_jHit_core [s1, s1]
    (([s1, s1] : List Sym) ++ s2 :: x :: t)
    ([flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2),
      flipSym x] ++ t)
    hz_p hhit hmissAdj hTw

set_option maxRecDepth 8192 in
/-- Filter F6 on reachable states: `a ≤ 1`, `a2 = 2`, `ph = 2`,
`idx ≥ 5` forces a level-2 hit (the only no-hit `a ≤ 1`, `a2 = 2`
states have `idx ≤ 4`). -/
theorem jGood_hit_of_fold1_large : jGoodList.all (fun s =>
    !((s.1 == 0 || s.1 == 1) && s.2.2.1 == 2 &&
      s.2.2.2.2.2.1 == 2 && (5 ≤ s.2.2.2.2.2.2.2.2)) ||
      s.2.2.2.2.2.2.1) = true := rfl

/-- Extraction of filter F6. -/
theorem jHit_of_a_le_one_a2_eq_two (s : JState) (hs : s ∈ jGoodList)
    (ha : s.1 ≤ 1) (ha2 : s.2.2.1 = 2) (hph : s.2.2.2.2.2.1 = 2)
    (hidx : 5 ≤ s.2.2.2.2.2.2.2.2) :
    s.2.2.2.2.2.2.1 = true := by
  have hall := List.all_eq_true.mp jGood_hit_of_fold1_large s hs
  have ha' : (s.1 == 0 || s.1 == 1) = true := by
    cases h0 : s.1 with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ m => omega
  rw [ha', ha2, hph, decide_eq_true hidx] at hall
  simp at hall
  exact hall

/-- The `idx` component of a joint run. -/
theorem jRun_idx (w : List Sym) (s : JState) (hsidx : s.2.2.2.2.2.2.2.2 ≤ 6) :
    (jRun s w).2.2.2.2.2.2.2.2 =
      min (s.2.2.2.2.2.2.2.2 + w.length) 6 := by
  induction w generalizing s with
  | nil =>
    simp only [jRun, List.foldl_nil, List.length_nil, Nat.add_zero,
      Nat.min_eq_left hsidx]
  | cons y t ih =>
    rw [jRun_cons]
    have h1 : (jStep s y).2.2.2.2.2.2.2.2 =
        min (s.2.2.2.2.2.2.2.2 + 1) 6 := rfl
    have hle : (jStep s y).2.2.2.2.2.2.2.2 ≤ 6 := by
      rw [h1]; omega
    have h2 := ih (s := jStep s y) hle
    rw [h2, h1]
    simp only [List.length_cons]
    omega

theorem jRun_idx_init (w : List Sym) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) w).2.2.2.2.2.2.2.2 =
      min w.length 6 := by
  have h := jRun_idx w (0, 0, 0, 0, 0, 0, false, 0, 0) (by decide)
  simpa using h

/-- The `d` component of a joint run is the level-1 output fold, as in
`adRun_snd`. -/
theorem jRun_snd (s : JState) (w : List Sym) :
    (jRun s w).2.1 =
      (((scanMids s.1 w).map flipSym).foldl dangerStep s.2.1) := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih =>
    have h1 : (jRun s (y :: t)).2.1 = (jRun (jStep s y) t).2.1 := rfl
    rw [h1, ih]
    rfl

/-- A pattern cell of the `(a, d)` transducer: the output fold from
`d` over `flipSym (scanMid a z)` reaches 3. Used to convert the
`exists_first_pattern` disjunction into `jIsPattern`. -/
theorem jIsPattern_true_of_ad (a d : Nat) (z : Sym)
    (hdisj : (a = 0 ∧ d = 2 ∧ z = s1) ∨ (a = 1 ∧ d = 2 ∧ z = s2) ∨
      (a = 2 ∧ d = 2 ∧ z = s1)) :
    jIsPattern a d z = true := by
  rcases hdisj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

/-- Pattern-free prefixes keep the joint `fp` component at 0: if no
output-fold prefix from `(s.1, s.2.1)` hits 3, every step is
pattern-free for the joint run, so `fp` never fires. -/
theorem jRun_fp_eq_zero (w : List Sym) (s : JState)
    (hfp : s.2.2.2.2.2.2.2.1 = 0)
    (hpre : ∀ u v, w = u ++ v →
      (((scanMids s.1 u).map flipSym).foldl dangerStep s.2.1) ≠ 3) :
    (jRun s w).2.2.2.2.2.2.2.1 = 0 := by
  induction w generalizing s with
  | nil => exact hfp
  | cons c w ih =>
    have hpat : jIsPattern s.1 s.2.1 c = false := by
      cases hpc : jIsPattern s.1 s.2.1 c with
      | false => rfl
      | true =>
        have h1 := hpre [c] w rfl
        unfold jIsPattern at hpc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpc
        obtain ⟨hd2, hdisj⟩ := hpc
        have hfold1 : (((scanMids s.1 [c]).map flipSym).foldl dangerStep
            s.2.1) = 3 := by
          rcases hdisj with (⟨ha, rfl⟩ | ⟨ha, rfl⟩) | ⟨ha, rfl⟩
          · rw [ha, hd2]; rfl
          · rw [ha, hd2]; rfl
          · rw [ha, hd2]; rfl
        exact absurd hfold1 h1
    have hstep : (jStep s c).2.2.2.2.2.2.2.1 = 0 := by
      show (if s.2.2.2.2.2.2.2.1 == 0 && jIsPattern s.1 s.2.1 c
          then min (s.2.2.2.2.2.2.2.2 + 1) 6
          else s.2.2.2.2.2.2.2.1) = _
      rw [hfp]
      simp [hpat]
    have hpre' : ∀ u v, w = u ++ v →
        (((scanMids (jStep s c).1 u).map flipSym).foldl dangerStep
          (jStep s c).2.1) ≠ 3 := by
      intro u v huv
      have h := hpre (c :: u) v (by simp only [List.cons_append, huv])
      have hsplit : (((scanMids s.1 (c :: u)).map flipSym).foldl dangerStep
          s.2.1) =
          (((scanMids (dangerStep s.1 c) u).map flipSym).foldl dangerStep
            (dangerStep s.2.1 (flipSym (scanMid s.1 c)))) := rfl
      rw [hsplit] at h
      exact h
    have h1 : (jRun s (c :: w)).2.2.2.2.2.2.2.1 =
        (jRun (jStep s c) w).2.2.2.2.2.2.2.1 := rfl
    rw [h1]
    exact ih (jStep s c) hstep hpre'

/-- The joint `fp` component at the first pattern cell: after a
pattern-free prefix `pre` (prefix output folds from `(0, 0)` never
hit 3) and a pattern cell `z`, `fp` becomes `min (pre.length + 1) 6`,
and stays there (`jRun_fp_of_ne`). -/
theorem jRun_fp_at_pattern (pre : List Sym) (z : Sym) (post : List Sym)
    (hpre : ∀ u v, pre = u ++ v →
      (((scanMids 0 u).map flipSym).foldl dangerStep 0) ≠ 3)
    (hdisj : ((adRun 0 0 pre).1 = 0 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1) ∨
      ((adRun 0 0 pre).1 = 1 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s2) ∨
      ((adRun 0 0 pre).1 = 2 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1)) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
      (pre ++ z :: post)).2.2.2.2.2.2.2.1 = min (pre.length + 1) 6 := by
  have hfp0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
      pre).2.2.2.2.2.2.2.1 = 0 :=
    jRun_fp_eq_zero pre (0, 0, 0, 0, 0, 0, false, 0, 0) rfl hpre
  have hcomp : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).1 = (adRun 0 0 pre).1 ∧
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.1 = (adRun 0 0 pre).2 := by
    refine ⟨?_, ?_⟩
    · rw [jRun_fst, adRun_fst]
    · rw [jRun_snd, adRun_snd]
  have hpat : jIsPattern
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).1
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.1 z = true := by
    rw [hcomp.1, hcomp.2]
    exact jIsPattern_true_of_ad (adRun 0 0 pre).1 (adRun 0 0 pre).2 z hdisj
  have hidx : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
      pre).2.2.2.2.2.2.2.2 = min pre.length 6 := jRun_idx_init pre
  have hstepopen : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (pre ++ z :: post) =
      jRun (jStep (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre) z) post := by
    have e1 : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (pre ++ z :: post) =
        jRun (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre) (z :: post) := by
      show (pre ++ z :: post).foldl jStep (0, 0, 0, 0, 0, 0, false, 0, 0) = _
      rw [List.foldl_append]
      rfl
    rw [e1]
    rfl
  rw [hstepopen]
  have hfp1 : (jStep (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre)
      z).2.2.2.2.2.2.2.1 = min (pre.length + 1) 6 := by
    show (if (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.2.2.2.2.2.2.1 == 0 &&
        jIsPattern (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).1
          (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.1 z
      then min ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.2.2.2.2.2.2.2 + 1) 6
      else (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre).2.2.2.2.2.2.2.1) = _
    rw [hfp0, hpat, hidx]
    simp only [beq_self_eq_true, Bool.true_and, if_true]
    omega
  have hne : (jStep (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) pre)
      z).2.2.2.2.2.2.2.1 ≠ 0 := by
    rw [hfp1]
    omega
  rw [jRun_fp_of_ne post _ hne, hfp1]

/-- Absorbing fold from 3. -/
theorem dangerFold_three (u : List Sym) :
    (u.foldl dangerStep 3) = 3 := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [List.foldl_cons]
    have e : dangerStep 3 c = 3 := by cases c <;> rfl
    rw [e]
    exact ih

/-- Late-pattern predecessor: a deadcopy tick whose first pattern
sits at index ≥ 4 (joint `fp ≥ 5`) and whose adjusted live fold
misses has a level-2 hit by filter F5, hence a non-bad output. -/
theorem not_badConfig_tickWord_of_late_pattern
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hpat : ∃ pre z post, p = pre ++ z :: post ∧
      (∀ u v, pre = u ++ v →
        (((scanMids 0 u).map flipSym).foldl dangerStep 0) ≠ 3) ∧
      (((adRun 0 0 pre).1 = 0 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1) ∨
       ((adRun 0 0 pre).1 = 1 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s2) ∨
       ((adRun 0 0 pre).1 = 2 ∧ (adRun 0 0 pre).2 = 2 ∧ z = s1)) ∧
      4 ≤ pre.length)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: t)) := by
  obtain ⟨pre, z, post, hp_eq, hpre, hdisj, hlen4⟩ := hpat
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  have hfold2 : p.foldl dangerStep 0 = 2 := (death_eq_two_s2 p y x t hz hp hd).1
  have ha : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 = 2 := by
    rw [jRun_fst]
    exact hfold2
  have ha2le : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≤ 2 := by
    have hne3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
      rw [jRun_a2]
      exact hmissAdj _ [] (by simp)
    have hle3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≤ 3 := by
      rw [jRun_a2]
      exact dangerFold_le_three_from2 _ 0 (by decide)
    omega
  have hph : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.1 = 2 := by
    rw [jRun_ph_init]
    have h2 : 2 ≤ p.length := by
      rw [hp_eq]
      simp only [List.length_append, List.length_cons]
      omega
    omega
  have hfp : 5 ≤ (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.1 := by
    rw [hp_eq, jRun_fp_at_pattern pre z post hpre hdisj]
    omega
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init p hz_p hp
  have hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true :=
    jHit_of_fst_eq_two_fp_ge5 _ hmem ha ha2le hph hfp
  exact not_badConfig_tickWord_of_jHit p y x t hz_p hp hd hhit hmissAdj

/-- Fold-0 ending predecessor with adjusted end 2: the alive prefix
ends at danger state 2 (only `(2, s1)` steps to 0), so filter F2
gives the level-2 hit. -/
theorem not_badConfig_tickWord_of_extend_fold0_ae2
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0)
    (ha2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by decide) hp
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · exact h
  have h2len : 2 ≤ p.length := by
    cases p with
    | nil =>
      simp only [List.foldl_nil] at hfold2
      exact absurd hfold2 (by decide)
    | cons c p' =>
      cases p' with
      | nil =>
        have hc : c ≠ s0 := hz c (by simp)
        cases c with
        | s0 => exact absurd rfl hc
        | s1 =>
          have e : (List.foldl dangerStep 0 [s1]) = 1 := rfl
          rw [e] at hfold2
          exact absurd hfold2 (by decide)
        | s2 =>
          have e : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              [s2]).2.2.1 = 1 := rfl
          rw [e] at ha2
          exact absurd ha2 (by decide)
      | cons c2 p'' => simp
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init p hz hp
  have hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true := by
    apply jHit_of_fst_eq_two_snd_eq_two _ hmem _ ha2 _
    · rw [jRun_fst]; exact hfold2
    · rw [jRun_ph_init]; omega
  exact not_badConfig_tickWord_of_extend_fold0 p y hz hp hd hhit hmissAdj

/-- Large fold-1 ending predecessor with adjusted end 2: the alive
prefix ends at danger state 0 or 1, and with length ≥ 5 filter F6
gives the level-2 hit. -/
theorem not_badConfig_tickWord_of_extend_fold1_large
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (ha2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2)
    (hlen : 5 ≤ p.length)
    (hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by decide) hp
  have hfold01 : p.foldl dangerStep 0 ≤ 1 := by
    have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hdisj with h | h | h
    · omega
    · omega
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 2 s1 = 0 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 2 s2 = 3 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init p hz hp
  have hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true := by
    apply jHit_of_a_le_one_a2_eq_two _ hmem _ ha2 _ _
    · rw [jRun_fst]; exact hfold01
    · rw [jRun_ph_init]; omega
    · rw [jRun_idx_init]; omega
  exact not_badConfig_tickWord_of_extend_fold1 p y hz hp hd hhit hmissAdj

/-- If the adjusted endpoint is not 3, no adjusted prefix fold hits
3: state 3 is absorbing for `dangerStep`. This supplies the adjusted
miss hypothesis in the fold-0/fold-1 ending predecessors. -/
theorem adjMiss_of_a2_ne_three (p : List Sym)
    (ha2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3) :
    ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 := by
  intro pre post hpre h3
  apply ha2
  rw [jRun_a2]
  have hfold : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
      dangerStep 0 = 3 := by
    rw [hpre, List.foldl_append, h3]
    exact dangerFold_three post
  exact hfold

/-- Generic death-location closer: if `Tw = A ++ B`, adjusted/live
prefixes of `A` never fold to 3, and no decomposition of the ending
block `B` has its next cell step to 3 from the end state of `A`,
then `Tw` has no bad death decomposition. -/
theorem not_badConfig_of_adjlive_append_block
    (A B Tw : List Sym)
    (hTw : Tw = A ++ B)
    (hmissA : ∀ pre post, A = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3)
    (hblock : ∀ bpre y'' x'' t'',
      B = bpre ++ y'' :: x'' :: t'' →
      dangerStep (bpre.foldl dangerStep (A.foldl dangerStep 0)) y'' ≠ 3) :
    ¬ BadConfig Tw := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', -, hd', -, -, -, -⟩
  rw [hTw] at hw'
  have heq : A ++ B = p' ++ (y' :: x' :: t') := hw'
  rcases (List.append_eq_append_iff.mp heq) with h | h
  · -- the death prefix p' extends A; the death cell lies in B
    obtain ⟨bs, hp'eq, hB⟩ := h
    have hdeath := hblock bs y' x' t' hB
    have hfold : (p'.foldl dangerStep 0) =
        bs.foldl dangerStep (A.foldl dangerStep 0) := by
      rw [hp'eq, List.foldl_append]
    rw [hfold] at hd'
    exact hdeath hd'
  · -- the death prefix lies inside A
    obtain ⟨bs, hA, hB⟩ := h
    cases bs with
    | nil =>
      simp only [List.append_nil] at hA
      have hdeath := hblock [] y' x' t' (by
        have hB' : B = [] ++ y' :: x' :: t' := hB.symm
        exact hB')
      rw [hA] at hdeath
      exact hdeath hd'
    | cons z bs' =>
      exfalso
      have hz' : z = y' := by
        have e := congrArg List.head? hB
        simp at e
        exact e.symm
      have hmiss := hmissA (p' ++ [z]) bs' (by
        rw [hA]
        simp [List.append_assoc])
      have hfold : ((p' ++ [z]).foldl dangerStep 0) =
          dangerStep (p'.foldl dangerStep 0) z := by
        rw [List.foldl_append]
        simp
      rw [hfold, hz'] at hmiss
      exact hmiss hd'

/-- Fold-0 ending predecessor with adjusted end 0 or 1: forcing
`(fold p, y) = (2, s1)` gives output `adjlive ++ [s2,s2]` when
`|p| ≥ 2`; adjusted prefixes miss 3 (endpoint ≠ 3), and the block
`[s2,s2]` has no death-shaped decomposition stepping to 3 from end
state 0 or 1 (the only step to 3 would exhaust the block).  The sole
short live input is `p=[s2]`, `y=s1`, whose output is checked by
`decide` through the same generic closer with `A=[s1]`. -/
theorem not_badConfig_tickWord_of_extend_fold0_ae01
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by decide) hp
  have hfold2 : p.foldl dangerStep 0 = 2 ∧ y = s1 := by
    have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · refine ⟨h, ?_⟩
      cases y with
      | s0 => exact absurd rfl hy
      | s1 => rfl
      | s2 =>
        have e : dangerStep 2 s2 = 3 := rfl
        rw [h, e] at hd
        exact absurd hd (by decide)
  obtain ⟨hfold2eq, hy1⟩ := hfold2
  subst hy1
  have hae0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
    rcases hae with h | h <;> rw [h] <;> decide
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae0
  have hblock_s2s2 : ∀ (ae : Nat) (bpre : List Sym) (y'' x'' : Sym)
      (t'' : List Sym),
      ([s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
      (ae = 0 ∨ ae = 1) →
      dangerStep (bpre.foldl dangerStep ae) y'' ≠ 3 := by
    intro ae bpre y'' x'' t'' hb hae'
    have h2 := congrArg List.length hb
    simp only [List.length_append, List.length_cons] at h2
    have hb0 : bpre = [] := by
      cases bpre with
      | nil => rfl
      | cons c bpre => simp at h2; omega
    subst hb0
    simp only [List.foldl_nil]
    have hyy : y'' = s2 := by
      have h := hb
      simp at h
      exact h.1.symm
    rw [hyy]
    rcases hae' with rfl | rfl <;> decide
  cases p with
  | nil =>
    simp only [List.foldl_nil] at hfold2eq
    exact absurd hfold2eq (by decide)
  | cons c p' =>
    cases p' with
    | nil =>
      have hc : c ≠ s0 := hz c (by simp)
      cases c with
      | s0 => exact absurd rfl hc
      | s1 =>
        have e : (List.foldl dangerStep 0 [s1]) = 1 := rfl
        rw [e] at hfold2eq
        exact absurd hfold2eq (by decide)
      | s2 =>
        -- short live input [s2,s1]: output [s1,s1,s2] = [s1] ++ [s1,s2]
        have hTw : tickWord ([s2] ++ [s1]) = [s1] ++ [s1, s2] := by decide
        have hmissA : ∀ pre post, ([s1] : List Sym) = pre ++ post →
            (pre.foldl dangerStep 0) ≠ 3 := by
          intro pre post hpre h3
          have hlen : pre.length ≤ 1 := by
            have h2 := congrArg List.length hpre
            simp only [List.length_append] at h2
            have hprelen : ([s1] : List Sym).length = 1 := rfl
            omega
          cases pre with
          | nil => simp at h3
          | cons c pre =>
            cases pre with
            | nil =>
              have hc1 : [c] = ([s1] : List Sym) := by
                have e := hpre
                simp at e
                rw [e.1]
              rw [hc1] at h3
              exact absurd h3 (by decide)
            | cons c2 pre =>
              simp only [List.length_cons] at hlen
              omega
        have hblock : ∀ bpre y'' x'' t'',
            ([s1, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
            dangerStep (bpre.foldl dangerStep
              ((([s1] : List Sym).foldl dangerStep 0))) y'' ≠ 3 := by
          intro bpre y'' x'' t'' hb
          have h2 := congrArg List.length hb
          simp only [List.length_append, List.length_cons] at h2
          have hb0 : bpre = [] := by
            cases bpre with
            | nil => rfl
            | cons c bpre => simp at h2; omega
          subst hb0
          simp only [List.foldl_nil]
          have hyy : y'' = s1 := by
            have h := hb
            simp at h
            exact h.1.symm
          rw [hyy]
          decide
        exact not_badConfig_of_adjlive_append_block [s1] [s1, s2]
          (tickWord ([s2] ++ [s1])) hTw hmissA hblock
    | cons c2 p'' =>
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c :: c2 :: p'')).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c :: c2 :: p'')).map flipSym =
            flipSym (scanMid 0 c) ::
              flipSym (scanMid (dangerStep 0 c) c2) ::
              (scanMids (dangerStep (dangerStep 0 c) c2) p'').map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c :: c2 :: p'') ++ [s1]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c :: c2 :: p'') ++
            [s2, s2] := by
        have hd' : dangerStep ((c :: c2 :: p'').foldl dangerStep 0) s1 = 0 := hd
        have hshape : visitWord ((c :: c2 :: p'') ++ [s1]) =
            o1 :: o2 :: (O' ++ [s2, s2]) := by
          have h0 := visitWord_append_single_fold0 (c :: c2 :: p'') s1 hp hd'
          rw [hfold2eq] at h0
          have e : flipSym (scanLast 2 s1) = s2 := rfl
          rw [e] at h0
          rw [h0, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c :: c2 :: p'') = s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c :: c2 :: p'')).map flipSym =
              flipSym (scanMid 0 c) ::
                flipSym (scanMid (dangerStep 0 c) c2) ::
                (scanMids (dangerStep (dangerStep 0 c) c2) p'').map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c) c2) p'').map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        show cStep (o1 :: o2 :: (O' ++ [s2, s2])) = _
        show s1 :: flipSym o2 :: (O' ++ [s2, s2]) = _
        simp [List.append_assoc]
      have hAe : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
          (c :: c2 :: p'')).foldl dangerStep 0) =
          (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (c :: c2 :: p'')).2.2.1 := by
        rw [jRun_a2]
      have hblock : ∀ bpre y'' x'' t'',
          ([s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
          dangerStep (bpre.foldl dangerStep
            ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c :: c2 :: p'')).foldl dangerStep 0)) y'' ≠ 3 := by
        intro bpre y'' x'' t'' hb
        rw [hAe]
        exact hblock_s2s2 _ bpre y'' x'' t'' hb hae
      exact not_badConfig_of_adjlive_append_block
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c :: c2 :: p''))
        [s2, s2] (tickWord ((c :: c2 :: p'') ++ [s1])) hTw hmissAdj hblock

/-- Fold-1 ending predecessor with adjusted end 0: the output is
`adjlive ++ [s2,s1,s1,s2,s2]` (for `|p| ≥ 2`); adjusted prefixes miss
3, and from end state 0 the block folds 2,0,1,1,1, so no death-shaped
decomposition steps to 3 (the last-cell case exhausts the block).
The short live inputs `p=[s1],y=s2` and `p=[s2],y=s1` are closed by
the same generic closer on their concrete outputs. -/
theorem not_badConfig_tickWord_of_extend_fold1_ae0
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hlen1 : 1 ≤ p.length)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hae0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
    rw [hae]; decide
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae0
  have hblock5 : ∀ (bpre : List Sym) (y'' x'' : Sym) (t'' : List Sym),
      ([s2, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
      dangerStep (bpre.foldl dangerStep 0) y'' ≠ 3 := by
    intro bpre y'' x'' t'' hb
    have h2 := congrArg List.length hb
    simp only [List.length_append, List.length_cons] at h2
    cases bpre with
    | nil =>
      have hyy : y'' = s2 := by
        have h := hb
        simp at h
        exact h.1.symm
      rw [hyy]
      decide
    | cons c1 b1 =>
      cases b1 with
      | nil =>
        have hyy : y'' = s1 := by
          have h := hb
          simp at h
          exact h.2.1.symm
        rw [hyy]
        have hc1 : c1 = s2 := by
          have h := hb
          simp at h
          exact h.1.symm
        subst hc1
        decide
      | cons c2 b2 =>
        cases b2 with
        | nil =>
          have hyy : y'' = s1 := by
            have h := hb
            simp at h
            exact h.2.2.1.symm
          rw [hyy]
          have hc12 : c1 = s2 ∧ c2 = s1 := by
            have h := hb
            simp at h
            exact ⟨h.1.symm, h.2.1.symm⟩
          obtain ⟨rfl, rfl⟩ := hc12
          decide
        | cons c3 b3 =>
          cases b3 with
          | nil =>
            have hyy : y'' = s2 := by
              have h := hb
              simp at h
              exact h.2.2.2.1.symm
            rw [hyy]
            have hc123 : c1 = s2 ∧ c2 = s1 ∧ c3 = s1 := by
              have h := hb
              simp at h
              exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
            obtain ⟨rfl, rfl, rfl⟩ := hc123
            decide
          | cons c4 b4 => simp at h2; omega
  cases p with
  | nil => simp at hlen1
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      have hc1 : c1 ≠ s0 := hz c1 (by simp)
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        cases y with
        | s0 => exact absurd hd (by decide)
        | s1 => exact absurd hd (by decide)
        | s2 =>
          have hTw : tickWord ([s1] ++ [s2]) = [s1] ++ [s1, s1, s1, s2, s2] := by
            decide
          have hmissA : ∀ pre post, ([s1] : List Sym) = pre ++ post →
              (pre.foldl dangerStep 0) ≠ 3 := by
            intro pre post hpre h3
            have hlen : pre.length ≤ 1 := by
              have h2 := congrArg List.length hpre
              simp only [List.length_append] at h2
              have hprelen : ([s1] : List Sym).length = 1 := rfl
              omega
            cases pre with
            | nil => simp at h3
            | cons c pre =>
              cases pre with
              | nil =>
                have hc1' : [c] = ([s1] : List Sym) := by
                  have e := hpre
                  simp at e
                  rw [e.1]
                rw [hc1'] at h3
                exact absurd h3 (by decide)
              | cons c2 pre =>
                simp only [List.length_cons] at hlen
                omega
          have hAe1 : (([s1] : List Sym).foldl dangerStep 0) = 1 := rfl
          have hblock : ∀ bpre y'' x'' t'',
              ([s1, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
              dangerStep (bpre.foldl dangerStep
                ((([s1] : List Sym).foldl dangerStep 0))) y'' ≠ 3 := by
            intro bpre y'' x'' t'' hb
            rw [hAe1]
            have h2 := congrArg List.length hb
            simp only [List.length_append, List.length_cons] at h2
            cases bpre with
            | nil =>
              have hyy : y'' = s1 := by
                have h := hb
                simp at h
                exact h.1.symm
              rw [hyy]
              decide
            | cons d1 b1 =>
              cases b1 with
              | nil =>
                have hyy : y'' = s1 := by
                  have h := hb
                  simp at h
                  exact h.2.1.symm
                rw [hyy]
                have hd1 : d1 = s1 := by
                  have h := hb
                  simp at h
                  exact h.1.symm
                subst hd1
                decide
              | cons d2 b2 =>
                cases b2 with
                | nil =>
                  have hyy : y'' = s1 := by
                    have h := hb
                    simp at h
                    exact h.2.2.1.symm
                  rw [hyy]
                  have hd12 : d1 = s1 ∧ d2 = s1 := by
                    have h := hb
                    simp at h
                    exact ⟨h.1.symm, h.2.1.symm⟩
                  obtain ⟨rfl, rfl⟩ := hd12
                  decide
                | cons d3 b3 =>
                  cases b3 with
                  | nil =>
                    have hyy : y'' = s2 := by
                      have h := hb
                      simp at h
                      exact h.2.2.2.1.symm
                    rw [hyy]
                    have hd123 : d1 = s1 ∧ d2 = s1 ∧ d3 = s1 := by
                      have h := hb
                      simp at h
                      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
                    obtain ⟨rfl, rfl, rfl⟩ := hd123
                    decide
                  | cons d4 b4 => simp at h2; omega
          exact not_badConfig_of_adjlive_append_block [s1] [s1, s1, s1, s2, s2]
            (tickWord ([s1] ++ [s2])) hTw hmissA hblock
      | s2 =>
        cases y with
        | s0 => exact absurd hd (by decide)
        | s1 => exact absurd hd (by decide)
        | s2 => exact absurd hd (by decide)
    | cons c2 p2 =>
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
            flipSym (scanMid 0 c1) ::
              flipSym (scanMid (dangerStep 0 c1) c2) ::
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c1 :: c2 :: p2) ++ [y]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
            [s2, s1, s1, s2, s2] := by
        have hshape : visitWord ((c1 :: c2 :: p2) ++ [y]) =
            o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2]) := by
          rw [visitWord_append_single_fold1 (c1 :: c2 :: p2) y hp hd, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2) = s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
              flipSym (scanMid 0 c1) ::
                flipSym (scanMid (dangerStep 0 c1) c2) ::
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        rfl
      have hAe : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
          (c1 :: c2 :: p2)).foldl dangerStep 0) =
          (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2)).2.2.1 := by
        rw [jRun_a2]
      have hblock : ∀ bpre y'' x'' t'',
          ([s2, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
          dangerStep (bpre.foldl dangerStep
            ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).foldl dangerStep 0)) y'' ≠ 3 := by
        intro bpre y'' x'' t'' hb
        rw [hAe, hae]
        exact hblock5 bpre y'' x'' t'' hb
      exact not_badConfig_of_adjlive_append_block
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2))
        [s2, s1, s1, s2, s2] (tickWord ((c1 :: c2 :: p2) ++ [y]))
        hTw hmissAdj hblock

/-- Hitting prefix: a word whose fold from a non-3 start ends at 3
has a first cell stepping to 3. -/
theorem exists_split_fold_three_gen : ∀ (a : Nat), a ≠ 3 → ∀ (A : List Sym),
    A.foldl dangerStep a = 3 →
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep a) z = 3 := by
  intro a ha A
  induction A generalizing a with
  | nil =>
    intro hA
    simp only [List.foldl_nil] at hA
    exact absurd hA ha
  | cons c A ih =>
    intro hA
    by_cases hc : dangerStep a c = 3
    · exact ⟨[], c, A, by simp, by simpa using hc⟩
    · have hA' : A.foldl dangerStep (dangerStep a c) = 3 := hA
      obtain ⟨pre, z, post, hpost, hz⟩ := ih (a := dangerStep a c) hc hA'
      exact ⟨c :: pre, z, post, by simp [hpost], hz⟩

/-- Hitting prefix from start state 0. -/
theorem exists_split_fold_three (A : List Sym)
    (hA : A.foldl dangerStep 0 = 3) :
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep 0) z = 3 :=
  exists_split_fold_three_gen 0 (by decide) A hA

/-- Killing-suffix block closer: if `Tw = A ++ (B0 ++ [s2,s2])` with
fold over `A` ending at 3, and `|B0| ≥ 2`, then `Tw` is not bad.  If the bad
prefix reaches past `A`, the hitting cell inside `A` contradicts its
aliveness; otherwise the bad tail ends with `[s2,s2]`, a killing
suffix. -/
theorem not_badConfig_of_adjlive_append_block_kill
    (A B0 Tw : List Sym)
    (hTw : Tw = A ++ (B0 ++ [s2, s2]))
    (hfoldA : (A.foldl dangerStep 0) = 3)
    (hB0len : 2 ≤ B0.length) :
    ¬ BadConfig Tw := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', -, -, hnokill⟩
  rw [hTw] at hw'
  have heq : A ++ (B0 ++ [s2, s2]) = p' ++ (y' :: x' :: t') := hw'
  rcases (List.append_eq_append_iff.mp heq) with h | h
  · -- p' reaches past A: hitting cell in A lies in p', contra alive
    exfalso
    obtain ⟨bs, hp'eq, -⟩ := h
    obtain ⟨pre, z, post, hAeq, hz3⟩ := exists_split_fold_three A hfoldA
    have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
      halive' pre z (post ++ bs) (by
        rw [hp'eq, hAeq]
        simp [List.append_assoc])
    omega
  · -- p' is inside A: the bad tail ends with the block's [s2,s2]
    obtain ⟨bs, hAeq, hBeq⟩ := h
    have hge : 2 ≤ (bs ++ B0).length := by
      simp only [List.length_append]
      omega
    have ht'kill : t' = ((bs ++ B0).drop 2) ++ [s2, s2] := by
      have h1 : (bs ++ B0) ++ [s2, s2] = y' :: x' :: t' := by
        have h := hBeq.symm
        rw [← List.append_assoc] at h
        exact h
      have h3 : t' = ((bs ++ B0) ++ [s2, s2]).drop 2 := by
        rw [h1]
        rfl
      rw [h3, List.drop_append_of_le_length hge]
    exact hnokill ⟨(bs ++ B0).drop 2, [s2, s2], killingTails.1, ht'kill⟩

/-- Killing-suffix block closer with a one-cell block prefix:
`Tw = A ++ ([s1] ++ [s2, s2])` with fold over `A` ending at 3.
If the bad prefix reaches past `A`, the hitting cell in `A`
contradicts aliveness; if it ends exactly at `A`, aliveness itself
contradicts the fold ending at 3; otherwise the bad tail ends with
`[s2, s2]`, a killing suffix. -/
theorem not_badConfig_of_adjlive_append_block_kill1
    (A Tw : List Sym)
    (hTw : Tw = A ++ ([s1] ++ [s2, s2]))
    (hfoldA : (A.foldl dangerStep 0) = 3) :
    ¬ BadConfig Tw := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', -, -, hnokill⟩
  rw [hTw] at hw'
  have heq : A ++ ([s1] ++ [s2, s2]) = p' ++ (y' :: x' :: t') := hw'
  rcases (List.append_eq_append_iff.mp heq) with h | h
  · exfalso
    obtain ⟨bs, hp'eq, -⟩ := h
    obtain ⟨pre, z, post, hAeq, hz3⟩ := exists_split_fold_three A hfoldA
    have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
      halive' pre z (post ++ bs) (by
        rw [hp'eq, hAeq]
        simp [List.append_assoc])
    omega
  · obtain ⟨bs, hAeq, hBeq⟩ := h
    cases bs with
    | nil =>
      exfalso
      simp at hAeq
      obtain ⟨pre, z, post, hAeq2, hz3⟩ := exists_split_fold_three A hfoldA
      have hp'eq : p' = pre ++ z :: post := by rw [← hAeq, hAeq2]
      have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
        halive' pre z post hp'eq
      omega
    | cons c bs =>
      have hge : 2 ≤ ((c :: bs) ++ [s1]).length := by
        simp only [List.length_append, List.length_cons]
        omega
      have ht'kill : t' = (((c :: bs) ++ [s1]).drop 2) ++ [s2, s2] := by
        have h1 : ((c :: bs) ++ [s1]) ++ [s2, s2] = y' :: x' :: t' := by
          have hh := hBeq.symm
          rw [← List.append_assoc] at hh
          exact hh
        have h3 : t' = (((c :: bs) ++ [s1]) ++ [s2, s2]).drop 2 := by
          rw [h1]
          rfl
        rw [h3, List.drop_append_of_le_length hge]
      exact hnokill ⟨((c :: bs) ++ [s1]).drop 2, [s2, s2], killingTails.1,
        ht'kill⟩

/-- Fold-1 ending predecessor with adjusted end 1: from end state 1
the constant block `[s2,s1,s1,s2,s2]` folds 1,2,0,2,3 — the only
step to 3 is at the last block cell, which has no following cell, so
no death-shaped decomposition exists; adjusted prefixes miss 3.
Short inputs: `p=[]` is vacuous (`ae=0`), `p=[s1],y=s2` is closed
concretely, `p=[s2]` is vacuous by the fold-1 hypothesis. -/
theorem not_badConfig_tickWord_of_extend_fold1_ae1
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hae0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
    rw [hae]; decide
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae0
  have hblock5 : ∀ (bpre : List Sym) (y'' x'' : Sym) (t'' : List Sym),
      ([s2, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
      dangerStep (bpre.foldl dangerStep 1) y'' ≠ 3 := by
    intro bpre y'' x'' t'' hb
    have h2 := congrArg List.length hb
    simp only [List.length_append, List.length_cons] at h2
    cases bpre with
    | nil =>
      have hyy : y'' = s2 := by
        have h := hb
        simp at h
        exact h.1.symm
      rw [hyy]
      decide
    | cons c1 b1 =>
      cases b1 with
      | nil =>
        have hyy : y'' = s1 := by
          have h := hb
          simp at h
          exact h.2.1.symm
        rw [hyy]
        have hc1 : c1 = s2 := by
          have h := hb
          simp at h
          exact h.1.symm
        subst hc1
        decide
      | cons c2 b2 =>
        cases b2 with
        | nil =>
          have hyy : y'' = s1 := by
            have h := hb
            simp at h
            exact h.2.2.1.symm
          rw [hyy]
          have hc12 : c1 = s2 ∧ c2 = s1 := by
            have h := hb
            simp at h
            exact ⟨h.1.symm, h.2.1.symm⟩
          obtain ⟨rfl, rfl⟩ := hc12
          decide
        | cons c3 b3 =>
          cases b3 with
          | nil =>
            have hyy : y'' = s2 := by
              have h := hb
              simp at h
              exact h.2.2.2.1.symm
            rw [hyy]
            have hc123 : c1 = s2 ∧ c2 = s1 ∧ c3 = s1 := by
              have h := hb
              simp at h
              exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
            obtain ⟨rfl, rfl, rfl⟩ := hc123
            decide
          | cons c4 b4 => simp at h2; omega
  cases p with
  | nil =>
    have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
        ([] : List Sym)).2.2.1 = 0 := rfl
    rw [ef] at hae
    exact absurd hae (by decide)
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      have hc1 : c1 ≠ s0 := hz c1 (by simp)
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        cases y with
        | s0 => exact absurd hd (by decide)
        | s1 => exact absurd hd (by decide)
        | s2 =>
          have hTw : tickWord ([s1] ++ [s2]) = [s1] ++ [s1, s1, s1, s2, s2] := by
            decide
          have hmissA : ∀ pre post, ([s1] : List Sym) = pre ++ post →
              (pre.foldl dangerStep 0) ≠ 3 := by
            intro pre post hpre h3
            have hlen : pre.length ≤ 1 := by
              have h2 := congrArg List.length hpre
              simp only [List.length_append] at h2
              have hprelen : ([s1] : List Sym).length = 1 := rfl
              omega
            cases pre with
            | nil => simp at h3
            | cons c pre =>
              cases pre with
              | nil =>
                have hc1' : [c] = ([s1] : List Sym) := by
                  have e := hpre
                  simp at e
                  rw [e.1]
                rw [hc1'] at h3
                exact absurd h3 (by decide)
              | cons c2 pre =>
                simp only [List.length_cons] at hlen
                omega
          have hAe1 : (([s1] : List Sym).foldl dangerStep 0) = 1 := rfl
          have hblock : ∀ bpre y'' x'' t'',
              ([s1, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
              dangerStep (bpre.foldl dangerStep
                ((([s1] : List Sym).foldl dangerStep 0))) y'' ≠ 3 := by
            intro bpre y'' x'' t'' hb
            rw [hAe1]
            have h2 := congrArg List.length hb
            simp only [List.length_append, List.length_cons] at h2
            cases bpre with
            | nil =>
              have hyy : y'' = s1 := by
                have h := hb
                simp at h
                exact h.1.symm
              rw [hyy]
              decide
            | cons d1 b1 =>
              cases b1 with
              | nil =>
                have hyy : y'' = s1 := by
                  have h := hb
                  simp at h
                  exact h.2.1.symm
                rw [hyy]
                have hd1 : d1 = s1 := by
                  have h := hb
                  simp at h
                  exact h.1.symm
                subst hd1
                decide
              | cons d2 b2 =>
                cases b2 with
                | nil =>
                  have hyy : y'' = s1 := by
                    have h := hb
                    simp at h
                    exact h.2.2.1.symm
                  rw [hyy]
                  have hd12 : d1 = s1 ∧ d2 = s1 := by
                    have h := hb
                    simp at h
                    exact ⟨h.1.symm, h.2.1.symm⟩
                  obtain ⟨rfl, rfl⟩ := hd12
                  decide
                | cons d3 b3 =>
                  cases b3 with
                  | nil =>
                    have hyy : y'' = s2 := by
                      have h := hb
                      simp at h
                      exact h.2.2.2.1.symm
                    rw [hyy]
                    have hd123 : d1 = s1 ∧ d2 = s1 ∧ d3 = s1 := by
                      have h := hb
                      simp at h
                      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
                    obtain ⟨rfl, rfl, rfl⟩ := hd123
                    decide
                  | cons d4 b4 => simp at h2; omega
          exact not_badConfig_of_adjlive_append_block [s1] [s1, s1, s1, s2, s2]
            (tickWord ([s1] ++ [s2])) hTw hmissA hblock
      | s2 =>
        cases y with
        | s0 => exact absurd hd (by decide)
        | s1 => exact absurd hd (by decide)
        | s2 => exact absurd hd (by decide)
    | cons c2 p2 =>
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
            flipSym (scanMid 0 c1) ::
              flipSym (scanMid (dangerStep 0 c1) c2) ::
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c1 :: c2 :: p2) ++ [y]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
            [s2, s1, s1, s2, s2] := by
        have hshape : visitWord ((c1 :: c2 :: p2) ++ [y]) =
            o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2]) := by
          rw [visitWord_append_single_fold1 (c1 :: c2 :: p2) y hp hd, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2) = s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
              flipSym (scanMid 0 c1) ::
                flipSym (scanMid (dangerStep 0 c1) c2) ::
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        rfl
      have hAe : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
          (c1 :: c2 :: p2)).foldl dangerStep 0) =
          (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2)).2.2.1 := by
        rw [jRun_a2]
      have hblock : ∀ bpre y'' x'' t'',
          ([s2, s1, s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
          dangerStep (bpre.foldl dangerStep
            ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).foldl dangerStep 0)) y'' ≠ 3 := by
        intro bpre y'' x'' t'' hb
        rw [hAe, hae]
        exact hblock5 bpre y'' x'' t'' hb
      exact not_badConfig_of_adjlive_append_block
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2))
        [s2, s1, s1, s2, s2] (tickWord ((c1 :: c2 :: p2) ++ [y]))
        hTw hmissAdj hblock

/-- Fold-1 ending predecessor with adjusted end 3: the adjusted
fold over `adjlive` already ends at 3, and the constant block ends
`[s2,s1,s1] ++ [s2,s2]` with `|[s2,s1,s1]| ≥ 2`, so the killing-suffix
block closer applies (the would-be bad prefix either reaches the
hitting cell inside `adjlive`, or its tail carries the killing
`[s2,s2]`).  Short prefixes are vacuous: `a2([])=0`, `a2([c])=1`. -/
theorem not_badConfig_tickWord_of_extend_fold1_ae3
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  cases p with
  | nil =>
    have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
        ([] : List Sym)).2.2.1 = 0 := rfl
    rw [ef] at hae
    exact absurd hae (by decide)
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      have hc1 : c1 ≠ s0 := hz c1 (by simp)
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s1]).2.2.1 = 1 := rfl
        rw [ef] at hae
        exact absurd hae (by decide)
      | s2 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s2]).2.2.1 = 1 := rfl
        rw [ef] at hae
        exact absurd hae (by decide)
    | cons c2 p2 =>
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
            flipSym (scanMid 0 c1) ::
              flipSym (scanMid (dangerStep 0 c1) c2) ::
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c1 :: c2 :: p2) ++ [y]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
            [s2, s1, s1, s2, s2] := by
        have hshape : visitWord ((c1 :: c2 :: p2) ++ [y]) =
            o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2]) := by
          rw [visitWord_append_single_fold1 (c1 :: c2 :: p2) y hp hd, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2) = s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
              flipSym (scanMid 0 c1) ::
                flipSym (scanMid (dangerStep 0 c1) c2) ::
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        rfl
      have hfoldA :
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2)).foldl dangerStep 0) = 3 := by
        have h := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2)
        rw [hae] at h
        exact h.symm
      exact not_badConfig_of_adjlive_append_block_kill
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2))
        [s2, s1, s1] (tickWord ((c1 :: c2 :: p2) ++ [y]))
        hTw hfoldA (by decide)

/-- Adjusted live outputs have the same length as the input. -/
theorem jAdjLive_length (s : JState) (w : List Sym) :
    (jAdjLive s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons y t ih => simp [jAdjLive, ih]

/-- Adjusted live outputs append over a split input. -/
theorem jAdjLive_append (s : JState) (u v : List Sym) :
    jAdjLive s (u ++ v) = jAdjLive s u ++ jAdjLive (jRun s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons y t ih =>
    have h : jAdjLive s ((y :: t) ++ v) =
        jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) ::
          jAdjLive (jStep s y) (t ++ v) := rfl
    rw [h, ih]
    rfl

/-- Adjusted level-2 outputs append over a split input. -/
theorem jAdjOut_append (s : JState) (u v : List Sym) :
    jAdjOut s (u ++ v) = jAdjOut s u ++ jAdjOut (jRun s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons y t ih =>
    have h : jAdjOut s ((y :: t) ++ v) =
        jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.2.2.1
          (jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y))))) ::
          jAdjOut (jStep s y) (t ++ v) := rfl
    rw [h, ih]
    rfl

/-- Adjusted live outputs of a zero-free word are zero-free. -/
theorem hz_jAdjLive (s : JState) (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0) :
    ∀ z ∈ jAdjLive s w, z ≠ s0 := by
  induction w generalizing s with
  | nil => simp [jAdjLive]
  | cons y t ih =>
    have hy : y ≠ s0 := hz y (by simp)
    have ht : ∀ z ∈ t, z ≠ s0 :=
      fun z hzmem => hz z (List.mem_cons_of_mem y hzmem)
    have ho : flipSym (scanMid s.1 y) ≠ s0 := flip_scanMid_ne_s0 s.1 y hy
    have hhead : jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) ≠ s0 := by
      rcases (by omega : s.2.2.2.2.2.1 = 0 ∨ s.2.2.2.2.2.1 = 1 ∨
        2 ≤ s.2.2.2.2.2.1) with h0 | h1 | h2
      · rw [h0]
        show s1 ≠ s0
        simp
      · rw [h1]
        show flipSym (flipSym (scanMid s.1 y)) ≠ s0
        cases hc : flipSym (scanMid s.1 y) with
        | s0 => exact absurd hc ho
        | s1 => simp [flipSym]
        | s2 => simp [flipSym]
      · obtain ⟨k, hk⟩ : ∃ k, s.2.2.2.2.2.1 = k + 2 := ⟨s.2.2.2.2.2.1 - 2, by omega⟩
        rw [hk]
        exact ho
    intro z hzmem
    have hcons : jAdjLive s (y :: t) =
        jEmit s.2.2.2.2.2.1 (flipSym (scanMid s.1 y)) ::
          jAdjLive (jStep s y) t := rfl
    rw [hcons] at hzmem
    rcases List.mem_cons.mp hzmem with rfl | hmem
    · exact hhead
    · exact ih (jStep s y) ht z hmem

set_option maxRecDepth 8192 in
/-- Filter F on reachable states: `a = 2`, `a2 = 3`, `ph = 2` with no
level-2 hit forces the level-2 adjusted endpoint `e ≠ 0`. -/
theorem jGood_e_ne_zero_of_a2eq3 : jGoodList.all (fun s =>
    !(s.1 == 2 && s.2.2.1 == 3 && s.2.2.2.2.2.1 == 2 &&
      !(s.2.2.2.2.2.2.1)) ||
      !(s.2.2.2.2.1 == 0)) = true := rfl

theorem jE_ne_zero_of_a2eq3 (s : JState) (hs : s ∈ jGoodList)
    (ha : s.1 = 2) (ha2 : s.2.2.1 = 3) (hph : s.2.2.2.2.2.1 = 2)
    (hhit : s.2.2.2.2.2.2.1 = false) :
    s.2.2.2.2.1 ≠ 0 := by
  have hall := List.all_eq_true.mp jGood_e_ne_zero_of_a2eq3 s hs
  rw [ha, ha2, hph, hhit] at hall
  simp only [Bool.and_true, Bool.not_false, beq_self_eq_true] at hall
  by_cases h0 : s.2.2.2.2.1 = 0
  · rw [h0] at hall
    simp at hall
  · exact h0

/-- Every nonempty word is an append of a word and a singleton. -/
theorem exists_append_singleton (l : List Sym) (h : l ≠ []) :
    ∃ u z, l = u ++ [z] := by
  induction l with
  | nil => exact absurd rfl h
  | cons y t ih =>
    cases t with
    | nil => exact ⟨[], y, rfl⟩
    | cons z t' =>
      obtain ⟨u, w, huw⟩ := ih (by simp)
      exact ⟨y :: u, w, by simp [huw]⟩

set_option maxRecDepth 8192 in
/-- Filter F on reachable states: `a2 = 2`, `e = 1`, no level-2 hit,
`ph = 2` — a final cell stepping the base fold to 2 never emits
`s2`. -/
theorem jGood_emit_ne_s2_of_a2eq2_e1 : jGoodList.all (fun s =>
    !(s.2.2.1 == 2 && s.2.2.2.2.1 == 1 && !(s.2.2.2.2.2.2.1) &&
      s.2.2.2.2.2.1 == 2) ||
      ((!(dangerStep s.1 s1 == 2) || !(flipSym (scanMid s.1 s1) == s2)) &&
       (!(dangerStep s.1 s2 == 2) || !(flipSym (scanMid s.1 s2) == s2)))) =
    true := rfl

theorem jEmit_ne_s2_of_a2eq2_e1 (s : JState) (hs : s ∈ jGoodList)
    (ha2 : s.2.2.1 = 2) (he : s.2.2.2.2.1 = 1)
    (hhit : s.2.2.2.2.2.2.1 = false) (hph : s.2.2.2.2.2.1 = 2)
    (c : Sym) (hc0 : c ≠ s0)
    (hds : dangerStep s.1 c = 2) :
    flipSym (scanMid s.1 c) ≠ s2 := by
  have hall := List.all_eq_true.mp jGood_emit_ne_s2_of_a2eq2_e1 s hs
  rw [ha2, he, hhit, hph] at hall
  simp only [beq_self_eq_true, Bool.and_true, Bool.not_false, Bool.true_and,
    Bool.false_or, Bool.not_true] at hall
  cases c with
  | s0 => exact absurd rfl hc0
  | s1 =>
    have h1' : (!(dangerStep s.1 s1 == 2) || !(flipSym (scanMid s.1 s1) == s2)) = true := by
      have := hall
      simp only [Bool.and_eq_true] at this
      exact this.1
    rw [hds] at h1'
    simp at h1'
    exact h1'
  | s2 =>
    have h2' : (!(dangerStep s.1 s2 == 2) || !(flipSym (scanMid s.1 s2) == s2)) = true := by
      have := hall
      simp only [Bool.and_eq_true] at this
      exact this.2
    rw [hds] at h2'
    simp at h2'
    exact h2'

/-- Fold-0 ending predecessor with adjusted end 3: the adjusted fold
over `adjlive` ends at 3.  A bad witness prefix either reaches past
`adjlive` (hitting cell contradicts aliveness), is `adjlive` itself
(`bs = []`: the region fold forces `e = 0` while miss forces no hit,
contradicting filter F), leaves one cell of `adjlive` (`bs = [c]`:
region fold from any state misses 2), or leaves ≥2 cells (the bad
tail ends in the killing block `[s2,s2]`). -/
theorem not_badConfig_tickWord_of_extend_fold0_ae3
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by decide) hp
  have hfold2 : p.foldl dangerStep 0 = 2 ∧ y = s1 := by
    have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · refine ⟨h, ?_⟩
      cases y with
      | s0 => exact absurd rfl hy
      | s1 => rfl
      | s2 =>
        have e : dangerStep 2 s2 = 3 := rfl
        rw [h, e] at hd
        exact absurd hd (by decide)
  obtain ⟨hfold2eq, hy1⟩ := hfold2
  subst hy1
  cases p with
  | nil =>
    have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
        ([] : List Sym)).2.2.1 = 0 := rfl
    rw [ef] at hae
    exact absurd hae (by decide)
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      have hc1 : c1 ≠ s0 := hz c1 (by simp)
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s1]).2.2.1 = 1 := rfl
        rw [ef] at hae
        exact absurd hae (by decide)
      | s2 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s2]).2.2.1 = 1 := rfl
        rw [ef] at hae
        exact absurd hae (by decide)
    | cons c2 p2 =>
      -- main shape: |p| ≥ 2
      have hAdef : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) := rfl
      have hfoldA : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
          (c1 :: c2 :: p2)).foldl dangerStep 0) = 3 := by
        have h := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2)
        rw [hae] at h
        exact h.symm
      have hzA : ∀ z ∈ jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2), z ≠ s0 := hz_jAdjLive _ _ hz
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
            flipSym (scanMid 0 c1) ::
              flipSym (scanMid (dangerStep 0 c1) c2) ::
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c1 :: c2 :: p2) ++ [s1]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++ [s2, s2] := by
        have hd' : dangerStep ((c1 :: c2 :: p2).foldl dangerStep 0) s1 = 0 := hd
        have hshape : visitWord ((c1 :: c2 :: p2) ++ [s1]) =
            o1 :: o2 :: (O' ++ [s2, s2]) := by
          have h0 := visitWord_append_single_fold0 (c1 :: c2 :: p2) s1 hp hd'
          rw [hfold2eq] at h0
          have e : flipSym (scanLast 2 s1) = s2 := rfl
          rw [e] at h0
          rw [h0, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) =
            s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
              flipSym (scanMid 0 c1) ::
                flipSym (scanMid (dangerStep 0 c1) c2) ::
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        show cStep (o1 :: o2 :: (O' ++ [s2, s2])) = _
        show s1 :: flipSym o2 :: (O' ++ [s2, s2]) = _
        simp [List.append_assoc]
      rintro ⟨p', y', x', t', o1', o2', O'', hw', halive', hd', hO', hmiss',
        hreg', hnokill⟩
      rw [hTw] at hw'
      have heq : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
          [s2, s2] = p' ++ (y' :: x' :: t') := hw'
      rcases (List.append_eq_append_iff.mp heq) with h | h
      · -- past A: hitting cell inside A contradicts aliveness of p'
        exfalso
        obtain ⟨bs, hp'eq, -⟩ := h
        obtain ⟨pre, z, post, hAeq, hz3⟩ := exists_split_fold_three _ hfoldA
        have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
          halive' pre z (post ++ bs) (by
            rw [hp'eq, hAeq]
            simp [List.append_assoc])
        omega
      · obtain ⟨bs, hAeq, hBeq⟩ := h
        have hzTw : ∀ z ∈ jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2) ++ [s2, s2], z ≠ s0 := by
          intro z hzmem
          rcases List.mem_append.mp hzmem with hzA' | hzB
          · exact hzA z hzA'
          · simp at hzB
            rcases hzB with rfl | rfl <;> simp
        cases bs with
        | nil =>
          -- p' = A, y' = x' = s2, t' = []
          exfalso
          simp only [List.append_nil] at hAeq
          subst hAeq
          have hyx : y' = s2 ∧ x' = s2 ∧ t' = [] := by
            have hh := hBeq.symm
            simp at hh
            exact ⟨hh.1.symm, hh.2.1.symm, hh.2.2⟩
          obtain ⟨rfl, rfl, rfl⟩ := hyx
          -- identification: adjout i = s1 :: flipSym o2' :: O''
          have hover : (scanMids 0 (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2))).map flipSym = o1' :: o2' :: O'' := hO'
          have hadjA : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) =
              s1 :: flipSym o2 :: O' := by
            rw [jAdjLive_init]
            have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
                flipSym (scanMid 0 c1) ::
                  flipSym (scanMid (dangerStep 0 c1) c2) ::
                  (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                    flipSym := rfl
            have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
              have e := congrArg List.tail hO
              rw [hO2] at e
              simp at e
              exact e.1.symm
            have hoO : O' =
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
              have e := congrArg List.tail (congrArg List.tail hO)
              rw [hO2] at e
              simp at e
              exact e.symm
            rw [ho2, hoO]
          -- outputs over A: (scanMids 0 A).map flip = o1'::o2'::O''
          have hscanA : (scanMids 0 (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2))).map flipSym =
              flipSym (scanMid 0 s1) ::
                flipSym (scanMid (dangerStep 0 s1) (flipSym o2)) ::
                (scanMids (dangerStep (dangerStep 0 s1) (flipSym o2)) O').map
                  flipSym := by
            rw [hadjA]
            rfl
          rw [hscanA] at hover
          simp only [List.cons.injEq] at hover
          obtain ⟨-, ho2', hoO'⟩ := hover
          -- adjout i = s1 :: flipSym o2' :: O''
          have hadjout : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2) = s1 :: flipSym o2' :: O'' := by
            have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
                flipSym (scanMid 0 c1) ::
                  flipSym (scanMid (dangerStep 0 c1) c2) ::
                  (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                    flipSym := rfl
            have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
              have e := congrArg List.tail hO
              rw [hO2] at e
              simp at e
              exact e.1.symm
            have hoO : O' =
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
              have e := congrArg List.tail (congrArg List.tail hO)
              rw [hO2] at e
              simp at e
              exact e.symm
            have htail : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2) =
                s1 :: flipSym (flipSym (scanMid (dangerStep 0 s1)
                    (flipSym (flipSym (scanMid (dangerStep 0 c1) c2))))) ::
                  (scanMids (dangerStep (dangerStep 0 s1)
                    (flipSym (flipSym (scanMid (dangerStep 0 c1) c2))))
                    ((scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                      flipSym)).map flipSym := by
              rw [jAdjOut_init]
            have h2o2 : flipSym o2' =
                flipSym (flipSym (scanMid (dangerStep 0 s1)
                  (flipSym (flipSym (scanMid (dangerStep 0 c1) c2))))) := by
              have e := congrArg List.tail hO'
              rw [hscanA] at e
              simp at e
              obtain ⟨h1, -⟩ := e
              rw [← h1]
              rw [ho2]
            have h2O : O'' =
                (scanMids (dangerStep (dangerStep 0 s1)
                    (flipSym (flipSym (scanMid (dangerStep 0 c1) c2))))
                  ((scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                    flipSym)).map flipSym := by
              have e := congrArg List.tail (congrArg List.tail hO')
              rw [hscanA] at e
              simp at e
              have e2 : (scanMids (dangerStep (dangerStep 0 s1) (flipSym o2)) O').map
                  flipSym = O'' := e
              rw [ho2, hoO] at e2
              exact e2.symm
            rw [htail, ← h2o2, ← h2O]
          -- e i = fold O'' from da''; reg forces it to 0
          have he : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).2.2.2.2.1 =
              (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) := by
            have h := jRun_e (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2)
            rw [hadjout] at h
            simp only [List.foldl_cons] at h
            have e1 : dangerStep 0 s1 = 1 := rfl
            rw [e1] at h
            exact h
          have ho2'ne : o2' ≠ s0 := by
            have hz1 : flipSym o2 ≠ s0 := hzA _ (by
              rw [hadjA]
              simp)
            have hz2 : flipSym (scanMid (dangerStep 0 s1) (flipSym o2)) ≠ s0 :=
              flip_scanMid_ne_s0 _ _ hz1
            intro hcontra
            rw [ho2'] at hz2
            rw [hcontra] at hz2
            exact hz2 rfl
          have hda'' : dangerStep 1 (flipSym o2') ≤ 2 := by
            cases o2' with
            | s0 =>
              exfalso
              exact ho2'ne rfl
            | s1 => decide
            | s2 => decide
          have hg_le : (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) ≤ 3 :=
            dangerFold_le_three_from2 O'' _ (by omega)
          have hscanLast : flipSym (scanLast
              ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2)).foldl dangerStep 0) s2) = s1 := by
            rw [hfoldA]
            rfl
          rw [hscanLast] at hreg'
          rw [List.append_nil, List.foldl_append] at hreg'
          simp only [List.foldl_cons, List.foldl_nil] at hreg'
          have hg0 : (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) = 0 := by
            have hdisj : (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) = 0 ∨
                (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) = 1 ∨
                (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) = 2 ∨
                (O''.foldl dangerStep (dangerStep 1 (flipSym o2'))) = 3 := by omega
            rcases hdisj with h0 | h1 | h2 | h3
            · exact h0
            · rw [h1] at hreg'; exact absurd hreg' (by decide)
            · rw [h2] at hreg'; exact absurd hreg' (by decide)
            · exact absurd (hmiss' O'' [] (by simp) h3) (by decide)
          have hnohit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).2.2.2.2.2.2.1 = false := by
            cases hcc : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2)).2.2.2.2.2.2.1 with
            | false => rfl
            | true =>
              exfalso
              have hhit' : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                  (c1 :: c2 :: p2)).2.2.2.2.2.2.1 = true := hcc
              have hex := jRun_hit_prefix (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2) hhit'
              rcases hex with h0 | hex'
              · simp at h0
              · obtain ⟨pre, post, hsplit, hfold3⟩ := hex'
                rw [hadjout] at hsplit
                cases pre with
                | nil => simp at hfold3
                | cons c1' pre1 =>
                  cases pre1 with
                  | nil =>
                    simp only [List.cons_append, List.nil_append,
                      List.cons.injEq] at hsplit
                    obtain ⟨rfl, -⟩ := hsplit
                    simp [dangerStep] at hfold3
                  | cons c2' pre2 =>
                    cases pre2 with
                    | nil =>
                      simp only [List.cons_append, List.nil_append,
                        List.cons.injEq] at hsplit
                      obtain ⟨rfl, rfl, -⟩ := hsplit
                      simp only [List.foldl_cons, List.foldl_nil] at hfold3
                      have e1 : dangerStep 0 s1 = 1 := rfl
                      rw [e1] at hfold3
                      cases o2' with
                      | s0 => exact absurd rfl ho2'ne
                      | s1 => exact absurd hfold3 (by decide)
                      | s2 => exact absurd hfold3 (by decide)
                    | cons c3' pre3 =>
                      simp only [List.cons_append, List.cons.injEq] at hsplit
                      obtain ⟨rfl, rfl, hsplit'⟩ := hsplit
                      have hsplit'' : O'' = (c3' :: pre3) ++ post := by
                        rw [hsplit']
                        simp [List.append_assoc]
                      have hmiss := hmiss' (c3' :: pre3) post hsplit''
                      simp only [List.foldl_cons, List.foldl_cons] at hfold3
                      have e1 : dangerStep 0 s1 = 1 := rfl
                      rw [e1] at hfold3
                      exact hmiss hfold3
          have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2) ∈ jGoodList :=
            jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init _ hz hp
          have ha1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).1 = 2 := by
            rw [jRun_fst]
            exact hfold2eq
          have hph : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).2.2.2.2.2.1 = 2 := by
            rw [jRun_ph_init]
            simp
          have hne0 := jE_ne_zero_of_a2eq3 _ hmem ha1 hae hph hnohit
          rw [he, hg0] at hne0
          exact hne0 rfl
        | cons c bs1 =>
          cases bs1 with
          | nil =>
            -- bs = [c]: write p = u ++ [w] with |u| ≥ 2 (else the bad
            -- prefix is too short for its outputs); then p' = adjlive u,
            -- the region fold forces e(u) = 1 with no hit, and the last
            -- cell emits s2 stepping base-fold to 2 — filter F_ae3.
            exfalso
            have hyx : y' = c ∧ x' = s2 ∧ t' = [s2] := by
              have hh := hBeq.symm
              simp at hh
              exact ⟨hh.1.symm, hh.2.1.symm, hh.2.2.symm⟩
            obtain ⟨rfl, rfl, rfl⟩ := hyx
            have hzTw' : ∀ z ∈ p' ++ y' :: s2 :: [s2], z ≠ s0 := by
              intro z hzmem
              have heq2 : p' ++ y' :: s2 :: [s2] =
                  jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                    (c1 :: c2 :: p2) ++ [s2, s2] := by
                rw [← heq]
              rw [heq2] at hzmem
              exact hzTw z hzmem
            have hfold2p' : (p'.foldl dangerStep 0) = 2 ∧ y' = s2 :=
              death_eq_two_s2 p' y' s2 [s2] hzTw' halive' hd'
            obtain ⟨hf2, hcs2⟩ := hfold2p'
            -- decompose p = u ++ [w]
            have hpne : (c1 :: c2 :: p2) ≠ [] := by simp
            obtain ⟨u, w, hu⟩ : ∃ u z, (c1 :: c2 :: p2) = u ++ [z] := by
              have h := exists_append_singleton (c1 :: c2 :: p2) hpne
              exact h
            have hulen : 2 ≤ u.length := by
              have h2 := congrArg List.length hu
              simp only [List.length_append, List.length_cons] at h2
              have hlen2 : p'.length = (c1 :: c2 :: p2).length - 1 := by
                have hAdjLen : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                    (c1 :: c2 :: p2)).length = (c1 :: c2 :: p2).length :=
                  jAdjLive_length _ _
                have h3 : (c1 :: c2 :: p2).length = p'.length + 1 := by
                  rw [← hAdjLen, hAeq]
                  simp
                omega
              have hOlen : ((scanMids 0 p').map flipSym).length =
                  O''.length + 2 := by simp only [hO', List.length_cons]
              have hscanlen : ((scanMids 0 p').map flipSym).length = p'.length := by
                rw [List.length_map, scanMids_length]
              have hlenexp : (c1 :: c2 :: p2).length = p2.length + 2 := rfl
              have hrel : (c1 :: c2 :: p2).length = u.length + 1 := by
                have hh := congrArg List.length hu
                simp only [List.length_append, List.length_cons] at hh
                omega
              omega
            -- p' = adjlive u and c = emission of w from state after u
            have hadj_split : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2) =
                jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) u ++
                  [jEmit (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).2.2.2.2.2.1
                    (flipSym (scanMid (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).1 w))] := by
              rw [hu, jAdjLive_append]
              rfl
            have hp'eq : p' = jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) u ∧
                y' = jEmit (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).2.2.2.2.2.1
                  (flipSym (scanMid (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).1 w)) := by
              have h1 : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) u ++
                  [jEmit (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).2.2.2.2.2.1
                    (flipSym (scanMid (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).1 w))] =
                  p' ++ [y'] := by
                rw [← hadj_split]
                exact hAeq
              have hlen_eq :
                  (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) u).length = p'.length := by
                have h3 := congrArg List.length h1
                simp only [List.length_append, List.length_cons] at h3
                have h4 : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) u).length =
                    u.length := jAdjLive_length _ _
                have h5 : (c1 :: c2 :: p2).length = u.length + 1 := by
                  have h6 := congrArg List.length hu
                  simp only [List.length_append, List.length_cons] at h6
                  omega
                have h7 : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                    (c1 :: c2 :: p2)).length = p'.length + 1 := by
                  have h8 := congrArg List.length hAeq
                  simp only [List.length_append, List.length_cons] at h8
                  omega
                have h9len : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                    (c1 :: c2 :: p2)).length = (c1 :: c2 :: p2).length :=
                  jAdjLive_length _ _
                omega
              obtain ⟨h8, h9⟩ := List.append_inj h1 hlen_eq
              have h9' : jEmit (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).2.2.2.2.2.1
                  (flipSym (scanMid (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) u).1 w)) =
                  y' := by
                have hh := congrArg List.head? h9
                simp at hh
                exact hh
              exact ⟨h8.symm, h9'.symm⟩
            obtain ⟨hp'eqA, hceq⟩ := hp'eq
            -- u in cons-cons form for the init-shape lemmas
            obtain ⟨d1, d2, u2, huform⟩ : ∃ d1 d2 u2, u = d1 :: d2 :: u2 := by
              cases u with
              | nil => simp at hulen
              | cons d1 u' =>
                cases u' with
                | nil =>
                  simp at hulen
                | cons d2 u2 => exact ⟨d1, d2, u2, rfl⟩
            subst huform
            -- region fold: g2 = 1
            have hg_le : ((O'').foldl dangerStep
                (dangerStep 1 (flipSym o2'))) ≤ 3 :=
              dangerFold_le_three_from2 O'' _ (by
                cases o2' with
                | s0 => decide
                | s1 => decide
                | s2 => decide)
            have hscanLast : flipSym (scanLast 2 y') = s1 := by
              rw [hcs2]
              rfl
            rw [hf2, hscanLast] at hreg'
            rw [List.foldl_append, List.foldl_append] at hreg'
            simp only [List.foldl_cons, List.foldl_nil] at hreg'
            have hg1 : ((O'').foldl dangerStep
                (dangerStep 1 (flipSym o2'))) = 1 := by
              have hdisj : ((O'').foldl dangerStep
                  (dangerStep 1 (flipSym o2'))) = 0 ∨
                  ((O'').foldl dangerStep
                  (dangerStep 1 (flipSym o2'))) = 1 ∨
                  ((O'').foldl dangerStep
                  (dangerStep 1 (flipSym o2'))) = 2 ∨
                  ((O'').foldl dangerStep
                  (dangerStep 1 (flipSym o2'))) = 3 := by omega
              rcases hdisj with h0 | h1 | h2 | h3
              · rw [h0] at hreg'; exact absurd hreg' (by decide)
              · exact h1
              · rw [h2] at hreg'; exact absurd hreg' (by decide)
              · rw [h3] at hreg'; exact absurd hreg' (by decide)
            -- identification: adjout u = s1 :: flipSym o2' :: O''
            have hpow : (scanMids 0 (d1 :: d2 :: u2)).map flipSym =
                flipSym (scanMid 0 d1) ::
                  flipSym (scanMid (dangerStep 0 d1) d2) ::
                  (scanMids (dangerStep (dangerStep 0 d1) d2) u2).map
                    flipSym := rfl
            obtain ⟨ou1, ou2, Ou, hOu⟩ : ∃ o1 o2 O',
                (scanMids 0 (d1 :: d2 :: u2)).map flipSym = o1 :: o2 :: O' :=
              ⟨_, _, _, hpow⟩
            have hadju : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2) =
                s1 :: flipSym ou2 :: Ou := by
              rw [jAdjLive_init]
              have ho2 : ou2 = flipSym (scanMid (dangerStep 0 d1) d2) := by
                have e := congrArg List.tail hOu
                rw [hpow] at e
                simp at e
                exact e.1.symm
              have hoO : Ou =
                  (scanMids (dangerStep (dangerStep 0 d1) d2) u2).map flipSym := by
                have e := congrArg List.tail (congrArg List.tail hOu)
                rw [hpow] at e
                simp at e
                exact e.symm
              rw [ho2, hoO]
            have hover : (scanMids 0 (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2))).map flipSym = o1' :: o2' :: O'' := by
              rw [← hp'eqA]
              exact hO'
            have hscanA : (scanMids 0 (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2))).map flipSym =
                flipSym (scanMid 0 s1) ::
                  flipSym (scanMid (dangerStep 0 s1) (flipSym ou2)) ::
                  (scanMids (dangerStep (dangerStep 0 s1) (flipSym ou2)) Ou).map
                    flipSym := by
              rw [hadju]
              rfl
            have hadjoutu : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2) = s1 :: flipSym o2' :: O'' := by
              have ho2 : ou2 = flipSym (scanMid (dangerStep 0 d1) d2) := by
                have e := congrArg List.tail hOu
                rw [hpow] at e
                simp at e
                exact e.1.symm
              have hoO : Ou =
                  (scanMids (dangerStep (dangerStep 0 d1) d2) u2).map flipSym := by
                have e := congrArg List.tail (congrArg List.tail hOu)
                rw [hpow] at e
                simp at e
                exact e.symm
              have htail2 : jAdjOut (0, 0, 0, 0, 0, 0, false, 0, 0)
                  (d1 :: d2 :: u2) =
                  s1 :: flipSym (flipSym (scanMid (dangerStep 0 s1)
                      (flipSym (flipSym (scanMid (dangerStep 0 d1) d2))))) ::
                    (scanMids (dangerStep (dangerStep 0 s1)
                        (flipSym (flipSym (scanMid (dangerStep 0 d1) d2))))
                      ((scanMids (dangerStep (dangerStep 0 d1) d2) u2).map
                        flipSym)).map flipSym := by
                rw [jAdjOut_init]
              have h2o2u : flipSym o2' =
                  flipSym (flipSym (scanMid (dangerStep 0 s1)
                    (flipSym (flipSym (scanMid (dangerStep 0 d1) d2))))) := by
                have e := congrArg List.tail hover
                rw [hscanA] at e
                simp at e
                obtain ⟨h1, -⟩ := e
                rw [← h1, ho2]
              have h2Ou : O'' =
                  (scanMids (dangerStep (dangerStep 0 s1)
                      (flipSym (flipSym (scanMid (dangerStep 0 d1) d2))))
                    ((scanMids (dangerStep (dangerStep 0 d1) d2) u2).map
                      flipSym)).map flipSym := by
                have e := congrArg List.tail (congrArg List.tail hover)
                rw [hscanA] at e
                simp at e
                have e2 : (scanMids (dangerStep (dangerStep 0 s1)
                    (flipSym ou2)) Ou).map flipSym = O'' := e
                rw [ho2, hoO] at e2
                exact e2.symm
              rw [htail2, ← h2o2u, ← h2Ou]
            -- e u = g2 = 1
            have heu : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2)).2.2.2.2.1 = 1 := by
              have h := jRun_e (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2)
              rw [hadjoutu] at h
              simp only [List.foldl_cons] at h
              have e1 : dangerStep 0 s1 = 1 := rfl
              rw [e1] at h
              rw [h, hg1]
            -- no hit over u
            have hnohitu : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2)).2.2.2.2.2.2.1 = false := by
              cases hcc : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                  (d1 :: d2 :: u2)).2.2.2.2.2.2.1 with
              | false => rfl
              | true =>
                exfalso
                have hex := jRun_hit_prefix (0, 0, 0, 0, 0, 0, false, 0, 0)
                  (d1 :: d2 :: u2) hcc
                rcases hex with h0 | hex'
                · simp at h0
                · obtain ⟨pre, post, hsplit, hfold3⟩ := hex'
                  rw [hadjoutu] at hsplit
                  cases pre with
                  | nil => simp at hfold3
                  | cons c1' pre1 =>
                    cases pre1 with
                    | nil =>
                      simp only [List.cons_append, List.nil_append,
                        List.cons.injEq] at hsplit
                      obtain ⟨rfl, -⟩ := hsplit
                      simp [dangerStep] at hfold3
                    | cons c2' pre2 =>
                      cases pre2 with
                      | nil =>
                        simp only [List.cons_append, List.nil_append,
                          List.cons.injEq] at hsplit
                        obtain ⟨rfl, rfl, -⟩ := hsplit
                        simp only [List.foldl_cons, List.foldl_nil] at hfold3
                        have e1 : dangerStep 0 s1 = 1 := rfl
                        rw [e1] at hfold3
                        have ho2'ne : o2' ≠ s0 := by
                          have hzadj : ∀ z ∈ jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                              (d1 :: d2 :: u2), z ≠ s0 :=
                            hz_jAdjLive _ _ (fun z hzmem => hz z (by
                              have hmem : z ∈ (c1 :: c2 :: p2) := by
                                have hpi : (c1 :: c2 :: p2) =
                                    (d1 :: d2 :: u2) ++ [w] := hu
                                rw [hpi]
                                exact List.mem_append_left _ hzmem
                              exact hmem))
                          have hz1 : flipSym ou2 ≠ s0 :=
                            hzadj _ (by rw [hadju]; simp)
                          have hz2 : flipSym (scanMid (dangerStep 0 s1)
                              (flipSym ou2)) ≠ s0 :=
                            flip_scanMid_ne_s0 _ _ hz1
                          have ho2'' : o2' =
                              flipSym (scanMid (dangerStep 0 s1) (flipSym ou2)) := by
                            have e := congrArg List.tail hover
                            rw [hscanA] at e
                            simp at e
                            obtain ⟨h1, -⟩ := e
                            exact h1.symm
                          intro hcontra
                          rw [← ho2'', hcontra] at hz2
                          exact hz2 rfl
                        cases o2' with
                        | s0 => exact absurd rfl ho2'ne
                        | s1 => exact absurd hfold3 (by decide)
                        | s2 => exact absurd hfold3 (by decide)
                      | cons c3' pre3 =>
                        simp only [List.cons_append, List.cons.injEq] at hsplit
                        obtain ⟨rfl, rfl, hsplit'⟩ := hsplit
                        have hsplit'' : O'' = (c3' :: pre3) ++ post := by
                          rw [hsplit']
                          simp [List.append_assoc]
                        have hmiss := hmiss' (c3' :: pre3) post hsplit''
                        simp only [List.foldl_cons, List.foldl_cons] at hfold3
                        have e1 : dangerStep 0 s1 = 1 := rfl
                        rw [e1] at hfold3
                        exact hmiss hfold3
            -- filter F_ae3 closes
            have hmemu : jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2) ∈ jGoodList :=
              jRun_mem (0, 0, 0, 0, 0, 0, false, 0, 0) jGood_init _
                (fun z hzmem => hz z (by
                  have hmem : z ∈ (c1 :: c2 :: p2) := by
                    rw [hu]
                    exact List.mem_append_left _ hzmem
                  exact hmem)) (by
                have haliveu : AliveFrom 0 (d1 :: d2 :: u2) := by
                  intro pre z post hpre
                  have hpi : (c1 :: c2 :: p2) = (d1 :: d2 :: u2) ++ [w] := hu
                  have hmem : (c1 :: c2 :: p2) = pre ++ z :: (post ++ [w]) := by
                    rw [hpi, hpre]
                    simp [List.append_assoc]
                  exact hp pre z (post ++ [w]) hmem
                exact haliveu)
            have ha2u : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2)).2.2.1 = 2 := by
              have h := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2)
              rw [← hp'eqA, hf2] at h
              exact h
            have hphu : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                (d1 :: d2 :: u2)).2.2.2.2.2.1 = 2 := by
              rw [jRun_ph_init]
              simp
            have hds2 : dangerStep
                (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2)).1 w = 2 := by
              have h := jRun_fst (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2)
              rw [h]
              have hpi : (c1 :: c2 :: p2) = (d1 :: d2 :: u2) ++ [w] := hu
              have h2 : ((d1 :: d2 :: u2) ++ [w]).foldl dangerStep 0 = 2 := by
                rw [← hpi]
                exact hfold2eq
              rw [List.foldl_append] at h2
              simp only [List.foldl_cons, List.foldl_nil] at h2
              exact h2
            have hwne : w ≠ s0 := hz w (by
              rw [hu]
              simp)
            have hemit : flipSym (scanMid
                (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (d1 :: d2 :: u2)).1 w) = s2 := by
              have hph2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                  (d1 :: d2 :: u2)).2.2.2.2.2.1 = 2 := hphu
              rw [← hcs2, hceq, hph2]
              rfl
            exact jEmit_ne_s2_of_a2eq2_e1 _ hmemu ha2u heu hnohitu hphu w hwne hds2 hemit

          | cons c2' bs2 =>
            -- bs ≥ 2: bad tail ends with killing [s2,s2]
            exfalso
            have ht' : t' = bs2 ++ [s2, s2] := by
              have hh := hBeq.symm
              simp at hh
              exact hh.2.2.symm
            exact hnokill ⟨bs2, [s2, s2], killingTails.1, ht'⟩

/-- Dies-at-end predecessor with adjusted end 0 or 2: the visit
dies on the final cell (`fold p = 2`, `y = s2`), output
`adjlive ++ [s1,s2,s2]`.  Adjusted prefixes miss 3 (endpoint ≠ 3),
and the block `[s1,s2,s2]` has no death-shaped decomposition
stepping to 3 from end state 0 or 2.  Short prefixes are vacuous
(`ae = 0/1` for `|p| < 2`).  (Adjusted end 1 is genuinely
exceptional — word-level bad at `p=[s1,s1]` — and deferred.) -/
theorem not_badConfig_tickWord_of_dieAtEnd_ae02
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have hzfull : ∀ z ∈ p ++ [y], z ≠ s0 := by
    intro z hzmem
    rcases List.mem_append.mp hzmem with hzmem' | hzmem'
    · exact hz z hzmem'
    · simp at hzmem'
      rw [hzmem']
      exact hy
  have hf2y : p.foldl dangerStep 0 = 2 ∧ y = s2 := by
    have hle : p.foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive p 0 (by decide) hp
    have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · refine ⟨h, ?_⟩
      cases y with
      | s0 => exact absurd rfl hy
      | s1 =>
        have e : dangerStep 2 s1 = 0 := rfl
        rw [h, e] at hd
        exact absurd hd (by decide)
      | s2 => rfl
  obtain ⟨hf2, rfl⟩ := hf2y
  have hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
    rcases hae with h | h <;> rw [h] <;> decide
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae3
  have hAe : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
      dangerStep 0) =
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 := by
    rw [jRun_a2]
  cases p with
  | nil =>
    have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
        ([] : List Sym)).2.2.1 = 0 := rfl
    cases hae with
    | inl h => exact absurd hd (by decide)
    | inr h =>
      rw [ef] at h
      exact absurd h (by decide)
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      have hc1 : c1 ≠ s0 := hz c1 (by simp)
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s1]).2.2.1 = 1 := rfl
        rcases hae with h | h <;> rw [ef] at h <;> exact absurd h (by decide)
      | s2 =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            [s2]).2.2.1 = 1 := rfl
        rcases hae with h | h <;> rw [ef] at h <;> exact absurd h (by decide)
    | cons c2 p2 =>
      obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
          (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
        have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
            flipSym (scanMid 0 c1) ::
              flipSym (scanMid (dangerStep 0 c1) c2) ::
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := rfl
        exact ⟨_, _, _, h1⟩
      have hTw : tickWord ((c1 :: c2 :: p2) ++ [s2]) =
          jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
            [s1, s2, s2] := by
        have hshape : visitWord ((c1 :: c2 :: p2) ++ [s2]) =
            o1 :: o2 :: (O' ++ [s1, s2, s2]) := by
          have e0 : flipSym (scanLast ((c1 :: c2 :: p2).foldl dangerStep 0) s2) =
              s1 := by
            rw [hf2]
            rfl
          have h1 : visitWord ((c1 :: c2 :: p2) ++ [s2]) =
              (scanMids 0 (c1 :: c2 :: p2)).map flipSym ++ [s1, s2, s2] := by
            show visitAux 0 ((c1 :: c2 :: p2) ++ [s2]) = _
            rw [visitAux_die_at_end_shape 0 (c1 :: c2 :: p2) s2 hp hd, e0]
          rw [h1, hO]
          simp [List.append_assoc]
        have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
            (c1 :: c2 :: p2) = s1 :: flipSym o2 :: O' := by
          rw [jAdjLive_init]
          have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
              flipSym (scanMid 0 c1) ::
                flipSym (scanMid (dangerStep 0 c1) c2) ::
                (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                  flipSym := rfl
          have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
            have e := congrArg List.tail hO
            rw [hO2] at e
            simp at e
            exact e.1.symm
          have hoO : O' =
              (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map flipSym := by
            have e := congrArg List.tail (congrArg List.tail hO)
            rw [hO2] at e
            simp at e
            exact e.symm
          rw [ho2, hoO]
        unfold tickWord
        rw [hshape, hadj]
        show cStep (o1 :: o2 :: (O' ++ [s1, s2, s2])) = _
        show s1 :: flipSym o2 :: (O' ++ [s1, s2, s2]) = _
        simp [List.append_assoc]
      have hblock : ∀ bpre y'' x'' t'',
          ([s1, s2, s2] : List Sym) = bpre ++ y'' :: x'' :: t'' →
          dangerStep (bpre.foldl dangerStep
            ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
              (c1 :: c2 :: p2)).foldl dangerStep 0)) y'' ≠ 3 := by
        intro bpre y'' x'' t'' hb
        rw [hAe]
        have h2 := congrArg List.length hb
        simp only [List.length_append, List.length_cons] at h2
        cases bpre with
        | nil =>
          have hyy : y'' = s1 := by
            have h := hb
            simp at h
            exact h.1.symm
          rw [hyy]
          rcases hae with h | h <;> rw [h] <;> decide
        | cons c1' b1 =>
          cases b1 with
          | nil =>
            have hyy : y'' = s2 := by
              have h := hb
              simp at h
              exact h.2.1.symm
            rw [hyy]
            have hc1' : c1' = s1 := by
              have h := hb
              simp at h
              exact h.1.symm
            subst hc1'
            rcases hae with h | h <;> rw [h] <;> decide
          | cons c2' b2 =>
            have h2' := congrArg List.length hb
            simp at h2'
            omega
      exact not_badConfig_of_adjlive_append_block
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2))
        [s1, s2, s2] (tickWord ((c1 :: c2 :: p2) ++ [s2]))
        hTw hmissAdj hblock

/-- Hit stability: a hit state stays hit under any run. -/
theorem jRun_hit_of_hit (s : JState) (w : List Sym)
    (h : s.2.2.2.2.2.2.1 = true) :
    (jRun s w).2.2.2.2.2.2.1 = true := by
  induction w generalizing s with
  | nil =>
    show s.2.2.2.2.2.2.1 = true
    exact h
  | cons y t ih =>
    rw [jRun_cons]
    apply ih
    have h1 : (jStep s y).2.2.2.2.2.2.1 =
        (s.2.2.2.2.2.2.1 || ((jStep s y).2.2.2.2.1 == 3)) := rfl
    rw [h1, h]
    simp

/-- Joint-cycle invariant along the index-1 adjusted-miss cycle.
From an abstract phase `(a, a2, e) ∈ {(1,2,1), (2,0,1), (0,2,2)}`
at phase 2 with no hit, the level-2 hit is forced once the
remaining word exceeds the phase bound (2, 1, 0 respectively):
the cells are forced by aliveness and the adjusted miss, and
the step out of phase `(0,2,2)` hits level 2. -/
theorem fp1_cycle_aux (w : List Sym) (a a2 e : Nat)
    (hstate : (a = 1 ∧ a2 = 2 ∧ e = 1) ∨
      (a = 2 ∧ a2 = 0 ∧ e = 1) ∨
      (a = 0 ∧ a2 = 2 ∧ e = 2)) :
    (∀ z ∈ w, z ≠ s0) → AliveFrom a w →
    (∀ pre post, (scanMids a w).map flipSym = pre ++ post →
      (pre.foldl dangerStep a2) ≠ 3) →
    ∀ (st : JState), st.1 = a → st.2.2.1 = a2 → st.2.2.2.2.1 = e →
      st.2.2.2.2.2.1 = 2 → st.2.2.2.2.2.2.1 = false →
      (jRun st w).2.2.2.2.2.2.1 = true ∨
        ((a = 1 ∧ a2 = 2 ∧ e = 1 ∧ w.length ≤ 2) ∨
          (a = 2 ∧ a2 = 0 ∧ e = 1 ∧ w.length ≤ 1) ∨
          (a = 0 ∧ a2 = 2 ∧ e = 2 ∧ w.length ≤ 0)) := by
  induction w generalizing a a2 e with
  | nil =>
    intro _ _ _ st _ _ _ _ _
    refine Or.inr ?_
    rcases hstate with h | h | h
    · exact Or.inl ⟨h.1, h.2.1, h.2.2, by simp⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, by simp⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2, by simp⟩)
  | cons y w ih =>
    intro hz halive hmiss st ha ha2 he hph hhit
    have hy0 : y ≠ s0 := hz y (by simp)
    have hz' : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by simp [hzmem])
    obtain ⟨hstep, halive'⟩ := aliveFrom_cons_inv a y w halive
    have hscan : (scanMids a (y :: w)).map flipSym =
        flipSym (scanMid a y) ::
          (scanMids (dangerStep a y) w).map flipSym := rfl
    have hhead : dangerStep a2 (flipSym (scanMid a y)) ≠ 3 := by
      have h1 := hmiss [flipSym (scanMid a y)]
        ((scanMids (dangerStep a y) w).map flipSym) (by rw [hscan]; simp)
      simpa using h1
    have hmiss' : ∀ pre post,
        (scanMids (dangerStep a y) w).map flipSym = pre ++ post →
        (pre.foldl dangerStep
          (dangerStep a2 (flipSym (scanMid a y)))) ≠ 3 := by
      intro pre post hpre
      apply hmiss (flipSym (scanMid a y) :: pre) post
      rw [hscan, hpre]
      simp
    have hph' : (jStep st y).2.2.2.2.2.1 = 2 := by
      have e1 : (jStep st y).2.2.2.2.2.1 =
          if st.2.2.2.2.2.1 < 2 then st.2.2.2.2.2.1 + 1 else 2 := rfl
      rw [e1, hph]
      simp
    have hsteps :
        ((jStep st y).1 = 2 ∧ (jStep st y).2.2.1 = 0 ∧
          (jStep st y).2.2.2.2.1 = 1 ∧ (jStep st y).2.2.2.2.2.2.1 = false ∧
          y = s1 ∧ a = 1) ∨
        ((jStep st y).1 = 0 ∧ (jStep st y).2.2.1 = 2 ∧
          (jStep st y).2.2.2.2.1 = 2 ∧ (jStep st y).2.2.2.2.2.2.1 = false ∧
          y = s1 ∧ a = 2) ∨
        ((jStep st y).2.2.2.2.2.2.1 = true ∧ y = s2 ∧ a = 0) := by
      rcases hstate with h | h | h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        cases y with
        | s0 => exact absurd rfl hy0
        | s1 =>
          refine Or.inl ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
          · rw [jStep_fst, ha]
            rfl
          · rw [jStep_a2, ha, ha2, hph]
            rfl
          · rw [jStep_e, ha, ha2, he, hph]
            rfl
          · have he1 : (jStep st s1).2.2.2.2.1 = 1 := by
              rw [jStep_e, ha, ha2, he, hph]
              rfl
            have h1 : (jStep st s1).2.2.2.2.2.2.1 =
                (st.2.2.2.2.2.2.1 || ((jStep st s1).2.2.2.2.1 == 3)) := rfl
            rw [h1, hhit, he1]
            simp
        | s2 =>
          exfalso
          have h1 : dangerStep 2 (flipSym (scanMid 1 s2)) = 3 := rfl
          exact hhead h1
      · obtain ⟨rfl, rfl, rfl⟩ := h
        cases y with
        | s0 => exact absurd rfl hy0
        | s1 =>
          refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, rfl, rfl⟩)
          · rw [jStep_fst, ha]
            rfl
          · rw [jStep_a2, ha, ha2, hph]
            rfl
          · rw [jStep_e, ha, ha2, he, hph]
            rfl
          · have he1 : (jStep st s1).2.2.2.2.1 = 2 := by
              rw [jStep_e, ha, ha2, he, hph]
              rfl
            have h1 : (jStep st s1).2.2.2.2.2.2.1 =
                (st.2.2.2.2.2.2.1 || ((jStep st s1).2.2.2.2.1 == 3)) := rfl
            rw [h1, hhit, he1]
            simp
        | s2 =>
          exfalso
          have h3 : dangerStep 2 s2 = 3 := rfl
          exact absurd hstep (by decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h
        cases y with
        | s0 => exact absurd rfl hy0
        | s1 =>
          exfalso
          have h1 : dangerStep 2 (flipSym (scanMid 0 s1)) = 3 := rfl
          exact hhead h1
        | s2 =>
          refine Or.inr (Or.inr ⟨?_, rfl, rfl⟩)
          have he3 : (jStep st s2).2.2.2.2.1 = 3 := by
            rw [jStep_e, ha, ha2, he, hph]
            rfl
          have h1 : (jStep st s2).2.2.2.2.2.2.1 =
              (st.2.2.2.2.2.2.1 || ((jStep st s2).2.2.2.2.1 == 3)) := rfl
          rw [h1, hhit, he3]
          simp
    rw [jRun_cons]
    rcases hsteps with hs | hs | hs
    · obtain ⟨ha1', ha2'', he', hhit', rfl, haa⟩ := hs
      have ha1v : a = 1 := haa
      have ha2v : a2 = 2 := by
        rcases hstate with h | h | h
        · exact h.2.1
        · rw [h.1] at ha1v
          omega
        · rw [h.1] at ha1v
          omega
      have hcomp1 : (jStep st s1).1 = dangerStep 1 s1 := by
        rw [jStep_fst, ha, ha1v]
      have hcomp2 : (jStep st s1).2.2.1 =
          dangerStep 2 (flipSym (scanMid 1 s1)) := by
        rw [jStep_a2, ha, ha2, hph, ha1v, ha2v]
        rfl
      have hih := ih 2 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        hz' (by
          have e2 : dangerStep 1 s1 = 2 := rfl
          have e3 : dangerStep a s1 = 2 := by rw [ha1v]; exact e2
          rw [e3] at halive'
          exact halive') (by
          have e3 : dangerStep a2 (flipSym (scanMid a s1)) = 0 := by
            rw [ha1v, ha2v]
            rfl
          have e4 : dangerStep a s1 = 2 := by
            rw [ha1v]
            rfl
          rw [e3, e4] at hmiss'
          exact hmiss')
        (jStep st s1) ha1' ha2'' he' hph' hhit'
      rcases hih with hhit2 | hbound
      · exact Or.inl hhit2
      · refine Or.inr (Or.inl ⟨ha1v, ha2v, by
          rcases hstate with h | h | h
          · exact h.2.2
          · rw [h.1] at ha1v
            omega
          · rw [h.1] at ha1v
            omega, ?_⟩)
        have hlenw : w.length ≤ 2 := by
          rcases hbound with hb | hb | hb
          · omega
          · omega
          · omega
        have hcelen : (s1 :: w).length = w.length + 1 := rfl
        omega
    · obtain ⟨ha1', ha2'', he', hhit', rfl, haa⟩ := hs
      have ha1v : a = 2 := haa
      have ha2v : a2 = 0 := by
        rcases hstate with h | h | h
        · rw [h.1] at ha1v
          omega
        · exact h.2.1
        · rw [h.1] at ha1v
          omega
      have hcomp1 : (jStep st s1).1 = dangerStep 2 s1 := by
        rw [jStep_fst, ha, ha1v]
      have hcomp2 : (jStep st s1).2.2.1 =
          dangerStep 0 (flipSym (scanMid 2 s1)) := by
        rw [jStep_a2, ha, ha2, hph, ha1v, ha2v]
        rfl
      have hih := ih 0 2 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        hz' (by
          have e4 : dangerStep a s1 = 0 := by
            rw [ha1v]
            rfl
          rw [e4] at halive'
          exact halive') (by
          have e3 : dangerStep a2 (flipSym (scanMid a s1)) = 2 := by
            rw [ha1v, ha2v]
            rfl
          have e4 : dangerStep a s1 = 0 := by
            rw [ha1v]
            rfl
          rw [e3, e4] at hmiss'
          exact hmiss')
        (jStep st s1) ha1' ha2'' he' hph' hhit'
      rcases hih with hhit2 | hbound
      · exact Or.inl hhit2
      · refine Or.inr (Or.inr (Or.inl ⟨ha1v, ha2v, by
          rcases hstate with h | h | h
          · rw [h.1] at ha1v
            omega
          · exact h.2.2
          · rw [h.1] at ha1v
            omega, ?_⟩))
        have hlenw : w.length ≤ 1 := by
          rcases hbound with hb | hb | hb
          · simp only [List.length_cons] at hb
            omega
          · omega
          · omega
        simp only [List.length_cons]
        omega
    · obtain ⟨hhit', rfl, -⟩ := hs
      exact Or.inl (jRun_hit_of_hit (jStep st s2) w hhit')

/-- Index-1 miss prefixes of length ≥ 5 have a level-2 hit. -/
theorem jHit_of_fp1miss_len_ge_five (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3) (hlen : 3 ≤ w.length) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w)).2.2.2.2.2.2.1 =
      true := by
  have hinit : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s2] =
      (1, 3, 2, 0, 1, 2, false, 2, 2) := rfl
  have happ : (s1 :: s2 :: w) = [s1, s2] ++ w := rfl
  have happ2 : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) ([s1, s2] ++ w) =
      jRun (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s2]) w := by
    show ([s1, s2] ++ w).foldl jStep (0, 0, 0, 0, 0, 0, false, 0, 0) = _
    rw [List.foldl_append]
    rfl
  rw [happ, happ2, hinit]
  have h := fp1_cycle_aux w 1 2 1 (Or.inl ⟨rfl, rfl, rfl⟩) hz halive hmiss
    (1, 3, 2, 0, 1, 2, false, 2, 2) rfl rfl rfl rfl rfl
  rcases h with hhit | hbound
  · exact hhit
  · rcases hbound with hb | hb | hb
    · omega
    · omega
    · omega

/-- Classification: an index-1 miss death prefix with no level-2
hit is exactly `[s1, s2, s1]`. -/
theorem fp1_nohit_eq (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0) (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) s2 = 3)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w)).2.2.2.2.2.2.1 =
      false) :
    w = [s1] := by
  have hfoldw : w.foldl dangerStep 1 = 2 := by
    have hy := hdeath
    have hle : (s1 :: s2 :: w).foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive _ 0 (by decide) (aliveFrom_extend2 s1 s2 w 0
        (by decide) (by decide) halive)
    have h2 : (s1 :: s2 :: w).foldl dangerStep 0 = w.foldl dangerStep 1 := rfl
    rw [h2] at hle hy
    have hdisj : w.foldl dangerStep 1 = 0 ∨ w.foldl dangerStep 1 = 1 ∨
        w.foldl dangerStep 1 = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hy
      exact absurd hy (by decide)
    · rw [h] at hy
      exact absurd hy (by decide)
    · exact h
  have hne : w ≠ [] := by
    intro hw
    subst hw
    simp at hfoldw
  obtain ⟨hcyc, -⟩ := adj_cycle_from_one_two w hz halive hmiss hne
  rw [hfoldw] at hcyc
  have hpar : (w.length + 0) % 2 = 1 := by
    by_cases hp : (w.length + 0) % 2 = 1
    · exact hp
    · rw [if_neg hp] at hcyc
      exact absurd hcyc (by decide)
  have hlen3 : 3 ≤ w.length ∨ w.length = 1 := by
    have h1 : w.length % 2 = 1 := by
      have := hpar
      simp at this
      exact this
    omega
  rcases hlen3 with hge3 | h1
  · have hhittrue := jHit_of_fp1miss_len_ge_five w hz halive hmiss hge3
    rw [hhit] at hhittrue
    simp at hhittrue
  · cases w with
    | nil => simp at h1
    | cons c1 w1 =>
      cases w1 with
      | nil =>
        have hc1 : c1 ≠ s0 := hz c1 (by simp)
        cases c1 with
        | s0 => exact absurd rfl hc1
        | s1 => rfl
        | s2 =>
          have e : ([s2] : List Sym).foldl dangerStep 1 = 1 := rfl
          rw [e] at hfoldw
          exact absurd hfoldw (by decide)
      | cons c2 w2 =>
        simp only [List.length_cons] at h1
        omega


/-- All prefixes of a word, as a list (for finite checks). -/
def prefixesOf : List Sym → List (List Sym)
  | [] => [[]]
  | c :: w => [] :: (prefixesOf w).map (fun p => c :: p)

theorem mem_prefixesOf_self (w : List Sym) : w ∈ prefixesOf w := by
  induction w with
  | nil => simp [prefixesOf]
  | cons c w ih =>
    simp only [prefixesOf, List.mem_cons, List.mem_map]
    exact Or.inr ⟨w, ih, rfl⟩

theorem nil_mem_prefixesOf (w : List Sym) : [] ∈ prefixesOf w := by
  cases w with
  | nil => simp [prefixesOf]
  | cons c w => simp [prefixesOf]

theorem mem_prefixesOf_prepend (c : Sym) (p w : List Sym)
    (h : p ∈ prefixesOf w) : (c :: p) ∈ prefixesOf (c :: w) := by
  simp only [prefixesOf, List.mem_cons, List.mem_map]
  exact Or.inr ⟨p, h, rfl⟩

theorem mem_prefixesOf_append_single (p' : List Sym) (y' : Sym)
    (x' : Sym) (t' : List Sym) :
    (p' ++ [y']) ∈ prefixesOf (p' ++ y' :: x' :: t') := by
  induction p' with
  | nil =>
    have h1 : ([] : List Sym) ∈ prefixesOf (x' :: t') :=
      nil_mem_prefixesOf _
    have h2 := mem_prefixesOf_prepend y' [] (x' :: t') h1
    exact h2
  | cons c p' ih =>
    have h := mem_prefixesOf_prepend c (p' ++ [y']) (p' ++ y' :: x' :: t') ih
    exact h

/-- If no prefix fold of `Tw` hits 3, `Tw` has no death
decomposition, so it is not bad. -/
theorem not_badConfig_of_prefixes_ne_three (Tw : List Sym)
    (h : (prefixesOf Tw).all (fun pre => !(pre.foldl dangerStep 0 == 3)) =
      true) :
    ¬ BadConfig Tw := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', -, hd', -, -, -, -⟩
  have hmem : (p' ++ [y']) ∈ prefixesOf Tw := by
    rw [hw']
    exact mem_prefixesOf_append_single p' y' x' t'
  have hall := List.all_eq_true.mp h _ hmem
  have hfold : ((p' ++ [y']).foldl dangerStep 0) = 3 := by
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hd'
  rw [hfold] at hall
  simp at hall

/-- Finite output check: `[1,1,1,2,2,1,1,2,2]` (the fold-1 small
output for prefixes `[s1,s2,s1,s1]` / `[s2,s1,s2,s1]`). It dies at
its fifth cell (and again at the eighth-cell decomposition), but
in both death decompositions the region fold ends at 3. -/
theorem not_badConfig_tw2 :
    ¬ BadConfig [s1, s1, s1, s2, s2, s1, s1, s2, s2] := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', -, hreg', -⟩
  have hlen : p'.length ≤ 7 := by
    have h2 := congrArg List.length hw'
    have e1 : ([s1, s1, s1, s2, s2, s1, s1, s2, s2] : List Sym).length = 9 :=
      rfl
    have e2 : (p' ++ y' :: x' :: t').length = p'.length + t'.length + 2 := by
      rw [List.length_append]
      simp only [List.length_cons]
      omega
    omega
  have hfold2 : p'.foldl dangerStep 0 = 2 ∧ y' = s2 :=
    death_eq_two_s2 p' y' x' t' (by
      intro z hzmem
      rw [← hw'] at hzmem
      cases z with
      | s0 => simp at hzmem
      | s1 => simp
      | s2 => simp)
      halive' hd'
  obtain ⟨hfold2eq, hy2⟩ := hfold2
  subst hy2
  have h3abs : ∀ u : List Sym, (u.foldl dangerStep 3) = 3 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      simp only [List.foldl_cons]
      have ec : dangerStep 3 c = 3 := by cases c <;> rfl
      rw [ec]
      exact ih
  cases p' with
  | nil => simp at hfold2eq
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      cases c1 with
      | s0 => simp at hw'
      | s1 =>
        simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
        exact absurd hfold2eq (by decide)
      | s2 => simp at hw'
    | cons c2 p2 =>
      cases p2 with
      | nil =>
        cases c1 with
        | s0 => simp at hw'
        | s1 =>
          cases c2 with
          | s0 => simp at hw'
          | s1 => simp at hw'
          | s2 =>
            simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
            exact absurd hfold2eq (by decide)
        | s2 => simp at hw'
      | cons c3 p3 =>
        cases p3 with
        | nil =>
          cases c1 with
          | s0 => simp at hw'
          | s1 =>
            cases c2 with
            | s0 => simp at hw'
            | s1 =>
              cases c3 with
              | s0 => simp at hw'
              | s1 =>
                simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
                exact absurd hfold2eq (by decide)
              | s2 => simp at hw'
            | s2 => simp at hw'
          | s2 => simp at hw'
        | cons c4 p4 =>
          cases p4 with
          | nil =>
            cases c1 with
            | s0 => simp at hw'
            | s1 =>
              cases c2 with
              | s0 => simp at hw'
              | s1 =>
                cases c3 with
                | s0 => simp at hw'
                | s1 =>
                  cases c4 with
                  | s0 => simp at hw'
                  | s1 => simp at hw'
                  | s2 =>
                    have htail : x' :: t' = [s1, s1, s2, s2] := by
                      have h := hw'
                      simp only [List.cons_append] at h
                      injection h with hh1 hh2
                      injection hh2 with hh3 hh4
                      injection hh4 with hh5 hh6
                      injection hh6 with hh7 hh8
                      injection hh8 with hh9 hh10
                      exact hh10.symm
                    injection htail with hx' ht'
                    subst hx'
                    subst ht'
                    have hscan : (scanMids 0 [s1, s1, s1, s2]).map flipSym =
                        s2 :: s1 :: [s2, s1] := by
                      simp [scanMids, dangerStep, scanMid, flipSym]
                    rw [hscan] at hO'
                    simp at hO'
                    obtain ⟨-, ho2, hO'O⟩ := hO'
                    subst ho2
                    subst hO'O
                    exact absurd hreg' (by decide)
                | s2 => simp at hw'
              | s2 => simp at hw'
            | s2 => simp at hw'
          | cons c5 p5 =>
            cases c1 with
            | s0 => simp at hw'
            | s1 =>
              cases c2 with
              | s0 => simp at hw'
              | s1 =>
                cases c3 with
                | s0 => simp at hw'
                | s1 =>
                  cases c4 with
                  | s0 => simp at hw'
                  | s1 => simp at hw'
                  | s2 =>
                    cases c5 with
                    | s0 => simp at hw'
                    | s1 =>
                      cases p5 with
                      | nil =>
                        simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
                        exact absurd hfold2eq (by decide)
                      | cons c6 p6 =>
                        cases c6 with
                        | s0 => simp at hw'
                        | s1 =>
                          cases p6 with
                          | nil =>
                            simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
                            exact absurd hfold2eq (by decide)
                          | cons c7 p7 =>
                            cases c7 with
                            | s0 => simp at hw'
                            | s1 =>
                              cases p7 with
                              | nil =>
                                have htail : x' :: t' = [s2] := by
                                  have h := hw'
                                  simp only [List.cons_append] at h
                                  injection h with hh1 hh2
                                  injection hh2 with hh3 hh4
                                  injection hh4 with hh5 hh6
                                  injection hh6 with hh7 hh8
                                  injection hh8 with hh9 hh10
                                  injection hh10 with hh11 hh12
                                  injection hh12 with hh13 hh14
                                  injection hh14 with hh15 hh16
                                  exact hh16.symm
                                injection htail with hx' ht'
                                subst hx'
                                subst ht'
                                have hscan : (scanMids 0
                                    [s1, s1, s1, s2, s1, s1, s1]).map flipSym =
                                    s2 :: s1 :: [s2, s1, s2, s2, s1] := by
                                  simp [scanMids, dangerStep, scanMid,
                                    flipSym]
                                rw [hscan] at hO'
                                simp at hO'
                                obtain ⟨-, ho2, hO'O⟩ := hO'
                                subst ho2
                                subst hO'O
                                exact absurd hreg' (by decide)
                              | cons c8 p8 =>
                                simp only [List.length_cons] at hlen
                                omega
                            | s2 => simp at hw'
                        | s2 => simp at hw'
                    | s2 =>
                      change (([s1, s1, s1, s2, s2] : List Sym) ++ p5).foldl
                        dangerStep 0 = 2 at hfold2eq
                      rw [List.foldl_append,
                        show ([s1, s1, s1, s2, s2] : List Sym).foldl
                          dangerStep 0 = 3 from rfl, h3abs] at hfold2eq
                      exact absurd hfold2eq (by decide)
                | s2 => simp at hw'
              | s2 => simp at hw'
            | s2 => simp at hw'

/-- Finite output check: `[1,1,2,1,1,2,2]` (the fold-1 small output
for prefixes `[s2,s1]` / `[s1,s2]`) dies at its third cell, but the
region fold ends at 3, so it is not bad. -/
theorem not_badConfig_tw1 :
    ¬ BadConfig [s1, s1, s2, s1, s1, s2, s2] := by
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', -, hreg', -⟩
  have hlen : p'.length ≤ 5 := by
    have h2 := congrArg List.length hw'
    have e1 : ([s1, s1, s2, s1, s1, s2, s2] : List Sym).length = 7 := rfl
    have e2 : (p' ++ y' :: x' :: t').length = p'.length + t'.length + 2 := by
      rw [List.length_append]
      simp only [List.length_cons]
      omega
    omega
  have hfold2 : p'.foldl dangerStep 0 = 2 ∧ y' = s2 :=
    death_eq_two_s2 p' y' x' t' (by
      intro z hzmem
      rw [← hw'] at hzmem
      cases z with
      | s0 => simp at hzmem
      | s1 => simp
      | s2 => simp)
      halive' hd'
  obtain ⟨hfold2eq, hy2⟩ := hfold2
  subst hy2
  have h3abs : ∀ u : List Sym, (u.foldl dangerStep 3) = 3 := by
    intro u
    induction u with
    | nil => rfl
    | cons c u ih =>
      simp only [List.foldl_cons]
      have ec : dangerStep 3 c = 3 := by cases c <;> rfl
      rw [ec]
      exact ih
  cases p' with
  | nil => simp at hfold2eq
  | cons c1 p1 =>
    cases p1 with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
      cases c1 with
      | s0 => simp at hw'
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hfold2eq
        exact absurd hfold2eq (by decide)
      | s2 => simp at hw'
    | cons c2 p2 =>
      cases p2 with
      | nil =>
        cases c1 with
        | s0 => simp at hw'
        | s1 =>
          cases c2 with
          | s0 => simp at hw'
          | s1 =>
            -- p' = [s1, s1], y' = s2, x' = s1, t' = [s1, s2, s2]
            have htail : x' :: t' = [s1, s1, s2, s2] := by
              have h := hw'
              simp only [List.cons_append] at h
              injection h with hh1 hh2
              injection hh2 with hh3 hh4
              injection hh4 with hh5 hh6
              exact hh6.symm
            injection htail with hx' ht'
            subst hx'
            subst ht'
            have hscan : (scanMids 0 [s1, s1]).map flipSym =
                s2 :: s1 :: ([] : List Sym) := by
              simp [scanMids, dangerStep, scanMid, flipSym]
            rw [hscan] at hO'
            have ho2 : o2 = s1 := by
              simp at hO'
              exact hO'.2.1.symm
            have hO'O : O' = [] := by
              simp at hO'
              exact hO'.2.2
            subst ho2
            subst hO'O
            exact absurd hreg' (by decide)
          | s2 =>
            have e : (List.foldl dangerStep 0 [s1, s2]) = 1 := rfl
            simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
            rw [show dangerStep 0 s1 = 1 from rfl,
              show dangerStep 1 s2 = 1 from rfl] at hfold2eq
            exact absurd hfold2eq (by decide)
        | s2 => simp at hw'
      | cons c3 p3 =>
        cases p3 with
        | nil =>
          cases c1 with
          | s0 => simp at hw'
          | s1 =>
            cases c2 with
            | s0 => simp at hw'
            | s1 =>
              cases c3 with
              | s0 => simp at hw'
              | s1 =>
                have e : dangerStep 0 s1 = 1 := rfl
                have e2 : dangerStep 1 s1 = 2 := rfl
                have e3 : dangerStep 2 s1 = 0 := rfl
                simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
                rw [e, e2, e3] at hfold2eq
                exact absurd hfold2eq (by decide)
              | s2 =>
                have e : dangerStep 0 s1 = 1 := rfl
                have e2 : dangerStep 1 s1 = 2 := rfl
                have e3 : dangerStep 2 s2 = 3 := rfl
                simp only [List.foldl_cons, List.foldl_nil] at hfold2eq
                rw [e, e2, e3] at hfold2eq
                exact absurd hfold2eq (by decide)
            | s2 => simp at hw'
          | s2 => simp at hw'
        | cons c4 p4 =>
          cases c1 with
          | s0 => simp at hw'
          | s1 =>
            cases c2 with
            | s0 => simp at hw'
            | s1 =>
              cases c3 with
              | s0 => simp at hw'
              | s1 => simp at hw'
              | s2 =>
                change (([s1, s1, s2] : List Sym) ++ c4 :: p4).foldl
                  dangerStep 0 = 2 at hfold2eq
                rw [List.foldl_append,
                  show ([s1, s1, s2] : List Sym).foldl dangerStep 0 = 3
                    from rfl, h3abs] at hfold2eq
                exact absurd hfold2eq (by decide)
            | s2 => simp at hw'
          | s2 => simp at hw'

/-- Fold-1 ending, small alive prefix, adjusted end 2: finite
dispatch on the cells (length ≤ 4).  Every leaf either contradicts
the ending/adjusted-end hypotheses, contradicts aliveness at the
death position, or computes to one of the two finite outputs
`Tw1`/`Tw2`. -/
theorem not_badConfig_tickWord_of_extend_fold1_small_ae2
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hlen : p.length ≤ 4)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  cases p with
  | nil =>
    cases y with
    | s0 => exact absurd rfl hy
    | s1 => exact absurd hae (by decide)
    | s2 => exact absurd hd (by decide)
  | cons c1 p1 =>
    have hc1 : c1 ≠ s0 := hz c1 (by simp)
    cases c1 with
    | s0 => exact absurd rfl hc1
    | s1 =>
      cases p1 with
      | nil =>
        cases y with
        | s0 => exact absurd rfl hy
        | s1 => exact absurd hd (by decide)
        | s2 => exact absurd hae (by decide)
      | cons c2 p2 =>
        have hc2 : c2 ≠ s0 := hz c2 (by simp)
        cases c2 with
        | s0 => exact absurd rfl hc2
        | s1 =>
          cases p2 with
          | nil =>
            cases y with
            | s0 => exact absurd rfl hy
            | s1 => exact absurd hd (by decide)
            | s2 => exact absurd hd (by decide)
          | cons c3 p3 =>
            have hc3 : c3 ≠ s0 := hz c3 (by simp)
            cases c3 with
            | s0 => exact absurd rfl hc3
            | s1 =>
              cases p3 with
              | nil =>
                cases y with
                | s0 => exact absurd rfl hy
                | s1 => exact absurd hae (by decide)
                | s2 => exact absurd hd (by decide)
              | cons c4 p4 =>
                have hc4 : c4 ≠ s0 := hz c4 (by simp)
                cases c4 with
                | s0 => exact absurd rfl hc4
                | s1 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hae (by decide)
                    | s2 => exact absurd hae (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
                | s2 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hd (by decide)
                    | s2 => exact absurd hd (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
            | s2 =>
              have h1 := hp [s1, s1] s2 p3 (by simp)
              exact absurd h1 (by decide)
        | s2 =>
          cases p2 with
          | nil =>
            cases y with
            | s0 => exact absurd rfl hy
            | s1 => exact absurd hd (by decide)
            | s2 =>
              have hTw : tickWord ([s1, s2] ++ [s2]) =
                  [s1, s1, s2, s1, s1, s2, s2] := by decide
              rw [hTw]
              exact not_badConfig_tw1
          | cons c3 p3 =>
            have hc3 : c3 ≠ s0 := hz c3 (by simp)
            cases c3 with
            | s0 => exact absurd rfl hc3
            | s1 =>
              cases p3 with
              | nil =>
                cases y with
                | s0 => exact absurd rfl hy
                | s1 => exact absurd hd (by decide)
                | s2 => exact absurd hd (by decide)
              | cons c4 p4 =>
                have hc4 : c4 ≠ s0 := hz c4 (by simp)
                cases c4 with
                | s0 => exact absurd rfl hc4
                | s1 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 =>
                      have hTw : tickWord ([s1, s2, s1, s1] ++ [s1]) =
                          [s1, s1, s1, s2, s2, s1, s1, s2, s2] := by decide
                      rw [hTw]
                      exact not_badConfig_tw2
                    | s2 => exact absurd hd (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
                | s2 =>
                  have h1 := hp [s1, s2, s1] s2 p4 (by simp)
                  exact absurd h1 (by decide)
            | s2 =>
              cases p3 with
              | nil =>
                cases y with
                | s0 => exact absurd rfl hy
                | s1 => exact absurd hd (by decide)
                | s2 => exact absurd hae (by decide)
              | cons c4 p4 =>
                have hc4 : c4 ≠ s0 := hz c4 (by simp)
                cases c4 with
                | s0 => exact absurd rfl hc4
                | s1 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hd (by decide)
                    | s2 => exact absurd hd (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
                | s2 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hae (by decide)
                    | s2 => exact absurd hae (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
    | s2 =>
      cases p1 with
      | nil =>
        cases y with
        | s0 => exact absurd rfl hy
        | s1 => exact absurd hd (by decide)
        | s2 => exact absurd hd (by decide)
      | cons c2 p2 =>
        have hc2 : c2 ≠ s0 := hz c2 (by simp)
        cases c2 with
        | s0 => exact absurd rfl hc2
        | s1 =>
          cases p2 with
          | nil =>
            cases y with
            | s0 => exact absurd rfl hy
            | s1 =>
              have hTw : tickWord ([s2, s1] ++ [s1]) =
                  [s1, s1, s2, s1, s1, s2, s2] := by decide
              rw [hTw]
              exact not_badConfig_tw1
            | s2 => exact absurd hd (by decide)
          | cons c3 p3 =>
            have hc3 : c3 ≠ s0 := hz c3 (by simp)
            cases c3 with
            | s0 => exact absurd rfl hc3
            | s1 =>
              cases p3 with
              | nil =>
                cases y with
                | s0 => exact absurd rfl hy
                | s1 => exact absurd hae (by decide)
                | s2 => exact absurd hae (by decide)
              | cons c4 p4 =>
                have hc4 : c4 ≠ s0 := hz c4 (by simp)
                cases c4 with
                | s0 => exact absurd rfl hc4
                | s1 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hae (by decide)
                    | s2 => exact absurd hae (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
                | s2 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 => exact absurd hae (by decide)
                    | s2 => exact absurd hae (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
            | s2 =>
              cases p3 with
              | nil =>
                cases y with
                | s0 => exact absurd rfl hy
                | s1 => exact absurd hae (by decide)
                | s2 => exact absurd hae (by decide)
              | cons c4 p4 =>
                have hc4 : c4 ≠ s0 := hz c4 (by simp)
                cases c4 with
                | s0 => exact absurd rfl hc4
                | s1 =>
                  cases p4 with
                  | nil =>
                    cases y with
                    | s0 => exact absurd rfl hy
                    | s1 =>
                      have hTw : tickWord ([s2, s1, s2, s1] ++ [s1]) =
                          [s1, s1, s1, s2, s2, s1, s1, s2, s2] := by decide
                      rw [hTw]
                      exact not_badConfig_tw2
                    | s2 => exact absurd hd (by decide)
                  | cons c5 p5 =>
                    simp only [List.length_cons] at hlen
                    omega
                | s2 =>
                  have h1 := hp [s2, s1, s2] s2 p4 (by simp)
                  exact absurd h1 (by decide)
        | s2 =>
          have h1 := hp [s2] s2 p2 (by simp)
          exact absurd h1 (by decide)

/-- Extending-tick dispatcher: any extending predecessor
(alive `p`, last cell `y`, ending step ≠ 3 unless dies at end)
with adjusted end `ae ∈ {0,1,2,3}` has non-bad output, except the
dies-at-end adjusted-end-1 case at the single prefix `p = [s1,s1]`
(word-level bad; excluded here, discharged on the orbit by the
length/head invariants). -/
theorem not_badConfig_tickWord_of_extending
    (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hy : y ≠ s0)
    (hp : AliveFrom 0 p) (hpne : p ≠ [])
    (hd : dangerStep (p.foldl dangerStep 0) y = 0 ∨
      dangerStep (p.foldl dangerStep 0) y = 1 ∨
      (dangerStep (p.foldl dangerStep 0) y = 3 ∧ p ≠ [s1, s1] ∧
        (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 1)) :
    ¬ BadConfig (tickWord (p ++ [y])) := by
  have haed : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 := by
    have hle : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≤ 3 := by
      rw [jRun_a2]
      exact dangerFold_le_three_from2 _ _ (by decide)
    omega
  rcases hd with hd | hd | hd
  · -- fold-0 ending
    rcases haed with hae | hae | hae | hae
    · exact not_badConfig_tickWord_of_extend_fold0_ae01 p y hz hy hp hd
        (Or.inl hae)
    · exact not_badConfig_tickWord_of_extend_fold0_ae01 p y hz hy hp hd
        (Or.inr hae)
    · have hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
        rw [hae]; decide
      exact not_badConfig_tickWord_of_extend_fold0_ae2 p y hz hy hp hd hae
        (adjMiss_of_a2_ne_three p hae3)
    · exact not_badConfig_tickWord_of_extend_fold0_ae3 p y hz hy hp hd hae
  · -- fold-1 ending
    rcases haed with hae | hae | hae | hae
    · by_cases hlen1 : 1 ≤ p.length
      · exact not_badConfig_tickWord_of_extend_fold1_ae0 p y hz hy hp hd
          hlen1 hae
      · have hlen0 : p.length = 0 := by omega
        cases p with
        | nil =>
          cases y with
          | s0 =>
            have e : dangerStep 0 s0 = 3 := rfl
            exact absurd hd (by decide)
          | s1 =>
            exact absurd rfl hpne
          | s2 =>
            have e : dangerStep 0 s2 = 2 := rfl
            exact absurd hd (by decide)
        | cons c1 p1 =>
          simp only [List.length_cons] at hlen1
          omega
    · exact not_badConfig_tickWord_of_extend_fold1_ae1 p y hz hy hp hd hae
    · by_cases hlen5 : 5 ≤ p.length
      · have hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3 := by
          rw [hae]; decide
        exact not_badConfig_tickWord_of_extend_fold1_large p y hz hy hp hd
          hae hlen5 (adjMiss_of_a2_ne_three p hae3)
      · have hlen4 : p.length ≤ 4 := by omega
        exact not_badConfig_tickWord_of_extend_fold1_small_ae2 p y hz hy hp
          hd hlen4 hae
    · exact not_badConfig_tickWord_of_extend_fold1_ae3 p y hz hy hp hd hae
  · -- dies-at-end ending
    obtain ⟨hd3, hpne, hae1⟩ := hd
    rcases haed with hae | hae | hae | hae
    · exact not_badConfig_tickWord_of_dieAtEnd_ae02 p y hz hy hp hd3
        (Or.inl hae)
    · exact absurd hae hae1
    · exact not_badConfig_tickWord_of_dieAtEnd_ae02 p y hz hy hp hd3
        (Or.inr hae)
    · -- adjusted end 3, dies at end: killing-suffix block lemma
      have hf2y : p.foldl dangerStep 0 = 2 ∧ y = s2 := by
        have hle : p.foldl dangerStep 0 ≤ 2 :=
          fold_le_two_of_alive p 0 (by decide) hp
        have hdisj : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
            p.foldl dangerStep 0 = 2 := by omega
        rcases hdisj with h | h | h
        · rw [h] at hd3
          cases y with
          | s0 => exact absurd rfl hy
          | s1 =>
            have e : dangerStep 0 s1 = 1 := rfl
            rw [e] at hd3
            exact absurd hd3 (by decide)
          | s2 =>
            have e : dangerStep 0 s2 = 2 := rfl
            rw [e] at hd3
            exact absurd hd3 (by decide)
        · rw [h] at hd3
          cases y with
          | s0 => exact absurd rfl hy
          | s1 =>
            have e : dangerStep 1 s1 = 2 := rfl
            rw [e] at hd3
            exact absurd hd3 (by decide)
          | s2 =>
            have e : dangerStep 1 s2 = 1 := rfl
            rw [e] at hd3
            exact absurd hd3 (by decide)
        · refine ⟨h, ?_⟩
          cases y with
          | s0 => exact absurd rfl hy
          | s1 =>
            have e : dangerStep 2 s1 = 0 := rfl
            rw [h, e] at hd3
            exact absurd hd3 (by decide)
          | s2 => rfl
      obtain ⟨hf2, rfl⟩ := hf2y
      have hfoldA : ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
          dangerStep 0) = 3 := by
        have h2 := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) p
        rw [← h2]
        exact hae
      cases p with
      | nil =>
        have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
            ([] : List Sym)).2.2.1 = 0 := rfl
        rw [ef] at hae
        exact absurd hae (by decide)
      | cons c1 p1 =>
        cases p1 with
        | nil =>
          have hc1 : c1 ≠ s0 := hz c1 (by simp)
          cases c1 with
          | s0 => exact absurd rfl hc1
          | s1 =>
            have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                [s1]).2.2.1 = 1 := rfl
            rw [ef] at hae
            exact absurd hae (by decide)
          | s2 =>
            have ef : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                [s2]).2.2.1 = 1 := rfl
            rw [ef] at hae
            exact absurd hae (by decide)
        | cons c2 p2 =>
          obtain ⟨o1, o2, O', hO⟩ : ∃ o1 o2 O',
              (scanMids 0 (c1 :: c2 :: p2)).map flipSym = o1 :: o2 :: O' := by
            have h1 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
                flipSym (scanMid 0 c1) ::
                  flipSym (scanMid (dangerStep 0 c1) c2) ::
                  (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                    flipSym := rfl
            exact ⟨_, _, _, h1⟩
          have hTw : tickWord ((c1 :: c2 :: p2) ++ [s2]) =
              jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2) ++
                ([s1] ++ [s2, s2]) := by
            have hshape : visitWord ((c1 :: c2 :: p2) ++ [s2]) =
                o1 :: o2 :: (O' ++ [s1, s2, s2]) := by
              have e0 : flipSym (scanLast ((c1 :: c2 :: p2).foldl
                  dangerStep 0) s2) = s1 := by
                rw [hf2]
                rfl
              have h1v : visitWord ((c1 :: c2 :: p2) ++ [s2]) =
                  (scanMids 0 (c1 :: c2 :: p2)).map flipSym ++ [s1, s2, s2] := by
                show visitAux 0 ((c1 :: c2 :: p2) ++ [s2]) = _
                rw [visitAux_die_at_end_shape 0 (c1 :: c2 :: p2) s2 hp hd3, e0]
              rw [h1v, hO]
              simp [List.append_assoc]
            have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0)
                (c1 :: c2 :: p2) = s1 :: flipSym o2 :: O' := by
              rw [jAdjLive_init]
              have hO2 : (scanMids 0 (c1 :: c2 :: p2)).map flipSym =
                  flipSym (scanMid 0 c1) ::
                    flipSym (scanMid (dangerStep 0 c1) c2) ::
                    (scanMids (dangerStep (dangerStep 0 c1) c2) p2).map
                      flipSym := rfl
              have ho2 : o2 = flipSym (scanMid (dangerStep 0 c1) c2) := by
                have e := congrArg List.tail hO
                rw [hO2] at e
                simp at e
                exact e.1.symm
              have hoO : O' = (scanMids (dangerStep (dangerStep 0 c1) c2)
                  p2).map flipSym := by
                have e := congrArg List.tail (congrArg List.tail hO)
                rw [hO2] at e
                simp at e
                exact e.symm
              rw [ho2, hoO]
            unfold tickWord
            rw [hshape, hadj]
            show cStep (o1 :: o2 :: (O' ++ [s1, s2, s2])) =
              (s1 :: flipSym o2 :: O') ++ ([s1] ++ [s2, s2])
            show s1 :: flipSym o2 :: (O' ++ [s1, s2, s2]) =
              (s1 :: flipSym o2 :: O') ++ ([s1] ++ [s2, s2])
            simp [List.append_assoc]
          exact not_badConfig_of_adjlive_append_block_kill1
            (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (c1 :: c2 :: p2))
            (tickWord ((c1 :: c2 :: p2) ++ [s2]))
            hTw hfoldA

end WilyCoyote.Solved











