import WilyCoyote.Targets
import WilyCoyote.Lemmas
/-!
# Deadcopy structure of a B-visit, and surviving killing tails

Progress toward WC-118 `DeepTicksSafe`: decompose a visit that dies partway.
While the danger automaton is alive, `visitAux` walks the word emitting
`flipSym (scanMid ..)` cells; once it dies at some cell `y` (danger state 3)
with more word after it, the rest of the word is copied with the first two
remaining cells flipped. Consequently any killing tail of the original word
that lies inside the copied region survives the tick (provided at least two
live cells were emitted before the death), and the tick is safe. The residual
open case of `DeepTicksSafe` is a deep tick whose shortest killing suffix
reaches back before the death point.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

/-- `p` keeps the danger automaton alive from start state `a`: no step dies. -/
def AliveFrom (a : Nat) (p : List Sym) : Prop :=
  ∀ (u : List Sym) (y : Sym) (t : List Sym), p = u ++ y :: t →
    dangerStep (u.foldl dangerStep a) y ≤ 2

theorem scanMids_length (a : Nat) (p : List Sym) :
    (scanMids a p).length = p.length := by
  induction p generalizing a with
  | nil => rfl
  | cons y t ih => simp [scanMids, ih]

/-- One live step on a word with at least two cells. -/
theorem visitAux_cons_cons (a : Nat) (y x : Sym) (s : List Sym)
    (hd : dangerStep a y ≤ 2) :
    visitAux a (y :: x :: s) =
      flipSym (scanMid a y) :: visitAux (dangerStep a y) (x :: s) := by
  by_cases h0 : dangerStep a y = 0
  · simp only [visitAux, h0]
  · by_cases h1 : dangerStep a y = 1
    · simp only [visitAux, h1]
    · have h2 : dangerStep a y = 2 := by omega
      simp only [visitAux, h2]

/-- Alive prefix decomposition: over an alive prefix, with more word after it,
the visit emits the scanned cells and continues in the folded danger state. -/
theorem visitAux_append_alive (a : Nat) (p rest : List Sym) (hr : rest ≠ [])
    (hp : AliveFrom a p) :
    visitAux a (p ++ rest) =
      (scanMids a p).map flipSym ++ visitAux (p.foldl dangerStep a) rest := by
  induction p generalizing a with
  | nil => simp [visitAux, scanMids]
  | cons y t ih =>
    have h0 : dangerStep a y ≤ 2 := hp [] y t (by simp)
    have ht : AliveFrom (dangerStep a y) t := by
      intro u z v huv
      exact hp (y :: u) z v (by simp [huv])
    have hstep : visitAux a ((y :: t) ++ rest) =
        flipSym (scanMid a y) :: visitAux (dangerStep a y) (t ++ rest) := by
      cases rest with
      | nil => exact absurd rfl hr
      | cons x s =>
        cases t with
        | nil => exact visitAux_cons_cons a y x s h0
        | cons y' t' =>
          simp only [List.cons_append]
          exact visitAux_cons_cons a y y' (t' ++ x :: s) h0
    rw [hstep, ih (a := dangerStep a y) ht]
    simp [scanMids, List.map_cons, List.append_assoc]

/-- Deadcopy shape: if the automaton dies on `y` (danger state 3) after an
alive prefix, with at least two cells after `y`, the output is the live outputs
followed by the flipped death cell, the flipped next cell, and the untouched
remaining tail. -/
theorem visitAux_deadcopy_shape (a : Nat) (p : List Sym) (y x : Sym) (t : List Sym)
    (hp : AliveFrom a p) (hd : dangerStep (p.foldl dangerStep a) y = 3) :
    visitAux a (p ++ y :: x :: t) =
      (scanMids a p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep a) y), flipSym x] ++ t := by
  rw [visitAux_append_alive a p (y :: x :: t) (by simp) hp]
  simp only [visitAux, hd]
  simp [List.append_assoc]

/-- A deadcopy tick whose copied tail still ends in a killing suffix (of the
original word) is safe, provided at least two cells were emitted before the
death so the C-visit cannot reach the copied region. -/
theorem not_dangerous_tickWord_of_deadcopy (p : List Sym) (y x : Sym) (t u s : List Sym)
    (hp : AliveFrom 0 p) (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hplen : 2 ≤ p.length) (hs : Kills s) (ht : t = u ++ s) :
    ¬ Dangerous (tickWord (p ++ y :: x :: t)) := by
  have hshape := visitAux_deadcopy_shape 0 p y x t hp hd
  have hO : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have hlen : ((scanMids 0 p).map flipSym).length = p.length := by
      rw [List.length_map, scanMids_length]
    match hO : (scanMids 0 p).map flipSym with
    | [] => simp [hO] at hlen; omega
    | [_] => simp [hO] at hlen; omega
    | o1 :: o2 :: O' => exact ⟨o1, o2, O', rfl⟩
  obtain ⟨o1, o2, O', hO'⟩ := hO
  have hvw : visitWord (p ++ y :: x :: t) =
      o1 :: o2 :: (O' ++ [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t) := by
    unfold visitWord
    rw [hshape, hO']
    simp [List.append_assoc]
  unfold tickWord
  rw [hvw]
  show ¬ Dangerous (cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t)))
  simp only [cStep]
  have hform : s1 :: flipSym o2 :: (O' ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t) =
      (s1 :: flipSym o2 :: (O' ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ u)) ++ s := by
    rw [ht]
    simp [List.append_assoc]
  rw [hform]
  exact hs _

/-- The die-at-end shape: if the automaton dies on the last cell `y` after an
alive prefix, the output ends in `[flipSym (scanLast ..), s2, s2]`; if moreover
the live prefix emitted at least two cells, the tick is safe. (This is the
`extdead` case, already covered by the length-based lemma when the visit
strictly extends; stated here in decomposition form.) -/
theorem visitAux_die_at_end_shape (a : Nat) (p : List Sym) (y : Sym)
    (hp : AliveFrom a p) (hd : dangerStep (p.foldl dangerStep a) y = 3) :
    visitAux a (p ++ [y]) =
      (scanMids a p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep a) y), s2, s2] := by
  rw [visitAux_append_alive a p [y] (by simp) hp]
  simp only [visitAux, hd]

end WilyCoyote.Solved
