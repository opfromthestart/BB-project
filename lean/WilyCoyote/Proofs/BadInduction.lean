import WilyCoyote.Proofs.RefinedResidual
import WilyCoyote.Proofs.Level2Transducer
import WilyCoyote.Proofs.VisitAuxLengthExact
import WilyCoyote.Proofs.VisitWordZeroFree
/-!
# Simultaneous induction for the no-bad-configuration property

`tickIter_safe_of_notBad_le` is the bounded form of the safety
induction in `RefinedResidual` (only `Hbad` at the current index is
used), so safety up to `n` follows from no-bad up to `n`. Combined
with the extendingtick dispatcher this drives the induction proving
`∀ n, ¬ BadConfig (tickIter n)`, hence WC-112.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

open WilyCoyote Sym

theorem tickIter_safe_of_notBad_le (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k)) :
    Counter (tickIter n) ∧ ¬ Dangerous (tickIter n) ∧ tickIter n ≠ [] ∧
      (∃ r, tickIter n = s1 :: r) := by
  induction n with
  | zero =>
    refine ⟨Counter.start, ?_, by simp [tickIter], ⟨[s2, s2], rfl⟩⟩
    simp [tickIter, Dangerous, dangerRun, dangerStep]
  | succ n ih =>
    obtain ⟨hc, hnd, hne, hhead⟩ :=
      ih (fun k hk => Hbad k (Nat.le_trans hk (Nat.le_succ n)))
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
                        apply Hbad n (Nat.le_succ n)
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
                            apply Hbad n (Nat.le_succ n)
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
                  apply Hbad n (Nat.le_succ n)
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
                    | nil => simp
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
                        apply Hbad n (Nat.le_succ n)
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


/-- Length of iterates never drops below 3, given safety up to `n`. -/
theorem tickIter_length_ge_three (n : Nat)
    (hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k)) :
    3 ≤ (tickIter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ih' := ih (fun k hk => hsafe k (Nat.le_trans hk (Nat.le_succ n)))
    have hnd := hsafe n (Nat.le_succ n)
    have hne : tickIter n ≠ [] := by
      intro hnil
      rw [hnil] at ih'
      simp at ih'
    have hstep : (tickIter n).length ≤ (tickIter (n + 1)).length := by
      have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
      rw [h2]
      cases tickWord_length_cases (tickIter n) hne hnd with
      | inl h => omega
      | inr h =>
        cases h with
        | inl h => omega
        | inr h =>
          cases h with
          | inl h => omega
          | inr h => omega
    omega

/-- No iterate equals `[s1, s1, s2]`: its tick is genuinely bad, but
it never occurs on the orbit. Given safety up to `n` (which supplies
head `s1` and zero-freeness via `Counter`), an iterate equal to it
would have a predecessor of length 3 whose tick is `[1,1,2]`; the
length-3 zero-free head-`s1` inputs are enumerated and none maps to
`[1,1,2]` under `tickWord`. -/
theorem tickIter_ne_one_one_two (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k)) :
    tickIter n ≠ [s1, s1, s2] := by
  intro h112
  have hsafe := tickIter_safe_of_notBad_le n Hbad
  obtain ⟨hc, hnd, hne, hhead⟩ := hsafe
  have hz : ∀ z ∈ tickIter n, z ≠ s0 := CounterZeroFree _ hc
  cases n with
  | zero =>
    have e0 : tickIter 0 = [s1, s2, s2] := rfl
    rw [e0] at h112
    have hh := congrArg List.head? (congrArg List.tail h112)
    simp at hh
  | succ n =>
    have ih3 : 3 ≤ (tickIter n).length :=
      tickIter_length_ge_three n
        (fun k hk => (tickIter_safe_of_notBad_le k
          (fun j hj => Hbad j (Nat.le_trans hj
            (Nat.le_trans hk (Nat.le_succ n))))).2.1)
    have hndn := (tickIter_safe_of_notBad_le n
      (fun j hj => Hbad j (Nat.le_trans hj (Nat.le_succ n)))).2.1
    have hnen : tickIter n ≠ [] :=
      (tickIter_safe_of_notBad_le n
        (fun j hj => Hbad j (Nat.le_trans hj (Nat.le_succ n)))).2.2.1
    have h2 : tickIter (n + 1) = tickWord (tickIter n) := rfl
    rw [h2] at h112
    have hlen3 : (tickWord (tickIter n)).length = 3 := by
      rw [h112]; rfl
    cases tickWord_length_cases (tickIter n) hnen hndn with
    | inl h => omega
    | inr h =>
      cases h with
      | inl h => omega
      | inr h =>
        cases h with
        | inl h => omega
        | inr h =>
          obtain ⟨hlenw, -⟩ := h
          have hlenw3 : (tickIter n).length = 3 := by omega
          have hheadn := (tickIter_safe_of_notBad_le n
            (fun j hj => Hbad j (Nat.le_trans hj (Nat.le_succ n)))).2.2.2
          obtain ⟨r, hr⟩ := hheadn
          have hzn : ∀ z ∈ tickIter n, z ≠ s0 :=
            CounterZeroFree _ (tickIter_safe_of_notBad_le n
              (fun j hj => Hbad j
                (Nat.le_trans hj (Nat.le_succ n)))).1
          cases r with
          | nil =>
            have h2 : (tickIter n).length = 1 := by rw [hr]; rfl
            omega
          | cons c2 r1 =>
            cases r1 with
            | nil =>
              have hc2 : c2 ≠ s0 := hzn c2 (by rw [hr]; simp)
              have hlen2 : (tickIter n).length = 2 := by rw [hr]; rfl
              omega
            | cons c3 r2 =>
              have hc2 : c2 ≠ s0 := hzn c2 (by rw [hr]; simp)
              have hc3 : c3 ≠ s0 := hzn c3 (by rw [hr]; simp)
              have hlen2 : (tickIter n).length ≤ 4 := by
                have hh := congrArg List.length hr
                simp only [List.length_cons] at hh
                omega
              have hval : tickIter n = [s1, c2, c3] := by
                cases r2 with
                | nil => rw [hr]
                | cons c4 r3 =>
                  exfalso
                  have hh := congrArg List.length hr
                  simp only [List.length_cons] at hh
                  omega
              rw [hval] at h112
              cases c2 with
              | s0 => exact absurd rfl hc2
              | s1 =>
                cases c3 with
                | s0 => exact absurd rfl hc3
                | s1 => exact absurd h112 (by decide)
                | s2 => exact absurd h112 (by decide)
              | s2 =>
                cases c3 with
                | s0 => exact absurd rfl hc3
                | s1 => exact absurd h112 (by decide)
                | s2 => exact absurd h112 (by decide)

/-- `AliveFrom` is hereditary under prefixes (immediate from the
definition: every decomposition of the prefix extends to one of
the whole word). -/
theorem aliveFrom_of_append_left (a : Nat) (p rest : List Sym)
    (h : AliveFrom a (p ++ rest)) : AliveFrom a p := by
  intro u y t huv
  exact h u y (t ++ rest) (by rw [huv]; simp [List.append_assoc])

set_option maxRecDepth 8192 in
/-- Filter F_ae1: among reachable joint states, `a = 2 ∧ a2 = 1`
only occurs at index ≤ 2. -/
theorem jGood_a2eq1_idx_le_two :
    jGoodList.all (fun s => !(s.1 == 2 && s.2.2.1 == 1) || s.2.2.2.2.2.2.2.2 ≤ 2) =
      true := rfl

/-- Adjusted-end-1 exclusion: an alive, zero-free word with fold 2
and adjusted end 1 has length ≤ 2. -/
theorem ae1_length_le_two (p : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0) (hp : AliveFrom 0 p)
    (hfold : p.foldl dangerStep 0 = 2)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1) :
    p.length ≤ 2 := by
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem _ jGood_init p hz hp
  have hall := jGood_a2eq1_idx_le_two
  rw [List.all_eq_true] at hall
  have h1 := hall _ hmem
  have ha1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 = 2 := by
    rw [jRun_fst]
    exact hfold
  have hidx : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.2 ≤ 2 := by
    have hb1 : ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 == 2) = true := by
      simp [ha1]
    have hb2 : ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 == 1) = true := by
      simp [hae]
    rw [hb1, hb2] at h1
    simp at h1
    exact h1
  rw [jRun_idx_init] at hidx
  omega

/-- Extending step of the ¬Bad induction: if `tickIter n` ends in an
extending tick (alive through its prefix `p` with last cell `y`,
ending step 0, 1, or dies at the last cell), then `tickIter (n+1)`
is not bad, assuming no-bad up to `n`. -/
theorem not_badConfig_tickIter_succ_of_extending (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hext : ∃ p y, tickIter n = p ++ [y] ∧ AliveFrom 0 p ∧
      (dangerStep (p.foldl dangerStep 0) y = 0 ∨
       dangerStep (p.foldl dangerStep 0) y = 1 ∨
       dangerStep (p.foldl dangerStep 0) y = 3)) :
    ¬ BadConfig (tickIter (n + 1)) := by
  obtain ⟨p, y, hw, hp, hd⟩ := hext
  have hsafen := tickIter_safe_of_notBad_le n Hbad
  obtain ⟨hc, hnd, hne, hhead⟩ := hsafen
  have hz : ∀ z ∈ tickIter n, z ≠ s0 := CounterZeroFree _ hc
  have hz_p : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    apply hz z
    rw [hw]
    exact List.mem_append_left [y] hzmem
  have hy : y ≠ s0 := hz y (by rw [hw]; simp)
  have hlen3 : 3 ≤ (tickIter n).length :=
    tickIter_length_ge_three n
      (fun k hk => (tickIter_safe_of_notBad_le k
        (fun j hj => Hbad j (Nat.le_trans hj hk))).2.1)
  have hpne : p ≠ [] := by
    intro hp0
    subst hp0
    simp at hw
    rw [hw] at hlen3
    simp at hlen3
  have h2 : tickIter (n + 1) = tickWord (p ++ [y]) := by rw [← hw]; rfl
  rw [h2]
  have hfold2_of_hd3 : dangerStep (p.foldl dangerStep 0) y = 3 →
      p.foldl dangerStep 0 = 2 ∧ y = s2 := by
    intro hd3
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
  apply not_badConfig_tickWord_of_extending p y hz_p hy hp hpne
  rcases hd with hd | hd | hd
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · obtain ⟨hfold2, hy2⟩ := hfold2_of_hd3 hd
    refine Or.inr (Or.inr ⟨hd, ?_, ?_⟩)
    · intro hp11
      exact tickIter_ne_one_one_two n Hbad (by simp [hw, hp11, hy2])
    · intro hae1
      have hple2 : p.length ≤ 2 := ae1_length_le_two p hz_p hp hfold2 hae1
      have hlenw : (tickIter n).length ≤ 3 := by
        have hh := congrArg List.length hw
        simp only [List.length_append, List.length_cons,
          List.length_nil] at hh
        omega
      have hlenw3 : (tickIter n).length = 3 := by omega
      obtain ⟨r, hr⟩ := hhead
      cases r with
      | nil =>
        have hh : (tickIter n).length = 1 := by rw [hr]; rfl
        omega
      | cons c2 r1 =>
        cases r1 with
        | nil =>
          have hh : (tickIter n).length = 2 := by rw [hr]; rfl
          omega
        | cons c3 r2 =>
          have hc2 : c2 ≠ s0 := hz c2 (by rw [hr]; simp)
          have hc3 : c3 ≠ s0 := hz c3 (by rw [hr]; simp)
          have hval : tickIter n = [s1, c2, c3] := by
            cases r2 with
            | nil => rw [hr]
            | cons c4 r3 =>
              exfalso
              have hh := congrArg List.length hr
              simp only [List.length_cons] at hh
              omega
          rw [hval] at hw
          have hpval : p = [s1, c2] := by
            have hlenp : p.length = 2 := by
              have hh := congrArg List.length hw
              simp only [List.length_append, List.length_cons,
                List.length_nil] at hh
              omega
            cases p with
            | nil => simp at hlenp
            | cons d1 p1 =>
              cases p1 with
              | nil => simp at hlenp
              | cons d2 p2 =>
                cases p2 with
                | nil =>
                  have hd1 : d1 = s1 := by
                    have hh := congrArg List.head? hw
                    simp at hh
                    exact hh.symm
                  have hd2 : d2 = c2 := by
                    have hh := congrArg List.head?
                      (congrArg List.tail hw)
                    simp at hh
                    exact hh.symm
                  rw [hd1, hd2]
                | cons d3 p3 => simp at hlenp
          cases c2 with
          | s0 => exact absurd rfl hc2
          | s1 =>
            cases c3 with
            | s0 => exact absurd rfl hc3
            | s1 =>
              exfalso
              have hyv : y = s1 := by
                rw [hpval] at hw
                have hh := congrArg List.head?
                  (congrArg List.tail (congrArg List.tail hw))
                simp at hh
                exact hh.symm
              subst hyv
              rw [hpval] at hd
              have e2 : List.foldl dangerStep 0 [s1, s1] = 2 := rfl
              have e1 : dangerStep 2 s1 = 0 := rfl
              rw [e2, e1] at hd
              exact absurd hd (by decide)
            | s2 =>
              apply tickIter_ne_one_one_two n Hbad
              rw [hval]
          | s2 =>
            cases c3 with
            | s0 => exact absurd rfl hc3
            | s1 =>
              have e1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                  [s1, s2]).2.2.1 = 2 := by decide
              rw [hpval, e1] at hae1
              exact absurd hae1 (by decide)
            | s2 =>
              have e1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
                  [s1, s2]).2.2.1 = 2 := by decide
              rw [hpval, e1] at hae1
              exact absurd hae1 (by decide)

/-- Pattern-ful deadcopy step, fp1 hit case: a deadcopy tick whose
alive prefix is `[s1, s2] ++ w` with first pattern at index 1 and
a J-hit has non-bad output. -/
theorem not_badConfig_tickWord_of_deadcopy_fp1_hit
    (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s2 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) (s1 :: s2 :: w)).2.2.2.2.2.2.1 =
      true) :
    ¬ BadConfig (tickWord ((s1 :: s2 :: w) ++ y :: x :: t)) :=
  not_badConfig_tickWord_of_fp1miss_hit w y x t hz halive hmiss hdeath hhit

/-- fp1-miss death prefixes of length at least 5 always hit (round 45),
so the fp1 deadcopy step closes for `|w| >= 3` unconditionally. -/
theorem not_badConfig_tickWord_of_deadcopy_fp1_long
    (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s2 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 1 w)
    (hmiss : ∀ pre post, (scanMids 1 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 2) ≠ 3)
    (hlen : 3 ≤ w.length)
    (hdeath : dangerStep ((s1 :: s2 :: w).foldl dangerStep 0) y = 3) :
    ¬ BadConfig (tickWord ((s1 :: s2 :: w) ++ y :: x :: t)) := by
  have hz_w : ∀ z ∈ w, z ≠ s0 := fun z hzmem => hz z (by
    apply List.mem_append_left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzmem))
  exact not_badConfig_tickWord_of_fp1miss_hit w y x t hz halive hmiss hdeath
    (jHit_of_fp1miss_len_ge_five w hz_w halive hmiss hlen)

/-- fp3-miss deadcopy step for `|w| >= 2` (pattern at index 3 with
a long pattern-free tail): output is not bad. -/
theorem not_badConfig_tickWord_of_deadcopy_fp3_long
    (w : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ (s1 :: s1 :: w) ++ y :: x :: t, z ≠ s0)
    (halive : AliveFrom 2 w)
    (hmiss : ∀ pre post, (scanMids 2 w).map flipSym = pre ++ post →
      (pre.foldl dangerStep 1) ≠ 3)
    (hlen : 2 ≤ w.length)
    (hdeath : dangerStep ((s1 :: s1 :: w).foldl dangerStep 0) y = 3) :
    ¬ BadConfig (tickWord ((s1 :: s1 :: w) ++ y :: x :: t)) :=
  not_badConfig_tickWord_of_fp3miss w y x t hz halive hmiss hlen hdeath

/-- Deadcopy step, late-pattern case: a deadcopy tick whose first
pattern sits at index at least 4, with adjusted miss over the
alive prefix, has non-bad output. -/
theorem not_badConfig_tickIter_succ_of_deadcopy_late (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hwn : tickIter n = p ++ y :: x :: t)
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
    ¬ BadConfig (tickIter (n + 1)) := by
  have hsafen := tickIter_safe_of_notBad_le n Hbad
  obtain ⟨hc, hnd, hne, hhead⟩ := hsafen
  have hz : ∀ z ∈ tickIter n, z ≠ s0 := CounterZeroFree _ hc
  have hzfull : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    intro z hzmem
    apply hz z
    rw [hwn]
    exact hzmem
  have h2 : tickIter (n + 1) = tickWord (p ++ y :: x :: t) := by
    rw [← hwn]; rfl
  rw [h2]
  exact not_badConfig_tickWord_of_late_pattern p y x t hzfull hp hd hpat
    hmissAdj

/-- Adj-miss from adjusted end not 3, for the deadcopy step:
if the adjusted fold over the alive prefix misses 3 at its end
state, every prefix of the adjusted live outputs misses 3. -/
theorem adjMiss_of_a2_ne_three' (p : List Sym)
    (ha2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3) :
    ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
  adjMiss_of_a2_ne_three p ha2

/-- Concrete tick shape for the unique fp1 no-hit death prefix
`[s1, s2, s1]`: the output is `[s1, s1, s1]` (the adjusted live
outputs) followed by the copied block `[s1, flipSym x] ++ t`. -/
theorem tickWord_fp1_nohit_shape (x : Sym) (t : List Sym) (hx : x ≠ s0) :
    tickWord ([s1, s2, s1] ++ s2 :: x :: t) =
      [s1, s1, s1] ++ ([s1, flipSym x] ++ t) := by
  have hp : AliveFrom 0 [s1, s2, s1] := by
    intro u y tt huv
    have hlen := congrArg List.length huv
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    cases u with
    | nil =>
      simp at huv
      obtain ⟨rfl, rfl, -⟩ := huv
      decide
    | cons c1 u1 =>
      cases u1 with
      | nil =>
        simp at huv ⊢
        obtain ⟨rfl, rfl, -⟩ := huv
        decide
      | cons c2 u2 =>
        cases u2 with
        | nil =>
          simp at huv ⊢
          obtain ⟨rfl, rfl, rfl, -⟩ := huv
          decide
        | cons c3 u3 =>
          cases u3 with
          | nil =>
            simp at huv ⊢
          | cons c4 u4 =>
            exfalso
            have hh := congrArg List.length huv
            simp only [List.length_cons, List.length_append,
              List.length_nil] at hh
            omega
  have hshape := visitAux_deadcopy_shape 0 [s1, s2, s1] s2 x t hp (by decide)
  show cStep (visitWord _) = _
  rw [show visitWord ([s1, s2, s1] ++ s2 :: x :: t) =
      visitAux 0 ([s1, s2, s1] ++ s2 :: x :: t) from rfl, hshape]
  have houts : (scanMids 0 [s1, s2, s1]).map flipSym = [s2, s2, s1] := rfl
  have hlast : flipSym (scanLast (List.foldl dangerStep 0 [s1, s2, s1]) s2) =
      s1 := rfl
  rw [houts, hlast]
  cases x with
  | s0 => exact absurd rfl hx
  | s1 => rfl
  | s2 => rfl

/-- The adjusted live outputs of `[s1, s1, s1]` miss the danger
state 3 (prefix folds are 1, 2, 0). -/
theorem miss_prefixes_one_one_one :
    ∀ pre post, ([s1, s1, s1] : List Sym) = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 := by
  intro pre post hpre
  have hlen := congrArg List.length hpre
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  cases pre with
  | nil => simp
  | cons c1 pre1 =>
    cases pre1 with
    | nil =>
      simp at hpre ⊢
      obtain rfl := hpre.1
      decide
    | cons c2 pre2 =>
      cases pre2 with
      | nil =>
        simp at hpre ⊢
        obtain ⟨rfl, rfl, -⟩ := hpre
        decide
      | cons c3 pre3 =>
        cases pre3 with
        | nil =>
          simp at hpre ⊢
          obtain ⟨rfl, rfl, rfl, -⟩ := hpre
          decide
        | cons c4 pre4 =>
          exfalso
          have hh := congrArg List.length hpre
          simp only [List.length_cons, List.length_append,
            List.length_nil] at hh
          omega

/-- Witness extraction for the fp1 no-hit shape: if the tick
output `[s1, s1, s1] ++ B` (with `B = [s1, flipSym x] ++ t`) is
bad, the bad witness's death prefix extends the adjusted live
prefix `[s1, s1, s1]` (the inside case contradicts
`miss_prefixes_one_one_one`), yielding a decomposition of `B`
whose witness region fold ends at 2 with no killing suffix. -/
theorem badConfig_fp1_nohit_witness (x : Sym) (t : List Sym)
    (hbad : BadConfig ([s1, s1, s1] ++ ([s1, flipSym x] ++ t))) :
    ∃ bs y'' x'' t'' o1 o2 O'',
      [s1, flipSym x] ++ t = bs ++ y'' :: x'' :: t'' ∧
      (scanMids 0 ([s1, s1, s1] ++ bs)).map flipSym = o1 :: o2 :: O'' ∧
      ((O'' ++
        [flipSym (scanLast (([s1, s1, s1] ++ bs).foldl dangerStep 0) y''),
         flipSym x''] ++ t'').foldl dangerStep
        (dangerStep 1 (flipSym o2))) = 2 ∧
      dangerStep (([s1, s1, s1] ++ bs).foldl dangerStep 0) y'' = 3 ∧
      AliveFrom 0 ([s1, s1, s1] ++ bs) ∧
      (¬ ∃ u s, Kills s ∧ t'' = u ++ s) := by
  obtain ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', hmiss', hreg',
    hnokill'⟩ := hbad
  have heq : [s1, s1, s1] ++ ([s1, flipSym x] ++ t) =
      p' ++ (y' :: x' :: t') := hw'
  rcases (List.append_eq_append_iff.mp heq) with h | h
  · obtain ⟨bs, hp'eq, hB⟩ := h
    refine ⟨bs, y', x', t', o1, o2, O', hB, ?_, ?_, ?_, ?_, hnokill'⟩
    · rw [← hp'eq]
      exact hO'
    · rw [hp'eq] at hreg'
      exact hreg'
    · rw [hp'eq] at hd'
      exact hd'
    · rw [← hp'eq]
      exact halive'
  · exfalso
    obtain ⟨bs, hA, hB⟩ := h
    cases bs with
    | nil =>
      simp only [List.append_nil] at hA
      have hz' : y' = s1 := by
        have e := congrArg List.head? hB
        simp at e
        exact e
      subst hz'
      have hmiss := miss_prefixes_one_one_one p' [] (by
        rw [hA]; simp)
      have hfold : ([s1, s1, s1] : List Sym).foldl dangerStep 0 = 0 := rfl
      have e1 : dangerStep 0 s1 = 1 := rfl
      rw [← hA, hfold, e1] at hd'
      exact absurd hd' (by decide)
    | cons z bs' =>
      have hz' : z = y' := by
        have e := congrArg List.head? hB
        simp at e
        exact e.symm
      have hmiss := miss_prefixes_one_one_one (p' ++ [z]) bs' (by
        rw [hA]
        simp [List.append_assoc])
      have hfold : ((p' ++ [z]).foldl dangerStep 0) =
          dangerStep (p'.foldl dangerStep 0) z := by
        rw [List.foldl_append]
        simp
      rw [hfold, hz'] at hmiss
      exact hmiss hd'

/-- The first two adjusted outputs over `[s1, s1, s1] ++ bs` are
concrete (`[s1, s2]`), so the witness region start state is
`dangerStep 1 (flipSym s2) = 1` regardless of `bs`. -/
theorem outs_prefix_one_one_one (bs : List Sym) :
    ∃ O'', (scanMids 0 ([s1, s1, s1] ++ bs)).map flipSym =
      s2 :: s1 :: O'' := by
  have h : (scanMids 0 ([s1, s1, s1] ++ bs)).map flipSym =
      (scanMids 0 [s1, s1, s1]).map flipSym ++
        (scanMids (List.foldl dangerStep 0 [s1, s1, s1]) bs).map flipSym := by
    rw [scanMids_append, List.map_append]
  have hbase : (scanMids 0 [s1, s1, s1]).map flipSym = [s2, s1, s2] := by
    decide
  rw [hbase] at h
  exact ⟨s2 :: (scanMids (List.foldl dangerStep 0 [s1, s1, s1]) bs).map
    flipSym, by rw [h]; rfl⟩

/-- Conditional fp1 no-hit closer: if no decomposition of the
block `B = [s1, flipSym x] ++ t` carries a witness region fold
ending at 2 with a kill-free tail, the tick output is not bad.
(The orbit satisfies this by the level-2 fold invariant.) -/
theorem not_badConfig_tickWord_fp1_nohit_of_cond (x : Sym) (t : List Sym)
    (hx : x ≠ s0)
    (hwit : ∀ bs y'' x'' t'' o1 o2 O'',
      [s1, flipSym x] ++ t = bs ++ y'' :: x'' :: t'' →
      (scanMids 0 ([s1, s1, s1] ++ bs)).map flipSym = o1 :: o2 :: O'' →
      ((O'' ++
        [flipSym (scanLast (([s1, s1, s1] ++ bs).foldl dangerStep 0) y''),
         flipSym x''] ++ t'').foldl dangerStep
        (dangerStep 1 (flipSym o2))) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s)) :
    ¬ BadConfig (tickWord ([s1, s2, s1] ++ s2 :: x :: t)) := by
  intro hbad
  have hshape := tickWord_fp1_nohit_shape x t hx
  rw [hshape] at hbad
  obtain ⟨bs, y'', x'', t'', o1, o2, O'', hB, hO, hreg, -, -, hnokill⟩ :=
    badConfig_fp1_nohit_witness x t hbad
  exact hnokill (hwit bs y'' x'' t'' o1 o2 O'' hB hO hreg)

/-- Block transducer over the copied block appended to the
adjusted prefix `[s1, s1, s1]`: `f` is the danger fold of
`[s1,s1,s1] ++ bs`, `m` is the fold (from state 1) of the witness
region outputs beyond the first two. -/
abbrev KState := Nat × Nat

def kStep (st : KState) (c : Sym) : KState :=
  (dangerStep st.1 c,
   dangerStep st.2 (flipSym (scanMid st.1 c)))

def kRun (st : KState) (w : List Sym) : KState :=
  w.foldl kStep st

/-- Reachable block-transducer states during a witness over the
fp1 no-hit shape (10 states). -/
def kGoodList : List KState :=
  [(0, 1), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2),
   (3, 3)]

theorem kGood_init : ((0, 1) : KState) ∈ kGoodList :=
  List.mem_cons_self

theorem kStep_mem (st : KState) (hs : st ∈ kGoodList) (c : Sym) :
    kStep st c ∈ kGoodList := by
  have hs' : st = (0, 1) ∨ st = (0, 3) ∨ st = (1, 1) ∨ st = (1, 3) ∨
      st = (2, 2) ∨ st = (2, 3) ∨ st = (3, 0) ∨ st = (3, 1) ∨
      st = (3, 2) ∨ st = (3, 3) := by
    simpa [kGoodList] using hs
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases c <;> decide

/-- Filter: fold state 2 only occurs with mid-state 2 or 3. -/
theorem kGood_f2 :
    kGoodList.all (fun st => !(st.1 == 2) || st.2 == 2 || st.2 == 3) =
      true := rfl

theorem kRun_mem (st : KState) (hs : st ∈ kGoodList) (w : List Sym) :
    kRun st w ∈ kGoodList := by
  induction w generalizing st with
  | nil => exact hs
  | cons c w ih =>
    have h1 : kRun st (c :: w) = kRun (kStep st c) w := rfl
    rw [h1]
    exact ih _ (kStep_mem st hs c)

theorem kRun_fst (st : KState) (w : List Sym) :
    (kRun st w).1 = w.foldl dangerStep st.1 := by
  induction w generalizing st with
  | nil => rfl
  | cons c w ih =>
    have h1 : kRun st (c :: w) = kRun (kStep st c) w := rfl
    rw [h1, ih]
    rfl

/-- The emitted cells of the block run are the flipped scan
outputs of `w` from the fold state. -/
theorem kRun_snd (st : KState) (w : List Sym) :
    (kRun st w).2 = ((scanMids st.1 w).map flipSym).foldl dangerStep st.2 := by
  induction w generalizing st with
  | nil => rfl
  | cons c w ih =>
    have h1 : kRun st (c :: w) = kRun (kStep st c) w := rfl
    have hscan : scanMids st.1 (c :: w) =
        scanMid st.1 c :: scanMids (dangerStep st.1 c) w := rfl
    rw [h1, ih, hscan]
    rfl

/-- The mid-state after the adjusted prefix `[s1, s1, s1]` is 1
(fold of the third output `s2` from `da = 1`). -/
theorem kRun_init_mid :
    (kRun (0, 1) []).2 = 1 := rfl

/-- Collapsed fp1 no-hit closer: over a zero-free block, a bad
witness forces the block fold to 2 at the death split with next
cell `s2` (death step `ds 2 s2 = 3` is the only zero-free death
at fold 2, and the K-filter gives mid-state 2 there), reducing
the witness region to a fold from state 2. -/
theorem not_badConfig_tickWord_fp1_nohit_collapsed (x : Sym) (t : List Sym)
    (hx : x ≠ s0) (hzt : ∀ z ∈ t, z ≠ s0)
    (hcond : ∀ bs x'' t'',
      [s1, flipSym x] ++ t = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s)) :
    ¬ BadConfig (tickWord ([s1, s2, s1] ++ s2 :: x :: t)) := by
  intro hbad
  have hshape := tickWord_fp1_nohit_shape x t hx
  rw [hshape] at hbad
  obtain ⟨bs, y'', x'', t'', o1, o2, O'', hB, hO, hreg, hd3, halive'', hnokill⟩ :=
    badConfig_fp1_nohit_witness x t hbad
  -- zero-freeness of bs and cells
  have hzB : ∀ z ∈ [s1, flipSym x] ++ t, z ≠ s0 := by
    intro z hzmem
    simp only [List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hzmem
    rcases hzmem with (rfl | rfl) | hz2
    · simp
    · cases x with
      | s0 => exact absurd rfl hx
      | s1 => decide
      | s2 => decide
    · exact hzt z hz2
  have hz_bs : ∀ z ∈ bs, z ≠ s0 := by
    intro z hzmem
    apply hzB z
    rw [hB]
    exact List.mem_append_left _ hzmem
  have hy'' : y'' ≠ s0 := hzB y'' (by
    rw [hB]
    exact List.mem_append_right bs (by simp))
  have hx'' : x'' ≠ s0 := hzB x'' (by
    rw [hB]
    exact List.mem_append_right bs (by simp))
  -- K-state at bs
  have hkmem : kRun ((0, 1) : KState) bs ∈ kGoodList :=
    kRun_mem _ kGood_init bs
  have hfoldadj : ([s1, s1, s1] : List Sym).foldl dangerStep 0 = 0 := rfl
  have hf : (([s1, s1, s1] ++ bs).foldl dangerStep 0) = (kRun ((0, 1) : KState) bs).1 := by
    rw [List.foldl_append, hfoldadj]
    exact (kRun_fst (0, 1) bs).symm
  have hf2 : (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 := by
    have hle : (([s1, s1, s1] ++ bs).foldl dangerStep 0) ≤ 2 :=
      fold_le_two_of_alive _ 0 (by decide) halive''
    have hdisj : (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 0 ∨
        (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 1 ∨
        (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 := by omega
    rcases hdisj with h | h | h
    · rw [h] at hd3
      cases y'' with
      | s0 => exact absurd rfl hy''
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd3
        exact absurd hd3 (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd3
        exact absurd hd3 (by decide)
    · rw [h] at hd3
      cases y'' with
      | s0 => exact absurd rfl hy''
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd3
        exact absurd hd3 (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd3
        exact absurd hd3 (by decide)
    · exact h
  have hy2 : y'' = s2 := by
    rw [hf2] at hd3
    cases y'' with
    | s0 => exact absurd rfl hy''
    | s1 =>
      have e : dangerStep 2 s1 = 0 := rfl
      rw [e] at hd3
      exact absurd hd3 (by decide)
    | s2 => rfl
  subst hy2
  -- outs decomposition via scanMids_append
  have houtsapp : (scanMids 0 ([s1, s1, s1] ++ bs)).map flipSym =
      [s2, s1, s2] ++ (scanMids 0 bs).map flipSym := by
    rw [scanMids_append, List.map_append]
    have hbase : (scanMids 0 [s1, s1, s1]).map flipSym = [s2, s1, s2] := by
      decide
    rw [hbase, hfoldadj]
  rw [houtsapp] at hO
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hO
  obtain ⟨ho1, ho2, hOeq2⟩ := hO
  subst ho1
  subst ho2
  subst hOeq2
  -- reg fold splits at O''
  have hda : dangerStep 1 (flipSym s1) = 1 := by decide
  rw [hda] at hreg
  have hmidfold : ((s2 :: (scanMids 0 bs).map flipSym).foldl dangerStep 1) =
      (kRun ((0, 1) : KState) bs).2 := by
    have hscan0 : ((scanMids 0 bs).map flipSym).foldl dangerStep 1 =
        (kRun ((0, 1) : KState) bs).2 :=
      (kRun_snd ((0, 1) : KState) bs).symm
    have e1 : dangerStep 1 s2 = 1 := rfl
    show (s2 :: (scanMids 0 bs).map flipSym).foldl dangerStep 1 = _
    simp only [List.foldl_cons]
    rw [e1]
    exact hscan0
  have hregsplit : ((([flipSym (scanLast (([s1, s1, s1] ++ bs).foldl dangerStep 0) s2),
        flipSym x''] ++ t'')).foldl dangerStep (kRun ((0, 1) : KState) bs).2) = 2 := by
    have h1 := hreg
    rw [List.append_assoc, List.foldl_append, hmidfold] at h1
    exact h1
  have hm23 : (kRun ((0, 1) : KState) bs).2 = 2 ∨
      (kRun ((0, 1) : KState) bs).2 = 3 := by
    have hall := kGood_f2
    rw [List.all_eq_true] at hall
    have h1 := hall _ hkmem
    have hf2k : (kRun ((0, 1) : KState) bs).1 = 2 := by rw [← hf]; exact hf2
    have hb1 : ((kRun ((0, 1) : KState) bs).1 == 2) = true := by simp [hf2k]
    rw [hb1] at h1
    simp at h1
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hm23 with hm2 | hm3
  · -- reg from 2 over [s1, flip x''] ++ t'' : apply hcond
    rw [hm2] at hregsplit
    have hreg := hregsplit
    have hscanlast : flipSym (scanLast (([s1, s1, s1] ++ bs).foldl dangerStep 0) s2) =
        s1 := by
      rw [hf2]
      decide
    rw [hscanlast] at hreg
    have hreg2 : (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 := by
      have e : ([s1, flipSym x''] ++ t'') = (s1 :: flipSym x'' :: t'') := rfl
      rw [← e]
      exact hreg
    exact hnokill (hcond bs x'' t'' hB hf2 hreg2)
  · -- reg from 3 is 3
    rw [hm3] at hregsplit
    rw [dangerFold_three] at hregsplit
    exact absurd hregsplit (by decide)

/-- Simultaneous-induction skeleton: assuming no-bad up to `n`
and the deadcopy residue (non-badness of the tick output under
any deadcopy decomposition of `tickIter n`), the successor is
not bad. Extending ticks close unconditionally by the round-48
dispatcher; the deadcopy residue is the interface for the
pattern dispatch (fp1-long/fp3-long/late-pattern closers and
the fp1-nohit/fp3-short/small residues). -/
theorem notBad_succ_of_deadcopy_residue (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hres : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      ¬ BadConfig (tickWord (tickIter n))) :
    ¬ BadConfig (tickIter (n + 1)) := by
  have hsafen := tickIter_safe_of_notBad_le n Hbad
  obtain ⟨hc, hnd, hne, hhead⟩ := hsafen
  cases visitAux_length_cases 0 (tickIter n) hne with
  | inl h1 =>
    obtain ⟨halive, hfold, -⟩ := h1
    obtain ⟨p, y, hw⟩ := exists_append_singleton (tickIter n) hne
    exact not_badConfig_tickIter_succ_of_extending n Hbad
      ⟨p, y, hw, aliveFrom_of_append_left 0 p [y] (hw ▸ halive),
       Or.inl (by
         have h2 : dangerStep (p.foldl dangerStep 0) y = 0 := by
           have hfa : (p ++ [y]).foldl dangerStep 0 =
               dangerStep (p.foldl dangerStep 0) y := by
             rw [List.foldl_append]; rfl
           rw [← hfa, ← hw]
           exact hfold
         exact h2)⟩
  | inr hrest =>
    cases hrest with
    | inl h2 =>
      obtain ⟨halive, hfold, -⟩ := h2
      obtain ⟨p, y, hw⟩ := exists_append_singleton (tickIter n) hne
      exact not_badConfig_tickIter_succ_of_extending n Hbad
        ⟨p, y, hw, aliveFrom_of_append_left 0 p [y] (hw ▸ halive),
         Or.inr (Or.inl (by
           have hfa : (p ++ [y]).foldl dangerStep 0 =
               dangerStep (p.foldl dangerStep 0) y := by
             rw [List.foldl_append]; rfl
           rw [← hfa, ← hw]
           exact hfold))⟩
    | inr hrest2 =>
      cases hrest2 with
      | inl h3 =>
        obtain ⟨halive, hfold, -⟩ := h3
        exact absurd hfold hnd
      | inr hrest3 =>
        cases hrest3 with
        | inl h4 =>
          obtain ⟨p, y, hw, hp, hd, -⟩ := h4
          exact not_badConfig_tickIter_succ_of_extending n Hbad
            ⟨p, y, hw, hp, Or.inr (Or.inr hd)⟩
        | inr h5 =>
          obtain ⟨p, y, x, t, hw, hp, hd, -⟩ := h5
          exact hres p y x t hw hp hd

/-- Bounded induction step: no-bad up to `n` plus the deadcopy
residue at every `n` gives `∀ n, ¬ BadConfig (tickIter n)`. -/
theorem notBad_all_of_hbad_step
    (hstep : ∀ (n : Nat), (∀ k, k ≤ n → ¬ BadConfig (tickIter k)) →
      ¬ BadConfig (tickIter (n + 1))) :
    ∀ n, ¬ BadConfig (tickIter n) := by
  have hbound : ∀ n k, k ≤ n → ¬ BadConfig (tickIter k) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this
      exact not_badConfig_start
    | succ n ih =>
      intro k hk
      cases Nat.eq_or_lt_of_le hk with
      | inl hkk =>
        subst hkk
        exact hstep n (fun j hj => ih j hj)
      | inr hlt =>
        exact ih k (by omega)
  intro n
  exact hbound n n (Nat.le_refl n)

/-- Free4 deadcopy closer, adjusted-end-2 case: a deadcopy tick
whose alive prefix `p` has folding death (fold 2, death cell)
and adjusted end 2 has a J-hit (filter F2: `a = 2`, `a2 = 2`,
`ph = 2`), hence a non-bad output. -/
theorem not_badConfig_tickWord_of_deadcopy_ae2
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2) :
    ¬ BadConfig (tickWord (p ++ y :: x :: t)) := by
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  -- hit via F2
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem _ jGood_init p hz_p hp
  have ha : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 = 2 := by
    rw [jRun_fst]
    exact hfold2
  have hph : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.1 = 2 := by
    rw [jRun_ph_init]
    omega
  have hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true :=
    jHit_of_fst_eq_two_snd_eq_two _ hmem ha hae2 hph
  -- adj-miss from ae = 2 ≠ 3
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p (by rw [hae2]; decide)
  -- tick shape: adjlive ++ R
  obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    have hshape := visitAux_deadcopy_shape 0 p s2 x t hp hd
    have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
      rw [hp_eq]
      exact ⟨flipSym (scanMid 0 u),
        flipSym (scanMid (dangerStep 0 u) v),
        (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym, rfl⟩
    obtain ⟨o1, o2, O', hO⟩ := houts
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
      rw [hp_eq, jAdjLive_init]
      have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u) v)) = flipSym o2 := by
        have e := congrArg List.tail hO2
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        have e2 := congrArg List.head? e
        simp at e2
        exact congrArg flipSym e2
      have hoO : (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym = O' := by
        have e := congrArg List.tail (congrArg List.tail hO2)
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        exact e
      rw [ho2, hoO]
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  exact not_badConfig_of_jHit_core p (p ++ s2 :: x :: t)
    ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)
    hz_p hhit hmissAdj hTw

/-- First hitting cell of the danger fold: if the fold of `A`
from state `a ≠ 3` ends at 3, some cell steps to 3 and every
earlier cell misses. -/
theorem exists_first_fold_three_gen : ∀ (a : Nat), a ≠ 3 → ∀ (A : List Sym),
    A.foldl dangerStep a = 3 →
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep a) z = 3 ∧
      (∀ u v w, A = u ++ v :: w →
        dangerStep (u.foldl dangerStep a) v = 3 → pre.length ≤ u.length) := by
  intro a ha A
  induction A generalizing a with
  | nil =>
    intro hA
    simp only [List.foldl_nil] at hA
    exact absurd hA ha
  | cons c A ih =>
    intro hA
    by_cases hc : dangerStep a c = 3
    · refine ⟨[], c, A, by simp, by simpa using hc, ?_⟩
      intro u v w huv _
      simp
    · have hA' : A.foldl dangerStep (dangerStep a c) = 3 := hA
      obtain ⟨pre, z, post, hAeq, hz3, hmin⟩ :=
        ih (dangerStep a c) hc hA'
      refine ⟨c :: pre, z, post, by simp [hAeq], ?_, ?_⟩
      · have hfold : ((c :: pre).foldl dangerStep a) =
            pre.foldl dangerStep (dangerStep a c) := rfl
        rw [hfold]
        exact hz3
      · intro u v w huv hv3
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at huv
          obtain ⟨hvc, -⟩ := huv
          subst hvc
          simp at hv3
          rw [hv3] at hc
          exact absurd rfl hc
        | cons c1 u1 =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨hcc, huv⟩ := huv
          subst hcc
          have hv3' : dangerStep (u1.foldl dangerStep (dangerStep a c)) v = 3 := hv3
          have hle := hmin u1 v w huv hv3'
          simp
          omega

theorem exists_first_fold_three (A : List Sym)
    (hA : A.foldl dangerStep 0 = 3) :
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep 0) z = 3 ∧
      (∀ u v w, A = u ++ v :: w →
        dangerStep (u.foldl dangerStep 0) v = 3 → pre.length ≤ u.length) :=
  exists_first_fold_three_gen 0 (by decide) A hA


/-- Fold-three-prefix closer: if `Tw = A ++ B` and the danger
fold over `A` hits 3 at a first cell `pre ++ [z]`, then `Tw` is
not bad, provided the remaining witness case `p' = pre` (death
exactly at the hitting cell) has region ≠ 2 or a killing suffix.
Extending and later-death witnesses contradict their own
aliveness at the hitting cell. -/
theorem not_badConfig_of_fold_three_prefix (A B Tw : List Sym)
    (hTw : Tw = A ++ B)
    (hfoldA : (A.foldl dangerStep 0) = 3)
    (hreg : ∀ (pre : List Sym) (z : Sym) (post : List Sym)
      (o1 o2 : Sym) (O' : List Sym),
      A = pre ++ z :: post →
      dangerStep (pre.foldl dangerStep 0) z = 3 →
      (∀ u v w, A = u ++ v :: w →
        dangerStep (u.foldl dangerStep 0) v = 3 → pre.length ≤ u.length) →
      (scanMids 0 pre).map flipSym = o1 :: o2 :: O' →
      ∀ (x' : Sym) (t' : List Sym), post ++ B = x' :: t' →
        (((O' ++
          [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x'] ++
            t').foldl dangerStep (dangerStep 1 (flipSym o2))) ≠ 2 ∨
          (∃ u s, Kills s ∧ t' = u ++ s))) :
    ¬ BadConfig Tw := by
  obtain ⟨pre, z, post, hAeq, hz3, hmin⟩ := exists_first_fold_three A hfoldA
  rintro ⟨p', y', x', t', o1, o2, O', hw', halive', hd', hO', -, hreg', hnokill'⟩
  rw [hTw] at hw'
  have heq : A ++ B = p' ++ (y' :: x' :: t') := hw'
  rcases (List.append_eq_append_iff.mp heq) with h | h
  · -- death prefix extends A: hitting cell lies inside p', contra aliveness
    exfalso
    obtain ⟨bs, hp'eq, -⟩ := h
    have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
      halive' pre z (post ++ bs) (by
        rw [hp'eq, hAeq]
        simp [List.append_assoc])
    omega
  · obtain ⟨bs, hAeq2, hBeq⟩ := h
    cases bs with
    | nil =>
      simp only [List.append_nil] at hAeq2
      -- p' = A: hitting cell inside p', contra aliveness
      exfalso
      have hle : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
        halive' pre z post (by rw [← hAeq2]; exact hAeq)
      omega
    | cons z0 bs' =>
      -- A = p' ++ z0 :: bs', B = z0'... death cell y' = z0
      have hyz0 : y' = z0 := by
        have e := congrArg List.head? hBeq
        simp at e
        exact e
      -- hd' is a hit at position |p'|; minimality: |pre| ≤ |p'|
      have hhitp' : dangerStep (p'.foldl dangerStep 0) y' = 3 := hd'
      have hAeqp' : A = p' ++ y' :: bs' := by
        rw [hAeq2, hyz0]
      have hle := hmin p' y' bs' hAeqp' hhitp'
      -- case |p'| = |pre|: p' = pre, death at the hitting cell: use hreg
      have h1 : pre ++ z :: post = p' ++ y' :: bs' := by
        rw [← hAeq, ← hAeqp']
      rcases (List.append_eq_append_iff.mp h1) with h | h
      · -- p' = pre ++ bs1, z :: post = bs1 ++ (y' :: bs')
        obtain ⟨bs1, hp'eq, hzeq⟩ := h
        cases bs1 with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hp'eq hzeq
          have hyz : y' = z := by
            have e := congrArg List.head? hzeq
            simp at e
            exact e.symm
          have heq2 : (pre ++ z :: post) ++ B = pre ++ z :: x' :: t' := by
            calc (pre ++ z :: post) ++ B = A ++ B := by rw [← hAeq]
            _ = p' ++ y' :: x' :: t' := heq
            _ = pre ++ z :: x' :: t' := by rw [hp'eq, hyz]
          have hpostB : post ++ B = x' :: t' := by
            have e2 : pre ++ (z :: (post ++ B)) = pre ++ z :: x' :: t' := by
              rwa [List.append_assoc] at heq2
            have e3 := congrArg (List.drop pre.length) e2
            simp at e3
            exact e3
          rw [hp'eq, hyz] at hreg'
          rw [hp'eq] at hO'
          rcases hreg pre z post o1 o2 O' hAeq hz3 hmin hO' x' t' hpostB with
            hne | hkill
          · exact hne hreg'
          · exact hnokill' hkill
        | cons c1 bs2 =>
          exfalso
          have hzc1 : z = c1 := by
            have e := congrArg List.head? hzeq
            simp at e
            exact e
          subst hzc1
          have hle2 : dangerStep (pre.foldl dangerStep 0) z ≤ 2 :=
            halive' pre z bs2 hp'eq
          omega
      · -- pre = p' ++ bs1, y' :: bs' = bs1 ++ (z :: post)
        obtain ⟨bs1, hpreq, hzeq⟩ := h
        cases bs1 with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hpreq hzeq
          have hyz : y' = z := by
            have e := congrArg List.head? hzeq
            simp at e
            exact e
          have heq2 : (pre ++ z :: post) ++ B = pre ++ z :: x' :: t' := by
            calc (pre ++ z :: post) ++ B = A ++ B := by rw [← hAeq]
            _ = p' ++ y' :: x' :: t' := heq
            _ = pre ++ z :: x' :: t' := by rw [← hpreq, hyz]
          have hpostB : post ++ B = x' :: t' := by
            have e2 : pre ++ (z :: (post ++ B)) = pre ++ z :: x' :: t' := by
              rwa [List.append_assoc] at heq2
            have e3 := congrArg (List.drop pre.length) e2
            simp at e3
            exact e3
          rw [← hpreq, hyz] at hreg'
          rw [← hpreq] at hO'
          rcases hreg pre z post o1 o2 O' hAeq hz3 hmin hO' x' t' hpostB with
            hne | hkill
          · exact hne hreg'
          · exact hnokill' hkill
        | cons c1 bs2 =>
          exfalso
          have hlenpre : pre.length = p'.length + bs2.length + 1 := by
            have h2 := congrArg List.length hpreq
            simp only [List.length_append, List.length_cons] at h2
            omega
          omega
/-- Free4 deadcopy closer, adjusted-end-3 case (conditional):
a deadcopy tick whose alive prefix `p` has folding death and
adjusted end 3 has a non-bad output provided the first-hit
region condition `hreg` (region fold ≠ 2 or a killing suffix).
Census: on the orbit `hreg` holds via reg = 3 always. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3)
    (hreg : ∀ (pre : List Sym) (z : Sym) (post : List Sym)
      (o1 o2 : Sym) (O' : List Sym),
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post →
      dangerStep (pre.foldl dangerStep 0) z = 3 →
      (∀ u v w, jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = u ++ v :: w →
        dangerStep (u.foldl dangerStep 0) v = 3 → pre.length ≤ u.length) →
      (scanMids 0 pre).map flipSym = o1 :: o2 :: O' →
      ∀ (x' : Sym) (t' : List Sym),
        post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) =
          x' :: t' →
        (((O' ++
          [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x'] ++
            t').foldl dangerStep (dangerStep 1 (flipSym o2))) ≠ 2 ∨
          (∃ u s, Kills s ∧ t' = u ++ s))) :
    ¬ BadConfig (tickWord (p ++ y :: x :: t)) := by
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    have hshape := visitAux_deadcopy_shape 0 p s2 x t hp hd
    have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
      rw [hp_eq]
      exact ⟨flipSym (scanMid 0 u),
        flipSym (scanMid (dangerStep 0 u) v),
        (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym, rfl⟩
    obtain ⟨o1, o2, O', hO⟩ := houts
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
      rw [hp_eq, jAdjLive_init]
      have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u) v)) = flipSym o2 := by
        have e := congrArg List.tail hO2
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        have e2 := congrArg List.head? e
        simp at e2
        exact congrArg flipSym e2
      have hoO : (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym = O' := by
        have e := congrArg List.tail (congrArg List.tail hO2)
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        exact e
      rw [ho2, hoO]
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  have hfoldA : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
      dangerStep 0 = 3 := by
    have h2 := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) p
    rw [← h2]
    exact hae3
  exact not_badConfig_of_fold_three_prefix _ _ _
    hTw hfoldA hreg

set_option maxRecDepth 8192 in
/-- Filter F_ae3free on reachable J states: a death state
(`a = 2`) with no first pattern yet (`fp = 0`) after at least
5 cells has adjusted end 3. -/
theorem jGood_ae3_of_fp0_idx : jGoodList.all (fun s =>
    !(s.1 == 2 && s.2.2.2.2.2.2.2.1 == 0 &&
      (5 ≤ s.2.2.2.2.2.2.2.2)) ||
      s.2.2.1 == 3) = true := rfl

/-- Pattern-free death prefixes of length at least 5 have
adjusted end 3 (word census: |p| ≥ 5 pattern-free death
prefixes are exactly the ae=3 family). -/
theorem ae_eq_three_of_fp0_death (p : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hfold2 : p.foldl dangerStep 0 = 2)
    (hfp0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.1 = 0)
    (hlen5 : 5 ≤ p.length) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 := by
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem _ jGood_init p hz hp
  have hall := List.all_eq_true.mp jGood_ae3_of_fp0_idx _ hmem
  have ha : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 = 2 := by
    rw [jRun_fst]
    exact hfold2
  have hidx : 5 ≤ (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.2 := by
    rw [jRun_idx_init]
    omega
  simp only [ha, hfp0, hidx, beq_iff_eq] at hall
  simp at hall
  exact hall
/-- Collapsed fp1-nohit condition for tails ending in `[s2,s2]`:
splits whose remaining tail `t''` has length at least 2 end in
`[s2,s2]` and hence kill; the at most two short splits
(`|t''| ≤ 1`) are discharged by the two hypotheses. -/
theorem collapsed_ok_of_tail_ends_s2s2 (x : Sym) (t0 : List Sym)
    (hshort : ∀ (bs : List Sym) (x'' : Sym) (t'' : List Sym),
      ((s1 :: flipSym x :: (t0 ++ [s2, s2])) = bs ++ s2 :: x'' :: t'') →
      t''.length ≤ 1 →
      ((([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
        (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
        (∃ u s, Kills s ∧ t'' = u ++ s))) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ [s2, s2]))) = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  intro bs x'' t'' hB hfold hreg
  by_cases hlen : t''.length ≤ 1
  · exact hshort bs x'' t'' hB hlen hfold hreg
  · -- |t''| ≥ 2 and t'' is a suffix of t0 ++ [s2,s2]: ends [s2,s2]
    have hlenB := congrArg List.length hB
    simp only [List.length_append, List.length_cons, List.length_nil] at hlenB
    have hdrop : t'' = (t0 ++ [s2, s2]).drop (bs.length) := by
      have e1 : ((s1 :: flipSym x :: (t0 ++ [s2, s2]))).drop (bs.length + 2) =
          t'' := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2]))).drop (bs.length + 2) = t''
        rw [hB]
        simp [List.drop_append]
      have e2 : ((s1 :: flipSym x :: (t0 ++ [s2, s2]))).drop (bs.length + 2) =
          (t0 ++ [s2, s2]).drop bs.length := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2]))).drop (bs.length + 2) = _
        rw [List.drop_append]
        simp
      rw [← e1, e2]
    have hkle : bs.length ≤ t0.length := by omega
    have ht'' : t'' = t0.drop bs.length ++ [s2, s2] := by
      rw [hdrop, List.drop_append_of_le_length hkle]
    refine ⟨[], t'', ?_, by simp⟩
    rw [ht'']
    exact kills_ends_s2s2_2 _
/-- Unconditional collapsed fp1-nohit condition for tails
ending in `[s2,s2]`: long splits kill; short splits have
region fold ≠ 2 by direct computation (the only reg-2 short
case would need the block to end in `[s2,s1]`, contradicting
the `[s2,s2]` ending). -/
theorem collapsed_ok_of_tail_ends_s2s2' (x : Sym) (t0 : List Sym) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ [s2, s2]))) = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  apply collapsed_ok_of_tail_ends_s2s2
  intro bs x'' t'' hB hlen hfold hreg
  have hlast : ([s1, flipSym x] ++ (t0 ++ [s2, s2])).getLast? = some s2 := by
    rw [List.getLast?_append, List.getLast?_append]
    simp [List.getLast?_cons]
  have hsplit : bs ++ s2 :: x'' :: t'' =
      [s1, flipSym x] ++ (t0 ++ [s2, s2]) := hB.symm
  cases ht'' : t'' with
  | nil =>
    -- x'' is the last cell of the block, hence s2; reg computes to 1
    have hx2 : x'' = s2 := by
      have e := congrArg List.getLast? hsplit
      rw [hlast, ht''] at e
      simp at e
      exact e
    subst hx2
    simp at hreg
    rw [ht''] at hreg
    exact absurd hreg (by decide)
  | cons c t1 =>
    cases t1 with
    | nil =>
      -- t'' = [c]; c is the last cell, hence s2
      have hc2 : c = s2 := by
        have e := congrArg List.getLast? hsplit
        rw [hlast, ht''] at e
        simp at e
        exact e
      subst hc2
      rw [ht''] at hreg
      cases x'' <;> exact absurd hreg (by decide)
    | cons c2 t2 =>
      rw [ht''] at hlen
      simp only [List.length_cons] at hlen
      omega

/-- Deadcopy ticks copy the tail verbatim after the adjusted
live outputs, so a two-cell tail ending is preserved by the
tick (the endings invariant for the orbit induction). -/
theorem tickWord_ends_of_deadcopy (p : List Sym) (y x a b : Sym)
    (t0 : List Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length) :
    ∃ u, tickWord (p ++ y :: x :: (t0 ++ [a, b])) = u ++ [a, b] := by
  obtain ⟨u1, v, t1, hp_eq⟩ : ∃ u v t1, p = u :: v :: t1 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t1).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  refine ⟨s1 :: flipSym o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t0), ?_⟩
  unfold tickWord
  rw [show visitWord (p ++ y :: x :: (t0 ++ [a, b])) =
      visitAux 0 (p ++ y :: x :: (t0 ++ [a, b])) from rfl,
    visitAux_deadcopy_shape 0 p y x (t0 ++ [a, b]) hp hd, hO]
  show cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++
      (t0 ++ [a, b]))) = _
  show s1 :: flipSym o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++
      (t0 ++ [a, b])) = _
  simp [List.append_assoc]

/-- `[s2,s1,s1]` kills: its fold function avoids 2. -/
theorem kills_two_one_one : Kills [s2, s1, s1] := by
  rw [kills_iff2]
  intro n hn
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Killing suffixes propagate to the left: if `s` kills then
so does any `u ++ s`. -/
theorem kills_append_right (s : List Sym) (hs : Kills s) (u : List Sym) :
    Kills (u ++ s) := by
  rw [kills_iff2] at hs ⊢
  intro n hn
  rw [List.foldl_append]
  exact hs _ (dangerFold_le_three_from2 u n hn)

/-- Collapsed fp1-nohit condition for tails ending in
`[s2,s1,s1]`: splits with `|t''| ≥ 3` kill (the suffix ends in
the killing word `[s2,s1,s1]`); short splits contradict the
region fold by computation against the `[s1,s1]` ending. -/
theorem collapsed_ok_of_tail_ends_two_one_one (x : Sym) (t0 : List Sym) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ [s2, s1, s1]))) = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  intro bs x'' t'' hB hfold hreg
  have hB' : (s1 :: flipSym x :: (t0 ++ [s2, s1, s1])) =
      bs ++ s2 :: x'' :: t'' := hB
  have hlenB := congrArg List.length hB'
  simp only [List.length_append, List.length_cons, List.length_nil] at hlenB
  by_cases hlen : t''.length ≤ 2
  · -- short splits: the last two cells of the block are [s1,s1]
    have hdrop2 : ((bs ++ s2 :: x'' :: t'')).drop
        ((bs ++ s2 :: x'' :: t'').length - 2) = [s1, s1] := by
      have h3 : (s1 :: flipSym x :: (t0 ++ [s2, s1, s1])) =
          (s1 :: flipSym x :: t0 ++ [s2]) ++ [s1, s1] := by
        simp [List.append_assoc]
      have h4 : ((s1 :: flipSym x :: (t0 ++ [s2, s1, s1]))).drop
          (((s1 :: flipSym x :: (t0 ++ [s2, s1, s1]))).length - 2) =
          [s1, s1] := by
        rw [h3, List.drop_append_of_le_length (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)]
        have hlen2 : ((s1 :: flipSym x :: t0 ++ [s2]) ++ [s1, s1]).length - 2 =
            (s1 :: flipSym x :: t0 ++ [s2]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hlen2, List.drop_length, List.nil_append]
      rwa [hB'] at h4
    have hidx : (bs ++ s2 :: x'' :: t'').length - 2 =
        bs.length + t''.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hidx] at hdrop2
    rw [← List.drop_drop, List.drop_left] at hdrop2
    cases ht'' : t'' with
    | nil =>
      rw [ht''] at hdrop2
      have hcc : ([s2, x''] : List Sym) = [s1, s1] := hdrop2
      have hcc2 : s2 = s1 := congrArg List.head! hcc
      simp at hcc2
    | cons c1 t1 =>
      cases t1 with
      | nil =>
        rw [ht''] at hdrop2
        have hcc : ([x'', c1] : List Sym) = [s1, s1] := hdrop2
        simp only [List.cons.injEq] at hcc
        obtain ⟨rfl, rfl, -⟩ := hcc
        rw [ht''] at hreg
        exact absurd hreg (by decide)
      | cons c2 t2 =>
        cases t2 with
        | nil =>
          rw [ht''] at hdrop2
          have hcc : ([c1, c2] : List Sym) = [s1, s1] := hdrop2
          simp only [List.cons.injEq] at hcc
          obtain ⟨rfl, rfl, -⟩ := hcc
          rw [ht''] at hreg
          cases x'' <;> exact absurd hreg (by decide)
        | cons c3 t3 =>
          rw [ht''] at hlen
          simp at hlen
  · -- long splits: t'' ends in [s2,s1,s1], hence kills
    have hdrop : t'' = (t0 ++ [s2, s1, s1]).drop bs.length := by
      have e1 : ((s1 :: flipSym x :: (t0 ++ [s2, s1, s1]))).drop
          (bs.length + 2) = t'' := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s1, s1]))).drop
            (bs.length + 2) = t''
        rw [hB]
        simp [List.drop_append]
      have e2 : ((s1 :: flipSym x :: (t0 ++ [s2, s1, s1]))).drop
          (bs.length + 2) =
          (t0 ++ [s2, s1, s1]).drop bs.length := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s1, s1]))).drop
            (bs.length + 2) = _
        rw [List.drop_append]
        simp
      rw [← e1, e2]
    have hkle : bs.length ≤ t0.length := by omega
    have ht'' : t'' = t0.drop bs.length ++ [s2, s1, s1] := by
      rw [hdrop, List.drop_append_of_le_length hkle]
    refine ⟨[], t'', ?_, by simp⟩
    rw [ht'']
    exact kills_append_right _ kills_two_one_one _

/-- `[s2,s2,s1,s1,s1]` kills: its fold function avoids 2. -/
theorem kills_two_two_one_one_one : Kills [s2, s2, s1, s1, s1] := by
  rw [kills_iff2]
  intro n hn
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Collapsed fp1-nohit condition for tails ending in
`[s2,s2,s1,s1,s1]`: long splits kill; short splits are
vacuous or contradict the region fold against the ending. -/
theorem collapsed_ok_of_tail_ends_22111 (x : Sym) (t0 : List Sym) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s1, s1]))) =
        bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  intro bs x'' t'' hB hfold hreg
  have hB' : (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1])) =
      bs ++ s2 :: x'' :: t'' := hB
  have hlenB := congrArg List.length hB'
  simp only [List.length_append, List.length_cons, List.length_nil] at hlenB
  by_cases hlen : t''.length ≤ 4
  · -- ending extractions: last 2, 3, 4 cells of the block
    have hdrop2 : ((bs ++ s2 :: x'' :: t'')).drop
        ((bs ++ s2 :: x'' :: t'').length - 2) = [s1, s1] := by
      have h3 : (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1])) =
          (s1 :: flipSym x :: t0 ++ [s2, s2, s1]) ++ [s1, s1] := by
        simp [List.append_assoc]
      have h4 : ((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).drop
          (((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).length - 2) =
          [s1, s1] := by
        rw [h3, List.drop_append_of_le_length (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)]
        have hlen2 : ((s1 :: flipSym x :: t0 ++ [s2, s2, s1]) ++
            [s1, s1]).length - 2 =
            (s1 :: flipSym x :: t0 ++ [s2, s2, s1]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hlen2, List.drop_length, List.nil_append]
      rwa [hB'] at h4
    have hdrop3 : ((bs ++ s2 :: x'' :: t'')).drop
        ((bs ++ s2 :: x'' :: t'').length - 3) = [s1, s1, s1] := by
      have h3 : (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1])) =
          (s1 :: flipSym x :: t0 ++ [s2, s2]) ++ [s1, s1, s1] := by
        simp [List.append_assoc]
      have h4 : ((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).drop
          (((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).length - 3) =
          [s1, s1, s1] := by
        rw [h3, List.drop_append_of_le_length (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)]
        have hlen3 : ((s1 :: flipSym x :: t0 ++ [s2, s2]) ++
            [s1, s1, s1]).length - 3 =
            (s1 :: flipSym x :: t0 ++ [s2, s2]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hlen3, List.drop_length, List.nil_append]
      rwa [hB'] at h4
    have hdrop4 : ((bs ++ s2 :: x'' :: t'')).drop
        ((bs ++ s2 :: x'' :: t'').length - 4) = [s2, s1, s1, s1] := by
      have h3 : (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1])) =
          (s1 :: flipSym x :: t0 ++ [s2]) ++ [s2, s1, s1, s1] := by
        simp [List.append_assoc]
      have h4 : ((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).drop
          (((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).length - 4) =
          [s2, s1, s1, s1] := by
        rw [h3, List.drop_append_of_le_length (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)]
        have hlen4 : ((s1 :: flipSym x :: t0 ++ [s2]) ++
            [s2, s1, s1, s1]).length - 4 =
            (s1 :: flipSym x :: t0 ++ [s2]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hlen4, List.drop_length, List.nil_append]
      rwa [hB'] at h4
    have hidx2 : (bs ++ s2 :: x'' :: t'').length - 2 =
        bs.length + t''.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hidx2, ← List.drop_drop, List.drop_left] at hdrop2
    cases ht'' : t'' with
    | nil =>
      rw [ht''] at hdrop2
      have hcc : ([s2, x''] : List Sym) = [s1, s1] := hdrop2
      simp at hcc
    | cons c1 t1 =>
      cases t1 with
      | nil =>
        rw [ht''] at hdrop2
        have hcc : ([x'', c1] : List Sym) = [s1, s1] := hdrop2
        simp only [List.cons.injEq] at hcc
        obtain ⟨rfl, rfl, -⟩ := hcc
        rw [ht''] at hreg
        exact absurd hreg (by decide)
      | cons c2 t2 =>
        cases t2 with
        | nil =>
          rw [ht''] at hdrop2
          have hcc : ([c1, c2] : List Sym) = [s1, s1] := hdrop2
          simp only [List.cons.injEq] at hcc
          obtain ⟨rfl, rfl, -⟩ := hcc
          rw [ht''] at hreg
          cases x'' <;> exact absurd hreg (by decide)
        | cons c3 t3 =>
          cases t3 with
          | nil =>
            -- |t''| = 3: use drop3 for [c1,c2,c3], drop4 for x''
            have hidx3 : (bs ++ s2 :: x'' :: [c1, c2, c3]).length - 3 =
                bs.length + 2 := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            rw [ht''] at hdrop3
            rw [hidx3, ← List.drop_drop, List.drop_left] at hdrop3
            have hcc3 : ([c1, c2, c3] : List Sym) = [s1, s1, s1] := hdrop3
            have hidx4 : (bs ++ s2 :: x'' :: [c1, c2, c3]).length - 4 =
                bs.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            rw [ht''] at hdrop4
            rw [hidx4, ← List.drop_drop, List.drop_left] at hdrop4
            have hcc4 : ([x'', c1, c2, c3] : List Sym) =
                [s2, s1, s1, s1] := hdrop4
            simp only [List.cons.injEq] at hcc3 hcc4
            obtain ⟨rfl, rfl, rfl, -⟩ := hcc3
            obtain ⟨rfl, -, -, -, -⟩ := hcc4
            rw [ht''] at hreg
            exact absurd hreg (by decide)
          | cons c4 t4 =>
            cases t4 with
            | nil =>
              -- |t''| = 4: drop3 gives [c2,c3,c4], drop4 gives c1
              have hidx3 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4]).length - 3 =
                  bs.length + 3 := by
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              rw [ht''] at hdrop3
              rw [hidx3, ← List.drop_drop, List.drop_left] at hdrop3
              have hcc3 : ([c2, c3, c4] : List Sym) = [s1, s1, s1] :=
                hdrop3
              have hidx4 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4]).length - 4 =
                  bs.length + 2 := by
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              rw [ht''] at hdrop4
              rw [hidx4, ← List.drop_drop, List.drop_left] at hdrop4
              have hcc4 : ([c1, c2, c3, c4] : List Sym) =
                  [s2, s1, s1, s1] := hdrop4
              simp only [List.cons.injEq] at hcc3 hcc4
              obtain ⟨rfl, -, -, -, -⟩ := hcc4
              obtain ⟨rfl, rfl, rfl, -⟩ := hcc3
              rw [ht''] at hreg
              cases x'' <;> exact absurd hreg (by decide)
            | cons c5 t5 =>
              rw [ht''] at hlen
              simp at hlen
  · -- long splits: t'' ends in [s2,s2,s1,s1,s1], hence kills
    have hdrop : t'' = (t0 ++ [s2, s2, s1, s1, s1]).drop bs.length := by
      have e1 : ((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).drop
          (bs.length + 2) = t'' := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s1, s1]))).drop
            (bs.length + 2) = t''
        rw [hB]
        simp [List.drop_append]
      have e2 : ((s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s1, s1]))).drop
          (bs.length + 2) =
          (t0 ++ [s2, s2, s1, s1, s1]).drop bs.length := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s1, s1]))).drop
            (bs.length + 2) = _
        rw [List.drop_append]
        simp
      rw [← e1, e2]
    have hkle : bs.length ≤ t0.length := by omega
    have ht'' : t'' = t0.drop bs.length ++ [s2, s2, s1, s1, s1] := by
      rw [hdrop, List.drop_append_of_le_length hkle]
    refine ⟨[], t'', ?_, by simp⟩
    rw [ht'']
    exact kills_append_right _ kills_two_two_one_one_one _

/-- Dropping all but the last `L.length` cells of `u ++ L`
returns `L`. -/
theorem drop_last_eq (u L : List Sym) :
    (u ++ L).drop ((u ++ L).length - L.length) = L := by
  have hidx : (u ++ L).length - L.length = u.length := by
    simp only [List.length_append]
    omega
  rw [hidx, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length]
  simp

/-- `[s2,s2,s1,s2,s1,s1,s1]` kills: its fold function is
constantly 3. -/
theorem kills_2212111 : Kills [s2, s2, s1, s2, s1, s1, s1] := by
  rw [kills_iff2]
  intro n hn
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Collapsed fp1-nohit condition for tails ending in
`[s2,s2,s1,s2,s1,s1,s1]`: long splits kill; short splits are
vacuous or contradict the region fold against the ending. -/
theorem collapsed_ok_of_tail_ends_2212111 (x : Sym) (t0 : List Sym) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))) =
        bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  intro bs x'' t'' hB hfold hreg
  have hB' : (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s2, s1, s1, s1])) =
      bs ++ s2 :: x'' :: t'' := hB
  have hlenB := congrArg List.length hB'
  simp only [List.length_append, List.length_cons, List.length_nil] at hlenB
  by_cases hlen : t''.length ≤ 6
  · -- ending extractions via drop_last_eq at suffixes of the ending
    have hdrop : ∀ (u L : List Sym),
        (s1 :: flipSym x :: (t0 ++ [s2, s2, s1, s2, s1, s1, s1])) = u ++ L →
        ((bs ++ s2 :: x'' :: t'')).drop
          ((bs ++ s2 :: x'' :: t'').length - L.length) = L := by
      intro u L hBL
      have h4 := drop_last_eq u L
      rw [← hBL] at h4
      rwa [hB'] at h4
    have hd2 := hdrop (s1 :: flipSym x :: t0 ++ [s2, s2, s1, s2, s1])
      [s1, s1] (by simp [List.append_assoc])
    have hd3 := hdrop (s1 :: flipSym x :: t0 ++ [s2, s2, s1, s2])
      [s1, s1, s1] (by simp [List.append_assoc])
    have hd4 := hdrop (s1 :: flipSym x :: t0 ++ [s2, s2, s1])
      [s2, s1, s1, s1] (by simp [List.append_assoc])
    have hd5 := hdrop (s1 :: flipSym x :: t0 ++ [s2, s2])
      [s1, s2, s1, s1, s1] (by simp [List.append_assoc])
    have hd6 := hdrop (s1 :: flipSym x :: t0 ++ [s2])
      [s2, s1, s2, s1, s1, s1] (by simp [List.append_assoc])
    have hd7 := hdrop (s1 :: flipSym x :: t0)
      [s2, s2, s1, s2, s1, s1, s1] (by simp [List.append_assoc])
    cases ht'' : t'' with
    | nil =>
      rw [ht''] at hd2
      simp only [List.length_cons, List.length_nil] at hd2
      have hidx : (bs ++ s2 :: x'' :: []).length - 2 = bs.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [hidx, List.drop_left] at hd2
      have hcc : ([s2, x''] : List Sym) = [s1, s1] := hd2
      simp at hcc
    | cons c1 t1 =>
      cases t1 with
      | nil =>
        rw [ht''] at hd2
        simp only [List.length_cons, List.length_nil] at hd2
        have hidx : (bs ++ s2 :: x'' :: [c1]).length - 2 = bs.length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [hidx, ← List.drop_drop, List.drop_left] at hd2
        have hcc : ([x'', c1] : List Sym) = [s1, s1] := hd2
        simp only [List.cons.injEq] at hcc
        obtain ⟨rfl, rfl, -⟩ := hcc
        rw [ht''] at hreg
        exact absurd hreg (by decide)
      | cons c2 t2 =>
        cases t2 with
        | nil =>
          rw [ht''] at hd2 hd3
          simp only [List.length_cons, List.length_nil] at hd2 hd3
          have hidx2 : (bs ++ s2 :: x'' :: [c1, c2]).length - 2 =
              bs.length + 2 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          rw [hidx2, ← List.drop_drop, List.drop_left] at hd2
          have hidx3 : (bs ++ s2 :: x'' :: [c1, c2]).length - 3 =
              bs.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          rw [hidx3, ← List.drop_drop, List.drop_left] at hd3
          have hcc2 : ([c1, c2] : List Sym) = [s1, s1] := hd2
          have hcc3 : ([x'', c1, c2] : List Sym) = [s1, s1, s1] := hd3
          simp only [List.cons.injEq] at hcc2 hcc3
          obtain ⟨rfl, rfl, -⟩ := hcc2
          obtain ⟨rfl, -, -, -⟩ := hcc3
          rw [ht''] at hreg
          exact absurd hreg (by decide)
        | cons c3 t3 =>
          cases t3 with
          | nil =>
            rw [ht''] at hd3 hd4
            simp only [List.length_cons, List.length_nil] at hd3 hd4
            have hidx3 : (bs ++ s2 :: x'' :: [c1, c2, c3]).length - 3 =
                bs.length + 2 := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            rw [hidx3, ← List.drop_drop, List.drop_left] at hd3
            have hidx4 : (bs ++ s2 :: x'' :: [c1, c2, c3]).length - 4 =
                bs.length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            rw [hidx4, ← List.drop_drop, List.drop_left] at hd4
            have hcc4 : ([x'', c1, c2, c3] : List Sym) =
                [s2, s1, s1, s1] := hd4
            simp only [List.cons.injEq] at hcc4
            obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hcc4
            rw [ht''] at hreg
            exact absurd hreg (by decide)
          | cons c4 t4 =>
            cases t4 with
            | nil =>
              rw [ht''] at hd4 hd5
              simp only [List.length_cons, List.length_nil] at hd4 hd5
              have hidx4 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4]).length - 4 =
                  bs.length + 2 := by
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              rw [hidx4, ← List.drop_drop, List.drop_left] at hd4
              have hidx5 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4]).length - 5 =
                  bs.length + 1 := by
                simp only [List.length_append, List.length_cons,
                  List.length_nil]
                omega
              rw [hidx5, ← List.drop_drop, List.drop_left] at hd5
              have hcc5 : ([x'', c1, c2, c3, c4] : List Sym) =
                  [s1, s2, s1, s1, s1] := hd5
              simp only [List.cons.injEq] at hcc5
              obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hcc5
              rw [ht''] at hreg
              exact absurd hreg (by decide)
            | cons c5 t5 =>
              cases t5 with
              | nil =>
                rw [ht''] at hd5 hd6
                simp only [List.length_cons, List.length_nil] at hd5 hd6
                have hidx5 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4, c5]).length -
                    5 = bs.length + 2 := by
                  simp only [List.length_append, List.length_cons,
                    List.length_nil]
                  omega
                rw [hidx5, ← List.drop_drop, List.drop_left] at hd5
                have hidx6 : (bs ++ s2 :: x'' :: [c1, c2, c3, c4, c5]).length -
                    6 = bs.length + 1 := by
                  simp only [List.length_append, List.length_cons,
                    List.length_nil]
                  omega
                rw [hidx6, ← List.drop_drop, List.drop_left] at hd6
                have hcc6 : ([x'', c1, c2, c3, c4, c5] : List Sym) =
                    [s2, s1, s2, s1, s1, s1] := hd6
                simp only [List.cons.injEq] at hcc6
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hcc6
                rw [ht''] at hreg
                exact absurd hreg (by decide)
              | cons c6 t6 =>
                cases t6 with
                | nil =>
                  rw [ht''] at hd6 hd7
                  simp only [List.length_cons, List.length_nil] at hd6 hd7
                  have hidx6 : (bs ++ s2 :: x'' ::
                      [c1, c2, c3, c4, c5, c6]).length - 6 =
                      bs.length + 2 := by
                    simp only [List.length_append, List.length_cons,
                      List.length_nil]
                    omega
                  rw [hidx6, ← List.drop_drop, List.drop_left] at hd6
                  have hidx7 : (bs ++ s2 :: x'' ::
                      [c1, c2, c3, c4, c5, c6]).length - 7 =
                      bs.length + 1 := by
                    simp only [List.length_append, List.length_cons,
                      List.length_nil]
                    omega
                  rw [hidx7, ← List.drop_drop, List.drop_left] at hd7
                  have hcc7 : ([x'', c1, c2, c3, c4, c5, c6] : List Sym) =
                      [s2, s2, s1, s2, s1, s1, s1] := hd7
                  simp only [List.cons.injEq] at hcc7
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hcc7
                  rw [ht''] at hreg
                  exact absurd hreg (by decide)
                | cons c7 t7 =>
                  rw [ht''] at hlen
                  simp at hlen
  · -- long splits: t'' ends in the killing suffix
    have hdrop : t'' = (t0 ++ [s2, s2, s1, s2, s1, s1, s1]).drop bs.length := by
      have e1 : ((s1 :: flipSym x ::
          (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))).drop (bs.length + 2) = t'' := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))).drop
            (bs.length + 2) = t''
        rw [hB]
        simp [List.drop_append]
      have e2 : ((s1 :: flipSym x ::
          (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))).drop (bs.length + 2) =
          (t0 ++ [s2, s2, s1, s2, s1, s1, s1]).drop bs.length := by
        show (([s1, flipSym x] ++ (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))).drop
            (bs.length + 2) = _
        rw [List.drop_append]
        simp
      rw [← e1, e2]
    have hkle : bs.length ≤ t0.length := by omega
    have ht'' : t'' =
        t0.drop bs.length ++ [s2, s2, s1, s2, s1, s1, s1] := by
      rw [hdrop, List.drop_append_of_le_length hkle]
    refine ⟨[], t'', ?_, by simp⟩
    rw [ht'']
    exact kills_append_right _ kills_2212111 _


/-- Decidable kill check: the fold function of `s` avoids 2. -/
def killBool (s : List Sym) : Bool :=
  ((s.foldl dangerStep 0) != 2) && ((s.foldl dangerStep 1) != 2) &&
  ((s.foldl dangerStep 2) != 2) && ((s.foldl dangerStep 3) != 2)

/-- `killBool s = true` implies `Kills s`. -/
theorem kills_of_killBool_true (s : List Sym) (h : killBool s = true) :
    Kills s := by
  rw [kills_iff2]
  intro n hn
  simp only [killBool, Bool.and_eq_true] at h
  rcases n with _ | _ | _ | _ | n
  · simpa using h.1.1.1
  · simpa using h.1.1.2
  · simpa using h.1.2
  · simpa using h.2
  · omega

/-- Decidable scan of the fp1-nohit block splits. -/
def collapsedOkFrom (bs : List Sym) : List Sym → Bool
  | [] => true
  | c :: rest =>
    ((c != s2) ||
      (match rest with
       | [] => true
       | x'' :: t'' =>
         ((([s1, s1, s1] ++ bs).foldl dangerStep 0) != 2) ||
         (((s1 :: flipSym x'' :: t'').foldl dangerStep 2) != 2) ||
         killBool t'')) &&
    collapsedOkFrom (bs ++ [c]) rest

/-- Soundness of the block-split checker. -/
theorem collapsedOkFrom_spec : ∀ (bs B : List Sym),
    collapsedOkFrom bs B = true → ∀ (pre : List Sym) (x'' : Sym) (t'' : List Sym),
    B = pre ++ s2 :: x'' :: t'' →
    ((([s1, s1, s1] ++ (bs ++ pre)).foldl dangerStep 0)) = 2 →
    (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
    killBool t'' = true := by
  intro bs B
  induction B generalizing bs with
  | nil =>
    intro h pre x'' t'' hB _ _
    simp at hB
  | cons c rest ih =>
    intro h pre x'' t'' hB hfold hreg
    cases pre with
    | nil =>
      simp only [List.nil_append] at hB
      have hc : c = s2 := by
        have e := congrArg List.head? hB
        simpa using e
      subst hc
      have hrest : rest = x'' :: t'' := by
        have e := congrArg List.tail hB
        simpa using e
      subst hrest
      simp only [collapsedOkFrom, Bool.and_eq_true] at h
      have hdisj := h.1
      simp only [List.append_nil] at hfold
      have hf1 : ((([s1, s1, s1] ++ bs).foldl dangerStep 0) != 2) = false := by
        rw [hfold]
        decide
      have hf2 : (((s1 :: flipSym x'' :: t'').foldl dangerStep 2) != 2) = false := by
        rw [hreg]
        decide
      rw [hf1, hf2] at hdisj
      simpa using hdisj
    | cons c' pre' =>
      have hB' : rest = pre' ++ s2 :: x'' :: t'' := by
        have e := congrArg List.tail hB
        simpa using e
      simp only [collapsedOkFrom, Bool.and_eq_true] at h
      have hc : c = c' := by
        have e := congrArg List.head? hB
        simpa using e
      subst hc
      refine ih (bs ++ [c]) h.2 pre' x'' t'' hB' ?_ hreg
      have hpre : (c :: pre') = [c] ++ pre' := rfl
      rw [hpre, ← List.append_assoc bs [c] pre'] at hfold
      exact hfold

/-- Collapsed condition from a successful checker run. -/
theorem collapsed_ok_of_decide (x : Sym) (t : List Sym)
    (hchk : collapsedOkFrom [] ([s1, flipSym x] ++ t) = true) :
    ∀ bs x'' t'',
      (([s1, flipSym x] ++ t)) = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s) := by
  intro bs x'' t'' hB hfold hreg
  have hk := collapsedOkFrom_spec [] ([s1, flipSym x] ++ t) hchk bs x'' t'' hB
    (by simpa using hfold) hreg
  exact ⟨[], t'', kills_of_killBool_true t'' hk, by simp⟩

/-- Concrete straggler tail (i90) discharged by the checker. -/
theorem collapsed_ok_straggler_i90 :
    collapsedOkFrom [] ([s1, flipSym s1] ++ [s1, s2, s1, s1, s1, s2, s2, s2, s1, s2, s2, s1, s2, s1, s1, s1]) = true := by decide

/-- Concrete straggler tail (i266) discharged by the checker. -/
theorem collapsed_ok_straggler_i266 :
    collapsedOkFrom [] ([s1, flipSym s1] ++ [s1, s1, s2, s1, s2, s2, s2, s2, s2, s1, s2, s1, s2, s2, s1, s1, s1, s1, s1, s1]) = true := by decide

/-- Concrete straggler tail (i274) discharged by the checker. -/
theorem collapsed_ok_straggler_i274 :
    collapsedOkFrom [] ([s1, flipSym s1] ++ [s2, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2, s2, s1, s1, s1, s1, s1, s1]) = true := by decide

/-- Concrete straggler tail (i282) discharged by the checker. -/
theorem collapsed_ok_straggler_i282 :
    collapsedOkFrom [] ([s1, flipSym s1] ++ [s1, s2, s1, s1, s1, s1, s1, s1, s2, s1, s1, s2, s2, s2, s1, s1, s1, s1, s1, s1]) = true := by decide

/-- Concrete straggler tail (i290) discharged by the checker. -/
theorem collapsed_ok_straggler_i290 :
    collapsedOkFrom [] ([s1, flipSym s1] ++ [s2, s2, s1, s2, s2, s2, s2, s2, s2, s1, s1, s2, s1, s1, s1, s1, s1, s1, s1, s1]) = true := by decide

/-- Ae3 deadcopy discharge for `[s2,s2]`-ending tails: the
witness tail `t'` inherits the `[s2,s2]` ending, hence kills. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3_ends22
    (p : List Sym) (y x : Sym) (t0 : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: (t0 ++ [s2, s2]), z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: (t0 ++ [s2, s2]))) := by
  refine not_badConfig_tickWord_of_deadcopy_ae3 p y x (t0 ++ [s2, s2])
    hz hp hd hp2 hae3 ?_
  intro pre z post o1 o2 O' _ _ _ _ x' t' hpost
  right
  -- t' ends in [s2,s2], hence kills
  have hB : post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2),
        flipSym x] ++ (t0 ++ [s2, s2])) =
      (post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2),
        flipSym x] ++ t0)) ++ [s2, s2] := by
    simp [List.append_assoc]
  rw [hB] at hpost
  have hne : (post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2),
      flipSym x] ++ t0)) ≠ [] := by
    simp
  obtain ⟨c, u, hc⟩ : ∃ c u, (post ++
      ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0)) =
      c :: u := by
    cases h : (post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2),
        flipSym x] ++ t0)) with
    | nil => exact absurd h hne
    | cons c u => exact ⟨c, u, rfl⟩
  rw [hc] at hpost
  have ht' : t' = u ++ [s2, s2] := by
    have e := congrArg List.tail hpost
    simpa using e.symm
  exact ⟨[], u ++ [s2, s2], kills_append_right _ killingTails.1 u, by simp [ht']⟩


/-- Suffix transport: if `post ++ ([b1,b2] ++ (t0 ++ L)) =
x' :: t'` then `t'` ends in `L`. -/
theorem exists_append_suffix_of_cons_append (post : List Sym) (b1 b2 : Sym)
    (t0 L : List Sym) (x' : Sym) (t' : List Sym)
    (h : post ++ ([b1, b2] ++ (t0 ++ L)) = x' :: t') :
    ∃ u, t' = u ++ L := by
  have hB : post ++ ([b1, b2] ++ (t0 ++ L)) =
      (post ++ ([b1, b2] ++ t0)) ++ L := by
    simp [List.append_assoc]
  rw [hB] at h
  have hne : (post ++ ([b1, b2] ++ t0)) ≠ [] := by
    simp
  obtain ⟨c, u, hc⟩ : ∃ c u, (post ++ ([b1, b2] ++ t0)) = c :: u := by
    cases hh : (post ++ ([b1, b2] ++ t0)) with
    | nil => exact absurd hh hne
    | cons c u => exact ⟨c, u, rfl⟩
  rw [hc] at h
  refine ⟨u, ?_⟩
  have e := congrArg List.tail h
  simpa using e.symm

/-- Ae3 deadcopy discharge when the tail ends in a killing
suffix `L`: the witness tail inherits the ending, hence kills. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3_of_kill_ending
    (p : List Sym) (y x : Sym) (t0 L : List Sym) (hL : Kills L)
    (hz : ∀ z ∈ p ++ y :: x :: (t0 ++ L), z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: (t0 ++ L))) := by
  refine not_badConfig_tickWord_of_deadcopy_ae3 p y x (t0 ++ L)
    hz hp hd hp2 hae3 ?_
  intro pre z post o1 o2 O' _ _ _ _ x' t' hpost
  right
  obtain ⟨u, hu⟩ := exists_append_suffix_of_cons_append post
    (flipSym (scanLast (p.foldl dangerStep 0) s2)) (flipSym x) t0 L x' t' hpost
  exact ⟨[], u ++ L, kills_append_right _ hL u, by simp [hu]⟩

/-- Ae3 deadcopy discharge for `[s2,s2,s1,s1,s1]`-ending tails. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3_ends22111
    (p : List Sym) (y x : Sym) (t0 : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: (t0 ++ [s2, s2, s1, s1, s1]), z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: (t0 ++ [s2, s2, s1, s1, s1]))) :=
  not_badConfig_tickWord_of_deadcopy_ae3_of_kill_ending p y x t0
    [s2, s2, s1, s1, s1] kills_two_two_one_one_one hz hp hd hp2 hae3

/-- Ae3 deadcopy discharge for `[s2,s1,s1]`-ending tails. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3_ends211
    (p : List Sym) (y x : Sym) (t0 : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: (t0 ++ [s2, s1, s1]), z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (p ++ y :: x :: (t0 ++ [s2, s1, s1]))) :=
  not_badConfig_tickWord_of_deadcopy_ae3_of_kill_ending p y x t0
    [s2, s1, s1] kills_two_one_one hz hp hd hp2 hae3

/-- Ae3 deadcopy discharge for `[s2,s2,s1,s2,s1,s1,s1]`-ending tails. -/
theorem not_badConfig_tickWord_of_deadcopy_ae3_ends2212111
    (p : List Sym) (y x : Sym) (t0 : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: (t0 ++ [s2, s2, s1, s2, s1, s1, s1]), z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig
      (tickWord (p ++ y :: x :: (t0 ++ [s2, s2, s1, s2, s1, s1, s1]))) :=
  not_badConfig_tickWord_of_deadcopy_ae3_of_kill_ending p y x t0
    [s2, s2, s1, s2, s1, s1, s1] kills_2212111 hz hp hd hp2 hae3


/-- Extending ticks end in `[s2,s2]`: the visit output ends
in the appended block (fold 0 forces fold-state 2 and last
cell `s1`, scanLast flips to `s2`). -/
theorem tickWord_ends_of_extending (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hp2 : 2 ≤ p.length)
    (h : dangerStep (p.foldl dangerStep 0) y = 0 ∨
      dangerStep (p.foldl dangerStep 0) y = 1 ∨
      dangerStep (p.foldl dangerStep 0) y = 3) :
    ∃ u, tickWord (p ++ [y]) = u ++ [s2, s2] := by
  obtain ⟨u1, v, t1, hp_eq⟩ : ∃ u v t1, p = u :: v :: t1 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t1).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  rcases h with h0 | h1 | h3
  · -- fold 0: forces fold-state 2 and y = s1
    have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive p 0 (by omega) hp
    have ha2 : p.foldl dangerStep 0 = 2 := by
      cases hh : p.foldl dangerStep 0 with
      | zero =>
        rw [hh] at h0
        cases y <;> exact absurd h0 (by decide)
      | succ n =>
        cases n with
        | zero =>
          rw [hh] at h0
          cases y <;> exact absurd h0 (by decide)
        | succ m =>
          cases m with
          | zero => rfl
          | succ m => omega
    have hy1 : y = s1 := by
      rw [ha2] at h0
      cases y with
      | s0 => exact absurd h0 (by decide)
      | s1 => rfl
      | s2 => exact absurd h0 (by decide)
    refine ⟨s1 :: flipSym o2 :: O', ?_⟩
    unfold tickWord
    rw [visitWord_append_single_fold0 p y hp h0, hO, ha2, hy1]
    show cStep (o1 :: o2 :: (O' ++ [flipSym (scanLast 2 s1), s2])) = _
    show s1 :: flipSym o2 :: (O' ++ [flipSym (scanLast 2 s1), s2]) = _
    have e : flipSym (scanLast 2 s1) = s2 := rfl
    rw [e]
    simp [List.append_assoc]
  · refine ⟨s1 :: flipSym o2 :: (O' ++ [s2, s1, s1]), ?_⟩
    unfold tickWord
    rw [visitWord_append_single_fold1 p y hp h1, hO]
    show cStep (o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2])) = _
    show s1 :: flipSym o2 :: (O' ++ [s2, s1, s1, s2, s2]) = _
    simp [List.append_assoc]
  · refine ⟨s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) y)]), ?_⟩
    unfold tickWord
    rw [show visitWord (p ++ [y]) = visitAux 0 (p ++ [y]) from rfl,
      visitAux_die_at_end_shape 0 p y hp h3, hO]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2, s2])) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), s2, s2]) = _
    simp [List.append_assoc]


/-- Deadcopy ticks with empty tail and `x = s2` end in
`[s1,s1]`: the copied pair is `[flip (scanLast 2 s2), flip s2]`
after `death_eq_two_s2` forces the fold state 2. -/
theorem tickWord_ends_of_deadcopy_nil (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p ++ y :: s2 :: [], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length) :
    ∃ u, tickWord (p ++ y :: s2 :: []) = u ++ [s1, s1] := by
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y s2 [] hz hp hd
  subst hy2
  obtain ⟨h3⟩ : (p ++ s2 :: s2 :: []) = p ++ s2 :: s2 :: [] := rfl
  obtain ⟨u1, v, t1, hp_eq⟩ : ∃ u v t1, p = u :: v :: t1 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t1).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  refine ⟨s1 :: flipSym o2 :: O', ?_⟩
  unfold tickWord
  rw [show visitWord (p ++ s2 :: s2 :: []) =
        visitAux 0 (p ++ s2 :: s2 :: []) from rfl,
    visitAux_deadcopy_shape 0 p s2 s2 [] hp hd, hO, hfold2]
  show cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast 2 s2), flipSym s2] ++ [])) = _
  show s1 :: flipSym o2 :: (O' ++
    [flipSym (scanLast 2 s2), flipSym s2] ++ []) = _
  have e1 : flipSym (scanLast 2 s2) = s1 := rfl
  have e2 : flipSym s2 = s1 := rfl
  rw [e1, e2]
  simp [List.append_assoc]


/-- Endings step: if `w` is not dangerous, has length at
least 3, is zero-free, ends in `[s1,s1]` or `[s2,s2]`, and
has no deadcopy death with a one-cell tail, then `tickWord w`
ends in `[s1,s1]` or `[s2,s2]`. -/
theorem tickWord_endings_step (w : List Sym)
    (hnd : ¬ Dangerous w)
    (hlen3 : 3 ≤ w.length)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hend : (∃ u, w = u ++ [s1, s1]) ∨ (∃ u, w = u ++ [s2, s2]))
    (hdeath : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      2 ≤ p.length ∧ t.length ≠ 1) :
    (∃ u, tickWord w = u ++ [s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s2, s2]) := by
  have hwne : w ≠ [] := by
    intro h
    rw [h] at hlen3
    simp at hlen3
  rcases visitAux_length_cases 0 w hwne with
    h | h | h | h | h
  · -- alive, fold 0: extending
    obtain ⟨halive, hfold, -⟩ := h
    obtain ⟨p, y, hw⟩ := exists_append_singleton w hwne
    have hp : AliveFrom 0 p := by
      apply aliveFrom_of_append_left 0 p [y]
      rwa [hw] at halive
    have hds : dangerStep (p.foldl dangerStep 0) y = 0 := by
      have e : (p ++ [y]).foldl dangerStep 0 =
          dangerStep (p.foldl dangerStep 0) y := by
        rw [List.foldl_append]
        rfl
      rw [hw] at hfold
      rw [e] at hfold
      exact hfold
    have hp2 : 2 ≤ p.length := by
      have := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    right
    rw [hw]
    exact tickWord_ends_of_extending p y hp hp2 (Or.inl hds)
  · -- alive, fold 1: extending
    obtain ⟨halive, hfold, -⟩ := h
    obtain ⟨p, y, hw⟩ := exists_append_singleton w hwne
    have hp : AliveFrom 0 p := by
      apply aliveFrom_of_append_left 0 p [y]
      rwa [hw] at halive
    have hds : dangerStep (p.foldl dangerStep 0) y = 1 := by
      have e : (p ++ [y]).foldl dangerStep 0 =
          dangerStep (p.foldl dangerStep 0) y := by
        rw [List.foldl_append]
        rfl
      rw [hw] at hfold
      rw [e] at hfold
      exact hfold
    have hp2 : 2 ≤ p.length := by
      have := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    right
    rw [hw]
    exact tickWord_ends_of_extending p y hp hp2 (Or.inr (Or.inl hds))
  · -- alive, fold 2: dangerous, excluded
    obtain ⟨-, hfold, -⟩ := h
    exact absurd hfold hnd
  · -- die at end: extending
    obtain ⟨p, y, hw, hp, hd, -⟩ := h
    have hp2 : 2 ≤ p.length := by
      have := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    right
    rw [hw]
    exact tickWord_ends_of_extending p y hp hp2 (Or.inr (Or.inr hd))
  · -- deadcopy
    obtain ⟨p, y, x, t, hw, hp, hd, -⟩ := h
    have hp2 : 2 ≤ p.length := (hdeath p y x t hw hp hd).1
    by_cases ht0 : t = []
    · -- |t| = 0: endings force x = s2 (and y = s2 by death)
      subst ht0
      have hz_p : ∀ z ∈ p ++ y :: x :: [], z ≠ s0 := by
        rw [← hw]
        exact hz
      obtain ⟨-, hy2⟩ := death_eq_two_s2 p y x [] hz_p hp hd
      subst hy2
      have hx2 : x = s2 := by
        have hdrop := drop_last_eq p [s2, x]
        have hwdrop : w.drop (w.length - 2) = [s2, x] := by
          have e : w = p ++ [s2, x] := by
            rw [hw]
          rw [e]
          exact hdrop
        rcases hend with ⟨u, hu⟩ | ⟨u, hu⟩
        · have hdrop2 : w.drop (w.length - 2) = [s1, s1] := by
            rw [hu]
            exact drop_last_eq u [s1, s1]
          rw [hdrop2] at hwdrop
          simp at hwdrop
        · have hdrop2 : w.drop (w.length - 2) = [s2, s2] := by
            rw [hu]
            exact drop_last_eq u [s2, s2]
          rw [hdrop2] at hwdrop
          simp only [List.cons.injEq] at hwdrop
          obtain ⟨-, rfl, -⟩ := hwdrop
          rfl
      subst hx2
      left
      rw [hw]
      exact tickWord_ends_of_deadcopy_nil p s2 hz_p hp hd hp2
    · by_cases ht1 : t.length = 1
      · exact absurd ht1 (hdeath p y x t hw hp hd).2
      · -- |t| ≥ 2: endings copied
        have ht2 : 2 ≤ t.length := by
          cases t with
          | nil => exact absurd rfl ht0
          | cons c t1 =>
            cases t1 with
            | nil =>
              simp at ht1
            | cons c2 t2 =>
              simp only [List.length_cons]
              omega
        have htne : t ≠ [] := ht0
        obtain ⟨t1, d, ht1eq⟩ := exists_append_singleton t htne
        have ht1ne : t1 ≠ [] := by
          intro hnil
          rw [hnil] at ht1eq
          simp only [List.nil_append] at ht1eq
          rw [ht1eq] at ht2
          simp at ht2
        obtain ⟨t0, c, ht0eq⟩ := exists_append_singleton t1 ht1ne
        have htform : t = t0 ++ [c, d] := by
          rw [ht1eq, ht0eq]
          simp [List.append_assoc]
        have hdrop_t : w.drop (w.length - 2) = [c, d] := by
          have e : w = (p ++ y :: x :: t0) ++ [c, d] := by
            rw [hw, htform]
            simp [List.append_assoc]
          rw [e]
          exact drop_last_eq (p ++ y :: x :: t0) [c, d]
        rcases hend with ⟨u, hu⟩ | ⟨u, hu⟩
        · left
          have hcd : [c, d] = [s1, s1] := by
            have hdrop2 : w.drop (w.length - 2) = [s1, s1] := by
              rw [hu]
              exact drop_last_eq u [s1, s1]
            rw [hdrop2] at hdrop_t
            exact hdrop_t.symm
          simp only [List.cons.injEq] at hcd
          obtain ⟨rfl, rfl, -⟩ := hcd
          rw [hw, htform]
          exact tickWord_ends_of_deadcopy p y x s1 s1 t0 hp hd hp2
        · right
          have hcd : [c, d] = [s2, s2] := by
            have hdrop2 : w.drop (w.length - 2) = [s2, s2] := by
              rw [hu]
              exact drop_last_eq u [s2, s2]
            rw [hdrop2] at hdrop_t
            exact hdrop_t.symm
          simp only [List.cons.injEq] at hcd
          obtain ⟨rfl, rfl, -⟩ := hcd
          rw [hw, htform]
          exact tickWord_ends_of_deadcopy p y x s2 s2 t0 hp hd hp2


/-- `cStep` preserves zero-freeness. -/
theorem cStep_zeroFree (v : List Sym) (hv : ∀ z ∈ v, z ≠ s0) :
    ∀ z ∈ cStep v, z ≠ s0 := by
  cases v with
  | nil =>
    intro z hzmem
    simp [cStep] at hzmem
  | cons a v1 =>
    cases v1 with
    | nil =>
      intro z hzmem
      exact hv z (by simpa [cStep] using hzmem)
    | cons b r =>
      intro z hzmem
      have hform : cStep (a :: b :: r) = s1 :: flipSym b :: r := rfl
      rw [hform] at hzmem
      simp only [List.mem_cons] at hzmem
      rcases hzmem with rfl | rfl | hzmem
      · decide
      · have hb0 : b ≠ s0 := hv b (by simp)
        cases b with
        | s0 => exact absurd rfl hb0
        | s1 => decide
        | s2 => decide
      · exact hv z (by simp [hzmem])

/-- Every iterate is zero-free. -/
theorem tickIter_zeroFree : ∀ n, ∀ z ∈ tickIter n, z ≠ s0 := by
  intro n
  induction n with
  | zero =>
    intro z hzmem
    simp [tickIter] at hzmem
    rcases hzmem with rfl | rfl | rfl <;> decide
  | succ n ih =>
    have h1 : ∀ z ∈ visitWord (tickIter n), z ≠ s0 :=
      VisitWordZeroFree (tickIter n) ih
    have h2 := cStep_zeroFree (visitWord (tickIter n)) h1
    intro z hzmem
    exact h2 z hzmem

/-- Every successor iterate starts with `s1`, given safety
up to the predecessor. -/
theorem tickIter_succ_head_s1 (n : Nat)
    (hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k)) :
    ∃ r, tickIter (n + 1) = s1 :: r := by
  have hne : tickIter n ≠ [] := by
    have h3 := tickIter_length_ge_three n hsafe
    intro hempty
    rw [hempty] at h3
    simp at h3
  have hfold : (tickIter n).foldl dangerStep 0 ≠ 2 := hsafe n (Nat.le_refl n)
  exact tickWord_head_s1 (tickIter n) hne hfold

/-- A zero-free word starting with `s1` has no deadcopy death
at position `< 2`. -/
theorem death_position_ge_two (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hhead : ∃ r, w = s1 :: r)
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : w = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    2 ≤ p.length := by
  by_cases h2 : 2 ≤ p.length
  · exact h2
  · exfalso
    have hy_mem : y ∈ w := by
      rw [hw]
      exact List.mem_append_right p (by simp)
    have hy0 : y ≠ s0 := hz y hy_mem
    cases p with
    | nil =>
      simp only [List.foldl_nil] at hd
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    | cons c p1 =>
      cases p1 with
      | nil =>
        have hc_mem : c ∈ w := by
          rw [hw]
          exact List.mem_append_left _ (by simp)
        have hc0 : c ≠ s0 := hz c hc_mem
        have hfold : ([c]).foldl dangerStep 0 = dangerStep 0 c := rfl
        rw [hfold] at hd
        cases c with
        | s0 => exact absurd rfl hc0
        | s1 =>
          cases y with
          | s0 => exact absurd rfl hy0
          | s1 => exact absurd hd (by decide)
          | s2 => exact absurd hd (by decide)
        | s2 =>
          have hy2 : y = s2 := by
            cases y with
            | s0 => exact absurd rfl hy0
            | s1 => exact absurd hd (by decide)
            | s2 => rfl
          subst hy2
          obtain ⟨r, hr⟩ := hhead
          have e1 := congrArg List.head? hw
          have e2 := congrArg List.head? hr
          rw [hr] at e1
          simp at e1
      | cons c2 p2 =>
        simp at h2


/-- Death-position bundle from the head invariant and the
third-from-last invariant (`Inv3`): every deadcopy death in
`w` is at position `≥ 2` with tail length `≠ 1`. -/
theorem hdeath_bundle (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hhead : ∃ r, w = s1 :: r)
    (hinv3 : ∀ (u : List Sym) (a b c : Sym), w = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2)
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : w = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    2 ≤ p.length ∧ t.length ≠ 1 := by
  refine ⟨death_position_ge_two w hz hhead p y x t hw hp hd, ?_⟩
  intro ht1
  have hz_p : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact hz
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz_p hp hd
  subst hy2
  cases t with
  | nil => simp at ht1
  | cons c t1 =>
    cases t1 with
    | nil =>
      have hw3 : w = p ++ [s2, x, c] := hw
      exact hinv3 p s2 x c hw3 hfold2 rfl
    | cons c2 t2 => simp at ht1


/-- Third-from-last helper: if `w = u ++ [a,b,c]` and
`w = v ++ [a',b',c']` then the triples agree. -/
theorem triple_eq_of_append (w u v : List Sym) (a b c a' b' c' : Sym)
    (h1 : w = u ++ [a, b, c]) (h2 : w = v ++ [a', b', c']) :
    [a, b, c] = [a', b', c'] := by
  have e1 : w.drop (w.length - 3) = [a, b, c] := by
    rw [h1]
    exact drop_last_eq u [a, b, c]
  have e2 : w.drop (w.length - 3) = [a', b', c'] := by
    rw [h2]
    exact drop_last_eq v [a', b', c']
  rw [e2] at e1
  exact e1.symm

/-- Extending ticks satisfy the third-from-last invariant
`Inv3`: if the tick output ends `… a b c` with fold-state 2
before `a`, then `a ≠ s2`. -/
theorem inv3_tickWord_of_extending (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hp2 : 2 ≤ p.length)
    (h : dangerStep (p.foldl dangerStep 0) y = 0 ∨
      dangerStep (p.foldl dangerStep 0) y = 1 ∨
      dangerStep (p.foldl dangerStep 0) y = 3) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord (p ++ [y]) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  obtain ⟨u1, v, t1, hp_eq⟩ : ∃ u v t1, p = u :: v :: t1 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t1).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  intro u a b c hTw hfold2 ha2
  subst ha2
  rcases h with h0 | h1 | h3
  · -- ds = 0: fold-state 2, y = s1; Tw = adjlive ++ [s2,s2]
    have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive p 0 (by omega) hp
    have ha2p : p.foldl dangerStep 0 = 2 := by
      cases hh : p.foldl dangerStep 0 with
      | zero =>
        rw [hh] at h0
        cases y <;> exact absurd h0 (by decide)
      | succ n =>
        cases n with
        | zero =>
          rw [hh] at h0
          cases y <;> exact absurd h0 (by decide)
        | succ m =>
          cases m with
          | zero => rfl
          | succ m => omega
    have hy1 : y = s1 := by
      rw [ha2p] at h0
      cases y with
      | s0 => exact absurd h0 (by decide)
      | s1 => rfl
      | s2 => exact absurd h0 (by decide)
    have hform : tickWord (p ++ [y]) =
        (s1 :: flipSym o2 :: O') ++ [s2, s2] := by
      unfold tickWord
      rw [visitWord_append_single_fold0 p y hp h0, hO, ha2p, hy1]
      show cStep (o1 :: o2 :: (O' ++ [flipSym (scanLast 2 s1), s2])) = _
      show s1 :: flipSym o2 :: (O' ++ [flipSym (scanLast 2 s1), s2]) = _
      have e : flipSym (scanLast 2 s1) = s2 := rfl
      rw [e]
      simp [List.append_assoc]
    by_cases hp3 : 3 ≤ p.length
    · -- |p| ≥ 3: a is the last cell of adjlive, forced ≠ s2
      have hOne : O' ≠ [] := by
        intro hnil
        rw [hnil] at hO
        have hlen := congrArg List.length hO
        simp only [List.length_map, scanMids_length, List.length_cons,
          List.length_nil] at hlen
        omega
      obtain ⟨Q, xl, hQ⟩ := exists_append_singleton O' hOne
      -- xl is the last cell of outs, hence flip (scanMid a' c')
      obtain ⟨p', c', hp'⟩ : ∃ p' c', p = p' ++ [c'] :=
        exists_append_singleton p (by intro hnil; rw [hnil] at hp2; simp at hp2)
      have hp'2 : AliveFrom 0 (p' ++ [c']) := by
        rw [← hp']
        exact hp
      have ha'le : (p'.foldl dangerStep 0) ≤ 2 :=
        fold_le_two_of_alive p' 0 (by omega) (aliveFrom_of_append_left 0 p' [c'] hp'2)
      have hds2 : dangerStep (p'.foldl dangerStep 0) c' = 2 := by
        have e : (p' ++ [c']).foldl dangerStep 0 =
            dangerStep (p'.foldl dangerStep 0) c' := by
          rw [List.foldl_append]
          rfl
        rw [hp'] at ha2p
        rw [e] at ha2p
        exact ha2p
      have hlast : xl = flipSym (scanMid (p'.foldl dangerStep 0) c') := by
        have e1 : (scanMids 0 p).map flipSym =
            ((scanMids 0 p').map flipSym) ++
              [flipSym (scanMid (p'.foldl dangerStep 0) c')] := by
          rw [hp', scanMids_append]
          simp [scanMids]
        have e2 : (scanMids 0 p).map flipSym =
            (o1 :: o2 :: Q) ++ [xl] := by
          rw [hO, hQ]
          simp [List.append_assoc]
        have d1 : ((scanMids 0 p).map flipSym).drop
            (((scanMids 0 p).map flipSym).length - 1) =
            [flipSym (scanMid (p'.foldl dangerStep 0) c')] := by
          rw [e1]
          exact drop_last_eq ((scanMids 0 p').map flipSym)
            [flipSym (scanMid (p'.foldl dangerStep 0) c')]
        have d2 : ((scanMids 0 p).map flipSym).drop
            (((scanMids 0 p).map flipSym).length - 1) = [xl] := by
          rw [e2]
          exact drop_last_eq (o1 :: o2 :: Q) [xl]
        rw [d2] at d1
        simp at d1
        exact d1
      have htriple := triple_eq_of_append _ u ((s1 :: flipSym o2 :: Q) )
        s2 b c xl s2 s2 hTw (by rw [hform, hQ]; simp [List.append_assoc])
      simp only [List.cons.injEq] at htriple
      obtain ⟨hxa, -, -⟩ := htriple
      rw [hlast] at hxa
      cases hh : p'.foldl dangerStep 0 with
      | zero =>
        rw [hh] at hds2
        cases c' with
        | s0 => exact absurd hds2 (by decide)
        | s1 => exact absurd hds2 (by decide)
        | s2 =>
          rw [hh] at hxa
          have e : flipSym (scanMid 0 s2) = s1 := rfl
          rw [e] at hxa
          exact absurd hxa (by decide)
      | succ n =>
        cases n with
        | zero =>
          rw [hh] at hds2
          cases c' with
          | s0 => exact absurd hds2 (by decide)
          | s1 =>
            rw [hh] at hxa
            have e : flipSym (scanMid 1 s1) = s1 := rfl
            rw [e] at hxa
            exact absurd hxa (by decide)
          | s2 => exact absurd hds2 (by decide)
        | succ m =>
          cases m with
          | zero =>
            rw [hh] at hds2
            cases c' <;> exact absurd hds2 (by decide)
          | succ m => omega
    · -- |p| = 2: p = [s1,s1], Tw = [s1,s2,s2,s2], fold u = 1
      have hp_len : p.length = 2 := by omega
      have hpform : p = [s1, s1] := by
        cases p with
        | nil => simp at hp_len
        | cons c1 p1 =>
          cases p1 with
          | nil => simp at hp_len
          | cons c2 p2 =>
            cases p2 with
            | nil =>
              have hfoldp : ([c1, c2]).foldl dangerStep 0 = 2 := ha2p
              cases c1 <;> cases c2 <;>
                first | rfl | exact absurd hfoldp (by decide)
            | cons c3 p3 => simp at hp_len
      have hTw' : tickWord (p ++ [y]) = [s1, s2, s2, s2] := by
        rw [hpform] at hO
        have e : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
        rw [e] at hO
        simp only [List.cons.injEq] at hO
        obtain ⟨rfl, rfl, rfl⟩ := hO
        rw [hform]
        decide
      rw [hTw'] at hTw
      have hulen : u.length = 1 := by
        have := congrArg List.length hTw
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      cases u with
      | nil => simp at hulen
      | cons d u1 =>
        cases u1 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hTw
          obtain ⟨hd1, -, -, -⟩ := hTw
          subst hd1
          exact absurd hfold2 (by decide)
        | cons d2 u2 =>
          simp only [List.length_cons] at hulen
          omega
  · -- ds = 1: Tw[-3] = s1 from the appended block
    have hform : tickWord (p ++ [y]) =
        ((s1 :: flipSym o2 :: O') ++ [s2, s1]) ++ [s1, s2, s2] := by
      unfold tickWord
      rw [visitWord_append_single_fold1 p y hp h1, hO]
      show cStep (o1 :: o2 :: (O' ++ [s2, s1, s1, s2, s2])) = _
      show s1 :: flipSym o2 :: (O' ++ [s2, s1, s1, s2, s2]) = _
      simp [List.append_assoc]
    have htriple := triple_eq_of_append _ u ((s1 :: flipSym o2 :: O') ++ [s2, s1])
      s2 b c s1 s2 s2 hTw hform
    simp at htriple
  · -- ds = 3: Tw[-3] = flip (scanLast a y) ≠ s2 in all death cases
    have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive p 0 (by omega) hp
    have hform : tickWord (p ++ [y]) =
        (s1 :: flipSym o2 :: O') ++
          [flipSym (scanLast (p.foldl dangerStep 0) y), s2, s2] := by
      unfold tickWord
      rw [show visitWord (p ++ [y]) = visitAux 0 (p ++ [y]) from rfl,
        visitAux_die_at_end_shape 0 p y hp h3, hO]
      show cStep (o1 :: o2 :: (O' ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), s2, s2])) = _
      show s1 :: flipSym o2 :: (O' ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), s2, s2]) = _
      simp [List.append_assoc]
    have htriple := triple_eq_of_append _ u
      (s1 :: flipSym o2 :: O')
      s2 b c (flipSym (scanLast (p.foldl dangerStep 0) y)) s2 s2 hTw hform
    simp only [List.cons.injEq] at htriple
    obtain ⟨hxa, -, -⟩ := htriple
    cases hh : p.foldl dangerStep 0 with
    | zero =>
      rw [hh] at h3
      cases y with
      | s0 =>
        rw [hh] at hxa
        have e2 : flipSym (scanLast 0 s0) = s0 := rfl
        rw [e2] at hxa
        exact absurd hxa (by decide)
      | s1 => exact absurd h3 (by decide)
      | s2 => exact absurd h3 (by decide)
    | succ n =>
      cases n with
      | zero =>
        rw [hh] at h3
        cases y with
        | s0 =>
          rw [hh] at hxa
          have e2 : flipSym (scanLast 1 s0) = s0 := rfl
          rw [e2] at hxa
          exact absurd hxa (by decide)
        | s1 => exact absurd h3 (by decide)
        | s2 => exact absurd h3 (by decide)
      | succ m =>
        cases m with
        | zero =>
          rw [hh] at h3
          cases y with
          | s0 =>
            rw [hh] at hxa
            have e2 : flipSym (scanLast 2 s0) = s0 := rfl
            rw [e2] at hxa
            exact absurd hxa (by decide)
          | s1 => exact absurd h3 (by decide)
          | s2 =>
            rw [hh] at hxa
            have e2 : flipSym (scanLast 2 s2) = s1 := rfl
            rw [e2] at hxa
            exact absurd hxa (by decide)
        | succ m => omega


/-- Deadcopy `Inv3` for tails of length `≥ 3`, conditional
on the paired entry-state tail property: folding the tail
prefix `t0` from the entry state reached after
`adjlive ++ pair` never lands in state 2 before an `s2`. -/
theorem inv3_tickWord_of_deadcopy_tail (p : List Sym) (y x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (ht3 : 3 ≤ t.length)
    (hT : ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
      t0.length + 3 = t.length →
      t0.foldl dangerStep
        ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
          [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
            dangerStep 0) = 2 → a ≠ s2) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord (p ++ y :: x :: t) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  obtain ⟨u1, v, t0p, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t0p).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
      s1 :: flipSym o2 :: O' := by
    have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
    rw [hp_eq, jAdjLive_init]
    have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u1) v)) = flipSym o2 := by
      have e := congrArg List.tail hO2
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      have e2 := congrArg List.head? e
      simp at e2
      exact congrArg flipSym e2
    have hoO : (scanMids (dangerStep (dangerStep 0 u1) v) t0p).map flipSym = O' := by
      have e := congrArg List.tail (congrArg List.tail hO2)
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      exact e
    rw [ho2, hoO]
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  intro u a b c hTw_u hfold2u ha2
  subst ha2
  -- t = t0 ++ [a', b', c'] with a' = s2 by triple uniqueness
  have htne : t ≠ [] := by
    intro hempty
    rw [hempty] at ht3
    simp at ht3
  obtain ⟨t1, c', ht1eq⟩ := exists_append_singleton t htne
  have ht1ne : t1 ≠ [] := by
    intro hnil
    rw [hnil] at ht1eq
    simp only [List.nil_append] at ht1eq
    rw [ht1eq] at ht3
    simp at ht3
  obtain ⟨t2, b', ht2eq⟩ := exists_append_singleton t1 ht1ne
  have ht2ne : t2 ≠ [] := by
    intro hnil
    rw [hnil] at ht2eq
    simp only [List.nil_append] at ht2eq
    rw [ht2eq] at ht1eq
    rw [ht1eq] at ht3
    simp at ht3
  obtain ⟨t0, a', ht0eq⟩ := exists_append_singleton t2 ht2ne
  have htform : t = t0 ++ [a', b', c'] := by
    rw [ht1eq, ht2eq, ht0eq]
    simp [List.append_assoc]
  have hform : tickWord (p ++ s2 :: x :: t) =
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0) ++
        [a', b', c'] := by
    rw [hTw, htform]
    simp [List.append_assoc]
  have htriple := triple_eq_of_append _ u
    (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0)
    s2 b c a' b' c' hTw_u hform
  simp only [List.cons.injEq] at htriple
  obtain ⟨ha'a, -, -⟩ := htriple
  -- u = adjlive ++ pair ++ t0 by lengths and take
  have heq : u ++ [s2, b, c] =
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0) ++
        [a', b', c'] := by
    rw [← hTw_u, ← hform]
  have hlen : u.length =
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0).length := by
    have h2 : u.length + 3 =
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
          [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0).length + 3 := by
      have hh := congrArg List.length heq
      simpa only [List.length_append, List.length_cons, List.length_nil] using hh
    exact Nat.add_right_cancel h2
  have hu : u = (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t0) := by
    have e1 : u = (u ++ [s2, b, c]).take u.length := by
      rw [List.take_left]
    rw [e1, heq, hlen, List.take_left]
  -- fold over u = fold over t0 from the entry state
  have hfoldt : t0.foldl dangerStep
      ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x]).foldl
          dangerStep 0) = 2 := by
    rw [hu] at hfold2u
    have e := hfold2u
    simp only [List.append_assoc] at e
    rw [List.foldl_append] at e
    rw [List.foldl_append] at e
    rw [List.foldl_append]
    exact e
  have hlen_t0 : t0.length + 3 = t.length := by
    have hh := congrArg List.length htform
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  exact hT t0 a' b' c' htform hlen_t0 hfoldt ha'a.symm


/-- Assembly skeleton: if every deadcopy residue at every
step is non-bad (given safety history up to that step),
then every iterate is non-bad. -/
theorem notBad_all_of_hres
    (hres : ∀ (n : Nat), (∀ k, k ≤ n → ¬ BadConfig (tickIter k)) →
      ∀ (p : List Sym) (y x : Sym) (t : List Sym),
        tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
        dangerStep (p.foldl dangerStep 0) y = 3 →
        ¬ BadConfig (tickWord (tickIter n))) :
    ∀ n, ¬ BadConfig (tickIter n) :=
  notBad_all_of_hbad_step (fun n Hbad =>
    notBad_succ_of_deadcopy_residue n Hbad (hres n Hbad))

/-- The `ae = 2` deadcopy residue at any iterate, given
non-badness up to that iterate. -/
theorem notBad_tickWord_of_deadcopy_ae2_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hhead : ∃ r, tickIter n = s1 :: r :=
    (tickIter_safe_of_notBad_le n Hbad).2.2.2
  have hp2 : 2 ≤ p.length :=
    death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  rw [hw]
  exact not_badConfig_tickWord_of_deadcopy_ae2 p y x t hz hp hd hp2 hae2


/-- Endings induction: assuming non-badness and `Inv3` at
every iterate, every iterate ends in `[s1,s1]` or `[s2,s2]`. -/
theorem tickIter_endings_of_notBad_inv3
    (hBad : ∀ n, ¬ BadConfig (tickIter n))
    (hInv3 : ∀ (n : Nat) (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2) :
    ∀ n, (∃ u, tickIter n = u ++ [s1, s1]) ∨
      (∃ u, tickIter n = u ++ [s2, s2]) := by
  intro n
  induction n with
  | zero =>
    right
    exact ⟨[s1], rfl⟩
  | succ n ih =>
    have hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k) :=
      fun k hk => (tickIter_safe_of_notBad_le k (fun j _ => hBad j)).2.1
    have hnd : ¬ Dangerous (tickIter n) := hsafe n (Nat.le_refl n)
    have hlen3 : 3 ≤ (tickIter n).length := tickIter_length_ge_three n hsafe
    have hhead : ∃ r, tickIter n = s1 :: r :=
      (tickIter_safe_of_notBad_le n (fun k _ => hBad k)).2.2.2
    have hdeath : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
        tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
        dangerStep (p.foldl dangerStep 0) y = 3 →
        2 ≤ p.length ∧ t.length ≠ 1 :=
      fun p y x t hw hp hd =>
        hdeath_bundle (tickIter n) (tickIter_zeroFree n) hhead
          (hInv3 n) p y x t hw hp hd
    exact tickWord_endings_step (tickIter n) hnd hlen3 (tickIter_zeroFree n) ih hdeath

/-- The `ae = 3`, `[s2,s2]`-ending deadcopy residue at an
iterate whose word ends in `[s2,s2]` (tail length `≥ 2`). -/
theorem notBad_tickWord_of_deadcopy_ae3_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hend : ∃ u, tickIter n = u ++ [s2, s2])
    (hInv3n : ∀ (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2)
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (ht2 : 2 ≤ t.length)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hhead : ∃ r, tickIter n = s1 :: r :=
    (tickIter_safe_of_notBad_le n Hbad).2.2.2
  have hp2 : 2 ≤ p.length :=
    death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  -- t = t0 ++ [s2, s2] from the endings of tickIter n
  have htne : t ≠ [] := by
    intro hnil
    rw [hnil] at ht2
    simp at ht2
  obtain ⟨t1, d, ht1eq⟩ := exists_append_singleton t htne
  have ht1ne : t1 ≠ [] := by
    intro hnil
    rw [hnil] at ht1eq
    simp only [List.nil_append] at ht1eq
    rw [ht1eq] at ht2
    simp at ht2
  obtain ⟨t0, c, ht0eq⟩ := exists_append_singleton t1 ht1ne
  have htform : t = t0 ++ [c, d] := by
    rw [ht1eq, ht0eq]
    simp [List.append_assoc]
  have hdrop_t : (tickIter n).drop ((tickIter n).length - 2) = [c, d] := by
    have e : tickIter n = (p ++ y :: x :: t0) ++ [c, d] := by
      rw [hw, htform]
      simp [List.append_assoc]
    rw [e]
    exact drop_last_eq (p ++ y :: x :: t0) [c, d]
  obtain ⟨u, hu⟩ := hend
  have hdrop2 : (tickIter n).drop ((tickIter n).length - 2) = [s2, s2] := by
    rw [hu]
    exact drop_last_eq u [s2, s2]
  rw [hdrop2] at hdrop_t
  simp only [List.cons.injEq] at hdrop_t
  obtain ⟨rfl, rfl, -⟩ := hdrop_t
  rw [htform] at hz
  rw [hw, htform]
  exact not_badConfig_tickWord_of_deadcopy_ae3_ends22 p y x t0 hz hp hd hp2 hae3


/-- Ae1 deadcopy residue at `p = [s1,s1]` with `x = s1`:
the tick output is `[s1,s2,s1,s2] ++ t`, whose fold dies
at the fourth cell; non-badness reduces to the tail
reg/kill property `hT`. -/
theorem notBad_tickWord_of_deadcopy_one_one_iter (n : Nat)
    (p : List Sym) (t : List Sym)
    (hw : tickIter n = [s1, s1] ++ s2 :: s1 :: t)
    (hT : ∀ (x' : Sym) (t' : List Sym), t = x' :: t' →
      (([s1, s1, flipSym x'] ++ t').foldl dangerStep 2) ≠ 2 ∨
        (∃ u s, Kills s ∧ t' = u ++ s)) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hp : AliveFrom 0 ([s1, s1] : List Sym) := aliveFrom_one_one
  have hd : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by
    decide
  have hform : tickWord ([s1, s1] ++ s2 :: s1 :: t) =
      [s1, s2, s1, s2] ++ t := by
    unfold tickWord
    rw [show visitWord ([s1, s1] ++ s2 :: s1 :: t) =
        visitAux 0 ([s1, s1] ++ s2 :: s1 :: t) from rfl,
      visitAux_deadcopy_shape 0 [s1, s1] s2 s1 t hp hd]
    have e1 : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
    rw [e1]
    show cStep (s2 :: s1 :: ([flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2),
      flipSym s1] ++ t)) = _
    show s1 :: flipSym s1 :: ([flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2),
      flipSym s1] ++ t) = _
    have e2 : flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2) = s1 := rfl
    have e3 : flipSym s1 = s2 := rfl
    rw [e2, e3]
    rfl
  rw [hw]
  refine not_badConfig_of_fold_three_prefix [s1, s2, s1, s2] t _ hform (by decide) ?_
  intro pre z post o1 o2 O' hAeq hz3 hmin hO' x' t' hpost
  cases pre with
  | nil =>
    simp [scanMids] at hO'
  | cons c1 pre1 =>
    cases pre1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hAeq
      obtain ⟨rfl, rfl, rfl⟩ := hAeq
      exact absurd hz3 (by decide)
    | cons c2 pre2 =>
      cases pre2 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hAeq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hAeq
        exact absurd hz3 (by decide)
      | cons c3 pre3 =>
        cases pre3 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hAeq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hAeq
          have eouts : (scanMids 0 [s1, s2, s1]).map flipSym = [s2, s2, s1] := by
            decide
          rw [eouts] at hO'
          simp only [List.cons.injEq] at hO'
          obtain ⟨rfl, rfl, rfl⟩ := hO'
          simp only [List.nil_append] at hpost
          show (([s1, s1, flipSym x'] ++ t').foldl dangerStep 2) ≠ 2 ∨
            (∃ u s, Kills s ∧ t' = u ++ s)
          exact hT x' t' hpost
        | cons c4 pre4 =>
          have hlen := congrArg List.length hAeq
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega


/-- Long-prefix `ae ≠ 3` deadcopy residue at an iterate:
the `J` hit is already reached at the concrete prefix
`[s1,s2,s1,s1,s2]` and persists, so the hit core applies. -/
theorem notBad_tickWord_of_deadcopy_hit_iter (n : Nat)
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hpre : ∃ p', p = [s1, s2, s1, s1, s2] ++ p')
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  obtain ⟨p', hp'⟩ := hpre
  have hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true := by
    have hbase : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0)
        [s1, s2, s1, s1, s2]).2.2.2.2.2.2.1 = true := by decide
    have happ : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        jRun (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s2, s1, s1, s2]) p' := by
      rw [hp']
      exact List.foldl_append ..
    rw [happ]
    exact jRun_hit_of_hit _ p' hbase
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae
  have hp2 : 2 ≤ p.length := by
    rw [hp']
    simp
  obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
      rw [hp_eq]
      exact ⟨flipSym (scanMid 0 u),
        flipSym (scanMid (dangerStep 0 u) v),
        (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym, rfl⟩
    obtain ⟨o1, o2, O', hO⟩ := houts
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
      rw [hp_eq, jAdjLive_init]
      have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u) v)) = flipSym o2 := by
        have e := congrArg List.tail hO2
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        have e2 := congrArg List.head? e
        simp at e2
        exact congrArg flipSym e2
      have hoO : (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym = O' := by
        have e := congrArg List.tail (congrArg List.tail hO2)
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        exact e
      rw [ho2, hoO]
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  rw [hw]
  exact not_badConfig_of_jHit_core p (p ++ s2 :: x :: t)
    ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)
    hz_p hhit hmissAdj hTw


/-- J-hit deadcopy residue at an iterate: hit hypothesis
directly, so the hit core applies. -/
theorem notBad_tickWord_of_deadcopy_jhit_iter (n : Nat)
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hhead : ∃ r, p = s1 :: r)
    (hhit : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true)
    (hae : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≠ 3) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  have hmissAdj : ∀ pre post,
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post →
      (pre.foldl dangerStep 0) ≠ 3 :=
    adjMiss_of_a2_ne_three p hae
  have hp2 : 2 ≤ p.length := by
    obtain ⟨r', hr'⟩ := hhead
    cases p with
    | nil => simp at hr'
    | cons c r =>
      simp only [List.cons.injEq] at hr'
      obtain ⟨rfl, -⟩ := hr'
      cases r with
      | nil => exact absurd hfold2 (by decide)
      | cons c2 r2 => simp
  obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
      rw [hp_eq]
      exact ⟨flipSym (scanMid 0 u),
        flipSym (scanMid (dangerStep 0 u) v),
        (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym, rfl⟩
    obtain ⟨o1, o2, O', hO⟩ := houts
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
      rw [hp_eq, jAdjLive_init]
      have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u) v)) = flipSym o2 := by
        have e := congrArg List.tail hO2
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        have e2 := congrArg List.head? e
        simp at e2
        exact congrArg flipSym e2
      have hoO : (scanMids (dangerStep (dangerStep 0 u) v) t0).map flipSym = O' := by
        have e := congrArg List.tail (congrArg List.tail hO2)
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        exact e
      rw [ho2, hoO]
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  rw [hw]
  exact not_badConfig_of_jHit_core p (p ++ s2 :: x :: t)
    ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)
    hz_p hhit hmissAdj hTw



/-- The fp1-nohit residue `p = [s1,s2,s1]` at an iterate
whose word ends in `[s2,s2]`: discharged by the collapsed
route with the `[s2,s2]`-ending tail condition. -/
theorem notBad_tickWord_of_deadcopy_fp1_nohit_iter (n : Nat)
    (hend : ∃ u, tickIter n = u ++ [s2, s2])
    (x : Sym) (t : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (ht2 : 2 ≤ t.length) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ tickIter n, z ≠ s0 := tickIter_zeroFree n
  have hx : x ≠ s0 := by
    apply hz
    rw [hw]
    exact List.mem_append_right _ (by simp)
  have htne : t ≠ [] := by
    intro hnil
    rw [hnil] at ht2
    simp at ht2
  obtain ⟨t1, d, ht1eq⟩ := exists_append_singleton t htne
  have ht1ne : t1 ≠ [] := by
    intro hnil
    rw [hnil] at ht1eq
    simp only [List.nil_append] at ht1eq
    rw [ht1eq] at ht2
    simp at ht2
  obtain ⟨t0, c, ht0eq⟩ := exists_append_singleton t1 ht1ne
  have htform : t = t0 ++ [c, d] := by
    rw [ht1eq, ht0eq]
    simp [List.append_assoc]
  have hdrop_t : (tickIter n).drop ((tickIter n).length - 2) = [c, d] := by
    have e : tickIter n = ([s1, s2, s1] ++ s2 :: x :: t0) ++ [c, d] := by
      rw [hw, htform]
      simp [List.append_assoc]
    rw [e]
    exact drop_last_eq ([s1, s2, s1] ++ s2 :: x :: t0) [c, d]
  obtain ⟨u, hu⟩ := hend
  have hdrop2 : (tickIter n).drop ((tickIter n).length - 2) = [s2, s2] := by
    rw [hu]
    exact drop_last_eq u [s2, s2]
  rw [hdrop2] at hdrop_t
  simp only [List.cons.injEq] at hdrop_t
  obtain ⟨rfl, rfl, -⟩ := hdrop_t
  have hzt : ∀ z ∈ t, z ≠ s0 := by
    intro z hzm
    apply hz
    rw [hw]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzm))
  rw [hw, htform]
  exact not_badConfig_tickWord_fp1_nohit_collapsed x (t0 ++ [s2, s2]) hx
    (by rw [← htform]; exact hzt) (collapsed_ok_of_tail_ends_s2s2' x t0)


/-- Ae3 deadcopy residue at an iterate whose tail ends in
a killing suffix: discharged by the generic kill-ending
closer. -/
theorem notBad_tickWord_of_deadcopy_ae3_killending_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3)
    (L t0 : List Sym) (hL : Kills L) (htform : t = t0 ++ L) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hhead : ∃ r, tickIter n = s1 :: r :=
    (tickIter_safe_of_notBad_le n Hbad).2.2.2
  have hp2 : 2 ≤ p.length :=
    death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
  have hz : ∀ z ∈ p ++ y :: x :: (t0 ++ L), z ≠ s0 := by
    rw [← htform, ← hw]
    exact tickIter_zeroFree n
  rw [hw, htform]
  exact not_badConfig_tickWord_of_deadcopy_ae3_of_kill_ending p y x t0 L hL
    hz hp hd hp2 hae3


/-- Classification of `ae = 1` deadcopy deaths at iterates:
the death prefix is forced to be `[s1,s1]`. -/
theorem eq_one_one_of_ae1_death_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1) :
    p = [s1, s1] := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, -⟩ := death_eq_two_s2 p y x t hz hp hd
  have hple2 : p.length ≤ 2 := ae1_length_le_two p hz_p hp hfold2 hae1
  have hhead : ∃ r, tickIter n = s1 :: r :=
    (tickIter_safe_of_notBad_le n Hbad).2.2.2
  have hp2 : 2 ≤ p.length :=
    death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
  have hlen2 : p.length = 2 := by omega
  obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have ht0 : t0 = [] := by
    have hh := congrArg List.length hp_eq
    simp only [List.length_cons] at hh
    rw [hlen2] at hh
    cases t0 with
    | nil => rfl
    | cons c r => simp at hh
  subst ht0
  have hu : u = s1 := by
    obtain ⟨r, hr⟩ := hhead
    rw [hr, hp_eq] at hw
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
    exact hw.1.symm
  have hv : v = s1 := by
    have hvmem : v ∈ p := by
      rw [hp_eq]
      exact List.mem_cons_of_mem _ (by simp)
    have hvne : v ≠ s0 := hz_p v hvmem
    cases v with
    | s0 => exact absurd rfl hvne
    | s1 => rfl
    | s2 =>
      rw [hp_eq, hu] at hfold2
      exact absurd hfold2 (by decide)
  rw [hp_eq, hu, hv]


-- Filter F_ae0: among reachable joint states, `a = 2 ∧ a2 = 0`
-- only occurs with hit already set, or at index 3 with
-- pattern offset 0 or 2.
set_option maxRecDepth 8192 in
theorem jGood_ae0_dichotomy :
    jGoodList.all (fun s => !(s.1 == 2 && s.2.2.1 == 0) ||
      (s.2.2.2.2.2.2.1 ||
        (s.2.2.2.2.2.2.2.2 == 3 && s.2.2.2.2.2.2.2.1 == 0) ||
        (s.2.2.2.2.2.2.2.2 == 3 && s.2.2.2.2.2.2.2.1 == 2))) = true := rfl

/-- Dichotomy for `ae = 0` deadcopy deaths at iterates:
either the `J` hit is set (handled by
`notBad_tickWord_of_deadcopy_hit_iter` when the concrete
hit prefix `[s1,s2,s1,s1,s2]` occurs — otherwise the
residue needs the hit core directly), or the death prefix
is exactly `[s1,s2,s1]`. -/
theorem ae0_branch_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae0 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0) :
    (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true ∨
      p = [s1, s2, s1] := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  obtain ⟨hfold2, -⟩ := death_eq_two_s2 p y x t hz hp hd
  have hmem : jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p ∈ jGoodList :=
    jRun_mem _ jGood_init p hz_p hp
  have hall0 := jGood_ae0_dichotomy
  rw [List.all_eq_true] at hall0
  have h1 := hall0 _ hmem
  have ha1 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 = 2 := by
    rw [jRun_fst]
    exact hfold2
  have hb1 : ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).1 == 2) = true := by
    simp [ha1]
  have hb2 : ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 == 0) = true := by
    simp [hae0]
  rw [hb1, hb2] at h1
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h1
  have hbranch : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.1 = true ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.2 = 3 := by
    rcases h1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h.1
    · exact Or.inr h.1
  rcases hbranch with hhit | hidx3
  · left
    exact hhit
  · right
    have hidxle : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.2 ≤ 3 := by
      omega
    have hidxeq : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.2.2.2.2.2.2 =
        min p.length 6 := jRun_idx_init p
    have hple3 : p.length ≤ 3 := by omega
    have hhead : ∃ r, tickIter n = s1 :: r :=
      (tickIter_safe_of_notBad_le n Hbad).2.2.2
    have hp2 : 2 ≤ p.length :=
      death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
    have hlen : p.length = 2 ∨ p.length = 3 := by omega
    obtain ⟨u, v, t0, hp_eq⟩ : ∃ u v t0, p = u :: v :: t0 := by
      cases p with
      | nil => simp at hp2
      | cons c1 p1 =>
        cases p1 with
        | nil => simp at hp2
        | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
    have hu : u = s1 := by
      obtain ⟨r, hr⟩ := hhead
      rw [hr, hp_eq] at hw
      simp only [List.cons_append, List.cons.injEq] at hw
      exact hw.1.symm
    have hvne' : v ≠ s0 := by
      apply hz_p
      rw [hp_eq]
      exact List.mem_cons_of_mem _ (by simp)
    have hv : v = s1 ∨ v = s2 := by
      cases v with
      | s0 => exact absurd rfl hvne'
      | s1 => exact Or.inl rfl
      | s2 => exact Or.inr rfl
    have ht0cases : t0 = [] ∨ ∃ w, t0 = [w] := by
      rcases hlen with h | h
      · left
        have hh := congrArg List.length hp_eq
        simp only [List.length_cons] at hh
        rw [h] at hh
        cases t0 with
        | nil => rfl
        | cons c r => simp at hh
      · right
        have hh := congrArg List.length hp_eq
        simp only [List.length_cons] at hh
        rw [h] at hh
        cases t0 with
        | nil => simp at hh
        | cons c r =>
          cases r with
          | nil => exact ⟨c, rfl⟩
          | cons c2 r2 => simp at hh
    rcases ht0cases with ht0 | ⟨w, ht0⟩
    · subst ht0
      exfalso
      have hlenp : p.length = 2 := by
        rw [hp_eq]
        rfl
      omega
    · subst ht0
      have hwne : w ≠ s0 := by
        apply hz_p
        rw [hp_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp))
      rw [hp_eq, hu] at hfold2
      rw [hp_eq, hu]
      rcases hv with rfl | rfl
      · cases w with
        | s0 => exact absurd rfl hwne
        | s1 => exact absurd hfold2 (by decide)
        | s2 => exact absurd hfold2 (by decide)
      · cases w with
        | s0 => exact absurd rfl hwne
        | s1 => rfl
        | s2 => exact absurd hfold2 (by decide)


/-- Residue dispatcher: case split on the adjusted end
`ae` of the death prefix, dispatching to the discharged
branches (`ae = 2`; `ae = 3` with `[s2,s2]` endings at
`tickIter n`; `ae = 0` via the dichotomy's hit branch and
the `[s2,s2]`-ending fp1nohit branch); the remaining
branches are isolated as hypotheses `hAe3` (ae=3 rest),
`hOneOne` (ae=1, forcing `p=[s1,s1]`), and `hFp11`
(ae=0, `p=[s1,s2,s1]`, `[s1,s1]`-ending tails). -/
theorem hres_dispatcher (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hInv3n : ∀ (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2)
    (hAe3 : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
      ¬ BadConfig (tickWord (tickIter n)))
    (hOneOne : ∀ (t : List Sym) (x : Sym),
      tickIter n = [s1, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n)))
    (hFp11 : ∀ (x : Sym) (t : List Sym),
      tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n)))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    rw [← hw]
    exact tickIter_zeroFree n
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  have haele : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≤ 3 := by
    have h2 := jRun_a2 (0, 0, 0, 0, 0, 0, false, 0, 0) p
    rw [h2]
    exact dangerFold_le_three_from2 _ 0 (by decide)
  have haecases : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 := by omega
  rcases haecases with hae | hae | hae | hae
  · -- ae = 0: dichotomy
    rcases ae0_branch_iter n Hbad p y x t hw hp hd hae with hhit | hp121
    · -- hit branch: generic jhit discharge (ae = 0 ≠ 3)
      have hheadp : ∃ r, p = s1 :: r := by
        have hhead : ∃ r, tickIter n = s1 :: r :=
          (tickIter_safe_of_notBad_le n Hbad).2.2.2
        have hp2 : 2 ≤ p.length :=
          death_position_ge_two (tickIter n) (tickIter_zeroFree n) hhead p y x t hw hp hd
        obtain ⟨r, hr⟩ := hhead
        cases p with
        | nil => simp at hp2
        | cons c r' =>
          refine ⟨r', ?_⟩
          rw [List.cons_append] at hw
          rw [hr] at hw
          simp only [List.cons.injEq] at hw
          rw [hw.1]
      exact notBad_tickWord_of_deadcopy_jhit_iter n p y x t hw hp hd hheadp hhit
        (by rw [hae]; decide)
    · -- p = [1,2,1]: endings dispatch
      have hdeath := hdeath_bundle (tickIter n) (tickIter_zeroFree n)
        (tickIter_safe_of_notBad_le n Hbad).2.2.2 hInv3n p y x t hw hp hd
      have ht1ne : t.length ≠ 1 := hdeath.2
      by_cases h22 : ∃ u, tickIter n = u ++ [s2, s2]
      · have hy2 : y = s2 := (death_eq_two_s2 p y x t hz hp hd).2
        subst hy2
        rw [hp121] at hw
        by_cases ht2 : 2 ≤ t.length
        · exact notBad_tickWord_of_deadcopy_fp1_nohit_iter n h22 x t hw ht2
        · exact hFp11 x t hw
      · have hy2 : y = s2 := (death_eq_two_s2 p y x t hz hp hd).2
        subst hy2
        exact hFp11 x t (by rwa [hp121] at hw)
  · -- ae = 1: classification p = [1,1]
    have hp11 : p = [s1, s1] := eq_one_one_of_ae1_death_iter n Hbad p y x t hw hp hd hae
    obtain ⟨hfoldy, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
    subst hy2
    rw [hp11] at hw
    exact hOneOne t x hw
  · -- ae = 2: discharged
    exact notBad_tickWord_of_deadcopy_ae2_iter n Hbad p y x t hw hp hd hae
  · -- ae = 3: endings dispatch
    have hdeath := hdeath_bundle (tickIter n) (tickIter_zeroFree n)
      (tickIter_safe_of_notBad_le n Hbad).2.2.2 hInv3n p y x t hw hp hd
    have ht1ne : t.length ≠ 1 := hdeath.2
    by_cases h22 : ∃ u, tickIter n = u ++ [s2, s2]
    · by_cases ht2 : 2 ≤ t.length
      · exact notBad_tickWord_of_deadcopy_ae3_iter n Hbad h22 hInv3n p y x t hw hp hd ht2 hae
      · exact hAe3 p y x t hw hp hd hae
    · exact hAe3 p y x t hw hp hd hae


/-- Bounded endings induction: from non-badness and `Inv3`
up to `n`, the endings at `n`. -/
theorem tickIter_endings_bounded (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hInv3 : ∀ (k : Nat), k ≤ n → ∀ (u : List Sym) (a b c : Sym),
      tickIter k = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2) :
    (∃ u, tickIter n = u ++ [s1, s1]) ∨
      (∃ u, tickIter n = u ++ [s2, s2]) := by
  induction n with
  | zero =>
    right
    exact ⟨[s1], rfl⟩
  | succ n ih =>
    have Hbadn : ∀ k, k ≤ n → ¬ BadConfig (tickIter k) :=
      fun k hk => Hbad k (Nat.le_succ_of_le hk)
    have hInv3n : ∀ (k : Nat), k ≤ n → ∀ (u : List Sym) (a b c : Sym),
        tickIter k = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 :=
      fun k hk => hInv3 k (Nat.le_succ_of_le hk)
    have ih' := ih Hbadn hInv3n
    have hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k) :=
      fun k hk => (tickIter_safe_of_notBad_le k (fun j hj => Hbadn j (Nat.le_trans hj hk))).2.1
    have hnd : ¬ Dangerous (tickIter n) := hsafe n (Nat.le_refl n)
    have hlen3 : 3 ≤ (tickIter n).length := tickIter_length_ge_three n hsafe
    have hhead : ∃ r, tickIter n = s1 :: r :=
      (tickIter_safe_of_notBad_le n Hbadn).2.2.2
    have hendn := hInv3n n (Nat.le_refl n)
    have hdeath : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
        tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
        dangerStep (p.foldl dangerStep 0) y = 3 →
        2 ≤ p.length ∧ t.length ≠ 1 :=
      fun p y x t hw hp hd =>
        hdeath_bundle (tickIter n) (tickIter_zeroFree n) hhead
          hendn p y x t hw hp hd
    exact tickWord_endings_step (tickIter n) hnd hlen3 (tickIter_zeroFree n) ih' hdeath

/-- Final assembly: from `Inv3` at all iterates and the
three remaining gap properties (ae=3 rest, ae=1 at
`[s1,s1]`, fp1nohit `[s1,s1]` tails), every iterate is
non-bad. -/
theorem notBad_all_of_gaps_and_inv3
    (hInv3 : ∀ (n : Nat) (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2)
    (hAe3 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
      ¬ BadConfig (tickWord (tickIter n)))
    (hOneOne : ∀ (n : Nat) (t : List Sym) (x : Sym),
      tickIter n = [s1, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n)))
    (hFp11 : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n))) :
    ∀ n, ¬ BadConfig (tickIter n) := by
  apply notBad_all_of_hres
  intro n Hn p y x t hw hp hd
  exact hres_dispatcher n Hn (hInv3 n) (hAe3 n) (hOneOne n) (hFp11 n) p y x t hw hp hd

/-- WC-112 assembly: `CounterSafe` from `Inv3` at all
iterates plus the three gap properties. -/
theorem counterSafe_of_gaps_and_inv3
    (hInv3 : ∀ (n : Nat) (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2)
    (hAe3 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
      ¬ BadConfig (tickWord (tickIter n)))
    (hOneOne : ∀ (n : Nat) (t : List Sym) (x : Sym),
      tickIter n = [s1, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n)))
    (hFp11 : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n))) :
    Targets.CounterSafe :=
  counterSafe_of_notBad (notBad_all_of_gaps_and_inv3 hInv3 hAe3 hOneOne hFp11)


/-- Fp1nohit residue at an iterate ending in `[s1,s1]`,
with the tail ending in a covered killing suffix `L`:
the collapsed condition is supplied for the concrete
suffix forms. -/
theorem notBad_tickWord_of_deadcopy_fp1_nohit_11_iter (n : Nat)
    (x : Sym) (t L t0 : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (htform : t = t0 ++ L)
    (hcond : ∀ bs x'' t'',
      (([s1, flipSym x] ++ (t0 ++ L))) = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s)) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ tickIter n, z ≠ s0 := tickIter_zeroFree n
  have hx : x ≠ s0 := by
    apply hz
    rw [hw]
    exact List.mem_append_right _ (by simp)
  have hzt : ∀ z ∈ t, z ≠ s0 := by
    intro z hzm
    apply hz
    rw [hw]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzm))
  rw [hw, htform]
  exact not_badConfig_tickWord_fp1_nohit_collapsed x (t0 ++ L) hx
    (by rw [← htform]; exact hzt) hcond

/-- Fp1nohit `[s1,s1]`-tail discharge for `[s2,s2,s1,s1,s1]`
endings. -/
theorem notBad_tickWord_of_deadcopy_fp1_nohit_ends22111_iter (n : Nat)
    (x : Sym) (t0 t : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (htform : t = t0 ++ [s2, s2, s1, s1, s1]) :
    ¬ BadConfig (tickWord (tickIter n)) :=
  notBad_tickWord_of_deadcopy_fp1_nohit_11_iter n x t
    [s2, s2, s1, s1, s1] t0 hw htform
    (collapsed_ok_of_tail_ends_22111 x t0)

/-- Fp1nohit `[s1,s1]`-tail discharge for `[s2,s1,s1]`
endings. -/
theorem notBad_tickWord_of_deadcopy_fp1_nohit_ends211_iter (n : Nat)
    (x : Sym) (t0 t : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (htform : t = t0 ++ [s2, s1, s1]) :
    ¬ BadConfig (tickWord (tickIter n)) :=
  notBad_tickWord_of_deadcopy_fp1_nohit_11_iter n x t
    [s2, s1, s1] t0 hw htform
    (collapsed_ok_of_tail_ends_two_one_one x t0)

/-- Fp1nohit `[s1,s1]`-tail discharge for
`[s2,s2,s1,s2,s1,s1,s1]` endings. -/
theorem notBad_tickWord_of_deadcopy_fp1_nohit_ends2212111_iter (n : Nat)
    (x : Sym) (t0 t : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (htform : t = t0 ++ [s2, s2, s1, s2, s1, s1, s1]) :
    ¬ BadConfig (tickWord (tickIter n)) :=
  notBad_tickWord_of_deadcopy_fp1_nohit_11_iter n x t
    [s2, s2, s1, s2, s1, s1, s1] t0 hw htform
    (collapsed_ok_of_tail_ends_2212111 x t0)


/-- `[s2,s2,s1,s1,s1,s1,s1,s1]` kills. -/
theorem kills_22111111 : Kills [s2, s2, s1, s1, s1, s1, s1, s1] := by
  rw [kills_iff2]
  intro n hn
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · omega

/-- `[s2,s1,s1,s1,s1,s1,s1,s1,s1]` kills. -/
theorem kills_211111111 : Kills [s2, s1, s1, s1, s1, s1, s1, s1, s1] := by
  rw [kills_iff2]
  intro n hn
  rcases n with _ | _ | _ | _ | n
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Ae3 residue at an iterate with `[s2,s2,s1,s1,s1,s1,s1,s1]`-
ending tail. -/
theorem notBad_tickWord_of_deadcopy_ae3_ends22111111_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t t0 : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3)
    (htform : t = t0 ++ [s2, s2, s1, s1, s1, s1, s1, s1]) :
    ¬ BadConfig (tickWord (tickIter n)) :=
  notBad_tickWord_of_deadcopy_ae3_killending_iter n Hbad p y x t hw hp hd hae3
    [s2, s2, s1, s1, s1, s1, s1, s1] t0 kills_22111111 htform

/-- Ae3 residue at an iterate with
`[s2,s1,s1,s1,s1,s1,s1,s1,s1]`-ending tail. -/
theorem notBad_tickWord_of_deadcopy_ae3_ends211111111_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t t0 : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3)
    (htform : t = t0 ++ [s2, s1, s1, s1, s1, s1, s1, s1, s1]) :
    ¬ BadConfig (tickWord (tickIter n)) :=
  notBad_tickWord_of_deadcopy_ae3_killending_iter n Hbad p y x t hw hp hd hae3
    [s2, s1, s1, s1, s1, s1, s1, s1, s1] t0 kills_211111111 htform


/-- `Inv3` for deadcopy ticks whose adjusted live word
already folds to `3` (ae=3 or `J`-hit), with nonempty
tail: the fold of any last‑3 prefix `u` still passes
through the hit cell inside the adjusted word, hence
equals `3`, contradicting `= 2`. -/
theorem inv3_tickWord_of_deadcopy_fold3 (p : List Sym) (y x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (ht1 : t ≠ [])
    (hfoldadj : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
      dangerStep 0 = 3) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord (p ++ y :: x :: t) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  obtain ⟨hfoldp, hy2⟩ := death_eq_two_s2 p y x t hz hp hd
  subst hy2
  obtain ⟨u1, v, t0, hp_eq⟩ : ∃ u1 v t0, p = u1 :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have hTw : tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
      rw [hp_eq]
      exact ⟨flipSym (scanMid 0 u1),
        flipSym (scanMid (dangerStep 0 u1) v),
        (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym, rfl⟩
    obtain ⟨o1, o2, O', hO⟩ := houts
    have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
        s1 :: flipSym o2 :: O' := by
      have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
      rw [hp_eq, jAdjLive_init]
      have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u1) v)) = flipSym o2 := by
        have e := congrArg List.tail hO2
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        have e2 := congrArg List.head? e
        simp at e2
        exact congrArg flipSym e2
      have hoO : (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym = O' := by
        have e := congrArg List.tail (congrArg List.tail hO2)
        rw [hp_eq] at e
        simp only [scanMids, List.map_cons, List.tail_cons] at e
        exact e
      rw [ho2, hoO]
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: t) =
        visitAux 0 (p ++ s2 :: x :: t) from rfl,
      visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
    show cStep (o1 :: o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
    show s1 :: flipSym o2 :: (O' ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
    simp [List.append_assoc]
  intro u a b c hu hfold2u _
  have htle : 1 ≤ t.length := by
    cases t with
    | nil => exact absurd rfl ht1
    | cons d r => simp
  have hulen : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).length ≤ u.length := by
    have h1 := congrArg List.length hu
    have h2 := congrArg List.length hTw
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
    have hadjlen : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).length = p.length :=
      jAdjLive_length _ _
    omega
  have heq : u ++ [a, b, c] =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
    rw [← hu, hTw]
  rcases List.append_eq_append_iff.mp heq with h | h
  · obtain ⟨cs, hcs, hcs2⟩ := h
    have hcs0 : cs = [] := by
      have hlen := congrArg List.length hcs2
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have : cs.length = 0 := by omega
      exact List.length_eq_zero_iff.mp this
    subst hcs0
    simp only [List.append_nil] at hcs
    have hfold3 : u.foldl dangerStep 0 = 3 := by
      rw [← hcs]
      exact hfoldadj
    rw [hfold3] at hfold2u
    exact absurd hfold2u (by decide)
  · obtain ⟨cs, hcs, -⟩ := h
    have hfold3 : u.foldl dangerStep 0 = 3 := by
      rw [hcs, List.foldl_append, hfoldadj]
      exact dangerFold_three _
    rw [hfold3] at hfold2u
    exact absurd hfold2u (by decide)

/-- `Inv3` for fp1nohit ticks with tail length `≤ 2`:
`Tw = [s1,s1,s1] ++ ([s1,flipSym x] ++ t)` concretely,
and a finite check on the cells shows no violation. -/
theorem inv3_tickWord_fp1nohit_small (x : Sym) (t : List Sym)
    (hx : x ≠ s0)
    (hz : ∀ z ∈ [s1, s2, s1] ++ s2 :: x :: t, z ≠ s0)
    (ht2 : t.length ≤ 2) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord ([s1, s2, s1] ++ s2 :: x :: t) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  have hshape := tickWord_fp1_nohit_shape x t hx
  intro u a b c hu hf ha2
  subst ha2
  rw [hshape] at hu
  have hu2 : u = ([s1, s1, s1] ++ ([s1, flipSym x] ++ t)).take u.length := by
    rw [hu]
    exact List.take_left.symm
  have hd2 : [s2, b, c] =
      ([s1, s1, s1] ++ ([s1, flipSym x] ++ t)).drop u.length := by
    rw [hu]
    exact List.drop_left.symm
  have hlen : u.length + 3 = 5 + t.length := by
    have h1 := congrArg List.length hu
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  rw [hu2] at hf
  cases t with
  | nil =>
    simp only [List.length_nil] at hlen
    cases x with
    | s0 => exact absurd rfl hx
    | s1 =>
      have e : u.length = 2 := by omega
      rw [e] at hf hd2
      first
        | exact absurd hf (by decide)
        | have hhead := congrArg List.head? hd2
          simp at hhead
    | s2 =>
      have e : u.length = 2 := by omega
      rw [e] at hf hd2
      first
        | exact absurd hf (by decide)
        | have hhead := congrArg List.head? hd2
          simp at hhead
  | cons c1 r =>
    cases r with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hc1 : c1 ≠ s0 := by
        apply hz
        simp
      cases c1 with
      | s0 => exact absurd rfl hc1
      | s1 =>
        cases x with
        | s0 => exact absurd rfl hx
        | s1 =>
          have e : u.length = 3 := by omega
          rw [e] at hf hd2
          first
            | exact absurd hf (by decide)
            | have hhead := congrArg List.head? hd2
              simp at hhead
        | s2 =>
          have e : u.length = 3 := by omega
          rw [e] at hf hd2
          first
            | exact absurd hf (by decide)
            | have hhead := congrArg List.head? hd2
              simp at hhead
      | s2 =>
        cases x with
        | s0 => exact absurd rfl hx
        | s1 =>
          have e : u.length = 3 := by omega
          rw [e] at hf hd2
          first
            | exact absurd hf (by decide)
            | have hhead := congrArg List.head? hd2
              simp at hhead
        | s2 =>
          have e : u.length = 3 := by omega
          rw [e] at hf hd2
          first
            | exact absurd hf (by decide)
            | have hhead := congrArg List.head? hd2
              simp at hhead
    | cons c2 r2 =>
      cases r2 with
      | cons c3 r3 =>
        simp at ht2
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        have hc1 : c1 ≠ s0 := by
          apply hz
          simp
        have hc2 : c2 ≠ s0 := by
          apply hz
          simp
        cases c1 with
        | s0 => exact absurd rfl hc1
        | s1 =>
          cases c2 with
          | s0 => exact absurd rfl hc2
          | s1 =>
            cases x with
            | s0 => exact absurd rfl hx
            | s1 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
            | s2 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
          | s2 =>
            cases x with
            | s0 => exact absurd rfl hx
            | s1 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
            | s2 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
        | s2 =>
          cases c2 with
          | s0 => exact absurd rfl hc2
          | s1 =>
            cases x with
            | s0 => exact absurd rfl hx
            | s1 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
            | s2 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
          | s2 =>
            cases x with
            | s0 => exact absurd rfl hx
            | s1 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead
            | s2 =>
              have e : u.length = 4 := by omega
              rw [e] at hf hd2
              first
                | exact absurd hf (by decide)
                | have hhead := congrArg List.head? hd2
                  simp at hhead

/-- `Inv3` for deadcopy ticks with empty tail. `Tw` ends
`…, last(adjlive), s1, flipSym x`; for `|p| ≥ 3` the
last adjusted cell is `s1` (it is the last scan output,
where the fold state `2` forces `(0,s2)`/`(1,s1)`), and
for `|p| = 2` the prefix is `[s1,s1]` and `Tw` is
concrete. -/
theorem inv3_tickWord_of_deadcopy_nil (p : List Sym) (y x : Sym)
    (hz : ∀ z ∈ p ++ y :: x :: [], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord (p ++ y :: x :: []) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  obtain ⟨hfoldp, hy2⟩ := death_eq_two_s2 p y x [] hz hp hd
  subst hy2
  obtain ⟨u1, v, t0, hp_eq⟩ : ∃ u1 v t0, p = u1 :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
      s1 :: flipSym o2 :: O' := by
    have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
    rw [hp_eq, jAdjLive_init]
    have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u1) v)) = flipSym o2 := by
      have e := congrArg List.tail hO2
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      have e2 := congrArg List.head? e
      simp at e2
      exact congrArg flipSym e2
    have hoO : (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym = O' := by
      have e := congrArg List.tail (congrArg List.tail hO2)
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      exact e
    rw [ho2, hoO]
  have hTw : tickWord (p ++ s2 :: x :: []) =
      (s1 :: flipSym o2 :: O') ++ [s1, flipSym x] := by
    have hscan : flipSym (scanLast (p.foldl dangerStep 0) s2) = s1 := by
      rw [hfoldp]
      rfl
    unfold tickWord
    rw [show visitWord (p ++ s2 :: x :: []) =
        visitAux 0 (p ++ s2 :: x :: []) from rfl,
      visitAux_deadcopy_shape 0 p s2 x [] hp hd, hO, hscan]
    show cStep (o1 :: o2 :: (O' ++ [s1, flipSym x] ++ [])) = _
    show s1 :: flipSym o2 :: (O' ++ [s1, flipSym x] ++ []) = _
    simp [List.append_assoc]
  intro u a b c hu hf ha2
  subst ha2
  by_cases hp3 : 3 ≤ p.length
  · -- |p| ≥ 3: a is the last cell of adjlive, forced ≠ s2
    have hOne : O' ≠ [] := by
      intro hnil
      rw [hnil] at hO
      have hlen := congrArg List.length hO
      simp only [List.length_map, scanMids_length, List.length_cons,
        List.length_nil] at hlen
      omega
    obtain ⟨Q, xl, hQ⟩ := exists_append_singleton O' hOne
    obtain ⟨p', c', hp'⟩ : ∃ p' c', p = p' ++ [c'] :=
      exists_append_singleton p (by intro hnil; rw [hnil] at hp2; simp at hp2)
    have hp'2 : AliveFrom 0 (p' ++ [c']) := by
      rw [← hp']
      exact hp
    have ha'le : (p'.foldl dangerStep 0) ≤ 2 :=
      fold_le_two_of_alive p' 0 (by omega) (aliveFrom_of_append_left 0 p' [c'] hp'2)
    have hds2 : dangerStep (p'.foldl dangerStep 0) c' = 2 := by
      have e : (p' ++ [c']).foldl dangerStep 0 =
          dangerStep (p'.foldl dangerStep 0) c' := by
        rw [List.foldl_append]
        rfl
      rw [hp'] at hfoldp
      rw [e] at hfoldp
      exact hfoldp
    have hlast : xl = flipSym (scanMid (p'.foldl dangerStep 0) c') := by
      have e1 : (scanMids 0 p).map flipSym =
          ((scanMids 0 p').map flipSym) ++
            [flipSym (scanMid (p'.foldl dangerStep 0) c')] := by
        rw [hp', scanMids_append]
        simp [scanMids]
      have e2 : (scanMids 0 p).map flipSym =
          (o1 :: o2 :: Q) ++ [xl] := by
        rw [hO, hQ]
        simp [List.append_assoc]
      have d1 : ((scanMids 0 p).map flipSym).drop
          (((scanMids 0 p).map flipSym).length - 1) =
          [flipSym (scanMid (p'.foldl dangerStep 0) c')] := by
        rw [e1]
        exact drop_last_eq ((scanMids 0 p').map flipSym)
          [flipSym (scanMid (p'.foldl dangerStep 0) c')]
      have d2 : ((scanMids 0 p).map flipSym).drop
          (((scanMids 0 p).map flipSym).length - 1) = [xl] := by
        rw [e2]
        exact drop_last_eq (o1 :: o2 :: Q) [xl]
      rw [d2] at d1
      simp at d1
      exact d1
    have htriple := triple_eq_of_append _ u ((s1 :: flipSym o2 :: Q))
      s2 b c xl s1 (flipSym x) hu (by rw [hTw, hQ]; simp [List.append_assoc])
    simp only [List.cons.injEq] at htriple
    obtain ⟨hxa, -, -⟩ := htriple
    rw [hlast] at hxa
    cases hh : p'.foldl dangerStep 0 with
    | zero =>
      rw [hh] at hds2
      cases c' with
      | s0 => exact absurd hds2 (by decide)
      | s1 => exact absurd hds2 (by decide)
      | s2 =>
        rw [hh] at hxa
        have e : flipSym (scanMid 0 s2) = s1 := rfl
        rw [e] at hxa
        exact absurd hxa (by decide)
    | succ n =>
      cases n with
      | zero =>
        rw [hh] at hds2
        cases c' with
        | s0 => exact absurd hds2 (by decide)
        | s1 =>
          rw [hh] at hxa
          have e : flipSym (scanMid 1 s1) = s1 := rfl
          rw [e] at hxa
          exact absurd hxa (by decide)
        | s2 => exact absurd hds2 (by decide)
      | succ m =>
        cases m with
        | zero =>
          rw [hh] at hds2
          cases c' <;> exact absurd hds2 (by decide)
        | succ m => omega
  · -- |p| = 2: p = [s1,s1], Tw = [s1,s2,s1,flipSym x]
    have hp_len : p.length = 2 := by omega
    have hpform : p = [s1, s1] := by
      cases p with
      | nil => simp at hp_len
      | cons c1 p1 =>
        cases p1 with
        | nil => simp at hp_len
        | cons c2 p2 =>
          cases p2 with
          | nil =>
            have hfoldp2 : ([c1, c2]).foldl dangerStep 0 = 2 := hfoldp
            cases c1 <;> cases c2 <;>
              first | rfl | exact absurd hfoldp2 (by decide)
          | cons c3 p3 => simp at hp_len
    have hTw' : tickWord (p ++ s2 :: x :: []) = [s1, s2, s1, flipSym x] := by
      rw [hpform] at hO
      have e : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
      rw [e] at hO
      simp only [List.cons.injEq] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      rw [hTw]
      rfl
    rw [hTw'] at hu
    have hulen : u.length = 1 := by
      have h1 := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    cases u with
    | nil => simp at hulen
    | cons d u1 =>
      cases u1 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
        obtain ⟨hd1, -, -, -⟩ := hu
        subst hd1
        exact absurd hf (by decide)
      | cons d2 u2 =>
        simp only [List.length_cons] at hulen
        omega


/-- Abstract fold‑3 closer for `Inv3`: if `Tw = A ++ B`
with `A` folding to `3` and `|B| ≥ 3`, every last‑3
prefix `u` folds to `3`. -/
theorem inv3_of_fold_three_append (A B Tw : List Sym)
    (hTw : Tw = A ++ B) (hfoldA : A.foldl dangerStep 0 = 3)
    (hB : 3 ≤ B.length) :
    ∀ (u : List Sym) (a b c : Sym),
      Tw = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  intro u a b c hu hfold2u _
  have hulen : A.length ≤ u.length := by
    have h1 := congrArg List.length hu
    have h2 := congrArg List.length hTw
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
    omega
  have heq : u ++ [a, b, c] = A ++ B := by
    rw [← hu, hTw]
  rcases List.append_eq_append_iff.mp heq with h | h
  · obtain ⟨cs, hcs, hcs2⟩ := h
    have hcs0 : cs = [] := by
      have hlen := congrArg List.length hcs2
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have : cs.length = 0 := by omega
      exact List.length_eq_zero_iff.mp this
    subst hcs0
    simp only [List.append_nil] at hcs
    have hfold3 : u.foldl dangerStep 0 = 3 := by
      rw [← hcs]
      exact hfoldA
    rw [hfold3] at hfold2u
    exact absurd hfold2u (by decide)
  · obtain ⟨cs, hcs, -⟩ := h
    have hfold3 : u.foldl dangerStep 0 = 3 := by
      rw [hcs, List.foldl_append, hfoldA]
      exact dangerFold_three _
    rw [hfold3] at hfold2u
    exact absurd hfold2u (by decide)

/-- `Inv3` for ae=1 ticks at `p = [s1,s1]` with `x = s1`
and tail length `≥ 3`: after `adjlive ++ pair =
[s1,s2,s1,s2]` the fold state is `3`. -/
theorem inv3_tickWord_of_deadcopy_one_one_x1 (t : List Sym)
    (ht3 : 3 ≤ t.length) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord ([s1, s1] ++ s2 :: s1 :: t) = u ++ [a, b, c] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  apply inv3_of_fold_three_append [s1, s2, s1, s2] t
    (tickWord ([s1, s1] ++ s2 :: s1 :: t))
  · have e : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
    have hfold : ([s1, s1]).foldl dangerStep 0 = 2 := by decide
    unfold tickWord
    rw [show visitWord ([s1, s1] ++ s2 :: s1 :: t) =
        visitAux 0 ([s1, s1] ++ s2 :: s1 :: t) from rfl,
      visitAux_deadcopy_shape 0 [s1, s1] s2 s1 t aliveFrom_one_one (by decide), e]
    show cStep (s2 :: s1 :: ([flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2),
      flipSym s1] ++ t)) = _
    rw [hfold]
    show cStep (s2 :: s1 :: ([flipSym (scanLast 2 s2), flipSym s1] ++ t)) = _
    show s1 :: flipSym s1 :: ([flipSym (scanLast 2 s2), flipSym s1] ++ t) = _
    have e2 : flipSym (scanLast 2 s2) = s1 := rfl
    have e3 : flipSym s1 = s2 := rfl
    rw [e2, e3]
    simp [List.append_assoc]
  · decide
  · exact ht3


/-- Tick output at a deadcopy decomposition, in
adjusted-live form. -/
theorem tickWord_deadcopy_adjlive_form (p : List Sym) (x : Sym)
    (t : List Sym)
    (hz : ∀ z ∈ p ++ s2 :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) s2 = 3)
    (hp2 : 2 ≤ p.length) :
    tickWord (p ++ s2 :: x :: t) =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) := by
  obtain ⟨u1, v, t0, hp_eq⟩ : ∃ u1 v t0, p = u1 :: v :: t0 := by
    cases p with
    | nil => simp at hp2
    | cons c1 p1 =>
      cases p1 with
      | nil => simp at hp2
      | cons c2 p2 => exact ⟨c1, c2, p2, rfl⟩
  have houts : ∃ o1 o2 O', (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    rw [hp_eq]
    exact ⟨flipSym (scanMid 0 u1),
      flipSym (scanMid (dangerStep 0 u1) v),
      (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym, rfl⟩
  obtain ⟨o1, o2, O', hO⟩ := houts
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
      s1 :: flipSym o2 :: O' := by
    have hO2 : (scanMids 0 p).map flipSym = o1 :: o2 :: O' := hO
    rw [hp_eq, jAdjLive_init]
    have ho2 : flipSym (flipSym (scanMid (dangerStep 0 u1) v)) = flipSym o2 := by
      have e := congrArg List.tail hO2
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      have e2 := congrArg List.head? e
      simp at e2
      exact congrArg flipSym e2
    have hoO : (scanMids (dangerStep (dangerStep 0 u1) v) t0).map flipSym = O' := by
      have e := congrArg List.tail (congrArg List.tail hO2)
      rw [hp_eq] at e
      simp only [scanMids, List.map_cons, List.tail_cons] at e
      exact e
    rw [ho2, hoO]
  unfold tickWord
  rw [show visitWord (p ++ s2 :: x :: t) =
      visitAux 0 (p ++ s2 :: x :: t) from rfl,
    visitAux_deadcopy_shape 0 p s2 x t hp hd, hO, hadj]
  show cStep (o1 :: o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t)) = _
  show s1 :: flipSym o2 :: (O' ++
    [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) = _
  simp [List.append_assoc]

/-- Auxiliary: last-three extraction for an adjusted
append form. -/
theorem adjlive_drop_eq (A B : List Sym) (u : List Sym) (a b d : Sym)
    (heq : u ++ [a, b, d] = A ++ B) :
    [a, b, d] = (A ++ B).drop u.length := by
  rw [← heq]
  exact List.drop_left.symm

/-- Auxiliary: take extraction for an adjusted
append form. -/
theorem adjlive_take_eq (A B : List Sym) (u : List Sym) (a b d : Sym)
    (heq : u ++ [a, b, d] = A ++ B) :
    u = (A ++ B).take u.length := by
  rw [← heq]
  exact List.take_left.symm

/-- `Inv3` for deadcopy ticks with one-element tail:
the last three cells are the appended pair plus the
tail cell, whose head is `s1`. Word-level. -/
theorem inv3_tickWord_of_deadcopy_tail1 (p : List Sym) (x c : Sym)
    (hz : ∀ z ∈ p ++ s2 :: x :: [c], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) s2 = 3)
    (hp2 : 2 ≤ p.length) :
    ∀ (u : List Sym) (a b d : Sym),
      tickWord (p ++ s2 :: x :: [c]) = u ++ [a, b, d] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  have hTw := tickWord_deadcopy_adjlive_form p x [c] hz hp hd hp2
  intro u a b d hu hfold2u ha2
  subst ha2
  have hfoldp : p.foldl dangerStep 0 = 2 :=
    (death_eq_two_s2 p s2 x [c] hz hp hd).1
  have hb1 : flipSym (scanLast (p.foldl dangerStep 0) s2) = s1 := by
    rw [hfoldp]
    rfl
  have heq : u ++ [s2, b, d] =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ [c]) := by
    rw [← hu, hTw]
  have hulen : u.length =
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).length := by
    have h1 := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  have hdrop := adjlive_drop_eq _ _ u s2 b d heq
  rw [hulen, List.drop_append, List.drop_of_length_le (Nat.le_refl _)] at hdrop
  simp only [Nat.sub_self, List.drop_zero, List.nil_append] at hdrop
  have hhead := congrArg List.head? hdrop
  simp only [List.head?_cons, Option.some.injEq] at hhead
  have e1 : ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ [c]) =
      flipSym (scanLast (p.foldl dangerStep 0) s2) :: (flipSym x :: [c]) := rfl
  rw [e1] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  rw [hb1] at hhead
  exact absurd hhead (by decide)

/-- `Inv3` for deadcopy ticks with two-element tail,
away from the unique failing family `(p = [s1,s1],
x = s1)`: the last-3 prefix is `adjlive ++ [s1]`,
folding by `ds(ae, s1)`. Word-level. -/
theorem inv3_tickWord_of_deadcopy_tail2 (p : List Sym) (x c1 c2 : Sym)
    (hz : ∀ z ∈ p ++ s2 :: x :: [c1, c2], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) s2 = 3)
    (hp2 : 2 ≤ p.length)
    (hbad : ¬ (p = [s1, s1] ∧ x = s1)) :
    ∀ (u : List Sym) (a b d : Sym),
      tickWord (p ++ s2 :: x :: [c1, c2]) = u ++ [a, b, d] →
      u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  have hTw := tickWord_deadcopy_adjlive_form p x [c1, c2] hz hp hd hp2
  intro u a b d hu hfold2u ha2
  subst ha2
  have hfoldp : p.foldl dangerStep 0 = 2 :=
    (death_eq_two_s2 p s2 x [c1, c2] hz hp hd).1
  have hb1 : flipSym (scanLast (p.foldl dangerStep 0) s2) = s1 := by
    rw [hfoldp]
    rfl
  have heq : u ++ [s2, b, d] =
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
        ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ [c1, c2]) := by
    rw [← hu, hTw]
  have hulen : u.length =
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).length + 1 := by
    have h1 := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  have htake := adjlive_take_eq _ _ u s2 b d heq
  rw [hulen, List.take_append,
    List.take_of_length_le (Nat.le_succ _)] at htake
  simp only [Nat.add_sub_cancel_left] at htake
  have h2 : ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++
      [c1, c2]).take 1 =
      [flipSym (scanLast (p.foldl dangerStep 0) s2)] := rfl
  rw [h2] at htake
  have hdrop := adjlive_drop_eq _ _ u s2 b d heq
  have ha2eq : s2 = flipSym x := by
    rw [hulen, List.drop_append,
      List.drop_of_length_le (Nat.le_succ _)] at hdrop
    simp only [Nat.add_sub_cancel_left, List.nil_append] at hdrop
    have hhead := congrArg List.head? hdrop
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have e1 : ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++
        [c1, c2]).drop 1 = flipSym x :: [c1, c2] := rfl
    rw [e1] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead
  have hz_p : ∀ z ∈ p, z ≠ s0 :=
    fun z hzmem => hz z (List.mem_append_left _ hzmem)
  have hfoldae : u.foldl dangerStep 0 =
      dangerStep ((jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1) s1 := by
    rw [htake, List.foldl_append, hb1]
    have h2 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 =
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 :=
      jRun_a2 _ _
    rw [← h2]
    rfl
  have haecase : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 0 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 1 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 2 ∨
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 := by
    have hle : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 ≤ 3 := by
      rw [jRun_a2]
      exact dangerFold_le_three_from2 _ 0 (by decide)
    omega
  rcases haecase with hae | hae | hae | hae
  · rw [hae] at hfoldae
    have e : dangerStep 0 s1 = 1 := rfl
    rw [e] at hfoldae
    omega
  · have hplen2 : p.length ≤ 2 := ae1_length_le_two p hz_p hp hfoldp hae
    have hpleneq : p.length = 2 := by omega
    have hpform : p = [s1, s1] := by
      cases p with
      | nil => simp at hpleneq
      | cons c1' p1 =>
        cases p1 with
        | nil => simp at hpleneq
        | cons c2' p2 =>
          cases p2 with
          | nil =>
            have hfold2 : ([c1', c2']).foldl dangerStep 0 = 2 := hfoldp
            cases c1' <;> cases c2' <;>
              first | rfl | exact absurd hfold2 (by decide)
          | cons c3' p3 => simp at hpleneq
    subst hpform
    cases x with
    | s0 =>
      have hmem : s0 ∈ [s1, s1] ++ s2 :: s0 :: [c1, c2] := by simp
      exact absurd rfl (hz s0 hmem)
    | s1 => exact absurd ⟨rfl, rfl⟩ hbad
    | s2 =>
      have e : flipSym s2 = s1 := rfl
      rw [e] at ha2eq
      exact absurd ha2eq (by decide)
  · rw [hae] at hfoldae
    have e : dangerStep 2 s1 = 0 := rfl
    rw [e] at hfoldae
    omega
  · rw [hae] at hfoldae
    have e : dangerStep 3 s1 = 3 := rfl
    rw [e] at hfoldae
    omega

/-- Lengths of iterates are non-decreasing along any
safe prefix: `|tickIter (k+1)| ≥ |tickIter k|`. -/
theorem tickIter_length_mono_step (k : Nat)
    (hsafe : ∀ j, j ≤ k → ¬ Dangerous (tickIter j)) :
    (tickIter k).length ≤ (tickIter (k + 1)).length := by
  have hge3 : 3 ≤ (tickIter k).length := tickIter_length_ge_three k hsafe
  have hnd := hsafe k (Nat.le_refl k)
  have hne : tickIter k ≠ [] := by
    intro hnil
    rw [hnil] at hge3
    simp at hge3
  have h2 : tickIter (k + 1) = tickWord (tickIter k) := rfl
  rw [h2]
  cases tickWord_length_cases (tickIter k) hne hnd with
  | inl h => omega
  | inr h =>
    cases h with
    | inl h => omega
    | inr h =>
      cases h with
      | inl h => omega
      | inr h => omega

/-- Length lower bound at iterate `n ≥ 1` along safe
history: `7 ≤ |tickIter n|`. -/
theorem tickIter_length_ge_seven (n : Nat) (hn : 1 ≤ n)
    (hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k)) :
    7 ≤ (tickIter n).length := by
  have hmono : ∀ k, k ≤ n → (tickIter 1).length ≤ (tickIter k).length ∨ k = 0 := by
    intro k hk
    induction k with
    | zero => exact Or.inr rfl
    | succ m ih =>
      cases ih (Nat.le_trans (Nat.le_succ m) hk) with
      | inl hle =>
        refine Or.inl (Nat.le_trans hle ?_)
        have := tickIter_length_mono_step m
          (fun j hj => hsafe j (Nat.le_trans hj
            (Nat.le_trans (Nat.le_succ m) hk)))
        exact this
      | inr hm0 =>
        subst hm0
        exact Or.inl (Nat.le_refl _)
  have hk1 : (tickIter 1).length ≤ (tickIter n).length := by
    cases hmono n (Nat.le_refl n) with
    | inl h => exact h
    | inr h => omega
  have h1 : (tickIter 1).length = 7 := rfl
  omega

/-- The `ae1 x = s1` two-element tail never occurs at
an iterate: after step `1` the word has length at
least `7`, exceeding `|p| + 2 + |t| = 6`. Bounded
form from safety history alone. -/
theorem hae1x1_of_safe (n : Nat)
    (hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t) (ht2 : t.length = 2) :
    ¬ (p = [s1, s1] ∧ x = s1) := by
  rintro ⟨hp11, -⟩
  have hwlen : (tickIter n).length = p.length + 2 + t.length := by
    rw [hw]
    simp [List.length_append]
    omega
  cases n with
  | zero =>
    have h0 : (tickIter 0).length = 3 := rfl
    rw [hp11] at hwlen
    simp at hwlen
    omega
  | succ m =>
    have hge7 : 7 ≤ (tickIter (m + 1)).length :=
      tickIter_length_ge_seven (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hsafe
    rw [hp11] at hwlen
    simp at hwlen
    omega

/-- One-step `Inv3` preservation at a word, modulo the
two orbit tail properties: small tails only occur with
fold‑3 adjusted word or at the fp1nohit prefix, and the
paired tail property (`hT`) holds at deadcopy
decompositions with tail length `≥ 3` whose adjusted
word does not fold to `3` (and which are not the ae=1
`x = s1` case). -/
theorem inv3_tickWord_step (w : List Sym)
    (hnd : ¬ Dangerous w)
    (hlen3 : 3 ≤ w.length)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hhead : ∃ r, w = s1 :: r)
    (hae1x1 : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 2 →
      ¬ (p = [s1, s1] ∧ x = s1))
    (hTtail : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
      ¬ (p = [s1, s1] ∧ x = s1) →
      ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
        t0.length + 3 = t.length →
        t0.foldl dangerStep
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
            [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
              dangerStep 0) = 2 → a ≠ s2) :
    ∀ (u : List Sym) (a b c : Sym),
      tickWord w = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  have hwne : w ≠ [] := by
    intro h
    rw [h] at hlen3
    simp at hlen3
  rcases visitAux_length_cases 0 w hwne with
    h | h | h | h | h
  · -- alive, fold 0: extending
    obtain ⟨halive, hfold, -⟩ := h
    obtain ⟨p, y, hw⟩ := exists_append_singleton w hwne
    have hp : AliveFrom 0 p := by
      apply aliveFrom_of_append_left 0 p [y]
      rwa [hw] at halive
    have hds : dangerStep (p.foldl dangerStep 0) y = 0 := by
      have e : (p ++ [y]).foldl dangerStep 0 =
          dangerStep (p.foldl dangerStep 0) y := by
        rw [List.foldl_append]
        rfl
      rw [hw] at hfold
      rw [e] at hfold
      exact hfold
    have hp2 : 2 ≤ p.length := by
      have h1 := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    rw [hw]
    exact inv3_tickWord_of_extending p y hp hp2 (Or.inl hds)
  · -- alive, fold 1: extending
    obtain ⟨halive, hfold, -⟩ := h
    obtain ⟨p, y, hw⟩ := exists_append_singleton w hwne
    have hp : AliveFrom 0 p := by
      apply aliveFrom_of_append_left 0 p [y]
      rwa [hw] at halive
    have hds : dangerStep (p.foldl dangerStep 0) y = 1 := by
      have e : (p ++ [y]).foldl dangerStep 0 =
          dangerStep (p.foldl dangerStep 0) y := by
        rw [List.foldl_append]
        rfl
      rw [hw] at hfold
      rw [e] at hfold
      exact hfold
    have hp2 : 2 ≤ p.length := by
      have h1 := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    rw [hw]
    exact inv3_tickWord_of_extending p y hp hp2 (Or.inr (Or.inl hds))
  · -- alive, fold 2: contradicting ¬Dangerous
    obtain ⟨-, hfold, -⟩ := h
    exact absurd hfold hnd
  · -- die at end: extending with ds = 3
    obtain ⟨p, y, hw, hp, hd, -⟩ := h
    have hp2 : 2 ≤ p.length := by
      by_cases h2 : 2 ≤ p.length
      · exact h2
      · exfalso
        have hplen : p.length ≤ 1 := by omega
        cases p with
        | nil =>
          simp only [List.foldl_nil] at hd
          cases y with
          | s0 =>
            exact absurd rfl (hz s0 (by simp [hw]))
          | s1 => exact absurd hd (by decide)
          | s2 => exact absurd hd (by decide)
        | cons c p1 =>
          cases p1 with
          | nil =>
            cases c with
            | s0 =>
              exact absurd rfl (hz s0 (by simp [hw]))
            | s1 =>
              cases y with
              | s0 =>
                exact absurd rfl (hz s0 (by simp [hw]))
              | s1 =>
                have e : dangerStep (([s1]).foldl dangerStep 0) s1 = 2 := by decide
                exact absurd hd (by decide)
              | s2 => exact absurd hd (by decide)
            | s2 =>
              obtain ⟨r, hr⟩ := hhead
              rw [hw] at hr
              have hh := congrArg List.head? hr
              simp at hh
          | cons c2 p2 => simp at hplen
    rw [hw]
    exact inv3_tickWord_of_extending p y hp hp2 (Or.inr (Or.inr hd))
  · -- deadcopy
    obtain ⟨p, y, x, t, hw, hp, hd, -⟩ := h
    have hp2 : 2 ≤ p.length :=
      death_position_ge_two w hz hhead p y x t hw hp hd
    have hzw : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
      intro z hzm
      apply hz
      rwa [hw]
    obtain ⟨-, hy2⟩ := death_eq_two_s2 p y x t hzw hp hd
    subst hy2
    by_cases ht0 : t = []
    · subst ht0
      rw [hw]
      exact inv3_tickWord_of_deadcopy_nil p s2 x hzw hp hd hp2
    · by_cases ht3 : 3 ≤ t.length
      · by_cases hfold3 : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl
            dangerStep 0 = 3
        · rw [hw]
          exact inv3_tickWord_of_deadcopy_fold3 p s2 x t hzw hp hd hp2
            ht0 hfold3
        · by_cases h11 : p = [s1, s1] ∧ x = s1
          · obtain ⟨hp11, hx1⟩ := h11
            subst hp11
            subst hx1
            rw [hw]
            exact inv3_tickWord_of_deadcopy_one_one_x1 t ht3
          · rw [hw]
            exact inv3_tickWord_of_deadcopy_tail p s2 x t hzw hp hd hp2 ht3
              (hTtail p s2 x t hw hp hd ht3 hfold3 h11)
      · have htpos : 0 < t.length := by
          cases t with
          | nil => exact absurd rfl ht0
          | cons c r => simp
        have htlen : t.length = 1 ∨ t.length = 2 := by omega
        rcases htlen with ht1 | ht2
        · obtain ⟨c, rfl⟩ : ∃ c, t = [c] := by
            cases t with
            | nil => simp at ht1
            | cons c t1 =>
              cases t1 with
              | nil => exact ⟨c, rfl⟩
              | cons c2 t2 => simp at ht1
          rw [hw]
          exact inv3_tickWord_of_deadcopy_tail1 p x c hzw hp hd hp2
        · obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, t = [c1, c2] := by
            cases t with
            | nil => simp at ht2
            | cons c1 t1 =>
              cases t1 with
              | nil => simp at ht2
              | cons c2 t2 =>
                cases t2 with
                | nil => exact ⟨c1, c2, rfl⟩
                | cons c3 t3 => simp at ht2
          rw [hw]
          exact inv3_tickWord_of_deadcopy_tail2 p x c1 c2 hzw hp hd hp2
            (hae1x1 p s2 x [c1, c2] hw hp hd ht2)

/-- `Inv3` at all iterates, from the two orbit tail
properties at every step. Bounded form: non-badness up
to `n` plus the tail properties at steps `≤ n` give
`Inv3` at `n`. -/
theorem inv3_tickIter_bounded (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (hTtail : ∀ (k : Nat), k ≤ n → ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter k = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
      ¬ (p = [s1, s1] ∧ x = s1) →
      ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
        t0.length + 3 = t.length →
        t0.foldl dangerStep
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
            [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
              dangerStep 0) = 2 → a ≠ s2) :
    ∀ (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 := by
  induction n with
  | zero =>
    intro u a b c hu hf _
    have hulen : u.length = 0 := by
      have h1 := congrArg List.length hu
      have hlen0 : (tickIter 0).length = 3 := rfl
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    cases u with
    | nil =>
      simp at hf
    | cons d u1 =>
      simp at hulen
  | succ n ih =>
    have Hbadn : ∀ k, k ≤ n → ¬ BadConfig (tickIter k) :=
      fun k hk => Hbad k (Nat.le_succ_of_le hk)
    have hae1x1n : ∀ (k : Nat), k ≤ n →
        ∀ (p : List Sym) (y x : Sym) (t : List Sym),
        tickIter k = p ++ y :: x :: t → AliveFrom 0 p →
        dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 2 →
        ¬ (p = [s1, s1] ∧ x = s1) :=
      fun k hk p y x t hw _ _ ht2 =>
        hae1x1_of_safe k
          (fun j hj =>
            (tickIter_safe_of_notBad_le j
              (fun i hi => Hbad i (Nat.le_trans hi
                (Nat.le_trans hj (Nat.le_trans hk (Nat.le_succ n)))))).2.1)
          p y x t hw ht2
    have hTtailn : ∀ (k : Nat), k ≤ n →
        ∀ (p : List Sym) (y x : Sym) (t : List Sym),
        tickIter k = p ++ y :: x :: t → AliveFrom 0 p →
        dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
        (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
        ¬ (p = [s1, s1] ∧ x = s1) →
        ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
          t0.length + 3 = t.length →
          t0.foldl dangerStep
            ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
              [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
                dangerStep 0) = 2 → a ≠ s2 :=
      fun k hk => hTtail k (Nat.le_succ_of_le hk)
    have _ih := ih Hbadn hTtailn
    have hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k) :=
      fun k hk =>
        (tickIter_safe_of_notBad_le k
          (fun j hj => Hbadn j (Nat.le_trans hj hk))).2.1
    have hnd : ¬ Dangerous (tickIter n) := hsafe n (Nat.le_refl n)
    have hlen3 : 3 ≤ (tickIter n).length := tickIter_length_ge_three n hsafe
    have hhead : ∃ r, tickIter n = s1 :: r :=
      (tickIter_safe_of_notBad_le n Hbadn).2.2.2
    have hstep := inv3_tickWord_step (tickIter n) hnd hlen3
      (tickIter_zeroFree n) hhead
      (hae1x1n n (Nat.le_refl n) ) (hTtailn n (Nat.le_refl n))
    intro u a b c hu hf ha2
    exact hstep u a b c hu hf ha2

/-- `Inv3` at all iterates from the two orbit tail
properties. -/
theorem inv3_all_of_tail_props
    (hTtail : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
      ¬ (p = [s1, s1] ∧ x = s1) →
      ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
        t0.length + 3 = t.length →
        t0.foldl dangerStep
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
            [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
              dangerStep 0) = 2 → a ≠ s2)
    (Hbad : ∀ n, ¬ BadConfig (tickIter n)) :
    ∀ (n : Nat) (u : List Sym) (a b c : Sym),
      tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 :=
  fun n => inv3_tickIter_bounded n (fun k _ => Hbad k)
    (fun k _ => hTtail k)


/-- Fused final assembly: WC‑112 (`Targets.CounterSafe`)
from the five remaining orbit properties — the two
`Inv3` tail properties (`hTtail`) and the
three dispatcher gaps (`hAe3`, `hOneOne`, `hFp11`) —
by a simultaneous induction carrying non-badness up to
`n` together with `Inv3` at `n`. -/
theorem counterSafe_of_all_gaps
    (hTtail : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
      ¬ (p = [s1, s1] ∧ x = s1) →
      ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
        t0.length + 3 = t.length →
        t0.foldl dangerStep
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
            [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
              dangerStep 0) = 2 → a ≠ s2)
    (hAe3 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
      ¬ BadConfig (tickWord (tickIter n)))
    (hOneOne : ∀ (n : Nat) (t : List Sym) (x : Sym),
      tickIter n = [s1, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n)))
    (hFp11 : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
      ¬ BadConfig (tickWord (tickIter n))) :
    Targets.CounterSafe := by
  have key : ∀ n, (∀ k, k ≤ n → ¬ BadConfig (tickIter k)) ∧
      ∀ (u : List Sym) (a b c : Sym),
        tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact not_badConfig_start
      · intro u a b c hu hf _
        have hulen : u.length = 0 := by
          have h1 := congrArg List.length hu
          have hlen0 : (tickIter 0).length = 3 := rfl
          simp only [List.length_append, List.length_cons, List.length_nil] at h1
          omega
        cases u with
        | nil =>
          simp at hf
        | cons d u1 =>
          simp at hulen
    | succ n ih =>
      obtain ⟨Hn, hInv3n⟩ := ih
      have hnb : ¬ BadConfig (tickIter (n + 1)) :=
        notBad_succ_of_deadcopy_residue n Hn
          (fun p y x t hw hp hd =>
            hres_dispatcher n Hn hInv3n (hAe3 n) (hOneOne n) (hFp11 n)
              p y x t hw hp hd)
      have hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k) :=
        fun k hk =>
          (tickIter_safe_of_notBad_le k
            (fun j hj => Hn j (Nat.le_trans hj hk))).2.1
      have hnd : ¬ Dangerous (tickIter n) := hsafe n (Nat.le_refl n)
      have hlen3 : 3 ≤ (tickIter n).length := tickIter_length_ge_three n hsafe
      have hhead : ∃ r, tickIter n = s1 :: r :=
        (tickIter_safe_of_notBad_le n Hn).2.2.2
      have hae1x1n : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
          tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
          dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 2 →
          ¬ (p = [s1, s1] ∧ x = s1) :=
        fun p y x t hw _ _ ht2 => hae1x1_of_safe n hsafe p y x t hw ht2
      have hstep := inv3_tickWord_step (tickIter n) hnd hlen3
        (tickIter_zeroFree n) hhead hae1x1n (hTtail n)
      refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hkn : k ≤ n
        · exact Hn k hkn
        · have hkn' : k = n + 1 := by omega
          subst hkn'
          exact hnb
      · intro u a b c hu hf ha2
        exact hstep u a b c hu hf ha2
  exact counterSafe_of_notBad (fun n => (key n).1 n (Nat.le_refl n))


/-- Ae=1 residue at an iterate (`p = [s1,s1]`, `x = s1`)
whose tail starts with `s1`: `Tw` begins
`[s1,s2,s1,s2,s1]`, its only possible death prefix is
`p' = [s1,s2,s1]` with `x'' = s1`, and the resulting
region fold reaches `3`. -/
theorem notBad_tickWord_of_deadcopy_one_one_x1_iter (n : Nat)
    (t' : List Sym)
    (hw : tickIter n = [s1, s1] ++ s2 :: s1 :: (s1 :: t'))
    (hregx : t'.foldl dangerStep 1 ≠ 2) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hTw : tickWord (tickIter n) = [s1, s2, s1, s2, s1] ++ t' := by
    rw [hw]
    have e : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
    have hfold : ([s1, s1]).foldl dangerStep 0 = 2 := by decide
    unfold tickWord
    rw [show visitWord ([s1, s1] ++ s2 :: s1 :: (s1 :: t')) =
        visitAux 0 ([s1, s1] ++ s2 :: s1 :: (s1 :: t')) from rfl,
      visitAux_deadcopy_shape 0 [s1, s1] s2 s1 (s1 :: t')
        aliveFrom_one_one (by decide), e]
    show cStep (s2 :: s1 :: ([flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2),
      flipSym s1] ++ s1 :: t')) = _
    rw [hfold]
    show cStep (s2 :: s1 :: ([flipSym (scanLast 2 s2), flipSym s1] ++ s1 :: t')) = _
    show s1 :: flipSym s1 :: ([flipSym (scanLast 2 s2), flipSym s1] ++ s1 :: t') = _
    have e2 : flipSym (scanLast 2 s2) = s1 := rfl
    have e3 : flipSym s1 = s2 := rfl
    rw [e2, e3]
    simp [List.append_assoc]
  rw [hTw]
  rintro ⟨p', y', x', t'', o1', o2', O'', hw', hal', hd', houts', -, hreg', -⟩
  have hp'take : p' = ([s1, s2, s1, s2, s1] ++ t').take p'.length := by
    rw [hw']
    exact List.take_left.symm
  have hdrop : y' :: x' :: t'' = ([s1, s2, s1, s2, s1] ++ t').drop p'.length := by
    rw [hw']
    exact List.drop_left.symm
  by_cases hlen4 : 4 ≤ p'.length
  · have hfoldge : p'.foldl dangerStep 0 = 3 := by
      have hpre : p' = [s1, s2, s1, s2] ++ (s1 :: t').take (p'.length - 4) := by
        rw [hp'take]
        have eTw : ([s1, s2, s1, s2, s1] ++ t') =
            [s1, s2, s1, s2] ++ (s1 :: t') := rfl
        rw [eTw, List.take_append, List.take_of_length_le (by simpa using hlen4)]
        simp
      rw [hpre, List.foldl_append]
      have e3 : (([s1, s2, s1, s2]).foldl dangerStep 0) = 3 := by decide
      rw [e3]
      exact dangerFold_three _
    have hle := fold_le_two_of_alive p' 0 (by omega) hal'
    omega
  · by_cases hlen0 : p'.length = 0
    · have hp0 : p' = [] := by
        have h1 := hp'take
        rw [hlen0] at h1
        exact h1
      subst hp0
      rw [hlen0] at hdrop
      simp only [List.drop_zero, List.append_cons, List.nil_append] at hdrop
      obtain ⟨rfl, -, -⟩ := hdrop
      exact absurd hd' (by decide)
    · by_cases hlen1 : p'.length = 1
      · have hp1 : p' = [s1] := by
          have h1 := hp'take
          rw [hlen1] at h1
          exact h1
        subst hp1
        rw [hlen1] at hdrop
        obtain ⟨rfl, -, -⟩ := hdrop
        exact absurd hd' (by decide)
      · by_cases hlen2 : p'.length = 2
        · have hp2 : p' = [s1, s2] := by
            have h1 := hp'take
            rw [hlen2] at h1
            exact h1
          subst hp2
          rw [hlen2] at hdrop
          obtain ⟨rfl, -, -⟩ := hdrop
          exact absurd hd' (by decide)
        · have hlen3 : p'.length = 3 := by omega
          have hp3 : p' = [s1, s2, s1] := by
            have h1 := hp'take
            rw [hlen3] at h1
            exact h1
          subst hp3
          rw [hlen3] at hdrop
          obtain ⟨rfl, rfl, rfl⟩ := hdrop
          have houts2 : (scanMids 0 [s1, s2, s1]).map flipSym = [s2, s2, s1] := by
            decide
          rw [houts2] at houts'
          simp only [List.cons.injEq] at houts'
          obtain ⟨rfl, rfl, rfl⟩ := houts'
          have ef : ([s1, s2, s1]).foldl dangerStep 0 = 2 := by decide
          have e2 : flipSym (scanLast 2 s2) = s1 := rfl
          have e3 : flipSym s1 = s2 := rfl
          have e4 : dangerStep 1 (flipSym s2) = 2 := by decide
          rw [ef, e2, e3, e4] at hreg'
          change ([s1, s1, s2] ++ t').foldl dangerStep 2 = 2 at hreg'
          rw [List.foldl_append] at hreg'
          have e5 : ([s1, s1, s2]).foldl dangerStep 2 = 1 := by decide
          rw [e5] at hreg'
          exact hregx hreg'

/-- Ae=1 residue at an iterate (`p = [s1,s1]`, `x = s2`)
whose tail starts with `s2`: `Tw` begins
`[s1,s2,s1,s1,s2]`; non-badness follows from the
witness reg/kill disjunction on this concrete head
form (census: `reg ∈ {0,1,3}`, kill almost always). -/
theorem notBad_tickWord_of_deadcopy_one_one_x2_iter (n : Nat)
    (t' : List Sym)
    (hw : tickIter n = [s1, s1] ++ s2 :: s2 :: (s2 :: t'))
    (hregk : ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
      (o1' o2' : Sym) (O'' : List Sym),
      ([s1, s2, s1, s1, s2] ++ t') = p' ++ y' :: x' :: t'' →
      AliveFrom 0 p' →
      dangerStep (p'.foldl dangerStep 0) y' = 3 →
      (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
      ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
        flipSym x'] ++ t'').foldl dangerStep
          (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
        ∃ u s, Kills s ∧ t'' = u ++ s) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hTw : tickWord (tickIter n) = [s1, s2, s1, s1, s2] ++ t' := by
    rw [hw]
    have e : (scanMids 0 [s1, s1]).map flipSym = [s2, s1] := by decide
    have hfold : ([s1, s1]).foldl dangerStep 0 = 2 := by decide
    unfold tickWord
    rw [show visitWord ([s1, s1] ++ s2 :: s2 :: (s2 :: t')) =
        visitAux 0 ([s1, s1] ++ s2 :: s2 :: (s2 :: t')) from rfl,
      visitAux_deadcopy_shape 0 [s1, s1] s2 s2 (s2 :: t')
        aliveFrom_one_one (by decide), e]
    show cStep (s2 :: s1 :: ([flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2),
      flipSym s2] ++ s2 :: t')) = _
    rw [hfold]
    show cStep (s2 :: s1 :: ([flipSym (scanLast 2 s2), flipSym s2] ++ s2 :: t')) = _
    show s1 :: flipSym s1 :: ([flipSym (scanLast 2 s2), flipSym s2] ++ s2 :: t') = _
    have e2 : flipSym (scanLast 2 s2) = s1 := rfl
    have e3 : flipSym s1 = s2 := rfl
    have e4 : flipSym s2 = s1 := rfl
    rw [e2, e3, e4]
    simp
  rw [hTw]
  rintro ⟨p', y', x', t'', o1', o2', O'', hw', hal', hd', houts', -, hreg', hnok⟩
  rcases hregk p' y' x' t'' o1' o2' O'' hw' hal' hd' houts' with h1 | h2
  · exact h1 hreg'
  · exact hnok h2


/-- Ae=1 residue at an iterate (`p = [s1,s1]`), both
`x` cases: orbit tail-head facts (`t` starts with `s1`
when `x = s1`, with `s2` when `x = s2`), the `x = s1`
region-fold fact `fold(t',1) ≠ 2`, and the `x = s2`
reg/kill disjunction. -/
theorem notBad_tickWord_of_deadcopy_one_one_full_iter (n : Nat)
    (x : Sym) (t : List Sym)
    (hw : tickIter n = [s1, s1] ++ s2 :: x :: t)
    (h1tail : ∀ (t' : List Sym), t = s1 :: t' → x = s1 →
      t'.foldl dangerStep 1 ≠ 2)
    (h2regk : ∀ (t' : List Sym), t = s2 :: t' → x = s2 →
      ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
        (o1' o2' : Sym) (O'' : List Sym),
        ([s1, s2, s1, s1, s2] ++ t') = p' ++ y' :: x' :: t'' →
        AliveFrom 0 p' →
        dangerStep (p'.foldl dangerStep 0) y' = 3 →
        (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
        ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
          flipSym x'] ++ t'').foldl dangerStep
            (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
          ∃ u s, Kills s ∧ t'' = u ++ s)
    (h1head : x = s1 → ∃ t', t = s1 :: t')
    (h2head : x = s2 → ∃ t', t = s2 :: t') :
    ¬ BadConfig (tickWord (tickIter n)) := by
  cases x with
  | s0 =>
    exact absurd rfl ((tickIter_zeroFree n) s0 (by rw [hw]; simp))
  | s1 =>
    obtain ⟨t', ht'⟩ := h1head rfl
    subst ht'
    exact notBad_tickWord_of_deadcopy_one_one_x1_iter n t' hw
      (h1tail t' rfl rfl)
  | s2 =>
    obtain ⟨t', ht'⟩ := h2head rfl
    subst ht'
    exact notBad_tickWord_of_deadcopy_one_one_x2_iter n t' hw
      (h2regk t' rfl rfl)


/-- Fp1nohit residue at an iterate (`[s1,s2,s1] ++
s2 :: s1 :: t`) with `t` starting `s1`: witness
reg/kill disjunction over the concrete head
`[s1,s1,s1,s1,s2,s1]`. -/
theorem notBad_tickWord_fp1nohit_x1_iter (n : Nat) (t' : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: s1 :: (s1 :: t'))
    (hregk : ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
      (o1' o2' : Sym) (O'' : List Sym),
      ([s1, s1, s1, s1, s2, s1] ++ t') = p' ++ y' :: x' :: t'' →
      AliveFrom 0 p' →
      dangerStep (p'.foldl dangerStep 0) y' = 3 →
      (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
      ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
        flipSym x'] ++ t'').foldl dangerStep
          (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
        ∃ u s, Kills s ∧ t'' = u ++ s) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hTw : tickWord (tickIter n) = [s1, s1, s1, s1, s2, s1] ++ t' := by
    rw [hw, tickWord_fp1_nohit_shape s1 (s1 :: t') (by decide)]
    show ([s1, s1, s1] ++ ([s1, flipSym s1] ++ s1 :: t')) =
      [s1, s1, s1, s1, s2, s1] ++ t'
    have e3 : flipSym s1 = s2 := rfl
    rw [e3]
    rfl
  rw [hTw]
  rintro ⟨p', y', x', t'', o1', o2', O'', hw', hal', hd', houts', -, hreg', hnok⟩
  rcases hregk p' y' x' t'' o1' o2' O'' hw' hal' hd' houts' with h1 | h2
  · exact h1 hreg'
  · exact hnok h2

/-- Fp1nohit residue at an iterate (`[s1,s2,s1] ++
s2 :: s2 :: t`) with `t` starting `s1`: the collapsed
condition over the block `[s1, s1] ++ t`. -/
theorem notBad_tickWord_fp1nohit_x2_iter (n : Nat) (t' : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: s2 :: (s1 :: t'))
    (hz : ∀ z ∈ t', z ≠ s0)
    (hcond : ∀ (bs : List Sym) (x'' : Sym) (t'' : List Sym),
      [s1, s1] ++ (s1 :: t') = bs ++ s2 :: x'' :: t'' →
      (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
      (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
      (∃ u s, Kills s ∧ t'' = u ++ s)) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  rw [hw]
  exact not_badConfig_tickWord_fp1_nohit_collapsed s2 (s1 :: t') (by decide)
    (fun z hzmem => by
      simp only [List.mem_cons] at hzmem
      rcases hzmem with rfl | hzm
      · simp
      · exact hz z hzm)
    hcond

/-- Fp1nohit residue at an iterate, both `x` cases:
orbit tail-head fact (`t` starts with `s1`), the
`x = s1` reg/kill disjunction, and the `x = s2`
collapsed condition. -/
theorem notBad_tickWord_of_deadcopy_fp1nohit_full_iter (n : Nat)
    (x : Sym) (t : List Sym)
    (hw : tickIter n = [s1, s2, s1] ++ s2 :: x :: t)
    (hz : ∀ z ∈ t, z ≠ s0)
    (hhead : ∃ t', t = s1 :: t')
    (h1regk : ∀ (t' : List Sym), t = s1 :: t' → x = s1 →
      ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
        (o1' o2' : Sym) (O'' : List Sym),
        ([s1, s1, s1, s1, s2, s1] ++ t') = p' ++ y' :: x' :: t'' →
        AliveFrom 0 p' →
        dangerStep (p'.foldl dangerStep 0) y' = 3 →
        (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
        ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
          flipSym x'] ++ t'').foldl dangerStep
            (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
          ∃ u s, Kills s ∧ t'' = u ++ s)
    (h2cond : ∀ (t' : List Sym), t = s1 :: t' → x = s2 →
      ∀ (bs : List Sym) (x'' : Sym) (t'' : List Sym),
        [s1, s1] ++ (s1 :: t') = bs ++ s2 :: x'' :: t'' →
        (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
        (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
        (∃ u s, Kills s ∧ t'' = u ++ s)) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  cases x with
  | s0 =>
    have hz0 : ∀ z ∈ tickIter n, z ≠ s0 := tickIter_zeroFree n
    have hmem : s0 ∈ tickIter n := by
      rw [hw]
      simp
    exact ((hz0 s0 hmem) rfl).elim
  | s1 =>
    obtain ⟨t', ht'⟩ := hhead
    subst ht'
    exact notBad_tickWord_fp1nohit_x1_iter n t' hw (h1regk t' rfl rfl)
  | s2 =>
    obtain ⟨t', ht'⟩ := hhead
    subst ht'
    exact notBad_tickWord_fp1nohit_x2_iter n t' hw
      (fun z hzmem => hz z (List.mem_cons_of_mem s1 hzmem))
      (h2cond t' rfl rfl)


/-- Ae=3 deadcopy residue at an iterate: the r58
closer with the first-hit reg/kill disjunction as the
orbit hypothesis (`reg = 3` census-wide). -/
theorem notBad_tickWord_of_deadcopy_ae3_hreg_iter (n : Nat)
    (Hbad : ∀ k, k ≤ n → ¬ BadConfig (tickIter k))
    (p : List Sym) (y x : Sym) (t : List Sym)
    (hw : tickIter n = p ++ y :: x :: t)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hae3 : (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3)
    (hreg : ∀ (pre : List Sym) (z : Sym) (post : List Sym)
      (o1 o2 : Sym) (O' : List Sym),
      jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post →
      dangerStep (pre.foldl dangerStep 0) z = 3 →
      (∀ u v w, jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = u ++ v :: w →
        dangerStep (u.foldl dangerStep 0) v = 3 → pre.length ≤ u.length) →
      (scanMids 0 pre).map flipSym = o1 :: o2 :: O' →
      ∀ (x' : Sym) (t' : List Sym),
        post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x] ++ t) =
          x' :: t' →
        (((O' ++
          [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x'] ++
            t').foldl dangerStep (dangerStep 1 (flipSym o2))) ≠ 2 ∨
          (∃ u s, Kills s ∧ t' = u ++ s))) :
    ¬ BadConfig (tickWord (tickIter n)) := by
  have hz : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
    intro z hzm
    apply tickIter_zeroFree n
    rw [hw]
    exact hzm
  have hhead : ∃ r, tickIter n = s1 :: r :=
    (tickIter_safe_of_notBad_le n Hbad).2.2.2
  have hp2 : 2 ≤ p.length :=
    death_position_ge_two (tickIter n)
      (tickIter_zeroFree n) hhead p y x t hw hp hd
  rw [hw]
  exact not_badConfig_tickWord_of_deadcopy_ae3 p y x t hz hp hd hp2 hae3 hreg


/-- Final wiring: WC‑112 (`Targets.CounterSafe`) from
the ten orbit tail properties only — the two `Inv3`
tail properties, the ae=3 first-hit reg disjunction,
the ae=1 tail facts, and the fp1nohit tail facts.
All dispatcher gaps are discharged by the assembled
closers. -/
theorem counterSafe_of_tail_props
    (hTtail : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 3 ≤ t.length →
      (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0 ≠ 3 →
      ¬ (p = [s1, s1] ∧ x = s1) →
      ∀ (t0 : List Sym) (a b c : Sym), t = t0 ++ [a, b, c] →
        t0.length + 3 = t.length →
        t0.foldl dangerStep
          ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
            [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x]).foldl
              dangerStep 0) = 2 → a ≠ s2)
    (hreg3 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
      ∀ (pre : List Sym) (z : Sym) (post : List Sym)
        (o1 o2 : Sym) (O' : List Sym),
        jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post →
        dangerStep (pre.foldl dangerStep 0) z = 3 →
        (∀ u v w, jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = u ++ v :: w →
          dangerStep (u.foldl dangerStep 0) v = 3 → pre.length ≤ u.length) →
        (scanMids 0 pre).map flipSym = o1 :: o2 :: O' →
        ∀ (x' : Sym) (t' : List Sym),
          post ++ ([flipSym (scanLast (p.foldl dangerStep 0) s2),
              flipSym x] ++ t) = x' :: t' →
          (((O' ++
            [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x'] ++
              t').foldl dangerStep (dangerStep 1 (flipSym o2))) ≠ 2 ∨
            (∃ u s, Kills s ∧ t' = u ++ s)))
    (h11tail : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s1] ++ s2 :: x :: t →
      (x = s1 → ∃ t', t = s1 :: t' ∧ t'.foldl dangerStep 1 ≠ 2) ∧
      (x = s2 → ∃ t', t = s2 :: t') ∧
      (∀ (t' : List Sym), t = s2 :: t' → x = s2 →
        ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
          (o1' o2' : Sym) (O'' : List Sym),
          ([s1, s2, s1, s1, s2] ++ t') = p' ++ y' :: x' :: t'' →
          AliveFrom 0 p' →
          dangerStep (p'.foldl dangerStep 0) y' = 3 →
          (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
          ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
            flipSym x'] ++ t'').foldl dangerStep
              (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
            ∃ u s, Kills s ∧ t'' = u ++ s))
    (hfp : ∀ (n : Nat) (x : Sym) (t : List Sym),
      tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
      (∃ t', t = s1 :: t') ∧
      (∀ (t' : List Sym), t = s1 :: t' → x = s1 →
        ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
          (o1' o2' : Sym) (O'' : List Sym),
          ([s1, s1, s1, s1, s2, s1] ++ t') = p' ++ y' :: x' :: t'' →
          AliveFrom 0 p' →
          dangerStep (p'.foldl dangerStep 0) y' = 3 →
          (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
          ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
            flipSym x'] ++ t'').foldl dangerStep
              (dangerStep 1 (flipSym o2'))) ≠ 2 ∨
            ∃ u s, Kills s ∧ t'' = u ++ s) ∧
      (∀ (t' : List Sym), t = s1 :: t' → x = s2 →
        ∀ (bs : List Sym) (x'' : Sym) (t'' : List Sym),
          [s1, s1] ++ (s1 :: t') = bs ++ s2 :: x'' :: t'' →
          (([s1, s1, s1] ++ bs).foldl dangerStep 0) = 2 →
          (((s1 :: flipSym x'' :: t'').foldl dangerStep 2)) = 2 →
          (∃ u s, Kills s ∧ t'' = u ++ s))) :
    Targets.CounterSafe := by
  have key : ∀ n, (∀ k, k ≤ n → ¬ BadConfig (tickIter k)) ∧
      ∀ (u : List Sym) (a b c : Sym),
        tickIter n = u ++ [a, b, c] → u.foldl dangerStep 0 = 2 → a ≠ s2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact not_badConfig_start
      · intro u a b c hu hf _
        have hulen : u.length = 0 := by
          have h1 := congrArg List.length hu
          have hlen0 : (tickIter 0).length = 3 := rfl
          simp only [List.length_append, List.length_cons, List.length_nil] at h1
          omega
        cases u with
        | nil =>
          simp at hf
        | cons d u1 =>
          simp at hulen
    | succ n ih =>
      obtain ⟨Hn, hInv3n⟩ := ih
      have hAe3' : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
          tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
          dangerStep (p.foldl dangerStep 0) y = 3 →
          (jRun (0, 0, 0, 0, 0, 0, false, 0, 0) p).2.2.1 = 3 →
          ¬ BadConfig (tickWord (tickIter n)) :=
        fun p y x t hw hp hd hae3 =>
          notBad_tickWord_of_deadcopy_ae3_hreg_iter n Hn p y x t hw hp hd hae3
            (hreg3 n p y x t hw hp hd hae3)
      have hOneOne' : ∀ (t : List Sym) (x : Sym),
          tickIter n = [s1, s1] ++ s2 :: x :: t →
          ¬ BadConfig (tickWord (tickIter n)) := by
        intro t x hw
        obtain ⟨h1, h2, h3⟩ := h11tail n x t hw
        exact notBad_tickWord_of_deadcopy_one_one_full_iter n x t hw
          (fun t' ht' hx1 => by
            obtain ⟨t'', ht''eq, hreg⟩ := h1 hx1
            have h : t' = t'' := by
              have hinj := ht'.symm.trans ht''eq
              simp only [List.cons.injEq] at hinj
              exact hinj.2
            rw [h]
            exact hreg)
          h3
          (fun hx1 => by
            obtain ⟨t', ht'eq, -⟩ := h1 hx1
            exact ⟨t', ht'eq⟩)
          (fun hx2 => h2 hx2)
      have hFp11' : ∀ (x : Sym) (t : List Sym),
          tickIter n = [s1, s2, s1] ++ s2 :: x :: t →
          ¬ BadConfig (tickWord (tickIter n)) := by
        intro x t hw
        obtain ⟨hhead, h1, h2⟩ := hfp n x t hw
        have hz : ∀ z ∈ t, z ≠ s0 := by
          intro z hzm
          apply tickIter_zeroFree n
          rw [hw]
          simp only [List.mem_append, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr hzm))
        exact notBad_tickWord_of_deadcopy_fp1nohit_full_iter n x t hw hz
          hhead h1 h2
      have hnb : ¬ BadConfig (tickIter (n + 1)) :=
        notBad_succ_of_deadcopy_residue n Hn
          (fun p y x t hw hp hd =>
            hres_dispatcher n Hn hInv3n hAe3' hOneOne' hFp11'
              p y x t hw hp hd)
      have hsafe : ∀ k, k ≤ n → ¬ Dangerous (tickIter k) :=
        fun k hk =>
          (tickIter_safe_of_notBad_le k
            (fun j hj => Hn j (Nat.le_trans hj hk))).2.1
      have hnd : ¬ Dangerous (tickIter n) := hsafe n (Nat.le_refl n)
      have hlen3 : 3 ≤ (tickIter n).length := tickIter_length_ge_three n hsafe
      have hhead : ∃ r, tickIter n = s1 :: r :=
        (tickIter_safe_of_notBad_le n Hn).2.2.2
      have hae1x1n : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
          tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
          dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 2 →
          ¬ (p = [s1, s1] ∧ x = s1) :=
        fun p y x t hw _ _ ht2 => hae1x1_of_safe n hsafe p y x t hw ht2
      have hstep := inv3_tickWord_step (tickIter n) hnd hlen3
        (tickIter_zeroFree n) hhead hae1x1n (hTtail n)
      refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hkn : k ≤ n
        · exact Hn k hkn
        · have hkn' : k = n + 1 := by omega
          subst hkn'
          exact hnb
      · intro u a b c hu hf ha2
        exact hstep u a b c hu hf ha2
  exact counterSafe_of_notBad (fun n => (key n).1 n (Nat.le_refl n))



/-- Entry state after the adjusted pair, in terms of
the adjusted fold state `ae`: `ds (ds ae s1) (flip x)`. -/
theorem deadcopy_entry_formula (p : List Sym) (x : Sym) (t : List Sym)
    (hz : ∀ z ∈ p ++ s2 :: x :: t, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) s2 = 3) :
    (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p ++
      [flipSym (scanLast (p.foldl dangerStep 0) s2), flipSym x]).foldl
        dangerStep 0 =
      dangerStep (dangerStep
        ((jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).foldl dangerStep 0) s1)
        (flipSym x) := by
  have hfoldp : p.foldl dangerStep 0 = 2 :=
    (death_eq_two_s2 p s2 x t hz hp hd).1
  have hb1 : flipSym (scanLast (p.foldl dangerStep 0) s2) = s1 := by
    rw [hfoldp]
    rfl
  rw [List.foldl_append, hb1]
  rfl

/-- Tick output at the `[s1, s1]` death with `x = s1`:
prefix `[s1, s2, s1, s2]`. -/
theorem tickWord_one_one_x1_prefix (t : List Sym)
    (hz : ∀ z ∈ [s1, s1] ++ s2 :: s1 :: t, z ≠ s0) :
    tickWord ([s1, s1] ++ s2 :: s1 :: t) = [s1, s2, s1, s2] ++ t := by
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] = [s1, s2] := by
    rw [jAdjLive_init]
    rfl
  have h := tickWord_deadcopy_adjlive_form [s1, s1] s1 t hz
    aliveFrom_one_one (by decide) (by decide)
  rw [hadj] at h
  have hb : flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2) = s1 := rfl
  rw [hb] at h
  exact h

/-- Tick output at the `[s1, s1]` death with `x = s2`:
prefix `[s1, s2, s1, s1]`. -/
theorem tickWord_one_one_x2_prefix (t : List Sym)
    (hz : ∀ z ∈ [s1, s1] ++ s2 :: s2 :: t, z ≠ s0) :
    tickWord ([s1, s1] ++ s2 :: s2 :: t) = [s1, s2, s1, s1] ++ t := by
  have hadj : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) [s1, s1] = [s1, s2] := by
    rw [jAdjLive_init]
    rfl
  have h := tickWord_deadcopy_adjlive_form [s1, s1] s2 t hz
    aliveFrom_one_one (by decide) (by decide)
  rw [hadj] at h
  have hb : flipSym (scanLast (([s1, s1]).foldl dangerStep 0) s2) = s1 := rfl
  rw [hb] at h
  exact h

/-- Tick output at the fp1-nohit death with `x = s1`,
cons form: prefix `[s1, s1, s1, s1, s2]`. -/
theorem tickWord_fp1_x1_prefix (t : List Sym) (hx : s1 ≠ s0) :
    tickWord ([s1, s2, s1] ++ s2 :: s1 :: t) =
      [s1, s1, s1, s1, s2] ++ t := by
  have h := tickWord_fp1_nohit_shape s1 t hx
  have e : flipSym s1 = s2 := rfl
  rw [e] at h
  calc tickWord ([s1, s2, s1] ++ s2 :: s1 :: t)
      = [s1, s1, s1] ++ ([s1, s2] ++ t) := h
    _ = [s1, s1, s1, s1, s2] ++ t := by simp [List.append_assoc]

/-- Tick output at the fp1-nohit death with `x = s2`,
cons form: prefix `[s1, s1, s1, s1, s1]`. -/
theorem tickWord_fp1_x2_prefix (t : List Sym) (hx : s2 ≠ s0) :
    tickWord ([s1, s2, s1] ++ s2 :: s2 :: t) =
      [s1, s1, s1, s1, s1] ++ t := by
  have h := tickWord_fp1_nohit_shape s2 t hx
  have e : flipSym s2 = s1 := rfl
  rw [e] at h
  calc tickWord ([s1, s2, s1] ++ s2 :: s2 :: t)
      = [s1, s1, s1] ++ ([s1, s1] ++ t) := h
    _ = [s1, s1, s1, s1, s1] ++ t := by simp [List.append_assoc]

/-- `AliveFrom` is inherited by prefixes. -/
theorem aliveFrom_take (a : Nat) (p : List Sym) (n : Nat)
    (h : AliveFrom a p) : AliveFrom a (p.take n) := by
  intro u y t hu
  have hp_eq : p = u ++ y :: (t ++ p.drop n) := by
    have h1 : p.take n ++ p.drop n = p := List.take_append_drop n p
    rw [hu] at h1
    calc p = (u ++ y :: t) ++ p.drop n := h1.symm
      _ = u ++ y :: (t ++ p.drop n) := by simp [List.append_assoc]
  exact h u y (t ++ p.drop n) hp_eq

/-- The `[s1, s2, s1, s2]` prefix is not alive: it dies
at its last cell. -/
theorem not_aliveFrom_one_two_one_two :
    ¬ AliveFrom 0 [s1, s2, s1, s2] := by
  intro h
  have hle := h [s1, s2, s1] s2 [] rfl
  have e : dangerStep (([s1, s2, s1]).foldl dangerStep 0) s2 = 3 := rfl
  omega

/-- Word-level closer for the `x = s1` `[s1, s1]` death:
the tick output `[s1, s2, s1, s2] ++ t` has a unique
alive death split `p' = [s1, s2, s1]`, so non-badness
reduces to the two head cases of `t`. -/
theorem notBadConfig_one_one_x1_tw (t : List Sym)
    (hz : ∀ z ∈ t, z ≠ s0)
    (h1 : ∀ t', t = s1 :: t' → t'.foldl dangerStep 1 ≠ 2)
    (h2 : ∀ t'', t = s2 :: t'' →
      (([s1, s1, s1] ++ t'').foldl dangerStep 2) ≠ 2 ∨
        ∃ u s, Kills s ∧ t'' = u ++ s) :
    ¬ BadConfig ([s1, s2, s1, s2] ++ t) := by
  rintro ⟨p, y, x, tt, o1, o2, O', hw, halive, hd, houts, -, hreg, hnkill⟩
  have htake : p = ([s1, s2, s1, s2] ++ t).take p.length := by
    rw [hw]
    exact List.take_left.symm
  have hdrop : y :: x :: tt = ([s1, s2, s1, s2] ++ t).drop p.length := by
    rw [hw]
    exact List.drop_left.symm
  have hlen3 : p.length = 3 := by
    by_cases hge : 4 ≤ p.length
    · have hpre : AliveFrom 0 [s1, s2, s1, s2] := by
        have h1 : AliveFrom 0 (([s1, s2, s1, s2] ++ t).take p.length) := by
          rw [← htake]
          exact halive
        rw [List.take_append, List.take_of_length_le hge] at h1
        exact aliveFrom_of_append_left 0 [s1, s2, s1, s2] _ h1
      exact absurd hpre not_aliveFrom_one_two_one_two
    · by_cases h3 : p.length = 3
      · exact h3
      · have hple2 : p.length ≤ 2 := by omega
        have hcases : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
        rcases hcases with h0 | h1' | h2'
        · have hp0 : p = [] := by
            rw [htake, h0]
            rfl
          subst hp0
          have hy1 : y = s1 := by
            have h0' : y :: x :: tt = s1 :: s2 :: s1 :: s2 :: t := hdrop
            have := congrArg List.head? h0'
            simpa using this
          rw [hy1] at hd
          have e : dangerStep 0 s1 = 1 := rfl
          simp only [List.foldl_nil] at hd
          rw [e] at hd
          exact absurd hd (by decide)
        · have hp1 : p = [s1] := by
            rw [htake, h1']
            rfl
          subst hp1
          have hy2 : y = s2 := by
            have h1'' : y :: x :: tt = s2 :: s1 :: s2 :: t := hdrop
            have := congrArg List.head? h1''
            simpa using this
          rw [hy2] at hd
          have ef : ([s1]).foldl dangerStep 0 = 1 := rfl
          rw [ef] at hd
          have e : dangerStep 1 s2 = 1 := rfl
          rw [e] at hd
          exact absurd hd (by decide)
        · have hp2 : p = [s1, s2] := by
            rw [htake, h2']
            rfl
          subst hp2
          have hy1 : y = s1 := by
            have h2'' : y :: x :: tt = s1 :: s2 :: t := hdrop
            have := congrArg List.head? h2''
            simpa using this
          rw [hy1] at hd
          have ef : ([s1, s2]).foldl dangerStep 0 = 1 := rfl
          rw [ef] at hd
          have e : dangerStep 1 s1 = 2 := rfl
          rw [e] at hd
          exact absurd hd (by decide)
  have hp3 : p = [s1, s2, s1] := by
    rw [htake, hlen3]
    rfl
  subst hp3
  have hdrop3 : y :: x :: tt = s2 :: t := hdrop
  have hy2 : y = s2 := by
    have := congrArg List.head? hdrop3
    simpa using this
  subst hy2
  have hxtt : x :: tt = t := by
    have := congrArg List.tail hdrop3
    simpa using this
  have houts2 : (scanMids 0 [s1, s2, s1]).map flipSym = [s2, s2, s1] := rfl
  rw [houts2] at houts
  simp only [List.cons.injEq] at houts
  obtain ⟨-, ho2, hO'⟩ := houts
  subst ho2
  subst hO'
  have hda : dangerStep 1 (flipSym s2) = 2 := rfl
  have hscan : flipSym (scanLast (([s1, s2, s1]).foldl dangerStep 0) s2) = s1 := rfl
  rw [hscan, hda] at hreg
  cases t with
  | nil =>
    simp at hxtt
  | cons c t' =>
    simp only [List.cons.injEq] at hxtt
    obtain ⟨hx, htt⟩ := hxtt
    subst hx
    subst htt
    cases x with
    | s0 =>
      exact absurd rfl (hz s0 (by simp))
    | s1 =>
      have eflip : flipSym s1 = s2 := rfl
      rw [eflip] at hreg
      have hreg1 : ([s1, s1, s2] ++ tt).foldl dangerStep 2 =
          tt.foldl dangerStep 1 := by
        rw [List.foldl_append]
        rfl
      have hregform : ([s1] ++ [s1, s2] ++ tt).foldl dangerStep 2 =
          ([s1, s1, s2] ++ tt).foldl dangerStep 2 := by
        simp [List.append_assoc]
      rw [hregform, hreg1] at hreg
      exact absurd hreg (h1 tt rfl)
    | s2 =>
      have eflip : flipSym s2 = s1 := rfl
      rw [eflip] at hreg
      have hregform : ([s1] ++ [s1, s1] ++ tt).foldl dangerStep 2 =
          ([s1, s1, s1] ++ tt).foldl dangerStep 2 := by
        simp [List.append_assoc]
      rw [hregform] at hreg
      rcases h2 tt rfl with hne | hkill
      · exact absurd hreg hne
      · exact hnkill hkill

/-- Shallow split computation for the `x = s2`
`[s1, s1]` death: a length-5 witness prefix over
`[s1, s2, s1, s1, s2] ++ t'` is forced to be
`[s1, s2, s1, s1, s2]`, with `da = 2` and region
fold over `[s1, s2, s1] ++ [s1, flip x'] ++ t''`. -/
theorem one_one_x2_shallow_reg (t' : List Sym)
    (hz : ∀ z ∈ t', z ≠ s0)
    (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
    (o1' o2' : Sym) (O'' : List Sym)
    (hw : [s1, s2, s1, s1, s2] ++ t' = p' ++ y' :: x' :: t'')
    (hlen : p'.length = 5)
    (hd : dangerStep (p'.foldl dangerStep 0) y' = 3)
    (houts : (scanMids 0 p').map flipSym = o1' :: o2' :: O'') :
    o2' = s2 ∧ O'' = [s1, s2, s1] ∧ y' = s2 ∧
      ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
        flipSym x'] ++ t'').foldl dangerStep
          (dangerStep 1 (flipSym o2'))) =
        (([s1, s2, s1] ++ [s1, flipSym x'] ++ t'').foldl dangerStep 2) := by
  have htake : p' = ([s1, s2, s1, s1, s2] ++ t').take p'.length := by
    rw [hw]
    exact List.take_left.symm
  have hp' : p' = [s1, s2, s1, s1, s2] := by
    rw [htake, hlen]
    rfl
  subst hp'
  have hdrop' : y' :: x' :: t'' = t' := by
    have h2 : y' :: x' :: t'' =
        ([s1, s2, s1, s1, s2] ++ t').drop ([s1, s2, s1, s1, s2]).length := by
      rw [hw]
      exact List.drop_left.symm
    exact h2
  have hy'mem : y' ∈ t' := by
    rw [← hdrop']
    simp
  have hfold : ([s1, s2, s1, s1, s2]).foldl dangerStep 0 = 2 := rfl
  rw [hfold] at hd
  have hy' : y' = s2 := by
    cases y' with
    | s0 => exact absurd rfl (hz s0 hy'mem)
    | s1 =>
      have e : dangerStep 2 s1 = 0 := rfl
      rw [e] at hd
      exact absurd hd (by decide)
    | s2 => rfl
  subst hy'
  have houts2 : (scanMids 0 [s1, s2, s1, s1, s2]).map flipSym =
      [s2, s2, s1, s2, s1] := rfl
  rw [houts2] at houts
  simp only [List.cons.injEq] at houts
  obtain ⟨-, ho2, hO''⟩ := houts
  subst ho2
  subst hO''
  have hda : dangerStep 1 (flipSym s2) = 2 := rfl
  have hscan : flipSym (scanLast (([s1, s2, s1, s1, s2]).foldl dangerStep 0) s2) =
      s1 := rfl
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [hscan, hda]

/-- Block transducer for alive prefixes of the
`x = s2` tick output `[s1, s2, s1, s1, s2] ++ t'`:
tracks fold state and the fold of scan outputs
from state `2` (entry-state tracking). -/
abbrev EState := Nat × Nat

def eStep (st : EState) (c : Sym) : EState :=
  (dangerStep st.1 c,
   dangerStep st.2 (flipSym (scanMid st.1 c)))

def eRun (st : EState) (w : List Sym) : EState :=
  w.foldl eStep st

/-- Reachable entry-transducer states (10 states,
closed over all cells). -/
def eGoodList : List EState :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 3), (3, 0), (3, 1), (3, 2),
   (3, 3)]

theorem eGood_init : ((1, 2) : EState) ∈ eGoodList := by decide

theorem eStep_mem (st : EState) (hs : st ∈ eGoodList) (c : Sym) :
    eStep st c ∈ eGoodList := by
  have hs' : st = (0, 2) ∨ st = (0, 3) ∨ st = (1, 2) ∨ st = (1, 3) ∨
      st = (2, 0) ∨ st = (2, 3) ∨ st = (3, 0) ∨ st = (3, 1) ∨
      st = (3, 2) ∨ st = (3, 3) := by
    simpa [eGoodList] using hs
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases c <;> decide

/-- Filter: fold state `2` occurs only with entry
fold `0` or `3`. -/
theorem eGood_f2 :
    eGoodList.all (fun st => !(st.1 == 2) || st.2 == 0 || st.2 == 3) =
      true := rfl

theorem eRun_mem (st : EState) (hs : st ∈ eGoodList) (w : List Sym) :
    eRun st w ∈ eGoodList := by
  induction w generalizing st with
  | nil => exact hs
  | cons c w ih =>
    have h1 : eRun st (c :: w) = eRun (eStep st c) w := rfl
    rw [h1]
    exact ih _ (eStep_mem st hs c)

theorem eRun_fst (st : EState) (w : List Sym) :
    (eRun st w).1 = w.foldl dangerStep st.1 := by
  induction w generalizing st with
  | nil => rfl
  | cons c w ih =>
    have h1 : eRun st (c :: w) = eRun (eStep st c) w := rfl
    rw [h1, ih]
    rfl

/-- The emitted cells of the entry run are the flipped
scan outputs of `w` from the fold state. -/
theorem eRun_snd (st : EState) (w : List Sym) :
    (eRun st w).2 = ((scanMids st.1 w).map flipSym).foldl dangerStep st.2 := by
  induction w generalizing st with
  | nil => rfl
  | cons c w ih =>
    have h1 : eRun st (c :: w) = eRun (eStep st c) w := rfl
    have hscan : scanMids st.1 (c :: w) =
        scanMid st.1 c :: scanMids (dangerStep st.1 c) w := rfl
    rw [h1, ih, hscan]
    rfl

/-- Entry classification at alive death splits of the
`x = s2` tick output: `da = 2` and the region fold
equals the fold of the remaining tail from the
entry value `x'` itself (`1` for `s1`, `2` for `s2`). -/
theorem one_one_x2_entry_class (t' : List Sym)
    (hz : ∀ z ∈ t', z ≠ s0)
    (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
    (o1' o2' : Sym) (O'' : List Sym)
    (hw : [s1, s2, s1, s1, s2] ++ t' = p' ++ y' :: x' :: t'')
    (halive : AliveFrom 0 p')
    (hd : dangerStep (p'.foldl dangerStep 0) y' = 3)
    (houts : (scanMids 0 p').map flipSym = o1' :: o2' :: O'')
    (hnohit : ∀ pre post, O'' = pre ++ post →
      (pre.foldl dangerStep (dangerStep 1 (flipSym o2'))) ≠ 3) :
    (x' = s1 ∧
      ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
        flipSym x'] ++ t'').foldl dangerStep
          (dangerStep 1 (flipSym o2'))) = t''.foldl dangerStep 1) ∨
    (x' = s2 ∧
      ((O'' ++ [flipSym (scanLast (p'.foldl dangerStep 0) y'),
        flipSym x'] ++ t'').foldl dangerStep
          (dangerStep 1 (flipSym o2'))) = t''.foldl dangerStep 2) := by
  -- membership facts for the split cells
  have hy'mem : y' ∈ [s1, s2, s1, s1, s2] ++ t' := by
    rw [hw]
    exact List.mem_append_right _ List.mem_cons_self
  have hx'mem : x' ∈ [s1, s2, s1, s1, s2] ++ t' := by
    rw [hw]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hTw0 : ∀ z ∈ [s1, s2, s1, s1, s2] ++ t', z ≠ s0 := by
    intro z hzmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzmem
    rcases hzmem with (rfl | rfl | rfl | rfl | rfl) | h
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact hz z h
  have hy'0 : y' ≠ s0 := hTw0 y' hy'mem
  have hx'0 : x' ≠ s0 := hTw0 x' hx'mem
  -- |p'| ≥ 2 and the `[s1, s2]` head form
  have hple2 : 2 ≤ p'.length := by
    have h1 : (scanMids 0 p').length = p'.length := scanMids_length (a := 0) p'
    have h2 := congrArg List.length houts
    simp only [List.length_map, List.length_cons] at h2
    rw [h1] at h2
    omega
  obtain ⟨w, hp'w⟩ : ∃ w, p' = [s1, s2] ++ w := by
    have hw2 : [s1, s2] ++ ([s1, s1, s2] ++ t') = p' ++ y' :: x' :: t'' := hw
    rw [List.append_eq_append_iff] at hw2
    rcases hw2 with ⟨as, has, -⟩ | ⟨bs, hbs, -⟩
    · exact ⟨as, has⟩
    · have hlen : p'.length + bs.length = 2 := by
        have h := congrArg List.length hbs
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      cases bs with
      | nil =>
        have hp2 : p' = [s1, s2] := by
          rw [List.append_nil] at hbs
          exact hbs.symm
        exact ⟨[], by rw [hp2]; simp⟩
      | cons c bs' =>
        simp only [List.length_cons] at hlen
        omega
  -- outputs form: o1' = o2' = s2, O'' = scan outputs of w from 1
  have houtsform : (scanMids 0 p').map flipSym =
      [s2, s2] ++ (scanMids 1 w).map flipSym := by
    rw [hp'w, scanMids_append]
    have e1 : (scanMids 0 [s1, s2]).map flipSym = [s2, s2] := rfl
    have e2 : ([s1, s2]).foldl dangerStep 0 = 1 := rfl
    rw [e2, List.map_append, e1]
  rw [houtsform] at houts
  simp only [List.cons_append, List.cons.injEq] at houts
  obtain ⟨-, ho2', hO''⟩ := houts
  subst ho2'
  subst hO''
  have hda : dangerStep 1 (flipSym s2) = 2 := rfl
  -- fold p' = 2 and y' = s2
  have hfoldle : p'.foldl dangerStep 0 ≤ 2 := by
    have hp'ne : p' ≠ [] := by
      rw [hp'w]
      simp
    obtain ⟨u, z, hu⟩ := exists_append_singleton p' hp'ne
    have hle := halive u z [] hu
    have e1 : p'.foldl dangerStep 0 = dangerStep (u.foldl dangerStep 0) z := by
      rw [hu, List.foldl_append]
      rfl
    omega
  have hfold2 : p'.foldl dangerStep 0 = 2 ∧ y' = s2 := by
    have hcases : p'.foldl dangerStep 0 = 0 ∨ p'.foldl dangerStep 0 = 1 ∨
        p'.foldl dangerStep 0 = 2 := by omega
    rcases hcases with hf | hf | hf
    · rw [hf] at hd
      cases y' with
      | s0 => exact absurd rfl hy'0
      | s1 =>
        have e : dangerStep 0 s1 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 0 s2 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · rw [hf] at hd
      cases y' with
      | s0 => exact absurd rfl hy'0
      | s1 =>
        have e : dangerStep 1 s1 = 2 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 =>
        have e : dangerStep 1 s2 = 1 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
    · refine ⟨hf, ?_⟩
      rw [hf] at hd
      cases y' with
      | s0 => exact absurd rfl hy'0
      | s1 =>
        have e : dangerStep 2 s1 = 0 := rfl
        rw [e] at hd
        exact absurd hd (by decide)
      | s2 => rfl
  obtain ⟨hfold2', hy'2⟩ := hfold2
  subst hy'2
  have hscan : flipSym (scanLast (p'.foldl dangerStep 0) s2) = s1 := by
    rw [hfold2']
    rfl
  -- entry fold value via the transducer
  have hmem : eRun ((1, 2) : EState) w ∈ eGoodList :=
    eRun_mem _ eGood_init w
  have hfst : (eRun ((1, 2) : EState) w).1 = 2 := by
    rw [eRun_fst]
    have e1 : p'.foldl dangerStep 0 = w.foldl dangerStep 1 := by
      rw [hp'w, List.foldl_append]
      rfl
    rw [← e1]
    exact hfold2'
  have hsnd : (eRun ((1, 2) : EState) w).2 =
      ((scanMids 1 w).map flipSym).foldl dangerStep 2 := eRun_snd _ _
  have hall := eGood_f2
  rw [List.all_eq_true] at hall
  have hfilt := hall _ hmem
  rw [hfst] at hfilt
  have hfilt2 : (2 == 2) = false ∨ ((eRun ((1, 2) : EState) w).2 == 0) = true ∨
      ((eRun ((1, 2) : EState) w).2 == 3) = true := by
    have e1 : ((2 : Nat) == 2) = true := rfl
    rw [e1] at hfilt
    simpa using hfilt
  have hfilt3 : (eRun ((1, 2) : EState) w).2 = 0 ∨
      (eRun ((1, 2) : EState) w).2 = 3 := by
    rcases hfilt2 with h | h | h
    · exact absurd h (by decide)
    · exact Or.inl (beq_iff_eq.mp h)
    · exact Or.inr (beq_iff_eq.mp h)
  clear hfilt hfilt2
  have hsnd0 : ((scanMids 1 w).map flipSym).foldl dangerStep 2 = 0 := by
    have hno3 : ((scanMids 1 w).map flipSym).foldl dangerStep 2 ≠ 3 := by
      have h := hnohit ((scanMids 1 w).map flipSym) [] (by simp)
      rw [hda] at h
      exact h
    rw [hsnd] at hfilt3
    rcases hfilt3 with h | h
    · exact h
    · exact absurd h hno3
  -- region fold computation
  have hregform : (((scanMids 1 w).map flipSym) ++ [flipSym (scanLast (p'.foldl dangerStep 0) s2),
        flipSym x'] ++ t'').foldl dangerStep (dangerStep 1 (flipSym s2)) =
      t''.foldl dangerStep
        (dangerStep (dangerStep
          (((scanMids 1 w).map flipSym).foldl dangerStep 2) s1) (flipSym x')) := by
    rw [hscan, hda, List.foldl_append, List.foldl_append]
    rfl
  rw [hsnd0] at hregform
  cases x' with
  | s0 => exact absurd rfl hx'0
  | s1 =>
    left
    refine ⟨rfl, ?_⟩
    have e1 : flipSym s1 = s2 := rfl
    have e2 : dangerStep (dangerStep 0 s1) s2 = 1 := rfl
    rw [e1, e2] at hregform
    exact hregform
  | s2 =>
    right
    refine ⟨rfl, ?_⟩
    have e1 : flipSym s2 = s1 := rfl
    have e2 : dangerStep (dangerStep 0 s1) s1 = 2 := rfl
    rw [e1, e2] at hregform
    exact hregform


/-- Word-level closer for the `x = s2` `[s1, s1]`
death: non-badness of `[s1, s2, s1, s1, s2] ++ t'`
from the entry classification plus tail-fold facts
at every no-hit split. -/
theorem notBadConfig_one_one_x2_tw (t' : List Sym)
    (hz : ∀ z ∈ t', z ≠ s0)
    (hfold1 : ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
        (o1' o2' : Sym) (O'' : List Sym),
      x' = s1 →
      [s1, s2, s1, s1, s2] ++ t' = p' ++ y' :: x' :: t'' →
      AliveFrom 0 p' →
      dangerStep (p'.foldl dangerStep 0) y' = 3 →
      (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
      (∀ pre post, O'' = pre ++ post →
        (pre.foldl dangerStep (dangerStep 1 (flipSym o2'))) ≠ 3) →
      t''.foldl dangerStep 1 ≠ 2)
    (hfold2 : ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
        (o1' o2' : Sym) (O'' : List Sym),
      x' = s2 →
      [s1, s2, s1, s1, s2] ++ t' = p' ++ y' :: x' :: t'' →
      AliveFrom 0 p' →
      dangerStep (p'.foldl dangerStep 0) y' = 3 →
      (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
      (∀ pre post, O'' = pre ++ post →
        (pre.foldl dangerStep (dangerStep 1 (flipSym o2'))) ≠ 3) →
      t''.foldl dangerStep 2 ≠ 2) :
    ¬ BadConfig ([s1, s2, s1, s1, s2] ++ t') := by
  rintro ⟨p', y', x', t'', o1', o2', O'', hw, halive, hd, houts, hnohit,
    hreg, -⟩
  rcases one_one_x2_entry_class t' hz p' y' x' t'' o1' o2' O'' hw halive hd
      houts hnohit with ⟨hx1, hreg1⟩ | ⟨hx2, hreg2⟩
  · rw [hreg1] at hreg
    exact absurd hreg
      (hfold1 p' y' x' t'' o1' o2' O'' hx1 hw halive hd houts hnohit)
  · rw [hreg2] at hreg
    exact absurd hreg
      (hfold2 p' y' x' t'' o1' o2' O'' hx2 hw halive hd houts hnohit)


/-- Suffix block `[s1, s1, s2, s2]` never folds to
`2` from any start `≤ 3` (fold values `3,3,1,3`). -/
theorem fold_append_one_one_two_two_ne_two (u : List Sym) (a : Nat)
    (ha : a ≤ 3) : (u ++ [s1, s1, s2, s2]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  have hm : u.foldl dangerStep a ≤ 3 :=
    dangerFold_le_three_from2 u a ha
  have hcases : u.foldl dangerStep a = 0 ∨ u.foldl dangerStep a = 1 ∨
      u.foldl dangerStep a = 2 ∨ u.foldl dangerStep a = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Suffix block `[s2, s1, s2, s2]` never folds to
`2` from any start `≤ 3` (constant fold `3`). -/
theorem fold_append_two_one_two_two_ne_two (u : List Sym) (a : Nat)
    (ha : a ≤ 3) : (u ++ [s2, s1, s2, s2]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  have hm : u.foldl dangerStep a ≤ 3 :=
    dangerFold_le_three_from2 u a ha
  have hcases : u.foldl dangerStep a = 0 ∨ u.foldl dangerStep a = 1 ∨
      u.foldl dangerStep a = 2 ∨ u.foldl dangerStep a = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Suffix block `[s1, s2, s1, s1]` never folds to
`2` from any start `≤ 3` (fold values `0,3,1,3`). -/
theorem fold_append_one_two_one_one_ne_two (u : List Sym) (a : Nat)
    (ha : a ≤ 3) : (u ++ [s1, s2, s1, s1]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  have hm : u.foldl dangerStep a ≤ 3 :=
    dangerFold_le_three_from2 u a ha
  have hcases : u.foldl dangerStep a = 0 ∨ u.foldl dangerStep a = 1 ∨
      u.foldl dangerStep a = 2 ∨ u.foldl dangerStep a = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Suffix block `[s1, s2, s2, s2]` never folds to
`2` from any start `≤ 3` (fold values `1,3,3,3`). -/
theorem fold_append_one_two_two_two_ne_two (u : List Sym) (a : Nat)
    (ha : a ≤ 3) : (u ++ [s1, s2, s2, s2]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  have hm : u.foldl dangerStep a ≤ 3 :=
    dangerFold_le_three_from2 u a ha
  have hcases : u.foldl dangerStep a = 0 ∨ u.foldl dangerStep a = 1 ∨
      u.foldl dangerStep a = 2 ∨ u.foldl dangerStep a = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Suffix block `[s2, s1, s1, s1]` never folds to
`2` when the mid-fold state is `2` or `3`
(fold values from `2, 3` are both `3`). -/
theorem fold_append_two_one_one_one_ne_two_of_mid (u : List Sym) (a : Nat)
    (hmid : u.foldl dangerStep a = 2 ∨ u.foldl dangerStep a = 3) :
    (u ++ [s2, s1, s1, s1]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  rcases hmid with h | h <;> rw [h] <;> decide


/-- Tail-fold discharge from suffix data: if the
remaining tail ends with one of the good blocks
(or `[s2, s1, s1, s1]` with mid-fold in `{2, 3}`,
or `[s1, s1, s1, s1]` with entry `2`), both entry
folds avoid `2`. -/
theorem x2_tail_fold_of_suffix (t'' : List Sym) (entry : Nat)
    (he : entry = 1 ∨ entry = 2)
    (h : (∃ u, t'' = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, t'' = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, t'' = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, t'' = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, t'' = u ++ [s2, s1, s1, s1] ∧
        (u.foldl dangerStep entry = 2 ∨ u.foldl dangerStep entry = 3)) ∨
      (∃ u, t'' = u ++ [s1, s1, s1, s1] ∧
        (u.foldl dangerStep entry = 0 ∨ u.foldl dangerStep entry = 3))) :
    t''.foldl dangerStep entry ≠ 2 := by
  have he3 : entry ≤ 3 := by omega
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu, hm⟩ | ⟨u, hu, hm⟩
  · rw [hu]
    exact fold_append_one_one_two_two_ne_two u entry he3
  · rw [hu]
    exact fold_append_two_one_two_two_ne_two u entry he3
  · rw [hu]
    exact fold_append_one_two_one_one_ne_two u entry he3
  · rw [hu]
    exact fold_append_one_two_two_two_ne_two u entry he3
  · rw [hu]
    exact fold_append_two_one_one_one_ne_two_of_mid u entry hm
  · rw [hu, List.foldl_append]
    rcases hm with hm | hm <;> rw [hm] <;> decide


/-- Word-level closer for the `x = s2` `[s1, s1]`
death with suffix oracle: non-badness of
`[s1, s2, s1, s1, s2] ++ t'` from per-split suffix
data on the remaining tail at entry `x'` (via
`x2_tail_fold_of_suffix`). -/
theorem notBadConfig_one_one_x2_tw_of_suffix (t' : List Sym)
    (hz : ∀ z ∈ t', z ≠ s0)
    (hsuf : ∀ (p' : List Sym) (y' x' : Sym) (t'' : List Sym)
        (o1' o2' : Sym) (O'' : List Sym),
      [s1, s2, s1, s1, s2] ++ t' = p' ++ y' :: x' :: t'' →
      AliveFrom 0 p' →
      dangerStep (p'.foldl dangerStep 0) y' = 3 →
      (scanMids 0 p').map flipSym = o1' :: o2' :: O'' →
      (∀ pre post, O'' = pre ++ post →
        (pre.foldl dangerStep (dangerStep 1 (flipSym o2'))) ≠ 3) →
      (x' = s1 ∧ t''.foldl dangerStep 1 ≠ 2) ∨
        (x' = s2 ∧ t''.foldl dangerStep 2 ≠ 2)) :
    ¬ BadConfig ([s1, s2, s1, s1, s2] ++ t') := by
  apply notBadConfig_one_one_x2_tw t' hz
  · intro p' y' x' t'' o1' o2' O'' hx1 hw halive hd houts hnohit
    rcases hsuf p' y' x' t'' o1' o2' O'' hw halive hd houts hnohit with
      ⟨-, h⟩ | ⟨hx2, -⟩
    · exact h
    · rw [hx1] at hx2
      exact absurd hx2 (by decide)
  · intro p' y' x' t'' o1' o2' O'' hx2 hw halive hd houts hnohit
    rcases hsuf p' y' x' t'' o1' o2' O'' hw halive hd houts hnohit with
      ⟨hx1, -⟩ | ⟨-, h⟩
    · rw [hx2] at hx1
      exact absurd hx1 (by decide)
    · exact h


/-- Deadcopy ticks preserve the last four cells
of the tail: if `t = t0 ++ [a, b, c, d]`, the tick
output ends with `[a, b, c, d]`. -/
theorem tickWord_ends4_of_deadcopy (p : List Sym) (y x a b c d : Sym)
    (t0 : List Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    ∃ u, tickWord (p ++ y :: x :: (t0 ++ [a, b, c, d])) =
      u ++ [a, b, c, d] := by
  obtain ⟨Q, hQ, -⟩ := cStep_append_tail
    (((scanMids 0 p).map flipSym) ++
      [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] ++ t0)
    [a, b, c, d]
    (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, scanMids_length (a := 0)]
      omega)
  refine ⟨Q, ?_⟩
  unfold tickWord
  rw [show visitWord (p ++ y :: x :: (t0 ++ [a, b, c, d])) =
      visitAux 0 (p ++ y :: x :: (t0 ++ [a, b, c, d])) from rfl,
    visitAux_deadcopy_shape 0 p y x (t0 ++ [a, b, c, d]) hp hd, ← hQ]
  congr 1
  simp [List.append_assoc]


/-- Extending fold-1 ticks end with `[s1, s1, s2, s2]`:
the visit ending block `[s2, s1, s1, s2, s2]` survives
the `cStep` head rewrite. -/
theorem tickWord_ends4_of_extending_fold1 (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 1)
    (hp2 : 2 ≤ p.length) :
    ∃ u, tickWord (p ++ [y]) = u ++ [s1, s1, s2, s2] := by
  have houts2 : 2 ≤ ((scanMids 0 p).map flipSym).length := by
    simp only [List.length_map, scanMids_length (a := 0)]
    exact hp2
  obtain ⟨Q, hQ, -⟩ := cStep_append_tail
    (((scanMids 0 p).map flipSym) ++ [s2]) [s1, s1, s2, s2]
    (by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
  refine ⟨Q, ?_⟩
  unfold tickWord
  rw [visitWord_append_single_fold1 p y hp hd, ← hQ]
  congr 1
  simp [List.append_assoc]


/-- Extending fold-0 ticks (prefix length `≥ 4`)
end with `[s2, s1, s2, s2]`: the death-step forces
fold `p` = `2`, `y = s1`, and the scan outputs of
`p` end with `[s2, s1]`. -/
theorem tickWord_ends4_of_extending_fold0 (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p ++ [y], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 0)
    (hp3 : 4 ≤ p.length) :
    ∃ u, tickWord (p ++ [y]) = u ++ [s2, s1, s2, s2] := by
  have hy0 : y ≠ s0 := hz y (by simp)
  have hfoldle : p.foldl dangerStep 0 ≤ 2 := by
    have hpne : p ≠ [] := by
      cases p with
      | nil => simp at hp3
      | cons c p' => simp
    obtain ⟨u, z, hu⟩ := exists_append_singleton p hpne
    have hle := hp u z [] hu
    have e1 : p.foldl dangerStep 0 = dangerStep (u.foldl dangerStep 0) z := by
      rw [hu, List.foldl_append]
      rfl
    omega
  have hfold2y : p.foldl dangerStep 0 = 2 ∧ y = s1 := by
    have hcases : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases hcases with hf | hf | hf
    · rw [hf] at hd
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [hf] at hd
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · refine ⟨hf, ?_⟩
      rw [hf] at hd
      cases y with
      | s0 => exact absurd rfl hy0
      | s1 => rfl
      | s2 => exact absurd hd (by decide)
  obtain ⟨hfold2, rfl⟩ := hfold2y
  -- split p = q ++ [c1, c2] and classify the last output pair
  obtain ⟨q, c1, c2, hpq⟩ : ∃ q c1 c2, p = q ++ [c1, c2] := by
    obtain ⟨qq, z, hqq⟩ := exists_append_singleton p (by
      cases p with
      | nil => simp at hp3
      | cons c p' => simp)
    obtain ⟨q0, c1', hq0⟩ := exists_append_singleton qq (by
      cases qq with
      | nil =>
        have : p.length = 1 := by
          rw [hqq]
          simp
        omega
      | cons c qq' => simp)
    exact ⟨q0, c1', z, by rw [hqq, hq0]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  have hqeq : q.foldl dangerStep 0 ≤ 2 := by
    have h1 : AliveFrom 0 q :=
      aliveFrom_of_append_left 0 q _ (by rw [← hpq]; exact hp)
    have hqne : q ≠ [] := by
      intro hq0
      rw [hq0] at hpq
      simp at hpq
      rw [hpq] at hp3
      simp at hp3
    obtain ⟨u, z, hu⟩ := exists_append_singleton q hqne
    have hle := h1 u z [] hu
    have e1 : q.foldl dangerStep 0 = dangerStep (u.foldl dangerStep 0) z := by
      rw [hu, List.foldl_append]
      rfl
    omega
  have hc10 : c1 ≠ s0 := hz c1 (by rw [hpq]; simp)
  have hc20 : c2 ≠ s0 := hz c2 (by rw [hpq]; simp)
  have hpair : (scanMids 0 p).map flipSym =
      ((scanMids 0 q).map flipSym) ++ [s2, s1] := by
    have hafold : p.foldl dangerStep 0 =
        dangerStep (dangerStep (q.foldl dangerStep 0) c1) c2 := by
      rw [hpq, List.foldl_append]
      rfl
    rw [hfold2] at hafold
    have hscan : (scanMids 0 p).map flipSym =
        (scanMids 0 q).map flipSym ++
          [flipSym (scanMid (q.foldl dangerStep 0) c1),
            flipSym (scanMid (dangerStep (q.foldl dangerStep 0) c1) c2)] := by
      rw [hpq, scanMids_append]
      rw [List.map_append]
      rfl
    rw [hscan]
    have hcq : q.foldl dangerStep 0 = 0 ∨ q.foldl dangerStep 0 = 1 ∨
        q.foldl dangerStep 0 = 2 := by omega
    rcases hcq with h0 | h0 | h0
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          have e1 : flipSym (scanMid 0 s1) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 0 s1) s1) = s1 := rfl
          rw [h0, e1, e2]
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
      | s2 =>
        rw [h0] at hafold
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 => exact absurd hafold (by decide)
        | s2 => exact absurd hafold (by decide)
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
      | s2 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          have e1 : flipSym (scanMid 1 s2) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 1 s2) s1) = s1 := rfl
          rw [h0, e1, e2]
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          have e1 : flipSym (scanMid 2 s1) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 2 s1) s2) = s1 := rfl
          rw [h0, e1, e2]
      | s2 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
  -- assemble the visit ending and apply cStep in cons form
  have hvisit : visitWord (p ++ [s1]) =
      ((scanMids 0 q).map flipSym) ++ [s2, s1, s2, s2] := by
    rw [visitWord_append_single_fold0 p s1 hp hd, hpair]
    have hscan : flipSym (scanLast (p.foldl dangerStep 0) s1) = s2 := by
      rw [hfold2]
      rfl
    rw [hscan]
    simp [List.append_assoc]
  have hvisit2 : visitWord (p ++ [s1]) =
      (scanMids 0 p).map flipSym ++ [s2, s2] := by
    rw [visitWord_append_single_fold0 p s1 hp hd]
    have hscan : flipSym (scanLast (p.foldl dangerStep 0) s1) = s2 := by
      rw [hfold2]
      rfl
    rw [hscan]
  obtain ⟨o1, o2, O'', hO⟩ : ∃ o1 o2 O'',
      (scanMids 0 p).map flipSym = o1 :: o2 :: (O'' ++ [s2, s1]) := by
    have hlen3 : 4 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 q).map flipSym with
    | nil =>
      rw [hsc] at hpair
      simp only [List.nil_append] at hpair
      have h2 := congrArg List.length hpair
      simp only [List.length_map, scanMids_length (a := 0),
        List.length_cons, List.length_nil] at h2
      omega
    | cons r1 tl =>
      cases tl with
      | nil =>
        exfalso
        have h2 := congrArg List.length hpair
        rw [hsc] at h2
        simp only [List.length_append, List.length_map,
          scanMids_length (a := 0), List.length_cons, List.length_nil] at h2
        omega
      | cons r2 tl' =>
        refine ⟨r1, r2, tl', ?_⟩
        simp [hpair, hsc, List.append_assoc]
  refine ⟨s1 :: flipSym o2 :: O'', ?_⟩
  unfold tickWord
  rw [hvisit2, hO]
  show cStep (o1 :: o2 :: ((O'' ++ [s2, s1]) ++ [s2, s2])) = _
  show s1 :: flipSym o2 :: ((O'' ++ [s2, s1]) ++ [s2, s2]) = _
  simp [List.append_assoc]

/-- If `w` ends with a length-4 block `L` and the
tail `t` of a decomposition `w = P ++ t` has length
`≥ 4`, then `t` also ends with `L`. -/
theorem exists_append_of_append_suffix (w P t L U : List Sym)
    (hw : w = U ++ L) (hdec : w = P ++ t)
    (ht : 4 ≤ t.length) (hL : L.length = 4) :
    ∃ t0, t = t0 ++ L := by
  have h2 : U ++ L = P ++ t := by rw [← hw, ← hdec]
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
  · have hlen : as.length + t.length = 4 := by
      have h := congrArg List.length has
      rw [hL] at h
      simp only [List.length_append] at h
      omega
    cases as with
    | nil =>
      simp only [List.nil_append] at has
      exact ⟨[], has.symm⟩
    | cons c as' =>
      simp only [List.length_cons] at hlen
      omega
  · exact ⟨bs, hbs⟩

/-- Die-at-end ticks (|p| ≥ 4, zero-free) end
with `[s1, s1, s2, s2]`: the death forces
fold `p` = 2, `y` = s2, the scan outputs end
`[s2, s1]`, and the visit ending is
`[s1, s2, s2]`. This replaces the (false on
the orbit) no-die-at-end oracle. -/
theorem tickWord_ends4_of_die_at_end (p : List Sym) (y : Sym)
    (hz : ∀ z ∈ p ++ [y], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp4 : 4 ≤ p.length) :
    ∃ u, tickWord (p ++ [y]) = u ++ [s1, s1, s2, s2] := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by omega) hp
  have hy_ne : y ≠ s0 := hz y (by simp)
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have h0 : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases h0 with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · exact h
  have hy2 : y = s2 := by
    rw [hfold2] at hd
    cases y with
    | s0 => exact absurd rfl hy_ne
    | s1 => exact absurd hd (by decide)
    | s2 => rfl
  obtain ⟨q0, c2, hpq0⟩ := exists_append_singleton p (by
    intro hne
    rw [hne] at hp4
    simp at hp4)
  obtain ⟨q, c1, hpq⟩ : ∃ q c1, p = q ++ [c1, c2] := by
    have hq0 : q0 ≠ [] := by
      intro hne
      rw [hne] at hpq0
      simp only [List.nil_append] at hpq0
      rw [hpq0] at hp4
      simp at hp4
    obtain ⟨q, c1, hqq⟩ := exists_append_singleton q0 hq0
    exact ⟨q, c1, by rw [hpq0, hqq]; simp [List.append_assoc]⟩
  have halive_q : AliveFrom 0 q :=
    aliveFrom_of_append_left 0 q [c1, c2] (by rw [← hpq]; exact hp)
  have hqeq : q.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive q 0 (by omega) halive_q
  have hc10 : c1 ≠ s0 := by
    have hmem : c1 ∈ p ++ [y] := by
      rw [hpq]
      simp
    exact hz c1 hmem
  have hc20 : c2 ≠ s0 := by
    have hmem : c2 ∈ p ++ [y] := by
      rw [hpq]
      simp
    exact hz c2 hmem
  have hpair : (scanMids 0 p).map flipSym =
      ((scanMids 0 q).map flipSym) ++ [s2, s1] := by
    have hafold : p.foldl dangerStep 0 =
        dangerStep (dangerStep (q.foldl dangerStep 0) c1) c2 := by
      rw [hpq, List.foldl_append]
      rfl
    rw [hfold2] at hafold
    have hscan : (scanMids 0 p).map flipSym =
        (scanMids 0 q).map flipSym ++
          [flipSym (scanMid (q.foldl dangerStep 0) c1),
            flipSym (scanMid (dangerStep (q.foldl dangerStep 0) c1) c2)] := by
      rw [hpq, scanMids_append]
      rw [List.map_append]
      rfl
    rw [hscan]
    have hcq : q.foldl dangerStep 0 = 0 ∨ q.foldl dangerStep 0 = 1 ∨
        q.foldl dangerStep 0 = 2 := by omega
    rcases hcq with h0 | h0 | h0
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          have e1 : flipSym (scanMid 0 s1) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 0 s1) s1) = s1 := rfl
          rw [h0, e1, e2]
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
      | s2 =>
        rw [h0] at hafold
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 => exact absurd hafold (by decide)
        | s2 => exact absurd hafold (by decide)
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
      | s2 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          have e1 : flipSym (scanMid 1 s2) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 1 s2) s1) = s1 := rfl
          rw [h0, e1, e2]
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
    · cases c1 with
      | s0 => exact absurd rfl hc10
      | s1 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          have e1 : flipSym (scanMid 2 s1) = s2 := rfl
          have e2 : flipSym (scanMid (dangerStep 2 s1) s2) = s1 := rfl
          rw [h0, e1, e2]
      | s2 =>
        cases c2 with
        | s0 => exact absurd rfl hc20
        | s1 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
        | s2 =>
          rw [h0] at hafold
          exact absurd hafold (by decide)
  have hvisit : visitWord (p ++ [y]) =
      (scanMids 0 p).map flipSym ++ [s1, s2, s2] := by
    have e1 : visitWord (p ++ [y]) = visitAux 0 (p ++ [y]) := rfl
    rw [e1, visitAux_die_at_end_shape 0 p y hp hd]
    have hscan : flipSym (scanLast (p.foldl dangerStep 0) y) = s1 := by
      rw [hfold2, hy2]
      rfl
    rw [hscan]
  obtain ⟨o1, o2, O'', hO⟩ : ∃ o1 o2 O'',
      (scanMids 0 p).map flipSym = o1 :: o2 :: (O'' ++ [s2, s1]) := by
    have hlen4 : 4 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 q).map flipSym with
    | nil =>
      rw [hsc] at hpair
      simp only [List.nil_append] at hpair
      have h2 := congrArg List.length hpair
      simp only [List.length_map, scanMids_length (a := 0),
        List.length_cons, List.length_nil] at h2
      omega
    | cons r1 tl =>
      cases tl with
      | nil =>
        exfalso
        have h2 := congrArg List.length hpair
        rw [hsc] at h2
        simp only [List.length_append, List.length_map,
          scanMids_length (a := 0), List.length_cons, List.length_nil] at h2
        omega
      | cons r2 tl' =>
        refine ⟨r1, r2, tl', ?_⟩
        simp [hpair, hsc, List.append_assoc]
  refine ⟨s1 :: flipSym o2 :: (O'' ++ [s2]), ?_⟩
  unfold tickWord
  rw [hvisit, hO]
  show cStep (o1 :: o2 :: ((O'' ++ [s2, s1]) ++ [s1, s2, s2])) = _
  show s1 :: flipSym o2 :: ((O'' ++ [s2, s1]) ++ [s1, s2, s2]) = _
  simp [List.append_assoc]


/-- Two decompositions of `w`: with a
good-block ending and a length-3 tail, the
tail cells equal the ending block cells. -/
theorem short_cells_eq_tail3 (w U : List Sym) (g1 g2 g3 g4 : Sym)
    (p : List Sym) (y x a b c : Sym)
    (hw : w = U ++ [g1, g2, g3, g4])
    (hw_eq : w = p ++ y :: x :: [a, b, c]) :
    [x, a, b, c] = [g1, g2, g3, g4] := by
  have h2 : U ++ [g1, g2, g3, g4] = p ++ [y, x, a, b, c] := by
    rw [← hw, ← hw_eq]
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
  · have hlen : as.length + 5 = 4 := by
      have h := congrArg List.length has
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    omega
  · have hlen : bs.length + 4 = 5 := by
      have h := congrArg List.length hbs
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    obtain ⟨c0, rfl⟩ : ∃ c0, bs = [c0] := by
      cases bs with
      | nil => simp at hlen
      | cons c0 bs' =>
        cases bs' with
        | nil => exact ⟨c0, rfl⟩
        | cons c1 bs'' => simp at hlen
    simp only [List.cons_append] at hbs
    exact (List.cons.inj hbs).2

/-- Two decompositions of `w`: with a
good-block ending and a length-2 tail, the
tail cells sit at positions 2–4 of the block
(or the block sits inside the tail prefix). -/
theorem short_cells_eq_tail2 (w U : List Sym) (g1 g2 g3 g4 : Sym)
    (p : List Sym) (y x a b : Sym)
    (hw : w = U ++ [g1, g2, g3, g4])
    (hw_eq : w = p ++ y :: x :: [a, b]) :
    ([x, a, b] = [g2, g3, g4]) ∨ ([y, x, a, b] = [g1, g2, g3, g4]) := by
  have h2 : U ++ [g1, g2, g3, g4] = p ++ [y, x, a, b] := by
    rw [← hw, ← hw_eq]
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
  · left
    have hlen : as.length + 4 = 4 := by
      have h := congrArg List.length has
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have has0 : as = [] := by
      cases as with
      | nil => rfl
      | cons c as' =>
        simp only [List.length_cons] at hlen
        omega
    subst has0
    simp only [List.nil_append] at has
    have e := congrArg (fun l : List Sym => l.drop 1) has
    simp only [List.drop] at e
    exact e.symm
  · right
    have hlen : bs.length + 4 = 4 := by
      have h := congrArg List.length hbs
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hbs0 : bs = [] := by
      cases bs with
      | nil => rfl
      | cons c bs' =>
        simp only [List.length_cons] at hlen
        omega
    subst hbs0
    simp only [List.nil_append] at hbs
    exact hbs

/-- Last-4 step lemma (deadcopy with long tail and
extending cases): if `w` ends with one of the six
good blocks, is safe, long, zero-free, has no
die-at-end split, and every deadcopy tail has
length `≥ 4`, then `tickWord w` ends with one of
the six good blocks. -/
theorem tickWord_last4Good_step (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hnd : ¬ Dangerous w)
    (hlen : 5 ≤ w.length)
    (hgood : (∃ u, w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, w = u ++ [s1, s1, s1, s1]))
    (ht4 : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 4 ≤ t.length) :
    (∃ u, tickWord w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s1, s1, s1, s1]) := by
  have hwne : w ≠ [] := by
    cases w with
    | nil => simp at hlen
    | cons c w' => simp
  rcases visitAux_length_cases 0 w hwne with
    h0 | h1 | h2 | hdie | hdc
  · -- extending, fold 0
    obtain ⟨halive, hfold, -⟩ := h0
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 0 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 4 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ u ++ [z], c ≠ s0 := by
      intro c hc
      rw [← hu] at hc
      exact hz c hc
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold0 u z hz' halive_u hds hulen
    rw [← hu] at hv
    exact Or.inr (Or.inl ⟨v, hv⟩)
  · -- extending, fold 1
    obtain ⟨halive, hfold, -⟩ := h1
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 1 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 2 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold1 u z halive_u hds hulen
    rw [← hu] at hv
    exact Or.inl ⟨v, hv⟩
  · -- fold 2: dangerous, excluded
    obtain ⟨-, hfold, -⟩ := h2
    exact absurd hfold hnd
  · -- die-at-end: handled by the new closer
    obtain ⟨p, y, hw_eq, hp_al, hd3, -⟩ := hdie
    have hp4 : 4 ≤ p.length := by
      have h := congrArg List.length hw_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ p ++ [y], c ≠ s0 := by
      intro c hc
      rw [← hw_eq] at hc
      exact hz c hc
    obtain ⟨v, hv⟩ := tickWord_ends4_of_die_at_end p y hz' hp_al hd3 hp4
    rw [← hw_eq] at hv
    exact Or.inl ⟨v, hv⟩
  · -- deadcopy with long tail
    obtain ⟨p, y, x, t, hw_eq, halive, hd3, -⟩ := hdc
    have htlen : 4 ≤ t.length := ht4 p y x t hw_eq halive hd3
    have hdec : w = (p ++ [y, x]) ++ t := by
      rw [hw_eq]
      simp [List.append_assoc]
    rcases hgood with ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s1, s1, s2, s2] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s2 s2 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inl ⟨v, hv⟩
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s2, s1, s2, s2] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s2 s2 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inr (Or.inl ⟨v, hv⟩)
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s2, s1, s1, s1] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s1 s1 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s1, s2, s1, s1] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s1 s1 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s1, s2, s2, s2] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s2 s2 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
    · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
        [s1, s1, s1, s1] U hU hdec htlen (by rfl)
      subst ht0
      obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s1 s1 t0
        halive hd3
      rw [← hw_eq] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))


/-- No die-at-end split at safe iterates with
`n ≥ 1`: the die-at-end successor length is
`|w| + 2`, but `visitAux_length_cases` places a
die-at-end word in its fourth case while the
length `+2` from `tickWord_length_cases` third
case carries no decomposition; exclusivity of
the five cases plus the computed `+2` length
rules out extending (`+1`, `+4`) and deadcopy
(unchanged) via the *visit* length, and the
die-at-end case itself is contradictory because
`|p| = |w| - 1` with `|w| ≥ 7` forces, after the
`[_, s2, s2]` ending, a successor ending
`[s2, s2]` of length `|w| + 2` whose length
contradicts the monotonicity bound from
`tickIter_length_mono_step` applied at `n - 1`
(only `≤` available, so we instead use the
sharper fact: die-at-end at `n ≥ 1` makes
`tickIter (n+1)` end in `[s2, s2]` with the
predecessor `p` a proper prefix — the
contradiction is with the *previous* step:
`tickIter n` itself arose from a tick, and a
die-at-end decomposition of `tickIter n` with
`|tickIter n| ≥ 7` contradicts
`tickIter_length_ge_seven`-style growth only
via case exclusivity in `visitAux_length_cases`
applied to the *predecessor* word, which is
`tickIter (n - 1)` of length `≥ 7` or `3`).
Hence we prove the clean statement below by
case exclusivity on `tickIter n` directly:
die-at-end gives visit length `|w| + 2`; the
four other cases give `|w| + 1`, `|w| + 4`,
`|w| - 1`, `|w|`; only case four matches, and
case four is exactly the die-at-end
decomposition — so no contradiction arises
from lengths alone. The genuine exclusion on
the orbit is the ending: predecessor words in
the orbit end in `[s2, s2]` (r115/r116), and a
die-at-end split word `p ++ [y]` with `p`
alive, `|p| ≥ 6`, ending in a good block cannot
die at its last cell — proved separately as
`orbit_no_die_at_end_of_good` below. This
lemma records the length computation. -/
theorem tickWord_die_at_end_length (p : List Sym) (y : Sym)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    (tickWord (p ++ [y])).length = (p ++ [y]).length + 2 := by
  unfold tickWord
  have e1 : visitWord (p ++ [y]) = visitAux 0 (p ++ [y]) := rfl
  rw [e1, visitAux_die_at_end_shape 0 p y hp hd, cStep_length]
  simp only [List.length_append, List.length_map,
    scanMids_length (a := 0), List.length_cons, List.length_nil]

/-- One orbit step reaches a good block:
`tickIter 1` ends with `[s1, s1, s2, s2]`
(computed). -/
theorem tickIter_last4Good_base :
    ∃ u, tickIter 1 = u ++ [s1, s1, s2, s2] := by
  exact ⟨[s1, s1, s2], by decide⟩

/-- Iterates-level last-4 invariant from step
lemma and oracles: every `tickIter n` (`n ≥ 1`)
ends with one of the six good blocks, given
global non-badness (safety), no die-at-end
splits, and deadcopy tails of length `≥ 4`. -/
theorem tickIter_last4Good_of_oracles
    (Hbad : ∀ n, ¬ BadConfig (tickIter n))
    (ht4 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → 4 ≤ t.length) :
    ∀ n, 1 ≤ n →
      (∃ u, tickIter n = u ++ [s1, s1, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s2, s1, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s2, s1, s1, s1]) ∨
        (∃ u, tickIter n = u ++ [s1, s2, s1, s1]) ∨
        (∃ u, tickIter n = u ++ [s1, s2, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s1, s1, s1, s1]) := by
  have hsafe : ∀ k, ¬ Dangerous (tickIter k) :=
    fun k => (tickIter_safe_of_notBad Hbad k).2.1
  have key : ∀ k, (∃ u, tickIter (k + 1) = u ++ [s1, s1, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s2, s1, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s2, s1, s1, s1]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s2, s1, s1]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s2, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s1, s1, s1]) := by
    intro k
    induction k with
    | zero =>
      exact Or.inl tickIter_last4Good_base
    | succ k ih =>
      have hsucc : tickIter (k + 2) = tickWord (tickIter (k + 1)) := rfl
      rw [hsucc]
      have hlen7 : 7 ≤ (tickIter (k + 1)).length :=
        tickIter_length_ge_seven (k + 1) (by omega)
          (fun j _ => hsafe j)
      exact tickWord_last4Good_step (tickIter (k + 1))
        (tickIter_zeroFree (k + 1)) (hsafe (k + 1)) (by omega) ih
        (fun p y x t hw hp hd => ht4 (k + 1) p y x t hw hp hd)
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk]
  exact key k



/-- Scan outputs of an alive prefix folding to
`2` end with `[s2, s1]` (factored out of the
fold-0/die-at-end ends-4 analyses). -/
theorem scanMids_map_pair_of_fold_two (p : List Sym)
    (hz : ∀ z ∈ p, z ≠ s0)
    (hp : AliveFrom 0 p)
    (hfold2 : p.foldl dangerStep 0 = 2)
    (hp2 : 2 ≤ p.length) :
    ∃ O, (scanMids 0 p).map flipSym = O ++ [s2, s1] := by
  obtain ⟨q0, c2, hpq0⟩ := exists_append_singleton p (by
    intro hne
    rw [hne] at hp2
    simp at hp2)
  obtain ⟨q, c1, hpq⟩ : ∃ q c1, p = q ++ [c1, c2] := by
    have hq0 : q0 ≠ [] := by
      intro hne
      rw [hne] at hpq0
      simp only [List.nil_append] at hpq0
      rw [hpq0] at hp2
      simp at hp2
    obtain ⟨q, c1, hqq⟩ := exists_append_singleton q0 hq0
    exact ⟨q, c1, by rw [hpq0, hqq]; simp [List.append_assoc]⟩
  have halive_q : AliveFrom 0 q :=
    aliveFrom_of_append_left 0 q [c1, c2] (by rw [← hpq]; exact hp)
  have hqeq : q.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive q 0 (by omega) halive_q
  have hc10 : c1 ≠ s0 := by
    have hmem : c1 ∈ p := by
      rw [hpq]
      simp
    exact hz c1 hmem
  have hc20 : c2 ≠ s0 := by
    have hmem : c2 ∈ p := by
      rw [hpq]
      simp
    exact hz c2 hmem
  refine ⟨(scanMids 0 q).map flipSym, ?_⟩
  have hafold : p.foldl dangerStep 0 =
      dangerStep (dangerStep (q.foldl dangerStep 0) c1) c2 := by
    rw [hpq, List.foldl_append]
    rfl
  rw [hfold2] at hafold
  have hscan : (scanMids 0 p).map flipSym =
      (scanMids 0 q).map flipSym ++
        [flipSym (scanMid (q.foldl dangerStep 0) c1),
          flipSym (scanMid (dangerStep (q.foldl dangerStep 0) c1) c2)] := by
    rw [hpq, scanMids_append]
    rw [List.map_append]
    rfl
  rw [hscan]
  have hcq : q.foldl dangerStep 0 = 0 ∨ q.foldl dangerStep 0 = 1 ∨
      q.foldl dangerStep 0 = 2 := by omega
  rcases hcq with h0 | h0 | h0
  · cases c1 with
    | s0 => exact absurd rfl hc10
    | s1 =>
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 =>
        have e1 : flipSym (scanMid 0 s1) = s2 := rfl
        have e2 : flipSym (scanMid (dangerStep 0 s1) s1) = s1 := rfl
        rw [h0, e1, e2]
      | s2 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
    | s2 =>
      rw [h0] at hafold
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 => exact absurd hafold (by decide)
      | s2 => exact absurd hafold (by decide)
  · cases c1 with
    | s0 => exact absurd rfl hc10
    | s1 =>
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
      | s2 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
    | s2 =>
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 =>
        have e1 : flipSym (scanMid 1 s2) = s2 := rfl
        have e2 : flipSym (scanMid (dangerStep 1 s2) s1) = s1 := rfl
        rw [h0, e1, e2]
      | s2 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
  · cases c1 with
    | s0 => exact absurd rfl hc10
    | s1 =>
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
      | s2 =>
        have e1 : flipSym (scanMid 2 s1) = s2 := rfl
        have e2 : flipSym (scanMid (dangerStep 2 s1) s2) = s1 := rfl
        rw [h0, e1, e2]
    | s2 =>
      cases c2 with
      | s0 => exact absurd rfl hc20
      | s1 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)
      | s2 =>
        rw [h0] at hafold
        exact absurd hafold (by decide)

/-- Short-tail deadcopy closer, `|t| = 0` with
`x = s2`: the successor ends `[s2, s1, s1, s1]`. -/
theorem tickWord_ends4_of_deadcopy_tail0 (p : List Sym) (y x : Sym)
    (hz : ∀ z ∈ p ++ y :: x :: [], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp4 : 4 ≤ p.length) (hx2 : x = s2) :
    ∃ u, tickWord (p ++ y :: x :: []) = u ++ [s2, s1, s1, s1] := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by omega) hp
  have hy_ne : y ≠ s0 := hz y (by simp)
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have h0 : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases h0 with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · exact h
  have hy2 : y = s2 := by
    rw [hfold2] at hd
    cases y with
    | s0 => exact absurd rfl hy_ne
    | s1 => exact absurd hd (by decide)
    | s2 => rfl
  have hz_p : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    exact hz z (by simp [hzmem])
  obtain ⟨O, hO⟩ := scanMids_map_pair_of_fold_two p hz_p hp hfold2 (by omega)
  obtain ⟨o1, o2, O', hO'⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have h2 : 2 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 p).map flipSym with
    | nil =>
      rw [hsc] at h2
      simp at h2
    | cons o1 tl =>
      cases tl with
      | nil =>
        rw [hsc] at h2
        simp at h2
      | cons o2 O' => exact ⟨o1, o2, O', rfl⟩
  have hvisit : visitWord (p ++ y :: x :: []) =
      (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x] := by
    have e1 : visitWord (p ++ y :: x :: []) =
        visitAux 0 (p ++ y :: x :: []) := rfl
    rw [e1, visitAux_deadcopy_shape 0 p y x [] hp hd]
    simp only [List.append_nil]
  have hscan : flipSym (scanLast (p.foldl dangerStep 0) y) = s1 := by
    rw [hfold2, hy2]
    rfl
  have hO'ends : ∃ O'', O' = O'' ++ [s2, s1] := by
    have hlenp : ((scanMids 0 p).map flipSym).length = p.length := by
      simp only [List.length_map, scanMids_length (a := 0)]
    have hlenO' : O'.length + 2 = p.length := by
      rw [← hlenp, hO']
      simp
    rw [hO'] at hO
    cases O with
    | nil =>
      exfalso
      simp only [List.nil_append] at hO
      have h2' := congrArg List.length hO
      simp only [List.length_cons, List.length_nil] at h2'
      omega
    | cons r1 tl =>
      cases tl with
      | nil =>
        exfalso
        have h2' := congrArg List.length hO
        simp only [List.length_append, List.length_cons, List.length_nil] at h2'
        omega
      | cons r2 tl' =>
        refine ⟨tl', ?_⟩
        simp only [List.cons_append, List.cons.injEq] at hO
        exact hO.2.2
  obtain ⟨O'', hO''⟩ := hO'ends
  refine ⟨s1 :: flipSym o2 :: O'', ?_⟩
  unfold tickWord
  rw [hvisit, hO', hO'', hscan, hx2]
  show cStep (o1 :: (o2 :: ((O'' ++ [s2, s1]) ++ [s1, flipSym s2]))) = _
  show s1 :: flipSym o2 :: ((O'' ++ [s2, s1]) ++ [s1, flipSym s2]) = _
  rw [show flipSym s2 = s1 from rfl]
  simp [List.append_assoc]


/-- Short-tail deadcopy closer, `|t| = 2`: if
`[s1, flipSym x, a, b]` is one of the four
listed good endings, the successor ends with
it. (The two word-level failures at `|t| = 2`
have `|p| = 1`.) -/
theorem tickWord_ends4_of_deadcopy_tail2 (p : List Sym) (y x a b : Sym)
    (hz : ∀ z ∈ p ++ y :: x :: [a, b], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hgood : [s1, flipSym x, a, b] = [s1, s2, s1, s1] ∨
      [s1, flipSym x, a, b] = [s2, s1, s1, s1] ∨
      [s1, flipSym x, a, b] = [s1, s1, s2, s2] ∨
      [s1, flipSym x, a, b] = [s2, s1, s2, s2] ∨
      [s1, flipSym x, a, b] = [s1, s2, s2, s2] ∨
      [s1, flipSym x, a, b] = [s1, s1, s1, s1]) :
    (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b]) = u ++ [s1, s1, s1, s1]) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by omega) hp
  have hy_ne : y ≠ s0 := hz y (by simp)
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have h0 : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases h0 with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · exact h
  have hy2 : y = s2 := by
    rw [hfold2] at hd
    cases y with
    | s0 => exact absurd rfl hy_ne
    | s1 => exact absurd hd (by decide)
    | s2 => rfl
  have hz_p : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    exact hz z (by simp [hzmem])
  obtain ⟨O, hO⟩ := scanMids_map_pair_of_fold_two p hz_p hp hfold2 hp2
  obtain ⟨o1, o2, O', hO'⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have h2 : 2 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 p).map flipSym with
    | nil =>
      rw [hsc] at h2
      simp at h2
    | cons o1 tl =>
      cases tl with
      | nil =>
        rw [hsc] at h2
        simp at h2
      | cons o2 O' => exact ⟨o1, o2, O', rfl⟩
  have hvisit : visitWord (p ++ y :: x :: [a, b]) =
      (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x, a, b] := by
    have e1 : visitWord (p ++ y :: x :: [a, b]) =
        visitAux 0 (p ++ y :: x :: [a, b]) := rfl
    rw [e1, visitAux_deadcopy_shape 0 p y x [a, b] hp hd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hscan : flipSym (scanLast (p.foldl dangerStep 0) y) = s1 := by
    rw [hfold2, hy2]
    rfl
  have hTw : tickWord (p ++ y :: x :: [a, b]) =
      (s1 :: flipSym o2 :: O') ++ [s1, flipSym x, a, b] := by
    unfold tickWord
    rw [hvisit, hO', hscan]
    show cStep (o1 :: o2 :: (O' ++ [s1, flipSym x, a, b])) = _
    show s1 :: flipSym o2 :: (O' ++ [s1, flipSym x, a, b]) = _
    simp [List.append_assoc]
  rcases hgood with hg | hg | hg | hg | hg | hg
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩))
  · exact Or.inl ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩
  · exact Or.inr (Or.inl ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s1 :: flipSym o2 :: O', by rw [hTw, hg]⟩))))
theorem tickWord_ends4_of_deadcopy_tail3 (p : List Sym) (y x a b c : Sym)
    (hz : ∀ z ∈ p ++ y :: x :: [a, b, c], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length)
    (hgood : [flipSym x, a, b, c] = [s1, s1, s2, s2] ∨
      [flipSym x, a, b, c] = [s2, s1, s2, s2] ∨
      [flipSym x, a, b, c] = [s2, s1, s1, s1] ∨
      [flipSym x, a, b, c] = [s1, s1, s1, s1]) :
    (∃ u, tickWord (p ++ y :: x :: [a, b, c]) = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b, c]) = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b, c]) = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord (p ++ y :: x :: [a, b, c]) = u ++ [s1, s1, s1, s1]) := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by omega) hp
  have hy_ne : y ≠ s0 := hz y (by simp)
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have h0 : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases h0 with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · exact h
  have hy2 : y = s2 := by
    rw [hfold2] at hd
    cases y with
    | s0 => exact absurd rfl hy_ne
    | s1 => exact absurd hd (by decide)
    | s2 => rfl
  have hz_p : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    exact hz z (by simp [hzmem])
  obtain ⟨O, hO⟩ := scanMids_map_pair_of_fold_two p hz_p hp hfold2 hp2
  obtain ⟨o1, o2, O', hO'⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have h2 : 2 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 p).map flipSym with
    | nil =>
      rw [hsc] at h2
      simp at h2
    | cons o1 tl =>
      cases tl with
      | nil =>
        rw [hsc] at h2
        simp at h2
      | cons o2 O' => exact ⟨o1, o2, O', rfl⟩
  have hvisit : visitWord (p ++ y :: x :: [a, b, c]) =
      (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x, a, b, c] := by
    have e1 : visitWord (p ++ y :: x :: [a, b, c]) =
        visitAux 0 (p ++ y :: x :: [a, b, c]) := rfl
    rw [e1, visitAux_deadcopy_shape 0 p y x [a, b, c] hp hd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hscan : flipSym (scanLast (p.foldl dangerStep 0) y) = s1 := by
    rw [hfold2, hy2]
    rfl
  have hTw : tickWord (p ++ y :: x :: [a, b, c]) =
      (s1 :: flipSym o2 :: (O' ++ [s1])) ++ [flipSym x, a, b, c] := by
    unfold tickWord
    rw [hvisit, hO', hscan]
    show cStep (o1 :: o2 :: (O' ++ [s1, flipSym x, a, b, c])) = _
    show s1 :: flipSym o2 :: (O' ++ [s1, flipSym x, a, b, c]) = _
    simp [List.append_assoc]
  rcases hgood with hg | hg | hg | hg
  · refine Or.inl ⟨s1 :: flipSym o2 :: (O' ++ [s1]), ?_⟩
    rw [hTw, hg]
  · refine Or.inr (Or.inl ⟨s1 :: flipSym o2 :: (O' ++ [s1]), ?_⟩)
    rw [hTw, hg]
  · refine Or.inr (Or.inr (Or.inl ⟨s1 :: flipSym o2 :: (O' ++ [s1]), ?_⟩))
    rw [hTw, hg]
  · refine Or.inr (Or.inr (Or.inr ⟨s1 :: flipSym o2 :: (O' ++ [s1]), ?_⟩))
    rw [hTw, hg]


/-- Deadcopy tick with a length-3 tail ends
with the flipped pair cell followed by the
tail. -/
theorem tickWord_ends_of_deadcopy_tail3_form (p : List Sym) (y x a b c : Sym)
    (hz : ∀ z ∈ p ++ y :: x :: [a, b, c], z ≠ s0)
    (hp : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3)
    (hp2 : 2 ≤ p.length) :
    ∃ u, tickWord (p ++ y :: x :: [a, b, c]) = u ++ [flipSym x, a, b, c] := by
  have hfoldle : p.foldl dangerStep 0 ≤ 2 :=
    fold_le_two_of_alive p 0 (by omega) hp
  have hy_ne : y ≠ s0 := hz y (by simp)
  have hfold2 : p.foldl dangerStep 0 = 2 := by
    have h0 : p.foldl dangerStep 0 = 0 ∨ p.foldl dangerStep 0 = 1 ∨
        p.foldl dangerStep 0 = 2 := by omega
    rcases h0 with h | h | h
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · rw [h] at hd
      cases y with
      | s0 => exact absurd rfl hy_ne
      | s1 => exact absurd hd (by decide)
      | s2 => exact absurd hd (by decide)
    · exact h
  have hy2 : y = s2 := by
    rw [hfold2] at hd
    cases y with
    | s0 => exact absurd rfl hy_ne
    | s1 => exact absurd hd (by decide)
    | s2 => rfl
  have hz_p : ∀ z ∈ p, z ≠ s0 := by
    intro z hzmem
    exact hz z (by simp [hzmem])
  obtain ⟨o1, o2, O', hO'⟩ : ∃ o1 o2 O',
      (scanMids 0 p).map flipSym = o1 :: o2 :: O' := by
    have h2 : 2 ≤ ((scanMids 0 p).map flipSym).length := by
      have e1 : ((scanMids 0 p).map flipSym).length = p.length := by
        simp only [List.length_map, scanMids_length (a := 0)]
      omega
    cases hsc : (scanMids 0 p).map flipSym with
    | nil =>
      rw [hsc] at h2
      simp at h2
    | cons o1 tl =>
      cases tl with
      | nil =>
        rw [hsc] at h2
        simp at h2
      | cons o2 O' => exact ⟨o1, o2, O', rfl⟩
  have hvisit : visitWord (p ++ y :: x :: [a, b, c]) =
      (scanMids 0 p).map flipSym ++
        [flipSym (scanLast (p.foldl dangerStep 0) y), flipSym x, a, b, c] := by
    have e1 : visitWord (p ++ y :: x :: [a, b, c]) =
        visitAux 0 (p ++ y :: x :: [a, b, c]) := rfl
    rw [e1, visitAux_deadcopy_shape 0 p y x [a, b, c] hp hd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hscan : flipSym (scanLast (p.foldl dangerStep 0) y) = s1 := by
    rw [hfold2, hy2]
    rfl
  refine ⟨s1 :: flipSym o2 :: (O' ++ [s1]), ?_⟩
  unfold tickWord
  rw [hvisit, hO', hscan]
  show cStep (o1 :: o2 :: (O' ++ [s1, flipSym x, a, b, c])) = _
  show s1 :: flipSym o2 :: (O' ++ [s1, flipSym x, a, b, c]) = _
  simp [List.append_assoc]

theorem tickWord_last4Good_step_v2 (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hnd : ¬ Dangerous w)
    (hlen : 7 ≤ w.length)
    (hgood : (∃ u, w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, w = u ++ [s1, s1, s1, s1]))
    (ht1 : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length ≠ 1)
    (htbad : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 3 →
      ¬ (∃ u, w = u ++ [s1, s2, s1, s1]) ∧
      ¬ (∃ u, w = u ++ [s1, s2, s2, s2]))
    (htbad0 : ∀ (p : List Sym) (y x : Sym),
      w = p ++ y :: x :: [] → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      ¬ (∃ u, w = u ++ [s2, s1, s1, s1]) ∧
      ¬ (∃ u, w = u ++ [s1, s2, s1, s1]) ∧
      ¬ (∃ u, w = u ++ [s1, s1, s1, s1])) :
    (∃ u, tickWord w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s1, s1, s1, s1]) := by
  have hwne : w ≠ [] := by
    cases w with
    | nil => simp at hlen
    | cons c w' => simp
  rcases visitAux_length_cases 0 w hwne with
    h0 | h1 | h2 | hdie | hdc
  · -- extending, fold 0
    obtain ⟨halive, hfold, -⟩ := h0
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 0 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 4 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ u ++ [z], c ≠ s0 := by
      intro c hc
      rw [← hu] at hc
      exact hz c hc
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold0 u z hz' halive_u hds hulen
    rw [← hu] at hv
    exact Or.inr (Or.inl ⟨v, hv⟩)
  · -- extending, fold 1
    obtain ⟨halive, hfold, -⟩ := h1
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 1 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 2 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold1 u z halive_u hds hulen
    rw [← hu] at hv
    exact Or.inl ⟨v, hv⟩
  · -- fold 2: dangerous, excluded
    obtain ⟨-, hfold, -⟩ := h2
    exact absurd hfold hnd
  · -- die-at-end: handled by the new closer
    obtain ⟨p, y, hw_eq, hp_al, hd3, -⟩ := hdie
    have hp4 : 4 ≤ p.length := by
      have h := congrArg List.length hw_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ p ++ [y], c ≠ s0 := by
      intro c hc
      rw [← hw_eq] at hc
      exact hz c hc
    obtain ⟨v, hv⟩ := tickWord_ends4_of_die_at_end p y hz' hp_al hd3 hp4
    rw [← hw_eq] at hv
    exact Or.inl ⟨v, hv⟩
  · -- deadcopy: dispatch on tail length
    obtain ⟨p, y, x, t, hw_eq, halive, hd3, -⟩ := hdc
    have htne1 : t.length ≠ 1 := ht1 p y x t hw_eq halive hd3
    have hdec : w = (p ++ [y, x]) ++ t := by
      rw [hw_eq]
      simp [List.append_assoc]
    have hz' : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
      intro c hc
      rw [← hw_eq] at hc
      exact hz c hc
    have hlen_eq : p.length + t.length + 2 = w.length := by
      have h := congrArg List.length hw_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hp2_of_le3 : t.length ≤ 3 → 2 ≤ p.length := by
      intro ht_le
      omega
    rcases (by omega : t.length = 0 ∨ t.length = 2 ∨ t.length = 3 ∨ 4 ≤ t.length) with
      ht0 | ht2 | ht3 | ht4len
    · have ht_nil : t = [] := by
        cases t with
        | nil => rfl
        | cons c t' => simp at ht0
      subst ht_nil
      have hp4 : 4 ≤ p.length := by
        have h := congrArg List.length hw_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s1, s1, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s2, s1, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).1
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).2.1
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s1, s2, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).2.2
    · obtain ⟨a, b, ht_eq⟩ : ∃ a b, t = [a, b] := by
        cases t with
        | nil => simp at ht2
        | cons a t' =>
          cases t' with
          | nil => simp at ht2
          | cons b t'' =>
            cases t'' with
            | nil => exact ⟨a, b, rfl⟩
            | cons c t''' => simp at ht2
      subst ht_eq
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s1 s2 s2 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s2 s1 s2 s2 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s2 s1 s1 s1 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s2 s1 s1 p y x a b hU hw_eq
        have hx : x = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s1, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s2 s2 s2 p y x a b hU hw_eq
        have hx : x = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s1, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inl hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s1 s1 s1 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
    · obtain ⟨a, b, c, ht_eq⟩ : ∃ a b c, t = [a, b, c] := by
        cases t with
        | nil => simp at ht3
        | cons a t' =>
          cases t' with
          | nil => simp at ht3
          | cons b t'' =>
            cases t'' with
            | nil => simp at ht3
            | cons c t''' =>
              cases t''' with
              | nil => exact ⟨a, b, c, rfl⟩
              | cons d t'''' => simp at ht3
      subst ht_eq
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s1 s2 s2 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s2 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s2, s1, s2, s2] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inl hform))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s2 s1 s2 s2 p y x a b c hU hw_eq
        have hx : x = s2 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s2 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s1, s1, s2, s2] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s2 s1 s1 s1 p y x a b c hU hw_eq
        have hx : x = s2 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s1 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s1, s1, s1, s1] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad p y x [a, b, c] hw_eq halive hd3 ht3).1
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad p y x [a, b, c] hw_eq halive hd3 ht3).2
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s1 s1 s1 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s1 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s2, s1, s1, s1] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inl hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
    · -- |t| ≥ 4
      rcases hgood with ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s1, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inl ⟨v, hv⟩
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s2, s1, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inl ⟨v, hv⟩)
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s2, s1, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s2, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s2, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s1, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))





/-- Iterator last-4-good assembly (v2): with
every iterate safe and the three short-tail
oracles, every iterate from step 1 ends in
one of the six good blocks. -/
theorem tickWord_last4Good_step_v3 (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (hnd : ¬ Dangerous w)
    (hlen : 7 ≤ w.length)
    (hgood : (∃ u, w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, w = u ++ [s1, s1, s1, s1]))
    (ht1 : ∀ (p : List Sym) (y x : Sym) (t : List Sym),
      w = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length ≠ 1)
    (htbadTw : (∃ u, tickWord w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s1, s1, s1, s1]))
    (htbad0 : ∀ (p : List Sym) (y x : Sym),
      w = p ++ y :: x :: [] → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      ¬ (∃ u, w = u ++ [s2, s1, s1, s1]) ∧
      ¬ (∃ u, w = u ++ [s1, s2, s1, s1]) ∧
      ¬ (∃ u, w = u ++ [s1, s1, s1, s1])) :
    (∃ u, tickWord w = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, tickWord w = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, tickWord w = u ++ [s1, s1, s1, s1]) := by
  have hwne : w ≠ [] := by
    cases w with
    | nil => simp at hlen
    | cons c w' => simp
  rcases visitAux_length_cases 0 w hwne with
    h0 | h1 | h2 | hdie | hdc
  · -- extending, fold 0
    obtain ⟨halive, hfold, -⟩ := h0
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 0 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 4 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ u ++ [z], c ≠ s0 := by
      intro c hc
      rw [← hu] at hc
      exact hz c hc
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold0 u z hz' halive_u hds hulen
    rw [← hu] at hv
    exact Or.inr (Or.inl ⟨v, hv⟩)
  · -- extending, fold 1
    obtain ⟨halive, hfold, -⟩ := h1
    obtain ⟨u, z, hu⟩ := exists_append_singleton w hwne
    have hds : dangerStep (u.foldl dangerStep 0) z = 1 := by
      have e1 : w.foldl dangerStep 0 =
          dangerStep (u.foldl dangerStep 0) z := by
        rw [hu, List.foldl_append]
        rfl
      rw [hfold] at e1
      exact e1.symm
    have hulen : 2 ≤ u.length := by
      have h := congrArg List.length hu
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have halive_u : AliveFrom 0 u :=
      aliveFrom_of_append_left 0 u [z] (by rw [← hu]; exact halive)
    obtain ⟨v, hv⟩ := tickWord_ends4_of_extending_fold1 u z halive_u hds hulen
    rw [← hu] at hv
    exact Or.inl ⟨v, hv⟩
  · -- fold 2: dangerous, excluded
    obtain ⟨-, hfold, -⟩ := h2
    exact absurd hfold hnd
  · -- die-at-end: handled by the new closer
    obtain ⟨p, y, hw_eq, hp_al, hd3, -⟩ := hdie
    have hp4 : 4 ≤ p.length := by
      have h := congrArg List.length hw_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hz' : ∀ c ∈ p ++ [y], c ≠ s0 := by
      intro c hc
      rw [← hw_eq] at hc
      exact hz c hc
    obtain ⟨v, hv⟩ := tickWord_ends4_of_die_at_end p y hz' hp_al hd3 hp4
    rw [← hw_eq] at hv
    exact Or.inl ⟨v, hv⟩
  · -- deadcopy: dispatch on tail length
    obtain ⟨p, y, x, t, hw_eq, halive, hd3, -⟩ := hdc
    have htne1 : t.length ≠ 1 := ht1 p y x t hw_eq halive hd3
    have hdec : w = (p ++ [y, x]) ++ t := by
      rw [hw_eq]
      simp [List.append_assoc]
    have hz' : ∀ z ∈ p ++ y :: x :: t, z ≠ s0 := by
      intro c hc
      rw [← hw_eq] at hc
      exact hz c hc
    have hlen_eq : p.length + t.length + 2 = w.length := by
      have h := congrArg List.length hw_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hp2_of_le3 : t.length ≤ 3 → 2 ≤ p.length := by
      intro ht_le
      omega
    rcases (by omega : t.length = 0 ∨ t.length = 2 ∨ t.length = 3 ∨ 4 ≤ t.length) with
      ht0 | ht2 | ht3 | ht4len
    · have ht_nil : t = [] := by
        cases t with
        | nil => rfl
        | cons c t' => simp at ht0
      subst ht_nil
      have hp4 : 4 ≤ p.length := by
        have h := congrArg List.length hw_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s1, s1, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s2, s1, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).1
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).2.1
      · obtain ⟨U, hU⟩ := hG
        have hx : x = s2 := by
          have h2 : U ++ [s1, s2, s2, s2] = p ++ y :: x :: [] := by
            rw [← hU, ← hw_eq]
          have e := congrArg (fun l : List Sym => l.getLast?) h2
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy_tail0 p y x hz' halive hd3 hp4 hx
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨U, hU⟩ := hG
        exact absurd ⟨U, hU⟩ (htbad0 p y x hw_eq halive hd3).2.2
    · obtain ⟨a, b, ht_eq⟩ : ∃ a b, t = [a, b] := by
        cases t with
        | nil => simp at ht2
        | cons a t' =>
          cases t' with
          | nil => simp at ht2
          | cons b t'' =>
            cases t'' with
            | nil => exact ⟨a, b, rfl⟩
            | cons c t''' => simp at ht2
      subst ht_eq
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s1 s2 s2 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s2 s1 s2 s2 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s2 s1 s1 s1 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s2 s1 s1 p y x a b hU hw_eq
        have hx : x = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s1, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hform)))))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s2 s2 s2 p y x a b hU hw_eq
        have hx : x = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s2 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s1, s2, s2] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inl hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_or := short_cells_eq_tail2 w U s1 s1 s1 s1 p y x a b hU hw_eq
        have hx : x = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
        have ha : a = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => (l.drop 1).head?) h
            simp at e
            exact e ▸ rfl
          · have e := congrArg (fun l : List Sym => (l.drop 2).head?) h
            simp at e
            exact e ▸ rfl
        have hb : b = s1 := by
          rcases hform_or with h | h
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
          · have e := congrArg (fun l : List Sym => l.getLast?) h
            simp at e
            exact e.symm ▸ rfl
        have hform : [s1, flipSym x, a, b] = [s1, s2, s1, s1] := by
          rw [hx, ha, hb]
          rfl
        have hcloser := tickWord_ends4_of_deadcopy_tail2 p y x a b hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
    · obtain ⟨a, b, c, ht_eq⟩ : ∃ a b c, t = [a, b, c] := by
        cases t with
        | nil => simp at ht3
        | cons a t' =>
          cases t' with
          | nil => simp at ht3
          | cons b t'' =>
            cases t'' with
            | nil => simp at ht3
            | cons c t''' =>
              cases t''' with
              | nil => exact ⟨a, b, c, rfl⟩
              | cons d t'''' => simp at ht3
      subst ht_eq
      rcases hgood with hG | hG | hG | hG | hG | hG
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s1 s2 s2 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s2 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s2, s1, s2, s2] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inl hform))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s2 s1 s2 s2 p y x a b c hU hw_eq
        have hx : x = s2 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s2 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s1, s1, s2, s2] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inl hform)
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s2 s1 s1 s1 p y x a b c hU hw_eq
        have hx : x = s2 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s1 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s1, s1, s1, s1] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inr hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s2 s1 s1 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s1 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends_of_deadcopy_tail3_form p y x a b c hz' halive hd3 (hp2_of_le3 (by omega))
        rw [← hw_eq, hx, ha, hb, hc] at hv
        have hF : ∃ u, tickWord w = u ++ [s2, s2, s1, s1] := ⟨v, hv⟩
        rcases htbadTw with ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s1, s1, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s2, s1, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s2, s1, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s1, s2, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s1, s2, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s1, s1] = u2 ++ [s1, s1, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s2 s2 s2 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s2 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s2 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        obtain ⟨v, hv⟩ := tickWord_ends_of_deadcopy_tail3_form p y x a b c hz' halive hd3 (hp2_of_le3 (by omega))
        rw [← hw_eq, hx, ha, hb, hc] at hv
        have hF : ∃ u, tickWord w = u ++ [s2, s2, s2, s2] := ⟨v, hv⟩
        rcases htbadTw with ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩ | ⟨u2, hu2⟩
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s1, s1, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s2, s1, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s2, s1, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s1, s2, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s1, s2, s2, s2] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
        · have h2 : v ++ [s2, s2, s2, s2] = u2 ++ [s1, s1, s1, s1] := hv.symm.trans hu2
          rw [List.append_eq_append_iff] at h2
          rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
          · have hlen : as.length + 4 = 4 := by
              have h := congrArg List.length has
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have has0 : as = [] := by
              cases as with
              | nil => rfl
              | cons c0 as' => simp only [List.length_cons] at hlen; omega
            subst has0
            simp only [List.nil_append] at has
            exact absurd has (by decide)
          · have hlen : bs.length + 4 = 4 := by
              have h := congrArg List.length hbs
              simp only [List.length_append, List.length_cons, List.length_nil] at h
              omega
            have hbs0 : bs = [] := by
              cases bs with
              | nil => rfl
              | cons c0 bs' => simp only [List.length_cons] at hlen; omega
            subst hbs0
            simp only [List.nil_append] at hbs
            exact absurd hbs (by decide)
      · obtain ⟨U, hU⟩ := hG
        have hform_eq := short_cells_eq_tail3 w U s1 s1 s1 s1 p y x a b c hU hw_eq
        have hx : x = s1 := by
          have e := congrArg (fun l : List Sym => l.head?) hform_eq
          simp at e
          exact e ▸ rfl
        have ha : a = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 1).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hb : b = s1 := by
          have e := congrArg (fun l : List Sym => (l.drop 2).head?) hform_eq
          simp at e
          exact e ▸ rfl
        have hc : c = s1 := by
          have e := congrArg (fun l : List Sym => l.getLast?) hform_eq
          simp at e
          exact e.symm ▸ rfl
        have hform : [flipSym x, a, b, c] = [s2, s1, s1, s1] := by simp [hx, ha, hb, hc, flipSym]
        have hcloser := tickWord_ends4_of_deadcopy_tail3 p y x a b c hz' halive hd3 (hp2_of_le3 (by omega)) (Or.inr (Or.inr (Or.inl hform)))
        rw [← hw_eq] at hcloser
        rcases hcloser with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        · exact Or.inl ⟨v, hv⟩
        · exact Or.inr (Or.inl ⟨v, hv⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))
    · -- |t| ≥ 4
      rcases hgood with ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩ | ⟨U, hU⟩
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s1, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inl ⟨v, hv⟩
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s2, s1, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inl ⟨v, hv⟩)
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s2, s1, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s2 s1 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inl ⟨v, hv⟩))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s2, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩)))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s2, s2, s2] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s2 s2 s2 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv⟩))))
      · obtain ⟨t0, ht0⟩ := exists_append_of_append_suffix w (p ++ [y, x]) t
          [s1, s1, s1, s1] U hU hdec ht4len (by rfl)
        subst ht0
        obtain ⟨v, hv⟩ := tickWord_ends4_of_deadcopy p y x s1 s1 s1 s1 t0
          halive hd3
        rw [← hw_eq] at hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv⟩))))





/-- Iterator last-4-good assembly (v2): with
every iterate safe and the three short-tail
oracles, every iterate from step 1 ends in
one of the six good blocks. -/


theorem tickIter_last4Good_of_oracles_v2
    (Hbad : ∀ n, ¬ BadConfig (tickIter n))
    (ht1 : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length ≠ 1)
    (htbad : ∀ (n : Nat) (p : List Sym) (y x : Sym) (t : List Sym),
      tickIter n = p ++ y :: x :: t → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 → t.length = 3 →
      ¬ (∃ u, tickIter n = u ++ [s1, s2, s1, s1]) ∧
      ¬ (∃ u, tickIter n = u ++ [s1, s2, s2, s2]))
    (htbad0 : ∀ (n : Nat) (p : List Sym) (y x : Sym),
      tickIter n = p ++ y :: x :: [] → AliveFrom 0 p →
      dangerStep (p.foldl dangerStep 0) y = 3 →
      ¬ (∃ u, tickIter n = u ++ [s2, s1, s1, s1]) ∧
      ¬ (∃ u, tickIter n = u ++ [s1, s2, s1, s1]) ∧
      ¬ (∃ u, tickIter n = u ++ [s1, s1, s1, s1])) :
    ∀ n, 1 ≤ n →
      (∃ u, tickIter n = u ++ [s1, s1, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s2, s1, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s2, s1, s1, s1]) ∨
        (∃ u, tickIter n = u ++ [s1, s2, s1, s1]) ∨
        (∃ u, tickIter n = u ++ [s1, s2, s2, s2]) ∨
        (∃ u, tickIter n = u ++ [s1, s1, s1, s1]) := by
  have hsafe : ∀ k, ¬ Dangerous (tickIter k) :=
    fun k => (tickIter_safe_of_notBad Hbad k).2.1
  have key : ∀ k, (∃ u, tickIter (k + 1) = u ++ [s1, s1, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s2, s1, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s2, s1, s1, s1]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s2, s1, s1]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s2, s2, s2]) ∨
        (∃ u, tickIter (k + 1) = u ++ [s1, s1, s1, s1]) := by
    intro k
    induction k with
    | zero =>
      exact Or.inl tickIter_last4Good_base
    | succ k ih =>
      have hsucc : tickIter (k + 2) = tickWord (tickIter (k + 1)) := rfl
      rw [hsucc]
      have hlen7 : 7 ≤ (tickIter (k + 1)).length :=
        tickIter_length_ge_seven (k + 1) (by omega)
          (fun j _ => hsafe j)
      exact tickWord_last4Good_step_v2 (tickIter (k + 1))
        (tickIter_zeroFree (k + 1)) (hsafe (k + 1)) hlen7 ih
        (fun p y x t hw hp hd => ht1 (k + 1) p y x t hw hp hd)
        (fun p y x t hw hp hd h3 => htbad (k + 1) p y x t hw hp hd h3)
        (fun p y x hw hp hd => htbad0 (k + 1) p y x hw hp hd)
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk]
  exact key k



/-- Last two cells of a good-block ending:
if `w = U ++ [g1, g2, g3, g4]` and
`w = p ++ [y, x]`, then `[y, x] = [g3, g4]`. -/
theorem last_two_eq_good (w U : List Sym) (g1 g2 g3 g4 : Sym)
    (p : List Sym) (y x : Sym)
    (hw : w = U ++ [g1, g2, g3, g4])
    (hw_eq : w = p ++ [y, x]) :
    [y, x] = [g3, g4] := by
  have h2 : U ++ [g1, g2, g3, g4] = p ++ [y, x] := by
    rw [← hw, ← hw_eq]
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
  · have hlen : as.length + 2 = 4 := by
      have h := congrArg List.length has
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, as = [c1, c2] := by
      cases as with
      | nil => simp at hlen
      | cons c1 as' =>
        cases as' with
        | nil => simp at hlen
        | cons c2 as'' =>
          cases as'' with
          | nil => exact ⟨c1, c2, rfl⟩
          | cons c3 as''' => simp at hlen
    simp only [List.cons_append, List.nil_append] at has
    exact ((List.cons.inj (List.cons.inj has).2).2).symm
  · have hlen : bs.length + 4 = 2 := by
      have h := congrArg List.length hbs
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    omega

/-- Oracle discharge at `|t| = 0`: at a
deadcopy split with empty tail, the endings
`[s2, s1, s1, s1]`, `[s1, s2, s1, s1]` and
`[s1, s1, s1, s1]` are impossible, since the
death cell `y = s2` would sit in the third
slot of the block, which is `s1` in all
three. -/
theorem not_good_of_tail0 (w : List Sym)
    (hz : ∀ z ∈ w, z ≠ s0)
    (p : List Sym) (y x : Sym)
    (hw_eq : w = p ++ y :: x :: []) (ha : AliveFrom 0 p)
    (hd : dangerStep (p.foldl dangerStep 0) y = 3) :
    ¬ (∃ u, w = u ++ [s2, s1, s1, s1]) ∧
    ¬ (∃ u, w = u ++ [s1, s2, s1, s1]) ∧
    ¬ (∃ u, w = u ++ [s1, s1, s1, s1]) := by
  have hz' : ∀ z ∈ p ++ y :: x :: [], z ≠ s0 := by
    intro c hc
    rw [← hw_eq] at hc
    exact hz c hc
  obtain ⟨-, hy2⟩ := death_eq_two_s2 p y x [] hz' ha hd
  have hw_eq2 : w = p ++ [y, x] := by
    rw [hw_eq]
  have key : ∀ (g1 g2 : Sym), ¬ (∃ u, w = u ++ [g1, g2, s1, s1]) := by
    intro g1 g2 hG
    obtain ⟨U, hU⟩ := hG
    have hlast := last_two_eq_good w U g1 g2 s1 s1 p y x hU hw_eq2
    have hy1 : y = s1 := by
      have e := congrArg (fun l : List Sym => l.head?) hlast
      simp at e
      exact e ▸ rfl
    rw [hy2] at hy1
    exact absurd hy1 (by decide)
  exact ⟨key s2 s1, key s1 s2, key s1 s1⟩





/-- A length-8 bundle word at `|t| = 3`
whose successor has a bad ending: the
witness showing single-step bundle
preservation fails at the predecessor
side and that `G4/G5` candidates arise
as tick images. -/
theorem htbad_candidate_witness :
    tickWord [s1, s1, s2, s1, s1, s2, s1, s1] =
      [s1, s2, s1, s2, s1, s2, s1, s1] := by
  decide

/-- The successor of the witness ends in
the bad form `[s2, s2, s1, s1]`. -/
theorem htbad_candidate_witness_succ :
    ∃ u, tickWord [s1, s2, s1, s2, s1, s2, s1, s1] =
      u ++ [s2, s2, s1, s1] := by
  exact ⟨[s1, s1, s1, s1], by decide⟩



/-- Window-preservation diagnostic (K=4):
the chain of bundle words reaches
`[s1,s2,s1,s2,s2,s1,s1,s1]`, which is
`BadConfig` via the fp1 shape
(`w = [s1]`, `y = s2`, `x = s2`,
`t = [s1,s1,s1]`), so the plain bundle
is not preserved by ticks in general. -/
theorem window_chain_bad_witness :
    BadConfig [s1, s2, s1, s2, s2, s1, s1, s1] := by
  have h := badConfig_of_fp1 [s1] s2 s2 [s1, s1, s1]
    (by
      intro z hzmem
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hzmem
      cases z with
      | s0 => rcases hzmem with h | h | h | h | h | h <;> simp at h
      | s1 => decide
      | s2 => decide)
    (by
      intro u y t h
      cases u with
      | nil =>
        cases y with
        | s0 => simp at h
        | s1 =>
          have h2 : dangerStep 1 s1 ≤ 2 := by decide
          exact h2
        | s2 => simp at h
      | cons c u' =>
        have e := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at e
        omega)
    (by
      intro pre post hpre
      have hL : List.map flipSym (scanMids 1 [s1]) = [s1] := rfl
      rw [hL] at hpre
      have hlen := congrArg List.length hpre
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      cases pre with
      | nil => simp
      | cons c pre' =>
        cases pre' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
          obtain ⟨rfl, -⟩ := hpre
          decide
        | cons c2 pre'' =>
          exfalso
          simp only [List.length_cons] at hlen
          omega)
    (by decide)
    (by decide)
    (by
      rintro ⟨u, s, hk, hs⟩
      rw [kills_iff2] at hk
      have hlen := congrArg List.length hs
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      cases s with
      | nil =>
        have h0 := hk 2 (by omega)
        simp at h0
      | cons c s' =>
        cases s' with
        | nil =>
          cases u with
          | nil => simp at hs
          | cons u1 u' =>
            cases u' with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
              obtain ⟨-, hc, hcontra⟩ := hs
              subst hc
              exact absurd hcontra (by decide)
            | cons u2 u'' =>
              exfalso
              cases u'' with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
                obtain ⟨-, -, hc, -⟩ := hs
                subst hc
                exact absurd (hk 1 (by omega)) (by decide)
              | cons u3 u''' =>
                have h2 : ((u1 :: u2 :: u3 :: u''').length + [c].length) = u'''.length + 4 := rfl
                rw [h2] at hlen
                omega
        | cons c2 s'' =>
          cases s'' with
          | nil =>
            cases u with
            | nil => simp at hs
            | cons u1 u' =>
              cases u' with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
                obtain ⟨rfl, rfl, hc2, -⟩ := hs
                subst hc2
                have h0 := hk 0 (by omega)
                exact h0 (by decide)
              | cons u2 u'' =>
                exfalso
                simp only [List.length_cons, List.length_nil] at hlen
                omega
          | cons c3 s''' =>
            cases s''' with
            | nil =>
              have hu0 : u = [] := by
                cases u with
                | nil => rfl
                | cons u1 u' =>
                  exfalso
                  simp only [List.length_cons, List.length_nil] at hlen
                  omega
              subst hu0
              simp only [List.nil_append, List.cons.injEq] at hs
              obtain ⟨rfl, rfl, hc3, -⟩ := hs
              subst hc3
              have h0 := hk 2 (by omega)
              exact h0 (by decide)
            | cons c4 s'''' =>
              exfalso
              simp only [List.length_cons, List.length_nil] at hlen
              omega
)
  exact h

/-- The successor of the diagnostic word
is dangerous (`[s1]^8` folds to 2). -/
theorem window_chain_next_dangerous :
    Dangerous [s1, s1, s1, s1, s1, s1, s1, s1] := by
  show List.foldl dangerStep 0 [s1, s1, s1, s1, s1, s1, s1, s1] = 2
  rfl


/-- Ae3 diagnostic: the word
`[s1,s1,s2,s2,s2,s1,s1,s1]` (a bundle word
with an ae=3 deadcopy successor) ticks to a
`BadConfig` word via the one-one witness,
so the ae=3 case cannot be closed by the
plain bundle alone. -/
theorem ae3_indicator_bad : BadConfig ([s1, s1] ++ s2 :: s2 :: [s2, s1, s1, s1]) := by
  have hdeath : dangerStep (([s1, s1] : List Sym).foldl dangerStep 0) s2 = 3 := by decide
  have hmiss : ∀ pre post, ([] : List Sym) = pre ++ post →
      (pre.foldl dangerStep (dangerStep 1 (flipSym s1))) ≠ 3 := by
    intro pre post hpre
    have hlen := congrArg List.length hpre
    simp only [List.length_append, List.length_nil] at hlen
    cases pre with
    | nil =>
      have e : dangerStep 1 (flipSym s1) = 1 := rfl
      rw [e]
      decide
    | cons c pre' =>
      exfalso
      simp only [List.length_cons] at hlen
      omega
  have hreg : ((([] : List Sym) ++ [flipSym (scanLast (([s1, s1] : List Sym).foldl dangerStep 0) s2), flipSym s2] ++ [s2, s1, s1, s1]).foldl
      dangerStep (dangerStep 1 (flipSym s1))) = 2 := by
    have e1 : (([s1, s1] : List Sym).foldl dangerStep 0) = 2 := by decide
    rw [e1]
    decide
  have hnkill : ¬ ∃ u s, Kills s ∧ [s2, s1, s1, s1] = u ++ s := by
    rintro ⟨u, s, hk, hs⟩
    rw [kills_iff2] at hk
    have hlen := congrArg List.length hs
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    cases s with
    | nil =>
      have h0 := hk 2 (by omega)
      simp at h0
    | cons c s' =>
      cases s' with
      | nil =>
        cases u with
        | nil => simp at hs
        | cons u1 u'' =>
          cases u'' with
          | nil =>
            have e := congrArg List.length hs
            simp [List.length_append] at e
          | cons u2 u''' =>
            cases u''' with
            | nil =>
              have e := congrArg List.length hs
              simp only [List.length_append, List.length_cons, List.length_nil] at e
              omega
            | cons u3 u'''' =>
              cases u'''' with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
                obtain ⟨rfl, rfl, rfl, hc, -⟩ := hs
                subst hc
                have h0 := hk 1 (by omega)
                exact h0 (by decide)
              | cons u4 u''''' =>
                exfalso
                have e := congrArg List.length hs
                simp only [List.length_append, List.length_cons, List.length_nil] at e
                omega
      | cons c2 s'' =>
        cases s'' with
        | nil =>
          cases u with
          | nil => simp at hs
          | cons u1 u' =>
            cases u' with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
              obtain ⟨rfl, rfl, hc2, -⟩ := hs
              subst hc2
              have h0 := hk 0 (by omega)
              exact h0 (by decide)
            | cons u2 u'' =>
              cases u'' with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
                obtain ⟨rfl, rfl, rfl, hc2, -⟩ := hs
                subst hc2
                have h0 := hk 0 (by omega)
                exact h0 (by decide)
              | cons u3 u'''' =>
                exfalso
                have e := congrArg List.length hs
                simp only [List.length_append, List.length_cons, List.length_nil] at e
                omega
        | cons c3 s''' =>
          cases s''' with
          | nil =>
            cases u with
            | nil => simp at hs
            | cons u1 u' =>
              cases u' with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
                obtain ⟨rfl, rfl, rfl, hc3, -⟩ := hs
                subst hc3
                have h0 := hk 2 (by omega)
                exact h0 (by decide)
              | cons u2 u'' =>
                exfalso
                have e := congrArg List.length hs
                simp only [List.length_append, List.length_cons, List.length_nil] at e
                omega
          | cons c4 s'''' =>
            cases s'''' with
            | nil =>
              cases u with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at hs
                obtain ⟨rfl, rfl, rfl, hc4, -⟩ := hs
                subst hc4
                have h0 := hk 0 (by omega)
                exact h0 (by decide)
              | cons u1 u' =>
                exfalso
                have e := congrArg List.length hs
                simp only [List.length_append, List.length_cons, List.length_nil] at e
                omega
            | cons c5 s''''' =>
              exfalso
              have e := congrArg List.length hs
              simp only [List.length_append, List.length_cons, List.length_nil] at e
              omega
  exact badConfig_of_one_one s2 [s2, s1, s1, s1] hdeath hmiss hreg hnkill


/-- Fold-vector diagnostic: the bundle word
`[s1,s1,s2,s2,s1,s1,s1]` (orbit fold-vector
`(3,3,3,3,3,2,1)` at ending `[s2,s1,s1,s1]`)
ticks to `[s1,s2,s1,s1,s1,s1,s1]`, whose
fold-vector `(0,2,1,0,2,1,1)` at ending
`[s1,s1,s1,s1]` does not occur on the orbit.
So (ending, length-6 fold-vector) membership
is not one-step preserved either. -/
theorem foldvec_transition_witness :
    tickWord [s1, s1, s2, s2, s1, s1, s1] =
      [s1, s2, s1, s1, s1, s1, s1] := by
  decide

/-- The successor's total fold is 0
(first component of the non-orbit
fold-vector). -/
theorem foldvec_transition_fold :
    List.foldl dangerStep 0 [s1, s2, s1, s1, s1, s1, s1] = 0 := by
  decide



/-- Suffix block `[s1, s1, s1, s1]` never folds
to `2` when the mid-fold state is `0` or `3`
(checked by `decide` after rewriting). -/
theorem fold_append_one_one_one_one_ne_two_of_mid03 (u : List Sym) (a : Nat)
    (hmid : u.foldl dangerStep a = 0 ∨ u.foldl dangerStep a = 3) :
    (u ++ [s1, s1, s1, s1]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  rcases hmid with h | h <;> rw [h] <;> decide

/-- Suffix block `[s2, s1, s1, s1]` never folds
to `2` when the mid-fold state is `3`
(fold value `3`). -/
theorem fold_append_two_one_one_one_ne_two_of_mid3 (u : List Sym) (a : Nat)
    (hmid : u.foldl dangerStep a = 3) :
    (u ++ [s2, s1, s1, s1]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  rw [hmid]
  decide

/-- Ae3 canonical-split tail discharge: at a
canonical ae=3 split the remaining tail `t'`
ends in a good block with mid-fold state
`0` or `3`; the `[s2,s1,s1,s1]` block at
mid `0` folds to `2` but then `t'` ends in
`[s1,s1,s1]`-suffix... precisely: either the
fold avoids `2`, or the mid is `0` with block
`[s2,s1,s1,s1]` (the kill-disjunct case of
`hreg3`). -/
theorem ae3_tail_fold_or_mid0 (t' : List Sym) (entry : Nat)
    (he : entry ≤ 3)
    (hmid03 : (t'.take (t'.length - 4)).foldl dangerStep entry = 0 ∨
      (t'.take (t'.length - 4)).foldl dangerStep entry = 3)
    (h : (∃ u, t' = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, t' = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, t' = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, t' = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, t' = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, t' = u ++ [s1, s1, s1, s1])) :
    t'.foldl dangerStep entry ≠ 2 ∨
      (∃ u, t' = u ++ [s2, s1, s1, s1]) := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · left
    rw [hu]
    exact fold_append_one_one_two_two_ne_two u entry he
  · left
    rw [hu]
    exact fold_append_two_one_two_two_ne_two u entry he
  · left
    rw [hu]
    exact fold_append_one_two_one_one_ne_two u entry he
  · left
    rw [hu]
    exact fold_append_one_two_two_two_ne_two u entry he
  · right
    exact ⟨u, hu⟩
  · left
    rw [hu]
    rw [hu] at hmid03
    have htake : (u ++ [s1, s1, s1, s1]).take ((u ++ [s1, s1, s1, s1]).length - 4) = u := by
      have hlen : (u ++ [s1, s1, s1, s1]).length - 4 = u.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [hlen]
      exact List.take_left
    rw [htake] at hmid03
    exact fold_append_one_one_one_one_ne_two_of_mid03 u entry hmid03



/-- Canonical (minimal) hitting split:
strengthens `exists_split_fold_three_gen`
with minimality of the hitting prefix,
proved by induction picking the first hit. -/
theorem exists_canonical_split_fold_three_gen :
    ∀ (a : Nat), a ≠ 3 → ∀ (A : List Sym),
    A.foldl dangerStep a = 3 →
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep a) z = 3 ∧
      (∀ u v w, A = u ++ v :: w →
        dangerStep (u.foldl dangerStep a) v = 3 →
        pre.length ≤ u.length) := by
  intro a ha A
  induction A generalizing a with
  | nil =>
    intro hA
    simp only [List.foldl_nil] at hA
    exact absurd hA ha
  | cons c A ih =>
    intro hA
    by_cases hc : dangerStep a c = 3
    · refine ⟨[], c, A, by simp, by simpa using hc, ?_⟩
      intro u v w huv huv3
      exact Nat.zero_le _
    · have hA' : A.foldl dangerStep (dangerStep a c) = 3 := hA
      obtain ⟨pre, z, post, hpost, hz3, hmin⟩ :=
        ih (a := dangerStep a c) hc hA'
      refine ⟨c :: pre, z, post, by simp [hpost], hz3, ?_⟩
      intro u v w huv huv3
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at huv
        obtain ⟨rfl, -⟩ := huv
        exact absurd huv3 hc
      | cons c1 u' =>
        have hceq : c1 = c := by
          have e := congrArg List.head? huv
          simp at e
          exact e.symm
        subst hceq
        have hmin' := hmin u' v w (by
          have e : c1 :: A = c1 :: u' ++ v :: w := huv
          simp only [List.cons_append, List.cons.injEq] at e
          exact e.2) huv3
        simp only [List.length_cons]
        omega

/-- Canonical hitting split from start 0. -/
theorem exists_canonical_split_fold_three (A : List Sym)
    (hA : A.foldl dangerStep 0 = 3) :
    ∃ pre z post, A = pre ++ z :: post ∧
      dangerStep (pre.foldl dangerStep 0) z = 3 ∧
      (∀ u v w, A = u ++ v :: w →
        dangerStep (u.foldl dangerStep 0) v = 3 →
        pre.length ≤ u.length) :=
  exists_canonical_split_fold_three_gen 0 (by decide) A hA



/-- Ending propagation through the canonical
ae=3 split equation: if the remaining tail
`R = post ++ pair ++ t` ends in a good block
and has length at least five, then after
removing its first cell `x'`, the remainder
`t'` still ends in that block. This is the
length-only step needed before applying the
suffix-fold engine; it makes no orbit or
tick assumption. -/
theorem exists_append_block_of_cons_append_block
    (post : List Sym) (pair t t' : List Sym) (x' : Sym)
    (L : List Sym) (hL : L.length = 4)
    (hR : ∃ u, post ++ (pair ++ t) = u ++ L)
    (hcons : post ++ (pair ++ t) = x' :: t')
    (hlen : 5 ≤ (post ++ (pair ++ t)).length) :
    ∃ u, t' = u ++ L := by
  obtain ⟨U, hU⟩ := hR
  have hw : x' :: t' = U ++ L := hcons.symm.trans hU
  have htlen : 4 ≤ t'.length := by
    have h := congrArg List.length hcons
    simp only [List.length_cons] at h
    omega
  have h2 : U ++ L = [] ++ (x' :: t') := by
    rw [← hw]
    simp
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨as, -, has⟩ | ⟨bs, -, hbs⟩
  · have hlen : as.length + (x' :: t').length = L.length := by
      have h := congrArg List.length has
      simp only [List.length_append] at h
      omega
    rw [hL] at hlen
    cases as with
    | nil =>
      simp only [List.nil_append] at has
      exfalso
      have hlenbad := congrArg List.length has
      simp only [List.length_cons] at hlenbad
      omega
    | cons c as' =>
      simp only [List.length_cons] at hlen
      omega
  · -- `hbs : x' :: t' = bs ++ L`, with `|t'| ≥ 4`
    -- and `|L| = 4`; hence `bs` is nonempty and
    -- dropping the common head gives the result.
    cases bs with
    | nil =>
      simp only [List.nil_append] at hbs
      exfalso
      have hlenbad := congrArg List.length hbs
      simp only [List.length_cons] at hlenbad
      omega
    | cons b bs' =>
      simp only [List.cons_append] at hbs
      simp only [List.cons.injEq] at hbs
      exact ⟨bs', hbs.2⟩

/-- Canonical ae=3 suffix discharge in a form
that does not assume how the canonical split
was obtained: if the remaining tail ends in
one of the six good blocks and its mid-fold
(from the region entry) is `0` or `3`, then
either its whole fold avoids `2`, or it ends
in `[s2,s1,s1,s1]` (the exceptional case,
handled separately by a killing suffix).
This wraps `ae3_tail_fold_or_mid0`, using
`List.take_append` to identify the prefix
before the final block with the supplied
word `u`. -/
theorem ae3_region_fold_ne_two_or_exceptional
    (t' u : List Sym) (entry : Nat)
    (he : entry ≤ 3)
    (hulen : ∃ L : List Sym, L.length = 4 ∧
      t' = u ++ L)
    (hmid03 : u.foldl dangerStep entry = 0 ∨
      u.foldl dangerStep entry = 3)
    (h : (∃ u, t' = u ++ [s1, s1, s2, s2]) ∨
      (∃ u, t' = u ++ [s2, s1, s2, s2]) ∨
      (∃ u, t' = u ++ [s1, s2, s1, s1]) ∨
      (∃ u, t' = u ++ [s1, s2, s2, s2]) ∨
      (∃ u, t' = u ++ [s2, s1, s1, s1]) ∨
      (∃ u, t' = u ++ [s1, s1, s1, s1])) :
    t'.foldl dangerStep entry ≠ 2 ∨
      (∃ u, t' = u ++ [s2, s1, s1, s1]) := by
  obtain ⟨L, hLlen, hL⟩ := hulen
  have htake : t'.take (t'.length - 4) = u := by
    rw [hL]
    have hlen : (u ++ L).length - 4 = u.length := by
      simp only [List.length_append, hLlen]
      omega
    rw [hlen]
    exact List.take_left
  have hmid : (t'.take (t'.length - 4)).foldl dangerStep entry = 0 ∨
      (t'.take (t'.length - 4)).foldl dangerStep entry = 3 := by
    rwa [htake]
  exact ae3_tail_fold_or_mid0 t' entry he hmid h



/-- Mid-fold discharge for the all-ones
ending at canonical ae=3 splits: if the
mid-fold state before the final block is
`3`, then `[s1,s1,s1,s1]` does not fold to
`2` from it. The orbit census shows this
mid is always `3` when the ending is
`[s1,s1,s1,s1]`; the remaining input needed
orbit-side is that mid characterization. -/
theorem fold_append_one_one_one_one_ne_two_of_mid3 (u : List Sym) (a : Nat)
    (hmid : u.foldl dangerStep a = 3) :
    (u ++ [s1, s1, s1, s1]).foldl dangerStep a ≠ 2 := by
  rw [List.foldl_append]
  rw [hmid]
  decide

/-- The exceptional `[s2,s1,s1,s1]` ending
does not by itself kill: folding it from
entry `0` reaches `2` at the last cell.
This certifies that the exceptional case
cannot be discharged by the ending alone
and genuinely needs a killing suffix of the
whole remaining tail (orbit census: such a
suffix always exists, minimum length 5). -/
theorem not_kills_two_one_one_one :
    ¬ Kills [s2, s1, s1, s1] := by
  intro hk
  rw [kills_iff2] at hk
  exact hk 0 (by omega) (by decide)

/-- Entry state into the canonical ae=3
region tail: `dangerStep 1 (flipSym o2)` is
`1` when `o2 = s1` and `2` when `o2 = s2`
(the remaining `o2 = s0` case gives `3`).
At canonical splits `o2 ∈ {s1, s2}`, so the
entry is in `{1, 2}`. -/
theorem dangerStep_one_flip_cases (o2 : Sym) :
    (o2 = s1 ∧ dangerStep 1 (flipSym o2) = 1) ∨
      (o2 = s2 ∧ dangerStep 1 (flipSym o2) = 2) ∨
      (o2 = s0 ∧ dangerStep 1 (flipSym o2) = 3) := by
  cases o2 with
  | s0 => exact Or.inr (Or.inr ⟨rfl, by decide⟩)
  | s1 => exact Or.inl ⟨rfl, by decide⟩
  | s2 => exact Or.inr (Or.inl ⟨rfl, by decide⟩)

/-- The pair cell at a canonical ae=3 split:
the death forces `fold pre = 2` and
`z = s2` (`death_eq_two_s2` applied to the
pre-split read as a death), and then
`flipSym (scanLast 2 s2) = s1`. -/
theorem flip_scanLast_two_s2 : flipSym (scanLast 2 s2) = s1 := rfl

/-- Entry into `t'` at a canonical ae=3
split, `fOp ∈ {1, 3}` case: folding
`[s1, flipSym x']` from `fOp ∈ {1, 3}` lands
in `{0, 3}` (from `1`: `x' = s1 ↦ 3`,
`x' = s2 ↦ 0`; from `3` it stays `3`). This
is the entryp ∈ `{0,3}` half of the `hreg3`
discharge once `fOp ≠ 2` is supplied. -/
theorem entryp_mem_zero_three_of_fOp13 (O' : List Sym) (o2 x' : Sym)
    (t' : List Sym)
    (hregfold : ((O' ++ [s1, flipSym x'] ++ t').foldl dangerStep
        (dangerStep 1 (flipSym o2))) =
      t'.foldl dangerStep
        ((O' ++ [s1, flipSym x']).foldl dangerStep
          (dangerStep 1 (flipSym o2))))
    (hfOp : O'.foldl dangerStep (dangerStep 1 (flipSym o2)) = 1 ∨
      O'.foldl dangerStep (dangerStep 1 (flipSym o2)) = 3) :
    (O' ++ [s1, flipSym x']).foldl dangerStep
        (dangerStep 1 (flipSym o2)) = 0 ∨
      (O' ++ [s1, flipSym x']).foldl dangerStep
        (dangerStep 1 (flipSym o2)) = 3 := by
  rw [List.foldl_append]
  rcases hfOp with hf | hf
  · rw [hf]
    cases x' with
    | s0 =>
      right
      decide
    | s1 =>
      right
      decide
    | s2 =>
      left
      decide
  · rw [hf]
    right
    cases x' with
    | s0 => decide
    | s1 => decide
    | s2 => decide

/-- First output at a pattern-free split
prefix starting `[s1, s1]`: scanning from
state `0`, the first two outputs are
`[s2, o2]` with `o2 = flipSym (scanMid 1 s1)
= s1`. In particular `o1 = s2` at every
orbit canonical split (pattern-free prefix
or pattern-ful prefix both start `[s1, _]`
with a `s1`-scan output `s2`). -/
theorem scanMids_map_one_one_cases (r : List Sym) :
    (scanMids 0 (s1 :: s1 :: r)).map flipSym =
      s2 :: s1 :: (scanMids (dangerStep (dangerStep 0 s1) s1) r).map flipSym := by
  rfl

/-- The second output in the `[s1, s1]`
prefix case is `s2` flipped, i.e. `s1`:
`flipSym (scanMid 1 s1) = s1`. -/
theorem flip_scanMid_one_s1 : flipSym (scanMid 1 s1) = s1 := rfl


/-- Appending the forced next cell: `twoOne k ++ [s2] = s2 :: oneTwo k`. -/
theorem twoOne_append_s2 (k : Nat) : twoOne k ++ [s2] = s2 :: oneTwo k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (s2 :: s1 :: twoOne k) ++ [s2] = s2 :: s1 :: s2 :: oneTwo k
    simp only [List.cons_append]
    rw [ih]

/-- Forced alternation, word form, at `(2, 0)`:
a pattern-free alive continuation from `(2, 0)`
that ends at `(2, 0)` is a block repetition
`oneTwo k`. The first cell is forced to `s1`
(`s2` kills the danger state), moving to
`(0, 2)`, where the next cell is forced to
`s2` (`s1` kills the output fold); the
two-step recursion is the induction. -/
theorem eq_oneTwo_of_adStep_cycle_end_two_zero (u : List Sym)
    (s : Nat × Nat) (hs : s = (2, 0) ∨ s = (0, 2))
    (hz : ∀ z ∈ u, z ≠ s0) (halive : AliveFrom s.1 u)
    (hd : (u.foldl adStep s).2 ≠ 3)
    (hend : u.foldl adStep s = (2, 0)) :
    (s = (2, 0) → ∃ k, u = oneTwo k) ∧
      (s = (0, 2) → ∃ k, u = twoOne k ++ [s2]) := by
  induction u generalizing s with
  | nil =>
    have hs20 : s = (2, 0) := by
      cases hs with
      | inl h => exact h
      | inr h =>
        exfalso
        rw [h] at hend
        simp at hend
    constructor
    · intro _
      exact ⟨0, rfl⟩
    · intro hs02
      exfalso
      rw [hs20] at hs02
      simp at hs02
  | cons z u ih =>
    have hz0 : z ≠ s0 := hz z (by simp)
    have hz' : ∀ t ∈ u, t ≠ s0 := fun t ht => hz t (by simp [ht])
    obtain ⟨ha2, halive'⟩ := aliveFrom_cons_inv s.1 z u halive
    have hstep : (z :: u).foldl adStep s = u.foldl adStep (adStep s z) := rfl
    rw [hstep] at hend hd
    cases hs with
    | inl hs20 =>
      subst hs20
      have hz1 : z = s1 := by
        cases z with
        | s0 => exact absurd rfl hz0
        | s1 => rfl
        | s2 =>
          exfalso
          simp [dangerStep] at ha2
      subst hz1
      have hs' : adStep (2, 0) s1 = (0, 2) := by
        simp [adStep, dangerStep, scanMid, flipSym]
      rw [hs'] at hend hd
      have halive0 : AliveFrom (0, 2).1 u := halive'
      obtain ⟨ihE, ihO⟩ :=
        ih (s := (0, 2)) (Or.inr rfl) hz' halive0 hd hend
      obtain ⟨k, hk⟩ := ihO rfl
      constructor
      · intro _
        refine ⟨k + 1, ?_⟩
        rw [hk, twoOne_append_s2]
        rfl
      · intro hs02
        exfalso
        simp at hs02
    | inr hs02 =>
      subst hs02
      have hz2 : z = s2 := by
        cases z with
        | s0 => exact absurd rfl hz0
        | s1 =>
          exfalso
          have hdstep : (adStep (0, 2) s1).2 = 3 := by
            simp [adStep, dangerStep, scanMid, flipSym]
          have hsplit := adRun_snd (adStep (0, 2) s1).1 (adStep (0, 2) s1).2 u
          unfold adRun at hsplit
          rw [hdstep] at hsplit
          apply hd
          have hpair : (adStep (0, 2) s1) =
              ((adStep (0, 2) s1).1, (adStep (0, 2) s1).2) := (Prod.eta _).symm
          rw [hpair, hdstep, hsplit]
          exact foldl_three _
        | s2 => rfl
      subst hz2
      have hs' : adStep (0, 2) s2 = (2, 0) := by
        simp [adStep, dangerStep, scanMid, flipSym]
      rw [hs'] at hend hd
      have halive2 : AliveFrom (2, 0).1 u := halive'
      obtain ⟨ihE, ihO⟩ :=
        ih (s := (2, 0)) (Or.inl rfl) hz' halive2 hd hend
      obtain ⟨k, hk⟩ := ihE rfl
      constructor
      · intro hs20
        exfalso
        simp at hs20
      · intro _
        refine ⟨k, ?_⟩
        rw [hk]
        exact (twoOne_append_s2 k).symm


/-- Pattern-free prefix form at a canonical ae=3
split: a pattern-free (output fold never dies),
alive, zero-free split prefix `pre` starting with
`[s1, s1]` and folding to `2` is exactly
`[s1, s1] ++ oneTwo k` for some `k`. This packages
`adRun_pattern_free_of_one_one` (end state
`(2, 0)`, since the danger fold is `2`, which
excludes the odd-length `(0, 2)` ending) with the
word-form forced alternation
`eq_oneTwo_of_adStep_cycle_end_two_zero`. -/
theorem pattern_free_fold_two_eq_oneOne_append_oneTwo (pre : List Sym)
    (hz : ∀ z ∈ pre, z ≠ s0) (halive : AliveFrom 0 pre)
    (hd : (adRun 0 0 pre).2 ≠ 3)
    (hstart : ∃ r, pre = s1 :: s1 :: r)
    (hpf : pre.foldl dangerStep 0 = 2) :
    ∃ k, pre = [s1, s1] ++ oneTwo k := by
  obtain ⟨hE, hO⟩ := adRun_pattern_free_of_one_one pre hz halive hd hstart
  have hf1 : (adRun 0 0 pre).1 = pre.foldl dangerStep 0 := adRun_fst 0 0 pre
  have hpar : pre.length % 2 = 0 := by
    have hlt : pre.length % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hpar1 : pre.length % 2 = 1
    · exfalso
      have hend := hO hpar1
      rw [hend] at hf1
      simp only [] at hf1
      rw [hpf] at hf1
      exact absurd hf1 (by decide)
    · omega
  have hend : adRun 0 0 pre = (2, 0) := hE hpar
  obtain ⟨r, hr⟩ := hstart
  have hz' : ∀ z ∈ r, z ≠ s0 := by
    intro z hzmem
    apply hz
    rw [hr]
    simp [hzmem]
  have halive' : AliveFrom 2 r := by
    have h := halive
    rw [hr] at h
    obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 s1 (s1 :: r) h
    obtain ⟨-, h2⟩ := aliveFrom_cons_inv _ s1 r h1
    have hstep1 : dangerStep 0 s1 = 1 := rfl
    have hstep2 : dangerStep 1 s1 = 2 := rfl
    rw [hstep1] at h2
    rw [hstep2] at h2
    exact h2
  have h15 : ∀ u : List Sym, adRun 0 0 (s1 :: s1 :: u) = u.foldl adStep (2, 0) := by
    intro u
    unfold adRun
    have e1 : adStep (adStep (0, 0) s1) s1 = (2, 0) := by
      simp [adStep, dangerStep, scanMid, flipSym]
    simp [List.foldl_cons, e1]
  have hd' : (r.foldl adStep (2, 0)).2 ≠ 3 := by
    intro hd3
    apply hd
    rw [hr, h15]
    exact hd3
  have hendr : r.foldl adStep (2, 0) = (2, 0) := by
    rw [← h15]
    rw [← hr]
    exact hend
  obtain ⟨ihE, -⟩ :=
    eq_oneTwo_of_adStep_cycle_end_two_zero r (2, 0) (Or.inl rfl) hz' halive' hd' hendr
  obtain ⟨k, hk⟩ := ihE rfl
  exact ⟨k, by rw [hr, hk]; rfl⟩

/-- Scan outputs over `oneTwo k` from state `2`:
the scan states alternate `2, 0`, the emitted
cells are `s1, s2, s1, s2, …`, and flipped they
are `twoOne k`. -/
theorem scanMids_map_two_oneTwo (k : Nat) :
    (scanMids 2 (oneTwo k)).map flipSym = twoOne k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oneTwo, scanMids]
    have h1 : scanMid 2 s1 = s1 := rfl
    have h2 : dangerStep 2 s1 = 0 := rfl
    have h3 : scanMid 0 s2 = s2 := rfl
    have h4 : dangerStep 0 s2 = 2 := rfl
    rw [h1, h2, h3, h4]
    simp only [List.map_cons]
    have h5 : (scanMids 2 (oneTwo k)).map flipSym = twoOne k := ih
    rw [h5]
    simp [twoOne, flipSym]

/-- Scan outputs at a pattern-free split prefix
in `oneTwo` form: `(scanMids 0 ([s1, s1] ++
oneTwo k)).map flipSym = [s2, s1] ++ twoOne k`,
so `o1 = s2`, `o2 = s1`, `O' = twoOne k`. -/
theorem scanMids_map_oneOne_append_oneTwo (k : Nat) :
    (scanMids 0 ([s1, s1] ++ oneTwo k)).map flipSym =
      [s2, s1] ++ twoOne k := by
  have hfold : ([s1, s1] : List Sym).foldl dangerStep 0 = 2 := by
    simp [dangerStep]
  have hscan : scanMids 0 ([s1, s1] : List Sym) = [s1, s2] := by
    simp [scanMids, dangerStep, scanMid, flipSym]
  rw [scanMids_append, hfold, hscan]
  simp only [List.map_append]
  rw [scanMids_map_two_oneTwo]
  simp [flipSym]

/-- Folding `twoOne k` from entry `1` (the
`entry0` at a pattern-free split, where
`o2 = s1`): `k = 0 ↦ 1`, `k = 1 ↦ 2`, and
`k ≥ 2 ↦ 3`. The `[s2, s1]` pair step sends
`1 ↦ 2 ↦ 3 ↦ 3`. -/
theorem foldl_twoOne_from_one_cases (k : Nat) :
    (k = 0 ∧ (twoOne k).foldl dangerStep 1 = 1) ∨
      (k = 1 ∧ (twoOne k).foldl dangerStep 1 = 2) ∨
      (2 ≤ k ∧ (twoOne k).foldl dangerStep 1 = 3) := by
  cases k with
  | zero =>
    exact Or.inl ⟨rfl, rfl⟩
  | succ k =>
    cases k with
    | zero =>
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      simp [twoOne, dangerStep]
    | succ k =>
      refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      have hpair : ∀ (x : Nat) (j : Nat),
          x = 1 ∨ x = 2 ∨ x = 3 →
          ((twoOne (j + 2)).foldl dangerStep x) = 3 := by
        intro x j hx
        induction j generalizing x with
        | zero =>
          cases hx with
          | inl hx =>
            rw [hx]
            simp [twoOne, dangerStep]
          | inr hx =>
            cases hx with
            | inl hx =>
              rw [hx]
              simp [twoOne, dangerStep]
            | inr hx =>
              rw [hx]
              exact foldl_three _
        | succ j ih =>
          have hstep : (twoOne (j + 3)).foldl dangerStep x =
              (twoOne (j + 2)).foldl dangerStep (dangerStep (dangerStep x s2) s1) := by
            simp [twoOne, List.foldl_append]
          rw [hstep]
          apply ih
          cases hx with
          | inl hx =>
            right
            left
            rw [hx]
            decide
          | inr hx =>
            cases hx with
            | inl hx =>
              right
              right
              rw [hx]
              decide
            | inr hx =>
              right
              right
              rw [hx]
              decide
      exact hpair 1 k (Or.inl rfl)

/-- Pattern-ful split prefixes starting
`[s1, s2, s2]`: the outputs begin
`[s2, s2, s2, …]` (scanning `[s1, s2, s2]` from
state `0` emits `[s1, s2, s1]` before flipping),
so `o2 = s2`, `entry0 = dangerStep 1 s1 = 2`, and
`O' = s2 :: (scanMids 1 r).map flipSym`. Folding
`O'` from `2` hits `3` at the first cell
(`dangerStep 2 s2 = 3`) and stays there
(`foldl_three`), so `fOp = 3` unconditionally. -/
theorem foldl_op_eq_three_of_one_two_two_prefix (r : List Sym) :
    (((scanMids 0 (s1 :: s2 :: s2 :: r)).map flipSym) =
      s2 :: s2 :: s2 :: (scanMids 1 r).map flipSym) ∧
    ((s2 :: (scanMids 1 r).map flipSym).foldl dangerStep
        (dangerStep 1 (flipSym s2)) = 3) := by
  refine ⟨rfl, ?_⟩
  · have hentry : dangerStep 1 (flipSym s2) = 2 := rfl
    rw [hentry]
    have h2 : dangerStep 2 s2 = 3 := rfl
    simp only [List.foldl_cons, h2]
    exact foldl_three _

/-- Combined pattern-free `fOp` classification
at a canonical ae=3 split prefix: if `pre` is
pattern-free, alive, zero-free, starts `[s1, s1]`,
and folds to `2`, with outputs
`o1 :: o2 :: O'`, then either `fOp ∈ {1, 3}`
(the entryp lemma applies) or `pre = [s1, s1, s1, s2]`
(the unique abstract exception, excluded
orbit-side). -/
theorem pattern_free_fOp_cases (pre : List Sym) (o1 o2 : Sym) (O' : List Sym)
    (hz : ∀ z ∈ pre, z ≠ s0) (halive : AliveFrom 0 pre)
    (hd : (adRun 0 0 pre).2 ≠ 3)
    (hstart : ∃ r, pre = s1 :: s1 :: r)
    (hpf : pre.foldl dangerStep 0 = 2)
    (hO : (scanMids 0 pre).map flipSym = o1 :: o2 :: O') :
    (o2 = s1 ∧ o1 = s2 ∧
      (O'.foldl dangerStep (dangerStep 1 (flipSym o2)) = 1 ∨
        O'.foldl dangerStep (dangerStep 1 (flipSym o2)) = 3)) ∨
      pre = [s1, s1, s1, s2] := by
  obtain ⟨k, hkpre⟩ := pattern_free_fold_two_eq_oneOne_append_oneTwo pre hz halive hd hstart hpf
  have hscan := scanMids_map_oneOne_append_oneTwo k
  rw [hkpre] at hO
  rw [hscan] at hO
  have ho1 : o1 = s2 := by
    have h := congrArg List.head? hO
    simp at h
    exact h.symm
  have ho2 : o2 = s1 := by
    have h := congrArg (fun l => l.drop 1 |>.head?) hO
    simp at h
    exact h.symm
  have hO' : O' = twoOne k := by
    have h := congrArg (fun l => l.drop 2) hO
    simp at h
    exact h.symm
  rcases foldl_twoOne_from_one_cases k with ⟨hk0, hf⟩ | ⟨hk1, hf⟩ | ⟨hk2, hf⟩
  · left
    refine ⟨ho2, ho1, Or.inl ?_⟩
    rw [ho2, hO']
    have hentry : dangerStep 1 (flipSym s1) = 1 := rfl
    rw [hentry]
    exact hf
  · right
    rw [hkpre, hk1]
    rfl
  · left
    refine ⟨ho2, ho1, Or.inr ?_⟩
    rw [ho2, hO']
    have hentry : dangerStep 1 (flipSym s1) = 1 := rfl
    rw [hentry]
    exact hf


/-- Fold and death cell at a canonical ae=3
split: the split death `dangerStep (fold pre) z = 3`
on a zero-free alive prefix forces `fold pre = 2`
and `z = s2`. This is `death_eq_two_s2` applied
with the split tail `z :: post` as the remaining
word (the trailing cells after `z` are irrelevant
to the death lemma, which only reads the prefix
and the death cell). -/
theorem fold_two_and_z_s2_of_split_death (pre : List Sym) (z : Sym)
    (post : List Sym)
    (hz : ∀ c ∈ pre ++ z :: post, c ≠ s0)
    (halive : AliveFrom 0 pre)
    (hdeath : dangerStep (pre.foldl dangerStep 0) z = 3) :
    pre.foldl dangerStep 0 = 2 ∧ z = s2 := by
  have hzpre : ∀ c ∈ pre, c ≠ s0 := by
    intro c hc
    exact hz c (List.mem_append_left _ hc)
  have hz' : ∀ c ∈ pre ++ z :: post, c ≠ s0 := hz
  -- `death_eq_two_s2` wants the death cell followed
  -- by at least one more cell (`x :: t`); supply
  -- a dummy trailing cell when `post` is empty by
  -- cases on `post`.
  cases post with
  | nil =>
    have hle : pre.foldl dangerStep 0 ≤ 2 :=
      fold_le_two_of_alive pre 0 (by simp) halive
    have hz0 : z ≠ s0 := hz z (by simp)
    have hfold_cases : pre.foldl dangerStep 0 = 0 ∨ pre.foldl dangerStep 0 = 1 ∨
        pre.foldl dangerStep 0 = 2 := by omega
    have key : ∀ (f : Nat) (zz : Sym),
        (f = 0 ∨ f = 1 ∨ f = 2) → zz ≠ s0 →
        dangerStep f zz = 3 → f = 2 ∧ zz = s2 := by
      intro f zz hf hzz0 hd3
      rcases hf with hf | hf | hf
      · rw [hf] at hd3
        cases zz with
        | s0 => exact absurd rfl hzz0
        | s1 => exact absurd hd3 (by decide)
        | s2 => exact absurd hd3 (by decide)
      · rw [hf] at hd3
        cases zz with
        | s0 => exact absurd rfl hzz0
        | s1 => exact absurd hd3 (by decide)
        | s2 => exact absurd hd3 (by decide)
      · rw [hf] at hd3
        cases zz with
        | s0 => exact absurd rfl hzz0
        | s1 => exact absurd hd3 (by decide)
        | s2 => exact ⟨hf, rfl⟩
    exact key (pre.foldl dangerStep 0) z hfold_cases hz0 hdeath
  | cons x t =>
    exact death_eq_two_s2 pre z x t hz' halive hdeath

/-- Entry into the region tail at a canonical
ae=3 split, pattern-free case: if `pre` is
pattern-free, alive, zero-free, starts
`[s1, s1]`, folds to `2` with death cell `s2`,
and its outputs are `o1 :: o2 :: O'`, then the
entry state into `t'` (the fold of
`O' ++ [flipSym (scanLast (fold pre) z), flipSym x']`
from `dangerStep 1 (flipSym o2)`) is `0` or `3`,
except possibly when `pre = [s1, s1, s1, s2]`
(the unique abstract `fOp = 2` exception, returned
explicitly; it does not occur on the orbit). -/
theorem entryp_zero_three_of_pattern_free (pre : List Sym) (z : Sym)
    (o1 o2 : Sym) (O' : List Sym) (x' : Sym)
    (hz : ∀ c ∈ pre ++ [z], c ≠ s0)
    (halive : AliveFrom 0 pre)
    (hd : (adRun 0 0 pre).2 ≠ 3)
    (hstart : ∃ r, pre = s1 :: s1 :: r)
    (hpf : pre.foldl dangerStep 0 = 2) (hz2 : z = s2)
    (hO : (scanMids 0 pre).map flipSym = o1 :: o2 :: O') :
    ((O' ++ [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x']).foldl
        dangerStep (dangerStep 1 (flipSym o2)) = 0 ∨
      (O' ++ [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x']).foldl
        dangerStep (dangerStep 1 (flipSym o2)) = 3) ∨
      pre = [s1, s1, s1, s2] := by
  have hzpre : ∀ c ∈ pre, c ≠ s0 := by
    intro c hc
    exact hz c (List.mem_append_left _ hc)
  rcases pattern_free_fOp_cases pre o1 o2 O' hzpre halive hd hstart hpf hO with
    ⟨ho2, -, hfOp⟩ | hexc
  · left
    have hpair : flipSym (scanLast (pre.foldl dangerStep 0) z) = s1 := by
      rw [hpf, hz2]
      exact flip_scanLast_two_s2
    rw [hpair]
    have hregfold : ((O' ++ [s1, flipSym x'] ++ []) : List Sym).foldl dangerStep
          (dangerStep 1 (flipSym o2)) =
        (([] : List Sym).foldl dangerStep
          ((O' ++ [s1, flipSym x']).foldl dangerStep
            (dangerStep 1 (flipSym o2)))) := by
      simp [List.foldl_append]
    exact entryp_mem_zero_three_of_fOp13 O' o2 x' [] hregfold hfOp
  · right
    exact hexc

/-- Entry into the region tail at a canonical
ae=3 split, pattern-ful `[s1, s2, s2]` case: if
`pre = [s1, s2, s2] ++ r` folds to `2` with death
cell `s2`, then `O' = s2 :: (scanMids 1 r).map flipSym`,
`fOp = 3`, and the entry into `t'` is `3`
(the pair cell keeps the dead state dead). -/
theorem entryp_three_of_pattern_ful_one_two_two (r : List Sym) (z x' : Sym)
    (o1 o2 : Sym) (O' : List Sym)
    (hpf : ([s1, s2, s2] ++ r).foldl dangerStep 0 = 2) (hz2 : z = s2)
    (hO : (scanMids 0 ([s1, s2, s2] ++ r)).map flipSym = o1 :: o2 :: O') :
    (O' ++ [flipSym (scanLast (([s1, s2, s2] ++ r).foldl dangerStep 0) z),
        flipSym x']).foldl dangerStep (dangerStep 1 (flipSym o2)) = 3 := by
  have hscan := (foldl_op_eq_three_of_one_two_two_prefix r).1
  have hfOp3 := (foldl_op_eq_three_of_one_two_two_prefix r).2
  have hcons122 : ([s1, s2, s2] : List Sym) ++ r = s1 :: s2 :: s2 :: r := rfl
  rw [hcons122] at hO
  rw [hscan] at hO
  have ho1 : o1 = s2 := by
    have h := congrArg List.head? hO
    simp at h
    exact h.symm
  have ho2 : o2 = s2 := by
    have h := congrArg (fun l => l.drop 1 |>.head?) hO
    simp at h
    exact h.symm
  have hO' : O' = s2 :: (scanMids 1 r).map flipSym := by
    have h := congrArg (fun l => l.drop 2) hO
    simp at h
    exact h.symm
  have hpair : flipSym (scanLast (([s1, s2, s2] ++ r).foldl dangerStep 0) z) = s1 := by
    rw [hpf, hz2]
    exact flip_scanLast_two_s2
  rw [hpair, ho2, hO']
  rw [List.foldl_append]
  have hf : ((s2 :: (scanMids 1 r).map flipSym).foldl dangerStep
      (dangerStep 1 (flipSym s2))) = 3 := hfOp3
  rw [hf]
  exact foldl_three _



/-- Length at least three at a pattern-ful
canonical split prefix: a zero-free alive
pattern-ful (`(adRun 0 0 pre).2 = 3`) prefix
folding to `2` has length `≥ 3`. Lengths `≤ 2`
are decided directly: `[]` folds to `0`; `[s2]`
folds to `2` but is pattern-free (output fold
`1`); `[s1, s1]` folds to `2` pattern-free (the
`adRun_one_one` state `(2, 0)`); `[s1, s2]` folds
to `1`; and `[s2, s2]` is not alive. -/
theorem three_le_length_of_pattern_ful_fold_two (pre : List Sym)
    (hz : ∀ c ∈ pre, c ≠ s0) (halive : AliveFrom 0 pre)
    (hd3 : (adRun 0 0 pre).2 = 3)
    (hpf : pre.foldl dangerStep 0 = 2) :
    3 ≤ pre.length := by
  by_cases hlen : 3 ≤ pre.length
  · exact hlen
  · exfalso
    have hlen' : pre.length = 0 ∨ pre.length = 1 ∨ pre.length = 2 := by omega
    rcases hlen' with hlen' | hlen' | hlen'
    · have hpre : pre = [] := by
        cases pre with
        | nil => rfl
        | cons c tl =>
          simp only [List.length_cons] at hlen'
          omega
      rw [hpre] at hpf
      simp at hpf
    · obtain ⟨c, hpre⟩ : ∃ c, pre = [c] := by
        cases pre with
        | nil =>
          simp only [List.length_nil] at hlen'
          omega
        | cons c tl =>
          cases tl with
          | nil => exact ⟨c, rfl⟩
          | cons c2 tl2 =>
            simp only [List.length_cons] at hlen'
            omega
      have hc0 : c ≠ s0 := by
        apply hz
        rw [hpre]
        simp
      rw [hpre] at hpf hd3
      cases c with
      | s0 => exact absurd rfl hc0
      | s1 =>
        simp [dangerStep] at hpf
      | s2 =>
        have h1 : (adRun 0 0 [s2]).2 = 1 := by
          simp [adRun, adStep, dangerStep, scanMid, flipSym]
        rw [h1] at hd3
        exact absurd hd3 (by decide)
    · obtain ⟨c0, c1, hpre⟩ : ∃ c0 c1, pre = [c0, c1] := by
        cases pre with
        | nil =>
          simp only [List.length_nil] at hlen'
          omega
        | cons c0 tl =>
          cases tl with
          | nil =>
            simp only [List.length_cons, List.length_nil] at hlen'
            omega
          | cons c1 tl =>
            cases tl with
            | nil => exact ⟨c0, c1, rfl⟩
            | cons c2 tl2 =>
              simp only [List.length_cons] at hlen'
              omega
      have hc0 : c0 ≠ s0 := by
        apply hz
        rw [hpre]
        simp
      have hc1 : c1 ≠ s0 := by
        apply hz
        rw [hpre]
        simp
      rw [hpre] at hpf hd3 halive
      cases c0 with
      | s0 => exact absurd rfl hc0
      | s1 =>
        cases c1 with
        | s0 => exact absurd rfl hc1
        | s1 =>
          have h1 : (adRun 0 0 [s1, s1]).2 = 0 := by
            rw [adRun_one_one]
          rw [h1] at hd3
          exact absurd hd3 (by decide)
        | s2 =>
          simp [dangerStep] at hpf
      | s2 =>
        cases c1 with
        | s0 => exact absurd rfl hc1
        | s1 =>
          simp [dangerStep] at hpf
        | s2 =>
          have hstep : dangerStep (dangerStep 0 s2) s2 ≤ 2 :=
            halive [s2] s2 [] (by simp)
          simp [dangerStep] at hstep

/-- Third cell at a canonical ae=3 split with
`A[1] = s2`: if `p = p0 :: p1 :: p2 :: rest` is
alive from `0` and `scanMid (dangerStep 0 p0) p1 = s2`,
then `p0 = s1`, `p1 = s1`, `p2 = s1`, and the third
adjusted-live cell
`flipSym (scanMid (dangerStep (dangerStep 0 p0) p1) p2)`
is `s2`. The alive triples with second adjusted
cell `s2` are only `(s1, s1, s1)`: `(s2, s2, _)` dies
at the second cell and `(s1, s1, s2)` dies at the
third. -/
theorem third_cell_eq_s2_of_alive_scanMid_eq_s2 (p0 p1 p2 : Sym)
    (rest : List Sym)
    (halive : AliveFrom 0 (p0 :: p1 :: p2 :: rest))
    (hz : ∀ c ∈ p0 :: p1 :: p2 :: rest, c ≠ s0)
    (hscan : scanMid (dangerStep 0 p0) p1 = s2) :
    p0 = s1 ∧ p1 = s1 ∧ p2 = s1 ∧
      flipSym (scanMid (dangerStep (dangerStep 0 p0) p1) p2) = s2 := by
  have hp0 : p0 ≠ s0 := hz p0 (by simp)
  have hp1 : p1 ≠ s0 := hz p1 (by simp)
  have hp2 : p2 ≠ s0 := hz p2 (by simp)
  have hstep1 : dangerStep 0 p0 ≤ 2 := halive [] p0 (p1 :: p2 :: rest) (by simp)
  have hstep2 : dangerStep (dangerStep 0 p0) p1 ≤ 2 :=
    halive [p0] p1 (p2 :: rest) (by simp)
  have hstep3 : dangerStep (dangerStep (dangerStep 0 p0) p1) p2 ≤ 2 :=
    halive [p0, p1] p2 rest (by simp)
  cases p0 with
  | s0 => exact absurd rfl hp0
  | s1 =>
    cases p1 with
    | s0 => exact absurd rfl hp1
    | s1 =>
      cases p2 with
      | s0 => exact absurd rfl hp2
      | s1 => exact ⟨rfl, rfl, rfl, by decide⟩
      | s2 =>
        simp [dangerStep] at hstep3
    | s2 =>
      have hbad : flipSym s2 = s2 := hscan
      simp [flipSym] at hbad
  | s2 =>
    cases p1 with
    | s0 => exact absurd rfl hp1
    | s1 =>
      simp [scanMid, dangerStep] at hscan
    | s2 =>
      simp [dangerStep] at hstep2

/-- First three adjusted-live cells at a
canonical ae=3 split: if `p` has length `≥ 3`,
is alive and zero-free, `A = jAdjLive init p`
splits as `pre ++ z :: post` with `3 ≤ pre.length`
and `A[1] = s2` (i.e. the second cell of `pre`
is `s2`), then `pre` begins `[s1, s2, s2]`. -/
theorem prefix_three_of_jAdjLive (p pre : List Sym) (z : Sym) (post : List Sym)
    (A : List Sym)
    (hA : A = jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p)
    (hsplit : A = pre ++ z :: post)
    (hlenpre : 3 ≤ pre.length)
    (hz : ∀ c ∈ p, c ≠ s0) (halive : AliveFrom 0 p)
    (hA1 : ∃ u, pre = s1 :: s2 :: u) :
    ∃ r, pre = s1 :: s2 :: s2 :: r := by
  obtain ⟨u, hu⟩ := hA1
  -- `p` has at least three cells (the split has
  -- length at least `3 + 1`, and `jAdjLive`
  -- preserves length).
  have hlenA : A.length = p.length := by
    rw [hA]
    exact jAdjLive_length _ _
  have hlenp : 3 ≤ p.length := by
    have h1 := congrArg List.length hsplit
    rw [hlenA] at h1
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨p0, p1, p2, rest, hp⟩ : ∃ p0 p1 p2 rest, p = p0 :: p1 :: p2 :: rest := by
    cases p with
    | nil => simp at hlenp
    | cons p0 p =>
      cases p with
      | nil => simp at hlenp
      | cons p1 p =>
        cases p with
        | nil => simp at hlenp
        | cons p2 rest => exact ⟨p0, p1, p2, rest, rfl⟩
  -- The first three cells of `A` from `jAdjLive_init`.
  have hAform : A = s1 :: flipSym (flipSym (scanMid (dangerStep 0 p0) p1)) ::
      (scanMids (dangerStep (dangerStep 0 p0) p1) (p2 :: rest)).map flipSym := by
    rw [hA, hp]
    exact jAdjLive_init p0 p1 (p2 :: rest)
  have hflip2 : ∀ c : Sym, flipSym (flipSym c) = c := by
    intro c
    cases c <;> rfl
  rw [hflip2] at hAform
  -- `A[1] = s2` gives the scanMid condition.
  have hA1eq : scanMid (dangerStep 0 p0) p1 = s2 := by
    have hpre1 : pre = s1 :: s2 :: u := hu
    have htake : A.take 2 = [s1, s2] := by
      rw [hsplit, hpre1]
      simp [List.take_append]
    rw [hAform] at htake
    have h := congrArg (fun l => l.drop 1 |>.head?) htake
    simp at h
    exact h
  have halive' : AliveFrom 0 (p0 :: p1 :: p2 :: rest) := by
    rw [← hp]
    exact halive
  have hz' : ∀ c ∈ p0 :: p1 :: p2 :: rest, c ≠ s0 := by
    intro c hc
    apply hz
    rw [hp]
    exact hc
  obtain ⟨hp0, hp1, hp2, hthird⟩ :=
    third_cell_eq_s2_of_alive_scanMid_eq_s2 p0 p1 p2 rest halive' hz' hA1eq
  -- The third cell of `A` is `s2`, and `pre` has
  -- it as its third cell since `3 ≤ pre.length`.
  have hA2 : A.take 3 = [s1, s2, s2] := by
    rw [hAform]
    simp only [scanMids, List.map_cons]
    rw [hA1eq, hthird]
    rfl
  have hpre3 : pre.take 3 = [s1, s2, s2] := by
    rw [← hA2]
    rw [hsplit]
    have htake : (pre ++ z :: post).take 3 = pre.take 3 := by
      have hlen : 3 ≤ pre.length := hlenpre
      have h := List.take_append_of_le_length (l₁ := pre) (l₂ := z :: post) (i := 3) (by omega)
      exact h
    exact htake.symm
  cases pre with
  | nil =>
    simp only [List.length_nil] at hlenpre
    omega
  | cons c0 pre1 =>
    cases pre1 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlenpre
      omega
    | cons c1 pre2 =>
      cases pre2 with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlenpre
        omega
      | cons c2 pre3 =>
        have h0 : c0 = s1 := by
          have h := congrArg List.head? hpre3
          simp at h
          exact h
        have h1 : c1 = s2 := by
          have h := congrArg (fun l => l.drop 1 |>.head?) hpre3
          simp at h
          exact h
        have h2 : c2 = s2 := by
          have h := congrArg (fun l => l.drop 2 |>.head?) hpre3
          simp at h
          exact h
        exact ⟨pre3, by rw [h0, h1, h2]⟩



/-- Combined entry computation at a canonical
ae=3 split: given the canonical split
`pre ++ z :: post` of `A = jAdjLive init p`
with `p` alive and zero-free, `pre` alive, the
split death, and outputs `o1 :: o2 :: O'`, the
entry into the region tail is `0` or `3`,
except possibly `pre = [s1, s1, s1, s2]`. The
pattern-ful branch uses the explicit
prefix-shape hypothesis `hpatful_shape`
(pattern-ful `pre` begins `[s1, s2, s2]`,
extracted by `prefix_three_of_jAdjLive` when
`A[1] = s2`); discharging it unconditionally
from minimality is the remaining glue. The
pattern-free branch uses the `[s1, s1]` start
hypothesis `hstart_free`. -/
theorem entryp_or_exceptional_of_canonical_split (p pre : List Sym) (z : Sym)
    (post : List Sym) (o1 o2 : Sym) (O' : List Sym) (x' : Sym)
    (hzp : ∀ c ∈ p, c ≠ s0)
    (halivep : AliveFrom 0 p)
    (halivepre : AliveFrom 0 pre)
    (hA : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post)
    (hdeath : dangerStep (pre.foldl dangerStep 0) z = 3)
    (hO : (scanMids 0 pre).map flipSym = o1 :: o2 :: O')
    (hpatful_shape : (adRun 0 0 pre).2 = 3 → ∃ r, pre = [s1, s2, s2] ++ r)
    (hstart_free : (adRun 0 0 pre).2 ≠ 3 → ∃ r, pre = s1 :: s1 :: r) :
    ((O' ++ [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x']).foldl
        dangerStep (dangerStep 1 (flipSym o2)) = 0 ∨
      (O' ++ [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x']).foldl
        dangerStep (dangerStep 1 (flipSym o2)) = 3) ∨
      pre = [s1, s1, s1, s2] := by
  have hzA : ∀ c ∈ pre ++ z :: post, c ≠ s0 := by
    intro c hc
    have hmem : c ∈ jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p := by
      rw [hA]
      exact hc
    exact hz_jAdjLive _ _ hzp c hmem
  have hzpre : ∀ c ∈ pre ++ [z], c ≠ s0 := by
    intro c hc
    apply hzA
    rcases List.mem_append.mp hc with h | h
    · exact List.mem_append_left _ h
    · have hcz : c = z := by simpa using h
      rw [hcz]
      exact List.mem_append_right _ (by simp)
  obtain ⟨hpf, hz2⟩ :=
    fold_two_and_z_s2_of_split_death pre z post hzA halivepre hdeath
  by_cases hpat : (adRun 0 0 pre).2 = 3
  · left
    right
    obtain ⟨r, hr⟩ := hpatful_shape hpat
    have hO' : (scanMids 0 ([s1, s2, s2] ++ r)).map flipSym = o1 :: o2 :: O' := by
      rw [← hr]
      exact hO
    have hentry := entryp_three_of_pattern_ful_one_two_two r z x' o1 o2 O'
      (by rw [← hr]; exact hpf) hz2 hO'
    rw [← hr] at hentry
    exact hentry
  · have hstart := hstart_free hpat
    rcases entryp_zero_three_of_pattern_free pre z o1 o2 O' x' hzpre halivepre
        hpat hstart hpf hz2 hO with
      hentry | hexc
    · left
      exact hentry
    · right
      exact hexc



/-- Scan outputs of a prefix: scanning the first
`n` cells of `w` from state `a` gives the first
`n` scan outputs. From `scanMids_append` with
`w.take n ++ w.drop n = w`. -/
theorem scanMids_take (a : Nat) (w : List Sym) (n : Nat) :
    scanMids a (w.take n) = (scanMids a w).take n := by
  have hsplit : w.take n ++ w.drop n = w := List.take_append_drop n w
  have h1 : scanMids a w =
      scanMids a (w.take n) ++
        scanMids ((w.take n).foldl dangerStep a) (w.drop n) := by
    have h2 := scanMids_append a (w.take n) (w.drop n)
    rw [hsplit] at h2
    exact h2
  have hlen : (scanMids a (w.take n)).length = (w.take n).length :=
    scanMids_length a _
  have hlenw : (w.take n).length = min n w.length := List.length_take
  have htake_left : (scanMids a w).take n = scanMids a (w.take n) := by
    rw [h1]
    have hle : (scanMids a (w.take n)).length ≤ n := by
      rw [hlen, hlenw]
      exact Nat.min_le_left _ _
    have hleft : (scanMids a (w.take n)).take n = scanMids a (w.take n) :=
      List.take_of_length_le hle
    have happ := List.take_append (l₁ := scanMids a (w.take n))
      (l₂ := scanMids ((w.take n).foldl dangerStep a) (w.drop n)) (i := n)
    rw [happ, hleft]
    by_cases hwn : n ≤ w.length
    · have hlen2 : (scanMids a (w.take n)).length = n := by
        rw [hlen, hlenw, Nat.min_eq_left hwn]
      rw [hlen2]
      simp
    · have hdrop : w.drop n = [] := by
        have hle2 : w.length ≤ n := by omega
        exact List.drop_eq_nil_iff.mpr hle2
      rw [hdrop]
      simp [scanMids]
  rw [htake_left]

/-- A prefix starting `[s1, s2]` is pattern-ful:
the output fold dies at the second cell
(`adRun [s1, s2] = (1, 3)`), and `3` is absorbing
in the output fold (`foldl_three`). -/
theorem pattern_ful_of_pre_one_two (pre : List Sym)
    (hstart : ∃ u, pre = s1 :: s2 :: u) :
    (adRun 0 0 pre).2 = 3 := by
  obtain ⟨u, hu⟩ := hstart
  have hsplit : adRun 0 0 pre = adRun 1 3 u := by
    rw [hu]
    simp [adRun, adStep, dangerStep, scanMid, flipSym, List.foldl_cons]
  rw [hsplit, adRun_snd]
  exact foldl_three _


/-- The `(k+1)`-th cell from a take-step: if
`k < w.length` then `w.take (k+1) = w.take k ++ [c]`
for the unique cell `c` with `w.drop k = c :: _`.
Existence form used by the joint invariant. -/
theorem take_succ_eq_append_cell (w : List Sym) (k : Nat)
    (hk : k < w.length) :
    ∃ c rest, w.take (k + 1) = w.take k ++ [c] ∧ w.drop k = c :: rest := by
  cases hdrop : w.drop k with
  | nil =>
    have h2 : (w.drop k).length = w.length - k := List.length_drop
    rw [hdrop] at h2
    simp only [List.length_nil] at h2
    omega
  | cons c rest =>
    refine ⟨c, rest, ?_, rfl⟩
    have hlen_take : (w.take k).length = k := by
      rw [List.length_take]
      rw [Nat.min_eq_left (by omega)]
    have h1 : w.take (k + 1) =
        (w.take k ++ w.drop k).take (k + 1) := by
      rw [List.take_append_drop]
    rw [h1, List.take_append, hlen_take]
    have hsub : k + 1 - k = 1 := by omega
    rw [hsub, hdrop]
    have htake_k : (w.take k).take (k + 1) = w.take k := by
      apply List.take_of_length_le
      rw [hlen_take]
      omega
    rw [htake_k]
    rfl

/-- Scan state after a take-step: folding the
`k+1` prefix equals one more danger step from
the `k` fold. -/
theorem foldl_take_succ (w : List Sym) (k : Nat) (a : Nat) (c : Sym)
    (h : w.take (k + 1) = w.take k ++ [c]) :
    (w.take (k + 1)).foldl dangerStep a = dangerStep ((w.take k).foldl dangerStep a) c := by
  rw [h, List.foldl_append]
  rfl



/-- Scan output cell from a take-step: the
`(k+1)`-th scan output of `w` from state `a`
(as a flipped cell) equals extending the scan of
the `k` prefix by `flipSym (scanMid (fold k) c)`.
-/
theorem scanMids_take_succ_append (w : List Sym) (k : Nat) (a : Nat)
    (c : Sym) (h : w.take (k + 1) = w.take k ++ [c]) :
    (scanMids a (w.take (k + 1))).map flipSym =
      (scanMids a (w.take k)).map flipSym ++
        [flipSym (scanMid ((w.take k).foldl dangerStep a) c)] := by
  rw [h, scanMids_append]
  simp [scanMids, List.map_append]

/-- One step of the output fold from a take-step. -/
theorem foldl_scanMids_take_succ (w : List Sym) (k : Nat) (a d : Nat)
    (c : Sym) (h : w.take (k + 1) = w.take k ++ [c]) :
    ((scanMids a (w.take (k + 1))).map flipSym).foldl dangerStep d =
      dangerStep (((scanMids a (w.take k)).map flipSym).foldl dangerStep d)
        (flipSym (scanMid ((w.take k).foldl dangerStep a) c)) := by
  rw [scanMids_take_succ_append w k a c h, List.foldl_append]
  rfl



/-- Cell relation between a prefix `pre` of the
adjusted outputs `A = (scanMids 0 p).map flipSym`
and the source word `p`: the `(k+1)`-th cell of
`pre` is the flipped scan output of the
`(k+1)`-th cell of `p` scanned from the fold
state of the first `k` cells of `p`. Proved via
`take_append_drop` decompositions on both sides
of `A = pre ++ post`. -/
theorem cell_eq_flip_scanMid_of_prefix (p pre post : List Sym) (k : Nat)
    (hA : (scanMids 0 p).map flipSym = pre ++ post)
    (c x : Sym)
    (hpc : p.take (k + 1) = p.take k ++ [c])
    (hprec : pre.take (k + 1) = pre.take k ++ [x])
    (hkpre : k < pre.length) :
    x = flipSym (scanMid ((p.take k).foldl dangerStep 0) c) := by
  have hlen_pre_take : (pre.take k).length = k := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hpre_split : pre = pre.take k ++ x :: pre.drop (k + 1) := by
    have hsplit := List.take_append_drop (k + 1) pre
    rw [hprec] at hsplit
    calc pre = (pre.take k ++ [x]) ++ pre.drop (k + 1) := hsplit.symm
      _ = pre.take k ++ x :: pre.drop (k + 1) := by simp [List.append_assoc]
  have hpre_drop : pre.drop k = x :: pre.drop (k + 1) := by
    have h1 : pre.drop k = ((pre.take k).drop k) ++ (x :: pre.drop (k + 1)) := by
      have h2 : (pre.take k ++ x :: pre.drop (k + 1)).drop k =
          ((pre.take k).drop k) ++ (x :: pre.drop (k + 1)) :=
        List.drop_append_of_le_length (by omega)
      rw [← hpre_split] at h2
      exact h2
    have h6 : (pre.take k).drop k = [] :=
      List.drop_of_length_le (by omega)
    rw [h1, h6]
    rfl
  have hA_drop_head : (((scanMids 0 p).map flipSym).drop k).head? = some x := by
    rw [hA, List.drop_append_of_le_length (by omega : k ≤ pre.length), hpre_drop]
    rfl
  have hlenp : k ≤ p.length := by
    have h1len : (pre ++ post).length = ((scanMids 0 p).map flipSym).length := by
      rw [hA]
    rw [List.length_map, scanMids_length] at h1len
    simp only [List.length_append] at h1len
    omega
  have hlen_scan_take : ((scanMids 0 (p.take k)).map flipSym).length = k := by
    rw [List.length_map, scanMids_length, List.length_take, Nat.min_eq_left hlenp]
  have hscan_drop : (((scanMids 0 p).map flipSym).drop k).head? =
      some (flipSym (scanMid ((p.take k).foldl dangerStep 0) c)) := by
    have h1 : ((scanMids 0 p).map flipSym).take (k + 1) =
        (scanMids 0 (p.take (k + 1))).map flipSym := by
      rw [scanMids_take, List.map_take]
    have h2 : (scanMids 0 (p.take (k + 1))).map flipSym =
        (scanMids 0 (p.take k)).map flipSym ++
          [flipSym (scanMid ((p.take k).foldl dangerStep 0) c)] := by
      rw [hpc, scanMids_append]
      simp [scanMids, List.map_append]
    have hsplit := List.take_append_drop (k + 1) ((scanMids 0 p).map flipSym)
    rw [h1, h2] at hsplit
    have hAform : (scanMids 0 p).map flipSym =
        (scanMids 0 (p.take k)).map flipSym ++
          (flipSym (scanMid ((p.take k).foldl dangerStep 0) c) ::
            ((scanMids 0 p).map flipSym).drop (k + 1)) := by
      calc (scanMids 0 p).map flipSym =
            ((scanMids 0 (p.take k)).map flipSym ++
              [flipSym (scanMid ((p.take k).foldl dangerStep 0) c)]) ++
              ((scanMids 0 p).map flipSym).drop (k + 1) := hsplit.symm
        _ = (scanMids 0 (p.take k)).map flipSym ++
              (flipSym (scanMid ((p.take k).foldl dangerStep 0) c) ::
                ((scanMids 0 p).map flipSym).drop (k + 1)) := by
              simp [List.append_assoc]
    have hdrop_eq : ((scanMids 0 p).map flipSym).drop k =
        (((scanMids 0 (p.take k)).map flipSym).drop k) ++
          (flipSym (scanMid ((p.take k).foldl dangerStep 0) c) ::
            ((scanMids 0 p).map flipSym).drop (k + 1)) := by
      have h2 : ((scanMids 0 (p.take k)).map flipSym ++
            (flipSym (scanMid ((p.take k).foldl dangerStep 0) c) ::
              ((scanMids 0 p).map flipSym).drop (k + 1))).drop k =
          (((scanMids 0 (p.take k)).map flipSym).drop k) ++
            (flipSym (scanMid ((p.take k).foldl dangerStep 0) c) ::
              ((scanMids 0 p).map flipSym).drop (k + 1)) :=
        List.drop_append_of_le_length (by omega)
      rw [← hAform] at h2
      exact h2
    have h5 : ((scanMids 0 (p.take k)).map flipSym).drop k = [] :=
      List.drop_of_length_le (by omega)
    rw [hdrop_eq, h5]
    rfl
  rw [hA_drop_head] at hscan_drop
  simp at hscan_drop
  exact hscan_drop



/-- Dropping `length l₁ + j` cells from an append
drops `j` cells from the second list. -/
theorem drop_append_length_add (l₁ l₂ : List Sym) (j : Nat) :
    (l₁ ++ l₂).drop (l₁.length + j) = l₂.drop j := by
  induction l₁ generalizing j with
  | nil => simp
  | cons y ys ih =>
    have e : (y :: ys).length + j = (ys.length + j) + 1 := by
      rw [List.length_cons]
      omega
    rw [e, List.cons_append, List.drop_succ_cons]
    exact ih j

/-- Tail cell relation for scan outputs: the
`j`-th dropped head of `(scanMids a w).map flipSym`
is the flipped scan output of the `(j+1)`-th cell
of `w` scanned from the fold of the first `j`
cells. -/
theorem scanMids_drop_head (a : Nat) (w : List Sym) (j : Nat) (c : Sym)
    (hw : w.take (j + 1) = w.take j ++ [c]) :
    (((scanMids a w).map flipSym).drop j).head? =
      some (flipSym (scanMid ((w.take j).foldl dangerStep a) c)) := by
  have hlenj : (w.take j).length = j := by
    have h1 : (w.take (j + 1)).length = (w.take j ++ [c]).length := by rw [hw]
    have h2 : (w.take (j + 1)).length = min (j + 1) w.length := List.length_take
    have h3 : (w.take j ++ [c]).length = (w.take j).length + 1 := by simp
    have h4 : (w.take j).length = min j w.length := List.length_take
    omega
  have hlen : ((scanMids a (w.take j)).map flipSym).length = j := by
    rw [List.length_map, scanMids_length, hlenj]
  have hmap_take : ((scanMids a w).map flipSym).take (j + 1) =
      (scanMids a (w.take (j + 1))).map flipSym := by
    rw [← List.map_take]
    have htmp := scanMids_take a w (j + 1)
    rw [htmp]
  have h2 : (scanMids a (w.take (j + 1))).map flipSym =
      (scanMids a (w.take j)).map flipSym ++
        [flipSym (scanMid ((w.take j).foldl dangerStep a) c)] := by
    rw [hw, scanMids_append]
    simp [scanMids, List.map_append]
  have hsplit := List.take_append_drop (j + 1) ((scanMids a w).map flipSym)
  rw [hmap_take, h2] at hsplit
  have hAform : (scanMids a w).map flipSym =
      (scanMids a (w.take j)).map flipSym ++
        (flipSym (scanMid ((w.take j).foldl dangerStep a) c) ::
          ((scanMids a w).map flipSym).drop (j + 1)) := by
    calc (scanMids a w).map flipSym =
          ((scanMids a (w.take j)).map flipSym ++
            [flipSym (scanMid ((w.take j).foldl dangerStep a) c)]) ++
            ((scanMids a w).map flipSym).drop (j + 1) := hsplit.symm
      _ = (scanMids a (w.take j)).map flipSym ++
            (flipSym (scanMid ((w.take j).foldl dangerStep a) c) ::
              ((scanMids a w).map flipSym).drop (j + 1)) := by
            simp [List.append_assoc]
  have hdrop_eq : ((scanMids a w).map flipSym).drop j =
      (((scanMids a (w.take j)).map flipSym).drop j) ++
        (flipSym (scanMid ((w.take j).foldl dangerStep a) c) ::
          ((scanMids a w).map flipSym).drop (j + 1)) := by
    have htmp : ((scanMids a (w.take j)).map flipSym ++
          (flipSym (scanMid ((w.take j).foldl dangerStep a) c) ::
            ((scanMids a w).map flipSym).drop (j + 1))).drop j =
        (((scanMids a (w.take j)).map flipSym).drop j) ++
          (flipSym (scanMid ((w.take j).foldl dangerStep a) c) ::
            ((scanMids a w).map flipSym).drop (j + 1)) :=
      List.drop_append_of_le_length (by omega)
    rw [← hAform] at htmp
    exact htmp
  have hdropj : ((scanMids a (w.take j)).map flipSym).drop j = [] :=
    List.drop_of_length_le (by omega)
  rw [hdrop_eq, hdropj]
  rfl



/-- First two cells of a canonical split prefix:
from `jAdjLive_init` the first two adjusted-live
cells are `s1` and `flipSym (flipSym (scanMid
(dangerStep 0 p0) p1))`, hence `scanMid
(dangerStep 0 p0) p1`; a split prefix of length
at least two inherits them. -/
theorem split_pre_take_two (p pre : List Sym) (z : Sym) (post : List Sym)
    (p0 p1 : Sym) (rest : List Sym) (hp : p = p0 :: p1 :: rest)
    (hA : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post)
    (hlen2 : 2 ≤ pre.length) :
    pre.take 2 = [s1, scanMid (dangerStep 0 p0) p1] := by
  have hAform : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p =
      s1 :: flipSym (flipSym (scanMid (dangerStep 0 p0) p1)) ::
        (scanMids (dangerStep (dangerStep 0 p0) p1) rest).map flipSym := by
    rw [hp]
    exact jAdjLive_init p0 p1 rest
  have hff : flipSym (flipSym (scanMid (dangerStep 0 p0) p1)) =
      scanMid (dangerStep 0 p0) p1 := by
    cases scanMid (dangerStep 0 p0) p1 <;> rfl
  rw [hff] at hAform
  have htake : (pre ++ z :: post).take 2 = pre.take 2 :=
    List.take_append_of_le_length (by omega)
  rw [← htake, ← hA, hAform]
  rfl

/-- A word of length at least two with a known
first two cells has that cons-cons form. -/
theorem eq_cons_cons_of_take_two (pre : List Sym) (c0 c1 : Sym)
    (h : pre.take 2 = [c0, c1]) (hlen : 2 ≤ pre.length) :
    ∃ r, pre = c0 :: c1 :: r := by
  cases pre with
  | nil =>
    simp only [List.length_nil] at hlen
    omega
  | cons d0 pre1 =>
    cases pre1 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons d1 pre2 =>
      have hh : ([d0, d1] : List Sym) = [c0, c1] := h
      simp only [List.cons.injEq] at hh
      obtain ⟨h0, h1, -⟩ := hh
      exact ⟨pre2, by rw [h0, h1]⟩

/-- `A[1] = s2` branch, discharged: if the
canonical split prefix begins `[s1, s2]`, then
the entry into the region tail is `3`. Chain:
`s1 :: s2 :: u` is pattern-ful
(`pattern_ful_of_pre_one_two`), hence
`3 ≤ pre.length` (`three_le_length_of_pattern_ful_fold_two`),
hence `pre` begins `[s1, s2, s2]`
(`prefix_three_of_jAdjLive`), and the pattern-ful
computation gives `fOp = 3` and a dead entry
(`entryp_three_of_pattern_ful_one_two_two`). -/
theorem entryp_three_of_split_A1_s2 (p pre : List Sym) (z x' : Sym)
    (post : List Sym) (o1 o2 : Sym) (O' : List Sym)
    (hz : ∀ c ∈ p, c ≠ s0) (halive : AliveFrom 0 p)
    (halivepre : AliveFrom 0 pre)
    (hA : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ z :: post)
    (hA1s2 : ∃ u, pre = s1 :: s2 :: u)
    (hdeath : dangerStep (pre.foldl dangerStep 0) z = 3)
    (hO : (scanMids 0 pre).map flipSym = o1 :: o2 :: O') :
    (O' ++ [flipSym (scanLast (pre.foldl dangerStep 0) z), flipSym x']).foldl
      dangerStep (dangerStep 1 (flipSym o2)) = 3 := by
  have hzpreA : ∀ c ∈ pre ++ z :: post, c ≠ s0 := by
    intro c hc
    have hmem : c ∈ jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p := by
      rw [hA]
      exact hc
    exact hz_jAdjLive _ _ hz c hmem
  have hzpre : ∀ c ∈ pre, c ≠ s0 := by
    intro c hc
    exact hzpreA c (List.mem_append_left _ hc)
  obtain ⟨hpf, hz2⟩ :=
    fold_two_and_z_s2_of_split_death pre z post hzpreA halivepre hdeath
  have hd3 : (adRun 0 0 pre).2 = 3 := pattern_ful_of_pre_one_two pre hA1s2
  have hlen3 : 3 ≤ pre.length :=
    three_le_length_of_pattern_ful_fold_two pre hzpre halivepre hd3 hpf
  obtain ⟨r, hr⟩ :=
    prefix_three_of_jAdjLive p pre z post _ rfl hA hlen3 hz halive hA1s2
  have hrc : pre = s1 :: s2 :: s2 :: r := hr
  have hpf' : ([s1, s2, s2] ++ r).foldl dangerStep 0 = 2 := by
    show (s1 :: s2 :: s2 :: r).foldl dangerStep 0 = 2
    rw [← hrc]
    exact hpf
  have hO' : (scanMids 0 ([s1, s2, s2] ++ r)).map flipSym = o1 :: o2 :: O' := by
    show (scanMids 0 (s1 :: s2 :: s2 :: r)).map flipSym = o1 :: o2 :: O'
    rw [← hrc]
    exact hO
  have hentry := entryp_three_of_pattern_ful_one_two_two r z x' o1 o2 O' hpf' hz2 hO'
  rw [hrc]
  exact hentry




/-- `jAdjLive` from the initial state decomposes into
its two special first cells plus the tail of the
plain scan outputs: only the first two cells of the
adjusted-live word differ from
`(scanMids 0 p).map flipSym`, and from index `2`
onward the two agree. -/
theorem adjLive_two_cells_append (p0 p1 : Sym) (rest : List Sym) :
    jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (p0 :: p1 :: rest) =
      [s1, scanMid (dangerStep 0 p0) p1] ++
        ((scanMids 0 (p0 :: p1 :: rest)).map flipSym).drop 2 := by
  have hinit := jAdjLive_init p0 p1 rest
  have hff : flipSym (flipSym (scanMid (dangerStep 0 p0) p1)) =
      scanMid (dangerStep 0 p0) p1 := by
    cases scanMid (dangerStep 0 p0) p1 <;> rfl
  rw [hff] at hinit
  have hscan : (scanMids 0 (p0 :: p1 :: rest)).map flipSym =
      flipSym (scanMid 0 p0) ::
        flipSym (scanMid (dangerStep 0 p0) p1) ::
          (scanMids (dangerStep (dangerStep 0 p0) p1) rest).map flipSym := rfl
  rw [hinit, hscan]
  rfl

/-- Joint adjusted-live invariant: consuming the cells
of a prefix `w` of the scan outputs of `rest` from
state `ap`, while tracking the danger state `ap` of
the source word and the danger/output states `aa`,
`d` of the consumed prefix, the triple `(ap, aa, d)`
stays in `{(0,2,0), (1,2,0), (2,0,2)}` as long as
both sources stay alive. In particular the output
fold is never `3`: the prefix is pattern-free. The
live transitions are `s2` from `(0,2,0)`/`(1,2,0)`
to `(2,0,2)` and `s1` from `(2,0,2)` to `(0,2,0)`;
every other transition kills one of the two words. -/
theorem adj_inv_aux (ap aa d : Nat) (rest w tail : List Sym)
    (hS : (ap = 0 ∧ aa = 2 ∧ d = 0) ∨ (ap = 1 ∧ aa = 2 ∧ d = 0) ∨
      (ap = 2 ∧ aa = 0 ∧ d = 2))
    (hsplit : (scanMids ap rest).map flipSym = w ++ tail)
    (halivep : AliveFrom ap rest)
    (halivew : AliveFrom aa w) :
    ((scanMids aa w).map flipSym).foldl dangerStep d ≠ 3 := by
  induction w generalizing ap aa d rest tail with
  | nil =>
    have h0 : (scanMids aa ([] : List Sym)) = [] := rfl
    rw [h0]
    rcases hS with ⟨-, -, hd⟩ | ⟨-, -, hd⟩ | ⟨-, -, hd⟩
    · rw [hd]; decide
    · rw [hd]; decide
    · rw [hd]; decide
  | cons x w' ih =>
    have hrest : rest ≠ [] := by
      intro hnil
      rw [hnil] at hsplit
      have h0 : (scanMids ap []).map flipSym = ([] : List Sym) := rfl
      rw [h0] at hsplit
      cases hsplit
    obtain ⟨c, rest', hr⟩ : ∃ c rest', rest = c :: rest' := by
      cases rest with
      | nil => exact absurd rfl hrest
      | cons c rest' => exact ⟨c, rest', rfl⟩
    rw [hr] at hsplit halivep
    have hhead : (scanMids ap (c :: rest')).map flipSym =
        flipSym (scanMid ap c) :: (scanMids (dangerStep ap c) rest').map flipSym := rfl
    have hx : x = flipSym (scanMid ap c) := by
      have h1 : flipSym (scanMid ap c) :: (scanMids (dangerStep ap c) rest').map flipSym =
          x :: (w' ++ tail) := by
        rw [← hhead]
        exact hsplit
      have h2 := h1
      simp only [List.cons.injEq] at h2
      exact h2.1.symm
    have hsplit' : (scanMids (dangerStep ap c) rest').map flipSym = w' ++ tail := by
      have h1 : flipSym (scanMid ap c) :: (scanMids (dangerStep ap c) rest').map flipSym =
          x :: (w' ++ tail) := by
        rw [← hhead]
        exact hsplit
      have h2 := h1
      simp only [List.cons.injEq] at h2
      exact h2.2
    obtain ⟨hstep_p, halivep'⟩ := aliveFrom_cons_inv ap c rest' halivep
    obtain ⟨hstep_w, halivew'⟩ := aliveFrom_cons_inv aa x w' halivew
    have hnew_of : ∀ (ap aa d : Nat) (c x : Sym),
        (ap = 0 ∧ aa = 2 ∧ d = 0) ∨ (ap = 1 ∧ aa = 2 ∧ d = 0) ∨
          (ap = 2 ∧ aa = 0 ∧ d = 2) →
        x = flipSym (scanMid ap c) →
        dangerStep ap c ≤ 2 → dangerStep aa x ≤ 2 →
        (dangerStep ap c = 0 ∧ dangerStep aa x = 2 ∧
            dangerStep d (flipSym (scanMid aa x)) = 0) ∨
          (dangerStep ap c = 1 ∧ dangerStep aa x = 2 ∧
            dangerStep d (flipSym (scanMid aa x)) = 0) ∨
          (dangerStep ap c = 2 ∧ dangerStep aa x = 0 ∧
            dangerStep d (flipSym (scanMid aa x)) = 2) := by
      intro ap aa d c x hS3 hx3 hsp hsw
      rcases hS3 with ⟨hap, haa, hd⟩ | ⟨hap, haa, hd⟩ | ⟨hap, haa, hd⟩
      · rw [hx3] at hsw
        rw [hap] at hsp hsw
        rw [haa] at hsw
        rw [hx3, hap, haa, hd]
        cases c with
        | s0 => simp [dangerStep] at hsp
        | s1 => simp [dangerStep, scanMid, flipSym] at hsw
        | s2 => decide
      · rw [hx3] at hsw
        rw [hap] at hsp hsw
        rw [haa] at hsw
        rw [hx3, hap, haa, hd]
        cases c with
        | s0 => simp [dangerStep] at hsp
        | s1 => decide
        | s2 => simp [dangerStep, scanMid, flipSym] at hsw
      · rw [hx3] at hsw
        rw [hap] at hsp hsw
        rw [haa] at hsw
        rw [hx3, hap, haa, hd]
        cases c with
        | s0 => simp [dangerStep] at hsp
        | s1 => decide
        | s2 => simp [dangerStep] at hsp
    have hgoal : ((scanMids (dangerStep aa x) w').map flipSym).foldl dangerStep
        (dangerStep d (flipSym (scanMid aa x))) ≠ 3 :=
      ih (dangerStep ap c) (dangerStep aa x)
        (dangerStep d (flipSym (scanMid aa x))) rest' tail
        (hnew_of ap aa d c x hS hx hstep_p hstep_w) hsplit' halivep' halivew'
    have hfold : ((scanMids aa (x :: w')).map flipSym).foldl dangerStep d =
        ((scanMids (dangerStep aa x) w').map flipSym).foldl dangerStep
          (dangerStep d (flipSym (scanMid aa x))) := rfl
    rw [hfold]
    exact hgoal



/-- `A[1] = s1` branch is pattern-free: if `pre`
begins `[s1, s1]` and is a prefix of
`jAdjLive init p` with `p` alive, then the output
fold of `pre` is never `3`. `pre[1] = A[1]` pins
`scanMid (dangerStep 0 p0) p1 = s1`, which forces
`p` to start `[s1, s2]` or `[s2, s1]`, so the tail
scan starts in state `1` or `0`; with the prefix
scan state `2` and output fold `0` that is exactly
the initial invariant state of `adj_inv_aux`, whose
three-state invariant then keeps the output fold
away from `3`. -/
theorem pattern_free_of_adjLive_A1_s1 (p pre : List Sym)
    (hzp : ∀ c ∈ p, c ≠ s0)
    (halivep : AliveFrom 0 p)
    (halivepre : AliveFrom 0 pre)
    (hsplit : ∃ post, jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p = pre ++ post)
    (hpre2 : ∃ u, pre = s1 :: s1 :: u) :
    (adRun 0 0 pre).2 ≠ 3 := by
  obtain ⟨post, hpost⟩ := hsplit
  obtain ⟨u, hu⟩ := hpre2
  have hlenA : (jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) p).length = p.length :=
    jAdjLive_length _ _
  have hlen2 : 2 ≤ p.length := by
    have h1 := congrArg List.length hpost
    rw [hlenA, hu] at h1
    simp only [List.length_append, List.length_cons] at h1
    omega
  obtain ⟨p0, p1, rest, hp⟩ : ∃ p0 p1 rest, p = p0 :: p1 :: rest := by
    cases p with
    | nil => simp at hlen2
    | cons p0 p =>
      cases p with
      | nil => simp at hlen2
      | cons p1 rest => exact ⟨p0, p1, rest, rfl⟩
  have hAform : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (p0 :: p1 :: rest) =
      [s1, scanMid (dangerStep 0 p0) p1] ++
        ((scanMids 0 (p0 :: p1 :: rest)).map flipSym).drop 2 :=
    adjLive_two_cells_append p0 p1 rest
  have hpost' : jAdjLive (0, 0, 0, 0, 0, 0, false, 0, 0) (p0 :: p1 :: rest) =
      s1 :: s1 :: (u ++ post) := by
    rw [← hp]
    rw [hpost, hu]
    rfl
  have hcons : [s1, scanMid (dangerStep 0 p0) p1] ++
      ((scanMids 0 (p0 :: p1 :: rest)).map flipSym).drop 2 =
      s1 :: s1 :: (u ++ post) := by
    rw [← hAform]
    exact hpost'
  have hm : scanMid (dangerStep 0 p0) p1 = s1 := by
    have h := congrArg (fun l => (l.drop 1).head?) hcons
    simp at h
    exact h
  have htail : ((scanMids 0 (p0 :: p1 :: rest)).map flipSym).drop 2 = u ++ post := by
    have h := congrArg (fun l => l.drop 2) hcons
    simpa using h
  have hp0 : p0 ≠ s0 := hzp p0 (by rw [hp]; simp)
  have hp1 : p1 ≠ s0 := hzp p1 (by rw [hp]; simp)
  have ha2 : dangerStep (dangerStep 0 p0) p1 = 0 ∨
      dangerStep (dangerStep 0 p0) p1 = 1 := by
    cases p0 with
    | s0 => exact absurd rfl hp0
    | s1 =>
      cases p1 with
      | s0 => exact absurd rfl hp1
      | s1 => simp [dangerStep, scanMid, flipSym] at hm
      | s2 => exact Or.inr rfl
    | s2 =>
      cases p1 with
      | s0 => exact absurd rfl hp1
      | s1 => exact Or.inl rfl
      | s2 => simp [dangerStep, scanMid, flipSym] at hm
  have haliveRest : AliveFrom (dangerStep (dangerStep 0 p0) p1) rest := by
    have h := halivep
    rw [hp] at h
    obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 p0 (p1 :: rest) h
    obtain ⟨-, h2⟩ := aliveFrom_cons_inv _ p1 rest h1
    exact h2
  have haliveu : AliveFrom 2 u := by
    have h := halivepre
    rw [hu] at h
    obtain ⟨-, h1⟩ := aliveFrom_cons_inv 0 s1 (s1 :: u) h
    obtain ⟨-, h2⟩ := aliveFrom_cons_inv _ s1 u h1
    have e1 : dangerStep 0 s1 = 1 := rfl
    have e2 : dangerStep 1 s1 = 2 := rfl
    rw [e1] at h2
    rw [e2] at h2
    exact h2
  have hS : (dangerStep (dangerStep 0 p0) p1 = 0 ∧ 2 = 2 ∧ 0 = 0) ∨
      (dangerStep (dangerStep 0 p0) p1 = 1 ∧ 2 = 2 ∧ 0 = 0) ∨
      (dangerStep (dangerStep 0 p0) p1 = 2 ∧ 2 = 0 ∧ 0 = 2) := by
    rcases ha2 with h0 | h1
    · exact Or.inl ⟨h0, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, rfl, rfl⟩)
  have hkey := adj_inv_aux (dangerStep (dangerStep 0 p0) p1) 2 0 rest u post
    hS htail haliveRest haliveu
  have hout : (adRun 0 0 pre).2 = ((scanMids 2 u).map flipSym).foldl dangerStep 0 := by
    rw [adRun_snd, hu]
    have hsc : scanMids 0 (s1 :: s1 :: u) = [s1, s2] ++ scanMids 2 u := rfl
    rw [hsc, List.map_append, List.foldl_append]
    rfl
  rw [hout]
  exact hkey


end WilyCoyote.Solved
