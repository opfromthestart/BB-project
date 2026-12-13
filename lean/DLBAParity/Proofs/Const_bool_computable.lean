import DLBAParity.Targets

theorem DLBAParity.Solved.Const_bool_computable :
    DLBAParity.Targets.Const_bool_computable := by
  intro b
  cases b with
  | false =>
      refine ⟨1, by decide, ?_⟩
      let M : DLBAParity.VarLen.VarDLBA 1 2 :=
        { δ := fun _ cell =>
            match cell with
            | .leftEnd => some (⟨0, by decide⟩, .leftEnd, .right)
            | .work a => some (⟨0, by decide⟩, .work a, .right)
            | .rightEnd => some (⟨0, by decide⟩, .rightEnd, .left) }
      have loop_step : ∀ k (c : DLBAParity.VarLen.VarConfig 1 k 2),
          ∃ c', DLBAParity.VarLen.step M c c' := by
        intro k c
        by_cases h0 : c.head.val = 0
        · refine ⟨{ state := ⟨0, by decide⟩, head := ⟨1, by omega⟩, tape := c.tape }, ?_⟩
          unfold DLBAParity.VarLen.step DLBAParity.VarLen.read
            DLBAParity.VarLen.workIndex DLBAParity.VarLen.move
          dsimp [M]
          simp [h0]
        · by_cases hW : 1 ≤ c.head.val ∧ c.head.val ≤ k
          · let i : Fin k := ⟨c.head.val - 1, by omega⟩
            refine ⟨{ state := ⟨0, by decide⟩, head := ⟨c.head.val + 1, by omega⟩,
                      tape := Function.update c.tape i (c.tape i) }, ?_⟩
            unfold DLBAParity.VarLen.step DLBAParity.VarLen.read
              DLBAParity.VarLen.workIndex DLBAParity.VarLen.move
            dsimp [M, i]
            simp [hW]
          · have hpos : 1 ≤ c.head.val := by omega
            have hnotle : ¬ c.head.val ≤ k := by omega
            refine ⟨{ state := ⟨0, by decide⟩, head := ⟨c.head.val - 1, by omega⟩,
                      tape := c.tape }, ?_⟩
            unfold DLBAParity.VarLen.step DLBAParity.VarLen.read
              DLBAParity.VarLen.workIndex DLBAParity.VarLen.move
            dsimp [M]
            simp [h0, hpos, hnotle]
      refine ⟨M, ?_⟩
      intro n
      exact fun _ => by
        constructor
        · rintro ⟨t, c', hrt, hstuck⟩
          exact False.elim (hstuck (loop_step (n + 2) c'))
        · intro hfalse
          cases hfalse
  | true =>
      refine ⟨1, by decide, ?_⟩
      let M : DLBAParity.VarLen.VarDLBA 1 2 :=
        { δ := fun _ _ => none }
      refine ⟨M, ?_⟩
      intro n
      exact fun _ => by
        constructor
        · intro _
          rfl
        · intro _
          refine ⟨0, DLBAParity.VarLen.input 1 n (by decide),
            DLBAParity.VarLen.Run.zero _, ?_⟩
          simp [DLBAParity.VarLen.halts, DLBAParity.VarLen.step, M]
