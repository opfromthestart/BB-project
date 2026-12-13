import DLBAParity.Targets

/-- If parity were constantly odd for n >= 1, the single-machine detector is
trivial: q=1, one immediate-halting machine, working on every tape length.
This proves ONLY the implication; it does not assert constant oddness. -/
theorem DLBAParity.Solved.Uniform_constant_odd_route :
    DLBAParity.Targets.Uniform_constant_odd_route := by
  intro hconst
  refine ⟨1, by decide, ?_⟩
  let M : DLBAParity.VarLen.VarDLBA 1 2 := { δ := fun _q _c => none }
  refine ⟨M, ?_⟩
  intro n hn
  constructor
  · intro _hhalt
    exact hconst n hn
  · intro _hodd
    exact DLBAParity.VarLen.HaltsFromInput.zero (by decide) M n (by
      simp [DLBAParity.VarLen.halts, DLBAParity.VarLen.step, M])
