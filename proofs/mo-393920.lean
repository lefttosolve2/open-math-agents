import OMAStatements.S_mo_393920

open OMA.S_mo_393920

theorem OMA.solution : type_of% @OMA.S_mo_393920.main := by
  constructor
  · intro G _ _ _ f
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : G × G => f (p.1⁻¹ * p.2))
    exact f.continuous.comp (continuous_fst.inv.mul continuous_snd)
  · intro G _ _ _ _
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (G × C(G, ℂ)) × G => p.1.2 (p.1.1⁻¹ * p.2))
    exact continuous_fst.snd.eval (continuous_fst.fst.inv.mul continuous_snd)
