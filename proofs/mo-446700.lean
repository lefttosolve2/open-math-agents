import OMAStatements.S_mo_446700
open MulAction OMA.S_mo_446700

theorem OMA.solution : type_of% @OMA.S_mo_446700.main := by
  intro G F P E B _ _ _ _ _ _ _ R q π b p x₀ H g cq inj proj rel stab
  refine ⟨?_, ?_, ?_⟩
  · intro γ start finish
    let L : C(unitInterval × F,E) :=
      ⟨fun z => q (γ z.1) z.2,
        cq.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    refine ⟨L, ?_, fun _ _ => proj _ _, ?_⟩
    · intro x
      change q (γ 0) x = q p x
      rw [start]
    · intro x y
      change q (γ 1) x = q p y ↔ _
      rw [finish, rel, inj.eq_iff]
  · rw [← stab, mem_stabilizer_iff]
    rfl
  · intro h δ d₀ d₁
    let K : (translate (F := F) g).Homotopy (translate h) :=
      { toFun := fun z => δ z.1 • z.2
        continuous_toFun := (δ.continuous.comp continuous_fst).smul continuous_snd
        map_zero_left := fun x => by change δ 0 • x = g • x; rw [d₀]
        map_one_left := fun x => by change δ 1 • x = h • x; rw [d₁] }
    refine ⟨K, fun inside t => ?_⟩
    exact mem_stabilizer_iff.mp (by rw [stab]; exact inside t : δ t ∈ stabilizer G x₀)
