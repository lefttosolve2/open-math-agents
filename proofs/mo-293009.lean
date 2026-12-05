import OMAStatements.S_mo_293009

namespace OMA.P_mo_293009
open OMA.S_mo_293009

theorem solution : ∀ (A V : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [IsSimpleModule A V] [FiniteDimensional ℂ V], Module.finrank ℂ V = 1 := by
  intro A V _ _ _ _ _ _ _ _
  have hnt : Nontrivial V := IsSimpleModule.nontrivial A V
  have hscalar : ∀ a : A, ∃ c : ℂ, ∀ v : V, a • v = c • v := by
    intro a
    let f : V →ₗ[ℂ] V := {
      toFun := fun v => a • v
      map_add' := smul_add a
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        calc a • (c • v) = a • ((algebraMap ℂ A c) • v) := by rw [algebraMap_smul]
          _ = (a * algebraMap ℂ A c) • v := (mul_smul _ _ _).symm
          _ = (algebraMap ℂ A c * a) • v := by rw [mul_comm]
          _ = (algebraMap ℂ A c) • (a • v) := mul_smul _ _ _
          _ = c • (a • v) := algebraMap_smul A c (a • v)
    }
    have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    let K : Submodule A V := {
      carrier := {v : V | a • v = c • v}
      add_mem' := fun hv hw => by simp only [Set.mem_ofPred_eq] at hv hw ⊢; rw [smul_add, smul_add, hv, hw]
      zero_mem' := by simp
      smul_mem' := fun b v hv => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        calc a • (b • v) = (a * b) • v := (mul_smul a b v).symm
          _ = (b * a) • v := by rw [mul_comm]
          _ = b • (a • v) := mul_smul b a v
          _ = b • (c • v) := by rw [hv]
          _ = b • ((algebraMap ℂ A c) • v) := by rw [algebraMap_smul]
          _ = (b * algebraMap ℂ A c) • v := (mul_smul _ _ _).symm
          _ = (algebraMap ℂ A c * b) • v := by rw [mul_comm]
          _ = (algebraMap ℂ A c) • (b • v) := mul_smul _ _ _
          _ = c • (b • v) := algebraMap_smul A c (b • v)
    }
    have hKne : K ≠ ⊥ := by
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
      intro hbot
      apply hv_ne
      have hvK : v ∈ K := by
        simpa [K, Module.End.mem_eigenspace_iff, f] using hv_mem
      rw [hbot, Submodule.mem_bot] at hvK
      exact hvK
    have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hKne
    exact ⟨c, fun v => by have hv : v ∈ K := by rw [hKtop]; trivial
                          simpa [K] using hv⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let L : Submodule A V := {
    carrier := Submodule.span ℂ ({v₀} : Set V)
    add_mem' := fun hx hy => Submodule.add_mem _ hx hy
    zero_mem' := Submodule.zero_mem _
    smul_mem' := fun a x hx => by
      obtain ⟨c, hc⟩ := hscalar a
      rw [hc x]
      exact Submodule.smul_mem _ c hx
  }
  have hLne : L ≠ ⊥ := by
    intro hbot
    apply hv₀
    have hvL : v₀ ∈ L := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hvL
    exact hvL
  have hLtop : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hLne
  have hspan : Submodule.span ℂ ({v₀} : Set V) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have : v ∈ L := by rw [hLtop]; trivial
    exact this
  rw [← finrank_top ℂ V, ← hspan]
  exact finrank_span_singleton hv₀

end OMA.P_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := OMA.P_mo_293009.solution
