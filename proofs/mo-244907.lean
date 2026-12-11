import OMAStatements.S_mo_244907

theorem OMA.solution : type_of% @OMA.S_mo_244907.main := by
  constructor
  · intro n ι v α hn hα htop
    let V := Fin n → ℝ
    have ⟨a, ha⟩ : ∃ a : ℝ, ∀ i, α i = a := by
      by_cases h : Nonempty ι
      · obtain ⟨i⟩ := h
        exact ⟨α i, fun j => hα j i⟩
      · exact ⟨0, fun i => (h ⟨i⟩).elim⟩
    let f : V × V →ₗ[ℝ] V :=
      LinearMap.snd ℝ V V - a • LinearMap.fst ℝ V V
    have hle : Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp [f, ha i]
    rw [htop] at hle
    have hz := hle (Submodule.mem_top : ((0, 1) : V × V) ∈ (⊤ : Submodule ℝ (V × V)))
    have hz' : (1 : V) = 0 := by simpa [f] using hz
    have := congrFun hz' (⟨0, hn⟩ : Fin n)
    exact one_ne_zero this
  · intro n ι v α a b hab ha hb
    let V := Fin n → ℝ
    let S : Submodule ℝ (V × V) := Submodule.span ℝ (Set.range fun i => (v i, α i • v i))
    change S = ⊤
    have lift_mem (t : ℝ) (ht : Submodule.span ℝ (v '' {i | α i = t}) = ⊤) (u : V) :
        (u, t • u) ∈ S := by
      let f : V →ₗ[ℝ] V × V :=
        (LinearMap.id : V →ₗ[ℝ] V).prod (t • LinearMap.id)
      change u ∈ S.comap f
      have hle : Submodule.span ℝ (v '' {i | α i = t}) ≤ S.comap f := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        change α i = t at hi
        change (v i, t • v i) ∈ S
        rw [← hi]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact hle (ht.symm ▸ Submodule.mem_top)
    have vert (u : V) : (0, u) ∈ S := by
      have hd : (0, (a - b) • u) ∈ S := by
        simpa only [Prod.mk_sub_mk, sub_self, sub_smul] using
          S.sub_mem (lift_mem a ha u) (lift_mem b hb u)
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab)] using S.smul_mem (a-b)⁻¹ hd
    apply top_unique
    rintro ⟨u, w⟩ -
    have h := S.add_mem (lift_mem a ha u) (vert (w - a • u))
    simpa using h
