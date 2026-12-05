import OMAStatements.S_mo_415321

open Set Topology
open OMA.S_mo_415321

theorem OMA.solution : type_of% @OMA.S_mo_415321.main := by
  intro Γ V hV h1 hΓ U e he x
  let : ContinuousMul Rotation := ⟨
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hinv : Continuous (fun a : Rotation => a⁻¹) := by
    apply Continuous.subtype_mk
    change Continuous (fun a : Rotation => star (a : Matrix (Fin 3) (Fin 3) ℝ))
    fun_prop
  have hf : Continuous (fun p : U × U => (e p.1)⁻¹ * e p.2) :=
    (hinv.comp (he.continuous.comp continuous_fst)).mul
      (he.continuous.comp continuous_snd)
  have hn : (fun p : U × U => (e p.1)⁻¹ * e p.2) ⁻¹' V ∈ 𝓝 (x, x) :=
    (hV.preimage hf).mem_nhds (by simpa using h1)
  rw [Metric.mem_nhds_iff] at hn
  obtain ⟨r, hr, hball⟩ := hn
  have hpair (y z : Metric.ball x r) : (e y.val)⁻¹ * e z.val ∈ V := by
    apply @hball (y.val, z.val)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨y.property, z.property⟩
  refine ⟨r, hr, hpair, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact QuotientGroup.continuous_mk.comp (he.continuous.comp continuous_subtype_val)
  · intro y z hyz
    have hm := QuotientGroup.eq.mp hyz
    have hu := hΓ _ (hpair y z) hm
    have hz : e y.val = e z.val := by
      calc
        e y.val = e y.val * 1 := (mul_one _).symm
        _ = e y.val * ((e y.val)⁻¹ * e z.val) := by rw [hu]
        _ = e z.val := by simp [← mul_assoc]
    exact Subtype.ext (he.injective hz)
  · exact QuotientGroup.isOpenMap_coe.comp
      (he.isOpenMap.comp Metric.isOpen_ball.isOpenMap_subtype_val)
