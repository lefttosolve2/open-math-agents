import OMAStatements.S_mo_209918

open scoped InnerProductSpace Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def gramMat (W : ℂ → (H →L[ℂ] H)) {n : ℕ}
    (w v : Fin (n + 1) → H) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => ⟪w i, W z (v j)⟫_ℂ

private lemma analyticOnNhd_gramDet {U : Set ℂ} {W : ℂ → (H →L[ℂ] H)}
    (hW : AnalyticOnNhd ℂ W U) {n : ℕ} (w v : Fin (n + 1) → H) :
    AnalyticOnNhd ℂ (fun z => (gramMat W w v z).det) U := by
  have hentry : ∀ i j : Fin (n + 1),
      AnalyticOnNhd ℂ (fun z => ⟪w i, W z (v j)⟫_ℂ) U := by
    intro i j z hz
    let Φ : (H →L[ℂ] H) →L[ℂ] ℂ :=
      (innerSL ℂ (w i)).comp (ContinuousLinearMap.apply ℂ H (v j))
    have hΦ : AnalyticAt ℂ Φ (W z) := Φ.analyticAt (W z)
    exact hΦ.comp (hW z hz)
  have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      AnalyticOnNhd ℂ (fun z => (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin (n + 1), ⟪w (σ i), W z (v i)⟫_ℂ) U := by
    intro σ
    apply AnalyticOnNhd.mul analyticOnNhd_const
    have hprod := Finset.analyticOnNhd_prod (𝕜 := ℂ) Finset.univ
      (f := fun i z => ⟪w (σ i), W z (v i)⟫_ℂ) (fun i _ => hentry (σ i) i)
    convert hprod using 1
    ext z
    simp [Finset.prod_apply]
  have hsum : AnalyticOnNhd ℂ
      (fun z => ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (n + 1), ⟪w (σ i), W z (v i)⟫_ℂ) U := by
    have hs := Finset.analyticOnNhd_sum (𝕜 := ℂ) Finset.univ
      (f := fun σ z => (Equiv.Perm.sign σ : ℂ) *
        ∏ i : Fin (n + 1), ⟪w (σ i), W z (v i)⟫_ℂ) (fun σ _ => hterm σ)
    convert hs using 1
    ext z
    simp [Finset.sum_apply]
  convert hsum using 1
  ext z
  simp only [gramMat, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]

private lemma gramDet_eq_zero_of_finrank_le (W : ℂ → (H →L[ℂ] H)) (z : ℂ)
    (hfd : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)))
    {n : ℕ} (hle : Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) ≤ n)
    (w v : Fin (n + 1) → H) :
    (gramMat W w v z).det = 0 := by
  let u : Fin (n + 1) → LinearMap.range (W z : H →ₗ[ℂ] H) :=
    fun j => ⟨W z (v j), ⟨v j, rfl⟩⟩
  have hnotli : ¬ LinearIndependent ℂ u := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotli
  rcases hnotli with ⟨c, hsum, j₀, hj₀⟩
  have hsumH : ∑ j : Fin (n + 1), c j • W z (v j) = 0 := by
    have := congrArg Subtype.val hsum
    simpa [u, AddSubmonoidClass.coe_finsetSum] using this
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, ?_, ?_⟩
  · intro hc
    exact hj₀ (congrFun hc j₀)
  · ext i
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
    have hlin : ∑ j : Fin (n + 1), ⟪w i, W z (v j)⟫_ℂ * c j =
        ⟪w i, ∑ j : Fin (n + 1), c j • W z (v j)⟫_ℂ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [hlin, hsumH, inner_zero_right]

private lemma exists_gramDet_ne_zero_of_lt_finrank (W : ℂ → (H →L[ℂ] H)) (z : ℂ)
    (hfd : FiniteDimensional ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)))
    {n : ℕ} (hlt : n < Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))) :
    ∃ w v : Fin (n + 1) → H, (gramMat W w v z).det ≠ 0 := by
  let b := Module.finBasis ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))
  have hle : n + 1 ≤ Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H)) := hlt
  have hex : ∀ i : Fin (n + 1), ∃ x : H, W z x = (b (Fin.castLE hle i) : H) := by
    intro i
    exact (b (Fin.castLE hle i)).2
  choose v hv using hex
  refine ⟨fun i => W z (v i), v, ?_⟩
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨c, hcne, hmul⟩
  have hnorm : ⟪∑ i : Fin (n + 1), c i • W z (v i),
      ∑ j : Fin (n + 1), c j • W z (v j)⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_sum]
    have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply] at hi
    have hinner : ∑ j : Fin (n + 1), ⟪W z (v i), c j • W z (v j)⟫_ℂ = 0 := by
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [hinner, mul_zero]
  rw [inner_self_eq_zero] at hnorm
  have hli : LinearIndependent ℂ (fun i : Fin (n + 1) => W z (v i)) := by
    have hsub : LinearIndependent ℂ (fun i : Fin (n + 1) => b (Fin.castLE hle i)) :=
      b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    have hval : LinearIndependent ℂ
        (fun i : Fin (n + 1) => (b (Fin.castLE hle i) : H)) :=
      hsub.map' (LinearMap.range (W z : H →ₗ[ℂ] H)).subtype (Submodule.ker_subtype _)
    convert hval using 1
    ext i
    exact hv i
  rw [Fintype.linearIndependent_iff] at hli
  exact hcne (funext fun i => hli c hnorm i)

end

theorem OMA.solution : type_of% @OMA.S_mo_209918.main := by
  intro H _ _ _ U W hU_open hU_preconn hW hfd
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ h => False.elim h⟩
  let rk : ℂ → ℕ := fun z => Module.finrank ℂ (LinearMap.range (W z : H →ₗ[ℂ] H))
  let C : ℕ → Set ℂ := fun n => ({z ∈ U | n < rk z})ᶜ
  have hC_closed : ∀ n : ℕ, IsClosed (C n) := by
    intro n
    rw [isClosed_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzU, hlt⟩
    rcases exists_gramDet_ne_zero_of_lt_finrank W z (hfd z hzU) hlt with ⟨w, v, hdet⟩
    have han := analyticOnNhd_gramDet hW w v
    have hcont : ContinuousAt (fun t => (gramMat W w v t).det) z :=
      (han z hzU).continuousAt
    have hne_nhds : ∀ᶠ t in 𝓝 z, (gramMat W w v t).det ≠ 0 :=
      hcont.eventually_ne hdet
    have hU_nhds : ∀ᶠ t in 𝓝 z, t ∈ U := hU_open.mem_nhds hzU
    filter_upwards [hU_nhds, hne_nhds] with t htU htdet
    refine ⟨htU, ?_⟩
    by_contra hle
    push Not at hle
    exact htdet (gramDet_eq_zero_of_finrank_le W t (hfd t htU) hle w v)
  have hC_cover : ⋃ n : ℕ, C n = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨rk z, ?_⟩
    rintro ⟨_, hlt⟩
    exact Nat.lt_irrefl _ hlt
  have hdense : Dense (⋃ n : ℕ, interior (C n)) :=
    dense_iUnion_interior_of_closed hC_closed hC_cover
  have hnonempty : (U ∩ ⋃ n : ℕ, interior (C n)).Nonempty :=
    hdense.inter_open_nonempty U hU_open ⟨z₀, hz₀⟩
  rcases hnonempty with ⟨z₁, hz₁U, hz₁_union⟩
  rcases Set.mem_iUnion.mp hz₁_union with ⟨N, hz₁_int⟩
  refine ⟨N, fun z₂ hz₂U => ?_⟩
  by_contra hlt
  push Not at hlt
  rcases exists_gramDet_ne_zero_of_lt_finrank W z₂ (hfd z₂ hz₂U) hlt with ⟨w, v, hdet⟩
  have han := analyticOnNhd_gramDet hW w v
  have hev : (fun t => (gramMat W w v t).det) =ᶠ[𝓝 z₁] 0 := by
    have hnhds : interior (C N) ∩ U ∈ 𝓝 z₁ :=
      Filter.inter_mem (isOpen_interior.mem_nhds hz₁_int) (hU_open.mem_nhds hz₁U)
    filter_upwards [hnhds] with t ⟨ht_int, htU⟩
    have htC : t ∈ C N := interior_subset ht_int
    have hle : rk t ≤ N := by
      by_contra hgt
      push Not at hgt
      exact htC ⟨htU, hgt⟩
    exact gramDet_eq_zero_of_finrank_le W t (hfd t htU) hle w v
  have hzero : Set.EqOn (fun t => (gramMat W w v t).det) 0 U :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn hz₁U hev
  exact hdet (hzero hz₂U)
