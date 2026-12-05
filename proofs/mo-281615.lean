import OMAStatements.S_mo_281615

namespace OMA.P_mo_281615

open scoped unitInterval

private lemma path_snd_const {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (r : C(I, V × Z)) (t₁ t₂ : I) :
    (r t₁).2 = (r t₂).2 := by
  have hpre : IsPreconnected (Set.range fun t : I => (r t).2) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (continuous_snd.comp r.continuous).continuousOn
  have hsub : (Set.range fun t : I => (r t).2).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hpre
  exact hsub ⟨t₁, rfl⟩ ⟨t₂, rfl⟩

end OMA.P_mo_281615

open scoped unitInterval

/-- Proof of MathOverflow 281615: for `X = V × Z` with `V` a real normed space and `Z`
totally disconnected, paths stay in a single `Z`-slice and endpoint perturbations in `V`
lift continuously by affine interpolation on `[0, 1]`, so endpoint evaluation is open onto
its image. -/
theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _ U hU
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨p, hpU, rfl⟩
  let z : Z := (p 0).2
  let p₁ : C(I, V) := ⟨fun t => (p t).1, continuous_fst.comp p.continuous⟩
  let Φ : C(I, V) × Z → C(I, V × Z) :=
    fun qz => ⟨fun t => (qz.1 t, qz.2), qz.1.continuous.prodMk continuous_const⟩
  have hΦ_cont : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
    have heval : Continuous (fun a : (C(I, V) × Z) × I => a.1.1 a.2) :=
      continuous_eval.comp (continuous_fst.prodMap continuous_id)
    exact heval.prodMk (continuous_snd.comp continuous_fst)
  have hp_eq : Φ (p₁, z) = p := by
    ext t
    · rfl
    · exact OMA.P_mo_281615.path_snd_const p 0 t
  have hpre1 : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ_cont
  have hp1z_mem : (p₁, z) ∈ Φ ⁻¹' U := by
    change Φ (p₁, z) ∈ U
    rwa [hp_eq]
  rcases isOpen_prod_iff.mp hpre1 p₁ z hp1z_mem with ⟨U₁, O, hU₁, hO, hp₁U₁, hzO, hU₁O⟩
  let Ψ : V × V → C(I, V) := fun vv =>
    ⟨fun t => p₁ t + (1 - (t : ℝ)) • (vv.1 - p₁ 0) + (t : ℝ) • (vv.2 - p₁ 1),
      (p₁.continuous.add
        ((continuous_const.sub continuous_subtype_val).smul continuous_const)).add
        (continuous_subtype_val.smul continuous_const)⟩
  have hΨ_cont : Continuous Ψ := by
    refine ContinuousMap.continuous_of_continuous_uncurry Ψ ?_
    have hp1_t : Continuous (fun a : (V × V) × I => p₁ a.2) := p₁.continuous.comp continuous_snd
    have ht : Continuous (fun a : (V × V) × I => (a.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hv0 : Continuous (fun a : (V × V) × I => a.1.1 - p₁ 0) :=
      (continuous_fst.comp continuous_fst).sub continuous_const
    have hv1 : Continuous (fun a : (V × V) × I => a.1.2 - p₁ 1) :=
      (continuous_snd.comp continuous_fst).sub continuous_const
    exact (hp1_t.add ((continuous_const.sub ht).smul hv0)).add (ht.smul hv1)
  have hΨ_eq : Ψ (p₁ 0, p₁ 1) = p₁ := by
    ext t
    simp [Ψ]
  have hpre2 : IsOpen (Ψ ⁻¹' U₁) := hU₁.preimage hΨ_cont
  have hp01_mem : (p₁ 0, p₁ 1) ∈ Ψ ⁻¹' U₁ := by
    change Ψ (p₁ 0, p₁ 1) ∈ U₁
    rwa [hΨ_eq]
  rcases isOpen_prod_iff.mp hpre2 (p₁ 0) (p₁ 1) hp01_mem with
    ⟨B₀, B₁, hB₀, hB₁, hp0B₀, hp1B₁, hB₀B₁⟩
  let W : Set ((V × Z) × (V × Z)) := (B₀ ×ˢ O) ×ˢ (B₁ ×ˢ O)
  have hW_open : IsOpen W := (hB₀.prod hO).prod (hB₁.prod hO)
  refine ⟨Subtype.val ⁻¹' W, ?_, hW_open.preimage continuous_subtype_val, ?_⟩
  · rintro ⟨_, r, rfl⟩ hyW
    rcases hyW with ⟨⟨hv₀, hz₀⟩, ⟨hv₁, _⟩⟩
    have hz_eq : (r 0).2 = (r 1).2 := OMA.P_mo_281615.path_snd_const r 0 1
    let q : C(I, V × Z) := Φ (Ψ ((r 0).1, (r 1).1), (r 0).2)
    have hq_mem : q ∈ U := hU₁O (Set.mk_mem_prod (hB₀B₁ (Set.mk_mem_prod hv₀ hv₁)) hz₀)
    refine ⟨q, hq_mem, Subtype.ext ?_⟩
    ext <;> simp [q, Φ, Ψ, OMA.S_mo_281615.endpoints, hz_eq]
  · refine ⟨⟨hp0B₀, hzO⟩, ⟨hp1B₁, ?_⟩⟩
    exact (OMA.P_mo_281615.path_snd_const p 0 1) ▸ hzO
