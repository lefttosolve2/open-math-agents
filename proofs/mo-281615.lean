import OMAStatements.S_mo_281615

namespace OMA.P_mo_281615

open OMA.S_mo_281615
open scoped unitInterval

theorem solution :
    ∀ (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace Z] [TotallyDisconnectedSpace Z],
    IsOpenMap (fun p : C(I, V × Z) =>
      (⟨endpoints p, Set.mem_range_self p⟩ : Set.range (endpoints (X := V × Z)))) := by
  intro V Z _ _ _ _
  let F : C(I, V × Z) → Set.range (endpoints (X := V × Z)) :=
    fun p => ⟨endpoints p, Set.mem_range_self p⟩
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨y, hy_range⟩ ⟨p, hpU, hp_eq⟩
  have hp_eq' : endpoints p = y := congrArg Subtype.val hp_eq
  have hconst_snd : ∀ q : C(I, V × Z), (q 0).2 = (q 1).2 := by
    intro q
    have hconn : IsPreconnected (Set.range (fun t : I => (q t).2)) :=
      isPreconnected_univ.image (fun t : I => (q t).2)
        (continuous_snd.comp q.continuous).continuousOn |> fun h => by
          simpa [Set.image_univ] using h
    have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := Z)
      _ (Set.subset_univ _) hconn
    exact hsub ⟨0, rfl⟩ ⟨1, rfl⟩
  let Φ : (V × V × Z) → C(I, V × Z) := fun w =>
    ⟨fun t => ((p t).1 + (1 - (t : ℝ)) • (w.1 - (p 0).1) + (t : ℝ) • (w.2.1 - (p 1).1), w.2.2),
      by
        refine Continuous.prodMk ?_ continuous_const
        have h1 : Continuous (fun t : I => (p t).1) := continuous_fst.comp p.continuous
        have h2 : Continuous (fun t : I => (1 - (t : ℝ)) • (w.1 - (p 0).1)) :=
          (continuous_const.sub continuous_subtype_val).smul continuous_const
        have h3 : Continuous (fun t : I => (t : ℝ) • (w.2.1 - (p 1).1)) :=
          continuous_subtype_val.smul continuous_const
        exact (h1.add h2).add h3⟩
  have hΦ_cont : Continuous Φ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine Continuous.prodMk ?_ (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have h1 : Continuous (fun x : (V × V × Z) × I => (p x.2).1) :=
      (continuous_fst.comp p.continuous).comp continuous_snd
    have h2 : Continuous (fun x : (V × V × Z) × I =>
        (1 - (x.2 : ℝ)) • (x.1.1 - (p 0).1)) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_fst.comp continuous_fst).sub continuous_const)
    have h3 : Continuous (fun x : (V × V × Z) × I =>
        (x.2 : ℝ) • (x.1.2.1 - (p 1).1)) :=
      (continuous_subtype_val.comp continuous_snd).smul
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub continuous_const)
    exact (h1.add h2).add h3
  have hΦ_p : Φ ((p 0).1, (p 1).1, (p 0).2) = p := by
    ext t
    · simp [Φ]
    · simp only [Φ, ContinuousMap.coe_mk]
      have hconn : IsPreconnected (Set.range (fun s : I => (p s).2)) := by
        simpa [Set.image_univ] using isPreconnected_univ.image (fun s : I => (p s).2)
          (continuous_snd.comp p.continuous).continuousOn
      have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := Z)
        _ (Set.subset_univ _) hconn
      exact hsub ⟨0, rfl⟩ ⟨t, rfl⟩
  have hopen_pre : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ_cont
  have hmem_pre : ((p 0).1, (p 1).1, (p 0).2) ∈ Φ ⁻¹' U := by
    simpa [Set.mem_preimage, hΦ_p] using hpU
  rw [isOpen_prod_iff] at hopen_pre
  obtain ⟨A, BC, hA, hBC, hp0A, hp12BC, hABC⟩ := hopen_pre _ _ hmem_pre
  rw [isOpen_prod_iff] at hBC
  obtain ⟨B, C, hB, hC, hp1B, hp0C, hBC_sub⟩ := hBC _ _ hp12BC
  let W_amb : Set ((V × Z) × (V × Z)) := (A ×ˢ C) ×ˢ (B ×ˢ C)
  have hW_amb_open : IsOpen W_amb := (hA.prod hC).prod (hB.prod hC)
  let W : Set (Set.range (endpoints (X := V × Z))) := Subtype.val ⁻¹' W_amb
  refine ⟨W, ?_, hW_amb_open.preimage continuous_subtype_val, ?_⟩
  · rintro ⟨⟨⟨v₀, z₀⟩, ⟨v₁, z₁⟩⟩, ⟨q, hq⟩⟩ hmemW
    have hz_eq : z₀ = z₁ := by
      have h0 : (q 0).2 = z₀ := congrArg (fun a => a.1.2) hq
      have h1 : (q 1).2 = z₁ := congrArg (fun a => a.2.2) hq
      rw [← h0, ← h1, hconst_snd q]
    subst hz_eq
    have hv₀ : v₀ ∈ A := hmemW.1.1
    have hv₁ : v₁ ∈ B := hmemW.2.1
    have hz₀ : z₀ ∈ C := hmemW.1.2
    have hq_mem : Φ (v₀, v₁, z₀) ∈ U :=
      hABC (Set.mk_mem_prod hv₀ (hBC_sub (Set.mk_mem_prod hv₁ hz₀)))
    refine ⟨Φ (v₀, v₁, z₀), hq_mem, Subtype.ext ?_⟩
    simp [endpoints, Φ]
  · change y ∈ W_amb
    rw [← hp_eq']
    refine ⟨⟨hp0A, hp0C⟩, ⟨hp1B, ?_⟩⟩
    change (p 1).2 ∈ C
    rw [← hconst_snd p]
    exact hp0C

end OMA.P_mo_281615

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := OMA.P_mo_281615.solution
