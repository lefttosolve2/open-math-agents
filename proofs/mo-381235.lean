import OMAStatements.S_mo_381235
import Mathlib

open Filter
open scoped Topology

open OMA.S_mo_381235

private def geomVec (r : Set.Ioo (0 : ℝ) 1) : H :=
  ⟨fun n : ℕ => (r : ℝ) ^ n, show Memℓp (fun n : ℕ => (r : ℝ) ^ n) 2 by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    have hlt : (r : ℝ) ^ 2 < 1 := by
      have h0 : 0 < (r : ℝ) := r.2.1
      have h1 : (r : ℝ) < 1 := r.2.2
      nlinarith
    have h0 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
    have hsum := summable_geometric_of_lt_one h0 hlt
    refine hsum.congr fun n => ?_
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt r.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 n)]
    norm_num
    rw [← pow_mul, ← pow_mul, mul_comm]⟩

private lemma geomVec_apply (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (geomVec r : ℕ → ℝ) n = (r : ℝ) ^ n := rfl

private lemma geomVec_linearIndependent : LinearIndependent ℝ geomVec := by
  rw [linearIndependent_iff']
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro c hsum r hr
    by_cases hs : s.Nonempty
    · let r₀ := s.max' hs
      have hr₀_mem : r₀ ∈ s := Finset.max'_mem s hs
      have hr₀_pos : 0 < (r₀ : ℝ) := r₀.2.1
      have hcoord : ∀ n : ℕ, ∑ x ∈ s, c x * (x : ℝ) ^ n = 0 := by
        intro n
        have h0 : ((∑ x ∈ s, c x • geomVec x : H) : ℕ → ℝ) n = 0 := by
          rw [hsum]; rfl
        calc ∑ x ∈ s, c x * (x : ℝ) ^ n
            = ((∑ x ∈ s, c x • geomVec x : H) : ℕ → ℝ) n := by
              simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, geomVec_apply]
          _ = 0 := h0
      have hlim_zero : Tendsto (fun n : ℕ =>
          c r₀ + ∑ x ∈ s.erase r₀, c x * ((x : ℝ) / (r₀ : ℝ)) ^ n) atTop (𝓝 0) := by
        have hconst : (fun n : ℕ =>
            c r₀ + ∑ x ∈ s.erase r₀, c x * ((x : ℝ) / (r₀ : ℝ)) ^ n) = fun _ => (0 : ℝ) := by
          funext n
          have hpow_ne : (r₀ : ℝ) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hr₀_pos)
          have h1 := hcoord n
          rw [← Finset.add_sum_erase s _ hr₀_mem] at h1
          have h2 : (c r₀ * (r₀ : ℝ) ^ n + ∑ x ∈ s.erase r₀, c x * (x : ℝ) ^ n) / (r₀ : ℝ) ^ n = 0 := by
            rw [h1, zero_div]
          rw [add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div] at h2
          calc c r₀ + ∑ x ∈ s.erase r₀, c x * ((x : ℝ) / (r₀ : ℝ)) ^ n
              = c r₀ + ∑ x ∈ s.erase r₀, c x * (x : ℝ) ^ n / (r₀ : ℝ) ^ n := by
                congr 1
                apply Finset.sum_congr rfl
                intro x _
                rw [div_pow, mul_div_assoc]
            _ = 0 := h2
        rw [hconst]
        exact tendsto_const_nhds
      have hlim_cr₀ : Tendsto (fun n : ℕ =>
          c r₀ + ∑ x ∈ s.erase r₀, c x * ((x : ℝ) / (r₀ : ℝ)) ^ n) atTop (𝓝 (c r₀)) := by
        have htail : Tendsto (fun n : ℕ =>
            ∑ x ∈ s.erase r₀, c x * ((x : ℝ) / (r₀ : ℝ)) ^ n) atTop (𝓝 0) := by
          have h := tendsto_finsetSum (s.erase r₀) fun x hx => by
            have hx_mem : x ∈ s := Finset.mem_of_mem_erase hx
            have hx_ne : x ≠ r₀ := Finset.ne_of_mem_erase hx
            have hx_le : x ≤ r₀ := Finset.le_max' s x hx_mem
            have hx_lt : (x : ℝ) < (r₀ : ℝ) := lt_of_le_of_ne hx_le (fun h => hx_ne (Subtype.ext h))
            have hdiv_nonneg : 0 ≤ (x : ℝ) / (r₀ : ℝ) :=
              div_nonneg (le_of_lt x.2.1) (le_of_lt hr₀_pos)
            have hdiv_lt : (x : ℝ) / (r₀ : ℝ) < 1 := (div_lt_one hr₀_pos).mpr hx_lt
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hdiv_nonneg hdiv_lt).const_mul (c x)
          simpa using h
        simpa using tendsto_const_nhds.add htail
      have hcr₀ : c r₀ = 0 := tendsto_nhds_unique hlim_cr₀ hlim_zero
      by_cases hrr₀ : r = r₀
      · exact hrr₀ ▸ hcr₀
      · have hsum' : ∑ x ∈ s.erase r₀, c x • geomVec x = 0 := by
          rw [← Finset.add_sum_erase s _ hr₀_mem, hcr₀, zero_smul, zero_add] at hsum
          exact hsum
        have hcard : (s.erase r₀).card < m := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hr₀_mem
        exact ih _ hcard (s.erase r₀) rfl c hsum' r (Finset.mem_erase.mpr ⟨hrr₀, hr⟩)
    · exact absurd ⟨r, hr⟩ hs

private lemma ker_coatom {φ : H →ₗ[ℝ] ℝ} {M : Submodule ℝ H}
    (hle : LinearMap.ker φ ≤ M) (hne : M ≠ ⊤) : M = LinearMap.ker φ := by
  by_contra hM
  have hlt : LinearMap.ker φ < M := lt_of_le_of_ne hle (Ne.symm hM)
  obtain ⟨y, hyM, hyK⟩ := SetLike.exists_of_lt hlt
  have hφy : φ y ≠ 0 := by
    simpa [LinearMap.mem_ker] using hyK
  apply hne
  rw [eq_top_iff]
  intro z _
  have hmem : z - (φ z / φ y) • y ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφy, sub_self]
  have h1 : z - (φ z / φ y) • y ∈ M := hle hmem
  have h2 : (φ z / φ y) • y ∈ M := M.smul_mem _ hyM
  simpa using M.add_mem h1 h2

private lemma non_dense_hyperplane_eq_inner_ker {L : Submodule ℝ H}
    (hφ : ∃ φ : H →ₗ[ℝ] ℝ, φ ≠ 0 ∧ L = LinearMap.ker φ)
    (hnd : ¬ Dense (L : Set H)) :
    ∃ v : H, L = LinearMap.ker (innerSL ℝ v).toLinearMap := by
  rcases hφ with ⟨φ, hφne, rfl⟩
  have hcl_ne_top : (LinearMap.ker φ).topologicalClosure ≠ ⊤ := by
    intro htop
    apply hnd
    intro x
    have : x ∈ ((LinearMap.ker φ).topologicalClosure : Set H) := by
      rw [htop]; trivial
    exact this
  have hcl_eq : (LinearMap.ker φ).topologicalClosure = LinearMap.ker φ :=
    ker_coatom (LinearMap.ker φ).le_topologicalClosure hcl_ne_top
  have hclosed : IsClosed (LinearMap.ker φ : Set H) := by
    rw [← hcl_eq]
    exact (LinearMap.ker φ).isClosed_topologicalClosure
  have : CompleteSpace (LinearMap.ker φ) := hclosed.completeSpace_coe
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    apply hφne
    ext x
    have : x ∈ LinearMap.ker φ := by rw [htop]; trivial
    exact this
  have horth_ne_bot : (LinearMap.ker φ)ᗮ ≠ ⊥ := by
    intro hbot
    apply hker_ne_top
    rw [← (LinearMap.ker φ).orthogonal_orthogonal, hbot]
    exact Submodule.bot_orthogonal_eq_top
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  refine ⟨v, ?_⟩
  have hle : LinearMap.ker φ ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    exact real_inner_comm x v ▸ hv_mem x hx
  have hne : LinearMap.ker (innerSL ℝ v).toLinearMap ≠ ⊤ := by
    intro htop
    have : v ∈ LinearMap.ker (innerSL ℝ v).toLinearMap := by rw [htop]; trivial
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_self_eq_zero] at this
    exact hv_ne this
  exact (ker_coatom hle hne).symm

theorem OMA.solution : type_of% @OMA.S_mo_381235.main := by
  classical
  have hH_le : Cardinal.mk H ≤ Cardinal.continuum := by
    have hinjH : Function.Injective (fun x : H => (x : ℕ → ℝ)) := fun _ _ h => lp.ext h
    calc Cardinal.mk H
        ≤ Cardinal.mk (ℕ → ℝ) := Cardinal.mk_le_of_injective hinjH
      _ = Cardinal.continuum ^ Cardinal.aleph0 := by
          simp [Cardinal.mk_real]
      _ = Cardinal.continuum := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hU_le : Cardinal.mk (H ≃ₗᵢ[ℝ] H) ≤ Cardinal.continuum := by
    have hinj : Function.Injective (fun (U : H ≃ₗᵢ[ℝ] H) (n : ℕ) => U (lp.single 2 n (1 : ℝ))) := by
      intro U₁ U₂ h
      apply LinearIsometryEquiv.ext
      intro x
      have hx : HasSum (fun n : ℕ => lp.single 2 n ((x : ℕ → ℝ) n)) x :=
        lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
      have h1 : HasSum (fun n : ℕ => U₁ (lp.single 2 n ((x : ℕ → ℝ) n))) (U₁ x) :=
        hx.map U₁.toLinearEquiv.toAddMonoidHom U₁.continuous
      have h2 : HasSum (fun n : ℕ => U₂ (lp.single 2 n ((x : ℕ → ℝ) n))) (U₂ x) :=
        hx.map U₂.toLinearEquiv.toAddMonoidHom U₂.continuous
      have hfun : (fun n : ℕ => U₁ (lp.single 2 n ((x : ℕ → ℝ) n))) =
          (fun n : ℕ => U₂ (lp.single 2 n ((x : ℕ → ℝ) n))) := by
        funext n
        have hsmul : lp.single (E := fun _ : ℕ => ℝ) 2 n ((x : ℕ → ℝ) n) =
            ((x : ℕ → ℝ) n) • lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) := by
          ext k
          by_cases hk : k = n <;> simp [hk, lp.single_apply]
        have hn : U₁ (lp.single 2 n (1 : ℝ)) = U₂ (lp.single 2 n (1 : ℝ)) := congrFun h n
        rw [hsmul, map_smul, map_smul, hn]
      rw [hfun] at h1
      exact h1.unique h2
    calc Cardinal.mk (H ≃ₗᵢ[ℝ] H)
        ≤ Cardinal.mk (ℕ → H) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.mk H ^ Cardinal.aleph0 := by
          simp
      _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hH_le
      _ = Cardinal.continuum := by
          rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  let Hyperplane := {L : Submodule ℝ H // ∃ φ : H →ₗ[ℝ] ℝ, φ ≠ 0 ∧ L = LinearMap.ker φ}
  let DenseHyp := {L : Submodule ℝ H // IsDenseHyperplane L}
  let ClosedHyp :=
    {L : Submodule ℝ H // (∃ φ : H →ₗ[ℝ] ℝ, φ ≠ 0 ∧ L = LinearMap.ker φ) ∧ ¬ Dense (L : Set H)}
  have hClosed_le : Cardinal.mk ClosedHyp ≤ Cardinal.continuum := by
    choose f hf using fun L : ClosedHyp => non_dense_hyperplane_eq_inner_ker L.2.1 L.2.2
    have hinj : Function.Injective f := by
      intro L₁ L₂ h
      apply Subtype.ext
      rw [hf L₁, hf L₂, h]
    exact (Cardinal.mk_le_of_injective hinj).trans hH_le
  have hHyp_ge : (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.mk Hyperplane := by
    let S : Submodule ℝ H := Submodule.span ℝ (Set.range geomVec)
    let b : Module.Basis (Set.Ioo (0 : ℝ) 1) ℝ S := Module.Basis.span geomVec_linearIndependent
    obtain ⟨S', hcompl⟩ := Submodule.exists_isCompl S
    let proj : H →ₗ[ℝ] S := Submodule.projectionOnto S S' hcompl
    let r₀ : Set.Ioo (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let J := {r : Set.Ioo (0 : ℝ) 1 // r ≠ r₀}
    let mkPhi : Set J → (H →ₗ[ℝ] ℝ) := fun T =>
      (b.constr ℝ (fun r : Set.Ioo (0 : ℝ) 1 =>
        if hr : r = r₀ then (1 : ℝ) else if (⟨r, hr⟩ : J) ∈ T then (1 : ℝ) else 0)).comp proj
    have hmkPhi_eval : ∀ (T : Set J) (r : Set.Ioo (0 : ℝ) 1),
        mkPhi T (geomVec r) =
          if hr : r = r₀ then (1 : ℝ) else if (⟨r, hr⟩ : J) ∈ T then (1 : ℝ) else 0 := by
      intro T r
      have hmem : geomVec r ∈ S := Submodule.subset_span ⟨r, rfl⟩
      have hproj : proj (geomVec r) = ⟨geomVec r, hmem⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨geomVec r, hmem⟩
      change (b.constr ℝ _ (proj (geomVec r))) = _
      rw [hproj]
      have hbr : b r = ⟨geomVec r, hmem⟩ :=
        Module.Basis.span_apply geomVec_linearIndependent r
      rw [← hbr, Module.Basis.constr_basis]
    have hmkPhi_ne : ∀ T : Set J, mkPhi T ≠ 0 := by
      intro T hzero
      have h1 := hmkPhi_eval T r₀
      rw [hzero, LinearMap.zero_apply, dif_pos rfl] at h1
      exact zero_ne_one h1
    let g : Set J → Hyperplane := fun T => ⟨LinearMap.ker (mkPhi T), mkPhi T, hmkPhi_ne T, rfl⟩
    have hginj : Function.Injective g := by
      intro T₁ T₂ heq
      have hker : LinearMap.ker (mkPhi T₁) = LinearMap.ker (mkPhi T₂) := congrArg Subtype.val heq
      ext ⟨r, hr⟩
      have hiff : ∀ T : Set J,
          (⟨r, hr⟩ : J) ∈ T ↔ geomVec r - geomVec r₀ ∈ LinearMap.ker (mkPhi T) := by
        intro T
        rw [LinearMap.mem_ker, map_sub, hmkPhi_eval T r, hmkPhi_eval T r₀, dif_neg hr, dif_pos rfl]
        by_cases hT : (⟨r, hr⟩ : J) ∈ T <;> simp [hT]
      rw [hiff T₁, hker, ← hiff T₂]
    have hJ_ge : Cardinal.continuum ≤ Cardinal.mk J := by
      have hinjJ : Function.Injective (fun x : Set.Ioo ((1 : ℝ) / 2) 1 =>
          (⟨⟨x.1, by linarith [x.2.1], x.2.2⟩, by
            intro h
            have h' : x.1 = 1 / 2 := congrArg Subtype.val h
            linarith [x.2.1]⟩ : J)) := by
        intro x₁ x₂ h
        exact Subtype.ext (congrArg (fun z => z.1.1) h)
      have hcard : Cardinal.mk (Set.Ioo ((1 : ℝ) / 2) 1) = Cardinal.continuum :=
        Cardinal.mk_Ioo_real (by norm_num)
      rw [← hcard]
      exact Cardinal.mk_le_of_injective hinjJ
    calc (2 : Cardinal) ^ Cardinal.continuum
        ≤ (2 : Cardinal) ^ Cardinal.mk J := Cardinal.power_le_power_left (by norm_num) hJ_ge
      _ = Cardinal.mk (Set J) := (Cardinal.mk_set (α := J)).symm
      _ ≤ Cardinal.mk Hyperplane := Cardinal.mk_le_of_injective hginj
  have hDense_gt : Cardinal.continuum < Cardinal.mk DenseHyp := by
    by_contra hle
    rw [not_lt] at hle
    have hsum : Cardinal.mk Hyperplane ≤ Cardinal.mk DenseHyp + Cardinal.mk ClosedHyp := by
      have hinj : Function.Injective (fun L : Hyperplane =>
          if h : Dense (L.1 : Set H) then Sum.inl (⟨L.1, h, L.2⟩ : DenseHyp)
          else Sum.inr (⟨L.1, L.2, h⟩ : ClosedHyp)) := by
        intro L₁ L₂ h
        by_cases h₁ : Dense (L₁.1 : Set H) <;> by_cases h₂ : Dense (L₂.1 : Set H)
        · simp only [dif_pos h₁, dif_pos h₂, Sum.inl.injEq] at h
          exact Subtype.ext (congrArg (fun z : DenseHyp => z.1) h)
        · simp only [dif_pos h₁, dif_neg h₂, reduceCtorEq] at h
        · simp only [dif_neg h₁, dif_pos h₂, reduceCtorEq] at h
        · simp only [dif_neg h₁, dif_neg h₂, Sum.inr.injEq] at h
          exact Subtype.ext (congrArg (fun z : ClosedHyp => z.1) h)
      simpa [Cardinal.mk_sum] using Cardinal.mk_le_of_injective hinj
    have htot : Cardinal.mk Hyperplane ≤ Cardinal.continuum := by
      calc Cardinal.mk Hyperplane
          ≤ Cardinal.mk DenseHyp + Cardinal.mk ClosedHyp := hsum
        _ ≤ Cardinal.continuum + Cardinal.continuum := add_le_add hle hClosed_le
        _ = Cardinal.continuum := Cardinal.add_eq_self Cardinal.aleph0_le_continuum
    exact not_lt_of_ge (hHyp_ge.trans htot) (Cardinal.cantor Cardinal.continuum)
  have hDense_nonempty : Nonempty DenseHyp := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact ne_of_gt (lt_of_le_of_lt zero_le hDense_gt)
  obtain ⟨⟨L, hL⟩⟩ := hDense_nonempty
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (fun U : H ≃ₗᵢ[ℝ] H =>
      (⟨L.map U.toLinearMap, by
        refine ⟨?_, ?_⟩
        · intro y
          have hsub : U '' closure (L : Set H) ⊆ closure (U '' (L : Set H)) :=
            image_closure_subset_closure_image U.continuous
          have hy : y ∈ U '' closure (L : Set H) :=
            ⟨U.symm y, hL.1 (U.symm y), U.apply_symm_apply y⟩
          exact hsub hy
        · rcases hL.2 with ⟨φ, hφne, hLker⟩
          refine ⟨φ.comp U.symm.toLinearMap, ?_, ?_⟩
          · intro hzero
            apply hφne
            ext x
            have := LinearMap.congr_fun hzero (U x)
            simpa using this
          · ext x
            simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, hLker]
            constructor
            · rintro ⟨y, hy, rfl⟩
              change φ (U.symm (U y)) = 0
              simpa using hy
            · intro hx
              exact ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩ : DenseHyp)) := by
    intro ⟨M, hM⟩
    obtain ⟨U, hU⟩ := hall L M hL hM
    exact ⟨U, Subtype.ext hU⟩
  have hle := Cardinal.mk_le_of_surjective hsurj
  exact not_lt_of_ge (hle.trans hU_le) hDense_gt
