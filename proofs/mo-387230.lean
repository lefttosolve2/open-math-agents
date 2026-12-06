import OMAStatements.S_mo_387230

namespace OMAProof

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

def Diag (w : ι → E) (μ : ι → ℝ) : Prop := ∃ D : E →ₗ[ℝ] E, ∀ i, D (w i) = μ i • w i

lemma diag_one (w : ι → E) : Diag w 1 := ⟨LinearMap.id, fun i => by simp⟩

lemma diag_mul {w : ι → E} {μ ν : ι → ℝ} (h1 : Diag w μ) (h2 : Diag w ν) : Diag w (μ * ν) := by
  obtain ⟨D1, h1⟩ := h1
  obtain ⟨D2, h2⟩ := h2
  refine ⟨D1 ∘ₗ D2, fun i => ?_⟩
  simp [h1, h2, smul_smul, mul_comm]

lemma diag_prod {κ : Type*} (s : Finset κ) {w : ι → E} (μ : κ → ι → ℝ)
    (h : ∀ k ∈ s, Diag w (μ k)) : Diag w (∏ k ∈ s, μ k) :=
  Finset.prod_induction _ (Diag w) (fun _ _ => diag_mul) (diag_one w) h

lemma diag_fun [Fintype ι] {w : ι → E} {μ : ι → ℝ} (h : Diag w μ) (f : ℝ → ℝ) :
    Diag w (fun i => f (μ i)) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨Polynomial.aeval D (Lagrange.interpolate (Finset.univ.image μ) id f), fun i => ?_⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hD i)]
  congr 1
  exact Lagrange.eval_interpolate_at_node (s := Finset.univ.image μ) (v := id) (r := f)
    (i := μ i) (Set.injOn_id _) (by simp)

def PA (w : ι → E) (σ : Equiv.Perm ι) : Prop :=
  ∃ g : E ≃ₗ[ℝ] E, ∀ i, ∃ a : ℝ, 0 < a ∧ g (w i) = a • w (σ i)

lemma pa_mul {w : ι → E} {σ τ : Equiv.Perm ι} (h1 : PA w σ) (h2 : PA w τ) : PA w (σ * τ) := by
  obtain ⟨g1, h1⟩ := h1
  obtain ⟨g2, h2⟩ := h2
  refine ⟨g2.trans g1, fun i => ?_⟩
  obtain ⟨a, ha, hA⟩ := h2 i
  obtain ⟨b, hb, hb'⟩ := h1 (τ i)
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  simp [hA, map_smul, hb', smul_smul]

lemma pa_inv {w : ι → E} {σ : Equiv.Perm ι} (h1 : PA w σ) : PA w σ⁻¹ := by
  obtain ⟨g, h1⟩ := h1
  refine ⟨g.symm, fun i => ?_⟩
  obtain ⟨a, ha, h⟩ := h1 (σ⁻¹ i)
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  have e : σ (σ⁻¹ i) = i := by simp
  rw [e] at h
  apply g.injective
  rw [LinearEquiv.apply_symm_apply, map_smul, h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

lemma pa_one (w : ι → E) : PA w 1 := ⟨LinearEquiv.refl ℝ E, fun i => ⟨1, one_pos, by simp⟩⟩

open Classical in
lemma sum_reindex [Fintype ι] {w : ι → E} {τ : Equiv.Perm ι} (hτ : PA w τ)
    (f : Equiv.Perm ι → ℝ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => PA w σ), f (σ * τ) =
      ∑ σ ∈ Finset.univ.filter (fun σ => PA w σ), f σ := by
  apply Finset.sum_nbij' (fun σ => σ * τ) (fun σ => σ * τ⁻¹)
  · intro σ hσ; simp at hσ ⊢
    exact pa_mul hσ hτ
  · intro σ hσ; simp at hσ ⊢
    exact pa_mul hσ (pa_inv hτ)
  · intro σ _; simp
  · intro σ _; simp
  · intro σ _; rfl

lemma scaling [Fintype ι] (w : ι → E) : ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
    ∀ σ, PA w σ → ∃ G : E →ₗ[ℝ] E, ∀ i, G (c i • w i) = c (σ i) • w (σ i) := by
  classical
  have hch : ∀ σ : Equiv.Perm ι, ∃ (F : E ≃ₗ[ℝ] E) (a : ι → ℝ),
      PA w σ → ∀ i, 0 < a i ∧ F (w i) = a i • w (σ i) := by
    intro σ
    by_cases h : PA w σ
    · obtain ⟨g, hg⟩ := h
      choose a ha using hg
      exact ⟨g, a, fun _ i => ha i⟩
    · exact ⟨LinearEquiv.refl ℝ E, fun _ => 1, fun h' => absurd h' h⟩
  choose F a hFa using hch
  set SF := Finset.univ.filter (fun σ => PA w σ) with hSF
  set n : ℝ := (SF.card : ℝ) with hn_def
  have h1 : (1 : Equiv.Perm ι) ∈ SF := by simp [hSF, pa_one]
  have hn : 0 < n := by
    rw [hn_def]; exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  set ℓ : ι → ℝ := fun i => ∑ τ ∈ SF, Real.log (a τ i) with hℓ
  refine ⟨fun i => Real.exp (-(ℓ i) / n), fun i => Real.exp_pos _, ?_⟩
  intro σ hσ
  have hapos : ∀ τ ∈ SF, ∀ i, 0 < a τ i := by
    intro τ hτ i; simp [hSF] at hτ; exact (hFa τ hτ i).1
  have hσSF : σ ∈ SF := by simp [hSF, hσ]
  set lam : Equiv.Perm ι → ι → ℝ := fun τ i => a (τ * σ) i / (a σ i * a τ (σ i)) with hlam
  have hdiag : ∀ τ ∈ SF, Diag w (lam τ) := by
    intro τ hτ
    have hτ' : PA w τ := by simpa [hSF] using hτ
    have hτσ : PA w (τ * σ) := pa_mul hτ' hσ
    refine ⟨((F σ).trans (F τ)).symm.toLinearMap ∘ₗ (F (τ * σ)).toLinearMap, fun i => ?_⟩
    apply ((F σ).trans (F τ)).injective
    have e1 := (hFa (τ * σ) hτσ i).2
    have e2 := (hFa σ hσ i).2
    have e3 := (hFa τ hτ' (σ i)).2
    have p1 := (hFa σ hσ i).1
    have p2 := (hFa τ hτ' (σ i)).1
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, map_smul, e1, e2, e3, smul_smul,
      Equiv.Perm.mul_apply, hlam]
    congr 1
    field_simp
  have hΛ := diag_fun (diag_prod SF lam hdiag) (fun t => Real.exp (Real.log t / n))
  obtain ⟨D, hD⟩ := hΛ
  refine ⟨(F σ).toLinearMap ∘ₗ D, fun i => ?_⟩
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul, hD,
    (hFa σ hσ i).2, smul_smul]
  congr 1
  have hprod : Real.log ((∏ τ ∈ SF, lam τ) i) = ℓ i - n * Real.log (a σ i) - ℓ (σ i) := by
    rw [Finset.prod_apply, Real.log_prod]
    · have : ∀ τ ∈ SF, Real.log (lam τ i) =
          Real.log (a (τ * σ) i) - Real.log (a σ i) - Real.log (a τ (σ i)) := by
        intro τ hτ
        have hτσ : τ * σ ∈ SF := by
          simp [hSF] at hτ ⊢; exact pa_mul hτ hσ
        simp only [hlam]
        rw [Real.log_div (hapos _ hτσ i).ne' (mul_pos (hapos σ hσSF i) (hapos τ hτ _)).ne',
          Real.log_mul (hapos σ hσSF i).ne' (hapos τ hτ _).ne']
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const]
      have hre := sum_reindex hσ (fun τ => Real.log (a τ i))
      rw [hre, nsmul_eq_mul, ← hn_def]
    · intro τ hτ
      have hτσ : τ * σ ∈ SF := by
        simp [hSF] at hτ ⊢; exact pa_mul hτ hσ
      exact (div_pos (hapos _ hτσ i) (mul_pos (hapos σ hσSF i) (hapos τ hτ _))).ne'
  rw [hprod]
  rw [← Real.exp_log (hapos σ hσSF i), ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Real.log_exp]
  field_simp
  ring

lemma hyperplane [Fintype ι] [Nonempty ι] (w : ι → E) (ψ : E →ₗ[ℝ] ℝ) (hψ : ∀ i, ψ (w i) = 1) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∃ u : ι → E, ∃ p : E, (∀ i, ∃ b : ℝ, 0 < b ∧ u i = b • w i) ∧
      (∀ i, φ (u i) = 1) ∧ φ p = 1 ∧
      ∀ σ, PA w σ → ∃ G : E →ₗ[ℝ] E, (∀ i, G (u i) = u (σ i)) ∧ G p = p := by
  classical
  obtain ⟨c, hc, hcG⟩ := scaling w
  have hch : ∀ σ : Equiv.Perm ι, ∃ G : E →ₗ[ℝ] E,
      PA w σ → ∀ i, G (c i • w i) = c (σ i) • w (σ i) := by
    intro σ
    by_cases h : PA w σ
    · obtain ⟨G, hG⟩ := hcG σ h; exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hch
  set SF := Finset.univ.filter (fun σ => PA w σ) with hSF
  have h1 : (1 : Equiv.Perm ι) ∈ SF := by simp [hSF, pa_one]
  set m : ι → ℝ := fun i => ∑ σ ∈ SF, c (σ i) with hm
  have hmpos : ∀ i, 0 < m i := fun i =>
    Finset.sum_pos (fun σ _ => hc _) ⟨1, h1⟩
  have hminv : ∀ τ, PA w τ → ∀ i, m (τ i) = m i := by
    intro τ hτ i
    exact sum_reindex hτ (fun σ => c (σ i))
  set u : ι → E := fun i => (c i / m i) • w i with hu
  have hu' : ∀ i, u i = (m i)⁻¹ • (c i • w i) := by
    intro i; simp only [hu, smul_smul]; ring_nf
  set φ : E →ₗ[ℝ] ℝ := ∑ σ ∈ SF, ψ ∘ₗ G σ with hφ
  have hφu : ∀ i, φ (u i) = 1 := by
    intro i
    rw [hφ, LinearMap.sum_apply, hu']
    have : ∀ σ ∈ SF, (ψ ∘ₗ G σ) ((m i)⁻¹ • (c i • w i)) = (m i)⁻¹ * c (σ i) := by
      intro σ hσ
      have hσ' : PA w σ := by simpa [hSF] using hσ
      rw [LinearMap.comp_apply, map_smul, hG σ hσ', map_smul, map_smul, hψ, smul_eq_mul,
        smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hmpos i).ne'
  set p : E := ((Fintype.card ι : ℝ))⁻¹ • ∑ i, u i with hp
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨φ, u, p, fun i => ⟨c i / m i, div_pos (hc i) (hmpos i), rfl⟩, hφu, ?_, ?_⟩
  · rw [hp, map_smul, map_sum]
    simp [hφu, hcard.ne']
  · intro σ hσ
    have hGu : ∀ i, G σ (u i) = u (σ i) := by
      intro i
      rw [hu', map_smul, hG σ hσ, hu', hminv σ hσ]
    refine ⟨G σ, hGu, ?_⟩
    rw [hp, map_smul, map_sum]
    simp only [hGu]
    congr 1
    exact Equiv.sum_comp σ u

lemma endo_to_equiv {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : ι → V) (σ : Equiv.Perm ι) (L : V →ₗ[ℝ] V) (hL : ∀ i, L (v i) = v (σ i)) :
    ∃ g : V ≃ₗ[ℝ] V, ∀ i, g (v i) = v (σ i) := by
  set U := Submodule.span ℝ (Set.range v) with hU
  have hvU : ∀ i, v i ∈ U := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hle : U ≤ U.comap L := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hL]
    exact hvU (σ i)
  have hmap : ∀ x ∈ U, L x ∈ U := fun x hx => hle hx
  let Lr : U →ₗ[ℝ] U := L.restrict hmap
  have hmapU : U.map L = U := by
    rw [hU, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hL]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨σ⁻¹ j, by simp⟩
  have hsurj : Function.Surjective Lr := by
    rintro ⟨y, hy⟩
    rw [← hmapU] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective Lr := LinearMap.injective_iff_surjective.mpr hsurj
  obtain ⟨C, hC⟩ := U.exists_isCompl
  let g0 : V →ₗ[ℝ] V := L ∘ₗ U.projection C hC + C.projection U hC.symm
  have hg0 : Function.Injective g0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have ha := Submodule.projection_apply_mem hC x
    have hb := Submodule.projection_apply_mem hC.symm x
    have hx' : L (U.projection C hC x) + C.projection U hC.symm x = 0 := hx
    have hbU : C.projection U hC.symm x ∈ U := by
      have : C.projection U hC.symm x = -L (U.projection C hC x) := eq_neg_of_add_eq_zero_right hx'
      rw [this]; exact U.neg_mem (hmap _ ha)
    have hb0 : C.projection U hC.symm x = 0 :=
      (Submodule.disjoint_def.mp hC.disjoint) _ hbU hb
    rw [hb0, add_zero] at hx'
    have ha0 : U.projection C hC x = 0 := by
      have : Lr ⟨_, ha⟩ = Lr 0 := by
        ext; simp [Lr, hx']
      have := hinj this
      simpa using congrArg Subtype.val this
    rw [← Submodule.projection_add_projection_eq_self hC x, ha0, hb0, add_zero]
  refine ⟨LinearEquiv.ofInjectiveEndo g0 hg0, fun i => ?_⟩
  rw [LinearEquiv.coe_ofInjectiveEndo]
  simp only [g0, LinearMap.add_apply, LinearMap.comp_apply,
    Submodule.projection_apply_of_mem_left hC (hvU i),
    (Submodule.projection_apply_eq_zero_iff hC.symm).mpr (hvU i), add_zero, hL]

lemma chart (d : ℕ) (φ : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ) (p : ℝ × (Fin d → ℝ)) (hp : φ p = 1) :
    ∃ T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)), (∀ x, (T x).1 = φ x) ∧ T p = (1, 0) := by
  set K := LinearMap.ker φ with hK
  have hrange : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t; exact ⟨t • p, by simp [hp]⟩
  have hfin := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hfin
  have hK' : Module.finrank ℝ K = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_fin_fun, hK]; omega
  let e : K ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq K _ hK'
  let π0 : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
    LinearMap.id - (LinearMap.toSpanSingleton ℝ _ p) ∘ₗ φ
  have hπ0 : ∀ x, π0 x ∈ K := by
    intro x
    simp [π0, hK, hp]
  let π : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] K := π0.codRestrict K hπ0
  let T0 : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := φ.prod (e.toLinearMap ∘ₗ π)
  have hT0 : Function.Injective T0 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h1 : φ x = 0 := congrArg Prod.fst hx
    have h2 : e (π x) = 0 := congrArg Prod.snd hx
    have h3 : π x = 0 := by simpa using h2
    have h4 : π0 x = 0 := congrArg Subtype.val h3
    simpa [π0, h1] using h4
  refine ⟨LinearEquiv.ofInjectiveEndo T0 hT0, fun x => ?_, ?_⟩
  · rw [LinearEquiv.coe_ofInjectiveEndo]; rfl
  · rw [LinearEquiv.coe_ofInjectiveEndo]
    have : π p = 0 := by
      apply Subtype.ext; simp [π, π0, hp]
    simp [T0, hp, this]

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_387230.main := by
  open OMA.S_mo_387230 OMAProof in
  intro d P ⟨s, hPs⟩
  set X := P.extremePoints ℝ with hX
  have hXs : X ⊆ (s : Set (Space d)) := by rw [hX, hPs]; exact extremePoints_convexHull_subset
  have hXfin : X.Finite := s.finite_toSet.subset hXs
  letI : Fintype X := hXfin.fintype
  have hPX : P = convexHull ℝ X := by
    have hcomp : IsCompact P := by rw [hPs]; exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hconv : Convex ℝ P := by rw [hPs]; exact convex_convexHull ℝ _
    have := closure_convexHull_extremePoints hcomp hconv
    rw [(hXfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at this
    exact this.symm
  by_cases hne : Nonempty X
  swap
  · rw [not_nonempty_iff] at hne
    refine ⟨LinearEquiv.refl ℝ _, ?_, fun σ => ?_⟩
    · intro x hx
      rw [hPX] at hx
      have : X = ∅ := Set.isEmpty_coe_sort.mp hne
      rw [this, convexHull_empty] at hx
      exact absurd hx (Set.notMem_empty x)
    · exact ⟨fun _ => ⟨LinearEquiv.refl ℝ _, fun i => isEmptyElim i⟩,
        fun _ => ⟨LinearEquiv.refl ℝ _, fun i => isEmptyElim i⟩⟩
  set w : X → Homogeneous d := fun x => lift x.val with hw
  obtain ⟨φ, u, p, hub, hφu, hφp, hG⟩ :=
    hyperplane w (LinearMap.fst ℝ ℝ (Space d)) (fun i => rfl)
  obtain ⟨T, hT1, hTp⟩ := chart d φ p hφp
  refine ⟨T, ?_, fun σ => ?_⟩
  · have hφw : ∀ i, 0 < φ (w i) := by
      intro i
      obtain ⟨b, hb, hbu⟩ := hub i
      have := hφu i
      rw [hbu, map_smul, smul_eq_mul] at this
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have hsub : convexHull ℝ X ⊆ {x | 0 < φ (lift x)} := by
      apply convexHull_min
      · intro x hx; exact hφw ⟨x, hx⟩
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have : lift (a • x + b • y) = a • lift x + b • lift y := by
          simp [lift, hab]
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases ha.eq_or_lt with h | h
        · subst h; simp at hab; subst hab; simpa using hy
        · have := mul_pos h hx; nlinarith [mul_nonneg hb hy.le]
    intro x hx
    rw [hT1]
    rw [hPX] at hx
    exact hsub hx
  set v : X → Space d := fun x => project (T (lift x.val)) with hv
  have hTw : ∀ i, ∃ b : ℝ, 0 < b ∧ T (w i) = b⁻¹ • lift (v i) ∧ lift (v i) = T (u i) := by
    intro i
    obtain ⟨b, hb, hbu⟩ := hub i
    have hwu : w i = b⁻¹ • u i := by rw [hbu, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    have h1 : (T (u i)).1 = 1 := by rw [hT1, hφu]
    have hl : lift (v i) = T (u i) := by
      have : T (lift i.val) = b⁻¹ • T (u i) := by
        rw [← map_smul, ← hwu]
      show lift (project (T (lift i.val))) = T (u i)
      rw [this]
      apply Prod.ext
      · exact h1.symm
      · show project (b⁻¹ • T (u i)) = (T (u i)).2
        simp only [project, Prod.smul_fst, Prod.smul_snd, h1, smul_eq_mul, mul_one, inv_inv,
          smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    refine ⟨b, hb, ?_, hl⟩
    rw [hl, hwu, map_smul]
  constructor
  · rintro ⟨g', hg'⟩
    have hPA : PA w σ := by
      refine ⟨T.trans (g'.trans T.symm), fun i => ?_⟩
      obtain ⟨b, hb, hTwi, hl⟩ := hTw i
      obtain ⟨b', hb', hTwi', hl'⟩ := hTw (σ i)
      obtain ⟨a, ha, hga⟩ := hg' i
      refine ⟨b⁻¹ * a * b', by positivity, ?_⟩
      apply T.injective
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hTwi, map_smul, hga,
        hl', smul_smul]
      have : T (w (σ i)) = b'⁻¹ • T (u (σ i)) := by rw [hTwi', hl']
      rw [this, smul_smul]
      congr 1
      field_simp
    obtain ⟨G, hGu, hGp⟩ := hG σ hPA
    let L : Space d →ₗ[ℝ] Space d := LinearMap.snd ℝ ℝ (Space d) ∘ₗ T.toLinearMap ∘ₗ G ∘ₗ
      T.symm.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ (Space d)
    apply endo_to_equiv v σ L
    intro i
    obtain ⟨b, hb, hTwi, hl⟩ := hTw i
    obtain ⟨b', hb', hTwi', hl'⟩ := hTw (σ i)
    have e1 : ((0 : ℝ), v i) = T (u i - p) := by
      rw [map_sub, ← hl, hTp]; simp [lift]
    have e2 : T (u (σ i) - p) = ((0 : ℝ), v (σ i)) := by
      rw [map_sub, ← hl', hTp]; simp [lift]
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe]
    rw [e1, LinearEquiv.symm_apply_apply, map_sub, hGu, hGp, e2]
    rfl
  · rintro ⟨g, hg⟩
    refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr g, fun i => ⟨1, one_pos, ?_⟩⟩
    simp only [one_smul]
    show ((1 : ℝ), g (v i)) = lift (v (σ i))
    rw [hg]; rfl
