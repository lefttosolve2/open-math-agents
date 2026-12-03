import OMAStatements.S_mo_167379
import Mathlib

namespace OMA.P_mo_167379

open Matrix

/-- Two `m × n` real matrices `M` and `N` have the same row space if and only if `N = P * M`
for some invertible `m × m` matrix `P`.

Proof of `(⇐)`: Let `f, g : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` be `v ↦ v ᵥ* M` and `v ↦ v ᵥ* N`.
Their ranges equal the row spaces of `M` and `N`, hence `LinearMap.range f = LinearMap.range g`.
By rank-nullity, `finrank (ker f) = finrank (ker g)`. Lifting a basis of a complement of `ker g`
along `f` and matching `ker g ≃ₗ[ℝ] ker f` yields a linear equivalence `e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)`
with `f ∘ e = g`, whose matrix `P` satisfies `IsUnit P` and `P * M = N`. -/
theorem solution : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (edge : Fin m → Fin n → Prop),
    (∃ P : Matrix (Fin m) (Fin m) ℝ, IsUnit P ∧
      ∀ i j, edge i j ↔ (P * M) i j ≠ 0) ↔
    (∃ rows : Fin m → Fin n → ℝ,
      (∀ i j, edge i j ↔ rows i j ≠ 0) ∧
      Submodule.span ℝ (Set.range rows) = Submodule.span ℝ (Set.range M.row)) := by
  intro m n M edge
  -- Helper: row space of `A` equals `LinearMap.range (Matrix.vecMulLinear A)` (via `v ↦ v ᵥ* A`).
  have hrow_span : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      Submodule.span ℝ (Set.range A.row) = LinearMap.range (Matrix.vecMulLinear A) := by
    intro A
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.row, Pi.single_apply]
    · rintro _ ⟨v, rfl⟩
      have hv : Matrix.vecMulLinear A v = ∑ i : Fin m, v i • A.row i := by
        ext j
        simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · rintro ⟨P, hP, hedge⟩
    refine ⟨(P * M).row, hedge, ?_⟩
    rw [hrow_span (P * M), hrow_span M]
    obtain ⟨u, rfl⟩ := hP
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨v ᵥ* (u : Matrix (Fin m) (Fin m) ℝ), ?_⟩
      simp [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    · rintro _ ⟨v, rfl⟩
      refine ⟨v ᵥ* ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ), ?_⟩
      simp [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, u.inv_mul]
  · rintro ⟨rows, hedge, hspan⟩
    let N : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    have hNrow : N.row = rows := rfl
    let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.vecMulLinear M
    let g : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.vecMulLinear N
    have hrange : LinearMap.range f = LinearMap.range g := by
      rw [← hrow_span M, ← hrow_span N, hNrow, hspan]
    -- Choose a complement `U` of `LinearMap.ker g` in `Fin m → ℝ`.
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    -- `g` restricted to `U` maps isomorphically onto `LinearMap.range g = LinearMap.range f`.
    let gU : U →ₗ[ℝ] LinearMap.range f :=
      (g.domRestrict U).codRestrict (LinearMap.range f) fun u => by
        rw [hrange]; exact ⟨u.val, rfl⟩
    have hgU_inj : Function.Injective gU := by
      intro u1 u2 h12
      apply Subtype.ext
      have hdiff : u1.val - u2.val ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val h12
      have hmemU : u1.val - u2.val ∈ U := U.sub_mem u1.property u2.property
      have h0 : u1.val - u2.val = 0 := by
        have := hU.inf_eq_bot
        have hinf : u1.val - u2.val ∈ LinearMap.ker g ⊓ U := ⟨hdiff, hmemU⟩
        rw [this] at hinf
        exact hinf
      exact sub_eq_zero.mp h0
    have hgU_surj : Function.Surjective gU := by
      rintro ⟨y, hy⟩
      rw [hrange] at hy
      rcases hy with ⟨v, rfl⟩
      have hmem : v ∈ LinearMap.ker g ⊔ U := by rw [hU.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨k, hk, u, hu, rfl⟩
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change g u = g (k + u)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
    -- Choose a complement `V` of `LinearMap.ker f` in `Fin m → ℝ` and build `fV : V ≃ₗ[ℝ] range f`.
    obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.ker f)
    let fV : V →ₗ[ℝ] LinearMap.range f :=
      (f.domRestrict V).codRestrict (LinearMap.range f) fun v => ⟨v.val, rfl⟩
    have hfV_inj : Function.Injective fV := by
      intro v1 v2 h12
      apply Subtype.ext
      have hdiff : v1.val - v2.val ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val h12
      have hmemV : v1.val - v2.val ∈ V := V.sub_mem v1.property v2.property
      have h0 : v1.val - v2.val = 0 := by
        have hinf : v1.val - v2.val ∈ LinearMap.ker f ⊓ V := ⟨hdiff, hmemV⟩
        rw [hV.inf_eq_bot] at hinf
        exact hinf
      exact sub_eq_zero.mp h0
    have hfV_surj : Function.Surjective fV := by
      rintro ⟨y, v, rfl⟩
      have hmem : v ∈ LinearMap.ker f ⊔ V := by rw [hV.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨k, hk, u, hu, rfl⟩
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change f u = f (k + u)
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
    let eUV : U ≃ₗ[ℝ] V :=
      (LinearEquiv.ofBijective gU ⟨hgU_inj, hgU_surj⟩).trans
        (LinearEquiv.ofBijective fV ⟨hfV_inj, hfV_surj⟩).symm
    -- By rank-nullity, `finrank (ker g) = finrank (ker f)`, giving `eKer : ker g ≃ₗ[ℝ] ker f`.
    have hker_dim : Module.finrank ℝ (LinearMap.ker g) = Module.finrank ℝ (LinearMap.ker f) := by
      have hg_rn := LinearMap.finrank_range_add_finrank_ker g
      have hf_rn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange] at hf_rn
      omega
    let eKer : LinearMap.ker g ≃ₗ[ℝ] LinearMap.ker f :=
      LinearEquiv.ofFinrankEq _ _ hker_dim
    -- Assemble `e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)` via `ker g × U ≃ ker f × V`.
    let eDom : (Fin m → ℝ) ≃ₗ[ℝ] (LinearMap.ker g × U) :=
      (Submodule.prodEquivOfIsCompl (LinearMap.ker g) U hU).symm
    let eCod : (LinearMap.ker f × V) ≃ₗ[ℝ] (Fin m → ℝ) :=
      Submodule.prodEquivOfIsCompl (LinearMap.ker f) V hV
    let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
      eDom.trans ((eKer.prodCongr eUV).trans eCod)
    have hfe : ∀ v : Fin m → ℝ, f (e v) = g v := by
      intro v
      set p := eDom v
      have hv : v = (p.1 : Fin m → ℝ) + (p.2 : Fin m → ℝ) := by
        have h := (Submodule.prodEquivOfIsCompl (LinearMap.ker g) U hU).apply_symm_apply v
        exact h.symm
      have hev : e v = (eKer p.1 : Fin m → ℝ) + (eUV p.2 : Fin m → ℝ) := rfl
      rw [hev, map_add, LinearMap.mem_ker.mp (eKer p.1).property, zero_add]
      have hfu : f (eUV p.2 : Fin m → ℝ) = g (p.2 : Fin m → ℝ) := by
        have h1 : fV (eUV p.2) = gU p.2 :=
          (LinearEquiv.ofBijective fV ⟨hfV_inj, hfV_surj⟩).apply_symm_apply (gU p.2)
        exact congrArg Subtype.val h1
      rw [hfu, hv, map_add, LinearMap.mem_ker.mp p.1.property, zero_add]
    -- Convert `e` into an invertible matrix `P` such that `v ᵥ* P = e v`.
    let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => e (Pi.single i 1) j)
    let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => e.symm (Pi.single i 1) j)
    have hvecP : ∀ v : Fin m → ℝ, v ᵥ* P = e v := by
      intro v
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      ext j
      simp [Matrix.vecMul, dotProduct, P, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hvecQ : ∀ v : Fin m → ℝ, v ᵥ* Q = e.symm v := by
      intro v
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      ext j
      simp [Matrix.vecMul, dotProduct, Q, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hPQ : P * Q = 1 := by
      ext i j
      have h1 : (Pi.single i (1 : ℝ)) ᵥ* (P * Q) = Pi.single i 1 := by
        rw [← Matrix.vecMul_vecMul, hvecP, hvecQ, e.symm_apply_apply]
      have h2 := congrFun h1 j
      simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    have hQP : Q * P = 1 := by
      ext i j
      have h1 : (Pi.single i (1 : ℝ)) ᵥ* (Q * P) = Pi.single i 1 := by
        rw [← Matrix.vecMul_vecMul, hvecQ, hvecP, e.apply_symm_apply]
      have h2 := congrFun h1 j
      simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    have hPM : P * M = N := by
      ext i j
      have h1 : (Pi.single i (1 : ℝ)) ᵥ* (P * M) = (Pi.single i (1 : ℝ)) ᵥ* N := by
        rw [← Matrix.vecMul_vecMul, hvecP]
        exact hfe (Pi.single i 1)
      have h2 := congrFun h1 j
      simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h2
    refine ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, fun i j => ?_⟩
    rw [hPM]
    exact hedge i j

end OMA.P_mo_167379

theorem OMA.solution : type_of% @OMA.S_mo_167379.main :=
  OMA.P_mo_167379.solution
