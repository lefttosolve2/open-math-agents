import OMAStatements.S_mo_136770

open Matrix
open scoped ComplexOrder

namespace OMA.Aux

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def Vlin (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f : Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x := T (vecMulVec x (star e)) *ᵥ f
  map_add' x y := by
    rw [show vecMulVec (x + y) (star e) = vecMulVec x (star e) + vecMulVec y (star e) by
      ext i j; simp [vecMulVec_apply, add_mul]]
    rw [map_add, Matrix.add_mulVec]
  map_smul' c x := by
    rw [show vecMulVec (c • x) (star e) = c • vecMulVec x (star e) by
      ext i j; simp [vecMulVec_apply, mul_assoc]]
    rw [map_smul, Matrix.smul_mulVec]
    rfl

noncomputable def V (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f : Fin n → ℂ) : Mat n :=
  LinearMap.toMatrix' (Vlin T e f)

lemma V_mulVec (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f x : Fin n → ℂ) :
    V T e f *ᵥ x = T (vecMulVec x (star e)) *ᵥ f := by
  unfold V; rw [LinearMap.toMatrix'_mulVec]; rfl

lemma ext_mulVec {A B : Mat n} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma V_intertwine (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f : Fin n → ℂ) (A : Mat n) :
    V T e f * A = T A * V T e f := by
  apply ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, V_mulVec, V_mulVec,
    ← Matrix.mul_vecMulVec, map_mul, Matrix.mulVec_mulVec]

lemma V_unitary (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f : Fin n → ℂ) (he : star e ⬝ᵥ e = 1)
    (hf : star f ⬝ᵥ f = 1) (hfix : T (vecMulVec e (star e)) *ᵥ f = f) :
    star (V T e f) * V T e f = 1 := by
  set W := V T e f
  have h1 : ∀ B, star W * T B = B * star W := by
    intro B
    have := congrArg star (V_intertwine T e f (star B))
    simp only [star_mul, star_star, map_star] at this
    exact this.symm
  have hc : ∀ A, Commute A (star W * W) := by
    intro A
    show A * (star W * W) = star W * W * A
    calc A * (star W * W) = (A * star W) * W := by rw [mul_assoc]
      _ = (star W * T A) * W := by rw [h1]
      _ = star W * (T A * W) := by rw [mul_assoc]
      _ = star W * (W * A) := by rw [V_intertwine]
      _ = star W * W * A := by rw [mul_assoc]
  obtain ⟨c, hc'⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := star W * W)).2
    (fun i j => hc _)
  have hWe : W *ᵥ e = f := by simp only [W]; rw [V_mulVec, hfix]
  have key : star e ⬝ᵥ ((star W * W) *ᵥ e) = 1 := by
    have hs : star e ᵥ* star W = star f := by rw [← hWe, Matrix.star_mulVec]; rfl
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hWe, hs, hf]
  have hs : scalar (Fin n) c = c • (1 : Mat n) := by simp [Matrix.smul_one_eq_diagonal]
  rw [← hc', hs] at key ⊢
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, he,
    smul_eq_mul, mul_one] at key
  rw [key]; simp

lemma V_conj (T : Mat n ≃⋆ₐ[ℂ] Mat n) (e f : Fin n → ℂ) (he : star e ⬝ᵥ e = 1)
    (hf : star f ⬝ᵥ f = 1) (hfix : T (vecMulVec e (star e)) *ᵥ f = f) (A : Mat n) :
    T A = V T e f * A * star (V T e f) := by
  have hu := V_unitary T e f he hf hfix
  have hu' : V T e f * star (V T e f) = 1 := mul_eq_one_comm.mp hu
  rw [V_intertwine, mul_assoc, hu', mul_one]

lemma normalize (g : Fin n → ℂ) (hg : g ≠ 0) : ∃ c : ℂ, star (c • g) ⬝ᵥ (c • g) = 1 := by
  have hpos := Matrix.dotProduct_star_self_pos_iff.mpr hg
  set s := star g ⬝ᵥ g
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hpos
  have hs : s = ((s.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← him])
  set r := s.re
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul]
  change _ • _ • s = 1
  rw [hs]
  simp only [Complex.zero_re] at hre
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hre.le
  have h2 : Real.sqrt r ≠ 0 := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [Complex.ofReal_eq_one]
  field_simp
  linarith

lemma vmv_idem (e : Fin n → ℂ) (he : star e ⬝ᵥ e = 1) :
    vecMulVec e (star e) * vecMulVec e (star e) = vecMulVec e (star e) := by
  rw [vecMulVec_mul_vecMulVec, he, one_smul]

lemma vmv_mulVec (e : Fin n → ℂ) (he : star e ⬝ᵥ e = 1) :
    vecMulVec e (star e) *ᵥ e = e := by
  rw [vecMulVec_mulVec, he]; simp

lemma exists_unitary_impl [NeZero n] (T : Mat n ≃⋆ₐ[ℂ] Mat n) :
    ∃ W : Mat n, star W * W = 1 ∧ ∀ A, T A = W * A * star W := by
  set e1 : Fin n → ℂ := Pi.single 0 1
  have he1 : star e1 ⬝ᵥ e1 = 1 := by simp [e1]
  set Q := T (vecMulVec e1 (star e1))
  have hQ : Q ≠ 0 := by
    intro h
    have : vecMulVec e1 (star e1) = 0 := by
      apply T.injective; rw [map_zero]; exact h
    rw [vecMulVec_eq_zero] at this
    rcases this with h | h
    · have := congrFun h 0; simp [e1] at this
    · have := congrFun h 0; simp [e1] at this
  obtain ⟨x, hx⟩ : ∃ x, Q *ᵥ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hQ (ext_mulVec (fun x => by rw [hc x, Matrix.zero_mulVec]))
  have hQQ : Q * Q = Q := by
    simp only [Q]; rw [← map_mul, vmv_idem e1 he1]
  obtain ⟨c, hc⟩ := normalize _ hx
  have hfix : Q *ᵥ (c • (Q *ᵥ x)) = c • (Q *ᵥ x) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQQ]
  exact ⟨V T e1 (c • (Q *ᵥ x)), V_unitary T e1 _ he1 hc hfix, V_conj T e1 _ he1 hc hfix⟩

lemma exists_fixed_vec [NeZero n] (T : Mat n ≃⋆ₐ[ℂ] Mat n) :
    ∃ e : Fin n → ℂ, star e ⬝ᵥ e = 1 ∧
      T (vecMulVec e (star e)) = vecMulVec e (star e) := by
  obtain ⟨W, hW, hT⟩ := exists_unitary_impl T
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' W)
  obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
  have hWg : W *ᵥ g = μ • g := by
    have := hg.apply_eq_smul; rwa [Matrix.toLin'_apply] at this
  obtain ⟨c, hc⟩ := normalize g hg.2
  set e := c • g
  have hWe : W *ᵥ e = μ • e := by
    simp only [e]; rw [Matrix.mulVec_smul, hWg, smul_comm]
  have hμμ : star μ * μ = 1 := by
    have h1 : star (W *ᵥ e) ⬝ᵥ (W *ᵥ e) = 1 := by
      have hs : star (W *ᵥ e) = star e ᵥ* star W := by rw [Matrix.star_mulVec]; rfl
      rw [hs, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, hc]
    rw [hWe, star_smul, smul_dotProduct, dotProduct_smul, hc] at h1
    simpa using h1
  refine ⟨e, hc, ?_⟩
  rw [hT, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hWe]
  have hs : star e ᵥ* star W = star (W *ᵥ e) := by rw [Matrix.star_mulVec]; rfl
  rw [hs, hWe]
  ext i j
  simp only [vecMulVec_apply, star_smul, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  linear_combination (e i * star (e j)) * hμμ

lemma exists_dense_gen : ∃ z : Circle, DenseRange (fun k : ℤ => z ^ k) := by
  haveI : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have h := (AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1)).2
    (by simpa using irrational_sqrt_two)
  refine ⟨AddCircle.toCircle ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ)), ?_⟩
  have : (fun k : ℤ => (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ))) ^ k) =
      AddCircle.toCircle ∘ (fun k : ℤ => k • ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ))) := by
    funext k; simp [AddCircle.toCircle_zsmul]
  rw [this]
  have hsurj : Function.Surjective (@AddCircle.toCircle (1:ℝ)) := by
    intro y
    refine ⟨(AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm y, ?_⟩
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    simp
  exact hsurj.denseRange.comp h AddCircle.continuous_toCircle

lemma exists_common_fixed [NeZero n] (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n))
    (hα : ∀ A, Continuous fun ζ => α ζ A) :
    ∃ e : Fin n → ℂ, star e ⬝ᵥ e = 1 ∧
      ∀ ζ, α ζ (vecMulVec e (star e)) = vecMulVec e (star e) := by
  obtain ⟨z, hz⟩ := exists_dense_gen
  obtain ⟨e, he, hfix⟩ := exists_fixed_vec (α z)
  refine ⟨e, he, ?_⟩
  set P := vecMulVec e (star e)
  let H : Subgroup Circle :=
    { carrier := {ζ | α ζ P = P}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, StarAlgEquiv.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [← StarAlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          StarAlgEquiv.one_apply] }
  have hzH : z ∈ H := hfix
  have hclosed : IsClosed {ζ : Circle | α ζ P = P} := isClosed_eq (hα P) continuous_const
  have hsub : Set.range (fun k : ℤ => z ^ k) ⊆ {ζ : Circle | α ζ P = P} := by
    rintro _ ⟨k, rfl⟩
    exact H.zpow_mem hzH k
  intro ζ
  have h2 := closure_minimal hsub hclosed
  rw [hz.closure_range] at h2
  exact h2 (Set.mem_univ ζ)

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  intro n α hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, continuous_const, fun ζ A => ?_⟩
    exact Subsingleton.elim _ _
  · haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨e, he, hP⟩ := exists_common_fixed α hα
    have hfix : ∀ ζ, α ζ (vecMulVec e (star e)) *ᵥ e = e := fun ζ => by
      rw [hP, vmv_mulVec e he]
    have hmem : ∀ ζ, V (α ζ) e e ∈ Matrix.unitaryGroup (Fin n) ℂ := fun ζ =>
      Matrix.mem_unitaryGroup_iff'.2 (V_unitary _ e e he he (hfix ζ))
    have hmul : ∀ ζ η, V (α (ζ * η)) e e = V (α ζ) e e * V (α η) e e := by
      intro ζ η; apply ext_mulVec; intro x
      rw [← Matrix.mulVec_mulVec, V_mulVec, V_mulVec, V_mulVec, ← Matrix.mul_vecMulVec,
        map_mul (α ζ), hP, ← Matrix.mulVec_mulVec, vmv_mulVec e he, map_mul,
        StarAlgEquiv.mul_apply]
    have hone : V (α 1) e e = 1 := by
      apply ext_mulVec; intro x
      rw [V_mulVec, map_one, StarAlgEquiv.one_apply, vecMulVec_mulVec, he]; simp
    let u : Circle →* Matrix.unitaryGroup (Fin n) ℂ :=
      { toFun := fun ζ => ⟨V (α ζ) e e, hmem ζ⟩
        map_one' := Subtype.ext hone
        map_mul' := fun ζ η => Subtype.ext (hmul ζ η) }
    refine ⟨u, ?_, fun ζ A => ?_⟩
    · apply Continuous.subtype_mk
      show Continuous fun ζ => V (α ζ) e e
      apply continuous_pi; intro i; apply continuous_pi; intro j
      simp only [V, LinearMap.toMatrix'_apply]
      show Continuous fun ζ => (α ζ (vecMulVec (Pi.single j 1) (star e)) *ᵥ e) i
      exact (continuous_apply i).comp ((hα _).matrix_mulVec continuous_const)
    · exact V_conj _ e e he he (hfix ζ) A
