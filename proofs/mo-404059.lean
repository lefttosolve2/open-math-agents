import OMAStatements.S_mo_404059

open OMA.S_mo_404059


/-- An infinite-dimensional space has linearly independent families of any finite size. -/
lemma exists_linInd (V : Type*) [AddCommGroup V] [Module ℂ V] (hV : ¬ FiniteDimensional ℂ V)
    (m : ℕ) : ∃ f : Fin m → V, LinearIndependent ℂ f := by
  exact exists_linearIndependent_of_le_rank
    (Cardinal.natCast_lt_aleph0.le.trans (not_lt.1 fun h => hV (Module.rank_lt_aleph0_iff.1 h)))

/-- An infinite-dimensional space with an inner product core has orthonormal families of any
finite size. -/
lemma exists_orthonormal (V : Type*) [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (hV : ¬ FiniteDimensional ℂ V) (m : ℕ) :
    ∃ f : Fin m → V, ∀ i j, c.inner (f i) (f j) = if i = j then 1 else 0 := by
  let _i1 : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _i2 : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  obtain ⟨f, hf⟩ := exists_linInd V hV m
  exact ⟨InnerProductSpace.gramSchmidtNormed ℂ f,
    orthonormal_iff_ite.1 (InnerProductSpace.gramSchmidtNormed_orthonormal hf)⟩

section

variable {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M] [Nontrivial M]

/-- A nonnegative complex scalar element of a C-star algebra is a nonnegative real scalar. -/
lemma scalar_nonneg (c : ℂ) (h : 0 ≤ algebraMap ℂ M c) :
    algebraMap ℂ M c = algebraMap ℝ M ‖algebraMap ℂ M c‖ := by
  have hsa : star (algebraMap ℂ M c) = algebraMap ℂ M c := (IsSelfAdjoint.of_nonneg h).star_eq
  rw [← algebraMap_star_comm] at hsa
  have hc : star c = c := FaithfulSMul.algebraMap_injective ℂ M hsa
  have hc' : c = ((c.re : ℝ) : ℂ) := by
    exact (Complex.conj_eq_iff_real.1 hc).choose_spec ▸ by simp
  have h2 : algebraMap ℂ M c = algebraMap ℝ M c.re := by
    conv_lhs => rw [hc']
    rfl
  have h3 : 0 ≤ c.re := by
    rw [h2] at h
    exact spectrum_nonneg_of_nonneg h (by rw [spectrum.scalar_eq]; rfl)
  rw [h2, norm_algebraMap', Real.norm_of_nonneg h3]

variable {G : Type*} [Group G] [Fintype G] (σ : G →* (M ≃⋆ₐ[ℂ] M))

omit [Nontrivial M] in
/-- The sum over the group of a nonnegative element dominates it. -/
lemma le_sum (x : M) (hx : 0 ≤ x) : x ≤ ∑ g, σ g x := by
  exact (by simp : σ 1 x = x).ge.trans
    (Finset.single_le_sum (fun g _ => map_nonneg (σ g) hx) (Finset.mem_univ 1))

omit [Nontrivial M] in
/-- The norm of the group sum is at most the group order times the norm. -/
lemma norm_sum_le' (x : M) : ‖∑ g, σ g x‖ ≤ Fintype.card G * ‖x‖ := by
  exact (norm_sum_le _ _).trans_eq (by simp [StarAlgEquiv.norm_map])

variable (hfix : ∀ x : M, ∃ c : ℂ, ∑ g, σ g x = algebraMap ℂ M c)
include hfix

/-- The group sum of a nonnegative element is a real scalar given by its norm. -/
lemma sum_eq_norm (x : M) (hx : 0 ≤ x) : ∑ g, σ g x = algebraMap ℝ M ‖∑ g, σ g x‖ := by
  obtain ⟨c, hc⟩ := hfix x
  have h0 : 0 ≤ ∑ g, σ g x := Finset.sum_nonneg fun g _ => map_nonneg (σ g) hx
  rw [hc] at h0 ⊢
  exact scalar_nonneg c h0

/-- The key bound: an orthonormal family for the invariant form has at most card G squared
members. -/
lemma bound (m : ℕ) (e : Fin m → M)
    (he : ∀ i j, ∑ g, σ g (star (e i) * e j) = if i = j then 1 else 0) :
    (m : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast Fintype.card_pos
  set y : M := ∑ i, e i * star (e i) with hy
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
  have hys : star y = y := (IsSelfAdjoint.of_nonneg hy0).star_eq
  let w : G → M := fun g => ∑ j, σ g (e j) * star (e j)
  have hw1 : w 1 = y := by simp [w, hy]
  have hsum : ∑ g, star (w g) * w g = y := by
    calc ∑ g, star (w g) * w g
        = ∑ g, ∑ j, ∑ k, e j * σ g (star (e j) * e k) * star (e k) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [w, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, star_star, map_mul,
            map_star, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ j, ∑ k, e j * (∑ g, σ g (star (e j) * e k)) * star (e k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = y := by
          simp only [he, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true, hy]
  have hyy : y * y ≤ y := by
    calc y * y = star (w 1) * w 1 := by rw [hw1, hys]
      _ ≤ ∑ g, star (w g) * w g :=
        Finset.single_le_sum (f := fun g => star (w g) * w g)
          (fun g _ => star_mul_self_nonneg _) (Finset.mem_univ 1)
      _ = y := hsum
  have hynorm : ‖y‖ ≤ 1 := by
    have h1 : ‖y‖ * ‖y‖ = ‖y * y‖ := by
      have h0 := CStarRing.norm_star_mul_self (x := y)
      rw [hys] at h0
      exact h0.symm
    have h2 : ‖y * y‖ ≤ ‖y‖ :=
      CStarAlgebra.norm_le_norm_of_nonneg_of_le
        (by simpa [hys] using star_mul_self_nonneg y) hyy
    by_contra hc
    nlinarith [norm_nonneg y]
  have hr : ∀ i, 1 / n ≤ ‖∑ g, σ g (e i * star (e i))‖ := by
    intro i
    have h1 : ‖e i‖ * ‖e i‖ ≤ ‖∑ g, σ g (e i * star (e i))‖ := by
      rw [← CStarRing.norm_self_mul_star]
      exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (mul_star_self_nonneg _)
        (le_sum σ _ (mul_star_self_nonneg _))
    have h2 : (1 : ℝ) ≤ n * (‖e i‖ * ‖e i‖) := by
      have := norm_sum_le' σ (star (e i) * e i)
      rwa [he i i, if_pos rfl, norm_one, CStarRing.norm_star_mul_self] at this
    have h3 : 1 / n ≤ ‖e i‖ * ‖e i‖ := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hSy : ∑ g, σ g y = algebraMap ℝ M (∑ i, ‖∑ g, σ g (e i * star (e i))‖) := by
    rw [hy]
    simp only [map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_eq_norm σ hfix _ (mul_star_self_nonneg _)
  have h4 : ∑ i, ‖∑ g, σ g (e i * star (e i))‖ ≤ n := by
    have h5 := norm_sum_le' σ y
    rw [hSy, norm_algebraMap', Real.norm_of_nonneg
      (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h5
    calc _ ≤ n * ‖y‖ := h5
      _ ≤ n * 1 := by gcongr
      _ = n := mul_one n
  have h6 : (m : ℝ) * (1 / n) ≤ ∑ i : Fin m, ‖∑ g, σ g (e i * star (e i))‖ := by
    calc (m : ℝ) * (1 / n) = ∑ _i : Fin m, (1 / n) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hr i
  have h7 : (m : ℝ) * (1 / n) ≤ n := h6.trans h4
  rw [mul_one_div, div_le_iff₀ (by linarith)] at h7
  nlinarith

end


theorem OMA.solution : type_of% @OMA.S_mo_404059.main := by
  intro M _ _ G _ _ σ h
  rcases subsingleton_or_nontrivial M with hs | hnt
  · exact Module.Finite.of_finite
  let _f : Fintype G := Fintype.ofFinite G
  let _o : PartialOrder M := CStarAlgebra.spectralOrder M
  have _so : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  have hfix : ∀ x : M, ∃ c : ℂ, ∑ g, σ g x = algebraMap ℂ M c := by
    intro x
    apply h
    intro g
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun k => by simp [map_mul])
  choose φ hφ using hfix
  have hinj := FaithfulSMul.algebraMap_injective ℂ M
  have hpos : ∀ x : M, 0 ≤ x → φ x = ((‖∑ g, σ g x‖ : ℝ) : ℂ) := by
    intro x hx
    apply hinj
    rw [← hφ]
    exact (sum_eq_norm σ (fun x => ⟨φ x, hφ x⟩) x hx).trans
      (IsScalarTower.algebraMap_apply ℝ ℂ M _)
  by_contra hfin
  let c : InnerProductSpace.Core ℂ M :=
    { inner := fun x y => φ (star x * y)
      conj_inner_symm := by
        intro x y
        apply hinj
        change algebraMap ℂ M (star (φ (star y * x))) = algebraMap ℂ M (φ (star x * y))
        rw [algebraMap_star_comm, ← hφ, ← hφ, star_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← map_star, star_mul, star_star]
      re_inner_nonneg := by
        intro x
        rw [hpos _ (star_mul_self_nonneg x)]
        simp
      add_left := by
        intro x y z
        apply hinj
        change algebraMap ℂ M (φ (star (x + y) * z)) =
          algebraMap ℂ M (φ (star x * z) + φ (star y * z))
        rw [map_add, ← hφ, ← hφ, ← hφ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [star_add, add_mul, map_add]
      smul_left := by
        intro x y r
        apply hinj
        change algebraMap ℂ M (φ (star (r • x) * y)) =
          algebraMap ℂ M (star r * φ (star x * y))
        rw [map_mul, ← hφ, ← hφ]
        simp only [star_smul, smul_mul_assoc, map_smul]
        rw [← Finset.smul_sum, Algebra.smul_def]
      definite := by
        intro x hx
        change φ (star x * x) = 0 at hx
        have h1 := le_sum σ _ (star_mul_self_nonneg x)
        rw [hφ, hx, map_zero] at h1
        have h2 := le_antisymm h1 (star_mul_self_nonneg x)
        exact (CStarRing.star_mul_self_eq_zero_iff x).1 h2 }
  obtain ⟨e, he⟩ := exists_orthonormal M c hfin (Fintype.card G ^ 2 + 1)
  have hb := bound σ (fun x => ⟨φ x, hφ x⟩) _ e (fun i j => by
    have he' : φ (star (e i) * e j) = if i = j then 1 else 0 := he i j
    rw [hφ, he']
    split_ifs <;> simp)
  push_cast at hb
  linarith
