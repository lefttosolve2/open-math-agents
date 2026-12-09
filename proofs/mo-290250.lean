import OMAStatements.S_mo_290250

open OMA.S_mo_290250 MvPolynomial

namespace OMA.P_mo_290250

variable {K : Type} [Field K]

lemma spec0 (t : Fin 1 → K) : specialize t (P K 0) = C (t 0) * X 0 - 1 := by
  simp [specialize, P]

lemma spec1 (t : Fin 1 → K) : specialize t (P K 1) = X 1 ^ 2 := by
  simp [specialize, P]

lemma spec2 (t : Fin 1 → K) : specialize t (P K 2) = X 1 * X 2 := by
  simp [specialize, P]

lemma degree_bound (i : Fin 3) : (P K i).totalDegree ≤ 2 := by
  fin_cases i
  · have h : P K 0 = X (Sum.inl 0) * X (Sum.inr 0) - 1 := by simp [P]
    simp only [Fin.zero_eta, h]
    calc (X (Sum.inl 0) * X (Sum.inr 0) - 1 : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree
        ≤ max (X (Sum.inl 0) * X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree
            (1 : MvPolynomial (Fin 1 ⊕ Fin 3) K).totalDegree := totalDegree_sub _ _
      _ ≤ 2 := by
        refine max_le ((totalDegree_mul _ _).trans ?_) (by simp)
        simp [totalDegree_X]
  · have h : P K 1 = X (Sum.inr 1) ^ 2 := by simp [P]
    simp only [Fin.mk_one, h]
    simp [totalDegree_X_pow]
  · have h : P K 2 = X (Sum.inr 1) * X (Sum.inr 2) := by simp [P]
    have h2 : (⟨2, by norm_num⟩ : Fin 3) = 2 := rfl
    rw [h2, h]
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]

/-- The fibre ideal. -/
noncomputable def J (t : Fin 1 → K) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span (Set.range fun i => specialize t (P K i))

lemma fiberDim_eq (t : Fin 1 → K) :
    fiberDim (P K) t = ringKrullDim (MvPolynomial (Fin 3) K ⧸ J t) := rfl

lemma fiberDim_zero (t : Fin 1 → K) (ht : t 0 = 0) : fiberDim (P K) t = ⊥ := by
  have hmem : specialize t (P K 0) ∈ J t := Ideal.subset_span ⟨0, rfl⟩
  rw [spec0, ht, map_zero, zero_mul, zero_sub] at hmem
  have htop : J t = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one.neg
  have : Subsingleton (MvPolynomial (Fin 3) K ⧸ J t) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  rw [fiberDim_eq]
  exact ringKrullDim_eq_bot_of_subsingleton

/-- The evaluation map `x₁ ↦ 1/t, x₂ ↦ 0, x₃ ↦ X` onto the polynomial ring `K[X]`. -/
noncomputable def ev (c : K) : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.C c⁻¹, 0, Polynomial.X]

lemma ev_kills (t : Fin 1 → K) (ht : t 0 ≠ 0) : J t ≤ RingHom.ker (ev (t 0)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [spec0]
    simp only [ev, map_sub, map_mul, aeval_C, aeval_X, map_one, Polynomial.algebraMap_eq,
      Matrix.cons_val_zero]
    rw [← Polynomial.C_mul, mul_inv_cancel₀ ht, Polynomial.C_1, sub_self]
  · simp only [Fin.mk_one]
    rw [spec1]
    simp [ev]
  · have h2 : (⟨2, by norm_num⟩ : Fin 3) = 2 := rfl
    simp only [h2]
    rw [spec2]
    simp [ev]

lemma ev_section (c : K) (q : Polynomial K) :
    ev c (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) q) = q := by
  have h : (ev c).comp (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K)) = AlgHom.id K _ := by
    apply Polynomial.algHom_ext
    simp [ev]
  exact AlgHom.congr_fun h q

lemma fiberDim_pos (t : Fin 1 → K) (ht : t 0 ≠ 0) : (1 : WithBot ℕ∞) ≤ fiberDim (P K) t := by
  let φ : MvPolynomial (Fin 3) K ⧸ J t →+* Polynomial K :=
    Ideal.Quotient.lift (J t) (ev (t 0)).toRingHom (fun a ha => ev_kills t ht ha)
  have hφ : Function.Surjective φ := by
    intro q
    refine ⟨Ideal.Quotient.mk _ (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) K) q), ?_⟩
    simp only [φ, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ev_section _ q
  have h1 := ringKrullDim_le_of_surjective φ hφ
  have h2 := ringKrullDim_succ_le_ringKrullDim_polynomial (R := K)
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h2
  rw [fiberDim_eq]
  exact h2.trans h1

lemma S_eq : S (P K) 1 = {t | t 0 ≠ 0} := by
  ext t
  simp only [S, Set.mem_ofPred_eq]
  norm_num
  constructor
  · intro h ht
    rw [fiberDim_zero t ht] at h
    exact absurd h (by simp)
  · intro ht
    exact fiberDim_pos t ht

end OMA.P_mo_290250

open OMA.P_mo_290250 in
theorem OMA.solution : type_of% @OMA.S_mo_290250.main := by
  intro K _ _
  refine ⟨degree_bound, S_eq, ?_⟩
  rintro ⟨I, hI⟩
  have hzero : ∀ p ∈ I, p = 0 := by
    intro p hp
    have hv : ∀ t : Fin 1 → K, t 0 ≠ 0 → eval t p = 0 := by
      intro t ht
      have hmem : t ∈ zeroLocus K I := by
        rw [hI, S_eq]
        exact ht
      exact (mem_zeroLocus_iff.mp hmem) p hp
    have hX : (X 0 : MvPolynomial (Fin 1) K) * p = 0 := by
      apply MvPolynomial.funext
      intro t
      simp only [map_mul, eval_X, map_zero]
      by_cases ht : t 0 = 0
      · rw [ht, zero_mul]
      · rw [hv t ht, mul_zero]
    rcases mul_eq_zero.mp hX with h | h
    · exact absurd h (X_ne_zero 0)
    · exact h
  have h0 : (fun _ => (0 : K)) ∈ zeroLocus K I := by
    rw [mem_zeroLocus_iff]
    intro p hp
    rw [hzero p hp, map_zero]
  rw [hI, S_eq] at h0
  exact h0 rfl
