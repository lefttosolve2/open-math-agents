import OMAStatements.S_mo_142009

open MvPolynomial

namespace OMA.P_mo_142009

open OMA.S_mo_142009

noncomputable def F : R := X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5

def SI : Set (Fin 5 →₀ ℕ) := {Finsupp.single 0 4, Finsupp.single 1 4, Finsupp.single 2 4}

lemma hp (i j : Fin 5) : pderiv i ((X j : R) ^ 5) = X j ^ 4 * (C 5 * pderiv i (X j)) := by
  have h : (5 - 1 : ℕ) = 4 := rfl
  have h5 : ((5 : ℕ) : R) = C (5 : ℂ) := by rw [← C_eq_coe_nat]; norm_num
  rw [pderiv_pow, h, h5]; ring

lemma pd0 : pderiv 0 F = C 5 * (X 0 : R) ^ 4 := by
  unfold F
  rw [map_add, map_add, hp, hp, hp, pderiv_X_self, pderiv_X_of_ne (by decide),
    pderiv_X_of_ne (by decide)]; ring

lemma pd1 : pderiv 1 F = C 5 * (X 1 : R) ^ 4 := by
  unfold F
  rw [map_add, map_add, hp, hp, hp, pderiv_X_self, pderiv_X_of_ne (by decide),
    pderiv_X_of_ne (by decide)]; ring

lemma pd2 : pderiv 2 F = C 5 * (X 2 : R) ^ 4 := by
  unfold F
  rw [map_add, map_add, hp, hp, hp, pderiv_X_self, pderiv_X_of_ne (by decide),
    pderiv_X_of_ne (by decide)]; ring

lemma jac_eq : jac F = Ideal.span ((fun s => monomial s (1:ℂ)) '' SI) := by
  have hm : ∀ j : Fin 5, (monomial (Finsupp.single j 4) (1:ℂ) : R) = X j ^ 4 :=
    fun j => (X_pow_eq_monomial).symm
  apply le_antisymm
  · unfold jac
    rw [Ideal.span_le]
    have hX : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 →
        (X j : R) ^ 4 ∈ Ideal.span ((fun s => monomial s (1:ℂ)) '' SI) := by
      intro j hj
      apply Ideal.subset_span
      refine ⟨Finsupp.single j 4, ?_, hm j⟩
      rcases hj with rfl | rfl | rfl <;> simp [SI]
    have h0 := hX 0 (Or.inl rfl)
    have h1 := hX 1 (Or.inr (Or.inl rfl))
    have h2 := hX 2 (Or.inr (Or.inr rfl))
    intro g hg
    rcases hg with rfl | ⟨i, rfl⟩
    · have : F = X 0 * X 0 ^ 4 + X 1 * X 1 ^ 4 + X 2 * X 2 ^ 4 := by unfold F; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h0)
        (Ideal.mul_mem_left _ _ h1)) (Ideal.mul_mem_left _ _ h2)
    · show pderiv i F ∈ Ideal.span ((fun s => monomial s (1:ℂ)) '' SI)
      unfold F
      rw [map_add, map_add, hp, hp, hp]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h0)
        (Ideal.mul_mem_right _ _ h1)) (Ideal.mul_mem_right _ _ h2)
  · rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hF : ∀ i, pderiv i F ∈ jac F :=
      fun i => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hc : (C (1/5:ℂ) : R) * C 5 = 1 := by rw [← C_mul]; norm_num
    simp only [SI, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · have : (monomial (Finsupp.single 0 4) (1:ℂ) : R) = C (1/5) * pderiv 0 F := by
        rw [pd0, ← mul_assoc, hc, one_mul, hm]
      show (monomial (Finsupp.single 0 4) (1:ℂ) : R) ∈ jac F
      rw [this]; exact Ideal.mul_mem_left _ _ (hF 0)
    · have : (monomial (Finsupp.single 1 4) (1:ℂ) : R) = C (1/5) * pderiv 1 F := by
        rw [pd1, ← mul_assoc, hc, one_mul, hm]
      show (monomial (Finsupp.single 1 4) (1:ℂ) : R) ∈ jac F
      rw [this]; exact Ideal.mul_mem_left _ _ (hF 1)
    · have : (monomial (Finsupp.single 2 4) (1:ℂ) : R) = C (1/5) * pderiv 2 F := by
        rw [pd2, ← mul_assoc, hc, one_mul, hm]
      show (monomial (Finsupp.single 2 4) (1:ℂ) : R) ∈ jac F
      rw [this]; exact Ideal.mul_mem_left _ _ (hF 2)

lemma memI (f : R) : f ∈ jac F ↔ ∀ m ∈ f.support, 4 ≤ m 0 ∨ 4 ≤ m 1 ∨ 4 ≤ m 2 := by
  rw [jac_eq, mem_ideal_span_monomial_image]
  simp [SI, Finsupp.single_le_iff]

lemma J_eq : jac F ⊔ Ideal.span {(X 3 : R)} =
    Ideal.span ((fun s => monomial s (1:ℂ)) '' (SI ∪ {Finsupp.single 3 1})) := by
  have hX : (X 3 : R) = monomial (Finsupp.single 3 1) 1 := rfl
  rw [jac_eq, hX, ← Ideal.span_union, Set.image_union, Set.image_singleton]

lemma memJ (f : R) : f ∈ jac F ⊔ Ideal.span {(X 3 : R)} ↔
    ∀ m ∈ f.support, 4 ≤ m 0 ∨ 4 ≤ m 1 ∨ 4 ≤ m 2 ∨ 1 ≤ m 3 := by
  rw [J_eq, mem_ideal_span_monomial_image]
  simp [SI, Finsupp.single_le_iff]
  exact ⟨fun h m hm => by have := h m hm; tauto, fun h m hm => by have := h m hm; tauto⟩

lemma K_eq : jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)} =
    Ideal.span ((fun s => monomial s (1:ℂ)) ''
      (SI ∪ {Finsupp.single 3 1} ∪ {Finsupp.single 4 1})) := by
  have hX : (X 4 : R) = monomial (Finsupp.single 4 1) 1 := rfl
  rw [J_eq, hX, ← Ideal.span_union, Set.image_union (s := SI ∪ {Finsupp.single 3 1}),
    Set.image_singleton]

lemma memK (f : R) : f ∈ jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)} ↔
    ∀ m ∈ f.support, 4 ≤ m 0 ∨ 4 ≤ m 1 ∨ 4 ≤ m 2 ∨ 1 ≤ m 3 ∨ 1 ≤ m 4 := by
  rw [K_eq, mem_ideal_span_monomial_image]
  simp [SI, Finsupp.single_le_iff]
  exact ⟨fun h m hm => by have := h m hm; tauto, fun h m hm => by have := h m hm; tauto⟩

lemma supp_mul_X (f : R) (i : Fin 5) (m : Fin 5 →₀ ℕ) (hm : m ∈ f.support) :
    m + Finsupp.single i 1 ∈ (f * X i).support := by
  rw [mem_support_iff] at hm ⊢
  rwa [coeff_mul_X]

lemma fin5 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

lemma F_ne : F ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ => (1:ℂ))) h
  norm_num [F] at this

lemma F_hom : F.IsHomogeneous 5 :=
  ((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)

lemma zl (a : Fin 5 → ℂ) : (∀ f ∈ jac F, eval a f = 0) ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  constructor
  · intro h
    have hx : ∀ j : Fin 5, (j = 0 ∨ j = 1 ∨ j = 2) → a j = 0 := by
      intro j hj
      have hmem : (X j : R) ^ 4 ∈ jac F := by
        rw [memI, X_pow_eq_monomial]
        intro m hm
        rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        rcases hj with rfl | rfl | rfl <;> simp
      have := h _ hmem
      simpa using this
    exact ⟨hx 0 (by simp), hx 1 (by simp), hx 2 (by simp)⟩
  · rintro ⟨h0, h1, h2⟩ f hf
    rw [memI] at hf
    rw [eval_eq']
    apply Finset.sum_eq_zero
    intro m hm
    have : ∏ i, a i ^ m i = 0 := by
      rcases hf m hm with h | h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h0]; exact zero_pow (by omega))
      · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [h1]; exact zero_pow (by omega))
      · exact Finset.prod_eq_zero (Finset.mem_univ 2) (by rw [h2]; exact zero_pow (by omega))
    rw [this, mul_zero]

lemma l1 (f : R) (h : f * X 3 ∈ jac F) : f ∈ jac F := by
  rw [memI] at h ⊢
  intro m hm
  have := h _ (supp_mul_X f 3 m hm)
  simpa [Finsupp.single_apply] using this

lemma l2 (f : R) (h : f * X 4 ∈ jac F ⊔ Ideal.span {(X 3 : R)}) :
    f ∈ jac F ⊔ Ideal.span {(X 3 : R)} := by
  rw [memJ] at h ⊢
  intro m hm
  have := h _ (supp_mul_X f 4 m hm)
  simpa [Finsupp.single_apply] using this

lemma l3 (i : Fin 5) :
    (X i : R) ^ 4 ∈ jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)} := by
  rw [memK, X_pow_eq_monomial]
  intro m hm
  rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  subst hm
  rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;> simp

noncomputable def m0 : Fin 5 →₀ ℕ :=
  Finsupp.single 0 3 + Finsupp.single 1 3 + Finsupp.single 2 3

noncomputable def s : R := monomial m0 1

lemma l4 : s ∉ jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)} := by
  rw [memK]
  intro h
  have := h m0 (by simp [s, support_monomial])
  simp [m0] at this

lemma l5 (f : R) : (∀ i, f * X i ∈ jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)}) ↔
    ∃ c : ℂ, f - c • s ∈ jac F ⊔ Ideal.span {(X 3 : R)} ⊔ Ideal.span {(X 4 : R)} := by
  constructor
  · intro h
    refine ⟨coeff m0 f, ?_⟩
    rw [memK]
    intro m hm
    rw [mem_support_iff] at hm
    have hne : m ≠ m0 := by
      rintro rfl
      apply hm
      simp [s]
    have hmf : m ∈ f.support := by
      rw [mem_support_iff]
      intro h0
      apply hm
      simp [s, coeff_monomial, h0, Ne.symm hne]
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2, c3, c4⟩ := hcon
    have key : ∀ i : Fin 5, _ := fun i => (memK _).1 (h i) _ (supp_mul_X f i m hmf)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp at k0 k1 k2
    apply hne
    ext j
    rcases fin5 j with rfl | rfl | rfl | rfl | rfl <;> simp [m0] <;> omega
  · rintro ⟨c, hc⟩ i
    have : f * X i = (f - c • s) * X i + C c * (s * X i) := by rw [smul_eq_C_mul]; ring
    rw [this]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ ?_)
    rw [memK]
    have hs : s * X i = monomial (m0 + Finsupp.single i 1) 1 := by
      show monomial m0 1 * monomial (Finsupp.single i 1) 1 = _
      rw [monomial_mul, mul_one]
    rw [hs]
    intro m hm
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
    subst hm
    rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;> simp [m0]

end OMA.P_mo_142009

/-- Cone over the Fermat plane quintic: the Jacobian ideal is the monomial ideal (x0^4,x1^4,x2^4),
and all conditions reduce to monomial-support checks; the socle is spanned by (x0 x1 x2)^3. -/
theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  refine ⟨OMA.P_mo_142009.F, OMA.P_mo_142009.F_ne, OMA.P_mo_142009.F_hom, OMA.P_mo_142009.zl, ?_⟩
  exact ⟨OMA.P_mo_142009.l1, OMA.P_mo_142009.l2, OMA.P_mo_142009.l3, OMA.P_mo_142009.s,
    OMA.P_mo_142009.l4, OMA.P_mo_142009.l5⟩
