import OMAStatements.S_arxiv_1803_08918
import Mathlib

open MvPolynomial OMA.S_arxiv_1803_08918 in
theorem OMA.quot_iso (n : ℕ) (l : Bool → MvPolynomial (Fin n) ℂ) :
    Nonempty ((MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) ≃ₐ[ℂ]
      (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l)) := by
  classical
  let φ : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Sum.elim X l)
  let ψ : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) :=
    (Ideal.Quotient.mkₐ ℂ (smallIdeal l)).comp φ
  have hφ : ∀ p : MvPolynomial (Fin n) ℂ, φ (rename Sum.inl p) = p := by
    intro p
    show aeval (Sum.elim X l) (rename Sum.inl p) = p
    rw [aeval_rename, Sum.elim_comp_inl]
    exact aeval_X_left_apply p
  have hφX : ∀ i : Fin n, φ (X (Sum.inl i)) = X i := by
    intro i
    show aeval (Sum.elim X l) (X (Sum.inl i)) = X i
    rw [aeval_X, Sum.elim_inl]
  have hφY : ∀ b : Bool, φ (X (Sum.inr b)) = l b := by
    intro b
    show aeval (Sum.elim X l) (X (Sum.inr b)) = l b
    rw [aeval_X, Sum.elim_inr]
  have hψ : ∀ p, ψ p = Ideal.Quotient.mk (smallIdeal l) (φ p) := fun p => rfl
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨rename Sum.inl p, by rw [hψ, hφ]⟩
  have hgenX : ∀ s : Fin n ⊕ Bool,
      (X s : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ largeIdeal l :=
    fun s => Ideal.subset_span (Or.inl ⟨s, rfl⟩)
  have hgenL : ∀ b : Bool, rename Sum.inl (l b) - X (Sum.inr b) ∈ largeIdeal l :=
    fun b => Ideal.subset_span (Or.inr ⟨b, rfl⟩)
  have hA : ∀ q ∈ smallIdeal l, rename Sum.inl q ∈ largeIdeal l := by
    intro q hq
    have hle : smallIdeal l ≤ Ideal.comap
        (rename Sum.inl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ)
        (largeIdeal l) := by
      unfold smallIdeal
      rw [Ideal.span_le]
      rintro x (⟨i, rfl⟩ | ⟨b, rfl⟩)
      · simp only [SetLike.mem_coe, Ideal.mem_comap, map_pow, rename_X]
        exact hgenX (Sum.inl i)
      · simp only [SetLike.mem_coe, Ideal.mem_comap, map_pow]
        have e : (rename Sum.inl (l b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 =
            (rename Sum.inl (l b) - X (Sum.inr b)) * (rename Sum.inl (l b) + X (Sum.inr b))
              + X (Sum.inr b) ^ 2 := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hgenL b)) (hgenX (Sum.inr b))
    exact hle hq
  have hB : ∀ p : MvPolynomial (Fin n ⊕ Bool) ℂ,
      p - rename Sum.inl (φ p) ∈ largeIdeal l := by
    intro p
    have h : (Ideal.Quotient.mkₐ ℂ (largeIdeal l)) =
        ((Ideal.Quotient.mkₐ ℂ (largeIdeal l)).comp
          (rename Sum.inl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ)).comp
          φ := by
      apply MvPolynomial.algHom_ext
      rintro (i | b)
      · simp only [AlgHom.comp_apply, hφX, rename_X]
      · simp only [AlgHom.comp_apply, hφY, Ideal.Quotient.mkₐ_eq_mk]
        rw [eq_comm, Ideal.Quotient.eq]
        exact hgenL b
    have h2 := DFunLike.congr_fun h p
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
    exact Ideal.Quotient.eq.mp h2
  have hker : RingHom.ker ψ = largeIdeal l := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem] at hp
      have h2 := Ideal.add_mem _ (hB p) (hA _ hp)
      simpa using h2
    · unfold largeIdeal
      rw [Ideal.span_le]
      rintro x (⟨s, rfl⟩ | ⟨b, rfl⟩)
      · rcases s with i | b
        · rw [SetLike.mem_coe, RingHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, map_pow, hφX]
          exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
        · rw [SetLike.mem_coe, RingHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, map_pow, hφY]
          exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem, map_sub, hφ,
          hφY, sub_self]
        exact Ideal.zero_mem _
  exact ⟨((Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)).symm⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l forms
  exact OMA.quot_iso n forms
