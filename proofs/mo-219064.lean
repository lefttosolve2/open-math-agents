import OMAStatements.S_mo_219064

open OMA.S_mo_219064

lemma aeval_scale_hom {σ k : Type} [Field k] (c : k) (g : σ → MvPolynomial σ k)
    (f : MvPolynomial σ k) (d : ℕ) (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval (fun i => MvPolynomial.C c * g i) f =
      MvPolynomial.C (c ^ d) * MvPolynomial.aeval g f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : d = ∑ i ∈ m.support, m i := hf.degree_eq_sum_deg_support hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  have hp : ∏ x ∈ m.support, (MvPolynomial.C (c ^ m x) : MvPolynomial σ k) =
      MvPolynomial.C (c ^ d) := by
    rw [← map_prod, Finset.prod_pow_eq_pow_sum, ← hd]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow]
  rw [hp]
  simp only [MvPolynomial.algebraMap_eq]
  ring

lemma act_smul {k : Type} [Field k] {m : ℕ} (c : k) (A : Matrix (Fin m) (Fin m) k)
    (d : ℕ) (f : MvPolynomial (Fin m) k) (hf : f.IsHomogeneous d) :
    act (c • A) f = c ^ d • act A f := by
  have h1 : (fun i => ∑ j, MvPolynomial.C ((c • A) i j) * (MvPolynomial.X j : MvPolynomial (Fin m) k))
      = fun i => MvPolynomial.C c * ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j := by
    funext i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [MvPolynomial.C_mul, mul_assoc]
  unfold act
  rw [h1, aeval_scale_hom c _ f d hf, MvPolynomial.C_mul']

lemma act_one {k : Type} [Field k] {m : ℕ} (f : MvPolynomial (Fin m) k) :
    act (1 : Matrix (Fin m) (Fin m) k) f = f := by
  have : (fun i => ∑ j, MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) k) i j) *
      (MvPolynomial.X j : MvPolynomial (Fin m) k)) = MvPolynomial.X := by
    funext i
    simp [Matrix.one_apply]
  unfold act
  rw [this]
  exact MvPolynomial.aeval_X_left_apply f

theorem OMA.solution : type_of% @OMA.S_mo_219064.main := by
  intro k _ _ _ n d
  refine ⟨?_, ?_⟩
  · intro f g hf hg
    constructor
    · rintro ⟨A, hA, c, hc, h⟩
      obtain ⟨u, hu⟩ := hA
      obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (A.det) (Nat.succ_pos n)
      have hl0 : l ≠ 0 := by
        rintro rfl
        have : A.det = 0 := by simpa using hl.symm
        rw [← hu] at this
        exact u.ne_zero this
      refine ⟨l⁻¹ • A, ?_, (l⁻¹) ^ d * c, mul_ne_zero (pow_ne_zero _ (inv_ne_zero hl0)) hc, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hl, inv_mul_cancel₀]
        intro h0
        rw [← hu] at h0
        exact u.ne_zero h0
      · rw [act_smul _ _ d f hf, h, smul_smul]
    · rintro ⟨A, hA, c, hc, h⟩
      exact ⟨A, by rw [hA]; exact isUnit_one, c, hc, h⟩
  · constructor
    · rintro ⟨e, rfl⟩ A hA ⟨z, rfl⟩ f hf
      rw [act_smul z 1 _ f hf, act_one]
      have : z ^ (n + 1) = 1 := by
        have := hA
        simpa [Matrix.det_smul] using this
      rw [pow_mul, this, one_pow, one_smul]
    · intro H
      have : NeZero ((n + 1 : ℕ) : k) := ⟨by exact_mod_cast Nat.succ_ne_zero n⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n + 1)
      have hdet : ((ζ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)).det) = 1 := by
        simpa [Matrix.det_smul] using hζ.pow_eq_one
      have hX : (MvPolynomial.X (0 : Fin (n + 1)) ^ d : MvPolynomial (Fin (n + 1)) k).IsHomogeneous d := by
        simpa using (MvPolynomial.isHomogeneous_X k (0 : Fin (n + 1))).pow d
      have h2 := H _ hdet ⟨ζ, rfl⟩ _ hX
      rw [act_smul ζ 1 _ _ hX, act_one] at h2
      have h3 : (ζ ^ d - 1) • (MvPolynomial.X (0 : Fin (n + 1)) ^ d : MvPolynomial (Fin (n + 1)) k) = 0 := by
        rw [sub_smul, h2, one_smul, sub_self]
      have hne : (MvPolynomial.X (0 : Fin (n + 1)) ^ d : MvPolynomial (Fin (n + 1)) k) ≠ 0 :=
        pow_ne_zero _ (MvPolynomial.X_ne_zero _)
      rcases smul_eq_zero.mp h3 with h4 | h4
      · exact hζ.dvd_of_pow_eq_one d (sub_eq_zero.mp h4)
      · exact absurd h4 hne
