import OMAStatements.S_mo_226175

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_226175_Disproof

private abbrev R : Type := MvPolynomial ℕ (ZMod 2)

private noncomputable def f : ℕ → Polynomial R :=
  fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X * (Polynomial.X + 1)

private lemma intCast_mul_add_one (n : ℤ) : (n : R) * ((n : R) + 1) = 0 := by
  have hz : ((n : ZMod 2)) * ((n : ZMod 2) + 1) = 0 := by
    generalize (n : ZMod 2) = x
    fin_cases x <;> decide
  have hcast : (n : R) = MvPolynomial.C (n : ZMod 2) := by
    simp
  rw [hcast, ← map_one MvPolynomial.C, ← map_add, ← map_mul, hz, map_zero]

private lemma eval_f_intCast (i : ℕ) (n : ℤ) : (f i).eval (n : R) = 0 := by
  simp only [f, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [mul_assoc, intCast_mul_add_one, mul_zero]

private lemma hyp_holds (A : Set ℤ) :
    {e : R ⧸ Ideal.span {r : R | ∃ (i : ℕ) (n : ℤ), n ∈ A ∧
        r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)} |
      IsIdempotentElem e}.Finite := by
  set J : Ideal R := Ideal.span {r : R | ∃ (i : ℕ) (n : ℤ), n ∈ A ∧
      r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)}
  have hJ : J = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro r ⟨i, n, -, rfl⟩
    simp [eval_f_intCast]
  refine (Set.toFinite ({0, 1} : Set (R ⧸ J))).subset ?_
  intro e he
  rcases Ideal.Quotient.mk_surjective e with ⟨r, rfl⟩
  have h0 : Ideal.Quotient.mk J (r * (r - 1)) = 0 := by
    simp only [map_mul, map_sub, map_one]
    have hmul : Ideal.Quotient.mk J r * Ideal.Quotient.mk J r = Ideal.Quotient.mk J r := he
    calc
      Ideal.Quotient.mk J r * (Ideal.Quotient.mk J r - 1)
          = Ideal.Quotient.mk J r * Ideal.Quotient.mk J r - Ideal.Quotient.mk J r := by ring
      _ = 0 := by rw [hmul, sub_self]
  have hmem : r * (r - 1) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [hJ, Ideal.mem_bot] at hmem
  rcases mul_eq_zero.mp hmem with hr | hr
  · left
    simp [hr]
  · right
    have hr1 : r = 1 := sub_eq_zero.mp hr
    simp [hr1]

private noncomputable def pK : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

private noncomputable abbrev IK : Ideal (Polynomial (ZMod 2)) := Ideal.span {pK}

private abbrev K : Type := Polynomial (ZMod 2) ⧸ IK

private noncomputable def α : K := Ideal.Quotient.mk IK Polynomial.X

private lemma α_mul_add_one : α * (α + 1) = 1 := by
  have hsub : (Polynomial.X * (Polynomial.X + 1) - 1 : Polynomial (ZMod 2)) = pK := by
    have hneg : (-1 : Polynomial (ZMod 2)) = 1 := by
      rw [← Polynomial.C_1, ← map_neg]
      congr 1
    calc
      Polynomial.X * (Polynomial.X + 1) - 1
          = Polynomial.X ^ 2 + Polynomial.X + (-1 : Polynomial (ZMod 2)) := by ring
      _ = Polynomial.X ^ 2 + Polynomial.X + 1 := by rw [hneg]
  have h0 : α * (α + 1) - 1 = 0 := by
    change Ideal.Quotient.mk IK Polynomial.X * (Ideal.Quotient.mk IK Polynomial.X + 1) - 1 = 0
    rw [← map_one (Ideal.Quotient.mk IK), ← map_add, ← map_mul, ← map_sub, hsub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact sub_eq_zero.mp h0

private lemma one_ne_zero_K : (1 : K) ≠ 0 := by
  intro h
  have hmem : (1 : Polynomial (ZMod 2)) ∈ IK := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h
  have hdvd : pK ∣ 1 := Ideal.mem_span_singleton.mp hmem
  have hdeg_le : pK.natDegree ≤ (1 : Polynomial (ZMod 2)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  have hcoeff : pK.coeff 2 = 1 := by
    simp [pK, Polynomial.coeff_X, Polynomial.coeff_one]
  have hdeg_ge : 2 ≤ pK.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  rw [Polynomial.natDegree_one] at hdeg_le
  omega

private lemma concl_false :
    ¬ {e : Polynomial R ⧸ Ideal.span {p : Polynomial R | ∃ i : ℕ, p = (f i) ^ 2 - f i} |
        IsIdempotentElem e}.Finite := by
  set J : Ideal (Polynomial R) :=
    Ideal.span {p : Polynomial R | ∃ i : ℕ, p = (f i) ^ 2 - f i}
  let e : ℕ → Polynomial R ⧸ J := fun i => Ideal.Quotient.mk J (f i)
  have he_idem : ∀ i : ℕ, IsIdempotentElem (e i) := by
    intro i
    have h0 : Ideal.Quotient.mk J ((f i) ^ 2 - f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    simp only [sq, map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have he_inj : Function.Injective e := by
    intro i j hij
    let evR : R →+* K :=
      MvPolynomial.eval₂Hom ((Ideal.Quotient.mk IK).comp Polynomial.C)
        (fun k => if k = i then 1 else 0)
    let φ : Polynomial R →+* K := Polynomial.eval₂RingHom evR α
    have hφ : ∀ k : ℕ, φ (f k) = if k = i then 1 else 0 := by
      intro k
      simp only [φ, f, map_mul, map_add, map_one, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, evR, MvPolynomial.eval₂Hom_X']
      rw [mul_assoc, α_mul_add_one, mul_one]
    have hker : ∀ g ∈ J, φ g = 0 := by
      have hle : J ≤ RingHom.ker φ := by
        rw [Ideal.span_le]
        rintro g ⟨k, rfl⟩
        change φ ((f k) ^ 2 - f k) = 0
        rw [map_sub, map_pow, hφ k]
        split_ifs <;> simp
      intro g hg
      exact hle hg
    let ψ : Polynomial R ⧸ J →+* K := Ideal.Quotient.lift J φ hker
    have hψ : ψ (e i) = ψ (e j) := congrArg ψ hij
    simp only [ψ, e, Ideal.Quotient.lift_mk, hφ, if_true] at hψ
    by_contra hne
    have hji : j ≠ i := Ne.symm hne
    rw [if_neg hji] at hψ
    exact one_ne_zero_K hψ
  exact Set.infinite_of_injective_forall_mem he_inj he_idem

end OMA.S_mo_226175_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226175.main) := by
  intro h
  exact OMA.S_mo_226175_Disproof.concl_false
    (h OMA.S_mo_226175_Disproof.R ℕ OMA.S_mo_226175_Disproof.f
      OMA.S_mo_226175_Disproof.hyp_holds)
