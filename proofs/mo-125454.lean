import OMAStatements.S_mo_125454

/-!
# Cyclically symmetric polynomials in three variables

Source: https://mathoverflow.net/questions/125454
Credit: @marcusbuffett

We show that `g₁ = x + y + z`, `g₂ = x y + y z + z x`, and `g₃ = x ^ 2 y + y ^ 2 z + z ^ 2 x`
do not generate the `ℚ`-algebra of cyclically symmetric polynomials in `x`, `y`, `z`.

Specifically, `x y z` is cyclically symmetric, but by induction on `Algebra.adjoin`, the
homogeneous components of degrees `0, 1, 2, 3` of any element in `Algebra.adjoin ℚ {g₁, g₂, g₃}`
lie in the respective spans of `{1}`, `{g₁}`, `{g₁ ^ 2, g₂}`, and `{g₁ ^ 3, g₁ * g₂, g₃}`.
Evaluating the degree-3 relation at `(1, 0, 0)`, `(1, -1, 0)`, `(1, 1, 0)`, and `(1, 1, 1)`
yields a contradiction.
-/

open MvPolynomial OMA.S_mo_125454

private lemma isHomogeneous_g₁ : g₁.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ 0).add (isHomogeneous_X ℚ 1)).add (isHomogeneous_X ℚ 2)

private lemma isHomogeneous_g₂ : g₂.IsHomogeneous 2 :=
  (((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)).add
    ((isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 2))).add
    ((isHomogeneous_X ℚ 2).mul (isHomogeneous_X ℚ 0))

private lemma isHomogeneous_g₃ : g₃.IsHomogeneous 3 :=
  ((((isHomogeneous_X ℚ 0).pow 2).mul (isHomogeneous_X ℚ 1)).add
    (((isHomogeneous_X ℚ 1).pow 2).mul (isHomogeneous_X ℚ 2))).add
    (((isHomogeneous_X ℚ 2).pow 2).mul (isHomogeneous_X ℚ 0))

private lemma isHomogeneous_xyz : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 3 :=
  ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)).mul (isHomogeneous_X ℚ 2)

private lemma homogeneousComponent_of_isHomogeneous {p : MvPolynomial (Fin 3) ℚ} {d n : ℕ}
    (hp : p.IsHomogeneous d) :
    homogeneousComponent n p = if n = d then p else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  by_cases h : n = d
  · subst h
    simp only [↓reduceIte]
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (by simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp (Ne.symm hne))
  · simp only [h, ↓reduceIte, coeff_zero]
    split_ifs with hm
    · by_contra hne
      have hmd : Finsupp.degree m = d := by
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp hne
      exact h (hm.symm.trans hmd)
    · rfl

private lemma homogeneousComponent_mul_eq (n : ℕ) (x y : MvPolynomial (Fin 3) ℚ) :
    homogeneousComponent n (x * y) =
      ∑ k ∈ Finset.range (n + 1), homogeneousComponent k x * homogeneousComponent (n - k) y := by
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : Finsupp.degree p.1 + Finsupp.degree p.2 = n := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp, hm]
    rw [Finset.sum_eq_single (Finsupp.degree p.1)]
    · have hsub : n - Finsupp.degree p.1 = Finsupp.degree p.2 := by omega
      simp [hsub]
    · intro k _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · symm
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h1 : Finsupp.degree p.1 = k
    · have h2 : Finsupp.degree p.2 ≠ n - k := by
        intro h2
        apply hm
        have hsum : Finsupp.degree m = Finsupp.degree p.1 + Finsupp.degree p.2 := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        omega
      simp [h2]
    · simp [h1]

/-- The low-degree homogeneous components of any element of `Algebra.adjoin ℚ {g₁, g₂, g₃}`
lie in the expected spans. -/
private lemma low_degree_components {f : MvPolynomial (Fin 3) ℚ}
    (hf : f ∈ Algebra.adjoin ℚ ({g₁, g₂, g₃} : Set (MvPolynomial (Fin 3) ℚ))) :
    ∃ c₀ c₁ c₂₀ c₂₁ c₃₀ c₃₁ c₃₂ : ℚ,
      homogeneousComponent 0 f = C c₀ ∧
      homogeneousComponent 1 f = C c₁ * g₁ ∧
      homogeneousComponent 2 f = C c₂₀ * g₁ ^ 2 + C c₂₁ * g₂ ∧
      homogeneousComponent 3 f = C c₃₀ * g₁ ^ 3 + C c₃₁ * (g₁ * g₂) + C c₃₂ * g₃ := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
  · rintro x (rfl | rfl | rfl)
    · refine ⟨0, 1, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_⟩ <;>
        simp [homogeneousComponent_of_isHomogeneous isHomogeneous_g₁]
    · refine ⟨0, 0, 0, 1, 0, 0, 0, ?_, ?_, ?_, ?_⟩ <;>
        simp [homogeneousComponent_of_isHomogeneous isHomogeneous_g₂]
    · refine ⟨0, 0, 0, 0, 0, 0, 1, ?_, ?_, ?_, ?_⟩ <;>
        simp [homogeneousComponent_of_isHomogeneous isHomogeneous_g₃]
  · intro r
    refine ⟨r, 0, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_⟩ <;>
      simp [algebraMap_eq, homogeneousComponent_of_isHomogeneous (isHomogeneous_C (Fin 3) r)]
  · rintro x y _ _ ⟨a₀, a₁, a₂₀, a₂₁, a₃₀, a₃₁, a₃₂, ha0, ha1, ha2, ha3⟩
      ⟨b₀, b₁, b₂₀, b₂₁, b₃₀, b₃₁, b₃₂, hb0, hb1, hb2, hb3⟩
    refine ⟨a₀ + b₀, a₁ + b₁, a₂₀ + b₂₀, a₂₁ + b₂₁, a₃₀ + b₃₀, a₃₁ + b₃₁, a₃₂ + b₃₂,
      ?_, ?_, ?_, ?_⟩ <;>
      simp only [map_add, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3] <;> ring
  · rintro x y _ _ ⟨a₀, a₁, a₂₀, a₂₁, a₃₀, a₃₁, a₃₂, ha0, ha1, ha2, ha3⟩
      ⟨b₀, b₁, b₂₀, b₂₁, b₃₀, b₃₁, b₃₂, hb0, hb1, hb2, hb3⟩
    refine ⟨a₀ * b₀,
      a₀ * b₁ + a₁ * b₀,
      a₀ * b₂₀ + a₁ * b₁ + a₂₀ * b₀,
      a₀ * b₂₁ + a₂₁ * b₀,
      a₀ * b₃₀ + a₁ * b₂₀ + a₂₀ * b₁ + a₃₀ * b₀,
      a₀ * b₃₁ + a₁ * b₂₁ + a₂₁ * b₁ + a₃₁ * b₀,
      a₀ * b₃₂ + a₃₂ * b₀,
      ?_, ?_, ?_, ?_⟩
    · simp only [homogeneousComponent_mul_eq, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_zero, ha0, hb0, map_mul]
    · simp only [homogeneousComponent_mul_eq, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, ha0, ha1, hb0, hb1,
        map_add, map_mul]
      ring
    · simp only [homogeneousComponent_mul_eq, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.reduceSub, ha0, ha1, ha2, hb0, hb1, hb2,
        map_add, map_mul]
      ring
    · simp only [homogeneousComponent_mul_eq, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.reduceSub, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3,
        map_add, map_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_125454.main := by
  intro hall
  have hsym : IsCyclicallySymmetric (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℚ) := by
    simp only [IsCyclicallySymmetric, map_mul, rename_X]
    have h0 : finRotate 3 0 = 1 := by decide
    have h1 : finRotate 3 1 = 2 := by decide
    have h2 : finRotate 3 2 = 0 := by decide
    rw [h0, h1, h2]
    ring
  obtain ⟨_, _, _, _, a, b, c, -, -, -, h3⟩ := low_degree_components (hall _ hsym)
  rw [homogeneousComponent_of_isHomogeneous isHomogeneous_xyz] at h3
  simp only [↓reduceIte] at h3
  have ev1 := congrArg (eval ![1, 0, 0]) h3
  have ev2 := congrArg (eval ![1, -1, 0]) h3
  have ev3 := congrArg (eval ![1, 1, 0]) h3
  have ev4 := congrArg (eval ![1, 1, 1]) h3
  simp only [g₁, g₂, g₃, map_add, map_mul, map_pow, eval_X, eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ev1 ev2 ev3 ev4
  linarith
