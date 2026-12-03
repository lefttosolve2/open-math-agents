import OMAStatements.S_mo_364731

namespace OMA.P_mo_364731

open MeasureTheory Matrix OMA.S_mo_364731

/-- Hadamard (entrywise) product of two real symmetric positive semidefinite matrices is PSD. -/
private lemma posSemidef_hadamard {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.of fun i j => A i j * B i j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hAi := congrFun (congrFun hA.isHermitian j) i
    have hBi := congrFun (congrFun hB.isHermitian j) i
    simp only [Matrix.conjTranspose_apply, star_trivial] at hAi hBi
    rw [hAi, hBi]
  · intro c
    have hAh := hA.isHermitian
    let U := hAh.eigenvectorUnitary
    let ev := hAh.eigenvalues
    have hspec : A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal ev * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      have hs := hAh.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      dsimp only [U, ev]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    have hA_ent : ∀ i j, A i j = ∑ k : Fin n, ev k * ((U : Matrix (Fin n) (Fin n) ℝ) i k * (U : Matrix (Fin n) (Fin n) ℝ) j k) := by
      intro i j
      have := congrFun (congrFun hspec i) j
      rw [this]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hquad : star c ⬝ᵥ ((Matrix.of fun i j => A i j * B i j) *ᵥ c) =
        ∑ k : Fin n, ev k * (star (fun i => c i * (U : Matrix (Fin n) (Fin n) ℝ) i k) ⬝ᵥ
          (B *ᵥ (fun i => c i * (U : Matrix (Fin n) (Fin n) ℝ) i k))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
      simp_rw [hA_ent]
      calc ∑ i, c i * ∑ j, (∑ k, ev k * ((U : Matrix (Fin n) (Fin n) ℝ) i k *
            (U : Matrix (Fin n) (Fin n) ℝ) j k)) * B i j * c j
          = ∑ i, ∑ j, ∑ k, ev k * (c i * (U : Matrix (Fin n) (Fin n) ℝ) i k *
              (B i j * (c j * (U : Matrix (Fin n) (Fin n) ℝ) j k))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k, ∑ i, ∑ j, ev k * (c i * (U : Matrix (Fin n) (Fin n) ℝ) i k *
              (B i j * (c j * (U : Matrix (Fin n) (Fin n) ℝ) j k))) := by
              trans ∑ i, ∑ k, ∑ j, ev k * (c i * (U : Matrix (Fin n) (Fin n) ℝ) i k *
                (B i j * (c j * (U : Matrix (Fin n) (Fin n) ℝ) j k)))
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
        _ = ∑ k, ev k * ∑ i, c i * (U : Matrix (Fin n) (Fin n) ℝ) i k *
              ∑ j, B i j * (c j * (U : Matrix (Fin n) (Fin n) ℝ) j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hquad]
    refine Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (hA.eigenvalues_nonneg k) ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 _)

private lemma posSemidef_hadamard_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (m : ℕ) :
    (Matrix.of fun i j => A i j ^ (m + 1)).PosSemidef := by
  induction m with
  | zero =>
    have heq : (Matrix.of fun i j => A i j ^ 1) = A := by ext i j; simp
    rw [heq]
    exact hA
  | succ m ih =>
    have heq : (Matrix.of fun i j => A i j ^ (m + 2)) =
        (Matrix.of fun i j => (Matrix.of fun i j => A i j ^ (m + 1)) i j * A i j) := by
      ext i j; simp [pow_succ]
    rw [heq]
    exact posSemidef_hadamard ih hA

private lemma cauchy_posSemidef {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (Matrix.of fun i j => (1 : ℝ) / (a i + a j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, add_comm]
  · intro c
    have hint_pair : ∀ i j : Fin n,
        IntegrableOn (fun t : ℝ => Real.exp (-(a i + a j) * t)) (Set.Ioi 0) volume ∧
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a i + a j) * t) = 1 / (a i + a j) := by
      intro i j
      have hpos : 0 < a i + a j := add_pos (ha i) (ha j)
      refine ⟨?_, ?_⟩
      · simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -(a i + a j)) (by linarith) 0
      · have h2 := integral_exp_mul_Ioi (a := -(a i + a j)) (by linarith) (0 : ℝ)
        rw [h2, mul_zero, Real.exp_zero, neg_div_neg_eq]
    have hquad : star c ⬝ᵥ ((Matrix.of fun i j => (1 : ℝ) / (a i + a j)) *ᵥ c) =
        ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin n, c i * Real.exp (-a i * t)) ^ 2 := by
      have hexp_sq : ∀ t : ℝ, (∑ i : Fin n, c i * Real.exp (-a i * t)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * Real.exp (-(a i + a j) * t) := by
        intro t
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : Real.exp (-a i * t) * Real.exp (-a j * t) = Real.exp (-(a i + a j) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc c i * Real.exp (-a i * t) * (c j * Real.exp (-a j * t))
            = c i * c j * (Real.exp (-a i * t) * Real.exp (-a j * t)) := by ring
          _ = c i * c j * Real.exp (-(a i + a j) * t) := by rw [he]
      simp_rw [hexp_sq]
      rw [integral_finset_sum _ fun i _ =>
        integrable_finset_sum _ fun j _ => (hint_pair i j).1.const_mul (c i * c j)]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum _ fun j _ => (hint_pair i j).1.const_mul (c i * c j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, (hint_pair i j).2]
      ring
    rw [hquad]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _

private lemma rankOne_posSemidef {n : ℕ} (a : Fin n → ℝ) :
    (Matrix.of fun i j => a i * a j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
  · intro c
    have h : star c ⬝ᵥ ((Matrix.of fun i j => a i * a j) *ᵥ c) = (∑ i, c i * a i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, sq,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact sq_nonneg _

private lemma coreKernel_posSemidef {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (Matrix.of fun i j => a i * a j / (a i ^ 2 + a i * a j + a j ^ 2)).PosSemidef := by
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => a i * a j / (a i + a j) ^ 2
  have hR_psd : R.PosSemidef := by
    have hC := cauchy_posSemidef a ha
    have hC2 := posSemidef_hadamard hC hC
    have hA := rankOne_posSemidef a
    have heq : R = Matrix.of fun i j =>
        (Matrix.of fun i j => a i * a j) i j *
        (Matrix.of fun i j => (1 / (a i + a j)) * (1 / (a i + a j))) i j := by
      ext i j; simp [R, div_eq_mul_inv, sq]
    rw [heq]
    exact posSemidef_hadamard hA hC2
  have hR_lt1 : ∀ i j, 0 ≤ R i j ∧ R i j < 1 := by
    intro i j
    have hai := ha i
    have haj := ha j
    have hden : 0 < (a i + a j) ^ 2 := by positivity
    refine ⟨div_nonneg (by positivity) hden.le, (div_lt_one hden).mpr (by nlinarith)⟩
  have hsum_ent : ∀ i j,
      Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, R i j ^ (m + 1))
        Filter.atTop (nhds (a i * a j / (a i ^ 2 + a i * a j + a j ^ 2))) := by
    intro i j
    have hgeom := (hasSum_geometric_of_lt_one (hR_lt1 i j).1 (hR_lt1 i j).2).tendsto_sum_nat
    have hmul := hgeom.const_mul (R i j)
    have hlim : R i j * (1 - R i j)⁻¹ = a i * a j / (a i ^ 2 + a i * a j + a j ^ 2) := by
      simp only [R, Matrix.of_apply]
      have h0 : a i + a j ≠ 0 := by positivity [ha i, ha j]
      have h1 : (a i + a j) ^ 2 ≠ 0 := by positivity [ha i, ha j]
      have h2 : a i ^ 2 + a i * a j + a j ^ 2 ≠ 0 := by positivity [ha i, ha j]
      have h3 : 1 - a i * a j / (a i + a j) ^ 2 = (a i ^ 2 + a i * a j + a j ^ 2) / (a i + a j) ^ 2 := by
        field_simp [h0, h1]; ring
      rw [h3, inv_div]
      field_simp [h0, h1, h2]
    rw [hlim] at hmul
    refine hmul.congr fun N => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    ring
  · intro c
    have htend : Filter.Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range N,
          star c ⬝ᵥ ((Matrix.of fun i j => R i j ^ (m + 1)) *ᵥ c))
        Filter.atTop
        (nhds (star c ⬝ᵥ ((Matrix.of fun i j => a i * a j / (a i ^ 2 + a i * a j + a j ^ 2)) *ᵥ c))) := by
      have hrew : ∀ N : ℕ,
          (∑ m ∈ Finset.range N, star c ⬝ᵥ ((Matrix.of fun i j => R i j ^ (m + 1)) *ᵥ c)) =
          ∑ i : Fin n, c i * ∑ j : Fin n, (∑ m ∈ Finset.range N, R i j ^ (m + 1)) * c j := by
        intro N
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
        calc ∑ m ∈ Finset.range N, ∑ i, c i * ∑ j, R i j ^ (m + 1) * c j
            = ∑ i, ∑ m ∈ Finset.range N, c i * ∑ j, R i j ^ (m + 1) * c j := Finset.sum_comm
          _ = ∑ i, c i * ∑ m ∈ Finset.range N, ∑ j, R i j ^ (m + 1) * c j := by
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i, c i * ∑ j, ∑ m ∈ Finset.range N, R i j ^ (m + 1) * c j := by
                refine Finset.sum_congr rfl fun i _ => congrArg _ Finset.sum_comm
          _ = ∑ i, c i * ∑ j, (∑ m ∈ Finset.range N, R i j ^ (m + 1)) * c j := by
                refine Finset.sum_congr rfl fun i _ => congrArg _ <|
                  Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      simp_rw [hrew]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
      exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul <|
        tendsto_finset_sum _ fun j _ => (hsum_ent i j).mul_const (c j)
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    refine Finset.sum_nonneg fun m _ => ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_hadamard_pow hR_psd m)).2 c

theorem solution : type_of% @OMA.S_mo_364731.main := by
  intro n a c ha
  let ar : Fin n → ℝ := fun i => (a i : ℝ)
  have har : ∀ i, 0 < ar i := fun i => by dsimp only [ar]; exact_mod_cast ha i
  let K : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ar i * ar j / (ar i ^ 2 + ar i * ar j + ar j ^ 2)
  have hK : K.PosSemidef := coreKernel_posSemidef ar har
  have hK2 : (Matrix.of fun i j => K i j ^ 2).PosSemidef := posSemidef_hadamard_pow hK 1
  have hK3 : (Matrix.of fun i j => K i j ^ 3).PosSemidef := posSemidef_hadamard_pow hK 2
  have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK2).2 c
  have hq3 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK3).2 c
  have hinvJ : ∀ i j, invJ (a i) (a j) = (K i j ^ 2 + K i j ^ 3) / 16 ^ 2 := by
    intro i j
    unfold invJ
    simp only [K, Matrix.of_apply, ar]
    have hden : (a i : ℝ) ^ 2 + (a i : ℝ) * (a j : ℝ) + (a j : ℝ) ^ 2 ≠ 0 := by
      have hi := har i; have hj := har j; dsimp only [ar] at hi hj; positivity
    field_simp [hden]
    ring
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, c i * c j * invJ (a i) (a j)) =
      (star c ⬝ᵥ ((Matrix.of fun i j => K i j ^ 2) *ᵥ c) +
       star c ⬝ᵥ ((Matrix.of fun i j => K i j ^ 3) *ᵥ c)) / 16 ^ 2 := by
    simp_rw [hinvJ]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  exact div_nonneg (add_nonneg hq2 hq3) (by positivity)

end OMA.P_mo_364731

theorem OMA.solution : type_of% @OMA.S_mo_364731.main :=
  OMA.P_mo_364731.solution
