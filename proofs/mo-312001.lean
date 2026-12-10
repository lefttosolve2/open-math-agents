import OMAStatements.S_mo_312001
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_312001

/-! ### Part 1: Span, Norm Multiplicativity, Kronecker Gram & Determinant -/

private lemma tensorLatVec_eq_mul {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℤ) :
    tensorLatVec B₁ B₂ C = B₁ * C.map Int.cast * B₂.transpose := by
  ext r c
  simp only [tensorLatVec, pureTensor, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma frobSqNorm_tensorLatVec_eq_kron {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B₁ B₂ C) =
      sqNorm (latVec (kronBasis B₁ B₂) (fun p => C p.1 p.2)) := by
  simp only [frobSqNorm, sqNorm, latVec, kronBasis, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, tensorLatVec, pureTensor, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma part1_span {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℤ) :
    tensorLatVec B₁ B₂ C = B₁ * C.map Int.cast * B₂.transpose ∧
    frobSqNorm (tensorLatVec B₁ B₂ C) =
      sqNorm (latVec (kronBasis B₁ B₂) (fun p => C p.1 p.2)) :=
  ⟨tensorLatVec_eq_mul B₁ B₂ C, frobSqNorm_tensorLatVec_eq_kron B₁ B₂ C⟩

private lemma part1_pureTensor_norm {n m : ℕ} (u : Fin n → ℝ) (w : Fin m → ℝ) :
    frobSqNorm (pureTensor u w) = sqNorm u * sqNorm w := by
  simp only [frobSqNorm, sqNorm, pureTensor, Matrix.of_apply, mul_pow]
  rw [Finset.sum_mul_sum]

private lemma gram_kronBasis {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (i₁ j₁ : Fin n) (i₂ j₂ : Fin m) :
    gram (kronBasis B₁ B₂) (i₁, i₂) (j₁, j₂) = gram B₁ i₁ j₁ * gram B₂ i₂ j₂ := by
  simp only [gram, kronBasis, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring

private lemma part1_kron_gram_det {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ) :
    (∀ i₁ i₂ j₁ j₂, gram (kronBasis B₁ B₂) (i₁, i₂) (j₁, j₂) = gram B₁ i₁ j₁ * gram B₂ i₂ j₂) ∧
    (kronBasis B₁ B₂).det = B₁.det ^ m * B₂.det ^ n := by
  refine ⟨fun i₁ i₂ j₁ j₂ => gram_kronBasis B₁ B₂ i₁ j₁ i₂ j₂, ?_⟩
  unfold kronBasis
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

/-! ### Helper Lemmas on Pure Tensors, `sqNorm`, and Invertibility -/

private lemma tensorLatVec_pure {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (z₁ : Fin n → ℤ) (z₂ : Fin m → ℤ) :
    tensorLatVec B₁ B₂ (Matrix.of fun i j => z₁ i * z₂ j) =
      pureTensor (latVec B₁ z₁) (latVec B₂ z₂) := by
  ext r c
  simp only [tensorLatVec, pureTensor, latVec, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Int.cast_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma frobSqNorm_tensorLatVec_pure {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (z₁ : Fin n → ℤ) (z₂ : Fin m → ℤ) :
    frobSqNorm (tensorLatVec B₁ B₂ (Matrix.of fun i j => z₁ i * z₂ j)) =
      sqNorm (latVec B₁ z₁) * sqNorm (latVec B₂ z₂) := by
  rw [tensorLatVec_pure, part1_pureTensor_norm]

private lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ sqNorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqNorm_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi : (u i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [sqNorm]

private lemma latVec_eq_zero_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (z : Fin n → ℤ) :
    latVec B z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hmul : B.mulVec (fun j => (z j : ℝ)) = 0 := by
      funext i
      simpa [latVec, Matrix.mulVec, dotProduct] using congrFun hz i
    have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
    have hzr : (fun j => (z j : ℝ)) = 0 := by
      calc (fun j => (z j : ℝ))
          = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j => (z j : ℝ)) := by simp
        _ = (B⁻¹ * B).mulVec (fun j => (z j : ℝ)) := by rw [hinv]
        _ = B⁻¹.mulVec (B.mulVec (fun j => (z j : ℝ))) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    funext j
    exact Int.cast_eq_zero.mp (congrFun hzr j)
  · rintro rfl
    funext i
    simp [latVec]

private lemma latVec_add {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (z₁ z₂ : ι → ℤ) :
    latVec B (z₁ + z₂) = latVec B z₁ + latVec B z₂ := by
  funext i
  simp only [latVec, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma latVec_sub {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (z₁ z₂ : ι → ℤ) :
    latVec B (z₁ - z₂) = latVec B z₁ - latVec B z₂ := by
  funext i
  simp only [latVec, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

private lemma isShortestSqNorm_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hB : B.det ≠ 0) (hμ : IsShortestSqNorm B μ) : 0 < μ := by
  rcases hμ.2 with ⟨z, hz, rfl⟩
  have hne : latVec B z ≠ 0 := fun h => hz ((latVec_eq_zero_iff hB z).mp h)
  have hne0 : sqNorm (latVec B z) ≠ 0 := fun h => hne ((sqNorm_eq_zero_iff _).mp h)
  exact lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hne0)

/-! ### Part 2: Universal Upper Bound & Rank-1 Equality -/

private lemma part2_upper_bound {n m : ℕ}
    (B₁ : Matrix (Fin n) (Fin n) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ) (μ₁ μ₂ : ℝ)
    (h₁ : IsShortestSqNorm B₁ μ₁) (h₂ : IsShortestSqNorm B₂ μ₂) :
    (∃ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 ∧ frobSqNorm (tensorLatVec B₁ B₂ C) = μ₁ * μ₂) ∧
    (∀ μ : ℝ, IsShortestSqNorm (kronBasis B₁ B₂) μ → μ ≤ μ₁ * μ₂) := by
  rcases h₁.2 with ⟨z₁, hz₁, hnorm₁⟩
  rcases h₂.2 with ⟨z₂, hz₂, hnorm₂⟩
  let C : Matrix (Fin n) (Fin m) ℤ := Matrix.of fun i j => z₁ i * z₂ j
  have hCne : C ≠ 0 := by
    have ⟨i₀, hi₀⟩ : ∃ i, z₁ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz₁ (funext hall)
    have ⟨j₀, hj₀⟩ : ∃ j, z₂ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hz₂ (funext hall)
    intro hC0
    have := congrFun (congrFun hC0 i₀) j₀
    simp only [C, Matrix.of_apply, Matrix.zero_apply] at this
    exact mul_ne_zero hi₀ hj₀ this
  have hCnorm : frobSqNorm (tensorLatVec B₁ B₂ C) = μ₁ * μ₂ := by
    rw [frobSqNorm_tensorLatVec_pure, hnorm₁, hnorm₂]
  refine ⟨⟨C, hCne, hCnorm⟩, ?_⟩
  intro μ hμ
  have hzne : (fun p : Fin n × Fin m => C p.1 p.2) ≠ 0 := by
    intro h0
    apply hCne
    ext i j
    exact congrFun h0 (i, j)
  have hle := hμ.1 (fun p => C p.1 p.2) hzne
  rwa [← frobSqNorm_tensorLatVec_eq_kron, hCnorm] at hle

private lemma part2_rank1 {m : ℕ}
    (B₁ : Matrix (Fin 1) (Fin 1) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ) (μ₁ μ₂ : ℝ)
    (h₁ : IsShortestSqNorm B₁ μ₁) (h₂ : IsShortestSqNorm B₂ μ₂) :
    IsShortestSqNorm (kronBasis B₁ B₂) (μ₁ * μ₂) := by
  have hμ₁_eq : μ₁ = (B₁ 0 0) ^ 2 := by
    have hle : μ₁ ≤ (B₁ 0 0) ^ 2 := by
      have h10 : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 := by
        intro h; exact one_ne_zero (congrFun h 0)
      have := h₁.1 (fun _ => 1) h10
      simpa [sqNorm, latVec] using this
    rcases h₁.2 with ⟨z₁, hz₁, hnorm₁⟩
    have hz10 : z₁ 0 ≠ 0 := by
      intro h0
      apply hz₁
      funext i
      fin_cases i
      exact h0
    have hzsq : (1 : ℝ) ≤ ((z₁ 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (z₁ 0) ^ 2 := by
        have hpos : 0 < (z₁ 0) ^ 2 := sq_pos_of_ne_zero hz10
        omega
      exact_mod_cast this
    have hge : (B₁ 0 0) ^ 2 ≤ μ₁ := by
      rw [← hnorm₁]
      simp only [sqNorm, latVec, Fin.sum_univ_one, mul_pow]
      nlinarith [sq_nonneg (B₁ 0 0)]
    linarith
  rcases part2_upper_bound B₁ B₂ μ₁ μ₂ h₁ h₂ with ⟨⟨C, hCne, hCnorm⟩, _⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    let w : Fin m → ℤ := fun j => z (0, j)
    have hw : w ≠ 0 := by
      intro hw0
      apply hz
      funext ⟨i, j⟩
      fin_cases i
      exact congrFun hw0 j
    have hsq : sqNorm (latVec (kronBasis B₁ B₂) z) = (B₁ 0 0) ^ 2 * sqNorm (latVec B₂ w) := by
      simp only [sqNorm, latVec, kronBasis, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq, hμ₁_eq]
    exact mul_le_mul_of_nonneg_left (h₂.1 w hw) (sq_nonneg _)
  · refine ⟨fun p => C p.1 p.2, ?_, ?_⟩
    · intro h0; apply hCne; ext i j; exact congrFun h0 (i, j)
    · rw [← frobSqNorm_tensorLatVec_eq_kron, hCnorm]

/-! ### Part 3: Kitaoka's Rank-2 Theorem & Pure-Tensor Rigidity -/

private lemma gram_symm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (i j : ι) :
    gram B i j = gram B j i := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma sqNorm_latVec_fin2 (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℤ) :
    sqNorm (latVec B₁ z) =
      gram B₁ 0 0 * (z 0 : ℝ) ^ 2 + 2 * gram B₁ 0 1 * (z 0 : ℝ) * (z 1 : ℝ) +
        gram B₁ 1 1 * (z 1 : ℝ) ^ 2 := by
  simp only [sqNorm, latVec, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

private lemma frobSqNorm_fin2_expand {m : ℕ}
    (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin 2) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B₁ B₂ C) =
      gram B₁ 0 0 * sqNorm (latVec B₂ (fun j => C 0 j)) +
      2 * gram B₁ 0 1 * (∑ r, latVec B₂ (fun j => C 0 j) r * latVec B₂ (fun j => C 1 j) r) +
      gram B₁ 1 1 * sqNorm (latVec B₂ (fun j => C 1 j)) := by
  have htensor : ∀ r c,
      tensorLatVec B₁ B₂ C r c =
        B₁ r 0 * latVec B₂ (fun j => C 0 j) c + B₁ r 1 * latVec B₂ (fun j => C 1 j) c := by
    intro r c
    simp only [tensorLatVec, pureTensor, latVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
  simp only [frobSqNorm, htensor, sqNorm, gram, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  have h1 : ∀ (a₀ a₁ : ℝ),
      ∑ c : Fin m, (a₀ * latVec B₂ (fun j => C 0 j) c + a₁ * latVec B₂ (fun j => C 1 j) c) ^ 2 =
        a₀ ^ 2 * ∑ c, (latVec B₂ (fun j => C 0 j) c) ^ 2 +
        2 * (a₀ * a₁) * ∑ c, latVec B₂ (fun j => C 0 j) c * latVec B₂ (fun j => C 1 j) c +
        a₁ ^ 2 * ∑ c, (latVec B₂ (fun j => C 1 j) c) ^ 2 := by
    intro a₀ a₁
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1 (B₁ 0 0) (B₁ 0 1), h1 (B₁ 1 0) (B₁ 1 1)]
  ring

private lemma sqNorm_add_eq {m : ℕ} (u w : Fin m → ℝ) :
    sqNorm (u + w) = sqNorm u + 2 * (∑ r, u r * w r) + sqNorm w := by
  simp only [sqNorm, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma sqNorm_sub_eq {m : ℕ} (u w : Fin m → ℝ) :
    sqNorm (u - w) = sqNorm u - 2 * (∑ r, u r * w r) + sqNorm w := by
  simp only [sqNorm, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma part3_kitaoka_rank2 {m : ℕ}
    (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin m) (Fin m) ℝ) (μ₂ : ℝ)
    (_hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0)
    (ha_pos : 0 < gram B₁ 0 0) (hac : gram B₁ 0 0 ≤ gram B₁ 1 1)
    (hred : 2 * |gram B₁ 0 1| ≤ gram B₁ 0 0)
    (h₂ : IsShortestSqNorm B₂ μ₂) :
    IsShortestSqNorm B₁ (gram B₁ 0 0) ∧
    IsShortestSqNorm (kronBasis B₁ B₂) (gram B₁ 0 0 * μ₂) ∧
    (∀ C : Matrix (Fin 2) (Fin m) ℤ, C ≠ 0 →
      frobSqNorm (tensorLatVec B₁ B₂ C) = gram B₁ 0 0 * μ₂ →
      ∃ (z₁ : Fin 2 → ℤ) (z₂ : Fin m → ℤ), C = Matrix.of fun i j => z₁ i * z₂ j) := by
  set a := gram B₁ 0 0
  set b := gram B₁ 0 1
  set c := gram B₁ 1 1
  have hμ₂_pos : 0 < μ₂ := isShortestSqNorm_pos hB₂ h₂
  -- 3a. IsShortestSqNorm B₁ a
  have hB₁_short : IsShortestSqNorm B₁ a := by
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [sqNorm_latVec_fin2]
      by_cases hz0 : z 0 = 0
      · have hz1 : z 1 ≠ 0 := by
          intro h1; apply hz; funext i; fin_cases i; exact hz0; exact h1
        have hsq1 : (1 : ℝ) ≤ ((z 1 : ℤ) : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ (z 1) ^ 2 := by have := sq_pos_of_ne_zero hz1; omega
          exact_mod_cast this
        simp only [hz0, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul, add_zero, zero_add]
        nlinarith
      · by_cases hz1 : z 1 = 0
        · have hsq0 : (1 : ℝ) ≤ ((z 0 : ℤ) : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ (z 0) ^ 2 := by have := sq_pos_of_ne_zero hz0; omega
            exact_mod_cast this
          simp only [hz1, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, add_zero]
          nlinarith
        · have hsq0 : (1 : ℝ) ≤ ((z 0 : ℤ) : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ (z 0) ^ 2 := by have := sq_pos_of_ne_zero hz0; omega
            exact_mod_cast this
          have hsq1 : (1 : ℝ) ≤ ((z 1 : ℤ) : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ (z 1) ^ 2 := by have := sq_pos_of_ne_zero hz1; omega
            exact_mod_cast this
          rcases le_or_gt 0 b with hb | hb
          · have hab : 2 * b ≤ a := by rwa [abs_of_nonneg hb] at hred
            have hid : a * (z 0 : ℝ) ^ 2 + 2 * b * (z 0 : ℝ) * (z 1 : ℝ) + c * (z 1 : ℝ) ^ 2 =
                (a - b) * (z 0 : ℝ) ^ 2 + (c - b) * (z 1 : ℝ) ^ 2 +
                  b * ((z 0 : ℝ) + (z 1 : ℝ)) ^ 2 := by ring
            rw [hid]
            nlinarith [sq_nonneg ((z 0 : ℝ) + (z 1 : ℝ))]
          · have hab : 2 * (-b) ≤ a := by rwa [abs_of_neg hb] at hred
            have hid : a * (z 0 : ℝ) ^ 2 + 2 * b * (z 0 : ℝ) * (z 1 : ℝ) + c * (z 1 : ℝ) ^ 2 =
                (a + b) * (z 0 : ℝ) ^ 2 + (c + b) * (z 1 : ℝ) ^ 2 +
                  (-b) * ((z 0 : ℝ) - (z 1 : ℝ)) ^ 2 := by ring
            rw [hid]
            nlinarith [sq_nonneg ((z 0 : ℝ) - (z 1 : ℝ))]
    · refine ⟨![1, 0], ?_, ?_⟩
      · intro h; exact one_ne_zero (congrFun h 0)
      · rw [sqNorm_latVec_fin2]; simp [a]
  -- 3b. Lower bound + pure-tensor rigidity for any C ≠ 0
  have hlower_and_rigid :
      ∀ C : Matrix (Fin 2) (Fin m) ℤ, C ≠ 0 →
        a * μ₂ ≤ frobSqNorm (tensorLatVec B₁ B₂ C) ∧
        (frobSqNorm (tensorLatVec B₁ B₂ C) = a * μ₂ →
          ∃ (z₁ : Fin 2 → ℤ) (z₂ : Fin m → ℤ), C = Matrix.of fun i j => z₁ i * z₂ j) := by
    intro C hCne
    let r₀ : Fin m → ℤ := fun j => C 0 j
    let r₁ : Fin m → ℤ := fun j => C 1 j
    let w₀ : Fin m → ℝ := latVec B₂ r₀
    let w₁ : Fin m → ℝ := latVec B₂ r₁
    have hexp : frobSqNorm (tensorLatVec B₁ B₂ C) =
        a * sqNorm w₀ + 2 * b * (∑ r, w₀ r * w₁ r) + c * sqNorm w₁ :=
      frobSqNorm_fin2_expand B₁ B₂ C
    by_cases hr0 : r₀ = 0
    · have hr1 : r₁ ≠ 0 := by
        intro h1; apply hCne; ext i j; fin_cases i
        · exact congrFun hr0 j
        · exact congrFun h1 j
      have hw0 : w₀ = 0 := (latVec_eq_zero_iff hB₂ r₀).mpr hr0
      have hsq0 : sqNorm w₀ = 0 := (sqNorm_eq_zero_iff w₀).mpr hw0
      have hcross : ∑ r, w₀ r * w₁ r = 0 := by simp [hw0]
      have hsq1 : μ₂ ≤ sqNorm w₁ := h₂.1 r₁ hr1
      refine ⟨?_, ?_⟩
      · rw [hexp, hsq0, hcross]; nlinarith
      · intro _
        refine ⟨![0, 1], r₁, ?_⟩
        ext i j; fin_cases i
        · change C 0 j = 0 * r₁ j
          rw [zero_mul]
          exact congrFun hr0 j
        · simp [r₁]
    · by_cases hr1 : r₁ = 0
      · have hw1 : w₁ = 0 := (latVec_eq_zero_iff hB₂ r₁).mpr hr1
        have hsq1 : sqNorm w₁ = 0 := (sqNorm_eq_zero_iff w₁).mpr hw1
        have hcross : ∑ r, w₀ r * w₁ r = 0 := by simp [hw1]
        have hsq0 : μ₂ ≤ sqNorm w₀ := h₂.1 r₀ hr0
        refine ⟨?_, ?_⟩
        · rw [hexp, hsq1, hcross]; nlinarith
        · intro _
          refine ⟨![1, 0], r₀, ?_⟩
          ext i j; fin_cases i
          · simp [r₀]
          · simp only [Matrix.of_apply]
            change C 1 j = 0 * r₀ j
            rw [zero_mul]
            exact congrFun hr1 j
      · have hsq0 : μ₂ ≤ sqNorm w₀ := h₂.1 r₀ hr0
        have hsq1 : μ₂ ≤ sqNorm w₁ := h₂.1 r₁ hr1
        rcases le_or_gt 0 b with hb | hb
        · have hab : 2 * b ≤ a := by rwa [abs_of_nonneg hb] at hred
          have hid : frobSqNorm (tensorLatVec B₁ B₂ C) =
              (a - b) * sqNorm w₀ + (c - b) * sqNorm w₁ + b * sqNorm (w₀ + w₁) := by
            rw [hexp, sqNorm_add_eq]; ring
          have hnn : 0 ≤ sqNorm (w₀ + w₁) := sqNorm_nonneg _
          refine ⟨?_, ?_⟩
          · rw [hid]; nlinarith
          · intro heq
            rw [hid] at heq
            have hb_pos : 0 < b := by nlinarith
            have hsum0 : sqNorm (w₀ + w₁) = 0 := by nlinarith
            have hadd0 : w₀ + w₁ = 0 := (sqNorm_eq_zero_iff _).mp hsum0
            have hr01 : r₀ + r₁ = 0 := by
              apply (latVec_eq_zero_iff hB₂ (r₀ + r₁)).mp
              rw [latVec_add]
              exact hadd0
            refine ⟨![1, -1], r₀, ?_⟩
            ext i j; fin_cases i
            · simp [r₀]
            · have hj := congrFun hr01 j
              simp only [Pi.add_apply, Pi.zero_apply] at hj
              change C 1 j = -1 * r₀ j
              change r₀ j + C 1 j = 0 at hj
              omega
        · have hab : 2 * (-b) ≤ a := by rwa [abs_of_neg hb] at hred
          have hid : frobSqNorm (tensorLatVec B₁ B₂ C) =
              (a + b) * sqNorm w₀ + (c + b) * sqNorm w₁ + (-b) * sqNorm (w₀ - w₁) := by
            rw [hexp, sqNorm_sub_eq]; ring
          have hnn : 0 ≤ sqNorm (w₀ - w₁) := sqNorm_nonneg _
          refine ⟨?_, ?_⟩
          · rw [hid]; nlinarith
          · intro heq
            rw [hid] at heq
            have hsub0 : sqNorm (w₀ - w₁) = 0 := by nlinarith
            have hdiff0 : w₀ - w₁ = 0 := (sqNorm_eq_zero_iff _).mp hsub0
            have hr01 : r₀ - r₁ = 0 := by
              apply (latVec_eq_zero_iff hB₂ (r₀ - r₁)).mp
              rw [latVec_sub]
              exact hdiff0
            refine ⟨![1, 1], r₀, ?_⟩
            ext i j; fin_cases i
            · simp [r₀]
            · have hj := congrFun hr01 j
              simp only [Pi.sub_apply, Pi.zero_apply] at hj
              change C 1 j = 1 * r₀ j
              change r₀ j - C 1 j = 0 at hj
              omega
  rcases part2_upper_bound B₁ B₂ a μ₂ hB₁_short h₂ with ⟨⟨C₀, hC₀ne, hC₀norm⟩, _⟩
  refine ⟨hB₁_short, ⟨?_, ?_⟩, fun C hCne heq => (hlower_and_rigid C hCne).2 heq⟩
  · intro z hz
    let C : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j => z (i, j)
    have hCne : C ≠ 0 := by
      intro h0; apply hz; funext ⟨i, j⟩; exact congrFun (congrFun h0 i) j
    rw [show sqNorm (latVec (kronBasis B₁ B₂) z) = frobSqNorm (tensorLatVec B₁ B₂ C) from
      (frobSqNorm_tensorLatVec_eq_kron B₁ B₂ C).symm]
    exact (hlower_and_rigid C hCne).1
  · refine ⟨fun p => C₀ p.1 p.2, ?_, ?_⟩
    · intro h0; apply hC₀ne; ext i j; exact congrFun h0 (i, j)
    · rw [← frobSqNorm_tensorLatVec_eq_kron, hC₀norm]

/-! ### Part 4: Steinberg's Dual-Lattice Obstruction -/

private lemma part4_steinberg {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 ∧
    tensorLatVec B (B⁻¹).transpose 1 = 1 ∧
    frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) ∧
    (∀ μ₁ μ₂ μ : ℝ,
      IsShortestSqNorm B μ₁ → IsShortestSqNorm (B⁻¹).transpose μ₂ →
      (n : ℝ) < μ₁ * μ₂ →
      IsShortestSqNorm (kronBasis B (B⁻¹).transpose) μ →
      μ < μ₁ * μ₂ ∧
      ∀ (z₁ z₂ : Fin n → ℤ),
        (Matrix.of fun i j => z₁ i * z₂ j) ≠ 0 →
        μ < frobSqNorm (tensorLatVec B (B⁻¹).transpose (Matrix.of fun i j => z₁ i * z₂ j))) := by
  have h1ne : (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at this
  have h1eq : tensorLatVec B (B⁻¹).transpose 1 = 1 := by
    rw [tensorLatVec_eq_mul, Matrix.transpose_transpose]
    have hmap : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [hmap, Matrix.mul_one]
    exact Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
  have h1norm : frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) := by
    rw [h1eq]
    simp only [frobSqNorm]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hrow]
  refine ⟨h1ne, h1eq, h1norm, ?_⟩
  intro μ₁ μ₂ μ h₁ h₂ hgt hμ
  have hμ_le_n : μ ≤ (n : ℝ) := by
    have hzne : (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) ℤ) p.1 p.2) ≠ 0 := by
      intro h0; apply h1ne; ext i j; exact congrFun h0 (i, j)
    have hle := hμ.1 (fun p => (1 : Matrix (Fin n) (Fin n) ℤ) p.1 p.2) hzne
    rwa [← frobSqNorm_tensorLatVec_eq_kron, h1norm] at hle
  refine ⟨lt_of_le_of_lt hμ_le_n hgt, ?_⟩
  intro z₁ z₂ hCne
  have hz₁ : z₁ ≠ 0 := by
    intro h0; apply hCne; ext i j; simp [h0]
  have hz₂ : z₂ ≠ 0 := by
    intro h0; apply hCne; ext i j; simp [h0]
  have hμ₁_nn : 0 ≤ μ₁ := by
    rcases h₁.2 with ⟨w, _, rfl⟩; exact sqNorm_nonneg _
  have hμ₂_nn : 0 ≤ μ₂ := by
    rcases h₂.2 with ⟨w, _, rfl⟩; exact sqNorm_nonneg _
  rw [frobSqNorm_tensorLatVec_pure]
  have hprod : μ₁ * μ₂ ≤ sqNorm (latVec B z₁) * sqNorm (latVec (B⁻¹).transpose z₂) :=
    mul_le_mul (h₁.1 z₁ hz₁) (h₂.1 z₂ hz₂) hμ₂_nn (le_trans hμ₁_nn (h₁.1 z₁ hz₁))
  linarith

/-! ### Part 5: Maximal Integral Lattices (`ℤ^n ⊗ ℤ^m` vs `A₂ ⊗ A₂`) -/

private lemma gram_det_int_of_isIntegralBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : IsIntegralBasis B) :
    ∃ d : ℤ, (gram B).det = (d : ℝ) := by
  choose G hG using hB
  have hmat : gram B = (Matrix.of G).map (Int.cast : ℤ → ℝ) := by
    ext i j; exact hG i j
  refine ⟨(Matrix.of G).det, ?_⟩
  rw [hmat]
  exact (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of G)).symm

private lemma index_sq_dvd_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {d : ℤ} (hdet : (gram B).det = (d : ℝ))
    (hover : HasStrictIntegralOverlattice B) :
    ∃ (K : Matrix ι ι ℤ), 1 < Int.natAbs K.det ∧ (Int.natAbs K.det) ^ 2 ∣ Int.natAbs d := by
  rcases hover with ⟨M, K, _, hMint, hBMK, hKgt⟩
  rcases gram_det_int_of_isIntegralBasis hMint with ⟨dM, hdM⟩
  have hgram : gram B = (K.map Int.cast).transpose * gram M * K.map Int.cast := by
    simp only [gram, hBMK, Matrix.transpose_mul, Matrix.mul_assoc]
  have hKdet : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) K).symm
  have hd_real : (d : ℝ) = ((K.det ^ 2 * dM : ℤ) : ℝ) := by
    rw [← hdet, hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hKdet, hdM]
    push_cast; ring
  have hd_int : d = K.det ^ 2 * dM := Int.cast_injective hd_real
  refine ⟨K, hKgt, Int.natAbs dM, ?_⟩
  rw [hd_int, Int.natAbs_mul, Int.natAbs_pow]

private lemma isMaximalIntegral_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMaximalIntegral (1 : Matrix ι ι ℝ) := by
  have hint : IsIntegralBasis (1 : Matrix ι ι ℝ) := by
    intro i j
    by_cases h : i = j
    · exact ⟨1, by simp [gram, h]⟩
    · exact ⟨0, by simp [gram, h]⟩
  refine ⟨hint, ?_⟩
  intro hover
  have hdet : (gram (1 : Matrix ι ι ℝ)).det = ((1 : ℤ) : ℝ) := by
    simp [gram]
  rcases index_sq_dvd_gram_det hdet hover with ⟨K, hKgt, hdvd⟩
  have h1 : (Int.natAbs K.det) ^ 2 = 1 := Nat.eq_one_of_dvd_one hdvd
  nlinarith

private lemma part5_unimodular (n m : ℕ) :
    IsMaximalIntegral (1 : Matrix (Fin n) (Fin n) ℝ) ∧
    IsMaximalIntegral (kronBasis (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hk1 : kronBasis (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [kronBasis, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  rw [hk1]
  exact ⟨isMaximalIntegral_one, isMaximalIntegral_one⟩

private lemma basisA2_gram_entries :
    gram basisA2 0 0 = 2 ∧ gram basisA2 0 1 = 1 ∧
    gram basisA2 1 0 = 1 ∧ gram basisA2 1 1 = 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gram, basisA2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    linarith
  · simp only [gram, basisA2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    linarith
  · simp only [gram, basisA2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    linarith
  · simp only [gram, basisA2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    linarith

private lemma part5_A2_witness :
    basisA2.det ≠ 0 ∧
    gram basisA2 0 0 = 2 ∧ gram basisA2 0 1 = 1 ∧
    gram basisA2 1 0 = 1 ∧ gram basisA2 1 1 = 2 ∧
    (gram basisA2).det = 3 ∧
    IsMaximalIntegral basisA2 ∧
    ¬ IsMaximalIntegral (kronBasis basisA2 basisA2) := by
  rcases basisA2_gram_entries with ⟨hg00, hg01, hg10, hg11⟩
  have hgram_det : (gram basisA2).det = 3 := by
    rw [Matrix.det_fin_two, hg00, hg01, hg10, hg11]
    norm_num
  have hA2_det_ne : basisA2.det ≠ 0 := by
    intro h0
    have hgd0 : (gram basisA2).det = 0 := by
      simp [gram, Matrix.det_mul, Matrix.det_transpose, h0]
    linarith
  have hA2_int : IsIntegralBasis basisA2 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by simpa using hg00⟩
    · exact ⟨1, by simpa using hg01⟩
    · exact ⟨1, by simpa using hg10⟩
    · exact ⟨2, by simpa using hg11⟩
  have hA2_max : IsMaximalIntegral basisA2 := by
    refine ⟨hA2_int, ?_⟩
    intro hover
    have hdet3 : (gram basisA2).det = ((3 : ℤ) : ℝ) := by exact_mod_cast hgram_det
    rcases index_sq_dvd_gram_det hdet3 hover with ⟨K, hKgt, hdvd⟩
    have hle : (Int.natAbs K.det) ^ 2 ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    nlinarith
  have hA2_tensor_not_max : ¬ IsMaximalIntegral (kronBasis basisA2 basisA2) := by
    intro hmax
    apply hmax.2
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun p q =>
        if q = (0, 0) then (1 / 3 : ℝ) else if p = q then 1 else 0
    let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
      Matrix.of fun p q =>
        if q = (0, 0) then (if p = (0, 0) then 3 else -1) else if p = q then 1 else 0
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := kronBasis basisA2 basisA2 * U
    have hUK : U * K.map (Int.cast : ℤ → ℝ) = 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [U, K, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hKdet : K.det = 3 := by
      let e : Fin 2 × Fin 2 ≃ Fin 4 :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
          left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by ext <;> simp <;> omega
          right_inv := fun ⟨k, hk⟩ => by ext; simp; omega }
      rw [← Matrix.det_reindex_self e K]
      have hre : Matrix.reindex e e K =
          !![(3 : ℤ), 0, 0, 0; -1, 1, 0, 0; -1, 0, 1, 0; -1, 0, 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, e, K]
      rw [hre]
      decide
    have hUdet_ne : U.det ≠ 0 := by
      intro hU0
      have h1 : (U * K.map (Int.cast : ℤ → ℝ)).det = 1 := by rw [hUK, Matrix.det_one]
      rw [Matrix.det_mul, hU0, zero_mul] at h1
      norm_num at h1
    have hMdet_ne : M.det ≠ 0 := by
      simp only [M, Matrix.det_mul]
      have hkdet : (kronBasis basisA2 basisA2).det = basisA2.det ^ 2 * basisA2.det ^ 2 :=
        (part1_kron_gram_det basisA2 basisA2).2
      rw [hkdet]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA2_det_ne) (pow_ne_zero 2 hA2_det_ne)) hUdet_ne
    have hBMK : kronBasis basisA2 basisA2 = M * K.map Int.cast := by
      simp only [M, Matrix.mul_assoc, hUK, Matrix.mul_one]
    have hMint : IsIntegralBasis M := by
      let G4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
        Matrix.of fun p q =>
          (if p.1 = q.1 then 2 else 1) * (if p.2 = q.2 then 2 else 1)
      let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
        Matrix.of fun p q =>
          if q = (0, 0) then 1 else if p = q then 3 else 0
      let Gint : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
        Matrix.of fun p q =>
          if p = (0, 0) ∧ q = (0, 0) then 4
          else if p = (0, 0) ∨ q = (0, 0) then 3
          else if p = q then 4
          else if p.1 ≠ q.1 ∧ p.2 ≠ q.2 then 1
          else 2
      have hG4 : gram (kronBasis basisA2 basisA2) = G4.map (Int.cast : ℤ → ℝ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        rw [gram_kronBasis, Matrix.map_apply]
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          (simp [G4, hg00, hg01, hg10, hg11]; try norm_num)
      have hU_eq : U = (1 / 3 : ℝ) • V.map (Int.cast : ℤ → ℝ) := by
        ext p q
        simp only [U, V, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
        by_cases hq : q = (0, 0)
        · simp [hq]
        · by_cases hpq : p = q <;> simp [hq, hpq]
      have hZ : V.transpose * G4 * V = (9 : ℤ) • Gint := by decide
      have hgramM : gram M = Gint.map (Int.cast : ℤ → ℝ) := by
        have h1 : gram M = U.transpose * gram (kronBasis basisA2 basisA2) * U := by
          simp only [gram, M, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1, hG4, hU_eq]
        have htr : ((1 / 3 : ℝ) • V.map (Int.cast : ℤ → ℝ)).transpose =
            (1 / 3 : ℝ) • (V.transpose).map (Int.cast : ℤ → ℝ) := by
          ext p q; simp
        rw [htr, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        have hmul : (V.transpose).map (Int.cast : ℤ → ℝ) * G4.map (Int.cast : ℤ → ℝ) *
            V.map (Int.cast : ℤ → ℝ) = (V.transpose * G4 * V).map (Int.cast : ℤ → ℝ) := by
          ext p q
          simp [Matrix.mul_apply]
        rw [hmul, hZ]
        ext p q
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
        ring
      intro p q
      exact ⟨Gint p q, by rw [hgramM, Matrix.map_apply]⟩
    exact ⟨M, K, hMdet_ne, hMint, hBMK, by rw [hKdet]; decide⟩
  exact ⟨hA2_det_ne, hg00, hg01, hg10, hg11, hgram_det, hA2_max, hA2_tensor_not_max⟩

end OMA.S_mo_312001

theorem OMA.solution : type_of% @OMA.S_mo_312001.main :=
  ⟨OMA.S_mo_312001.part1_span,
   OMA.S_mo_312001.part1_pureTensor_norm,
   OMA.S_mo_312001.part1_kron_gram_det,
   OMA.S_mo_312001.part2_upper_bound,
   OMA.S_mo_312001.part2_rank1,
   OMA.S_mo_312001.part3_kitaoka_rank2,
   OMA.S_mo_312001.part4_steinberg,
   OMA.S_mo_312001.part5_unimodular,
   OMA.S_mo_312001.part5_A2_witness⟩
