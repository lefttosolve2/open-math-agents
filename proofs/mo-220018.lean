import OMAStatements.S_mo_220018

open Matrix Finset OMA.S_mo_220018
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace OMA.X_mo_220018

abbrev RM (ι : Type*) := Matrix ι ι ℝ
abbrev CM (ι : Type*) := Matrix ι ι ℂ

noncomputable def projection {ι : Type*} [Fintype ι] (x : ι → ℝ) : RM ι :=
  (x ⬝ᵥ x)⁻¹ • vecMulVec x x

lemma projection_hermitian {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (projection x).IsHermitian := by
  change (projection x)ᴴ = _
  ext i j
  simp only [conjTranspose_apply, star_trivial, projection, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

lemma projection_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    projection x * projection x = projection x := by
  simp only [projection, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

lemma idempotent_psd {ι : Type*} [Fintype ι] {A : RM ι}
    (hs : A.IsHermitian) (h : A * A = A) : A.PosSemidef := by
  simpa only [hs.eq, h] using posSemidef_conjTranspose_mul_self A

noncomputable def oneBlock {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) (j : Fin d) :
    RM (Fin c) :=
  if κ < blockNorm x j then 1 - (κ / blockNorm x j) • (1 - projection (x j)) else 0

lemma block_psds {d c : ℕ} {κ : ℝ} (hκ : 0 < κ) (x : Fin d → Fin c → ℝ) (j : Fin d) :
    (oneBlock κ x j).PosSemidef ∧ (1 - oneBlock κ x j).PosSemidef := by
  by_cases h : κ < blockNorm x j
  · let α := κ / blockNorm x j
    let P := projection (x j)
    have hr : 0 < blockNorm x j := hκ.trans h
    have hα : 0 ≤ α := div_nonneg hκ.le hr.le
    have hα' : α ≤ 1 := (div_le_one hr).mpr h.le
    have hx : (x j) ⬝ᵥ (x j) = (blockNorm x j)^2 := by
      rw [blockNorm, Real.sq_sqrt (by positivity)]
      simp only [dotProduct, pow_two]
    have hP : P * P = P := projection_mul _ (by rw [hx]; positivity)
    have hs : P.IsHermitian := projection_hermitian _
    have hT : ((1 : RM (Fin c)) - P) * (1 - P) = 1 - P := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hP]
      abel
    have hP' : P.PosSemidef := idempotent_psd hs hP
    have hT' : (1 - P).PosSemidef := idempotent_psd (isHermitian_one.sub hs) hT
    rw [oneBlock, if_pos h]
    change (1 - α • (1 - P)).PosSemidef ∧ (1 - (1 - α • (1 - P))).PosSemidef
    constructor
    · rw [show (1 : RM (Fin c)) - α • (1 - P) = (1 - α) • 1 + α • P by
        rw [smul_sub, sub_smul, one_smul]; abel]
      exact (PosSemidef.one.smul (sub_nonneg.mpr hα')).add (hP'.smul hα)
    · rw [show (1 : RM (Fin c)) - (1 - α • (1 - P)) = α • (1 - P) by abel]
      exact hT'.smul hα
  · simp only [oneBlock, if_neg h, sub_zero]
    exact ⟨PosSemidef.zero, PosSemidef.one⟩

noncomputable def assemble {d c : ℕ} (A : Fin d → RM (Fin c)) : RM (Fin d × Fin c) :=
  fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

lemma assembled_block {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) :
    assemble (oneBlock κ x) = blockD κ x := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hr : (x i) ⬝ᵥ (x i) = (blockNorm x i)^2 := by
    rw [blockNorm, Real.sq_sqrt (by positivity)]
    simp only [dotProduct, pow_two]
  by_cases hij : i = j
  · subst j
    by_cases h : κ < blockNorm x i
    · simp [assemble, blockD, oneBlock, h, projection, hr, Matrix.one_apply, vecMulVec_apply,
        div_eq_mul_inv, mul_comm]
    · simp [assemble, blockD, oneBlock, h]
  · simp [assemble, blockD, hij]

lemma assemble_one_sub {d c : ℕ} (A : Fin d → RM (Fin c)) :
    1 - assemble A = assemble (fun i => 1 - A i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [assemble, hij, Matrix.one_apply]

lemma assemble_psd {d c : ℕ} (A : Fin d → RM (Fin c)) (hA : ∀ i, (A i).PosSemidef) :
    (assemble A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · change (assemble A)ᴴ = _
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun M : RM (Fin c) => M a b) (hA i).isHermitian.eq
      simpa [assemble] using h
    · simp [assemble, hij, Ne.symm hij]
  · intro v
    have hv (i : Fin d) (a : Fin c) :
        (assemble A *ᵥ v) (i, a) = (A i *ᵥ fun b => v (i, b)) a := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, assemble, ite_mul]
    simp only [dotProduct, Fintype.sum_prod_type, hv]
    apply Finset.sum_nonneg
    intro i _
    exact (hA i).dotProduct_mulVec_nonneg fun b => v (i, b)

lemma map_psd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : RM ι} (hA : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.map_mul]
  have h : (star B).map Complex.ofRealHom = (B.map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [Matrix.star_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

lemma map_one_sub {ι : Type*} [DecidableEq ι] (A : RM ι) :
    (1 - A).map Complex.ofRealHom = 1 - A.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.one_apply, apply_ite, Matrix.map_apply]

lemma affine_mem {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (a : A) (z : K) : 2 * z - 1 ∈ spectrum K ((2 : K) • a - 1) ↔ z ∈ spectrum K a := by
  let u := Units.mk0 (2 : K) two_ne_zero
  have hs : u • z ∈ spectrum K (u • a) ↔ z ∈ spectrum K a :=
    spectrum.smul_mem_smul_iff
  have ht : u • z + (-1 : K) ∈ spectrum K (algebraMap K A (-1) + u • a) ↔
      u • z ∈ spectrum K (u • a) := spectrum.add_mem_add_iff
  simpa [u, Units.smul_def, smul_eq_mul, sub_eq_add_neg, add_comm] using ht.trans hs

lemma norm_affine {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : CM ι}
    (ha : A.IsHermitian) {r : ℝ} (hr : ∀ l ∈ spectrum ℝ A, |2 * l - 1| ≤ r) :
    ‖(2 : ℂ) • A - 1‖ ≤ r := by
  let T : CM ι := (2 : ℂ) • A - 1
  have ht : IsSelfAdjoint T := by
    change Tᴴ = _
    simp [T, ha.eq, conjTranspose_smul]
  obtain ⟨x, hx, hnorm⟩ := (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum
    (𝕜 := ℝ) T ht).1
  let l := (x + 1) / 2
  have he : 2 * l - 1 = x := by dsimp [l]; ring
  have hT : T = (2 : ℝ) • A - 1 := by dsimp [T]; simp [two_smul]
  have hl : l ∈ spectrum ℝ A := (affine_mem A l).mp (hT ▸ (he.symm ▸ hx))
  rw [← hnorm]
  change ‖x‖ ≤ r
  rw [Real.norm_eq_abs, ← he]
  exact hr l hl

lemma norm_contraction_affine {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : CM ι}
    (hA : A.PosSemidef) (hA' : (1 - A).PosSemidef) : ‖(2 : ℂ) • A - 1‖ ≤ 1 := by
  apply norm_affine hA.isHermitian
  intro l hl
  have hl₀ : 0 ≤ l := spectrum_nonneg_of_nonneg hA.nonneg hl
  have hle : A ≤ 1 := hA'
  have hl₁ : l ≤ 1 := (CFC.le_one_iff (R := ℝ) A).mp hle l hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma non_determination : ¬ SpectralDetermination := by
  intro h
  let x (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 2 else 0
  let g (i : Fin 2 × Fin 1) : ℝ := if i.1 = 0 then 1 else 0
  let G : RM (Fin 2 × Fin 1) := diagonal g
  let H : RM (Fin 2 × Fin 1) := diagonal (1 - g)
  have hn (i : Fin 2) : blockNorm x i = if i = 0 then 2 else 0 := by
    fin_cases i <;> norm_num [blockNorm, x, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hD : blockD 1 x = G := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [blockD, hn, G, g, x, Matrix.diagonal_apply]
  have hcomp : 1 - G = H := by
    rw [show (1 : RM (Fin 2 × Fin 1)) = diagonal (1 : Fin 2 × Fin 1 → ℝ) by simp]
    exact diagonal_sub (1 : Fin 2 × Fin 1 → ℝ) g
  have hcomp' : 1 - H = G := by rw [← hcomp]; abel
  have hG : G.PosSemidef := PosSemidef.diagonal fun i => by simp [g]; split <;> norm_num
  have hH : H.PosSemidef := PosSemidef.diagonal fun i => by
    simp [g]; split <;> norm_num
  have hpoly : G.charpoly = H.charpoly := by
    simp [G, H, charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, g, mul_comm]
  have hGG : G * G = G := by
    change diagonal g * diagonal g = diagonal g
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [g]
  have hHH : H * H = H := by
    rw [← hcomp]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hGG]
    abel
  have hGH : G * H = 0 := by rw [← hcomp, mul_sub, mul_one, hGG, sub_self]
  have hHG : H * G = 0 := by rw [← hcomp, sub_mul, one_mul, hGG, sub_self]
  have hpG : productAB 1 x G = 1 := by
    unfold productAB
    rw [hD, hcomp, hGG, hHH, ← hcomp]
    abel
  have hpH : productAB 1 x H = 0 := by
    unfold productAB
    rw [hD, hcomp, hcomp', hHG, hGH, add_zero]
  have he := h 2 1 (by norm_num) (by norm_num) 1 (by norm_num) x
    (fun j => by rw [hn]; split <;> norm_num) G H hG (hcomp.symm ▸ hH) hH
    (hcomp'.symm ▸ hG) hpoly
  rw [hpG, hpH, charpoly_one, charpoly_zero] at he
  have hv := congrArg (Polynomial.eval (0 : ℝ)) he
  norm_num at hv

end OMA.X_mo_220018

open OMA.X_mo_220018

theorem OMA.solution : type_of% @OMA.S_mo_220018.main := by
  refine ⟨non_determination, ?_⟩
  intro d c hd hc κ hκ x _ G hG _ R hR h z hz
  letI : Nonempty (Fin d × Fin c) := ⟨⟨⟨0, hd⟩, ⟨0, hc⟩⟩⟩
  let D := blockD κ x
  let f : RM (Fin d × Fin c) →+* CM (Fin d × Fin c) := Complex.ofRealHom.mapMatrix
  have hD : D.PosSemidef := by
    rw [show D = assemble (oneBlock κ x) from (assembled_block κ x).symm]
    exact assemble_psd _ fun i => (block_psds hκ x i).1
  have hD' : (1 - D).PosSemidef := by
    rw [show D = assemble (oneBlock κ x) from (assembled_block κ x).symm, assemble_one_sub]
    exact assemble_psd _ fun i => (block_psds hκ x i).2
  have hGn : ‖(2 : ℂ) • f G - 1‖ ≤ R := norm_affine (map_psd hG).isHermitian h
  have hDn : ‖(2 : ℂ) • f D - 1‖ ≤ 1 :=
    norm_contraction_affine (map_psd hD) (map_one_sub D ▸ map_psd hD')
  change z ∈ spectrum ℂ (f (productAB κ x G)) at hz
  have hz' := (affine_mem (f (productAB κ x G)) z).mpr hz
  have hf : (2 : ℂ) • f (productAB κ x G) - 1 =
      ((2 : ℂ) • f G - 1) * ((2 : ℂ) • f D - 1) := by
    change (2 : ℂ) • f (G * D + (1 - G) * (1 - D)) - 1 = _
    simp only [map_add, map_mul, map_sub, map_one, two_smul]
    noncomm_ring
  rw [hf] at hz'
  exact (spectrum.norm_le_norm_of_mem hz').trans ((norm_mul_le _ _).trans
    (by nlinarith [norm_nonneg ((2 : ℂ) • f G - 1), norm_nonneg ((2 : ℂ) • f D - 1)]))
