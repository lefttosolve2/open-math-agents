import OMAStatements.S_mo_337769

open MeasureTheory
open scoped Matrix

namespace OMA.S_mo_337769

private theorem sqLength_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ sqLength x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem length_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ length x := Real.sqrt_nonneg _

private theorem length_sq {n : ℕ} (x : Fin n → ℝ) :
    length x ^ 2 = sqLength x := Real.sq_sqrt (sqLength_nonneg x)

private theorem cs {n : ℕ} (x y : Fin n → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ sqLength x * sqLength y := by
  simpa [dotProduct, sqLength] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem inverse_bound {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (q : ℝ) (hq : 0 < q)
    (hX : ∀ x, q ^ 2 * sqLength x ≤ sqLength (X.transpose.mulVec x))
    (y : Fin n → ℝ) :
    length ((inverseGram X).mulVec y) ≤ length y / q ^ 2 := by
  let G := X * X.transpose
  have hgram (x : Fin n → ℝ) : x ⬝ᵥ (G.mulVec x) = sqLength (X.transpose.mulVec x) := by
    dsimp [G]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sqLength, pow_two]
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hker (x : Fin n → ℝ) (hx : G.mulVec x = 0) : x = 0 := by
    have h := hX x
    rw [← hgram, hx, dotProduct_zero] at h
    have hz : sqLength x = 0 := le_antisymm (nonpos_of_mul_nonpos_right h hq2) (sqLength_nonneg x)
    funext i
    have hterm : (x i) ^ 2 ≤ sqLength x := Finset.single_le_sum
      (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hz] at hterm
    have : (x i) ^ 2 = 0 := le_antisymm hterm (sq_nonneg _)
    simpa using this
  have hi : Function.Injective G.mulVec := by
    intro x z h
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, h, sub_self]
  have hu := (Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  let x := (inverseGram X).mulVec y
  have hxy : G.mulVec x = y := by
    change G.mulVec (G⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hu, Matrix.one_mulVec]
  have hprod : q ^ 2 * sqLength x ≤ x ⬝ᵥ y := by
    rw [← hxy, hgram]
    exact hX x
  have hcs := cs x y
  rw [← length_sq x, ← length_sq y] at hcs
  have hdot : x ⬝ᵥ y ≤ length x * length y := by
    apply le_of_sq_le_sq
    · nlinarith only [hcs]
    · exact mul_nonneg (length_nonneg x) (length_nonneg y)
  rw [← length_sq x] at hprod
  apply (le_div_iff₀ hq2).mpr
  by_cases hx : length x = 0
  · change length x * q ^ 2 ≤ length y
    rw [hx, zero_mul]
    exact length_nonneg y
  · have hxp : 0 < length x := lt_of_le_of_ne (length_nonneg x) (Ne.symm hx)
    have ht : length x * (length x * q ^ 2) ≤ length x * length y := by
      nlinarith only [hprod.trans hdot]
    exact le_of_mul_le_mul_left ht hxp

private theorem l1_equiv {n : ℕ} (x : Fin n → ℝ) :
    1 * length x ≤ l1 x ∧ l1 x ≤ Real.sqrt n * length x := by
  have hpos : 0 ≤ l1 x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs : ∑ i, |x i| ^ 2 = sqLength x := by simp [sqLength, sq_abs]
  constructor
  · have h := Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ) (f := fun i : Fin n => |x i|) (fun i _ => abs_nonneg (x i))
    rw [hs, ← length_sq x] at h
    simpa [l1] using le_of_sq_le_sq h hpos
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (length_nonneg x))
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => |x i|) (fun _ : Fin n => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (n : ℝ) 1, one_mul, hs] at h
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), length_sq]
    simpa [l1, mul_comm] using h

private theorem transfer {Ω : Type} {n p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (q : ℝ) (hq : 0 < q) (N : (Fin n → ℝ) → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hN : ∀ x, a * length x ≤ N x ∧ N x ≤ b * length x) :
    badNorm X N ((b / a) / q ^ 2) ⊆ badSpectrum X q := by
  intro ω hω
  by_contra hgood
  have hG (x : Fin n → ℝ) : q ^ 2 * sqLength x ≤ sqLength ((X ω).transpose.mulVec x) :=
    le_of_not_gt (fun h => hgood ⟨x, h⟩)
  obtain ⟨x, hx⟩ := hω
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hn : length x ≤ N x / a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using (hN x).1)
  apply (not_lt_of_ge _ ) hx
  calc
    N ((inverseGram (X ω)).mulVec x) ≤ b * length ((inverseGram (X ω)).mulVec x) := (hN _).2
    _ ≤ b * (length x / q ^ 2) :=
      mul_le_mul_of_nonneg_left (inverse_bound _ _ hq hG x) hb
    _ ≤ b * ((N x / a) / q ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn hq2.le) hb
    _ = (b / a / q ^ 2) * N x := by ring

theorem result : type_of% @OMA.S_mo_337769.main := by
  intro Ω _ μ n p X t hq hs
  constructor
  · simpa using (measure_mono (transfer X _ hq l1 1 (Real.sqrt n) zero_lt_one
      (Real.sqrt_nonneg _) l1_equiv)).trans hs
  · intro N a b ha hb hN
    exact (measure_mono (transfer X _ hq N a b ha hb hN)).trans hs

end OMA.S_mo_337769

theorem OMA.solution : type_of% @OMA.S_mo_337769.main := OMA.S_mo_337769.result
