import OMAStatements.S_arxiv_2203_05404
import Mathlib

namespace OMA.S_arxiv_2203_05404

private lemma isUnit_posDef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    IsUnit A.det :=
  hA.det_pos.ne'.isUnit

private lemma inv_one_add_smul {r : ℕ} {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef)
    (hy : y.PosDef) {α : ℝ} (hα : 0 < α) :
    IsUnit (1 + α • (x * y)).det ∧
    (1 + α • (x * y))⁻¹ = y⁻¹ * (y⁻¹ + α • x)⁻¹ := by
  have hyu : IsUnit y.det := isUnit_posDef hy
  have hS : (y⁻¹ + α • x).PosDef := hy.inv.add (hx.smul hα)
  have hSu : IsUnit (y⁻¹ + α • x).det := isUnit_posDef hS
  have hfac : 1 + α • (x * y) = (y⁻¹ + α • x) * y := by
    rw [add_mul, Matrix.nonsing_inv_mul y hyu, Matrix.smul_mul]
  have hdet : IsUnit (1 + α • (x * y)).det := by
    rw [hfac, Matrix.det_mul]
    exact hSu.mul hyu
  refine ⟨hdet, ?_⟩
  apply Matrix.inv_eq_left_inv
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (y⁻¹ + α • x)⁻¹ (y⁻¹ + α • x) y,
    Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul, Matrix.nonsing_inv_mul y hyu]

private lemma posDef_conj {r : ℕ} {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef)
    (hy : y.PosDef) : (y * x * y).PosDef := by
  have hherm : (y * x * y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hy.isHermitian.eq, hx.isHermitian.eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun v hv => ?_⟩
  have hyv : y.mulVec v ≠ 0 := by
    intro h0
    apply hv
    have := congrArg (y⁻¹.mulVec ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul y (isUnit_posDef hy),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hpos := hx.dotProduct_mulVec_pos hyv
  have heq : star (y.mulVec v) ⬝ᵥ x.mulVec (y.mulVec v) = star v ⬝ᵥ (y * x * y).mulVec v := by
    rw [Matrix.star_mulVec, hy.isHermitian.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← heq]
  exact hpos

private lemma first_posDef {r : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) :
    (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))).PosDef := by
  have hyu : IsUnit y.det := isUnit_posDef hy
  have hS : (y⁻¹ + α • x).PosDef := hy.inv.add (hx.smul hα)
  have hSu : IsUnit (y⁻¹ + α • x).det := isUnit_posDef hS
  obtain ⟨_, hinvα⟩ := inv_one_add_smul hx hy hα
  have hstep : y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) =
      (y⁻¹ + α • x)⁻¹ * (1 + β • (x * y)) := by
    rw [hinvα, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv y hyu, Matrix.one_mul]
  rw [hstep]
  rcases le_or_gt β α with hβα | hαβ
  · have hlin : (y⁻¹ + α • x)⁻¹ * (1 + β • (x * y)) =
        (β / α) • y + (1 - β / α) • (y⁻¹ + α • x)⁻¹ := by
      have hdecomp : 1 + β • (x * y) =
          (β / α) • ((y⁻¹ + α • x) * y) + (1 - β / α) • 1 := by
        rw [add_mul, Matrix.nonsing_inv_mul y hyu, Matrix.smul_mul, smul_add, smul_smul,
          div_mul_cancel₀ _ hα.ne']
        have hcomb : (β / α) • (1 : Matrix (Fin r) (Fin r) ℝ) + β • (x * y) + (1 - β / α) • 1 =
            ((β / α) + (1 - β / α)) • 1 + β • (x * y) := by
          rw [add_smul]; abel
        rw [hcomb, show β / α + (1 - β / α) = 1 by ring, one_smul]
      rw [hdecomp, mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul, Matrix.mul_one]
    rw [hlin]
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · simp [div_self hα.ne', hy]
    · have h1 : 0 < β / α := div_pos hβ hα
      have h2 : 0 < 1 - β / α := by
        rw [sub_pos, div_lt_one hα]; exact hlt
      exact (hy.smul h1).add (hS.inv.smul h2)
  · have hT : (y + β • (y * x * y)).PosDef := hy.add ((posDef_conj hx hy).smul hβ)
    have hTu : IsUnit (y + β • (y * x * y)).det := isUnit_posDef hT
    have h1 : 0 < α / β := div_pos hα hβ
    have h2 : 0 < 1 - α / β := by
      rw [sub_pos, div_lt_one hβ]; exact hαβ
    have hU : ((α / β) • y⁻¹ + (1 - α / β) • (y + β • (y * x * y))⁻¹).PosDef :=
      (hy.inv.smul h1).add (hT.inv.smul h2)
    have hTfac : y + β • (y * x * y) = y * (1 + β • (x * y)) := by
      rw [mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
    obtain ⟨hβu, hinvβ⟩ := inv_one_add_smul hx hy hβ
    have hTinv : (y + β • (y * x * y))⁻¹ = (1 + β • (x * y))⁻¹ * y⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [hTfac, Matrix.mul_assoc, ← Matrix.mul_assoc y⁻¹ y, Matrix.nonsing_inv_mul y hyu,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hβu]
    have hprod : ((α / β) • y⁻¹ + (1 - α / β) • (y + β • (y * x * y))⁻¹) *
        ((y⁻¹ + α • x)⁻¹ * (1 + β • (x * y))) = 1 := by
      have hUeq : (α / β) • y⁻¹ + (1 - α / β) • (y + β • (y * x * y))⁻¹ =
          (1 + β • (x * y))⁻¹ * (y⁻¹ + α • x) := by
        rw [hTinv]
        have hdecomp : y⁻¹ + α • x =
            (α / β) • ((1 + β • (x * y)) * y⁻¹) + (1 - α / β) • y⁻¹ := by
          rw [add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv y hyu, Matrix.mul_one, smul_add, smul_smul,
            div_mul_cancel₀ _ hβ.ne']
          have hcomb : (α / β) • y⁻¹ + α • x + (1 - α / β) • y⁻¹ =
              ((α / β) + (1 - α / β)) • y⁻¹ + α • x := by
            rw [add_smul]; abel
          rw [hcomb, show α / β + (1 - α / β) = 1 by ring, one_smul]
        rw [hdecomp, mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hβu, Matrix.one_mul]
      rw [hUeq, Matrix.mul_assoc, ← Matrix.mul_assoc (y⁻¹ + α • x),
        Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul, Matrix.nonsing_inv_mul _ hβu]
    have hinvU : ((α / β) • y⁻¹ + (1 - α / β) • (y + β • (y * x * y))⁻¹)⁻¹ =
        (y⁻¹ + α • x)⁻¹ * (1 + β • (x * y)) := Matrix.inv_eq_right_inv hprod
    rw [← hinvU]
    exact hU.inv

private lemma comm_one_add_inv {r : ℕ} {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef)
    (hy : y.PosDef) {c : ℝ} (hc : 0 < c) :
    (1 + c • (y * x))⁻¹ * y = y * (1 + c • (x * y))⁻¹ := by
  obtain ⟨hu1, _⟩ := inv_one_add_smul hy hx hc
  obtain ⟨hu2, _⟩ := inv_one_add_smul hx hy hc
  have hcomm : y * (1 + c • (x * y)) = (1 + c • (y * x)) * y := by
    rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  calc (1 + c • (y * x))⁻¹ * y
      = (1 + c • (y * x))⁻¹ * (y * (1 + c • (x * y)) * (1 + c • (x * y))⁻¹) := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one]
    _ = ((1 + c • (y * x))⁻¹ * (1 + c • (y * x))) * y * (1 + c • (x * y))⁻¹ := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = y * (1 + c • (x * y))⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hu1, Matrix.one_mul]

private theorem w_main :
    ∀ (r : ℕ) (α β : ℝ), 0 < α → 0 < β → α ≠ β →
      ∀ x y : Matrix (Fin r) (Fin r) ℝ, x.PosDef → y.PosDef →
        (F r α β x y).1.PosDef ∧ (F r α β x y).2.PosDef ∧
          F r α β (F r α β x y).1 (F r α β x y).2 = (x, y) := by
  intro r α β hα hβ _ x y hx hy
  refine ⟨first_posDef hα hβ hx hy, first_posDef hβ hα hy hx, ?_⟩
  let u := (F r α β x y).1
  let v := (F r α β x y).2
  obtain ⟨hαxy, _⟩ := inv_one_add_smul hx hy hα
  obtain ⟨hβxy, _⟩ := inv_one_add_smul hx hy hβ
  obtain ⟨hαyx, _⟩ := inv_one_add_smul hy hx hα
  obtain ⟨hβyx, _⟩ := inv_one_add_smul hy hx hβ
  have hcomm_α : (1 + α • (y * x)) * y = y * (1 + α • (x * y)) := by
    rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hcomm_β : (1 + β • (x * y)) * x = x * (1 + β • (y * x)) := by
    rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hvu : v * u = x * y := by
    show (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) *
        (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) = x * y
    calc x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) * (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)))
        = x * (1 + β • (y * x))⁻¹ * (((1 + α • (y * x)) * y) * (1 + α • (x * y))⁻¹) * (1 + β • (x * y)) := by
          simp only [Matrix.mul_assoc]
      _ = x * ((1 + β • (y * x))⁻¹ * y) * (1 + β • (x * y)) := by
          rw [hcomm_α, Matrix.mul_assoc y, Matrix.mul_nonsing_inv _ hαxy, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = x * y * ((1 + β • (x * y))⁻¹ * (1 + β • (x * y))) := by
          rw [comm_one_add_inv hx hy hβ]; simp only [Matrix.mul_assoc]
      _ = x * y := by
          rw [Matrix.nonsing_inv_mul _ hβxy, Matrix.mul_one]
  have huv : u * v = y * x := by
    show (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))) *
        (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x))) = y * x
    calc y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) * (x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))
        = y * (1 + α • (x * y))⁻¹ * (((1 + β • (x * y)) * x) * (1 + β • (y * x))⁻¹) * (1 + α • (y * x)) := by
          simp only [Matrix.mul_assoc]
      _ = y * ((1 + α • (x * y))⁻¹ * x) * (1 + α • (y * x)) := by
          rw [hcomm_β, Matrix.mul_assoc x, Matrix.mul_nonsing_inv _ hβyx, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = y * x * ((1 + α • (y * x))⁻¹ * (1 + α • (y * x))) := by
          rw [comm_one_add_inv hy hx hα]; simp only [Matrix.mul_assoc]
      _ = y * x := by
          rw [Matrix.nonsing_inv_mul _ hαyx, Matrix.mul_one]
  unfold F
  apply Prod.ext
  · show v * (1 + α • (u * v))⁻¹ * (1 + β • (u * v)) = x
    rw [huv]
    show x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) * (1 + α • (y * x))⁻¹ * (1 + β • (y * x)) = x
    rw [Matrix.mul_assoc (x * (1 + β • (y * x))⁻¹), Matrix.mul_nonsing_inv _ hαyx, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hβyx, Matrix.mul_one]
  · show u * (1 + β • (v * u))⁻¹ * (1 + α • (v * u)) = y
    rw [hvu]
    show y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) * (1 + β • (x * y))⁻¹ * (1 + α • (x * y)) = y
    rw [Matrix.mul_assoc (y * (1 + α • (x * y))⁻¹), Matrix.mul_nonsing_inv _ hβxy, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hαxy, Matrix.mul_one]

end OMA.S_arxiv_2203_05404

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := OMA.S_arxiv_2203_05404.w_main
