import OMAStatements.S_arxiv_2505_22556
import Mathlib

-- Lemma 2 and Corollary 1 of arXiv:2505.22556. Q(a u - b v) = a^2 Q(u) + b^2 Q(v) - 2 a b <u, v>,
-- and polarization shows that a linear map preserving Q preserves the form. Hence
-- Q(ix - iy) = Q(x - y) / (Q(x) Q(y)), which gives both identities; the corollary follows since
-- |Q(x) Q(y)| < 1.

namespace OMA.Proof_arxiv_2505_22556

open OMA.S_arxiv_2505_22556

theorem sum_expand {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) :
    ∑ i, (a * u i - b * v i) * (a * u i - b * v i) =
      a ^ 2 * ∑ i, u i * u i + b ^ 2 * ∑ i, v i * v i - 2 * a * b * ∑ i, u i * v i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem Q_expand {p q : ℕ} (a b : ℝ) (u v : (Fin p → ℝ) × (Fin q → ℝ)) :
    Q (a • u - b • v) = a ^ 2 * Q u + b ^ 2 * Q v - 2 * a * b * form u v := by
  have h1 := sum_expand a b u.1 v.1
  have h2 := sum_expand a b u.2 v.2
  simp only [Q, form, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  ring

theorem main_proof : ∀ (p q : ℕ)
    (O : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))),
    (∀ x, Q (O x) = Q x) →
    ∀ x y : (Fin p → ℝ) × (Fin q → ℝ), Q x ≠ 0 → Q y ≠ 0 →
      Q (inversion O x) = (Q x)⁻¹ ∧
      Q (x - y) = Q x * Q y * Q (inversion O x - inversion O y) ∧
      (|Q x| < 1 → |Q y| < 1 → Q (x - y) ≠ 0 →
        |Q (x - y)| < |Q (inversion O x - inversion O y)|) := by
  intro p q O hO x y hx hy
  have e1 : Q (x - y) = Q x + Q y - 2 * form x y := by
    have h := Q_expand 1 1 x y
    simp only [one_smul] at h
    rw [h]; ring
  have e2 : Q (O x - O y) = Q x + Q y - 2 * form (O x) (O y) := by
    have h := Q_expand 1 1 (O x) (O y)
    simp only [one_smul] at h
    rw [h, hO x, hO y]; ring
  have e3 : form (O x) (O y) = form x y := by
    have h := hO (x - y)
    rw [map_sub, e2, e1] at h
    linarith
  have k1 : Q (inversion O x) = (Q x)⁻¹ := by
    have h := Q_expand (Q x)⁻¹ 0 (O x) (O x)
    simp only [zero_smul, sub_zero] at h
    unfold inversion
    rw [h, hO x]
    field_simp
    ring
  have k2 : Q (x - y) = Q x * Q y * Q (inversion O x - inversion O y) := by
    unfold inversion
    rw [Q_expand, hO x, hO y, e3, e1]
    field_simp
    ring
  refine ⟨k1, k2, ?_⟩
  intro hx1 hy1 hne
  have hpos : 0 < |Q (inversion O x - inversion O y)| := by
    rw [abs_pos]
    intro h0
    rw [h0, mul_zero] at k2
    exact hne k2
  have hlt : |Q x| * |Q y| < 1 := by
    have h0 : 0 ≤ |Q y| := abs_nonneg _
    have h00 : 0 ≤ |Q x| := abs_nonneg _
    nlinarith
  rw [k2, abs_mul, abs_mul]
  nlinarith

end OMA.Proof_arxiv_2505_22556

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22556.main :=
  OMA.Proof_arxiv_2505_22556.main_proof
