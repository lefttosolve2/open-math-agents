import OMAStatements.S_mo_249515
import Mathlib

/-!
Zig-zag bound. Split f into its cloud averages h (constant on each cloud) and the remainder,
which sums to zero on each cloud. The cloud operator fixes the averages, is self-adjoint, and
contracts the remainder by β. The pairing is then ⟨g, g ∘ r⟩ with g = h + gp; expand it into
four terms: the first is bounded by the outer Rayleigh bound, the others by Cauchy-Schwarz.
-/

open OMA.S_mo_249515 in
theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  intro V P _ _ _ r _ B hsym _ hrow α β hα hβ hRay hNorm f hf
  show |∑ x, f x * walk r B f x| ≤ (α + β + β ^ 2) * ∑ x, f x ^ 2
  have hc : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (∑ p, f (v, p)) / Fintype.card P :=
    ⟨fun v => (∑ p, f (v, p)) / Fintype.card P, fun _ => rfl⟩
  obtain ⟨gp, hgp⟩ : ∃ gp : V × P → ℝ, ∀ x, gp x = ∑ q, B x.2 q * (f (x.1, q) - h x.1) :=
    ⟨fun x => ∑ q, B x.2 q * (f (x.1, q) - h x.1), fun _ => rfl⟩
  have hA : ∀ v, ∑ p, (f (v, p) - h v) = 0 := by
    intro v
    have h1 := hh v
    rw [eq_div_iff hc.ne'] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination -h1
  have hB : ∑ x, gp x ^ 2 ≤ β ^ 2 * ∑ x, (f x - h x.1) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have h1 := hNorm (fun p => f (v, p) - h v) (hA v)
    simp only [hgp]
    exact h1
  have hG : ∀ x, cloud B f x = h x.1 + gp x := by
    intro x
    have h1 : ∑ q, B x.2 q * f (x.1, q) - ∑ q, B x.2 q * (f (x.1, q) - h x.1) = h x.1 := by
      rw [← Finset.sum_sub_distrib]
      calc _ = ∑ q, B x.2 q * h x.1 := Finset.sum_congr rfl (fun q _ => by ring)
        _ = h x.1 := by rw [← Finset.sum_mul, hrow, one_mul]
    rw [hgp]
    show ∑ q, B x.2 q * f (x.1, q) = _
    linarith
  have hSA : ∀ H : V × P → ℝ, ∑ x, f x * (∑ q, B x.2 q * H (x.1, q)) =
      ∑ x, (∑ q, B x.2 q * f (x.1, q)) * H x := by
    intro H
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [hsym]
    ring
  have hD : ∑ x, f x * walk r B f x = ∑ x, (h x.1 + gp x) * (h (r x).1 + gp (r x)) := by
    rw [show ∑ x, f x * walk r B f x = ∑ x, cloud B f x * cloud B f (r x) from
      hSA (fun x => cloud B f (r x))]
    simp only [hG]
  have hsplit : ∑ x, (h x.1 + gp x) * (h (r x).1 + gp (r x)) =
      ∑ x, h x.1 * h (r x).1 + ∑ x, h x.1 * gp (r x) + ∑ x, gp x * h (r x).1 +
        ∑ x, gp x * gp (r x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hh0 : ∑ v, h v = 0 := by
    simp only [hh]
    rw [← Finset.sum_div, ← Fintype.sum_prod_type, hf, zero_div]
  have hX0 : ∑ x, h x.1 * h (r x).1 = (Fintype.card P : ℝ) * pairing h (outer r h) := by
    unfold pairing outer
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    show ∑ p, h v * h (r (v, p)).1 = _
    rw [← Finset.mul_sum]
    linear_combination -(h v * ∑ p, h (r (v, p)).1) * mul_inv_cancel₀ hc.ne'
  have ha : 0 ≤ ∑ v, h v ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : 0 ≤ ∑ x, (f x - h x.1) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcc : 0 ≤ ∑ x, gp x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX0b : |∑ x, h x.1 * h (r x).1| ≤ α * ((Fintype.card P : ℝ) * ∑ v, h v ^ 2) := by
    rw [hX0, abs_mul, abs_of_pos hc]
    have h1 : |pairing h (outer r h)| ≤ α * ∑ v, h v ^ 2 := hRay h hh0
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have hpy : ∀ v, ∑ p, f (v, p) ^ 2 =
      (Fintype.card P : ℝ) * h v ^ 2 + ∑ p, (f (v, p) - h v) ^ 2 := by
    intro v
    have h1 : ∑ p, f (v, p) ^ 2 =
        ∑ p, (h v ^ 2 + 2 * h v * (f (v, p) - h v) + (f (v, p) - h v) ^ 2) :=
      Finset.sum_congr rfl (fun p _ => by ring)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA v,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hE : ∑ x, f x ^ 2 = (Fintype.card P : ℝ) * ∑ v, h v ^ 2 + ∑ x, (f x - h x.1) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => hpy v)
  have hpar : ∑ x : V × P, h x.1 ^ 2 = (Fintype.card P : ℝ) * ∑ v, h v ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    show ∑ _p : P, h v ^ 2 = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hparr : ∑ x, h (r x).1 ^ 2 = (Fintype.card P : ℝ) * ∑ v, h v ^ 2 :=
    (Equiv.sum_comp r (fun x => h x.1 ^ 2)).trans hpar
  have hgpr : ∑ x, gp (r x) ^ 2 = ∑ x, gp x ^ 2 := Equiv.sum_comp r (fun x => gp x ^ 2)
  have hY : 0 ≤ β * ((Fintype.card P : ℝ) * ∑ v, h v ^ 2 + ∑ x, (f x - h x.1) ^ 2) / 2 :=
    div_nonneg (mul_nonneg hβ (add_nonneg (mul_nonneg hc.le ha) hb)) zero_le_two
  have hX1 : |∑ x, h x.1 * gp (r x)| ≤
      β * ((Fintype.card P : ℝ) * ∑ v, h v ^ 2 + ∑ x, (f x - h x.1) ^ 2) / 2 := by
    apply abs_le_of_sq_le_sq _ hY
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => h x.1) (fun x => gp (r x))
    rw [hpar, hgpr] at h1
    nlinarith [mul_le_mul_of_nonneg_left hB (mul_nonneg hc.le ha),
      mul_nonneg (sq_nonneg β) (sq_nonneg
        ((Fintype.card P : ℝ) * ∑ v, h v ^ 2 - ∑ x, (f x - h x.1) ^ 2))]
  have hX2 : |∑ x, gp x * h (r x).1| ≤
      β * ((Fintype.card P : ℝ) * ∑ v, h v ^ 2 + ∑ x, (f x - h x.1) ^ 2) / 2 := by
    apply abs_le_of_sq_le_sq _ hY
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ gp (fun x => h (r x).1)
    rw [hparr] at h1
    nlinarith [mul_le_mul_of_nonneg_right hB (mul_nonneg hc.le ha),
      mul_nonneg (sq_nonneg β) (sq_nonneg
        ((Fintype.card P : ℝ) * ∑ v, h v ^ 2 - ∑ x, (f x - h x.1) ^ 2))]
  have hX3 : |∑ x, gp x * gp (r x)| ≤ β ^ 2 * ∑ x, (f x - h x.1) ^ 2 := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (sq_nonneg β) hb)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ gp (fun x => gp (r x))
    rw [hgpr] at h1
    nlinarith [mul_le_mul hB hB hcc (mul_nonneg (sq_nonneg β) hb)]
  rw [hD, hsplit, hE]
  have t1 := abs_add_le (∑ x, h x.1 * h (r x).1 + ∑ x, h x.1 * gp (r x) +
    ∑ x, gp x * h (r x).1) (∑ x, gp x * gp (r x))
  have t2 := abs_add_le (∑ x, h x.1 * h (r x).1 + ∑ x, h x.1 * gp (r x))
    (∑ x, gp x * h (r x).1)
  have t3 := abs_add_le (∑ x, h x.1 * h (r x).1) (∑ x, h x.1 * gp (r x))
  nlinarith [mul_nonneg hα hb, mul_nonneg (sq_nonneg β) (mul_nonneg hc.le ha)]
