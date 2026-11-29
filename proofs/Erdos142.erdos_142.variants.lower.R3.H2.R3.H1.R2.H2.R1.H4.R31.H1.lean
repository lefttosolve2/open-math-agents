import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31
import Mathlib

/-!
Erdős 142, step lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H1: the graph `L^4` / additive energy identity.

With `e = ZMod.stdAddChar` (so `e j = exp (2 π i j.val / q)`) and
`Γ̂(r, s) = ∑_h e(r h + s ξ h)`, we write `|Γ̂| ^ 4 = (Γ̂ Γ̂) (conj Γ̂ conj Γ̂)` and expand it as
`∑_{a, b, c, d} e(r (a + b - c - d)) e(s (ξ a + ξ b - ξ c - ξ d))`. Summing over `r` and `s`,
orthogonality `∑_x e(x u) = q [u = 0]` turns each term into `q ^ 2` times the indicator of
`a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d`, so the total is `q ^ 2` times the additive energy of
the graph of `ξ`. The character helpers follow the `parseval_fourth` pattern of the merged
reduction `lower.R1.H2.R1.H1.R1.H1.R1.H1.R1`.
-/

namespace OMA.Erdos142_R31_H1

open Finset

variable {q : ℕ} [Fact q.Prime]

/-- The standard additive character of `ZMod q`. -/
noncomputable def e (q : ℕ) [Fact q.Prime] : AddChar (ZMod q) ℂ := ZMod.stdAddChar

lemma e_add (a b : ZMod q) : e q (a + b) = e q a * e q b := AddChar.map_add_eq_mul _ a b

lemma orth (b : ZMod q) : ∑ x : ZMod q, e q (x * b) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card, e] using h

lemma conj_e (a : ZMod q) : (starRingEnd ℂ) (e q a) = e q (-a) := by
  have h1 : e q (-a) = (e q a)⁻¹ := AddChar.map_neg_eq_inv _ a
  have h2 : ‖e q a‖ = 1 := Circle.norm_coe (ZMod.toCircle a)
  rw [h1, Complex.inv_eq_conj h2]

lemma phase_eq (j : ZMod q) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (q : ℂ)) = e q j := by
  rw [e, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma pow4_expand (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    ((‖∑ h : ZMod q, e q (r * h + s * ξ h)‖ : ℝ) : ℂ) ^ 4 =
      ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) *
          e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) := by
  set G : ℂ := ∑ h : ZMod q, e q (r * h + s * ξ h) with hG
  have hsq : ((‖G‖ : ℝ) : ℂ) ^ 2 = G * (starRingEnd ℂ) G := (Complex.mul_conj' G).symm
  have h4 : ((‖G‖ : ℝ) : ℂ) ^ 4 = (G * G) * ((starRingEnd ℂ) G * (starRingEnd ℂ) G) := by
    rw [show ((‖G‖ : ℝ) : ℂ) ^ 4 = (((‖G‖ : ℝ) : ℂ) ^ 2) ^ 2 by ring, hsq]
    ring
  rw [h4, hG, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [conj_e, conj_e]
  simp only [← e_add]
  congr 1
  ring

lemma core (ξ : ZMod q → ZMod q) :
    ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
      e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) *
        e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) =
    (q : ℂ) ^ 2 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
          ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℂ) := by
  calc ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) *
          e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2)))
      = ∑ r : ZMod q, ∑ t : ZMod q × ZMod q × ZMod q × ZMod q, ∑ s : ZMod q,
        e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) *
          e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ t : ZMod q × ZMod q × ZMod q × ZMod q, ∑ r : ZMod q, ∑ s : ZMod q,
        e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2))) *
          e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2))) := Finset.sum_comm
    _ = ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (∑ r : ZMod q, e q (r * (t.1 + t.2.1 - (t.2.2.1 + t.2.2.2)))) *
          (∑ s : ZMod q, e q (s * (ξ t.1 + ξ t.2.1 - (ξ t.2.2.1 + ξ t.2.2.2)))) :=
        Finset.sum_congr rfl fun t _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ t : ZMod q × ZMod q × ZMod q × ZMod q,
        (if t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧ ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2
          then (q : ℂ) ^ 2 else 0) := by
        simp_rw [orth, sub_eq_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ite_zero_mul_ite_zero, sq]
    _ = (q : ℂ) ^ 2 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
          ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2)).card : ℕ) : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end OMA.Erdos142_R31_H1

open OMA.Erdos142_R31_H1 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H1
  intro q _ ξ
  simp_rw [phase_eq]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [pow4_expand ξ]
  exact core ξ
