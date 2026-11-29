import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31
import Mathlib

/-!
Erdős 142, step lower.R3.H2.R3.H1.R2.H2.R1.H4.R31.H2: Parseval for the graph of `ξ`.

With `e = ZMod.stdAddChar` (so `e j = exp (2 π i j.val / q)`) and
`Γ̂(r, s) = ∑_h e(r h + s ξ h)`, we expand `|Γ̂(r, s)| ^ 2 = Γ̂ · conj Γ̂` as
`∑_{a, b} e(r (a - b)) e(s (ξ a - ξ b))`. Summing over `r` and `s` and using orthogonality
`∑_x e(x b) = q [b = 0]` leaves `q ^ 2 #{(a, b) : a = b, ξ a = ξ b} = q ^ 3`.
-/

namespace OMA.Erdos142_R31_H2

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

lemma sq_expand (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    ((‖∑ h : ZMod q, e q (r * h + s * ξ h)‖ : ℝ) : ℂ) ^ 2 =
      ∑ t : ZMod q × ZMod q, e q (r * (t.1 - t.2)) * e q (s * (ξ t.1 - ξ t.2)) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [conj_e, ← e_add, ← e_add]
  congr 1
  ring

lemma core (ξ : ZMod q → ZMod q) :
    ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q,
      e q (r * (t.1 - t.2)) * e q (s * (ξ t.1 - ξ t.2)) = (q : ℂ) ^ 3 := by
  calc ∑ r : ZMod q, ∑ s : ZMod q, ∑ t : ZMod q × ZMod q,
        e q (r * (t.1 - t.2)) * e q (s * (ξ t.1 - ξ t.2))
      = ∑ r : ZMod q, ∑ t : ZMod q × ZMod q, ∑ s : ZMod q,
        e q (r * (t.1 - t.2)) * e q (s * (ξ t.1 - ξ t.2)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ t : ZMod q × ZMod q, ∑ r : ZMod q, ∑ s : ZMod q,
        e q (r * (t.1 - t.2)) * e q (s * (ξ t.1 - ξ t.2)) := Finset.sum_comm
    _ = ∑ t : ZMod q × ZMod q, (∑ r : ZMod q, e q (r * (t.1 - t.2))) *
        (∑ s : ZMod q, e q (s * (ξ t.1 - ξ t.2))) :=
        Finset.sum_congr rfl fun t _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ t : ZMod q × ZMod q, (if t.1 - t.2 = 0 then (q : ℂ) else 0) *
        (if ξ t.1 - ξ t.2 = 0 then (q : ℂ) else 0) := by
        simp_rw [orth]
    _ = ∑ a : ZMod q, (q : ℂ) * (q : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          have hne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
          simp only [hne, if_false, zero_mul]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
    _ = (q : ℂ) ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

end OMA.Erdos142_R31_H2

open OMA.Erdos142_R31_H2 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R1_H4_R31.H2
  intro q _ ξ
  simp_rw [phase_eq]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [sq_expand ξ]
  exact core ξ
