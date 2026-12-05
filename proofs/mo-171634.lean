import OMAStatements.S_mo_171634

/-!
Known Weyl-basis construction, formalized for MO 171634.
The additive-character normalization, conjugation and orthogonality arguments
are adapted from uwe-schwarz's factory donor in PR 170486, Erdos 142, generalized here
from prime dimensions to every positive dimension. The statement is due to
marcusbuffett, PR 160728. This is a known-result experiment, not new mathematics.
-/

namespace MO171634

open Matrix OMA.S_mo_171634
open scoped BigOperators

variable {n : ℕ} [NeZero n]

lemma norm_char (t : ZMod n) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod n) :
    star (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]
  rfl

lemma sum_char (t : ZMod n) :
    ∑ ξ : ZMod n, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (n : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod n) (R' := ℂ) t
    (ZMod.isPrimitive_stdAddChar n)
  simpa [mul_comm, ZMod.card] using h

lemma product_entry (a b c d i j : ZMod n) :
    ((weyl a b)ᴴ * weyl c d) i j =
      if i + a = j + c then star (ZMod.stdAddChar (b * i)) *
        ZMod.stdAddChar (d * j) else 0 := by
  classical
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl, mul_ite]
  by_cases h : i + a = j + c <;> simp [h, eq_comm]

lemma weyl_unitary (a b : ZMod n) :
    weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff'.2
  ext i j
  change ((weyl a b)ᴴ * weyl a b) i j = (1 : Matrix (ZMod n) (ZMod n) ℂ) i j
  rw [product_entry]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, conj_char, ← AddChar.map_add_eq_mul]
    simp
  · simp [h]

lemma trace_pair (a b c d : ZMod n) :
    ((weyl a b)ᴴ * weyl c d).trace =
      if (a, b) = (c, d) then (n : ℂ) else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, product_entry]
  by_cases h : a = c
  · subst c
    simp only [ite_true]
    have he (i : ZMod n) : star (ZMod.stdAddChar (b * i)) *
        ZMod.stdAddChar (d * i) = ZMod.stdAddChar ((d-b) * i) := by
      rw [conj_char, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [he]
    rw [sum_char]
    simp [sub_eq_zero, eq_comm]
  · have hn (i : ZMod n) : i + a ≠ i + c := by simpa using h
    simp [hn, h]

end MO171634

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  classical
  intro n _ U hU
  constructor
  · intro p
    exact (Matrix.unitaryGroup (ZMod n) ℂ).mul_mem hU
      (MO171634.weyl_unitary p.1 p.2)
  · intro p q
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
    have hcancel : (U * OMA.S_mo_171634.weyl p.1 p.2)ᴴ *
        (U * OMA.S_mo_171634.weyl q.1 q.2) =
        (OMA.S_mo_171634.weyl p.1 p.2)ᴴ * OMA.S_mo_171634.weyl q.1 q.2 := by
      rw [Matrix.conjTranspose_mul]
      calc
        _ = (OMA.S_mo_171634.weyl p.1 p.2)ᴴ * (Uᴴ * U) *
            OMA.S_mo_171634.weyl q.1 q.2 := by noncomm_ring
        _ = _ := by rw [hUU]; simp
    rw [hcancel, MO171634.trace_pair]
