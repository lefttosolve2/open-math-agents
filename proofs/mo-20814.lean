import OMAStatements.S_mo_20814
import Mathlib

namespace MO20814L

open Matrix

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma det2 (X : SL2) : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 :=
  by simpa only [Matrix.det_fin_two] using X.2

lemma mem_center_of (X : SL2) (hb : X 0 1 = 0) (hc : X 1 0 = 0) :
    X ∈ Subgroup.center SL2 := by
  have hd := det2 X
  simp only [hb, hc, mul_zero, sub_zero] at hd
  obtain h | h := Int.eq_one_or_neg_one_of_mul_eq_one' hd
  all_goals
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨X 0 0, by rw [h.1]; decide, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hb, hc, h.1, h.2]

lemma offdiag (X : SL2) (h : X ∈ Subgroup.center SL2) :
    X 0 1 = 0 ∧ X 1 0 = 0 := by
  obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  constructor <;> rw [← hr, Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp

lemma trace_zero (X : SL2) (h1 : X ∉ Subgroup.center SL2) (h2 : X ^ 2 ∈ Subgroup.center SL2) :
    X 0 0 + X 1 1 = 0 := by
  obtain ⟨hb, hc⟩ := offdiag _ h2
  simp only [pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hb hc
  by_contra ht
  apply h1
  apply mem_center_of
  · exact (mul_eq_zero.mp (show X 0 1 * (X 0 0 + X 1 1) = 0 by linear_combination hb)).resolve_right ht
  · exact (mul_eq_zero.mp (show X 1 0 * (X 0 0 + X 1 1) = 0 by linear_combination hc)).resolve_right ht

lemma trace_sq (X : SL2) (h1 : X ∉ Subgroup.center SL2) (h3 : X ^ 3 ∈ Subgroup.center SL2) :
    (X 0 0 + X 1 1) ^ 2 = 1 := by
  obtain ⟨hb, hc⟩ := offdiag _ h3
  have hd := det2 X
  simp only [pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hb hc
  by_contra ht
  apply h1
  apply mem_center_of
  · refine (mul_eq_zero.mp (show X 0 1 * ((X 0 0 + X 1 1) ^ 2 - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr ht)
    linear_combination hb + X 0 1 * hd
  · refine (mul_eq_zero.mp (show X 1 0 * ((X 0 0 + X 1 1) ^ 2 - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr ht)
    linear_combination hc + X 1 0 * hd

lemma final (A C : SL2) (hA : A 0 0 + A 1 1 = 0) (hAC : (A * C) 0 0 + (A * C) 1 1 = 0)
    (hC : (C 0 0 + C 1 1) ^ 2 = 1) : False := by
  have dA := det2 A
  have dC := det2 C
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hAC
  have hd : A 1 1 = - A 0 0 := by linarith
  rw [hd] at dA hAC
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set p := C 0 0
  set q := C 0 1
  set r := C 1 0
  set s := C 1 1
  have key : (b * r - c * q) ^ 2 + 3 + (p - s) ^ 2 + 3 * a ^ 2 = 0 := by
    linear_combination (a*p + b*r + c*q - a*s - 2*a*(p-s)) * hAC + 4*q*r * dA - 4*(a^2+1) * dC + (a^2+1) * hC
  nlinarith [sq_nonneg (b * r - c * q), sq_nonneg (p - s), sq_nonneg a]

end MO20814L

open MO20814L in
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  have lift : ∀ x : Equiv.Perm (Fin 3), ∃ X : SL2, f x = (QuotientGroup.mk X) :=
    fun x => (QuotientGroup.mk_surjective (f x)).imp fun _ h => h.symm
  have notc : ∀ x X, f x = (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) →
      x ≠ 1 → X ∉ Subgroup.center SL2 := by
    intro x X hx hne hX
    apply hne
    apply hf
    rw [hx, map_one]
    exact (QuotientGroup.eq_one_iff X).mpr hX
  have powc : ∀ x X (n : ℕ),
      f x = (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) →
      x ^ n = 1 → X ^ n ∈ Subgroup.center SL2 := by
    intro x X n hx hn
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hx, ← map_pow, hn, map_one]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  obtain ⟨A, hA⟩ := lift σ
  obtain ⟨C, hC⟩ := lift τ
  have hAC : f (σ * τ) = (QuotientGroup.mk (A * C) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) := by
    rw [map_mul, hA, hC, QuotientGroup.mk_mul]
  have t1 := trace_zero A (notc σ A hA (by decide)) (powc σ A 2 hA (by decide))
  have t2 := trace_zero (A * C) (notc _ _ hAC (by decide)) (powc _ _ 2 hAC (by decide))
  have t3 := trace_sq C (notc τ C hC (by decide)) (powc τ C 3 hC (by decide))
  exact final A C t1 t2 t3
