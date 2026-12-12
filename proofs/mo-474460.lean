import OMAStatements.S_mo_474460
import Mathlib

/-!
# A family where the conductor exponent increases by one

First isolate the role of a collision with a simple root over an
arbitrary field. The family has no rational root by the integral root
test modulo two. At the prime given by the degree, every residue is a
simple root. The normalization removes the repeated pair and leaves a
separable polynomial of degree r−1.
-/

namespace OMA.S_mo_474460
open Polynomial
variable {k : Type} [Field k]

lemma distinct {f : k[X]} {a : k} : IsCoprime f (X-C a) ↔ ¬ f.IsRoot a := by
  constructor
  · rintro ⟨u,v,h⟩ z
    have b := congrArg (eval a) h
    simp [show f.eval a = 0 from z] at b
  · intro h
    have e : (f - C (f.eval a)).IsRoot a := by simp [IsRoot]
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr e
    have nz : f.eval a ≠ 0 := h
    refine ⟨C (f.eval a)⁻¹,-C (f.eval a)⁻¹*q,?_⟩
    have b : C (f.eval a)⁻¹ * C (f.eval a) = 1 := by rw [← C_mul,inv_mul_cancel₀ nz,C_1]
    linear_combination C (f.eval a)⁻¹ * hq + b

lemma test (k : Type) [Field k] (f : k[X]) (a : k) (hs : f.Separable) :
    (((f * (X-C a)).Separable ↔ ¬ f.IsRoot a) ∧
     (f.IsRoot a → ∃ q : k[X], f * (X-C a) = (X-C a)^2 * q ∧
       q.Separable ∧ ¬ q.IsRoot a ∧ q.natDegree + 1 = f.natDegree)) := by
  refine ⟨⟨fun h => distinct.mp h.isCoprime,
    fun h => hs.mul separable_X_sub_C (distinct.mpr h)⟩,?_⟩
  intro h
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr h
  have hq := hs.of_mul_right
  refine ⟨q,by ring,hq,distinct.mp hs.isCoprime.symm,?_⟩
  rw [natDegree_mul (X_sub_C_ne_zero _) hq.ne_zero,natDegree_X_sub_C,add_comm]

lemma notRat (r : ℕ) [pr : Fact (Nat.Prime r)] (hr : 5 ≤ r) :
    ∀ x : ℚ, x^r-x+(r:ℚ)≠0 := by
  intro x hx
  have hm : (family r).Monic := by
    rw [family, show (X^r-X+C (r:ℤ) : ℤ[X]) = X^r + (C (r:ℤ)-X) by ring]
    apply monic_X_pow_add
    have e : (C (r:ℤ)-X).natDegree = 1 := by compute_degree!
    exact lt_of_le_of_lt degree_le_natDegree (by rw [e]; exact_mod_cast (show 1<r by omega))
  have h : IsIntegral ℤ x := ⟨family r,hm,by simpa [family] using hx⟩
  obtain ⟨m,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (m:ℚ)^r - m + r = 0 at hx
  have a : m^r - m + (r:ℤ) = 0 := by exact_mod_cast hx
  have b := congrArg (Int.cast : ℤ → ZMod 2) a
  push_cast at b
  have c : (r : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod r, (pr.out.mod_two_eq_one_iff_ne_two).mpr (by omega)]
    simp
  rw [c] at b
  generalize (m : ZMod 2) = i at b
  have hi : ∀ j : ZMod 2, j=0 ∨ j=1 := by decide
  rcases hi i with rfl|rfl <;> simp [show r≠0 by omega] at b

end OMA.S_mo_474460

open OMA.S_mo_474460 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474460.main := by
  refine ⟨test,?_⟩
  intro r pr hr
  have d1 : 1 < r := by omega
  have hd : (family r).natDegree = r := by
    unfold family
    have e : (X^r - X : ℤ[X]).natDegree = r := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using d1),natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [e]; simp; omega),e]
  refine ⟨hd, notRat r hr, ?_⟩
  let f := (family r).map (Int.castRingHom (ZMod r))
  have he : f = X^r-X := by
    simp [f,family]
  have dd : derivative f = -1 := by
    rw [he,derivative_sub,derivative_X_pow,derivative_X]
    simp
  have hsep : f.Separable := by
    change IsCoprime f (derivative f)
    exact ⟨0,-1,by simp [dd]⟩
  have d2 : f.natDegree = r := by
    rw [he,natDegree_sub_eq_left_of_natDegree_lt (by simpa using d1),natDegree_X_pow]
  refine ⟨hsep,d2,?_⟩
  intro a
  have ha : f.IsRoot a := by simp [he,IsRoot,ZMod.pow_card]
  refine ⟨fun h => (test _ _ _ hsep).1.mp h ha,?_⟩
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
  have hq' : q.Separable := (hq ▸ hsep : ((X-C a)*q).Separable).of_mul_right
  have dh : (derivative f).eval a = q.eval a := by rw [hq]; simp [derivative_mul]
  have size := d2
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq'.ne_zero, natDegree_X_sub_C] at size
  exact ⟨q,by exact (show f*(X-C a) = (X-C a)^2*q by rw [hq];ring),hq',by rw [← dh,dd];simp,by omega⟩
