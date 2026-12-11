import OMAStatements.S_mo_394892
import Mathlib

namespace OMA.P394892
open OMA.S_mo_394892 Polynomial

variable {K : Type} [Field K]

noncomputable def toP : List K → K[X]
  | [] => 0
  | a :: p => C a + X * toP p

lemma coeff_toP : ∀ (p : List K) (i : ℕ), (toP p).coeff i = polyCoeff p i
  | [], i => by simp [toP, polyCoeff]
  | a :: p, 0 => by simp [toP, polyCoeff]
  | a :: p, i+1 => by simp [toP, polyCoeff, coeff_toP p i]

lemma equiv_iff (p q : List K) : polyEquiv p q ↔ toP p = toP q := by
  rw [Polynomial.ext_iff]; simp [polyEquiv, coeff_toP]

lemma toP_add : ∀ p q : List K, toP (polyAdd p q) = toP p + toP q
  | [], q => by simp [polyAdd, toP]
  | a :: p, [] => by simp [polyAdd, toP]
  | a :: p, b :: q => by simp [polyAdd, toP, toP_add p q]; ring

lemma toP_smul (c : K) : ∀ p : List K, toP (polySmul c p) = C c * toP p
  | [] => by simp [polySmul, toP]
  | a :: p => by simp [polySmul, toP, toP_smul c p]; ring

lemma toP_mul : ∀ p q : List K, toP (polyMul p q) = toP p * toP q
  | [], q => by simp [polyMul, toP]
  | a :: p, q => by simp [polyMul, toP, toP_add, toP_smul, toP_mul p q]; ring

lemma cusp_iff (p : List K) : InCuspRing p ↔ (toP p).coeff 1 = 0 := by
  simp [InCuspRing, coeff_toP]

lemma coeff_mul_one (P Q : K[X]) : (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul]; simp [Finset.Nat.antidiagonal_succ]

lemma cube_inj (a b : K) (h1 : a * a = b * b) (h3 : a * a * a = b * b * b) : a = b := by
  by_cases ha : a = 0
  · subst ha
    have : b * b = 0 := by rw [← h1]; ring
    exact (mul_self_eq_zero.mp this).symm
  · have hb : a * a ≠ 0 := mul_ne_zero ha ha
    have : a * (a * a) = b * (a * a) := by
      calc a * (a * a) = b * b * b := by rw [← h3]; ring
        _ = b * (a * a) := by rw [h1]; ring
    exact mul_right_cancel₀ hb this

lemma poly2_coeff0 : ∀ (P : List (List K)) (j : ℕ), polyCoeff ((poly2MulX P).getD j []) 0 = 0
  | [], j => by simp [poly2MulX, polyCoeff]
  | p :: ps, 0 => by simp [poly2MulX, polyCoeff]
  | p :: ps, j+1 => by simpa [poly2MulX] using poly2_coeff0 ps j

section iso
variable (R : RingIsoToCusp K)

noncomputable def ψ (p : List K) : K[X] := toP (R.toFun p)

lemma ψ_congr {p q : List K} (h : toP p = toP q) : ψ R p = ψ R q :=
  (equiv_iff _ _).mp (R.map_equiv p q ((equiv_iff _ _).mpr h))

lemma ψ_add (p q : List K) : ψ R (polyAdd p q) = ψ R p + ψ R q := by
  have := (equiv_iff _ _).mp (R.map_add p q); simp only [ψ, this, toP_add]

lemma ψ_mul (p q : List K) : ψ R (polyMul p q) = ψ R p * ψ R q := by
  have := (equiv_iff _ _).mp (R.map_mul p q); simp only [ψ, this, toP_mul]

lemma ψ_one : ψ R (polyConst 1) = 1 := by
  have := (equiv_iff _ _).mp R.map_one
  simp only [ψ]; rw [this]; simp [polyConst, toP]

lemma ψ_nil : ψ R [] = 0 := by
  have := (equiv_iff _ _).mp R.map_zero; simp [ψ, this, toP]

lemma ψ_surj (q : List K) (hq : InCuspRing q) : ψ R (R.invFun q) = toP q :=
  (equiv_iff _ _).mp (R.right_inv q hq)

lemma ψ_const (c : K) : (ψ R [c]).natDegree = 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [ψ_congr R (q := []) (by simp [toP]), ψ_nil]; simp
  · apply natDegree_eq_zero_of_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨ψ R [c⁻¹], ?_⟩
    rw [← ψ_mul, ← ψ_one R]
    apply ψ_congr
    simp [toP_mul, toP, polyConst, ← C_mul, hc]

lemma ψ_cons (a : K) (p : List K) : ψ R (a :: p) = ψ R [a] + ψ R [0, 1] * ψ R p := by
  rw [← ψ_mul, ← ψ_add]; apply ψ_congr; simp [toP_add, toP_mul, toP]

lemma no_iso (R : RingIsoToCusp K) : False := by
  set u := ψ R [0, 1] with hu
  have hX2 : ψ R (R.invFun [0, 0, 1]) = X ^ 2 := by
    rw [ψ_surj R _ (by simp [InCuspRing, polyCoeff])]; simp [toP]; ring
  have hX3 : ψ R (R.invFun [0, 0, 0, 1]) = X ^ 3 := by
    rw [ψ_surj R _ (by simp [InCuspRing, polyCoeff])]; simp [toP]; ring
  have hc1 : u.coeff 1 = 0 := by
    have := R.to_mem [0, 1]; rw [cusp_iff] at this; exact this
  have hd0 : u.natDegree ≠ 0 := by
    intro h0
    have : ∀ p : List K, (ψ R p).natDegree = 0 := by
      intro p; induction p with
      | nil => simp [ψ_nil]
      | cons a p ih =>
        rw [ψ_cons]
        apply Nat.eq_zero_of_le_zero
        refine (natDegree_add_le _ _).trans ?_
        rw [ψ_const, ← hu]
        refine max_le le_rfl ((natDegree_mul_le).trans ?_)
        rw [h0, ih]
    have := this (R.invFun [0, 0, 1]); rw [hX2] at this; simp at this
  have hu0 : u ≠ 0 := by intro h; apply hd0; rw [h]; simp
  have hd1 : u.natDegree ≠ 1 := by
    intro h1
    have : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
    rw [leadingCoeff, h1, hc1] at this; exact this rfl
  have hdiv : ∀ p : List K, ψ R p = 0 ∨ u.natDegree ∣ (ψ R p).natDegree := by
    intro p; induction p with
    | nil => left; exact ψ_nil R
    | cons a p ih =>
      right
      rw [ψ_cons, ← hu]
      by_cases hp : ψ R p = 0
      · rw [hp, mul_zero, add_zero, ψ_const]; exact dvd_zero _
      · have hm : (u * ψ R p).natDegree = u.natDegree + (ψ R p).natDegree :=
          natDegree_mul hu0 hp
        rcases ih with h | h
        · exact absurd h hp
        rw [natDegree_add_eq_right_of_natDegree_lt (by rw [ψ_const, hm]; omega), hm]
        exact Nat.dvd_add (dvd_refl _) h
  have h2 : u.natDegree ∣ 2 := by
    rcases hdiv (R.invFun [0, 0, 1]) with h | h
    · rw [hX2] at h; simp at h
    · rw [hX2] at h; simpa using h
  have h3 : u.natDegree ∣ 3 := by
    rcases hdiv (R.invFun [0, 0, 0, 1]) with h | h
    · rw [hX3] at h; simp at h
    · rw [hX3] at h; simpa using h
  have h1 : u.natDegree ∣ 1 := by simpa using Nat.dvd_sub h3 h2
  exact hd1 (Nat.dvd_one.mp h1)

end iso

end OMA.P394892

open OMA.S_mo_394892 OMA.P394892 Polynomial in
/-- Direct coordinate computations; the cusp ring is not isomorphic to K[τ] because every image
under such an iso is a polynomial in u = φ(τ) of degree divisible by deg u ≥ 2, yet τ², τ³ are hit;
part 4 is transitivity of integrality. -/
theorem OMA.solution : type_of% @OMA.S_mo_394892.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, v, w⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp only [OnQuadricCone, fX, gY, pX, pY, Prod.mk.injEq] <;>
        (repeat' constructor) <;> ring
    · rintro ⟨x, v, w⟩ (hx : x ≠ 0)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [fX, gY, flopXY, flopYX, Prod.mk.injEq] <;> (repeat' constructor) <;>
        first | rfl | (field_simp; done) | (field_simp; ring)
    · rintro ⟨x, v, w⟩ ⟨x', v', w'⟩ hp h
      simp only [fX, Prod.mk.injEq] at h hp
      obtain ⟨rfl, h2, h3, rfl⟩ := h
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rcases hp with hx | hw
      · exact mul_left_cancel₀ hx h3
      · exact mul_left_cancel₀ hw h2
    · rintro ⟨x, z, t⟩ ⟨x', z', t'⟩ hp h
      simp only [gY, Prod.mk.injEq] at h hp
      obtain ⟨rfl, h2, rfl, h4⟩ := h
      refine Prod.ext rfl (Prod.ext rfl ?_)
      rcases hp with hx | hz
      · exact mul_left_cancel₀ hx h4
      · exact mul_left_cancel₀ hz h2
    · intro v; simp [fX]
    · intro t; simp [gY]
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro τ; simp [pX, pY, curveW, curveX, curveY]
    · intro τ _; simp [flopXY, curveX, curveY]
    · intro a b h
      simp only [fX, curveX, Prod.mk.injEq] at h
      exact cube_inj a b h.1 h.2.2.1
    · intro a b h
      simp only [gY, curveY, Prod.mk.injEq] at h
      exact cube_inj a b h.1 h.2.2.1
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [InCuspRing, polyCoeff]
      · simp [InCuspRing, polyCoeff, polyConst]
      · intro p q hp hq
        rw [cusp_iff] at hp hq
        rw [cusp_iff, cusp_iff, toP_add, toP_mul, coeff_add, coeff_mul_one, hp, hq]
        simp
      · simp [InCuspRing, polyCoeff, polyX]
      · rw [cusp_iff, toP_mul]; simp [polyX, toP, coeff_mul_one]
      · rintro ⟨R⟩; exact no_iso R
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x1 w1 x2 w2 h
      simp only [fX, Prod.mk.injEq] at h
      exact ⟨h.1, h.2.2.2⟩
    · intro x w _; simp [flopXY]
    · intro x t _; simp [flopYX]
    · simp [gY]
    · rintro ⟨P, h⟩
      have := h 1 0
      rw [poly2_coeff0] at this
      simp [poly2W, polyCoeff] at this
  · intro L _ A AX AY hX hY iX iY cX cY x
    constructor
    · intro hx
      obtain ⟨p, hp, h1, hc, he⟩ := iX x hx
      exact cY x ⟨p, hp, h1, fun i => hY _ (hc i), he⟩
    · intro hx
      obtain ⟨p, hp, h1, hc, he⟩ := iY x hx
      exact cX x ⟨p, hp, h1, fun i => hX _ (hc i), he⟩
