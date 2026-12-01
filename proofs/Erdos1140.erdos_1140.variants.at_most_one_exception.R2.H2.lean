import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2
import Mathlib
/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
The quadratic field, integrality, discriminant and real-place lemmas below are adapted
from WangFrankie/QuadraticNumberFields, revision a458ae67e9a10e91355afaebfdd55ecbceebc4bc,
under the Apache 2.0 license. The Polya-Vinogradov, Dirichlet convolution, Euler-Maclaurin,
and hyperbola-method machinery adapts the merged R1.H2.R1.H2 proof; the general quadratic
discriminant reduction and Tatuzawa proof at s0 = 79/80 follow MechaNuggan's desk note 114249.
-/

noncomputable section
section
lemma Squarefree.not_mul_self_dvd_of_not_isUnit {R : Type*} [Monoid R]
    {r p : R} (hr : Squarefree r) (hp : ¬ IsUnit p) : ¬ p * p ∣ r := by
  intro h
  have hp2 : p ^ 2 ∣ r := by simpa [pow_two] using h
  have hsq : Squarefree (p ^ 2) := Squarefree.squarefree_of_dvd hp2 hr
  have hbad : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
    Squarefree.eq_zero_or_one_of_pow_of_not_isUnit hsq hp
  omega
lemma squarefree_int_not_dvd_four (d : ℤ) (hd : Squarefree d) : ¬ (4 : ℤ) ∣ d := by
  intro h
  exact Squarefree.not_mul_self_dvd_of_not_isUnit hd (p := (2 : ℤ))
    (fun hunit => absurd (Int.isUnit_iff.mp hunit) (by omega)) (by simpa using h)
lemma squarefree_int_emod_four (d : ℤ) (hd : Squarefree d) :
    d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
  have hnd : ¬ (4 : ℤ) ∣ d := squarefree_int_not_dvd_four d hd
  omega
lemma eq_one_of_squarefree_isSquare {d : ℤ} (hd : Squarefree d) (hsq : IsSquare d) :
    d = 1 ∨ d = -1 := by
  obtain ⟨z, rfl⟩ := hsq
  have hsqz2 : Squarefree (z ^ 2) := by simpa [pow_two] using hd
  have huz : IsUnit z := by
    by_contra hne
    have h01 : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
      Squarefree.eq_zero_or_one_of_pow_of_not_isUnit (x := z) (n := 2) hsqz2 hne
    norm_num at h01
  rcases Int.isUnit_iff.mp huz with rfl | rfl <;> simp
end

section
namespace QuadraticAlgebra

section CommSemiring

variable {R : Type*} [CommSemiring R] {a b : R}
theorem leftMulMatrix_eq (x : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (basis a b) x = !![x.re, a * x.im; x.im, x.re + b * x.im] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    simp [QuadraticAlgebra.basis]

end CommSemiring
section Int

open Matrix
theorem trace_int (a b : ℤ) (x : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) x = 2 * x.re + b * x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b)]
  rw [leftMulMatrix_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring
theorem traceMatrix_basis_int (a b : ℤ) :
    Algebra.traceMatrix ℤ (QuadraticAlgebra.basis a b) =
      !![2, b; b, 2 * a + b ^ 2] := by
  ext i j
  simp only [Algebra.traceMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [trace_int, QuadraticAlgebra.basis, pow_two]
theorem discr_basis_int (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = 4 * a + b ^ 2 := by
  rw [Algebra.discr_def, traceMatrix_basis_int]
  simp [Matrix.det_fin_two]
  ring

end Int

end QuadraticAlgebra
end

section
lemma nat_eq_one_of_squarefree_intcast_of_isSquare (m : ℕ)
    (hsm : Squarefree (m : ℤ)) (hsq : IsSquare (m : ℤ)) : m = 1 := by
  have hmz : (m : ℤ) = 1 ∨ (m : ℤ) = -1 :=
    eq_one_of_squarefree_isSquare hsm hsq
  cases hmz with
  | inl h => exact_mod_cast h
  | inr h => omega
lemma int_dvd_of_ratio_square (d₁ d₂ : ℤ) (hd₂ : d₂ ≠ 0)
    (hsq_d₂ : Squarefree d₂) (hr : IsSquare ((d₁ : ℚ) / (d₂ : ℚ))) : d₂ ∣ d₁ := by
  have hsq_den_nat : IsSquare (((d₁ : ℚ) / (d₂ : ℚ)).den) := (Rat.isSquare_iff.mp hr).2
  have hsq_den_int : IsSquare ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) := by
    rcases hsq_den_nat with ⟨n, hn⟩
    refine ⟨(n : ℤ), by exact_mod_cast hn⟩
  have hden_dvd : ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) ∣ d₂ := by
    simpa [← Rat.divInt_eq_div] using (Rat.den_dvd d₁ d₂)
  have hsqf_den_int : Squarefree ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) :=
    Squarefree.squarefree_of_dvd hden_dvd hsq_d₂
  have hden1_nat : ((d₁ : ℚ) / (d₂ : ℚ)).den = 1 :=
    nat_eq_one_of_squarefree_intcast_of_isSquare _ hsqf_den_int hsq_den_int
  exact (Rat.den_div_intCast_eq_one_iff d₁ d₂ hd₂).1 hden1_nat
end

section
lemma Int.sq_emod_four_of_even (n : ℤ) (h : 2 ∣ n) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := h
  ring_nf
  omega
lemma Int.sq_emod_four_of_odd (n : ℤ) (h : ¬ 2 ∣ n) : n ^ 2 % 4 = 1 := by
  set k := n / 2
  have hk : n = 2 * k + 1 := by omega
  rw [hk]
  ring_nf
  omega

private lemma div4_iff_mod (a' b' d : ℤ) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (a' ^ 2 - d * b' ^ 2) % 4 = 0 := by
  omega

private lemma sq_eq_four_mul_div_of_even (n : ℤ) (h : 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) := by
  have hn2 : n ^ 2 % 4 = 0 := Int.sq_emod_four_of_even n h
  omega

private lemma sq_eq_four_mul_div_add_one_of_odd (n : ℤ) (h : ¬ 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) + 1 := by
  have hn2 : n ^ 2 % 4 = 1 := Int.sq_emod_four_of_odd n h
  omega

private lemma odd_eq_two_mul_div_add_one (n : ℤ) (h : ¬ 2 ∣ n) :
    n = 2 * (n / 2) + 1 := by
  omega

private lemma even_odd_impossible_of_mod_eq_zero
    (d a' b' : ℤ) (hd : Squarefree d)
    (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : 2 ∣ a') (hb : ¬ 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) := sq_eq_four_mul_div_of_even a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd b' hb
  rw [hb_eq] at hmod'
  ring_nf at hmod'
  have hdvd : (4 : ℤ) ∣ d := by omega
  exact squarefree_int_not_dvd_four d hd hdvd

private lemma odd_even_impossible_of_mod_eq_zero
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) := sq_eq_four_mul_div_of_even b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega

private lemma mod_four_eq_one_of_odd_odd_of_mod_eq_zero
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : ¬ 2 ∣ b') : d % 4 = 1 := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega
theorem dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one
    (d a' b' : ℤ) (hd : Squarefree d) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      (2 ∣ a' ∧ 2 ∣ b') ∨ (¬ 2 ∣ a' ∧ ¬ 2 ∣ b' ∧ d % 4 = 1) := by
  constructor
  · intro hdvd
    have hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0 := (div4_iff_mod a' b' d).1 hdvd
    by_cases ha : 2 ∣ a' <;> by_cases hb : 2 ∣ b'
    · exact Or.inl ⟨ha, hb⟩
    · exact (even_odd_impossible_of_mod_eq_zero d a' b' hd hmod ha hb).elim
    · exact (odd_even_impossible_of_mod_eq_zero d a' b' hmod ha hb).elim
    · exact Or.inr ⟨ha, hb, mod_four_eq_one_of_odd_odd_of_mod_eq_zero d a' b' hmod ha hb⟩
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hd1⟩
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p ^ 2 - d * q ^ 2, by ring⟩
    · have ha_eq : a' = 2 * (a' / 2) + 1 := odd_eq_two_mul_div_add_one a' ha
      have hb_eq : b' = 2 * (b' / 2) + 1 := odd_eq_two_mul_div_add_one b' hb
      rw [ha_eq, hb_eq]
      ring_nf
      have hd_eq : d = 4 * (d / 4) + 1 := by omega
      rw [hd_eq]
      ring_nf
      omega
theorem even_even_of_dvd_four_sub_sq_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (h : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    2 ∣ a' ∧ 2 ∣ b' := by
  rcases (dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one d a' b' hd).mp h with
      hab | ⟨_, _, hd1⟩
  · exact hab
  · exact absurd hd1 hd4
theorem dvd_four_sub_sq_iff_even_even_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · exact even_even_of_dvd_four_sub_sq_of_ne_one_mod_four d a' b' hd hd4
  · exact fun h => (dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one d a' b' hd).2 (Or.inl h)
end

section
abbrev Qsqrtd (d : ℚ) : Type := QuadraticAlgebra ℚ d 0
namespace Qsqrtd

open QuadraticAlgebra

variable {d : ℚ}

@[simp] theorem trace_eq_re_add_re_star (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = x.re + (star x).re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis d 0),
    QuadraticAlgebra.leftMulMatrix_eq, Matrix.trace_fin_two_of]
  simp

theorem trace_eq_two_re (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = 2 * x.re := by
  rw [trace_eq_re_add_re_star]
  simp
  ring

abbrev norm {d : ℚ} (x : Qsqrtd d) : ℚ := QuadraticAlgebra.norm x

instance instFact_of_not_isSquare (d : ℚ) [Fact (¬ IsSquare d)] :
    Fact (∀ r : ℚ, r ^ 2 ≠ d + 0 * r) :=
  ⟨by intro r hr; exact (Fact.out : ¬ IsSquare d) ⟨r, by nlinarith [hr]⟩⟩

theorem finrank_ratAlgebra_eq_finrank_quadraticAlgebra (d : ℚ)
    [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) =
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ QuadraticAlgebra.instAlgebra) := by
  symm
  refine @Algebra.finrank_eq_of_equiv_equiv ℚ (Qsqrtd d) _ _
    QuadraticAlgebra.instAlgebra ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra
    (RingEquiv.refl ℚ) (RingEquiv.refl (Qsqrtd d)) ?_
  exact RingHom.ext_rat _ _

section RatAlgebra

local instance ratAlg1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

theorem finrank_ratAlgebra_eq_two (d : ℚ) [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) = 2 := by
  rw [finrank_ratAlgebra_eq_finrank_quadraticAlgebra]
  exact QuadraticAlgebra.finrank_eq_two d 0

instance instRatAlgebraIsQuadraticExtension (d : ℚ) [Fact (¬ IsSquare d)] :
    Algebra.IsQuadraticExtension ℚ (Qsqrtd d) where
  finrank_eq_two' := finrank_ratAlgebra_eq_two d

end RatAlgebra
end Qsqrtd

lemma not_isSquare_int_of_squarefree_ne_one {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare d := by
  intro hsq
  rcases eq_one_of_squarefree_isSquare hd hsq with rfl | rfl <;> simp_all

lemma not_isSquare_ratCast_of_squarefree_ne_one {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare ((d : ℤ) : ℚ) := by
  intro hsqQ
  exact not_isSquare_int_of_squarefree_ne_one hd h1 (Rat.isSquare_intCast_iff.mp hsqQ)

instance instFact_not_isSquare_ratCast_of_squarefree_ne_one
    (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    Fact (¬ IsSquare ((d : ℤ) : ℚ)) :=
  ⟨not_isSquare_ratCast_of_squarefree_ne_one
    (d := d) (Fact.out : Squarefree d) (Fact.out : d ≠ 1)⟩
end

section

class QuadraticField (K : Type*) [Field K] [Algebra ℚ K] : Prop where

  isQuadratic : Algebra.IsQuadraticExtension ℚ K

instance (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Algebra.IsQuadraticExtension ℚ K :=
  QuadraticField.isQuadratic

namespace QuadraticField

theorem finrank_eq_two (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Module.finrank ℚ K = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ K

end QuadraticField

instance QuadraticField.instNumberField (K : Type*) [Field K] [Algebra ℚ K]
    [QuadraticField K] : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    convert FiniteDimensional.of_finrank_pos (K := ℚ) (V := K) (by
      rw [QuadraticField.finrank_eq_two K]; omega) using 1
    congr 1
    exact Subsingleton.elim _ _

namespace Qsqrtd

instance instQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := inferInstance

section RatAlgebra

local instance ratAlgB1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

instance instRatAlgebraQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := @Qsqrtd.instRatAlgebraIsQuadraticExtension d _

end RatAlgebra

end Qsqrtd
end

section
namespace QuadraticNumberFields

abbrev Zsqrtd (d : ℤ) : Type := QuadraticAlgebra ℤ d 0

namespace Zsqrtd

variable {d : ℤ}
theorem ext {x y : Zsqrtd d} (hre : x.re = y.re) (him : x.im = y.im) : x = y :=
  QuadraticAlgebra.ext hre him

def toQsqrtd (z : Zsqrtd d) : Qsqrtd (d : ℚ) := ⟨(z.re : ℚ), (z.im : ℚ)⟩

def toQsqrtdHom (d : ℤ) : Zsqrtd d →+* Qsqrtd (d : ℚ) where
  toFun := fun z => ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by
    change ({ re := ((1 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 1
    rfl
  map_mul' := by
    intro x y
    ext <;> simp [mul_assoc, mul_comm, mul_left_comm]
  map_zero' := by
    change ({ re := ((0 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 0
    rfl
  map_add' := by
    intro x y
    ext <;> simp

@[simp] theorem toQsqrtdHom_apply (d : ℤ) (z : Zsqrtd d) :
    toQsqrtdHom d z = toQsqrtd z := rfl

theorem toQsqrtdHom_injective (d : ℤ) : Function.Injective (toQsqrtdHom d) := by
  intro x y hxy
  ext
  · simpa [toQsqrtdHom] using congrArg QuadraticAlgebra.re hxy
  · simpa [toQsqrtdHom] using congrArg QuadraticAlgebra.im hxy

def halfInt (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  ⟨(a' : ℚ) / 2, (b' : ℚ) / 2⟩

theorem halfInt_mem_range_toQsqrtdHom_iff_even_even (d a' b' : ℤ) :
    (∃ z : Zsqrtd d, toQsqrtdHom d z = halfInt (d := d) a' b') ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · rintro ⟨z, hz⟩
    have hm : (a' : ℚ) / 2 = z.re := by
      simpa [toQsqrtdHom, halfInt] using congrArg QuadraticAlgebra.re hz.symm
    have hn : (b' : ℚ) / 2 = z.im := by
      simpa [toQsqrtdHom, halfInt] using congrArg QuadraticAlgebra.im hz.symm
    refine ⟨?_, ?_⟩
    · refine ⟨z.re, ?_⟩
      have hq : (a' : ℚ) = 2 * z.re := by nlinarith [hm]
      exact_mod_cast hq
    · refine ⟨z.im, ?_⟩
      have hq : (b' : ℚ) = 2 * z.im := by nlinarith [hn]
      exact_mod_cast hq
  · rintro ⟨ha, hb⟩
    rcases ha with ⟨m, hm⟩
    rcases hb with ⟨n, hn⟩
    refine ⟨⟨m, n⟩, ?_⟩
    ext <;> simp [toQsqrtdHom, halfInt, hm, hn]
end Zsqrtd
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

abbrev halfInt (d : ℤ) (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  Zsqrtd.halfInt (d := d) a' b'

abbrev omegaHalf (d : ℤ) : Qsqrtd (d : ℚ) := halfInt d 1 1

@[simp] theorem halfInt_re (d a' b' : ℤ) :
    (halfInt d a' b').re = (a' : ℚ) / 2 := rfl

@[simp] theorem halfInt_im (d a' b' : ℤ) :
    (halfInt d a' b').im = (b' : ℚ) / 2 := rfl

theorem norm_halfInt (d a' b' : ℤ) :
    Qsqrtd.norm (halfInt d a' b') = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := by
  simp [halfInt, Qsqrtd.norm, QuadraticAlgebra.norm]
  ring

end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers
namespace TraceNorm

namespace Qsqrtd

theorem add_star_eq_trace_image {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    x + star x =
      algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd (d : ℚ)) x) := by
  ext
  · simp [Qsqrtd.trace_eq_re_add_re_star, star]
  · simp [star]

theorem norm_image_eq_mul_star {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.norm x) = x * star x := by
  simpa [Qsqrtd.norm, mul_comm] using
    (QuadraticAlgebra.algebraMap_norm_eq_mul_star (a := (d : ℚ)) (b := (0 : ℚ)) x)

end Qsqrtd

private lemma isIntegral_star {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (star x) :=
  map_isIntegral_int (starRingEnd (Qsqrtd (d : ℚ))) hx

theorem norm_eq_sqr_minus_d_sqr {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    Qsqrtd.norm x = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := by
  simp [Qsqrtd.norm, QuadraticAlgebra.norm]
  ring

private lemma isIntegral_trace_image {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd d) x)) := by
  simpa [Qsqrtd.add_star_eq_trace_image x] using hx.add (isIntegral_star hx)

private lemma isIntegral_trace {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Algebra.trace ℚ (Qsqrtd d) x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (isIntegral_trace_image hx)

lemma exists_int_trace {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' : ℤ, (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x := by
  obtain ⟨a', ha'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (isIntegral_trace hx)
  exact ⟨a', by simpa using ha'⟩

private lemma isIntegral_norm_image {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.norm x)) := by
  simpa [Qsqrtd.norm_image_eq_mul_star x] using hx.mul (isIntegral_star hx)

private lemma isIntegral_norm {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Qsqrtd.norm x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (isIntegral_norm_image hx)

lemma exists_int_norm {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ n' : ℤ, (n' : ℚ) = Qsqrtd.norm x := by
  obtain ⟨n', hn'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (isIntegral_norm hx)
  exact ⟨n', by simpa using hn'⟩

lemma re_eq_half_trace_int {d : ℤ} {x : Qsqrtd (d : ℚ)} {a' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x) :
    x.re = (a' : ℚ) / 2 := by
  nlinarith [show 2 * x.re = (a' : ℚ) by
    calc
      2 * x.re = Algebra.trace ℚ (Qsqrtd d) x := (Qsqrtd.trace_eq_two_re x).symm
      _ = (a' : ℚ) := ha'trace.symm]

lemma isIntegral_of_sq_int {q : ℚ} {k : ℤ} (hq2 : q ^ 2 = (k : ℚ)) :
    IsIntegral ℤ q := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
    Polynomial.monic_X_pow_sub_C (R := ℤ) (n := 2) k (by decide), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [hq2]

private lemma double_im_sq_mul_eq
    (d : ℤ) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (d : ℚ) * (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) := by
  have hre : x.re = (a' : ℚ) / 2 := re_eq_half_trace_int ha'trace
  have hnorm' :
      (n' : ℚ) = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by
    calc
      (n' : ℚ) = Qsqrtd.norm x := hn'norm
      _ = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := norm_eq_sqr_minus_d_sqr x
      _ = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by simp [hre]
  have haux : (a' : ℚ) ^ 2 - 4 * (n' : ℚ) = 4 * (d : ℚ) * x.im ^ 2 := by
    nlinarith [hnorm']
  have hmcast : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by
    norm_cast
  calc
    (d : ℚ) * (2 * x.im) ^ 2 = 4 * (d : ℚ) * x.im ^ 2 := by ring
    _ = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by linarith [haux]
    _ = (a' ^ 2 - 4 * n' : ℤ) := hmcast.symm

private lemma double_im_sq_eq_ratio
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
  calc
    (2 * x.im) ^ 2 = ((d : ℚ) * (2 * x.im) ^ 2) / (d : ℚ) := by field_simp [hd0Q]
    _ = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
      simp [double_im_sq_mul_eq d ha'trace hn'norm]

private lemma isSquare_trace_norm_ratio
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    IsSquare ((a' ^ 2 - 4 * n' : ℤ) / (d : ℚ)) :=
  ⟨2 * x.im, by simpa [pow_two] using (double_im_sq_eq_ratio d hd0Q ha'trace hn'norm).symm⟩

private lemma dvd_trace_norm_delta
    (d : ℤ) (hd0 : d ≠ 0) (hd_sf : Squarefree d) (hd0Q : (d : ℚ) ≠ 0)
    {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    d ∣ (a' ^ 2 - 4 * n') :=
  int_dvd_of_ratio_square (a' ^ 2 - 4 * n') d hd0 hd_sf
    (isSquare_trace_norm_ratio d hd0Q ha'trace hn'norm)

private lemma double_im_sq_eq_int
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' k : ℤ}
    (hk : a' ^ 2 - 4 * n' = d * k)
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (2 * x.im) ^ 2 = (k : ℚ) := by
  have hmk : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (d : ℚ) * k := by
    exact_mod_cast hk
  calc
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) :=
      double_im_sq_eq_ratio d hd0Q ha'trace hn'norm
    _ = ((d : ℚ) * k) / (d : ℚ) := by simp [hmk]
    _ = (k : ℚ) := by field_simp [hd0Q]

private lemma exists_int_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ q) :
    ∃ b' : ℤ, (b' : ℚ) = q := by
  obtain ⟨b', hb'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hq
  exact ⟨b', by simpa using hb'⟩

private lemma im_eq_half_of_double_im_eq {d : ℤ} {x : Qsqrtd (d : ℚ)} {b' : ℤ}
    (hb' : (b' : ℚ) = 2 * x.im) :
    x.im = (b' : ℚ) / 2 := by
  nlinarith [hb']

lemma exists_int_double_im
    (d : ℤ) (hd_sf : Squarefree d) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    ∃ b' : ℤ, x.im = (b' : ℚ) / 2 := by
  have hd0 : d ≠ 0 := hd_sf.ne_zero
  have hd0Q : (d : ℚ) ≠ 0 := by
    exact_mod_cast hd0
  rcases dvd_trace_norm_delta d hd0 hd_sf hd0Q ha'trace hn'norm with ⟨k, hk⟩
  rcases exists_int_of_isIntegral_rat
      (isIntegral_of_sq_int (double_im_sq_eq_int d hd0Q hk ha'trace hn'norm)) with
    ⟨b', hb'⟩
  exact ⟨b', im_eq_half_of_double_im_eq hb'⟩

lemma dvd_four_sub_sq_of_norm_eq_int
    (a' b' d n' : ℤ)
    (hnorm :
      (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ))) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  (Rat.den_div_intCast_eq_one_iff (a' ^ 2 - d * b' ^ 2) 4 (by norm_num)).1 <| by
    rw [← hnorm]
    simp

end TraceNorm
end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

open scoped NumberField

section RingOfIntegersEquiv

noncomputable def ringOfIntegers_equiv_of_integralClosure
    (K : Type*) [Field K] (R : Type*) [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K] :
    𝓞 K ≃+* R :=
  NumberField.RingOfIntegers.equiv (K := K) (R := R)

@[simp]
lemma ringOfIntegers_equiv_of_integralClosure_apply
    {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K]
    (α : 𝓞 K) :
    algebraMap R K (ringOfIntegers_equiv_of_integralClosure K R α) = (algebraMap (𝓞 K) K) α := by
  change algebraMap R K ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α) =
    algebraMap (𝓞 K) K α
  have key := IsIntegralClosure.algebraMap_equiv ℤ R K (𝓞 K)
    ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α)
  rw [(IsIntegralClosure.equiv ℤ R K (𝓞 K)).apply_symm_apply α] at key
  exact key.symm

noncomputable def ringOfIntegers_equiv_of_embedding
    (K : Type*) [Field K]
    (R : Type*) [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z)) :
    𝓞 K ≃+* R :=
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := by
        exact h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  ringOfIntegers_equiv_of_integralClosure K R

lemma ringOfIntegers_equiv_of_embedding_apply
    {K : Type*} [Field K]
    {R : Type*} [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z))
    (α : 𝓞 K) :
    φ (ringOfIntegers_equiv_of_embedding K R φ h_inj h_exists h_integral α) = (α : K) := by
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  change algebraMap R K _ = algebraMap (𝓞 K) K α
  exact ringOfIntegers_equiv_of_integralClosure_apply (R := R) α

end RingOfIntegersEquiv

theorem dvd_four_sub_sq_iff_exists_zsqrtd_image_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = Zsqrtd.halfInt (d := d) a' b' := by
  rw [dvd_four_sub_sq_iff_even_even_of_ne_one_mod_four d a' b' hd hd4,
    (Zsqrtd.halfInt_mem_range_toQsqrtdHom_iff_even_even d a' b').symm]

theorem exists_zsqrtd_image_of_dvd_four_sub_sq_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (hdiv : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = Zsqrtd.halfInt (d := d) a' b' :=
  (dvd_four_sub_sq_iff_exists_zsqrtd_image_of_ne_one_mod_four d a' b' hd hd4).1 hdiv
private lemma isIntegral_of_intModel_image
    (R S : Type*) [CommRing R] [CommRing S]
    [Algebra.IsIntegral ℤ R] (φ : R →+* S) (z : R) :
    IsIntegral ℤ (φ z) :=
  map_isIntegral_int φ (Algebra.IsIntegral.isIntegral (R := ℤ) z)

lemma isIntegral_toQsqrtd (d : ℤ) (z : Zsqrtd d) :
    IsIntegral ℤ (Zsqrtd.toQsqrtdHom d z) :=
  isIntegral_of_intModel_image (Zsqrtd d) (Qsqrtd (d : ℚ)) (Zsqrtd.toQsqrtdHom d) z

private lemma eq_halfInt_of_re_im
    (d a' b' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hre : x.re = (a' : ℚ) / 2) (him : x.im = (b' : ℚ) / 2) :
    x = Zsqrtd.halfInt (d := d) a' b' := by
  ext <;> simp [Zsqrtd.halfInt, hre, him]

private lemma int_norm_eq_norm_halfInt
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.halfInt (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by
  calc
    (n' : ℚ) = Qsqrtd.norm x := hn'norm
    _ = Qsqrtd.norm (Zsqrtd.halfInt (d := d) a' b') := by simp [hxHalf]
    _ = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := norm_halfInt d a' b'
    _ = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by norm_num

private lemma dvd_four_sub_sq_of_int_norm_halfInt
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.halfInt (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  TraceNorm.dvd_four_sub_sq_of_norm_eq_int a' b' d n'
    (int_norm_eq_norm_halfInt d a' b' n' hxHalf hn'norm)

lemma exists_halfInt_with_div_four_of_isIntegral
    (d : ℤ) (hd_sf : Squarefree d) (_hd_ne : d ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' b' : ℤ,
      x = Zsqrtd.halfInt (d := d) a' b' ∧
      (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) := by
  obtain ⟨a', ha'trace⟩ := TraceNorm.exists_int_trace hx
  obtain ⟨n', hn'norm⟩ := TraceNorm.exists_int_norm hx
  obtain ⟨b', him⟩ := TraceNorm.exists_int_double_im d hd_sf ha'trace hn'norm
  have hxHalf : x = Zsqrtd.halfInt (d := d) a' b' :=
    eq_halfInt_of_re_im d a' b'
      (TraceNorm.re_eq_half_trace_int ha'trace) him
  exact ⟨a', b', hxHalf, dvd_four_sub_sq_of_int_norm_halfInt d a' b' n' hxHalf hn'norm⟩

private lemma exists_intModel_of_isIntegral
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1)
    (R : Type*) [CommRing R]
    (φ : R →+* Qsqrtd (d : ℚ))
    (h_lift :
      ∀ a' b' : ℤ, 4 ∣ (a' ^ 2 - d * b' ^ 2) →
        ∃ z : R, φ z = Zsqrtd.halfInt (d := d) a' b')
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : R, φ z = x := by
  rcases exists_halfInt_with_div_four_of_isIntegral d hd_sf hd_ne (x := x) hx with
    ⟨a', b', hxHalf, hdiv⟩
  rcases h_lift a' b' hdiv with ⟨z, hz⟩
  exact ⟨z, by simpa [hxHalf] using hz⟩

lemma exists_zsqrtd_of_isIntegral_of_ne_one_mod_four
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1) (hd4 : d % 4 ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = x :=
  exists_intModel_of_isIntegral d hd_sf hd_ne (Zsqrtd d) (Zsqrtd.toQsqrtdHom d)
    (fun a' b' hdiv =>
      exists_zsqrtd_image_of_dvd_four_sub_sq_of_ne_one_mod_four d a' b' hd_sf hd4 hdiv)
    hx
end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

noncomputable def ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    𝓞 (Qsqrtd (d : ℚ)) ≃+* Zsqrtd d :=
  let hd_sf : Squarefree d := Fact.out
  let hd_ne : d ≠ 1 := Fact.out
  ringOfIntegers_equiv_of_embedding (Qsqrtd (d : ℚ)) (Zsqrtd d)
    (Zsqrtd.toQsqrtdHom d)
    (Zsqrtd.toQsqrtdHom_injective d)
    (fun _ hx => exists_zsqrtd_of_isIntegral_of_ne_one_mod_four d hd_sf hd_ne hd4 hx)
    (fun z => isIntegral_toQsqrtd d z)

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField
namespace QuadraticNumberFields.RingOfIntegers

open Module

variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]

def ringEquivToIntAlgEquiv {R S : Type*} [CommRing R] [Algebra ℤ R]
    [CommRing S] [Algebra ℤ S] (e : R ≃+* S) : R ≃ₐ[ℤ] S :=
  AlgEquiv.ofRingEquiv (f := e) fun n => by
    simp only [eq_intCast, map_intCast]

end QuadraticNumberFields.RingOfIntegers
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

theorem discr_zsqrtd_basis (d : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis d 0 :
      Module.Basis (Fin 2) ℤ (Zsqrtd d)) = 4 * d := by
  rw [QuadraticAlgebra.discr_basis_int]
  ring
section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

theorem discr_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    NumberField.discr (Qsqrtd (d : ℚ)) = 4 * d := by
  let e := ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d hd4
  let f : Zsqrtd d ≃ₐ[ℤ] 𝓞 (Qsqrtd (d : ℚ)) :=
    ringEquivToIntAlgEquiv e.symm
  let b' : Module.Basis (Fin 2) ℤ (𝓞 (Qsqrtd (d : ℚ))) :=
    (QuadraticAlgebra.basis d 0).map f.toLinearEquiv
  rw [← NumberField.discr_eq_discr (Qsqrtd (d : ℚ)) b']
  change Algebra.discr ℤ (⇑f ∘ ⇑(QuadraticAlgebra.basis d 0)) = 4 * d
  rw [← Algebra.discr_eq_discr_of_algEquiv _ f]
  exact discr_zsqrtd_basis d

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section

namespace Qsqrtd
section InternalLemmas

variable {d : ℤ} [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

instance : Algebra.IsQuadraticExtension ℚ (Qsqrtd (d : ℚ)) where
  finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0

theorem embedding_omega_sq
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    v.embedding QuadraticAlgebra.omega ^ 2 = ((d : ℚ) : ℂ) := by
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add]
  simp [Algebra.smul_def]

private theorem embedding_omega_sq_re
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    (v.embedding QuadraticAlgebra.omega).re ^ 2 -
    (v.embedding QuadraticAlgebra.omega).im ^ 2 = (d : ℝ) := by
  have := congr_arg Complex.re (embedding_omega_sq v)
  simp [sq, Complex.mul_re] at this; linarith

private theorem embedding_omega_sq_im
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    2 * (v.embedding QuadraticAlgebra.omega).re *
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have := congr_arg Complex.im (embedding_omega_sq v)
  simp [sq, Complex.mul_im] at this; linarith

private theorem embedding_omega_im_eq_zero
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hd : 0 < d) :
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have hre := embedding_omega_sq_re v
  have him := embedding_omega_sq_im v
  rcases mul_eq_zero.mp him with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rw [h] at hre; simp at hre
      nlinarith [sq_nonneg (v.embedding QuadraticAlgebra.omega).im,
                 (show (d : ℝ) > 0 from by exact_mod_cast hd)]
  · exact h

private theorem conjugate_embedding_eq
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hω_im : (v.embedding QuadraticAlgebra.omega).im = 0) :
    NumberField.ComplexEmbedding.conjugate v.embedding = v.embedding := by
  rw [← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    (NumberField.ComplexEmbedding.conjugate v.embedding),
    ← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    v.embedding]
  congr 1
  apply QuadraticAlgebra.algHom_ext
  change (NumberField.ComplexEmbedding.conjugate v.embedding).toRatAlgHom
    QuadraticAlgebra.omega = v.embedding.toRatAlgHom QuadraticAlgebra.omega
  simp only [RingHom.toRatAlgHom_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_eq_iff_im.mpr hω_im

end InternalLemmas

section InfinitePlaceClassification

variable (d : ℤ) [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

theorem isTotallyReal (hd : 0 < d) :
    NumberField.IsTotallyReal (Qsqrtd (d : ℚ)) := {
    isReal := fun v => by
      rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
      simpa using conjugate_embedding_eq v (embedding_omega_im_eq_zero v hd)
  }

theorem nrComplexPlaces_eq_zero_of_pos (hd : 0 < d) :
    NumberField.InfinitePlace.nrComplexPlaces (Qsqrtd (d : ℚ)) = 0 := by
  haveI := isTotallyReal d hd
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (Qsqrtd (d : ℚ))

end InfinitePlaceClassification

end Qsqrtd
end

end
open NumberField Ideal
namespace SmallPrimes1140
noncomputable section
lemma of_le_same {K : Type} [Field K] [NumberField K] {I J:Ideal (𝓞 K)}
    (ij:I≤J) (h:I.absNorm=J.absNorm) (nz:J.absNorm≠0) : I=J := by
  obtain ⟨D,e⟩ := Ideal.dvd_iff_le.mpr ij
  have eq : J.absNorm * D.absNorm=J.absNorm*1 := by simpa only [e,map_mul,mul_one] using h
  have one : D.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz) eq
  simpa [Ideal.absNorm_eq_one_iff.mp one] using e

end
end SmallPrimes1140


namespace Erdos1140R2H2Alg

open NumberField Ideal Filter Topology
open scoped nonZeroDivisors NumberField

lemma nat_sq_mul_squarefree : ∀ m : ℕ, 0 < m →
    ∃ c k : ℕ, 0 < c ∧ Squarefree k ∧ m = c ^ 2 * k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hsq : Squarefree m
    · exact ⟨1, m, Nat.one_pos, hsq, by ring⟩
    · unfold Squarefree at hsq
      push_neg at hsq
      obtain ⟨x, hx_dvd, hx_nu⟩ := hsq
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at hx_dvd; omega
      have hx1 : x ≠ 1 := fun h1 => hx_nu (h1 ▸ isUnit_one)
      have hx2 : 2 ≤ x := by omega
      obtain ⟨m', hm'⟩ := hx_dvd
      have hm'_pos : 0 < m' := by
        by_contra h0
        have hm'0 : m' = 0 := by omega
        rw [hm'0, mul_zero] at hm'; omega
      have hm'_lt : m' < m := by
        have h4 : 4 ≤ x * x := by nlinarith
        nlinarith
      obtain ⟨c, k, hc, hk, heq⟩ := ih m' hm'_lt hm'_pos
      refine ⟨x * c, k, Nat.mul_pos (by omega) hc, hk, ?_⟩
      rw [hm', heq]; ring

lemma exists_squarefree_int_equiv (K : Type) [Field K] [NumberField K]
    (hfr : Module.finrank ℚ K = 2)
    (hnc : NumberField.InfinitePlace.nrComplexPlaces K = 0) :
    ∃ (d : ℤ) (_ : Fact (Squarefree d)) (_ : Fact (d ≠ 1)),
      0 < d ∧ Nonempty (Qsqrtd (d : ℚ) ≃ₐ[ℚ] K) := by
  classical
  have hex : ∃ α : K, α ∉ Set.range (algebraMap ℚ K) := by
    by_contra hall
    push_neg at hall
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := fun x => hall x
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    let e : ℚ ≃ₗ[ℚ] K := LinearEquiv.ofBijective (Algebra.linearMap ℚ K) ⟨hinj, hsurj⟩
    have h1 := e.finrank_eq
    rw [Module.finrank_self, hfr] at h1
    omega
  obtain ⟨α, hα_nmem⟩ := hex
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hmonic : (minpoly ℚ α).Monic := minpoly.monic hα_int
  have hdeg_pos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα_int
  have hdeg_le : (minpoly ℚ α).natDegree ≤ 2 := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) ≤
        Module.finrank ℚ K := Submodule.finrank_le (IntermediateField.adjoin ℚ ({α} : Set K)).toSubmodule
    omega
  have hdeg_ne1 : (minpoly ℚ α).natDegree ≠ 1 := by
    intro h1
    have h1c : (minpoly ℚ α).coeff 1 = 1 := by rw [← h1]; exact hmonic.coeff_natDegree
    have hpoly : minpoly ℚ α = Polynomial.X + Polynomial.C ((minpoly ℚ α).coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [h1c]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℚ α).natDegree < n + 2)]
        simp [Polynomial.coeff_X, Polynomial.coeff_C]
    have haev := minpoly.aeval ℚ α
    rw [hpoly, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    apply hα_nmem
    refine ⟨-((minpoly ℚ α).coeff 0), ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left haev).symm
  have hdeg : (minpoly ℚ α).natDegree = 2 := by omega
  set p : ℚ := (minpoly ℚ α).coeff 1
  set q : ℚ := (minpoly ℚ α).coeff 0
  have h2c : (minpoly ℚ α).coeff 2 = 1 := by rw [← hdeg]; exact hmonic.coeff_natDegree
  have hpoly : minpoly ℚ α = Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [q]
    · simp [p]
    · simp [h2c, Polynomial.coeff_X, Polynomial.coeff_C]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℚ α).natDegree < n + 3)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have hα_eq : α ^ 2 + algebraMap ℚ K p * α + algebraMap ℚ K q = 0 := by
    have haev := minpoly.aeval ℚ α
    rw [hpoly] at haev
    simpa [Polynomial.aeval_X, Polynomial.aeval_C] using haev
  set β : K := 2 * α + algebraMap ℚ K p
  set r : ℚ := p ^ 2 - 4 * q
  have hβ2 : β ^ 2 = algebraMap ℚ K r := by
    have hmap : algebraMap ℚ K r = (algebraMap ℚ K p) ^ 2 - 4 * algebraMap ℚ K q := by
      dsimp [r]; simp [map_sub, map_pow, map_mul]
    rw [hmap]
    dsimp [β]
    linear_combination 4 * hα_eq
  have hr_nsq : ¬ IsSquare r := by
    rintro ⟨s, hs⟩
    have hfac : (β - algebraMap ℚ K s) * (β + algebraMap ℚ K s) = 0 := by
      have hsr : algebraMap ℚ K r = (algebraMap ℚ K s) ^ 2 := by
        rw [hs, map_mul, sq]
      have hβs : β ^ 2 = (algebraMap ℚ K s) ^ 2 := hβ2.trans hsr
      linear_combination hβs
    rcases mul_eq_zero.mp hfac with h | h
    · apply hα_nmem
      refine ⟨(s - p) / 2, ?_⟩
      have h2 : (2 : K) * algebraMap ℚ K ((s - p) / 2) = algebraMap ℚ K s - algebraMap ℚ K p := by
        rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, ← map_sub]
        congr 1; ring
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne
      rw [h2]; dsimp [β] at h; linear_combination -h
    · apply hα_nmem
      refine ⟨(-s - p) / 2, ?_⟩
      have h2 : (2 : K) * algebraMap ℚ K ((-s - p) / 2) = -algebraMap ℚ K s - algebraMap ℚ K p := by
        rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, ← map_neg, ← map_sub]
        congr 1; ring
      have h2ne : (2 : K) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h2ne
      rw [h2]; dsimp [β] at h; linear_combination -h
  have hr_ne0 : r ≠ 0 := fun h0 => hr_nsq ⟨0, by simp [h0]⟩
  have hrnum_ne0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne0
  have hrden_pos : 0 < r.den := r.pos
  set m : ℕ := (r.num * (r.den : ℤ)).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero hrnum_ne0 (by exact_mod_cast hrden_pos.ne'))
  obtain ⟨c, k, hc_pos, hk_sq, hm_eq⟩ := nat_sq_mul_squarefree m hm_pos
  set d : ℤ := if 0 < r.num then (k : ℤ) else -(k : ℤ)
  have hd_eq : r.num * (r.den : ℤ) = (c : ℤ) ^ 2 * d := by
    by_cases hpos : 0 < r.num
    · have hnn : 0 ≤ r.num * (r.den : ℤ) := mul_nonneg hpos.le (by exact_mod_cast hrden_pos.le)
      have habs : (m : ℤ) = r.num * (r.den : ℤ) := Int.natAbs_of_nonneg hnn
      have hcast : (m : ℤ) = (c : ℤ) ^ 2 * (k : ℤ) := by exact_mod_cast hm_eq
      dsimp [d]; rw [if_pos hpos, ← habs, hcast]
    · have hneg : r.num * (r.den : ℤ) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hpos) hrnum_ne0) (by exact_mod_cast hrden_pos)
      have habs : (m : ℤ) = -(r.num * (r.den : ℤ)) := Int.ofNat_natAbs_of_nonpos hneg.le
      have hcast : (m : ℤ) = (c : ℤ) ^ 2 * (k : ℤ) := by exact_mod_cast hm_eq
      dsimp [d]; rw [if_neg hpos]; linarith
  have hd_sq : Squarefree d := by
    dsimp [d]
    split_ifs
    · exact Int.squarefree_natCast.mpr hk_sq
    · intro z hz
      exact (Int.squarefree_natCast.mpr hk_sq) z (dvd_neg.mp hz)
  have hr_rel : ((r.den : ℚ) / (c : ℚ)) ^ 2 * r = (d : ℚ) := by
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast hrden_pos.ne'
    have hnum_den : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hcast : (r.num : ℚ) * (r.den : ℚ) = (c : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hd_eq
    calc ((r.den : ℚ) / (c : ℚ)) ^ 2 * r
        = ((r.den : ℚ) / (c : ℚ)) ^ 2 * ((r.num : ℚ) / (r.den : ℚ)) := by rw [hnum_den]
      _ = ((r.num : ℚ) * (r.den : ℚ)) / (c : ℚ) ^ 2 := by field_simp [hc_ne, hden_ne]
      _ = ((c : ℚ) ^ 2 * (d : ℚ)) / (c : ℚ) ^ 2 := by rw [hcast]
      _ = (d : ℚ) := mul_div_cancel_left₀ (d : ℚ) (pow_ne_zero 2 hc_ne)
  have hd_nsq : ¬ IsSquare ((d : ℤ) : ℚ) := by
    rintro ⟨s, hs⟩
    apply hr_nsq
    refine ⟨((c : ℚ) / (r.den : ℚ)) * s, ?_⟩
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast hrden_pos.ne'
    have hs' : (d : ℚ) = s ^ 2 := by rw [sq]; exact hs
    rw [hs'] at hr_rel
    field_simp [hc_ne, hden_ne] at hr_rel ⊢
    nlinarith
  have hd_ne1 : d ≠ 1 := fun h1 => hd_nsq ⟨1, by simp [h1]⟩
  letI : Fact (Squarefree d) := ⟨hd_sq⟩
  letI : Fact (d ≠ 1) := ⟨hd_ne1⟩
  letI : Fact (¬ IsSquare ((d : ℤ) : ℚ)) := ⟨hd_nsq⟩
  set γ : K := algebraMap ℚ K ((r.den : ℚ) / (c : ℚ)) * β
  have hγ2 : γ ^ 2 = algebraMap ℚ K (d : ℚ) := by
    dsimp [γ]
    rw [mul_pow, hβ2, ← map_pow, ← map_mul, hr_rel]
  let φ : Qsqrtd (d : ℚ) →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨γ, by rw [← sq, hγ2]; simp [Algebra.algebraMap_eq_smul_one]⟩
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hfr_eq : Module.finrank ℚ (Qsqrtd (d : ℚ)) = Module.finrank ℚ K := by
    rw [Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ), hfr]
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq (f := φ.toLinearMap)).mp hφ_inj⟩
  let eK : Qsqrtd (d : ℚ) ≃ₐ[ℚ] K := AlgEquiv.ofBijective φ hφ_bij
  have hd_pos : 0 < d := by
    by_contra hle
    have hd_ne0 : d ≠ 0 := hd_sq.ne_zero
    have hd_neg : d < 0 := by omega
    let w : NumberField.InfinitePlace (Qsqrtd (d : ℚ)) := Classical.arbitrary _
    have hsq := Qsqrtd.embedding_omega_sq w
    have hre_sq : (w.embedding QuadraticAlgebra.omega).re ^ 2 -
        (w.embedding QuadraticAlgebra.omega).im ^ 2 = (d : ℝ) := by
      have := congr_arg Complex.re hsq
      simp [sq, Complex.mul_re] at this; linarith
    have him_ne : (w.embedding QuadraticAlgebra.omega).im ≠ 0 := by
      intro him0
      rw [him0] at hre_sq
      have hd_r : (d : ℝ) < 0 := by exact_mod_cast hd_neg
      nlinarith [sq_nonneg (w.embedding QuadraticAlgebra.omega).re]
    let ψ : K →+* ℂ := w.embedding.comp eK.symm.toRingHom
    have hψ_nreal : ¬ NumberField.ComplexEmbedding.IsReal ψ := by
      intro hreal
      have hconj : star (ψ (eK QuadraticAlgebra.omega)) = ψ (eK QuadraticAlgebra.omega) := by
        simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using
          congrFun (congrArg DFunLike.coe hreal) (eK QuadraticAlgebra.omega)
      have hval : ψ (eK QuadraticAlgebra.omega) = w.embedding QuadraticAlgebra.omega := by
        simp [ψ]
      rw [hval] at hconj
      exact him_ne (Complex.conj_eq_iff_im.mp hconj)
    let wK : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk ψ
    have hwK_cplx : wK.IsComplex := by
      rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
      intro hr
      rw [NumberField.InfinitePlace.isReal_mk_iff] at hr
      exact hψ_nreal hr
    have hpos_cplx : 0 < NumberField.InfinitePlace.nrComplexPlaces K :=
      Fintype.card_pos_iff.mpr ⟨⟨wK, hwK_cplx⟩⟩
    omega
  exact ⟨d, ⟨hd_sq⟩, ⟨hd_ne1⟩, hd_pos, ⟨eK⟩⟩

def toQsqrtdHalfHom (d : ℤ) (hd1 : d % 4 = 1) :
    QuadraticAlgebra ℤ ((d - 1) / 4) 1 →+* Qsqrtd (d : ℚ) where
  toFun z := QuadraticNumberFields.Zsqrtd.halfInt (d := d) (2 * z.re + z.im) z.im
  map_one' := by
    change ({ re := ((2 * (1 : ℤ) + (0 : ℤ) : ℤ) : ℚ) / 2, im := ((0 : ℤ) : ℚ) / 2 } : Qsqrtd (d : ℚ)) = ⟨1, 0⟩
    ext <;> norm_num
  map_zero' := by
    change ({ re := ((2 * (0 : ℤ) + (0 : ℤ) : ℤ) : ℚ) / 2, im := ((0 : ℤ) : ℚ) / 2 } : Qsqrtd (d : ℚ)) = ⟨0, 0⟩
    ext <;> norm_num
  map_add' x y := by
    ext
    · simp only [QuadraticNumberFields.Zsqrtd.halfInt, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
    · simp only [QuadraticNumberFields.Zsqrtd.halfInt, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
  map_mul' x y := by
    have hd_eq : (d : ℚ) = 4 * (((d - 1) / 4 : ℤ) : ℚ) + 1 := by
      have : d = 4 * ((d - 1) / 4) + 1 := by omega
      exact_mod_cast this
    ext
    · simp only [QuadraticNumberFields.Zsqrtd.halfInt, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      rw [hd_eq]; ring
    · simp only [QuadraticNumberFields.Zsqrtd.halfInt, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      ring

lemma toQsqrtdHalfHom_injective (d : ℤ) (hd1 : d % 4 = 1) :
    Function.Injective (toQsqrtdHalfHom d hd1) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [toQsqrtdHalfHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuadraticNumberFields.Zsqrtd.halfInt] at hre him
  have him' : x.im = y.im := by
    have : (x.im : ℚ) = (y.im : ℚ) := by linarith
    exact_mod_cast this
  have hre' : x.re = y.re := by
    have : ((2 * x.re + x.im : ℤ) : ℚ) = ((2 * y.re + y.im : ℤ) : ℚ) := by linarith
    have : 2 * x.re + x.im = 2 * y.re + y.im := by exact_mod_cast this
    omega
  ext <;> assumption

noncomputable def ringOfIntegers_equiv_of_mod_four_eq_one
    (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd1 : d % 4 = 1) :
    𝓞 (Qsqrtd (d : ℚ)) ≃+* QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
  QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_of_embedding
    (Qsqrtd (d : ℚ)) (QuadraticAlgebra ℤ ((d - 1) / 4) 1)
    (toQsqrtdHalfHom d hd1)
    (toQsqrtdHalfHom_injective d hd1)
    (fun x hx => by
      obtain ⟨a', b', hxHalf, hdiv⟩ :=
        QuadraticNumberFields.RingOfIntegers.exists_halfInt_with_div_four_of_isIntegral
          d Fact.out Fact.out hx
      have hpar := (dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one d a' b' Fact.out).mp hdiv
      have h2sub : (2 : ℤ) ∣ (a' - b') := by
        rcases hpar with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨ha, hb, _⟩
        · exact ⟨u - v, by omega⟩
        · have ha' : a' % 2 = 1 := by omega
          have hb' : b' % 2 = 1 := by omega
          omega
      obtain ⟨a, ha⟩ := h2sub
      refine ⟨⟨a, b'⟩, ?_⟩
      rw [hxHalf]
      have ha' : 2 * a + b' = a' := by omega
      ext
      · simp only [toQsqrtdHalfHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadraticNumberFields.Zsqrtd.halfInt]
        congr 1; exact_mod_cast ha'
      · simp [toQsqrtdHalfHom, QuadraticNumberFields.Zsqrtd.halfInt])
    (fun z => map_isIntegral_int (toQsqrtdHalfHom d hd1) (Algebra.IsIntegral.isIntegral (R := ℤ) z))

lemma discr_of_mod_four_eq_one (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd1 : d % 4 = 1) :
    NumberField.discr (Qsqrtd (d : ℚ)) = d := by
  let e := ringOfIntegers_equiv_of_mod_four_eq_one d hd1
  let f : QuadraticAlgebra ℤ ((d - 1) / 4) 1 ≃ₐ[ℤ] 𝓞 (Qsqrtd (d : ℚ)) :=
    QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv e.symm
  let b' : Module.Basis (Fin 2) ℤ (𝓞 (Qsqrtd (d : ℚ))) :=
    (QuadraticAlgebra.basis ((d - 1) / 4) 1).map f.toLinearEquiv
  rw [← NumberField.discr_eq_discr (Qsqrtd (d : ℚ)) b']
  change Algebra.discr ℤ (⇑f ∘ ⇑(QuadraticAlgebra.basis ((d - 1) / 4) 1)) = d
  rw [← Algebra.discr_eq_discr_of_algEquiv _ f, QuadraticAlgebra.discr_basis_int]
  omega

lemma dedekindZeta_residue_eq_of_algEquiv {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] (eK : K ≃ₐ[ℚ] L) :
    NumberField.dedekindZeta_residue K = NumberField.dedekindZeta_residue L := by
  let eO : 𝓞 K ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv eK.toRingEquiv
  have hnorm_map : ∀ I : Ideal (𝓞 K), (I.map eO.toRingHom).absNorm = I.absNorm := by
    intro I
    let qeq : (𝓞 K ⧸ I) ≃+* (𝓞 L ⧸ I.map eO.toRingHom) :=
      Ideal.quotientEquiv I (I.map eO.toRingHom) eO rfl
    exact (Nat.card_congr qeq.toEquiv).symm
  have hcard_eq : ∀ s : ℝ,
      Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ s} =
      Nat.card {J : (Ideal (𝓞 L))⁰ // Ideal.absNorm (J : Ideal (𝓞 L)) ≤ s} := by
    intro s
    refine Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hle⟩ =>
          ⟨⟨I.map eO.toRingHom, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
            (by rw [hnorm_map]; exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr hI)⟩,
            by change ((I.map eO.toRingHom).absNorm : ℝ) ≤ s; rw [hnorm_map I]; exact hle⟩
        invFun := fun ⟨⟨J, hJ⟩, hle⟩ =>
          ⟨⟨J.map eO.symm.toRingHom, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
            (by
              let qeq : (𝓞 L ⧸ J) ≃+* (𝓞 K ⧸ J.map eO.symm.toRingHom) :=
                Ideal.quotientEquiv J (J.map eO.symm.toRingHom) eO.symm rfl
              have hn : (J.map eO.symm.toRingHom).absNorm = J.absNorm := (Nat.card_congr qeq.toEquiv).symm
              rw [hn]; exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr hJ)⟩,
            by
              let qeq : (𝓞 L ⧸ J) ≃+* (𝓞 K ⧸ J.map eO.symm.toRingHom) :=
                Ideal.quotientEquiv J (J.map eO.symm.toRingHom) eO.symm rfl
              have hn : (J.map eO.symm.toRingHom).absNorm = J.absNorm := (Nat.card_congr qeq.toEquiv).symm
              change ((J.map eO.symm.toRingHom).absNorm : ℝ) ≤ s; rw [hn]; exact hle⟩
        left_inv := fun ⟨⟨I, hI⟩, hle⟩ => by
          ext : 2
          change (I.map eO.toRingHom).map eO.symm.toRingHom = I
          rw [Ideal.map_map]; simp
        right_inv := fun ⟨⟨J, hJ⟩, hle⟩ => by
          ext : 2
          change (J.map eO.symm.toRingHom).map eO.toRingHom = J
          rw [Ideal.map_map]; simp }
  have h1 := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have h2 := NumberField.Ideal.tendsto_norm_le_div_atTop₀ L
  have h1' : Tendsto (fun s : ℝ =>
      (Nat.card {J : (Ideal (𝓞 L))⁰ // Ideal.absNorm (J : Ideal (𝓞 L)) ≤ s} : ℝ) / s) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    exact h1.congr fun s => by rw [hcard_eq s]
  exact tendsto_nhds_unique h1' h2

end Erdos1140R2H2Alg



namespace Erdos1140R2H2

open scoped BigOperators Real Nat
open Finset Filter Topology


private lemma exists_nonresidue_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r : ℕ, 0 < r ∧ r < p ∧ jacobiSym (r : ℤ) p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    intro h2
    have := ZMod.ringChar_zmod_n p
    rw [h2] at this
    exact hp2 this.symm)
  have ha0 : a ≠ 0 := by
    intro h0
    apply ha
    exact ⟨0, by simp [h0]⟩
  refine ⟨a.val, Nat.pos_of_ne_zero (fun h => ha0 (by simpa using (ZMod.val_eq_zero a).mp h)),
    ZMod.val_lt a, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hcast : ((a.val : ℕ) : ZMod p) = a := ZMod.natCast_zmod_val a
  rw [legendreSym.eq_neg_one_iff]
  simpa [Int.cast_natCast, hcast] using ha

private def quadChar (m : ℕ) (hm : 0 < m) : DirichletCharacter ℂ (4 * m) where
  toFun x := if x.val % 2 = 0 then 0 else (jacobiSym (m : ℤ) x.val : ℂ)
  map_one' := by
    have h1 : (1 : ZMod (4 * m)).val = 1 := ZMod.val_one'' (by omega)
    simp [h1]
  map_mul' a b := by
    let _ : NeZero (4 * m) := ⟨by omega⟩
    have hval : (a * b).val = (a.val * b.val) % (4 * m) := ZMod.val_mul a b
    have hmod2 : ((a.val * b.val) % (4 * m)) % 2 = (a.val * b.val) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) m)
    by_cases ha : a.val % 2 = 0
    · have hab : (a * b).val % 2 = 0 := by
        rw [hval, hmod2, Nat.mul_mod, ha, zero_mul, Nat.zero_mod]
      simp [ha, hab]
    · by_cases hb : b.val % 2 = 0
      · have hab : (a * b).val % 2 = 0 := by
          rw [hval, hmod2, Nat.mul_mod, hb, mul_zero, Nat.zero_mod]
        simp [hb, hab]
      · have ha_odd : Odd a.val := Nat.odd_iff.mpr (by omega)
        have hb_odd : Odd b.val := Nat.odd_iff.mpr (by omega)
        have hab_odd : Odd (a.val * b.val) := ha_odd.mul hb_odd
        have hval_odd : (a * b).val % 2 ≠ 0 := by
          rw [hval, hmod2, Nat.odd_iff.mp hab_odd]
          decide
        simp only [ha, hb, hval_odd, ↓reduceIte]
        rw [hval, ← jacobiSym.mod_right' m hab_odd,
          jacobiSym.mul_right' (m : ℤ) (by omega) (by omega)]
        push_cast
        rfl
  map_nonunit' x hx := by
    let _ : NeZero (4 * m) := ⟨by omega⟩
    by_cases h2 : x.val % 2 = 0
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hnotcop : Nat.gcd x.val (4 * m) ≠ 1 := by
        intro hcop
        have hu : IsUnit ((x.val : ℕ) : ZMod (4 * m)) :=
          (ZMod.isUnit_iff_coprime x.val (4 * m)).mpr hcop
        rw [ZMod.natCast_zmod_val] at hu
        exact hx hu
      have hcop4 : Nat.Coprime x.val 4 := by
        exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2
      have hnotcop_m : Nat.gcd x.val m ≠ 1 := by
        intro hcm
        exact hnotcop (hcop4.mul_right hcm).gcd_eq_one
      have hne0 : x.val ≠ 0 := by omega
      have hgc : (m : ℤ).gcd x.val ≠ 1 := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
        exact hnotcop_m
      let _ : NeZero x.val := ⟨hne0⟩
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgc]
      simp

private lemma quadChar_apply_nat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    quadChar m hm (n : ZMod (4 * m)) =
      if n % 2 = 0 then 0 else (jacobiSym (m : ℤ) n : ℂ) := by
  let _ : NeZero (4 * m) := ⟨by omega⟩
  change (if (n : ZMod (4 * m)).val % 2 = 0 then 0 else (jacobiSym (m : ℤ) (n : ZMod (4 * m)).val : ℂ)) = _
  rw [ZMod.val_natCast]
  have hmod2 : (n % (4 * m)) % 2 = n % 2 :=
    Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) m)
  rw [hmod2]
  by_cases h2 : n % 2 = 0
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    rw [← jacobiSym.mod_right' m (Nat.odd_iff.mpr (by omega))]

private lemma quadChar_isReal {m : ℕ} (hm : 0 < m) (n : ℕ) :
    quadChar m hm n = ((quadChar m hm n).re : ℂ) ∧
      ((quadChar m hm n).re = 0 ∨ (quadChar m hm n).re = 1 ∨ (quadChar m hm n).re = -1) := by
  rw [quadChar_apply_nat]
  by_cases h2 : n % 2 = 0
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]

private lemma quadChar_isPrimitive {m : ℕ} (hm : 0 < m) (hm4 : m % 4 = 2) (hsq : Squarefree m) :
    (quadChar m hm).IsPrimitive := by
  let _ : NeZero (4 * m) := ⟨by omega⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := (quadChar m hm).conductor_dvd_level
  by_contra hne
  have hlt : (quadChar m hm).conductor < 4 * m :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 < t := by nlinarith
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd t
  have hp_dvd : p ∣ 4 * m := dvd_trans hpt ⟨(quadChar m hm).conductor, by linarith⟩
  have hdiv_dvd : 4 * m / p ∣ 4 * m := Nat.div_dvd_of_dvd hp_dvd
  have hcdvd : (quadChar m hm).conductor ∣ 4 * m / p := by
    obtain ⟨t', ht'⟩ := hpt
    refine ⟨t', ?_⟩
    have hmul : (4 * m / p) * p = 4 * m := Nat.div_mul_cancel hp_dvd
    have hp0 : 0 < p := hp.pos
    have : (4 * m / p) * p = ((quadChar m hm).conductor * t') * p := by
      calc (4 * m / p) * p = 4 * m := hmul
        _ = (quadChar m hm).conductor * t := ht
        _ = (quadChar m hm).conductor * (p * t') := by rw [ht']
        _ = ((quadChar m hm).conductor * t') * p := by ring
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hfac : (quadChar m hm).FactorsThrough (4 * m / p) :=
    DirichletCharacter.FactorsThrough.mono (χ := quadChar m hm)
      (quadChar m hm).factorsThrough_conductor hcdvd hdiv_dvd
  have hdiv_pos : 0 < 4 * m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  let _ : NeZero (4 * m / p) := ⟨by omega⟩
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdiv_dvd).mp hfac
  by_cases hp2 : p = 2
  · let k := m / 2
    have hm2k : m = 2 * k := by omega
    have hk_odd : k % 2 = 1 := by omega
    have hcop : Nat.Coprime 8 k :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hk_odd)).pow_left 3
    let e := ZMod.chineseRemainder hcop
    let _ : NeZero (8 * k) := ⟨by omega⟩
    let xZ : ZMod (8 * k) := e.symm (5, 1)
    let x : ℕ := xZ.val
    have hx8Z : (x : ZMod 8) = 5 := by
      have h1 : (e xZ).1 = 5 := by simp [xZ]
      have h2 : (xZ.cast : ZMod 8) = 5 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_right 8 k)] at h2
      exact h2
    have hx8 : x % 8 = 5 := by
      have := congrArg ZMod.val hx8Z
      rw [ZMod.val_natCast] at this
      exact this.trans (by decide : (5 : ZMod 8).val = 5)
    have hxk : (x : ZMod k) = 1 := by
      have h1 : (e xZ).2 = 1 := by simp [xZ]
      have h2 : (xZ.cast : ZMod k) = 1 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_left k 8)] at h2
      exact h2
    have hx_cop : Nat.Coprime x (4 * m) := by
      have h4m : 4 * m = 8 * k := by omega
      rw [h4m]
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.coprime_iff_gcd_eq_one]
        have : Nat.gcd x 8 = Nat.gcd (x % 8) 8 := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [this, hx8]; decide
      · rw [← ZMod.isUnit_iff_coprime, hxk]; exact isUnit_one
    have hx_unit : IsUnit (x : ZMod (4 * m)) := (ZMod.isUnit_iff_coprime x (4 * m)).mpr hx_cop
    have hx_mod : (x : ZMod (4 * m / p)) = 1 := by
      have hdiv : 4 * m / p = 4 * k := by rw [hp2]; omega
      have h1 : 4 ∣ x - 1 := by omega
      have h2 : k ∣ x - 1 := by
        have hxk' := (ZMod.natCast_eq_natCast_iff x 1 k).mp (by simpa using hxk)
        exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp hxk'.symm
      have hcop4k : Nat.Coprime 4 k :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hk_odd)).pow_left 2
      have h4k : 4 * k ∣ x - 1 := hcop4k.mul_dvd_of_dvd_of_dvd h1 h2
      have hmeq : x ≡ 1 [MOD (4 * m / p)] := by
        rw [hdiv]
        exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr h4k |>.symm
      simpa using (ZMod.natCast_eq_natCast_iff x 1 (4 * m / p)).mpr hmeq
    have hmem : hx_unit.unit ∈ (ZMod.unitsMap hdiv_dvd).ker := by
      rw [MonoidHom.mem_ker]
      ext
      simpa [ZMod.unitsMap_def, hx_unit.unit_spec] using hx_mod
    have h1 := hker hmem
    rw [MonoidHom.mem_ker] at h1
    have hval1 : quadChar m hm (x : ZMod (4 * m)) = 1 := by
      have := congrArg Units.val h1
      simpa [hx_unit.unit_spec] using this
    have hval2 : quadChar m hm (x : ZMod (4 * m)) = -1 := by
      rw [quadChar_apply_nat]
      have hx_odd : x % 2 = 1 := by omega
      simp only [hx_odd, Nat.one_ne_zero, ↓reduceIte]
      have hx_odd' : Odd x := Nat.odd_iff.mpr hx_odd
      have hJ : jacobiSym (m : ℤ) x = -1 := by
        rw [hm2k, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_two hx_odd',
          ZMod.χ₈_nat_mod_eight, hx8]
        have hχ8 : ZMod.χ₈ (5 : ℕ) = -1 := by decide
        rw [hχ8]
        have hJk : jacobiSym (k : ℤ) x = 1 := by
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hk_odd) (by omega)]
          have : (x : ℤ) % (k : ℤ) = (1 : ℤ) % (k : ℤ) := by
            have := (ZMod.natCast_eq_natCast_iff x 1 k).mp (by simpa using hxk)
            exact_mod_cast this
          rw [jacobiSym.mod_left' this, jacobiSym.one_left]
        rw [hJk, mul_one]
      rw [hJ]; norm_num
    rw [hval1] at hval2
    norm_num at hval2
  · have hp_dvd_m : p ∣ m := (hp.dvd_mul.mp hp_dvd).resolve_left (fun h => by
      have h22 : p ∣ 2 ^ 2 := by simpa using h
      obtain ⟨e, he_le, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h22
      have he0 : e ≠ 0 := by intro h0; rw [h0] at he; exact hp.ne_one he
      have : e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl
      · exact hp2 (by simpa using he)
      · rw [he] at hp; exact absurd hp (by decide))
    obtain ⟨r, hr⟩ := hp_dvd_m
    have hp_not_dvd_r : ¬ p ∣ r := by
      intro hpr
      have : p * p ∣ m := by rw [hr]; exact mul_dvd_mul_left p hpr
      exact hp.not_isUnit (hsq p this)
    have hcop : Nat.Coprime p (4 * r) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (hp.coprime_iff_not_dvd.mpr (fun h => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))).pow_right 2
      · exact hp.coprime_iff_not_dvd.mpr hp_not_dvd_r
    obtain ⟨a, ha_pos, ha_lt, ha_nr⟩ := exists_nonresidue_prime hp hp2
    let e := ZMod.chineseRemainder hcop
    have hr_pos : 0 < r := by
      by_contra h0; push Not at h0; have : r = 0 := by omega
      rw [this, mul_zero] at hr; omega
    let _ : NeZero (p * (4 * r)) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
    let xZ : ZMod (p * (4 * r)) := e.symm ((a : ZMod p), 1)
    let x : ℕ := xZ.val
    have hxp : (x : ZMod p) = (a : ZMod p) := by
      have h1 : (e xZ).1 = (a : ZMod p) := by simp [xZ]
      have h2 : (xZ.cast : ZMod p) = (a : ZMod p) := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_right p (4 * r))] at h2
      exact h2
    have hx4r : (x : ZMod (4 * r)) = 1 := by
      have h1 : (e xZ).2 = 1 := by simp [xZ]
      have h2 : (xZ.cast : ZMod (4 * r)) = 1 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_left (4 * r) p)] at h2
      exact h2
    have hx_mod4 : x % 4 = 1 := by
      have h4 : (4 : ℕ) ∣ 4 * r := dvd_mul_right 4 r
      have h1 : (x : ZMod 4) = 1 := by
        have := congrArg (ZMod.castHom h4 (ZMod 4)) hx4r
        simpa using this
      have := congrArg ZMod.val h1
      rw [ZMod.val_natCast] at this
      exact this.trans (by decide : (1 : ZMod 4).val = 1)
    have hx_cop_p : Nat.Coprime x p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by
        have h0 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr h
        rw [hxp] at h0
        have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
        exact Nat.not_lt_of_ge (Nat.le_of_dvd ha_pos hd) ha_lt)
    have hx_cop : Nat.Coprime x (4 * m) := by
      have h4m : 4 * m = p * (4 * r) := by rw [hr]; ring
      rw [h4m]
      refine Nat.Coprime.mul_right hx_cop_p ?_
      rw [← ZMod.isUnit_iff_coprime, hx4r]; exact isUnit_one
    have hx_unit : IsUnit (x : ZMod (4 * m)) := (ZMod.isUnit_iff_coprime x (4 * m)).mpr hx_cop
    have hdiv : 4 * m / p = 4 * r := by
      rw [hr, show 4 * (p * r) = p * (4 * r) by ring, Nat.mul_div_cancel_left _ hp.pos]
    have hx_mod_div : (x : ZMod (4 * m / p)) = 1 := by
      have hmeq : x ≡ 1 [MOD (4 * m / p)] := by
        rw [hdiv]
        exact (ZMod.natCast_eq_natCast_iff x 1 (4 * r)).mp (by simpa using hx4r)
      simpa using (ZMod.natCast_eq_natCast_iff x 1 (4 * m / p)).mpr hmeq
    have hmem : hx_unit.unit ∈ (ZMod.unitsMap hdiv_dvd).ker := by
      rw [MonoidHom.mem_ker]
      ext
      simpa [ZMod.unitsMap_def, hx_unit.unit_spec] using hx_mod_div
    have h1 := hker hmem
    rw [MonoidHom.mem_ker] at h1
    have hval1 : quadChar m hm (x : ZMod (4 * m)) = 1 := by
      have := congrArg Units.val h1
      simpa [hx_unit.unit_spec] using this
    have hval2 : quadChar m hm (x : ZMod (4 * m)) = -1 := by
      rw [quadChar_apply_nat]
      have hx_odd : x % 2 = 1 := by omega
      simp only [hx_odd, Nat.one_ne_zero, ↓reduceIte]
      have hJ : jacobiSym (m : ℤ) x = -1 := by
        rw [hr, Nat.cast_mul, jacobiSym.mul_left]
        have hJp : jacobiSym (p : ℤ) x = -1 := by
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)) hx_mod4]
          have hmod : (x : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by
            have := (ZMod.natCast_eq_natCast_iff x a p).mp hxp
            exact_mod_cast this
          rw [jacobiSym.mod_left' hmod, ha_nr]
        have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hr2 : r % 2 = 0 := by
          have := congrArg (· % 2) hr
          rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod] at this
          omega
        let s := r / 2
        have hrs : r = 2 * s := by omega
        have hs_odd : s % 2 = 1 := by
          have : m = 2 * (p * s) := by rw [hr, hrs]; ring
          have : (p * s) % 2 = 1 := by omega
          rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod] at this
          exact this
        have hx8 : x % 8 = 1 := by
          have h8 : (8 : ℕ) ∣ 4 * r := by rw [hrs]; exact ⟨s, by ring⟩
          have h1 : (x : ZMod 8) = 1 := by
            have := congrArg (ZMod.castHom h8 (ZMod 8)) hx4r
            rw [map_natCast, map_one] at this; exact this
          have := congrArg ZMod.val h1
          rw [ZMod.val_natCast] at this
          exact this.trans (by decide : (1 : ZMod 8).val = 1)
        have hJr : jacobiSym (r : ℤ) x = 1 := by
          rw [hrs, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
            jacobiSym.at_two (Nat.odd_iff.mpr hx_odd), ZMod.χ₈_nat_mod_eight, hx8]
          have hχ8 : ZMod.χ₈ (1 : ℕ) = 1 := by decide
          rw [hχ8, one_mul]
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hs_odd) hx_mod4]
          have hs_dvd : s ∣ 4 * r := by rw [hrs]; exact ⟨8, by ring⟩
          have hxs : (x : ZMod s) = 1 := by
            have := congrArg (ZMod.castHom hs_dvd (ZMod s)) hx4r
            rw [map_natCast, map_one] at this; exact this
          have hmod : (x : ℤ) % (s : ℤ) = (1 : ℤ) % (s : ℤ) := by
            have := (ZMod.natCast_eq_natCast_iff x 1 s).mp (by simpa using hxs)
            exact_mod_cast this
          rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
        rw [hJp, hJr, mul_one]
      rw [hJ]; norm_num
    rw [hval1] at hval2
    norm_num at hval2


private lemma norm_gaussSum_primitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) := by
  have h1 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (-1 : ZMod N)
  simp only [neg_neg, map_one, smul_eq_mul, mul_one] at h1
  have h2 : ZMod.dft (ZMod.dft (χ : ZMod N → ℂ)) (-1) =
      gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar) := by
    have hft : ZMod.dft (χ : ZMod N → ℂ) = fun k => χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
      ext k; exact hχ.fourierTransform_eq_inv_mul_gaussSum k
    rw [hft, ZMod.dft_mul_const]
    dsimp only
    have hneg : ZMod.dft (fun k : ZMod N => (⇑(χ⁻¹) : ZMod N → ℂ) (-k)) (-1) =
        ZMod.dft (⇑(χ⁻¹) : ZMod N → ℂ) 1 := by
      have := congrFun (ZMod.dft_comp_neg (⇑(χ⁻¹) : ZMod N → ℂ)) (-1)
      simpa using this
    rw [hneg]
    have hinv : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
      have hcond : χ⁻¹.conductor = χ.conductor := by
        have hfac_iff : ∀ d : ℕ, χ⁻¹.FactorsThrough d ↔ χ.FactorsThrough d := by
          intro d
          have hunit_inv : ∀ u : (ZMod N)ˣ, (MulChar.toUnitHom χ⁻¹) u = ((MulChar.toUnitHom χ) u)⁻¹ := by
            intro u
            apply eq_inv_of_mul_eq_one_left
            ext
            change χ⁻¹ (u : ZMod N) * χ (u : ZMod N) = 1
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
          constructor <;> intro hf
          · have hd := hf.dvd
            rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hf ⊢
            intro u hu
            have h1' := hf hu
            rw [MonoidHom.mem_ker] at h1' ⊢
            rw [hunit_inv, inv_eq_one] at h1'
            exact h1'
          · have hd := hf.dvd
            rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hf ⊢
            intro u hu
            have h1' := hf hu
            rw [MonoidHom.mem_ker] at h1' ⊢
            rw [hunit_inv, h1', inv_one]
        unfold DirichletCharacter.conductor
        congr 1
        ext d
        exact hfac_iff d
      rw [hcond, hχ]
    rw [hinv.fourierTransform_eq_inv_mul_gaussSum 1]
    simp [mul_comm]
  have heq : (N : ℂ) = gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar) := by
    rw [← h1, h2]
  have hstar : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = ‖gaussSum χ ZMod.stdAddChar‖ := by
    have hst := star_gaussSum_eq χ ZMod.stdAddChar
    have hinv_add : (ZMod.stdAddChar (N := N))⁻¹ = ZMod.stdAddChar.mulShift (-1 : ZMod N) := by
      ext j
      simp [AddChar.mulShift_apply, AddChar.inv_apply, AddChar.map_neg_eq_inv]
    rw [hinv_add] at hst
    have hshift := gaussSum_mulShift_eq χ⁻¹ (ZMod.stdAddChar (N := N)) (-1 : (ZMod N)ˣ)
    have hneg1 : ((-1 : (ZMod N)ˣ) : ZMod N) = -1 := rfl
    rw [hneg1] at hshift
    rw [hshift] at hst
    have hunit : ‖χ (-1)‖ = 1 := χ.unit_norm_eq_one (-1 : (ZMod N)ˣ)
    have hn := congrArg norm hst
    simp only [inv_inv, norm_star, norm_mul, hunit, one_mul] at hn
    exact hn.symm
  have hnorm_eq : (N : ℝ) = ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
    have hn := congrArg norm heq
    have hunit : ‖χ (-1)‖ = 1 := χ.unit_norm_eq_one (-1 : (ZMod N)ˣ)
    simp only [Complex.norm_natCast, norm_mul, hunit, one_mul, hstar, ← sq] at hn
    exact hn
  rw [hnorm_eq, Real.sqrt_sq (norm_nonneg _)]

private lemma harmonic_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hsplit : ∑ k ∈ Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) =
          (∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ)) + 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hsplit]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        have hcalc : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hn]

private lemma polya_vinogradov {N : ℕ} [NeZero N] (hN : 1 < N) {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (a b : ℕ) :
    ‖∑ n ∈ Icc a b, χ (n : ZMod N)‖ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hinv : ∀ n : ℕ, (N : ℂ) * χ (n : ZMod N) =
      gaussSum χ ZMod.stdAddChar *
        ∑ k : ZMod N, χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod N)) := by
    intro n
    have h := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (-(n : ZMod N))
    simp only [neg_neg, smul_eq_mul] at h
    rw [← h, ZMod.dft_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, smul_eq_mul]
    have hadd : ZMod.stdAddChar (-(k * -(n : ZMod N))) = ZMod.stdAddChar (k * (n : ZMod N)) := by
      congr 1; ring
    rw [hadd]
    ring
  have hsum : (N : ℂ) * (∑ n ∈ Icc a b, χ (n : ZMod N)) =
      gaussSum χ ZMod.stdAddChar *
        ∑ k : ZMod N, χ⁻¹ (-k) * (∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ Icc a b, (N : ℂ) * χ (n : ZMod N)
        = ∑ n ∈ Icc a b, gaussSum χ ZMod.stdAddChar *
            ∑ k : ZMod N, χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod N)) :=
          Finset.sum_congr rfl fun n _ => hinv n
      _ = gaussSum χ ZMod.stdAddChar *
            ∑ n ∈ Icc a b, ∑ k : ZMod N, χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod N)) := by
          rw [← Finset.mul_sum]
      _ = gaussSum χ ZMod.stdAddChar *
            ∑ k : ZMod N, ∑ n ∈ Icc a b, χ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod N)) := by
          rw [Finset.sum_comm]
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
  have hgeom : ∀ k : ZMod N, k ≠ 0 →
      ‖∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))‖ ≤
        1 / Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    intro k hk
    set z : ℂ := ZMod.stdAddChar k
    have hz_eq : ∀ n : ℕ, ZMod.stdAddChar (k * (n : ZMod N)) = z ^ n := by
      intro n
      induction n with
      | zero => simp [z]
      | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul, ih, pow_succ]
    have hval_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0))
    have hval_lt : k.val < N := ZMod.val_lt k
    have hsin_pos : 0 < Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
        have : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast hval_lt
        nlinarith [Real.pi_pos]
    set θ : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
    have hze : z = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      have h1 : z = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) := by
        rw [show z = (ZMod.toCircle k : ℂ) from rfl, ZMod.toCircle_apply]
      rw [h1]
      congr 1; dsimp [θ]; push_cast; ring
    have hnorm_sub : ‖1 - z‖ = 2 * Real.sin θ := by
      rw [hze]
      have h1 : 1 - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
          have := Real.cos_two_mul' θ
          have := Real.sin_sq_add_cos_sq θ
          linarith
        have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
        have hce1 : Complex.cos ((2 * θ : ℝ) : ℂ) = (Real.cos (2 * θ) : ℂ) := by
          exact_mod_cast (Complex.ofReal_cos (2 * θ)).symm
        have hse1 : Complex.sin ((2 * θ : ℝ) : ℂ) = (Real.sin (2 * θ) : ℂ) := by
          exact_mod_cast (Complex.ofReal_sin (2 * θ)).symm
        have hce2 : Complex.cos (θ : ℂ) = (Real.cos θ : ℂ) := (Complex.ofReal_cos θ).symm
        have hse2 : Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
        rw [hce1, hse1, hce2, hse2, hcos, hsin]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        linear_combination 2 * (Real.sin θ : ℂ) ^ 2 * hI2
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2 : (-2 * Complex.I * (Real.sin θ : ℂ)) = ((-(2 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      rw [hz1, sub_self, norm_zero] at hnorm_sub
      linarith
    have hz_norm : ‖z‖ = 1 := by
      rw [hze, Complex.norm_exp_ofReal_mul_I]
    by_cases hab : a ≤ b
    · have hgs : ∀ m, a ≤ m → (1 - z) * ∑ n ∈ Icc a m, z ^ n = z ^ a - z ^ (m + 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp [pow_succ]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
          ring
      have hsum_eq : ∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N)) =
          (z ^ a - z ^ (b + 1)) / (1 - z) := by
        rw [Finset.sum_congr rfl fun n _ => hz_eq n, eq_div_iff (sub_ne_zero.mpr hz_ne1.symm),
          mul_comm, hgs b hab]
      rw [hsum_eq, norm_div, hnorm_sub]
      have hnum : ‖z ^ a - z ^ (b + 1)‖ ≤ 2 := by
        calc ‖z ^ a - z ^ (b + 1)‖ ≤ ‖z ^ a‖ + ‖z ^ (b + 1)‖ := norm_sub_le _ _
          _ = 1 + 1 := by simp [hz_norm]
          _ = 2 := by norm_num
      calc ‖z ^ a - z ^ (b + 1)‖ / (2 * Real.sin θ)
          ≤ 2 / (2 * Real.sin θ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / Real.sin θ := by field_simp
    · have hempty : Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
  have hsin_sum : ∑ k ∈ Finset.univ.erase (0 : ZMod N),
      (1 : ℝ) / Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    have hbij : ∑ k ∈ Finset.univ.erase (0 : ZMod N),
        (1 : ℝ) / Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) =
        ∑ j ∈ Icc 1 (N - 1), (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simp only [Finset.mem_Icc]
        exact ⟨Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0)),
          Nat.le_sub_one_of_lt (ZMod.val_lt k)⟩
      · intro k₁ _ k₂ _ heq
        exact ZMod.val_injective N heq
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨(j : ZMod N), ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h0
          have hv : ((j : ZMod N).val) = 0 := by rw [h0, ZMod.val_zero]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
          omega
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ j ∈ Icc 1 (N - 1),
        (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) ≤
          (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      let m := min j (N - j)
      have hm_pos : 1 ≤ m := by omega
      have hm_half : 2 * m ≤ N := by omega
      have hsin_eq : Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) =
          Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) := by
        dsimp [m]
        rcases le_or_gt j (N - j) with hle | hgt
        · rw [min_eq_left hle]
        · rw [min_eq_right hgt.le]
          have hsub : Real.pi * ((N - j : ℕ) : ℝ) / (N : ℝ) =
              Real.pi - Real.pi * (j : ℝ) / (N : ℝ) := by
            rw [Nat.cast_sub (by omega)]; field_simp
          rw [hsub, Real.sin_pi_sub]
      rw [hsin_eq]
      have harg_le : Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_half
        nlinarith [Real.pi_pos]
      have hmul := Real.mul_le_sin (by positivity) harg_le
      have hsimp : 2 / Real.pi * (Real.pi * (m : ℝ) / (N : ℝ)) = 2 * (m : ℝ) / (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hmul
      have hpos : (0 : ℝ) < 2 * (m : ℝ) / (N : ℝ) := by positivity
      calc (1 : ℝ) / Real.sin (Real.pi * (m : ℝ) / (N : ℝ))
          ≤ 1 / (2 * (m : ℝ) / (N : ℝ)) := one_div_le_one_div_of_le hpos hmul
        _ = (N : ℝ) / (2 * (m : ℝ)) := by field_simp
        _ = (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) := rfl
    calc ∑ j ∈ Icc 1 (N - 1), (1 : ℝ) / Real.sin (Real.pi * (j : ℝ) / (N : ℝ))
        ≤ ∑ j ∈ Icc 1 (N - 1), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ 2 * ∑ m ∈ Icc 1 (N / 2), (N : ℝ) / (2 * (m : ℝ)) := by
          have hsplit : ∑ j ∈ Icc 1 (N - 1), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) =
              (∑ j ∈ Icc 1 (N / 2), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ))) +
              (∑ j ∈ Icc (N / 2 + 1) (N - 1), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ))) := by
            have hunion : Icc 1 (N - 1) = Icc 1 (N / 2) ∪ Icc (N / 2 + 1) (N - 1) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj : Disjoint (Icc 1 (N / 2)) (Icc (N / 2 + 1) (N - 1)) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hunion, Finset.sum_union hdisj]
          rw [hsplit]
          have hfirst : ∑ j ∈ Icc 1 (N / 2), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) =
              ∑ m ∈ Icc 1 (N / 2), (N : ℝ) / (2 * (m : ℝ)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_Icc] at hj
            rw [min_eq_left (by omega)]
          have hsecond : ∑ j ∈ Icc (N / 2 + 1) (N - 1), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) ≤
              ∑ m ∈ Icc 1 (N / 2), (N : ℝ) / (2 * (m : ℝ)) := by
            have hbij2 : ∑ j ∈ Icc (N / 2 + 1) (N - 1), (N : ℝ) / (2 * ((min j (N - j) : ℕ) : ℝ)) =
                ∑ m ∈ Icc 1 (N - 1 - N / 2), (N : ℝ) / (2 * (m : ℝ)) := by
              refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
              · intro m hm; simp only [Finset.mem_Icc] at hm
                refine ⟨N - m, ?_, by omega⟩
                simp only [Finset.mem_Icc]; omega
              · intro j hj; simp only [Finset.mem_Icc] at hj
                rw [min_eq_right (by omega)]
            rw [hbij2]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          linarith
      _ = (N : ℝ) * ∑ m ∈ Icc 1 (N / 2), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (N : ℝ) * (Real.log ((N / 2 : ℕ) : ℝ) + 1) := by
          gcongr
          exact harmonic_le_log_add_one (N / 2) (by omega)
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
          have hpos2 : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
          have hle2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
          gcongr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hnorm_sum : (N : ℝ) * ‖∑ n ∈ Icc a b, χ (n : ZMod N)‖ ≤
      Real.sqrt (N : ℝ) * ((N : ℝ) * (Real.log (N : ℝ) + 1)) := by
    calc (N : ℝ) * ‖∑ n ∈ Icc a b, χ (n : ZMod N)‖
        = ‖(N : ℂ) * ∑ n ∈ Icc a b, χ (n : ZMod N)‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖gaussSum χ ZMod.stdAddChar‖ *
            ‖∑ k : ZMod N, χ⁻¹ (-k) * ∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))‖ := by
          rw [hsum, norm_mul]
      _ = Real.sqrt (N : ℝ) *
            ‖∑ k ∈ Finset.univ.erase (0 : ZMod N),
              χ⁻¹ (-k) * ∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))‖ := by
          rw [norm_gaussSum_primitive hχ]
          congr 2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
          have h0 : χ⁻¹ (-(0 : ZMod N)) = 0 := by
            simp only [neg_zero]
            exact MulChar.map_nonunit _ (by
              intro hu
              have h1 := (ZMod.isUnit_iff_coprime 0 N).mp (by simpa using hu)
              simp at h1; omega)
          rw [h0, zero_mul, zero_add]
      _ ≤ Real.sqrt (N : ℝ) *
            ∑ k ∈ Finset.univ.erase (0 : ZMod N),
              ‖χ⁻¹ (-k) * ∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ Real.sqrt (N : ℝ) *
            ∑ k ∈ Finset.univ.erase (0 : ZMod N),
              (1 : ℝ) / Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) := by
          gcongr with k hk
          rw [norm_mul]
          calc ‖χ⁻¹ (-k)‖ * ‖∑ n ∈ Icc a b, ZMod.stdAddChar (k * (n : ZMod N))‖
              ≤ 1 * (1 / Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ))) := by
                gcongr
                · exact χ⁻¹.norm_le_one (-k)
                · exact hgeom k (Finset.mem_erase.mp hk).1
            _ = _ := one_mul _
      _ ≤ Real.sqrt (N : ℝ) * ((N : ℝ) * (Real.log (N : ℝ) + 1)) := by gcongr
  nlinarith


private def dconv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

private def isMult (f : ℕ → ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b

private lemma dconv_one (f g : ℕ → ℝ) : dconv f g 1 = f 1 * g 1 := by
  simp [dconv]

private lemma dconv_comm (f g : ℕ → ℝ) (n : ℕ) : dconv f g n = dconv g f n := by
  unfold dconv
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hpos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) (Nat.pos_of_ne_zero hn))
      have : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [h1, heq, h2]
      exact Nat.eq_of_mul_eq_mul_right hpos this
    · intro d hd
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn
    · intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn, mul_comm]

private lemma dconv_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    dconv (dconv f g) h n = dconv f (dconv g h) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dconv]
  · unfold dconv
    have hL : ∑ d ∈ n.divisors, (∑ a ∈ d.divisors, f a * g (d / a)) * h (n / d) =
        ∑ p ∈ n.divisors.sigma (fun d => d.divisors), f p.2 * g (p.1 / p.2) * h (n / p.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_mul ..
    have hR : ∑ a ∈ n.divisors, f a * (∑ b ∈ (n / a).divisors, g b * h (n / a / b)) =
        ∑ p ∈ n.divisors.sigma (fun a => (n / a).divisors), f p.1 * (g p.2 * h (n / p.1 / p.2)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, a⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, _⟩, ⟨had, hd0⟩⟩ := hp
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hd0)
      have han : a ∣ n := dvd_trans had hdn
      have hna0 : n / a ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) han) ha_pos)
      refine ⟨⟨han, hn⟩, ⟨?_, hna0⟩⟩
      obtain ⟨k, hk⟩ := hdn
      obtain ⟨j, hj⟩ := had
      refine ⟨k, ?_⟩
      have h1 : d / a = j := by rw [hj, Nat.mul_div_cancel_left _ ha_pos]
      have h2 : n / a = j * k := by
        rw [hk, hj, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
      rw [h1, h2]
    · intro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have ha : a₁ = a₂ := congrArg Sigma.fst heq
      have hq : d₁ / a₁ = d₂ / a₂ := by
        have := congrArg Sigma.snd heq; simpa using this
      have h1 := Nat.mul_div_cancel' hp₁.2.1
      have h2 := Nat.mul_div_cancel' hp₂.2.1
      have hd : d₁ = d₂ := by rw [← h1, ← h2, hq, ha]
      cases ha; cases hd; rfl
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨han, _⟩, ⟨hbn, hna0⟩⟩ := hp
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos han (Nat.pos_of_ne_zero hn)
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbn (Nat.pos_of_ne_zero hna0)
      refine ⟨⟨a * b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        refine ⟨⟨?_, hn⟩, ⟨dvd_mul_right a b, Nat.mul_ne_zero ha_pos.ne' hb_pos.ne'⟩⟩
        obtain ⟨k, hk⟩ := hbn
        refine ⟨k, ?_⟩
        have := Nat.mul_div_cancel' han
        rw [← this, hk]; ring
      · simp [Nat.mul_div_cancel_left _ ha_pos]
    · intro ⟨d, a⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨hdn, _⟩, ⟨had, hd0⟩⟩ := hp
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hd0)
      have hdiv : n / a / (d / a) = n / d := by
        obtain ⟨k, hk⟩ := hdn
        obtain ⟨j, hj⟩ := had
        have h1 : d / a = j := by rw [hj, Nat.mul_div_cancel_left _ ha_pos]
        have hj_pos : 0 < j := by
          by_contra h0; push Not at h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; exact hd0 hj
        have h2 : n / a = j * k := by rw [hk, hj, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
        have h3 : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
        rw [h1, h2, h3, Nat.mul_div_cancel_left _ hj_pos]
      rw [hdiv, mul_assoc]

private lemma dconv_isMult {f g : ℕ → ℝ} (hf : isMult f) (hg : isMult g) :
    isMult (dconv f g) := by
  refine ⟨by rw [dconv_one, hf.1, hg.1, mul_one], ?_⟩
  intro a b hcop
  rcases eq_or_ne a 0 with rfl | ha
  · simp [dconv]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [dconv]
  unfold dconv
  have hbij : ∑ d ∈ (a * b).divisors, f d * g (a * b / d) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, f (p.1 * p.2) * g (a * b / (p.1 * p.2)) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro ⟨d₁, d₂⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.mul_ne_zero ha hb⟩
    · intro ⟨d₁, d₂⟩ hp₁ ⟨d₁', d₂'⟩ hp₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
      have hcop1 : Nat.Coprime d₁ d₂' := hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
      have hcop2 : Nat.Coprime d₁' d₂ := hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
      have hd1 : d₁ ∣ d₁' := hcop1.dvd_of_dvd_mul_right ⟨d₂, by linarith⟩
      have hd1' : d₁' ∣ d₁ := hcop2.dvd_of_dvd_mul_right ⟨d₂', by linarith⟩
      have heq1 : d₁ = d₁' := Nat.dvd_antisymm hd1 hd1'
      have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero ha)
      have heq2 : d₂ = d₂' := Nat.eq_of_mul_eq_mul_left hd1_pos (heq1 ▸ heq)
      ext <;> assumption
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
      · have h1 := hcop.gcd_mul d
        rw [Nat.gcd_eq_left hd.1] at h1
        exact h1.symm
    · intro _ _; rfl
  rw [hbij, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd1a : d₁ ∣ a := Nat.dvd_of_mem_divisors hd₁
  have hd2b : d₂ ∣ b := Nat.dvd_of_mem_divisors hd₂
  have hcop12 : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left hd1a |>.coprime_dvd_right hd2b
  have hcopq : Nat.Coprime (a / d₁) (b / d₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1a)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2b)
  have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
    obtain ⟨q₁, hq₁⟩ := hd1a
    obtain ⟨q₂, hq₂⟩ := hd2b
    have hd1p : 0 < d₁ := Nat.pos_of_dvd_of_pos ⟨q₁, hq₁⟩ (Nat.pos_of_ne_zero ha)
    have hd2p : 0 < d₂ := Nat.pos_of_dvd_of_pos ⟨q₂, hq₂⟩ (Nat.pos_of_ne_zero hb)
    rw [hq₁, hq₂, Nat.mul_div_cancel_left _ hd1p, Nat.mul_div_cancel_left _ hd2p,
      show d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hd1p hd2p)]
  rw [hdiv, hf.2 d₁ d₂ hcop12, hg.2 (a / d₁) (b / d₂) hcopq]
  ring

private lemma isMult_nonneg_of_prime_pow {f : ℕ → ℝ} (hf : isMult f)
    (hp : ∀ p e : ℕ, p.Prime → 0 ≤ f (p ^ e)) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ f n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [hf.1]; norm_num
    · let p := n.minFac
      have hpp : p.Prime := Nat.minFac_prime (by omega)
      let e := n.factorization p
      have he_pos : 1 ≤ e :=
        Nat.pos_of_ne_zero ((Finsupp.mem_support_iff).mp (Nat.mem_primeFactors.mpr ⟨hpp, Nat.minFac_dvd n, by omega⟩))
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let r := n / p ^ e
      have hmul : p ^ e * r = n := Nat.mul_div_cancel' hpe_dvd
      have hcop : Nat.Coprime (p ^ e) r := by
        have hnd : ¬ p ∣ r := Nat.not_dvd_ordCompl hpp (show n ≠ 0 by omega)
        exact (hpp.coprime_iff_not_dvd.mpr hnd).pow_left e
      have hr_pos : 1 ≤ r := by
        by_contra h0; push Not at h0
        have hr0 : r = 0 := Nat.lt_one_iff.mp h0
        rw [hr0, mul_zero] at hmul; omega
      have hr_lt : r < n := by
        have hpe1 : 1 < p ^ e := one_lt_pow₀ hpp.one_lt (by omega)
        have h1 : 1 * r < p ^ e * r := Nat.mul_lt_mul_of_pos_right hpe1 hr_pos
        rw [one_mul, hmul] at h1
        exact h1
      rw [← hmul, hf.2 _ _ hcop]
      exact mul_nonneg (hp p e hpp) (ih r hr_lt hr_pos)

private lemma dconv_prime_pow {f g : ℕ → ℝ} {p : ℕ} (hp : p.Prime) (e : ℕ) :
    dconv f g (p ^ e) = ∑ j ∈ range (e + 1), f (p ^ j) * g (p ^ (e - j)) := by
  unfold dconv
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos]

private lemma dconv_one_complMult_prime_pow {c : ℝ} {χ : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : ∀ k, χ (p ^ k) = c ^ k) (hc : c = 0 ∨ c = 1 ∨ c = -1) (e : ℕ) :
    0 ≤ dconv (fun _ => 1) χ (p ^ e) := by
  rw [dconv_prime_pow hp]
  have hsum : ∑ j ∈ range (e + 1), (1 : ℝ) * χ (p ^ (e - j)) = ∑ j ∈ range (e + 1), c ^ j := by
    have h1 : ∑ j ∈ range (e + 1), (1 : ℝ) * χ (p ^ (e - j)) = ∑ j ∈ range (e + 1), c ^ (e - j) :=
      Finset.sum_congr rfl fun j _ => by rw [one_mul, hχ]
    rw [h1]
    refine Finset.sum_bij (fun j _ => e - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨e - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hsum]
  rcases hc with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun j _ => by positivity
  · refine Finset.sum_nonneg fun j _ => by positivity
  · clear hsum
    have hnn_neg1 : ∀ n : ℕ, 0 ≤ ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have h0 : ∑ j ∈ range (2 * m + 1 + 1), (-1 : ℝ) ^ j = 0 := by
            clear ih
            induction m with
            | zero => simp
            | succ t iht =>
              have h1 : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by omega
              rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, iht]
              have hev : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
              have hodd : Odd (2 * t + 1 + 1 + 1) := ⟨t + 1, by omega⟩
              rw [hev.neg_one_pow, hodd.neg_one_pow]; ring
          linarith
        · rw [Finset.sum_range_succ]
          have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
          rw [hev.neg_one_pow]
          linarith
    exact hnn_neg1 e

private noncomputable def chiRe {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ :=
  (χ (n : ZMod N)).re

private lemma chiRe_complMult {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ)) :
    chiRe χ 1 = 1 ∧ ∀ a b : ℕ, chiRe χ (a * b) = chiRe χ a * chiRe χ b := by
  refine ⟨by simp [chiRe], ?_⟩
  intro a b
  unfold chiRe
  have h := map_mul χ (a : ZMod N) (b : ZMod N)
  rw [← Nat.cast_mul, hreal (a * b), hreal a, hreal b, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private lemma chiRe_isMult {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ)) :
    isMult (chiRe χ) :=
  ⟨(chiRe_complMult hreal).1, fun a b _ => (chiRe_complMult hreal).2 a b⟩

private lemma chiRe_pow {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ)) (p k : ℕ) :
    chiRe χ (p ^ k) = (chiRe χ p) ^ k := by
  induction k with
  | zero => simp [(chiRe_complMult hreal).1]
  | succ k ih => rw [pow_succ, (chiRe_complMult hreal).2, ih, pow_succ]

private lemma dconv_one_chiRe_nonneg {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1)) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ dconv (fun _ => 1) (chiRe χ) n := by
  have hm : isMult (dconv (fun _ => 1) (chiRe χ)) :=
    dconv_isMult ⟨rfl, fun _ _ _ => by ring⟩ (chiRe_isMult (fun n => (hreal n).1))
  refine isMult_nonneg_of_prime_pow hm fun p e hp => ?_
  exact dconv_one_complMult_prime_pow hp (chiRe_pow (fun n => (hreal n).1) p) (hreal p).2 e

private lemma polya_vinogradov_re {N : ℕ} [NeZero N] (hN : 1 < N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (a b : ℕ) :
    |∑ n ∈ Icc a b, chiRe χ n| ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hsum : ∑ n ∈ Icc a b, chiRe χ n = (∑ n ∈ Icc a b, χ (n : ZMod N)).re := by
    simp [chiRe, Complex.re_sum]
  rw [hsum]
  exact (Complex.abs_re_le_norm _).trans (polya_vinogradov hN hχ a b)

private lemma abs_chiRe_le_one {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1))
    (n : ℕ) : |chiRe χ n| ≤ 1 := by
  unfold chiRe
  rcases (hreal n).2 with h | h | h <;> simp [h]

private lemma log_le_rpow_div_e {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / (a * Real.exp 1) := by
  have hpos : 0 < x ^ a / Real.exp 1 := div_pos (Real.rpow_pos_of_pos hx a) (Real.exp_pos 1)
  have h1 : Real.log (x ^ a / Real.exp 1) ≤ x ^ a / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (Real.rpow_pos_of_pos hx a).ne' (Real.exp_pos 1).ne',
    Real.log_rpow hx, Real.log_exp] at h1
  have h2 : a * Real.log x ≤ x ^ a / Real.exp 1 := by linarith
  rw [le_div_iff₀ (mul_pos ha (Real.exp_pos 1))]
  have h3 := (le_div_iff₀ (Real.exp_pos 1)).mp h2
  linarith

private lemma log_le_16_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 16 * x ^ ((1 : ℝ) / 40) := by
  have he : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 := log_le_rpow_div_e hx (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)
  have hden : (1 : ℝ) / 16 < ((1 : ℝ) / 40) * Real.exp 1 := by linarith
  have hxp : 0 ≤ x ^ ((1 : ℝ) / 40) := (Real.rpow_pos_of_pos hx _).le
  have hdiv : x ^ ((1 : ℝ) / 40) / (((1 : ℝ) / 40) * Real.exp 1) ≤
      x ^ ((1 : ℝ) / 40) / ((1 : ℝ) / 16) :=
    div_le_div_of_nonneg_left hxp (by norm_num) hden.le
  linarith

private lemma log_add_one_le_17_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + 1 ≤ 17 * x ^ ((1 : ℝ) / 40) := by
  have h1 : Real.log x ≤ 16 * x ^ ((1 : ℝ) / 40) := log_le_16_rpow (by linarith)
  have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 40) := Real.one_le_rpow hx (by norm_num)
  linarith

private lemma log_le_4_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 10) := by
  have he : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 := log_le_rpow_div_e hx (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)
  have hden : (1 : ℝ) / 4 < ((1 : ℝ) / 10) * Real.exp 1 := by linarith
  have hxp : 0 ≤ x ^ ((1 : ℝ) / 10) := (Real.rpow_pos_of_pos hx _).le
  have hdiv : x ^ ((1 : ℝ) / 10) / (((1 : ℝ) / 10) * Real.exp 1) ≤
      x ^ ((1 : ℝ) / 10) / ((1 : ℝ) / 4) :=
    div_le_div_of_nonneg_left hxp (by norm_num) hden.le
  linarith

private lemma log_add_one_le_5_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + 1 ≤ 5 * x ^ ((1 : ℝ) / 10) := by
  have h1 : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 10) := log_le_4_rpow (by linarith)
  have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := Real.one_le_rpow hx (by norm_num)
  linarith

private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      nlinarith
    linarith

private lemma sum_rpow_neg_le {s : ℝ} (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s) ≤ (N : ℝ) ^ (1 - s) * (Real.log (N : ℝ) + 1) := by
  have hterm : ∀ k ∈ Icc 1 N, (k : ℝ) ^ (-s) ≤ (N : ℝ) ^ (1 - s) * ((1 : ℝ) / (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkn : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
    have hpow : (k : ℝ) ^ (1 - s) ≤ (N : ℝ) ^ (1 - s) :=
      Real.rpow_le_rpow hk_pos.le hkn (by linarith)
    have heq : (k : ℝ) ^ (-s) = (k : ℝ) ^ (1 - s) * ((1 : ℝ) / (k : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos]
      congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  calc ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s)
      ≤ ∑ k ∈ Icc 1 N, (N : ℝ) ^ (1 - s) * ((1 : ℝ) / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ (1 - s) * ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (1 - s) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_le_log_add_one N hN)
          (Real.rpow_nonneg (by positivity) _)

private lemma abs_dconv_le {f g F G : ℕ → ℝ}
    (hf : ∀ n, 1 ≤ n → |f n| ≤ F n) (hg : ∀ n, 1 ≤ n → |g n| ≤ G n)
    {n : ℕ} (hn : 1 ≤ n) :
    |dconv f g n| ≤ dconv F G n := by
  unfold dconv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
  rw [abs_mul]
  exact mul_le_mul (hf d hd_pos) (hg (n / d) hnd_pos) (abs_nonneg _) ((abs_nonneg _).trans (hf d hd_pos))

private lemma sum_dconv_eq_double (f g w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → w (a * b) = w a * w b) :
    ∑ n ∈ Icc 1 N, dconv f g n * w n =
      ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
        g p.1 * w p.1 * (f p.2 * w p.2) := by
  have h1 : ∑ n ∈ Icc 1 N, dconv f g n * w n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) * w n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [dconv, Finset.sum_mul]
  rw [h1, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.1 / x.2, x.2)) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    obtain ⟨⟨hn1, hnN⟩, hd_dvd, hn0⟩ := hx
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    have hq_pos : 1 ≤ n / d := Nat.div_pos hd_le hd_pos
    have hmul : n / d * d = n := Nat.div_mul_cancel hd_dvd
    refine ⟨⟨⟨hq_pos, (Nat.div_le_self n d).trans hnN⟩, ⟨hd_pos, hd_le.trans hnN⟩⟩, ?_⟩
    rw [hmul]; exact hnN
  · intro ⟨n₁, d₁⟩ hx₁ ⟨n₂, d₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
    simp only [Prod.mk.injEq] at heq
    have h1 : n₁ / d₁ * d₁ = n₁ := Nat.div_mul_cancel hx₁.2.1
    have h2 : n₂ / d₂ * d₂ = n₂ := Nat.div_mul_cancel hx₂.2.1
    have hn : n₁ = n₂ := by rw [← h1, ← h2, heq.1, heq.2]
    subst hn; have hd : d₁ = d₂ := heq.2; subst hd; rfl
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, habN⟩ := hab
    refine ⟨⟨a * b, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨by nlinarith, habN⟩, dvd_mul_left b a, by positivity⟩
    · simp only [Prod.mk.injEq, and_true]
      exact Nat.mul_div_cancel a (by omega)
  · intro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
    have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1) hd_pos
    have hmul : n / d * d = n := Nat.div_mul_cancel hx.2.1
    have hwn : w n = w (n / d) * w d := by
      conv_lhs => rw [← hmul]
      exact hw _ _ hq_pos hd_pos
    rw [hwn]; ring

private lemma dirichlet_hyperbola (f g w : ℕ → ℝ) {N U : ℕ} (hU1 : 1 ≤ U) (hUN : U ≤ N)
    (hw : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → w (a * b) = w a * w b) :
    ∑ n ∈ Icc 1 N, dconv f g n * w n =
      (∑ d ∈ Icc 1 U, g d * w d * ∑ k ∈ Icc 1 (N / d), f k * w k) +
      (∑ k ∈ Icc 1 (N / U), f k * w k * ∑ d ∈ Icc (U + 1) (N / k), g d * w d) := by
  rw [sum_dconv_eq_double f g w N hw]
  set S := (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  set A := S.filter (fun p => p.1 ≤ U)
  set B := S.filter (fun p => U < p.1)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    omega
  have hAB_union : A ∪ B = S := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp; by_cases h : p.1 ≤ U
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
  rw [← hAB_union, Finset.sum_union hAB_disj]
  congr 1
  · trans (∑ d ∈ Icc 1 U, ∑ k ∈ Icc 1 (N / d), g d * w d * (f k * w k))
    · rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, k⟩ hp
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        refine ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, ?_⟩⟩
        exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hp.1.2)
      · intro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, hk⟩ := h
        simp only [heq_eq_eq] at hk; rw [hk]
      · intro ⟨d, k⟩ hdk
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hdk
        refine ⟨(d, k), ?_, rfl⟩
        simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hdkN : d * k ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hdk.2.2
          linarith
        exact ⟨⟨⟨⟨hdk.1.1, hdk.1.2.trans hUN⟩, ⟨hdk.2.1, by nlinarith⟩⟩, hdkN⟩, hdk.1.2⟩
      · intro _ _; rfl
    · refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
  · trans (∑ k ∈ Icc 1 (N / U), ∑ d ∈ Icc (U + 1) (N / k), f k * w k * (g d * w d))
    · rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, k⟩ hp
        simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        have hkU : k ≤ N / U := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < U)]
          nlinarith
        have hdk : d ≤ N / k :=
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr hp.1.2
        exact ⟨⟨hp.1.1.2.1, hkU⟩, ⟨by omega, hdk⟩⟩
      · intro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, hd⟩ := h
        simp only [heq_eq_eq] at hd; rw [hd]
      · intro ⟨k, d⟩ hkd
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hkd
        refine ⟨(d, k), ?_, rfl⟩
        simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hdkN : d * k ≤ N :=
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hkd.2.2
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨hkd.1.1, by nlinarith⟩⟩, hdkN⟩, by omega⟩
      · intro ⟨d, k⟩ _; ring
    · refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]

private lemma sum_dconv_one_left (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, dconv (fun _ => 1) g n = ∑ d ∈ Icc 1 N, g d * ((N / d : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
  · simp
  · have h := dirichlet_hyperbola (fun _ => 1) g (fun _ => 1) hN le_rfl (fun _ _ _ _ => by ring)
    simp only [mul_one, one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h
    rw [h]
    have h2 : ∑ k ∈ Icc 1 (N / N), ∑ d ∈ Icc (N + 1) (N / k), g d = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hdiv : N / k ≤ N := Nat.div_le_self N k
      have hemp : Icc (N + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.add_sub_cancel]

private lemma sum_tau_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, dconv (fun _ => 1) (fun _ => 1) n ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  rw [sum_dconv_one_left]
  calc ∑ d ∈ Icc 1 N, (1 : ℝ) * ((N / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 N, (N : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        rw [one_mul, mul_one_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
        exact_mod_cast Nat.div_mul_le_self N d
    _ = (N : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_le_log_add_one N hN) (by positivity)

private lemma sum_tau3_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) n ≤
      (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
  have hcomm : ∀ n, dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) n =
      dconv (dconv (fun _ => 1) (fun _ => 1)) (fun _ => 1) n := fun n => dconv_comm _ _ n
  simp_rw [hcomm]
  have h := dirichlet_hyperbola (dconv (fun _ => 1) (fun _ => 1)) (fun _ => 1) (fun _ => 1)
    hN le_rfl (fun _ _ _ _ => by ring)
  simp only [mul_one, one_mul] at h
  rw [h]
  have h2 : ∑ k ∈ Icc 1 (N / N),
      dconv (fun _ => 1) (fun _ => 1) k * ∑ d ∈ Icc (N + 1) (N / k), (1 : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hemp : Icc (N + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by have := Nat.div_le_self N k; omega)
    rw [hemp, Finset.sum_empty, mul_zero]
  rw [h2, add_zero]
  calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), dconv (fun _ => 1) (fun _ => 1) k
      ≤ ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        have hnd : 1 ≤ N / d := Nat.div_pos hd.2 hd.1
        have htau := sum_tau_le hnd
        have hlog : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hnd) (by exact_mod_cast Nat.div_le_self N d)
        exact htau.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ ∑ d ∈ Icc 1 N, ((N : ℝ) * ((1 : ℝ) / (d : ℝ))) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          linarith
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        rw [mul_one_div, le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
        exact_mod_cast Nat.div_mul_le_self N d
    _ = (N : ℝ) * (Real.log (N : ℝ) + 1) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_left (harmonic_le_log_add_one N hN) (by positivity)
    _ = (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by ring

/- Abel summation (summation by parts) -/

private lemma sum_sub_succ_eq (w : ℕ → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ n ∈ Icc p (q - 1), (w n - w (n + 1)) = w p - w q := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have hemp : Icc p (p - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  | succ m hpm ih =>
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1]
    rcases eq_or_lt_of_le hpm with rfl | hpm_lt
    · simp
    · have hIcc2 : Icc p m = insert m (Icc p (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      ring

private lemma abel_sum_identity (a w : ℕ → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ n ∈ Icc p q, a n * w n =
      (∑ k ∈ Icc p q, a k) * w q +
      ∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1)) := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have hemp : Icc p (p - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  | succ m hpm ih =>
    have hm1 : m + 1 - 1 = m := by omega
    have hIcc1 : Icc p (m + 1) = insert (m + 1) (Icc p m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hm1, hIcc1, Finset.sum_insert (by simp), ih]
    have hsum_add : ∑ k ∈ insert (m + 1) (Icc p m), a k =
        a (m + 1) + ∑ k ∈ Icc p m, a k := Finset.sum_insert (by simp)
    rw [hsum_add]
    rcases eq_or_lt_of_le hpm with rfl | hpm_lt
    · have hemp : Icc p (p - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]; ring
    · have hIcc2 : Icc p m = insert m (Icc p (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_sub : ∑ n ∈ Icc p m, (∑ k ∈ Icc p n, a k) * (w n - w (n + 1)) =
          (∑ k ∈ Icc p m, a k) * (w m - w (m + 1)) +
          ∑ n ∈ Icc p (m - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1)) := by
        conv_lhs => rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [hsum_sub]; ring

private lemma abel_antitone_bound (a w : ℕ → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {M : ℝ} (_hM : 0 ≤ M)
    (hB : ∀ n ∈ Icc p q, |∑ k ∈ Icc p n, a k| ≤ M)
    (hw_nn : ∀ n ∈ Icc p q, 0 ≤ w n)
    (hw_anti : ∀ n ∈ Icc p (q - 1), w (n + 1) ≤ w n) :
    |∑ n ∈ Icc p q, a n * w n| ≤ M * w p := by
  rw [abel_sum_identity a w hp hpq]
  have h1 : |(∑ k ∈ Icc p q, a k) * w q| ≤ M * w q := by
    rw [abs_mul, abs_of_nonneg (hw_nn q (Finset.mem_Icc.mpr ⟨hpq, le_rfl⟩))]
    exact mul_le_mul_of_nonneg_right (hB q (Finset.mem_Icc.mpr ⟨hpq, le_rfl⟩))
      (hw_nn q (Finset.mem_Icc.mpr ⟨hpq, le_rfl⟩))
  have h2 : |∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1))| ≤
      ∑ n ∈ Icc p (q - 1), M * (w n - w (n + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hdiff : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn)
    rw [abs_mul, abs_of_nonneg hdiff]
    have hnq : n ∈ Icc p q := by
      simp only [Finset.mem_Icc] at hn ⊢; omega
    exact mul_le_mul_of_nonneg_right (hB n hnq) hdiff
  have htele : ∑ n ∈ Icc p (q - 1), M * (w n - w (n + 1)) = M * (w p - w q) := by
    rw [← Finset.mul_sum, sum_sub_succ_eq w hp hpq]
  calc |(∑ k ∈ Icc p q, a k) * w q +
        ∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1))|
      ≤ |(∑ k ∈ Icc p q, a k) * w q| +
        |∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1))| := abs_add_le _ _
    _ ≤ M * w q + M * (w p - w q) := by linarith
    _ = M * w p := by ring

private lemma abel_full_identity (a w : ℕ → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ n ∈ Icc p q, a n * w n =
      (∑ k ∈ Icc 1 q, a k) * w q - (∑ k ∈ Icc 1 (p - 1), a k) * w p +
      ∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc 1 n, a k) * (w n - w (n + 1)) := by
  have hB : ∀ n, p ≤ n → ∑ k ∈ Icc p n, a k =
      (∑ k ∈ Icc 1 n, a k) - (∑ k ∈ Icc 1 (p - 1), a k) := by
    intro n hpn
    have hunion : Icc 1 n = Icc 1 (p - 1) ∪ Icc p n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 1 (p - 1)) (Icc p n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [abel_sum_identity a w hp hpq, hB q hpq]
  have hsum : ∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc p n, a k) * (w n - w (n + 1)) =
      (∑ n ∈ Icc p (q - 1), (∑ k ∈ Icc 1 n, a k) * (w n - w (n + 1))) -
      (∑ k ∈ Icc 1 (p - 1), a k) * (∑ n ∈ Icc p (q - 1), (w n - w (n + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    rw [hB n hn.1]; ring
  rw [hsum, sum_sub_succ_eq w hp hpq]; ring

private lemma integral_rpow_neg_eq {α a b : ℝ} (hα : α ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-α) = (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx_pos.ne')).div_const (1 - α)
    have hval : (1 - α) * x ^ (1 - α - 1) / (1 - α) = x ^ (-α) := by
      have hexp : 1 - α - 1 = -α := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1]
    rw [← hval]
    exact hd
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  field_simp [h1]
  ring

private lemma abel_pow_tail_bound {a : ℕ → ℝ} {K s : ℝ} (hK : 0 ≤ K)
    (hA : ∀ n : ℕ, 1 ≤ n → |∑ k ∈ Icc 1 n, a k| ≤ K * (n : ℝ) ^ ((7 : ℝ) / 10))
    (hs1 : (49 : ℝ) / 50 ≤ s) {U Q : ℕ} (hU : 1 ≤ U) (hUQ : U < Q) :
    |∑ d ∈ Icc (U + 1) Q, a d * (d : ℝ) ^ (-s)| ≤
      K * ((Q : ℝ) ^ ((7 : ℝ) / 10 - s) + 5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) := by
  rw [abel_full_identity a (fun n => (n : ℝ) ^ (-s)) (by omega) (by omega)]
  have hU_sub : U + 1 - 1 = U := by omega
  rw [hU_sub]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hU1_pos : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) := by positivity
  have ht1 : |(∑ k ∈ Icc 1 Q, a k) * (Q : ℝ) ^ (-s)| ≤ K * (Q : ℝ) ^ ((7 : ℝ) / 10 - s) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hQ_pos.le _)]
    calc |∑ k ∈ Icc 1 Q, a k| * (Q : ℝ) ^ (-s)
        ≤ (K * (Q : ℝ) ^ ((7 : ℝ) / 10)) * (Q : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (hA Q (by omega)) (Real.rpow_nonneg hQ_pos.le _)
      _ = K * (Q : ℝ) ^ ((7 : ℝ) / 10 - s) := by
          rw [mul_assoc, ← Real.rpow_add hQ_pos, sub_eq_add_neg]
  have ht2 : |(∑ k ∈ Icc 1 U, a k) * ((U + 1 : ℕ) : ℝ) ^ (-s)| ≤
      K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hU1_pos.le _)]
    have hpow_le : ((U + 1 : ℕ) : ℝ) ^ (-s) ≤ (U : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast Nat.le_succ U) (by linarith)
    calc |∑ k ∈ Icc 1 U, a k| * ((U + 1 : ℕ) : ℝ) ^ (-s)
        ≤ (K * (U : ℝ) ^ ((7 : ℝ) / 10)) * (U : ℝ) ^ (-s) :=
          mul_le_mul (hA U hU) hpow_le (Real.rpow_nonneg hU1_pos.le _) (by positivity)
      _ = K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
          rw [mul_assoc, ← Real.rpow_add hU_pos, sub_eq_add_neg]
  have ht3 : |∑ d ∈ Icc (U + 1) (Q - 1),
        (∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))| ≤
      4 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
    have hterm : ∀ d ∈ Icc (U + 1) (Q - 1),
        |(∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))| ≤
          K * s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd1_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      have hdiff_eq : (d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s) =
          s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (-(s + 1)) := by
        rw [integral_rpow_neg_eq (by linarith) hd_pos hd1_le]
        have h1 : 1 - (s + 1) = -s := by ring
        have h2 : s + 1 - 1 = s := by ring
        rw [h1, h2, mul_div_cancel₀ _ (by linarith)]
      have hdiff_nn : 0 ≤ (d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s) := by
        exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hd_pos hd1_le (by linarith))
      rw [abs_mul, abs_of_nonneg hdiff_nn, hdiff_eq]
      calc |∑ k ∈ Icc 1 d, a k| * (s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (-(s + 1)))
          ≤ (K * (d : ℝ) ^ ((7 : ℝ) / 10)) *
              (s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (-(s + 1))) := by
            refine mul_le_mul_of_nonneg_right (hA d (by omega)) ?_
            rw [← hdiff_eq]; exact hdiff_nn
        _ = K * s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
              (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ (-(s + 1)) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ K * s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine intervalIntegral.integral_mono_on hd1_le ?_ ?_ fun t ht => ?_
            · refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hd1_le]
              intro t ht
              exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (-(s + 1))
                (Or.inl (lt_of_lt_of_le hd_pos ht.1).ne'))).continuousWithinAt
            · refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le hd1_le]
              intro t ht
              exact (Real.continuousAt_rpow_const t _
                (Or.inl (lt_of_lt_of_le hd_pos ht.1).ne')).continuousWithinAt
            · have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
              have hdt : (d : ℝ) ^ ((7 : ℝ) / 10) ≤ t ^ ((7 : ℝ) / 10) :=
                Real.rpow_le_rpow hd_pos.le ht.1 (by norm_num)
              calc (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ (-(s + 1))
                  ≤ t ^ ((7 : ℝ) / 10) * t ^ (-(s + 1)) :=
                    mul_le_mul_of_nonneg_right hdt (Real.rpow_nonneg ht_pos.le _)
                _ = t ^ ((7 : ℝ) / 10 - s - 1) := by
                    rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hsum_int : ∀ m : ℕ, U + 1 ≤ m →
        ∑ d ∈ Icc (U + 1) (m - 1), ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) =
          ∫ t in ((U + 1 : ℕ) : ℝ)..(m : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        have hIcc : Icc (U + 1) k = insert k (Icc (U + 1) (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
        have hint : ∀ a b : ℝ, 0 < a → a ≤ b →
            IntervalIntegrable (fun t : ℝ => t ^ ((7 : ℝ) / 10 - s - 1)) MeasureTheory.volume a b := by
          intro a b ha hab
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hab]
          intro t ht
          exact (Real.continuousAt_rpow_const t _
            (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
        exact intervalIntegral.integral_add_adjacent_intervals
          (hint ((U + 1 : ℕ) : ℝ) (k : ℝ) (by positivity) (by exact_mod_cast hk))
          (hint (k : ℝ) ((k + 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k))
    calc |∑ d ∈ Icc (U + 1) (Q - 1),
            (∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))|
        ≤ ∑ d ∈ Icc (U + 1) (Q - 1),
            |(∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc (U + 1) (Q - 1),
            K * s * ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) :=
          Finset.sum_le_sum hterm
      _ = K * s * ∫ t in ((U + 1 : ℕ) : ℝ)..(Q : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
          rw [← Finset.mul_sum, hsum_int Q (by omega)]
      _ = K * s * ((((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) - (Q : ℝ) ^ ((7 : ℝ) / 10 - s)) /
            (s - (7 : ℝ) / 10)) := by
          have heq : (fun t : ℝ => t ^ ((7 : ℝ) / 10 - s - 1)) =
              (fun t : ℝ => t ^ (-(s + 1 - (7 : ℝ) / 10))) := by
            ext t; congr 1; ring
          rw [heq, integral_rpow_neg_eq (by linarith) hU1_pos (by exact_mod_cast (by omega : U + 1 ≤ Q))]
          have h1 : 1 - (s + 1 - (7 : ℝ) / 10) = (7 : ℝ) / 10 - s := by ring
          have h2 : s + 1 - (7 : ℝ) / 10 - 1 = s - (7 : ℝ) / 10 := by ring
          rw [h1, h2]
      _ ≤ K * s * (((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) / (s - (7 : ℝ) / 10)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith [Real.rpow_nonneg hQ_pos.le ((7 : ℝ) / 10 - s)]
      _ ≤ 4 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
          have hpow : ((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
            Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast Nat.le_succ U) (by linarith)
          have hcoef : s / (s - (7 : ℝ) / 10) ≤ 4 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h1 : K * s * (((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) / (s - (7 : ℝ) / 10)) =
              K * (s / (s - (7 : ℝ) / 10)) * ((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) := by ring
          rw [h1]
          calc K * (s / (s - (7 : ℝ) / 10)) * ((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s)
              ≤ K * 4 * (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hcoef hK) hpow
                  (Real.rpow_nonneg hU1_pos.le _) (by positivity)
            _ = 4 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by ring
  calc |(∑ k ∈ Icc 1 Q, a k) * (Q : ℝ) ^ (-s) -
        (∑ k ∈ Icc 1 U, a k) * ((U + 1 : ℕ) : ℝ) ^ (-s) +
        ∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))|
      ≤ |(∑ k ∈ Icc 1 Q, a k) * (Q : ℝ) ^ (-s) -
          (∑ k ∈ Icc 1 U, a k) * ((U + 1 : ℕ) : ℝ) ^ (-s)| +
        |∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))| := abs_add_le _ _
    _ ≤ |(∑ k ∈ Icc 1 Q, a k) * (Q : ℝ) ^ (-s)| +
        |(∑ k ∈ Icc 1 U, a k) * ((U + 1 : ℕ) : ℝ) ^ (-s)| +
        |∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, a k) * ((d : ℝ) ^ (-s) - ((d + 1 : ℕ) : ℝ) ^ (-s))| := by
        linarith [abs_sub ((∑ k ∈ Icc 1 Q, a k) * (Q : ℝ) ^ (-s))
          ((∑ k ∈ Icc 1 U, a k) * ((U + 1 : ℕ) : ℝ) ^ (-s))]
    _ ≤ K * (Q : ℝ) ^ ((7 : ℝ) / 10 - s) + K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) +
        4 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by linarith
    _ = K * ((Q : ℝ) ^ ((7 : ℝ) / 10 - s) + 5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) := by ring

/- Real Dirichlet L-functions and derivatives -/

private noncomputable def Lpartial (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, a n * (n : ℝ) ^ (-s)

private noncomputable def Lval (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  limUnder atTop (fun N => Lpartial a N s)

private noncomputable def LderivPartial (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, -(a n * Real.log (n : ℝ) * (n : ℝ) ^ (-s))

private noncomputable def Lderiv (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  limUnder atTop (fun N => LderivPartial a N s)

private lemma rpow_neg_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun N : ℕ => -s * Real.log ((N + 1 : ℕ) : ℝ)) atTop atBot :=
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h1)
  have h3 : Tendsto (fun N : ℕ => Real.exp (-s * Real.log ((N + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h2
  refine h3.congr fun N => ?_
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1; ring

private lemma log_mul_rpow_neg_antitone {s : ℝ} (hs : 0 < s) {a b : ℝ}
    (ha : 1 ≤ s * Real.log a) (ha_pos : 0 < a) (hab : a ≤ b) :
    Real.log b * b ^ (-s) ≤ Real.log a * a ^ (-s) := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t : ℝ => Real.log t * t ^ (-s))
        (x ^ (-s - 1) * (1 - s * Real.log x)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hd1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ => t ^ (-s)) (-s * x ^ (-s - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hval : x⁻¹ * x ^ (-s) + Real.log x * (-s * x ^ (-s - 1)) =
        x ^ (-s - 1) * (1 - s * Real.log x) := by
      have hpow : x⁻¹ * x ^ (-s) = x ^ (-s - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1; ring
      rw [hpow]; ring
    rw [← hval]
    exact hd1.mul hd2
  have hanti : AntitoneOn (fun t : ℝ => Real.log t * t ^ (-s)) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc a b := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx'.1
      have hlog : Real.log a ≤ Real.log x := Real.log_le_log ha_pos hx'.1
      have hnonpos : 1 - s * Real.log x ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx_pos.le _) hnonpos
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma Lpartial_sub_eq (a : ℕ → ℝ) (s : ℝ) {N Q : ℕ} (hNQ : N < Q) :
    Lpartial a Q s - Lpartial a N s = ∑ n ∈ Icc (N + 1) Q, a n * (n : ℝ) ^ (-s) := by
  unfold Lpartial
  have hunion : Icc 1 Q = Icc 1 N ∪ Icc (N + 1) Q := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) Q) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj]; ring

private lemma LderivPartial_sub_eq (a : ℕ → ℝ) (s : ℝ) {N Q : ℕ} (hNQ : N < Q) :
    LderivPartial a Q s - LderivPartial a N s =
      -(∑ n ∈ Icc (N + 1) Q, a n * (Real.log (n : ℝ) * (n : ℝ) ^ (-s))) := by
  unfold LderivPartial
  have hunion : Icc 1 Q = Icc 1 N ∪ Icc (N + 1) Q := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) Q) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma tendsto_Lval {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => Lpartial χ N s) atTop (nhds (Lval χ s)) := by
  have hcauchy : CauchySeq (fun N => Lpartial χ N s) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => M * ((N + 1 : ℕ) : ℝ) ^ (-s)) atTop (nhds 0) := by
      simpa using (rpow_neg_tendsto_zero hs).const_mul M
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [abs_sub_comm, Lpartial_sub_eq χ s hlt]
      have hb : |∑ k ∈ Icc (m + 1) n, χ k * (k : ℝ) ^ (-s)| ≤ M * ((m + 1 : ℕ) : ℝ) ^ (-s) :=
        abel_antitone_bound χ (fun k => (k : ℝ) ^ (-s)) (by omega) (by omega) hM
          (fun k _ => hχ (m + 1) k)
          (fun k _ => Real.rpow_nonneg (by positivity) _)
          (fun k hk => Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (by simp only [Finset.mem_Icc] at hk; omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k) (by linarith))
      have hε' := hN₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε'
      exact hb.trans_lt hε'
    · simpa using hε
    · rw [Lpartial_sub_eq χ s hgt]
      have hb : |∑ k ∈ Icc (n + 1) m, χ k * (k : ℝ) ^ (-s)| ≤ M * ((n + 1 : ℕ) : ℝ) ^ (-s) :=
        abel_antitone_bound χ (fun k => (k : ℝ) ^ (-s)) (by omega) (by omega) hM
          (fun k _ => hχ (n + 1) k)
          (fun k _ => Real.rpow_nonneg (by positivity) _)
          (fun k hk => Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (by simp only [Finset.mem_Icc] at hk; omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k) (by linarith))
      have hε' := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε'
      exact hb.trans_lt hε'
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hEq : Lval χ s = L := hL.limUnder_eq
  rw [hEq]; exact hL

private lemma abs_Lval_sub_partial_le {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    |Lval χ s - Lpartial χ N s| ≤ M * ((N + 1 : ℕ) : ℝ) ^ (-s) := by
  have hlim : Tendsto (fun Q => |Lpartial χ Q s - Lpartial χ N s|) atTop
      (nhds |Lval χ s - Lpartial χ N s|) :=
    ((tendsto_Lval hM hχ hs).sub_const _).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop N] with Q hQ
  rw [Lpartial_sub_eq χ s hQ]
  exact abel_antitone_bound χ (fun k => (k : ℝ) ^ (-s)) (by omega) (by omega) hM
    (fun k _ => hχ (N + 1) k)
    (fun k _ => Real.rpow_nonneg (by positivity) _)
    (fun k hk => Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (by simp only [Finset.mem_Icc] at hk; omega : 0 < k))
      (by exact_mod_cast Nat.le_succ k) (by linarith))

private lemma tendsto_Lderiv_and_uniform {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) :
    (∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 2,
      Tendsto (fun N => LderivPartial χ N s) atTop (nhds (Lderiv χ s))) ∧
    TendstoUniformlyOn (LderivPartial χ) (Lderiv χ) atTop (Set.Ioo ((1 : ℝ) / 2) 2) := by
  have hlog8 : (2 : ℝ) < Real.log (8 : ℝ) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]; push_cast
    linarith [Real.log_two_gt_d9]
  have hdiff_bound : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 2, ∀ N Q : ℕ, 7 ≤ N → N < Q →
      |LderivPartial χ Q s - LderivPartial χ N s| ≤
        M * Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) := by
    intro s hs N Q hN hNQ
    rw [LderivPartial_sub_eq χ s hNQ, abs_neg, mul_assoc]
    refine abel_antitone_bound χ (fun k => Real.log (k : ℝ) * (k : ℝ) ^ (-s)) (by omega) (by omega) hM
      (fun k _ => hχ (N + 1) k) ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
        (Real.rpow_nonneg (by positivity) _)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 8 ≤ k)
      have hlogk : (2 : ℝ) < Real.log (k : ℝ) :=
        hlog8.trans_le (Real.log_le_log (by norm_num) hk8)
      have hsl : 1 ≤ s * Real.log (k : ℝ) := by nlinarith [hs.1]
      exact log_mul_rpow_neg_antitone (by linarith [hs.1]) hsl
        (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
  have hbound_unif : Tendsto (fun N : ℕ => M * (4 * ((N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)))
      atTop (nhds 0) := by
    have h := (rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < (2 : ℝ) / 5)).const_mul (M * 4)
    simpa [mul_assoc, neg_div] using h
  have hstep_le : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 2, ∀ N : ℕ, 7 ≤ N →
      M * Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) ≤
        M * (4 * ((N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)) := by
    intro s hs N hN
    have hx : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
    have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 10) :=
      log_le_4_rpow (by linarith)
    have hpow : ((N + 1 : ℕ) : ℝ) ^ (-s) ≤ ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith [hs.1])
    calc M * Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s)
        ≤ M * (4 * ((N + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 10)) *
            ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hlog hM) hpow
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = M * (4 * ((N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add (by linarith)]; congr 3; ring
  have hpt : ∀ s ∈ Set.Ioo ((1 : ℝ) / 2) 2,
      Tendsto (fun N => LderivPartial χ N s) atTop (nhds (Lderiv χ s)) := by
    intro s hs
    have hcauchy : CauchySeq (fun N => LderivPartial χ N s) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbound_unif) ε hε
      refine ⟨max 7 N₀, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · rw [abs_sub_comm]
        have h1 := (hdiff_bound s hs m n (le_trans (le_max_left _ _) hm) hlt).trans
          (hstep_le s hs m (le_trans (le_max_left _ _) hm))
        have h2 := hN₀ m (le_trans (le_max_right _ _) hm)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        exact h1.trans_lt h2
      · simpa using hε
      · have h1 := (hdiff_bound s hs n m (le_trans (le_max_left _ _) hn) hgt).trans
          (hstep_le s hs n (le_trans (le_max_left _ _) hn))
        have h2 := hN₀ n (le_trans (le_max_right _ _) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        exact h1.trans_lt h2
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hEq : Lderiv χ s = L := hL.limUnder_eq
    rw [hEq]; exact hL
  refine ⟨hpt, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hbound_unif) (ε / 2) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop (max 7 N₀)] with N hN s hs
  rw [Real.dist_eq]
  have hlim : Tendsto (fun Q => |LderivPartial χ Q s - LderivPartial χ N s|) atTop
      (nhds |Lderiv χ s - LderivPartial χ N s|) :=
    ((hpt s hs).sub_const _).abs
  have hle : |Lderiv χ s - LderivPartial χ N s| ≤
      M * (4 * ((N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop N] with Q hQ
    exact (hdiff_bound s hs N Q (le_trans (le_max_left _ _) hN) hQ).trans
      (hstep_le s hs N (le_trans (le_max_left _ _) hN))
  have h2 := hN₀ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

private lemma hasDerivAt_Lval {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo ((1 : ℝ) / 2) 2) :
    HasDerivAt (Lval χ) (Lderiv χ s) s := by
  have hunif := (tendsto_Lderiv_and_uniform hM hχ).2
  refine hasDerivAt_of_tendstoUniformlyOn (f := Lpartial χ) isOpen_Ioo hunif ?_ ?_ hs
  · refine Filter.Eventually.of_forall fun N x _ => ?_
    unfold Lpartial LderivPartial
    have hterm : ∀ n ∈ Icc 1 N,
        HasDerivAt (fun t : ℝ => χ n * (n : ℝ) ^ (-t))
          (-(χ n * Real.log (n : ℝ) * (n : ℝ) ^ (-x))) x := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have heq : (fun t : ℝ => χ n * (n : ℝ) ^ (-t)) =
          (fun t : ℝ => χ n * Real.exp (-t * Real.log (n : ℝ))) := by
        ext t; rw [Real.rpow_def_of_pos hn_pos]; congr 2; ring
      rw [heq]
      have hd : HasDerivAt (fun t : ℝ => -t * Real.log (n : ℝ)) (-Real.log (n : ℝ)) x := by
        simpa using ((hasDerivAt_id x).neg).mul_const (Real.log (n : ℝ))
      have hd2 := (hd.exp).const_mul (χ n)
      have hval : χ n * (Real.exp (-x * Real.log (n : ℝ)) * -Real.log (n : ℝ)) =
          -(χ n * Real.log (n : ℝ) * (n : ℝ) ^ (-x)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        have : Real.log (n : ℝ) * -x = -x * Real.log (n : ℝ) := by ring
        rw [this]; ring
      rw [← hval]
      exact hd2
    exact HasDerivAt.fun_sum hterm
  · intro x hx
    exact tendsto_Lval hM hχ (by linarith [hx.1])

private lemma continuousOn_Lval {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) :
    ContinuousOn (Lval χ) (Set.Icc ((49 : ℝ) / 50) 1) := by
  intro s hs
  exact (hasDerivAt_Lval hM hχ ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt

private lemma abs_Lval_one_le {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) (hχ1 : ∀ n, |χ n| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    |Lval χ 1| ≤ (Real.log (N : ℝ) + 1) + M / ((N + 1 : ℕ) : ℝ) := by
  have htail := abs_Lval_sub_partial_le hM hχ (by norm_num : (0 : ℝ) < 1) N
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at htail
  have hpart : |Lpartial χ N 1| ≤ Real.log (N : ℝ) + 1 := by
    unfold Lpartial
    calc |∑ n ∈ Icc 1 N, χ n * (n : ℝ) ^ (-(1 : ℝ))|
        ≤ ∑ n ∈ Icc 1 N, |χ n * (n : ℝ) ^ (-(1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
          rw [abs_mul, Real.rpow_neg_one, abs_of_nonneg hinv_nn, one_div]
          calc |χ n| * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (hχ1 n) hinv_nn
            _ = (n : ℝ)⁻¹ := one_mul _
      _ ≤ Real.log (N : ℝ) + 1 := harmonic_le_log_add_one N hN
  calc |Lval χ 1| = |(Lval χ 1 - Lpartial χ N 1) + Lpartial χ N 1| := by ring_nf
    _ ≤ |Lval χ 1 - Lpartial χ N 1| + |Lpartial χ N 1| := abs_add_le _ _
    _ ≤ (Real.log (N : ℝ) + 1) + M / ((N + 1 : ℕ) : ℝ) := by linarith

private lemma abs_Lderiv_le {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) (hχ1 : ∀ n, |χ n| ≤ 1)
    {s : ℝ} (hs1 : (49 : ℝ) / 50 ≤ s) (hs2 : s ≤ 1) {N : ℕ} (hN : 4 ≤ N) :
    |Lderiv χ s| ≤
      (N : ℝ) ^ (1 - s) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 1) +
      M * Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) := by
  have hlog4 : (50 : ℝ) / 49 < Real.log (4 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; push_cast
    linarith [Real.log_two_gt_d9]
  have htail : |Lderiv χ s - LderivPartial χ N s| ≤
      M * Real.log ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s) := by
    have hlim : Tendsto (fun Q => |LderivPartial χ Q s - LderivPartial χ N s|) atTop
        (nhds |Lderiv χ s - LderivPartial χ N s|) :=
      (((tendsto_Lderiv_and_uniform hM hχ).1 s ⟨by linarith, by linarith⟩).sub_const _).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop N] with Q hQ
    rw [LderivPartial_sub_eq χ s hQ, abs_neg, mul_assoc]
    refine abel_antitone_bound χ (fun k => Real.log (k : ℝ) * (k : ℝ) ^ (-s)) (by omega) (by omega) hM
      (fun k _ => hχ (N + 1) k) ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
        (Real.rpow_nonneg (by positivity) _)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      have hlogk : (50 : ℝ) / 49 < Real.log (k : ℝ) :=
        hlog4.trans_le (Real.log_le_log (by norm_num) hk4)
      have hsl : 1 ≤ s * Real.log (k : ℝ) := by nlinarith
      exact log_mul_rpow_neg_antitone (by linarith) hsl
        (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
  have hpart : |LderivPartial χ N s| ≤
      (N : ℝ) ^ (1 - s) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    unfold LderivPartial
    calc |∑ n ∈ Icc 1 N, -(χ n * Real.log (n : ℝ) * (n : ℝ) ^ (-s))|
        ≤ ∑ n ∈ Icc 1 N, |-(χ n * Real.log (n : ℝ) * (n : ℝ) ^ (-s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 N, Real.log (N : ℝ) * (n : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          rw [abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn.1)),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2)
          have h1 : |χ n| * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by
            calc |χ n| * Real.log (n : ℝ) ≤ 1 * Real.log (n : ℝ) :=
                  mul_le_mul_of_nonneg_right (hχ1 n) (Real.log_nonneg (by exact_mod_cast hn.1))
              _ = Real.log (n : ℝ) := one_mul _
              _ ≤ Real.log (N : ℝ) := hlog
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
      _ = Real.log (N : ℝ) * ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-s) := by rw [← Finset.mul_sum]
      _ ≤ Real.log (N : ℝ) * ((N : ℝ) ^ (1 - s) * (Real.log (N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_le hs2 (by omega))
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
      _ = (N : ℝ) ^ (1 - s) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 1) := by ring
  calc |Lderiv χ s| = |(Lderiv χ s - LderivPartial χ N s) + LderivPartial χ N s| := by ring_nf
    _ ≤ |Lderiv χ s - LderivPartial χ N s| + |LderivPartial χ N s| := abs_add_le _ _
    _ ≤ _ := by linarith

/- Hyperbola limit for L(1, χ) -/

private lemma tendsto_div_sq_sum_dconv_one {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) (hχ1 : ∀ n, |χ n| ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 (N ^ 2), dconv (fun _ => 1) χ n) / ((N ^ 2 : ℕ) : ℝ))
      atTop (nhds (Lval χ 1)) := by
  have hlim1 : Tendsto (fun N : ℕ => Lpartial χ N 1) atTop (nhds (Lval χ 1)) :=
    tendsto_Lval hM hχ (by norm_num)
  have hdiff_zero : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 (N ^ 2), dconv (fun _ => 1) χ n) / ((N ^ 2 : ℕ) : ℝ) - Lpartial χ N 1)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => (1 + M) / (N : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      rw [Real.norm_eq_abs]
      have hN2 : N ≤ N ^ 2 := by nlinarith
      have hhyp := dirichlet_hyperbola (fun _ => 1) χ (fun _ => 1) hN hN2 (fun _ _ _ _ => by ring)
      simp only [mul_one, one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hhyp
      have hNdiv : N ^ 2 / N = N := by rw [sq, Nat.mul_div_cancel _ (by omega)]
      rw [hNdiv] at hhyp
      have hN2_pos : (0 : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by positivity
      have h1 : (∑ d ∈ Icc 1 N, χ d * (((N ^ 2 / d + 1 - 1 : ℕ) : ℝ))) / ((N ^ 2 : ℕ) : ℝ) -
          Lpartial χ N 1 =
          (∑ d ∈ Icc 1 N, χ d * (((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ))) /
            ((N ^ 2 : ℕ) : ℝ) := by
        unfold Lpartial
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        simp only [Finset.mem_Icc] at hd
        rw [Nat.add_sub_cancel, Real.rpow_neg_one]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp [hN2_pos.ne', hd_ne]
      have hrew : (∑ n ∈ Icc 1 (N ^ 2), dconv (fun _ => 1) χ n) / ((N ^ 2 : ℕ) : ℝ) -
          Lpartial χ N 1 =
          (∑ d ∈ Icc 1 N, χ d * (((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ))) /
            ((N ^ 2 : ℕ) : ℝ) +
          (∑ k ∈ Icc 1 N, ∑ d ∈ Icc (N + 1) (N ^ 2 / k), χ d) / ((N ^ 2 : ℕ) : ℝ) := by
        rw [hhyp, add_div, add_sub_right_comm, h1]
      rw [hrew]
      have hb1 : |(∑ d ∈ Icc 1 N, χ d * (((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ))) /
          ((N ^ 2 : ℕ) : ℝ)| ≤ (N : ℝ) / ((N ^ 2 : ℕ) : ℝ) := by
        rw [abs_div, abs_of_pos hN2_pos]
        refine div_le_div_of_nonneg_right ?_ hN2_pos.le
        calc |∑ d ∈ Icc 1 N, χ d * (((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ))|
            ≤ ∑ d ∈ Icc 1 N, |χ d * (((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              simp only [Finset.mem_Icc] at hd
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              have hdiv_le : ((N ^ 2 / d : ℕ) : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) / (d : ℝ) := by
                rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self (N ^ 2) d
              have hdiv_ge : ((N ^ 2 : ℕ) : ℝ) / (d : ℝ) - 1 < ((N ^ 2 / d : ℕ) : ℝ) := by
                rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
                have hlt : N ^ 2 < (N ^ 2 / d + 1) * d := by
                  have hmod := Nat.div_add_mod (N ^ 2) d
                  have hltm := Nat.mod_lt (N ^ 2) (by omega : 0 < d)
                  nlinarith
                exact_mod_cast hlt
              have habs : |((N ^ 2 / d : ℕ) : ℝ) - ((N ^ 2 : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              rw [abs_mul]
              exact (mul_le_mul (hχ1 d) habs (abs_nonneg _) zero_le_one).trans (by norm_num)
          _ = (N : ℝ) := by simp
      have hb2 : |(∑ k ∈ Icc 1 N, ∑ d ∈ Icc (N + 1) (N ^ 2 / k), χ d) / ((N ^ 2 : ℕ) : ℝ)| ≤
          ((N : ℝ) * M) / ((N ^ 2 : ℕ) : ℝ) := by
        rw [abs_div, abs_of_pos hN2_pos]
        refine div_le_div_of_nonneg_right ?_ hN2_pos.le
        calc |∑ k ∈ Icc 1 N, ∑ d ∈ Icc (N + 1) (N ^ 2 / k), χ d|
            ≤ ∑ k ∈ Icc 1 N, |∑ d ∈ Icc (N + 1) (N ^ 2 / k), χ d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Icc 1 N, M := Finset.sum_le_sum fun k _ => hχ (N + 1) (N ^ 2 / k)
          _ = (N : ℝ) * M := by simp
      have hsimp : (N : ℝ) / ((N ^ 2 : ℕ) : ℝ) + ((N : ℝ) * M) / ((N ^ 2 : ℕ) : ℝ) =
          (1 + M) / (N : ℝ) := by
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        push_cast; field_simp [hN_ne]
      exact (abs_add_le _ _).trans (by linarith)
    · have h1 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [div_eq_mul_inv] using h1.const_mul (1 + M)
  have hsum := hdiff_zero.add hlim1
  simpa using hsum

private lemma Lval_one_nonneg {χ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M) (hχ1 : ∀ n, |χ n| ≤ 1)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ dconv (fun _ => 1) χ n) :
    0 ≤ Lval χ 1 := by
  refine ge_of_tendsto (tendsto_div_sq_sum_dconv_one hM hχ hχ1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun n hn => hnn n (Finset.mem_Icc.mp hn).1

private noncomputable def emTerm (s : ℝ) (k : ℕ) : ℝ :=
  ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s))

private noncomputable def gammaVal (s : ℝ) : ℝ :=
  1 - ∑' k : ℕ, emTerm s k

private noncomputable def zetaVal (s : ℝ) : ℝ :=
  gammaVal s - 1 / (1 - s)

private lemma emTerm_bounds {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 ≤ emTerm s k ∧ emTerm s k ≤ ((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s) := by
  unfold emTerm
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s))
      MeasureTheory.volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    intro t ht
    exact ((Real.continuousAt_rpow_const t (-s)
      (Or.inl (lt_of_lt_of_le hpos ht.1).ne')).sub continuousAt_const).continuousWithinAt
  have hlen : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  constructor
  · have h0 : ∫ _t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (0 : ℝ) ≤
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht => ?_
      exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos ht.1) ht.2 (by linarith))
    simpa using h0
  · have h1 : ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) ≤
        ∫ _t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
          (((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) := by
      refine intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun t ht => ?_
      exact sub_le_sub_right (Real.rpow_le_rpow_of_nonpos hpos ht.1 (by linarith)) _
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at h1
    exact h1

private lemma emTerm_summable {s : ℝ} (hs : 0 < s) : Summable (emTerm s) := by
  refine summable_of_sum_range_le (c := 1) (fun k => (emTerm_bounds hs k).1) fun n => ?_
  have htele : ∀ m : ℕ,
      ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) =
        1 - ((m + 1 : ℕ) : ℝ) ^ (-s) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ k ∈ range n, emTerm s k
      ≤ ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) :=
        Finset.sum_le_sum fun k _ => (emTerm_bounds hs k).2
    _ = 1 - ((n + 1 : ℕ) : ℝ) ^ (-s) := htele n
    _ ≤ 1 := by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (-s)]

private lemma gammaVal_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ gammaVal s ∧ gammaVal s ≤ 1 := by
  unfold gammaVal
  have hsum := emTerm_summable hs
  have hnn : 0 ≤ ∑' k : ℕ, emTerm s k := tsum_nonneg fun k => (emTerm_bounds hs k).1
  have hle1 : ∑' k : ℕ, emTerm s k ≤ 1 := by
    refine le_of_tendsto hsum.hasSum.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have htele : ∀ m : ℕ,
        ∑ k ∈ range m, (((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) =
          1 - ((m + 1 : ℕ) : ℝ) ^ (-s) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ range n, emTerm s k
        ≤ ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ) ^ (-s) - ((k + 2 : ℕ) : ℝ) ^ (-s)) :=
          Finset.sum_le_sum fun k _ => (emTerm_bounds hs k).2
      _ = 1 - ((n + 1 : ℕ) : ℝ) ^ (-s) := htele n
      _ ≤ 1 := by linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (-s)]
  constructor <;> linarith

private lemma zetaVal_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    zetaVal s < 0 ∧ |zetaVal s| ≤ 1 / (1 - s) := by
  unfold zetaVal
  obtain ⟨h0, h1⟩ := gammaVal_bounds hs0
  have hgt : 1 < 1 / (1 - s) := by rw [lt_div_iff₀ (by linarith)]; linarith
  refine ⟨by linarith, ?_⟩
  rw [abs_of_neg (by linarith)]; linarith

private lemma sum_rpow_euler_maclaurin {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Y : ℝ} (hY : 1 ≤ Y) :
    |∑ k ∈ Icc 1 (Nat.floor Y), (k : ℝ) ^ (-s) -
      (((Y ^ (1 - s) - 1) / (1 - s)) + gammaVal s)| ≤ 2 * Y ^ (-s) := by
  set N : ℕ := Nat.floor Y
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_cast)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYN1 : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hident : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Icc 1 m, (k : ℝ) ^ (-s) - ((m : ℝ) ^ (1 - s) - 1) / (1 - s) =
        1 - ∑ k ∈ range (m - 1), emTerm s k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih =>
      have hr1 : r + 1 - 1 = r := by omega
      rw [hr1]
      have hIcc : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hrange : range r = insert (r - 1) (range (r - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hem : emTerm s (r - 1) =
          (((r + 1 : ℕ) : ℝ) ^ (1 - s) - (r : ℝ) ^ (1 - s)) / (1 - s) -
          ((r + 1 : ℕ) : ℝ) ^ (-s) := by
        unfold emTerm
        have h1 : r - 1 + 1 = r := by omega
        have h2 : r - 1 + 2 = r + 1 := by omega
        rw [h1, h2]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
        have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-s))
            MeasureTheory.volume (r : ℝ) ((r + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hle]
          intro t ht
          exact (Real.continuousAt_rpow_const t (-s)
            (Or.inl (lt_of_lt_of_le hr_pos ht.1).ne')).continuousWithinAt
        rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
          integral_rpow_neg_eq (by linarith) hr_pos hle,
          intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul]
        have hneg : ((r : ℝ) ^ (1 - s) - ((r + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
            (((r + 1 : ℕ) : ℝ) ^ (1 - s) - (r : ℝ) ^ (1 - s)) / (1 - s) := by
          field_simp [show s - 1 ≠ 0 by linarith, show 1 - s ≠ 0 by linarith]; ring
        rw [hneg]
      rw [hem]
      have hdiv : (((r + 1 : ℕ) : ℝ) ^ (1 - s) - 1) / (1 - s) =
          (((r + 1 : ℕ) : ℝ) ^ (1 - s) - (r : ℝ) ^ (1 - s)) / (1 - s) +
          ((r : ℝ) ^ (1 - s) - 1) / (1 - s) := by ring
      linarith
  have hsum := emTerm_summable hs0
  have htsum_split : ∑' k : ℕ, emTerm s k =
      ∑ k ∈ range (N - 1), emTerm s k + ∑' k : ℕ, emTerm s (k + (N - 1)) :=
    (hsum.sum_add_tsum_nat_add (N - 1)).symm
  have htail_nn : 0 ≤ ∑' k : ℕ, emTerm s (k + (N - 1)) :=
    tsum_nonneg fun k => (emTerm_bounds hs0 _).1
  have htail_le : ∑' k : ℕ, emTerm s (k + (N - 1)) ≤ (N : ℝ) ^ (-s) := by
    have hsum_shift : Summable (fun k => emTerm s (k + (N - 1))) :=
      (summable_nat_add_iff (N - 1)).mpr hsum
    refine le_of_tendsto hsum_shift.hasSum.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have htele : ∀ m : ℕ,
        ∑ k ∈ range m,
          (((k + (N - 1) + 1 : ℕ) : ℝ) ^ (-s) - ((k + (N - 1) + 2 : ℕ) : ℝ) ^ (-s)) =
        (N : ℝ) ^ (-s) - ((m + N : ℕ) : ℝ) ^ (-s) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : r + (N - 1) + 1 = r + N := by omega
        have h2 : r + (N - 1) + 2 = r + 1 + N := by omega
        rw [h1, h2]; ring
    calc ∑ k ∈ range n, emTerm s (k + (N - 1))
        ≤ ∑ k ∈ range n,
            (((k + (N - 1) + 1 : ℕ) : ℝ) ^ (-s) - ((k + (N - 1) + 2 : ℕ) : ℝ) ^ (-s)) :=
          Finset.sum_le_sum fun k _ => (emTerm_bounds hs0 _).2
      _ = (N : ℝ) ^ (-s) - ((n + N : ℕ) : ℝ) ^ (-s) := htele n
      _ ≤ (N : ℝ) ^ (-s) := by
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((n + N : ℕ) : ℝ)) (-s)]
  have hint_eq : (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) = ∫ t in (N : ℝ)..Y, t ^ (-s) := by
    rw [integral_rpow_neg_eq (by linarith) hN_pos hNY]
    field_simp [show s - 1 ≠ 0 by linarith, show 1 - s ≠ 0 by linarith]; ring
  have hint_nn : 0 ≤ ∫ t in (N : ℝ)..Y, t ^ (-s) := by
    refine intervalIntegral.integral_nonneg hNY fun t ht => ?_
    exact Real.rpow_nonneg (le_trans hN_pos.le ht.1) _
  have hint_le : ∫ t in (N : ℝ)..Y, t ^ (-s) ≤ (N : ℝ) ^ (-s) := by
    have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-s)) MeasureTheory.volume (N : ℝ) Y := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hNY]
      intro t ht
      exact (Real.continuousAt_rpow_const t (-s)
        (Or.inl (lt_of_lt_of_le hN_pos ht.1).ne')).continuousWithinAt
    have h1 : ∫ t in (N : ℝ)..Y, t ^ (-s) ≤ ∫ _t in (N : ℝ)..Y, (N : ℝ) ^ (-s) :=
      intervalIntegral.integral_mono_on hNY hint1 intervalIntegrable_const fun t ht =>
        Real.rpow_le_rpow_of_nonpos hN_pos ht.1 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc ∫ t in (N : ℝ)..Y, t ^ (-s) ≤ (Y - (N : ℝ)) * (N : ℝ) ^ (-s) := h1
      _ ≤ 1 * (N : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-s) := one_mul _
  have hdiff : ∑ k ∈ Icc 1 N, (k : ℝ) ^ (-s) - (((Y ^ (1 - s) - 1) / (1 - s)) + gammaVal s) =
      (∑' k : ℕ, emTerm s (k + (N - 1))) - ∫ t in (N : ℝ)..Y, t ^ (-s) := by
    have hi := hident N hN1
    unfold gammaVal
    rw [htsum_split, ← hint_eq]
    have hsub : (Y ^ (1 - s) - 1) / (1 - s) - ((N : ℝ) ^ (1 - s) - 1) / (1 - s) =
        (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) := by ring
    linarith
  rw [hdiff]
  have habs_N : |(∑' k : ℕ, emTerm s (k + (N - 1))) - ∫ t in (N : ℝ)..Y, t ^ (-s)| ≤
      (N : ℝ) ^ (-s) := by
    rw [abs_le]; constructor <;> linarith
  have hN_Y : (N : ℝ) ^ (-s) ≤ 2 * Y ^ (-s) := by
    have hY2 : Y ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    calc (N : ℝ) ^ (-s) = (2 : ℝ) ^ s * (2 * (N : ℝ)) ^ (-s) := by
          rw [Real.mul_rpow (by norm_num) hN_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          simp
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * Y ^ (-s) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le)
            (Real.rpow_le_rpow_of_nonpos (by linarith) hY2 (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = 2 * Y ^ (-s) := by rw [Real.rpow_one]
  exact habs_N.trans hN_Y

/- Section 4b: Two-character contradiction and final theorem -/

private lemma rpow_neg_le_two_pow {x a : ℝ} {e : ℕ} {k : ℤ}
    (hx : (2 : ℝ) ^ e ≤ x) (ha : a ≤ 0) (hk : (e : ℝ) * a ≤ (k : ℝ)) :
    x ^ a ≤ (2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  calc x ^ a ≤ ((2 : ℝ) ^ e) ^ a := Real.rpow_le_rpow_of_nonpos h2pos hx ha
    _ = (2 : ℝ) ^ ((e : ℝ) * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ = (2 : ℝ) ^ k := Real.rpow_intCast 2 k


private lemma partial_sum_dconv2_le {χ₂ χ₃ : ℕ → ℝ} {M₂ M₃ : ℝ}
    (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃)
    (hχ₂ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₂ n| ≤ M₂)
    (hχ₃ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₃ n| ≤ M₃)
    (hχ₂1 : ∀ n, |χ₂ n| ≤ 1) (hχ₃1 : ∀ n, |χ₃ n| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, dconv χ₂ χ₃ n| ≤ 3 * Real.sqrt ((N : ℝ) * M₂ * M₃) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set t : ℝ := Real.sqrt ((N : ℝ) * M₃ / M₂)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  by_cases ht1 : t < 1
  · have hNM : (N : ℝ) * M₃ < M₂ := by
      have hsq : t ^ 2 < 1 := by nlinarith
      rw [Real.sq_sqrt (by positivity)] at hsq
      rwa [div_lt_one (by linarith)] at hsq
    have hcomm : ∑ n ∈ Icc 1 N, dconv χ₂ χ₃ n =
        ∑ k ∈ Icc 1 N, χ₂ k * ∑ d ∈ Icc 1 (N / k), χ₃ d := by
      have hc : ∀ n, dconv χ₂ χ₃ n = dconv χ₃ χ₂ n := fun n => dconv_comm _ _ n
      simp_rw [hc]
      have h := dirichlet_hyperbola χ₃ χ₂ (fun _ => 1) hN le_rfl (fun _ _ _ _ => by ring)
      simp only [mul_one] at h
      rw [h]
      have h2 : ∑ d ∈ Icc 1 (N / N), χ₃ d * ∑ k ∈ Icc (N + 1) (N / d), χ₂ k = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hemp : Icc (N + 1) (N / d) = ∅ := Finset.Icc_eq_empty (by have := Nat.div_le_self N d; omega)
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [h2, add_zero]
    rw [hcomm]
    calc |∑ k ∈ Icc 1 N, χ₂ k * ∑ d ∈ Icc 1 (N / k), χ₃ d|
        ≤ ∑ k ∈ Icc 1 N, |χ₂ k * ∑ d ∈ Icc 1 (N / k), χ₃ d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 N, M₃ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact (mul_le_mul (hχ₂1 k) (hχ₃ 1 (N / k)) (abs_nonneg _) zero_le_one).trans (by linarith)
      _ = (N : ℝ) * M₃ := by simp
      _ ≤ Real.sqrt ((N : ℝ) * M₂ * M₃) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          calc ((N : ℝ) * M₃) ^ 2 = ((N : ℝ) * M₃) * ((N : ℝ) * M₃) := sq _
            _ ≤ M₂ * ((N : ℝ) * M₃) := mul_le_mul_of_nonneg_right hNM.le (by positivity)
            _ = (N : ℝ) * M₂ * M₃ := by ring
      _ ≤ 3 * Real.sqrt ((N : ℝ) * M₂ * M₃) := by linarith [Real.sqrt_nonneg ((N : ℝ) * M₂ * M₃)]
  · push Not at ht1
    by_cases htN : (N : ℝ) < t
    · have hNM : (N : ℝ) * M₂ < M₃ := by
        have hsq : (N : ℝ) ^ 2 < t ^ 2 := by nlinarith
        rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by linarith)] at hsq
        nlinarith
      have h := dirichlet_hyperbola χ₂ χ₃ (fun _ => 1) hN le_rfl (fun _ _ _ _ => by ring)
      simp only [mul_one] at h
      have h2 : ∑ k ∈ Icc 1 (N / N), χ₂ k * ∑ d ∈ Icc (N + 1) (N / k), χ₃ d = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hemp : Icc (N + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by have := Nat.div_le_self N k; omega)
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [h, h2, add_zero]
      calc |∑ d ∈ Icc 1 N, χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k|
          ≤ ∑ d ∈ Icc 1 N, |χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Icc 1 N, M₂ := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul]
            exact (mul_le_mul (hχ₃1 d) (hχ₂ 1 (N / d)) (abs_nonneg _) zero_le_one).trans (by linarith)
        _ = (N : ℝ) * M₂ := by simp
        _ ≤ Real.sqrt ((N : ℝ) * M₂ * M₃) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            calc ((N : ℝ) * M₂) ^ 2 = ((N : ℝ) * M₂) * ((N : ℝ) * M₂) := sq _
              _ ≤ ((N : ℝ) * M₂) * M₃ := mul_le_mul_of_nonneg_left hNM.le (by positivity)
              _ = (N : ℝ) * M₂ * M₃ := by ring
        _ ≤ 3 * Real.sqrt ((N : ℝ) * M₂ * M₃) := by linarith [Real.sqrt_nonneg ((N : ℝ) * M₂ * M₃)]
    · push Not at htN
      set U : ℕ := Nat.floor t
      have hU1 : 1 ≤ U := Nat.le_floor (by norm_cast)
      have hUN : U ≤ N := Nat.floor_le_of_le htN
      have hUt : (U : ℝ) ≤ t := Nat.floor_le ht_pos.le
      have ht2U : t ≤ 2 * (U : ℝ) := by
        have hlt : t < (U : ℝ) + 1 := Nat.lt_floor_add_one t
        have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
        linarith
      have h := dirichlet_hyperbola χ₂ χ₃ (fun _ => 1) hU1 hUN (fun _ _ _ _ => by ring)
      simp only [mul_one] at h
      rw [h]
      have hb1 : |∑ d ∈ Icc 1 U, χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k| ≤ (U : ℝ) * M₂ := by
        calc |∑ d ∈ Icc 1 U, χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k|
            ≤ ∑ d ∈ Icc 1 U, |χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 U, M₂ := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [abs_mul]
              exact (mul_le_mul (hχ₃1 d) (hχ₂ 1 (N / d)) (abs_nonneg _) zero_le_one).trans (by linarith)
          _ = (U : ℝ) * M₂ := by simp
      have hb2 : |∑ k ∈ Icc 1 (N / U), χ₂ k * ∑ d ∈ Icc (U + 1) (N / k), χ₃ d| ≤
          ((N / U : ℕ) : ℝ) * M₃ := by
        calc |∑ k ∈ Icc 1 (N / U), χ₂ k * ∑ d ∈ Icc (U + 1) (N / k), χ₃ d|
            ≤ ∑ k ∈ Icc 1 (N / U), |χ₂ k * ∑ d ∈ Icc (U + 1) (N / k), χ₃ d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Icc 1 (N / U), M₃ := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact (mul_le_mul (hχ₂1 k) (hχ₃ (U + 1) (N / k)) (abs_nonneg _) zero_le_one).trans (by linarith)
          _ = ((N / U : ℕ) : ℝ) * M₃ := by simp
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hNU_le : ((N / U : ℕ) : ℝ) ≤ 2 * (N : ℝ) / t := by
        calc ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
              rw [le_div_iff₀ hU_pos]; exact_mod_cast Nat.div_mul_le_self N U
          _ ≤ 2 * (N : ℝ) / t := by
              rw [div_le_div_iff₀ hU_pos ht_pos]; nlinarith
      have htM2 : t * M₂ = Real.sqrt ((N : ℝ) * M₂ * M₃) := by
        have hsq : (t * M₂) ^ 2 = (N : ℝ) * M₂ * M₃ := by
          dsimp [t]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [show M₂ ≠ 0 by linarith]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ t * M₂), hsq]
      have hNM3t : (N : ℝ) / t * M₃ = Real.sqrt ((N : ℝ) * M₂ * M₃) := by
        rw [div_mul_eq_mul_div, div_eq_iff ht_pos.ne']
        dsimp [t]
        rw [← Real.sqrt_mul (by positivity)]
        have : (N : ℝ) * M₂ * M₃ * ((N : ℝ) * M₃ / M₂) = ((N : ℝ) * M₃) ^ 2 := by
          field_simp [show M₂ ≠ 0 by linarith]
        rw [this, Real.sqrt_sq (by positivity)]
      calc |(∑ d ∈ Icc 1 U, χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k) +
            ∑ k ∈ Icc 1 (N / U), χ₂ k * ∑ d ∈ Icc (U + 1) (N / k), χ₃ d|
          ≤ |∑ d ∈ Icc 1 U, χ₃ d * ∑ k ∈ Icc 1 (N / d), χ₂ k| +
            |∑ k ∈ Icc 1 (N / U), χ₂ k * ∑ d ∈ Icc (U + 1) (N / k), χ₃ d| := abs_add_le _ _
        _ ≤ (U : ℝ) * M₂ + ((N / U : ℕ) : ℝ) * M₃ := by linarith
        _ ≤ t * M₂ + (2 * (N : ℝ) / t) * M₃ := by
            have h1 : (U : ℝ) * M₂ ≤ t * M₂ := mul_le_mul_of_nonneg_right hUt (by linarith)
            have h2 : ((N / U : ℕ) : ℝ) * M₃ ≤ (2 * (N : ℝ) / t) * M₃ :=
              mul_le_mul_of_nonneg_right hNU_le (by linarith)
            linarith
        _ = t * M₂ + 2 * ((N : ℝ) / t * M₃) := by ring
        _ = 3 * Real.sqrt ((N : ℝ) * M₂ * M₃) := by rw [htM2, hNM3t]; ring

private lemma partial_sum_dconv3_le {χ₁ χ₂ χ₃ : ℕ → ℝ} {M₁ M₂ M₃ : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃)
    (hχ₁ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₁ n| ≤ M₁)
    (hχ₂ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₂ n| ≤ M₂)
    (hχ₃ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₃ n| ≤ M₃)
    (hχ₁1 : ∀ n, |χ₁ n| ≤ 1) (hχ₂1 : ∀ n, |χ₂ n| ≤ 1) (hχ₃1 : ∀ n, |χ₃ n| ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, dconv χ₁ (dconv χ₂ χ₃) n| ≤
      38 * (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((7 : ℝ) / 10) := by
  set h := dconv χ₂ χ₃
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set A : ℝ := M₁ * (Real.log (N : ℝ) + 1)
  set B : ℝ := Real.sqrt (M₂ * M₃) * (N : ℝ)
  have hA_ge1 : 1 ≤ A := by
    have : 1 ≤ Real.log (N : ℝ) + 1 := by linarith [Real.log_nonneg hN_ge1]
    dsimp [A]; nlinarith
  have hB_ge1 : 1 ≤ B := by
    have : 1 ≤ Real.sqrt (M₂ * M₃) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
    dsimp [B]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hH_bound : ∀ n : ℕ, 1 ≤ n → |∑ d ∈ Icc 1 n, h d| ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (n : ℝ) := by
    intro n hn
    have hb := partial_sum_dconv2_le hM₂ hM₃ hχ₂ hχ₃ hχ₂1 hχ₃1 hn
    refine hb.trans_eq ?_
    have : (n : ℝ) * M₂ * M₃ = (M₂ * M₃) * (n : ℝ) := by ring
    rw [this, Real.sqrt_mul (by positivity)]; ring
  have hsum_h_abs : ∀ U : ℕ, 1 ≤ U → U ≤ N → ∑ d ∈ Icc 1 U, |h d| ≤ (U : ℝ) * (Real.log (N : ℝ) + 1) := by
    intro U hU1 hUN
    calc ∑ d ∈ Icc 1 U, |h d|
        ≤ ∑ d ∈ Icc 1 U, dconv (fun _ => 1) (fun _ => 1) d :=
          Finset.sum_le_sum fun d hd => abs_dconv_le (fun n _ => hχ₂1 n) (fun n _ => hχ₃1 n)
            (Finset.mem_Icc.mp hd).1
      _ ≤ (U : ℝ) * (Real.log (U : ℝ) + 1) := sum_tau_le hU1
      _ ≤ (U : ℝ) * (Real.log (N : ℝ) + 1) := by
          have hlog : Real.log (U : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast hUN)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hAB_bound : |∑ n ∈ Icc 1 N, dconv χ₁ h n| ≤ 19 * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
    set t : ℝ := (B / A) ^ ((2 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
    have ht_mul : A * t = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
      dsimp [t]
      rw [Real.div_rpow hB_pos.le hA_pos.le, div_eq_mul_inv, ← Real.rpow_neg hA_pos.le, ← neg_div]
      calc A * (B ^ ((2 : ℝ) / 3) * A ^ (-(2 : ℝ) / 3))
          = (A ^ (1 : ℝ) * A ^ (-(2 : ℝ) / 3)) * B ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]; ring
        _ = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hA_pos]; congr 2; norm_num
    have hB_div_sqrt_t : B / Real.sqrt t = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [t]
      rw [← Real.rpow_mul (div_pos hB_pos hA_pos).le]
      have hexp : (2 : ℝ) / 3 * ((1 : ℝ) / 2) = (1 : ℝ) / 3 := by norm_num
      rw [hexp, Real.div_rpow hB_pos.le hA_pos.le, div_div_eq_mul_div,
        div_eq_mul_inv, ← Real.rpow_neg hB_pos.le, ← neg_div]
      calc B * A ^ ((1 : ℝ) / 3) * B ^ (-(1 : ℝ) / 3)
          = A ^ ((1 : ℝ) / 3) * (B ^ (1 : ℝ) * B ^ (-(1 : ℝ) / 3)) := by rw [Real.rpow_one]; ring
        _ = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hB_pos]; congr 2; norm_num
    by_cases ht1 : t < 1
    · have hBA : B < A := by
        by_contra hle; push Not at hle
        have : 1 ≤ t := Real.one_le_rpow ((one_le_div hA_pos).mpr hle) (by norm_num)
        linarith
      have hcomm : ∑ n ∈ Icc 1 N, dconv χ₁ h n =
          ∑ k ∈ Icc 1 N, χ₁ k * ∑ d ∈ Icc 1 (N / k), h d := by
        have hc : ∀ n, dconv χ₁ h n = dconv h χ₁ n := fun n => dconv_comm _ _ n
        simp_rw [hc]
        have hhyp := dirichlet_hyperbola h χ₁ (fun _ => 1) hN le_rfl (fun _ _ _ _ => by ring)
        simp only [mul_one] at hhyp
        rw [hhyp]
        have h2 : ∑ d ∈ Icc 1 (N / N), h d * ∑ k ∈ Icc (N + 1) (N / d), χ₁ k = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          have hemp : Icc (N + 1) (N / d) = ∅ := Finset.Icc_eq_empty (by have := Nat.div_le_self N d; omega)
          rw [hemp, Finset.sum_empty, mul_zero]
        rw [h2, add_zero]
      rw [hcomm]
      calc |∑ k ∈ Icc 1 N, χ₁ k * ∑ d ∈ Icc 1 (N / k), h d|
          ≤ ∑ k ∈ Icc 1 N, |χ₁ k * ∑ d ∈ Icc 1 (N / k), h d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Icc 1 N, 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            have hk_pos : 1 ≤ N / k := Nat.div_pos hk.2 hk.1
            rw [abs_mul]
            calc |χ₁ k| * |∑ d ∈ Icc 1 (N / k), h d|
                ≤ 1 * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt ((N / k : ℕ) : ℝ)) :=
                  mul_le_mul (hχ₁1 k) (hH_bound (N / k) hk_pos) (abs_nonneg _) zero_le_one
              _ ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt ((N : ℝ) / (k : ℝ)) := by
                  rw [one_mul]
                  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
                  rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < k))]
                  exact_mod_cast Nat.div_mul_le_self N k
              _ = 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
                  rw [Real.sqrt_div hN_pos.le]; ring
        _ = 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ∑ k ∈ Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (by positivity)
        _ = 6 * B := by
            dsimp [B]
            calc 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ))
                = 6 * Real.sqrt (M₂ * M₃) * (Real.sqrt (N : ℝ) ^ 2) := by ring
              _ = 6 * (Real.sqrt (M₂ * M₃) * (N : ℝ)) := by rw [Real.sq_sqrt hN_pos.le]; ring
        _ ≤ 6 * (A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)) := by
            have hB_le : B ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
              calc B = B ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
                    rw [← Real.rpow_add hB_pos]; norm_num
                _ ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB_pos.le hBA.le (by norm_num))
                      (Real.rpow_nonneg hB_pos.le _)
            linarith
        _ ≤ 19 * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
            have : 0 ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by positivity
            linarith
    · push Not at ht1
      by_cases htN : (N : ℝ) < t
      · have hAN_le : A * (N : ℝ) ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
          rw [← ht_mul]
          exact mul_le_mul_of_nonneg_left htN.le hA_pos.le
        have hhyp := dirichlet_hyperbola χ₁ h (fun _ => 1) hN le_rfl (fun _ _ _ _ => by ring)
        simp only [mul_one] at hhyp
        have h2 : ∑ k ∈ Icc 1 (N / N), χ₁ k * ∑ d ∈ Icc (N + 1) (N / k), h d = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hemp : Icc (N + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by have := Nat.div_le_self N k; omega)
          rw [hemp, Finset.sum_empty, mul_zero]
        rw [hhyp, h2, add_zero]
        calc |∑ d ∈ Icc 1 N, h d * ∑ k ∈ Icc 1 (N / d), χ₁ k|
            ≤ ∑ d ∈ Icc 1 N, |h d * ∑ k ∈ Icc 1 (N / d), χ₁ k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 N, |h d| * M₁ := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hχ₁ 1 (N / d)) (abs_nonneg _)
          _ = (∑ d ∈ Icc 1 N, |h d|) * M₁ := by rw [← Finset.sum_mul]
          _ ≤ ((N : ℝ) * (Real.log (N : ℝ) + 1)) * M₁ :=
              mul_le_mul_of_nonneg_right (hsum_h_abs N hN le_rfl) (by linarith)
          _ = A * (N : ℝ) := by dsimp [A]; ring
          _ ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := hAN_le
          _ ≤ 19 * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
              have : 0 ≤ A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by positivity
              linarith
      · push Not at htN
        set U : ℕ := Nat.floor t
        have hU1 : 1 ≤ U := Nat.le_floor (by norm_cast)
        have hUN : U ≤ N := Nat.floor_le_of_le htN
        have hUt : (U : ℝ) ≤ t := Nat.floor_le ht_pos.le
        have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
        have ht2U : t ≤ 2 * (U : ℝ) := by
          have hlt : t < (U : ℝ) + 1 := Nat.lt_floor_add_one t
          have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
          linarith
        have hhyp := dirichlet_hyperbola χ₁ h (fun _ => 1) hU1 hUN (fun _ _ _ _ => by ring)
        simp only [mul_one] at hhyp
        rw [hhyp]
        have hb1 : |∑ d ∈ Icc 1 U, h d * ∑ k ∈ Icc 1 (N / d), χ₁ k| ≤
            A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := by
          calc |∑ d ∈ Icc 1 U, h d * ∑ k ∈ Icc 1 (N / d), χ₁ k|
              ≤ ∑ d ∈ Icc 1 U, |h d * ∑ k ∈ Icc 1 (N / d), χ₁ k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d ∈ Icc 1 U, |h d| * M₁ := by
                refine Finset.sum_le_sum fun d _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hχ₁ 1 (N / d)) (abs_nonneg _)
            _ = (∑ d ∈ Icc 1 U, |h d|) * M₁ := by rw [← Finset.sum_mul]
            _ ≤ ((U : ℝ) * (Real.log (N : ℝ) + 1)) * M₁ :=
                mul_le_mul_of_nonneg_right (hsum_h_abs U hU1 hUN) (by linarith)
            _ = A * (U : ℝ) := by dsimp [A]; ring
            _ ≤ A * t := mul_le_mul_of_nonneg_left hUt hA_pos.le
            _ = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) := ht_mul
        have hb2 : |∑ k ∈ Icc 1 (N / U), χ₁ k * ∑ d ∈ Icc (U + 1) (N / k), h d| ≤
            18 * (A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)) := by
          have hterm : ∀ k ∈ Icc 1 (N / U),
              |χ₁ k * ∑ d ∈ Icc (U + 1) (N / k), h d| ≤
                3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) +
                3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ) := by
            intro k hk
            simp only [Finset.mem_Icc] at hk
            rw [abs_mul]
            have hinner : |∑ d ∈ Icc (U + 1) (N / k), h d| ≤
                3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) +
                3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ) := by
              by_cases hle : U + 1 ≤ N / k
              · have hsplit : ∑ d ∈ Icc (U + 1) (N / k), h d =
                    (∑ d ∈ Icc 1 (N / k), h d) - (∑ d ∈ Icc 1 U, h d) := by
                  have hunion : Icc 1 (N / k) = Icc 1 U ∪ Icc (U + 1) (N / k) := by
                    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
                  have hdisj : Disjoint (Icc 1 U) (Icc (U + 1) (N / k)) := by
                    rw [Finset.disjoint_left]
                    intro d hd1 hd2; simp only [Finset.mem_Icc] at hd1 hd2; omega
                  rw [hunion, Finset.sum_union hdisj]; ring
                rw [hsplit]
                have h1 := hH_bound (N / k) (by omega)
                have h2 := hH_bound U hU1
                have hsq_le : Real.sqrt ((N / k : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
                  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
                    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < k))]
                    exact_mod_cast Nat.div_mul_le_self N k
                  calc Real.sqrt ((N / k : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt hdiv
                    _ = Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
                        rw [Real.sqrt_div hN_pos.le]; ring
                calc |(∑ d ∈ Icc 1 (N / k), h d) - (∑ d ∈ Icc 1 U, h d)|
                    ≤ |∑ d ∈ Icc 1 (N / k), h d| + |∑ d ∈ Icc 1 U, h d| := abs_sub _ _
                  _ ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt ((N / k : ℕ) : ℝ) +
                      3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ) := by linarith
                  _ ≤ 3 * Real.sqrt (M₂ * M₃) * (Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ))) +
                      3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ) := by
                      linarith [mul_le_mul_of_nonneg_left hsq_le
                        (by positivity : 0 ≤ 3 * Real.sqrt (M₂ * M₃))]
                  _ = _ := by ring
              · have hemp : Icc (U + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by omega)
                rw [hemp, Finset.sum_empty, abs_zero]
                positivity
            calc |χ₁ k| * |∑ d ∈ Icc (U + 1) (N / k), h d|
                ≤ 1 * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) +
                    3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ)) :=
                  mul_le_mul (hχ₁1 k) hinner (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          have hNU_le : ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
            rw [le_div_iff₀ hU_pos]; exact_mod_cast Nat.div_mul_le_self N U
          have hsq_NU : Real.sqrt ((N / U : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / Real.sqrt (U : ℝ) := by
            rw [← Real.sqrt_div hN_pos.le]; exact Real.sqrt_le_sqrt hNU_le
          have hinv_sqU : (1 : ℝ) / Real.sqrt (U : ℝ) ≤ 2 / Real.sqrt t := by
            have hsq_t : Real.sqrt t ≤ 2 * Real.sqrt (U : ℝ) := by
              calc Real.sqrt t ≤ Real.sqrt (2 * (U : ℝ)) := Real.sqrt_le_sqrt ht2U
                _ = Real.sqrt 2 * Real.sqrt (U : ℝ) := Real.sqrt_mul (by norm_num) _
                _ ≤ 2 * Real.sqrt (U : ℝ) := by
                    have hsq2 : Real.sqrt 2 ≤ 2 := by
                      rw [Real.sqrt_le_left (by norm_num)]; norm_num
                    exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hU_pos) (Real.sqrt_pos.mpr ht_pos)]
            linarith
          calc |∑ k ∈ Icc 1 (N / U), χ₁ k * ∑ d ∈ Icc (U + 1) (N / k), h d|
              ≤ ∑ k ∈ Icc 1 (N / U), |χ₁ k * ∑ d ∈ Icc (U + 1) (N / k), h d| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Icc 1 (N / U),
                  (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * ((1 : ℝ) / Real.sqrt (k : ℝ)) +
                   3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) *
                  (∑ k ∈ Icc 1 (N / U), (1 : ℝ) / Real.sqrt (k : ℝ)) +
                ((N / U : ℕ) : ℝ) * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
                  nsmul_eq_mul, Nat.add_sub_cancel]
            _ ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) * (2 * Real.sqrt ((N / U : ℕ) : ℝ)) +
                ((N : ℝ) / (U : ℝ)) * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (N / U))
                  (by positivity : 0 ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ))
                have h2 := mul_le_mul_of_nonneg_right hNU_le
                  (by positivity : 0 ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ))
                linarith
            _ ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) *
                  (2 * (Real.sqrt (N : ℝ) / Real.sqrt (U : ℝ))) +
                ((N : ℝ) / (U : ℝ)) * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsq_NU (by norm_num : (0 : ℝ) ≤ 2))
                  (by positivity : 0 ≤ 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ))
                linarith
            _ = 9 * B * ((1 : ℝ) / Real.sqrt (U : ℝ)) := by
                have h1 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                  Real.mul_self_sqrt hN_pos.le
                have h2 : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
                  rw [div_eq_div_iff hU_pos.ne' (Real.sqrt_pos.mpr hU_pos).ne', one_mul,
                    Real.mul_self_sqrt hU_pos.le]
                dsimp [B]
                calc 3 * Real.sqrt (M₂ * M₃) * Real.sqrt (N : ℝ) *
                      (2 * (Real.sqrt (N : ℝ) / Real.sqrt (U : ℝ))) +
                    (N : ℝ) / (U : ℝ) * (3 * Real.sqrt (M₂ * M₃) * Real.sqrt (U : ℝ))
                    = 6 * Real.sqrt (M₂ * M₃) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) *
                        (1 / Real.sqrt (U : ℝ)) +
                      3 * Real.sqrt (M₂ * M₃) * (N : ℝ) * (Real.sqrt (U : ℝ) / (U : ℝ)) := by ring
                  _ = 6 * Real.sqrt (M₂ * M₃) * (N : ℝ) * (1 / Real.sqrt (U : ℝ)) +
                      3 * Real.sqrt (M₂ * M₃) * (N : ℝ) * (1 / Real.sqrt (U : ℝ)) := by rw [h1, h2]
                  _ = 9 * (Real.sqrt (M₂ * M₃) * (N : ℝ)) * (1 / Real.sqrt (U : ℝ)) := by ring
            _ ≤ 9 * B * (2 / Real.sqrt t) := mul_le_mul_of_nonneg_left hinv_sqU (by positivity)
            _ = 18 * (B / Real.sqrt t) := by ring
            _ = 18 * (A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)) := by rw [hB_div_sqrt_t]
        exact (abs_add_le _ _).trans (by linarith)
  refine hAB_bound.trans ?_
  have h5_cube : (5 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    have h1 : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have : (2 : ℝ) ^ (3 : ℕ) < ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      gcongr
    linarith
  have hA_rpow : A ^ ((1 : ℝ) / 3) ≤ M₁ ^ ((1 : ℝ) / 3) * (2 * (N : ℝ) ^ ((1 : ℝ) / 30)) := by
    dsimp [A]
    rw [Real.mul_rpow (by linarith) (by linarith [Real.log_nonneg hN_ge1])]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
    calc (Real.log (N : ℝ) + 1) ^ ((1 : ℝ) / 3)
        ≤ (5 * (N : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hN_ge1])
            (log_add_one_le_5_rpow hN_ge1) (by norm_num)
      _ = (5 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 30) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le]; congr 2; norm_num
      _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 30) :=
          mul_le_mul_of_nonneg_right h5_cube (Real.rpow_nonneg hN_pos.le _)
  have hB_rpow : B ^ ((2 : ℝ) / 3) = (M₂ * M₃) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [B]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hN_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 2; norm_num
  have hM_comb : M₁ ^ ((1 : ℝ) / 3) * (M₂ * M₃) ^ ((1 : ℝ) / 3) =
      (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by linarith) (by positivity), mul_assoc]
  have hN_comb : (N : ℝ) ^ ((1 : ℝ) / 30) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((7 : ℝ) / 10) := by
    rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  calc 19 * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3)
      ≤ 19 * (M₁ ^ ((1 : ℝ) / 3) * (2 * (N : ℝ) ^ ((1 : ℝ) / 30))) *
          ((M₂ * M₃) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
        rw [hB_rpow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_rpow (by norm_num))
          (by positivity)
    _ = 38 * (M₁ ^ ((1 : ℝ) / 3) * (M₂ * M₃) ^ ((1 : ℝ) / 3)) *
          ((N : ℝ) ^ ((1 : ℝ) / 30) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
    _ = 38 * (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((7 : ℝ) / 10) := by
        rw [hM_comb, hN_comb]

/- Product limit for L-series of double and triple convolutions -/

private lemma tendsto_Lpartial_dconv2 {χ₂ χ₃ : ℕ → ℝ} {M₂ M₃ s : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hχ₂ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₂ n| ≤ M₂)
    (hχ₃ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₃ n| ≤ M₃)
    (hχ₂1 : ∀ n, |χ₂ n| ≤ 1) (hχ₃1 : ∀ n, |χ₃ n| ≤ 1)
    (hs1 : (49 : ℝ) / 50 ≤ s) (hs2 : s ≤ 1) :
    Tendsto (fun N => Lpartial (dconv χ₂ χ₃) N s) atTop (nhds (Lval χ₂ s * Lval χ₃ s)) := by
  have hs_pos : 0 < s := by linarith
  have hlim_sqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hmain : Tendsto (fun N => Lpartial χ₃ (Nat.sqrt N) s * Lval χ₂ s) atTop
      (nhds (Lval χ₃ s * Lval χ₂ s)) :=
    ((tendsto_Lval hM₃ hχ₃ hs_pos).comp hlim_sqrt).mul_const (Lval χ₂ s)
  have hdiff : Tendsto (fun N => Lpartial (dconv χ₂ χ₃) N s - Lpartial χ₃ (Nat.sqrt N) s * Lval χ₂ s)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        M₂ * (N : ℝ) ^ (-(12 : ℝ) / 25) + 10 * M₃ * (N : ℝ) ^ (-(37 : ℝ) / 100)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(12 : ℝ) / 25)) atTop (nhds 0) := by
        simpa [neg_div] using rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < (12 : ℝ) / 25)
      have h1' : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(12 : ℝ) / 25)) atTop (nhds 0) := by
        have := h1.comp (tendsto_sub_atTop_nat 1)
        refine this.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp only [Function.comp_apply, Nat.sub_add_cancel hN]
      have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(37 : ℝ) / 100)) atTop (nhds 0) := by
        simpa [neg_div] using rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < (37 : ℝ) / 100)
      have h2' : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(37 : ℝ) / 100)) atTop (nhds 0) := by
        have := h2.comp (tendsto_sub_atTop_nat 1)
        refine this.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp only [Function.comp_apply, Nat.sub_add_cancel hN]
      simpa using (h1'.const_mul M₂).add (h2'.const_mul (10 * M₃))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    rw [Real.norm_eq_abs]
    set U : ℕ := Nat.sqrt N
    have hU1 : 1 ≤ U := Nat.le_sqrt.mpr (by omega)
    have hUN : U ≤ N := Nat.sqrt_le_self N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hU_le_sq : (U : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) hN_pos.le, sq]; exact_mod_cast Nat.sqrt_le N
    have hsq_lt_U1 : Real.sqrt (N : ℝ) < ((U + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity), sq]
      exact_mod_cast Nat.lt_succ_sqrt N
    have hNU_le : ((N / U : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hsq2U : Real.sqrt (N : ℝ) ≤ 2 * (U : ℝ) := by
        have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
        push_cast at hsq_lt_U1; linarith
      calc ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
            rw [le_div_iff₀ hU_pos]; exact_mod_cast Nat.div_mul_le_self N U
        _ ≤ 2 * Real.sqrt (N : ℝ) := by
            rw [div_le_iff₀ hU_pos]
            calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hN_pos.le).symm
              _ ≤ Real.sqrt (N : ℝ) * (2 * (U : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsq2U (Real.sqrt_nonneg _)
              _ = 2 * Real.sqrt (N : ℝ) * (U : ℝ) := by ring
    have hw_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ((a * b : ℕ) : ℝ) ^ (-s) = (a : ℝ) ^ (-s) * (b : ℝ) ^ (-s) := by
      intro a b _ _; push_cast; exact Real.mul_rpow (by positivity) (by positivity)
    have hhyp := dirichlet_hyperbola χ₂ χ₃ (fun n => (n : ℝ) ^ (-s)) hU1 hUN hw_mul
    have hrew : Lpartial (dconv χ₂ χ₃) N s - Lpartial χ₃ U s * Lval χ₂ s =
        (∑ d ∈ Icc 1 U, χ₃ d * (d : ℝ) ^ (-s) * (Lpartial χ₂ (N / d) s - Lval χ₂ s)) +
        (∑ k ∈ Icc 1 (N / U), χ₂ k * (k : ℝ) ^ (-s) *
          ∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)) := by
      unfold Lpartial at hhyp ⊢
      rw [hhyp, Finset.sum_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew]
    have hb1 : |∑ d ∈ Icc 1 U, χ₃ d * (d : ℝ) ^ (-s) * (Lpartial χ₂ (N / d) s - Lval χ₂ s)| ≤
        M₂ * (N : ℝ) ^ (-(12 : ℝ) / 25) := by
      calc |∑ d ∈ Icc 1 U, χ₃ d * (d : ℝ) ^ (-s) * (Lpartial χ₂ (N / d) s - Lval χ₂ s)|
          ≤ ∑ d ∈ Icc 1 U, |χ₃ d * (d : ℝ) ^ (-s) * (Lpartial χ₂ (N / d) s - Lval χ₂ s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Icc 1 U, M₂ * (N : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Icc] at hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have htail := abs_Lval_sub_partial_le hM₂ hχ₂ hs_pos (N / d)
            rw [abs_sub_comm] at htail
            have hdiv_lt : (N : ℝ) / (d : ℝ) < ((N / d + 1 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ hd_pos]
              have hmod := Nat.div_add_mod N d
              have hltm := Nat.mod_lt N (by omega : 0 < d)
              exact_mod_cast (by nlinarith : N < (N / d + 1) * d)
            have hpow_le : ((N / d + 1 : ℕ) : ℝ) ^ (-s) ≤ ((N : ℝ) / (d : ℝ)) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hN_pos hd_pos) hdiv_lt.le (by linarith)
            have hdiv_pow : ((N : ℝ) / (d : ℝ)) ^ (-s) = (N : ℝ) ^ (-s) * (d : ℝ) ^ s := by
              rw [Real.div_rpow hN_pos.le hd_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hd_pos.le, neg_neg]
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
            calc |χ₃ d| * (d : ℝ) ^ (-s) * |Lpartial χ₂ (N / d) s - Lval χ₂ s|
                ≤ 1 * (d : ℝ) ^ (-s) * (M₂ * ((N : ℝ) / (d : ℝ)) ^ (-s)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hχ₃1 d) (Real.rpow_nonneg hd_pos.le _))
                    (htail.trans (mul_le_mul_of_nonneg_left hpow_le hM₂))
                    (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le _))
              _ = M₂ * (N : ℝ) ^ (-s) * ((d : ℝ) ^ (-s) * (d : ℝ) ^ s) := by rw [hdiv_pow]; ring
              _ = M₂ * (N : ℝ) ^ (-s) := by
                  rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = (U : ℝ) * (M₂ * (N : ℝ) ^ (-s)) := by simp
        _ ≤ Real.sqrt (N : ℝ) * (M₂ * (N : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_right hU_le_sq (by positivity)
        _ = M₂ * (N : ℝ) ^ ((1 : ℝ) / 2 - s) := by
            rw [Real.sqrt_eq_rpow]
            calc (N : ℝ) ^ ((1 : ℝ) / 2) * (M₂ * (N : ℝ) ^ (-s))
                = M₂ * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (-s)) := by ring
              _ = M₂ * (N : ℝ) ^ ((1 : ℝ) / 2 - s) := by
                  rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
        _ ≤ M₂ * (N : ℝ) ^ (-(12 : ℝ) / 25) := by
            refine mul_le_mul_of_nonneg_left ?_ hM₂
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hb2 : |∑ k ∈ Icc 1 (N / U), χ₂ k * (k : ℝ) ^ (-s) *
          ∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)| ≤
        10 * M₃ * (N : ℝ) ^ (-(37 : ℝ) / 100) := by
      have hNU1 : 1 ≤ N / U := Nat.div_pos hUN hU1
      have hinner : ∀ k ∈ Icc 1 (N / U),
          |∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)| ≤ M₃ * (N : ℝ) ^ (-s / 2) := by
        intro k _
        by_cases hk : U + 1 ≤ N / k
        · have hb := abel_antitone_bound χ₃ (fun d => (d : ℝ) ^ (-s)) (by omega) hk hM₃
            (fun d _ => hχ₃ (U + 1) d)
            (fun d _ => Real.rpow_nonneg (by positivity) _)
            (fun d hd => Real.rpow_le_rpow_of_nonpos
              (by exact_mod_cast (by simp only [Finset.mem_Icc] at hd; omega : 0 < d))
              (by exact_mod_cast Nat.le_succ d) (by linarith))
          have hpow : ((U + 1 : ℕ) : ℝ) ^ (-s) ≤ (N : ℝ) ^ (-s / 2) := by
            calc ((U + 1 : ℕ) : ℝ) ^ (-s) ≤ (Real.sqrt (N : ℝ)) ^ (-s) :=
                  Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hN_pos) hsq_lt_U1.le (by linarith)
              _ = (N : ℝ) ^ (-s / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
          exact hb.trans (mul_le_mul_of_nonneg_left hpow hM₃)
        · have hemp : Icc (U + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, abs_zero]
          exact mul_nonneg hM₃ (Real.rpow_nonneg hN_pos.le _)
      have h2rpow : (2 : ℝ) ^ ((3 : ℝ) / 25) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 25) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc |∑ k ∈ Icc 1 (N / U), χ₂ k * (k : ℝ) ^ (-s) *
              ∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)|
          ≤ ∑ k ∈ Icc 1 (N / U), |χ₂ k * (k : ℝ) ^ (-s) *
              ∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Icc 1 (N / U), (k : ℝ) ^ (-s) * (M₃ * (N : ℝ) ^ (-s / 2)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
            calc |χ₂ k| * (k : ℝ) ^ (-s) * |∑ d ∈ Icc (U + 1) (N / k), χ₃ d * (d : ℝ) ^ (-s)|
                ≤ 1 * (k : ℝ) ^ (-s) * (M₃ * (N : ℝ) ^ (-s / 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hχ₂1 k)
                    (Real.rpow_nonneg (by positivity) _)) (hinner k hk) (abs_nonneg _)
                    (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
              _ = _ := by ring
        _ = (∑ k ∈ Icc 1 (N / U), (k : ℝ) ^ (-s)) * (M₃ * (N : ℝ) ^ (-s / 2)) := by
            rw [← Finset.sum_mul]
        _ ≤ (((N / U : ℕ) : ℝ) ^ (1 - s) * (Real.log ((N / U : ℕ) : ℝ) + 1)) *
              (M₃ * (N : ℝ) ^ (-s / 2)) :=
            mul_le_mul_of_nonneg_right (sum_rpow_neg_le hs2 hNU1) (by positivity)
        _ ≤ (((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * (5 * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10))) *
              (M₃ * (N : ℝ) ^ (-s / 2)) := by
            have hNU_ge1 : (1 : ℝ) ≤ ((N / U : ℕ) : ℝ) := by exact_mod_cast hNU1
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hNU_ge1 (by linarith))
              (log_add_one_le_5_rpow hNU_ge1)
              (by linarith [Real.log_nonneg hNU_ge1])
              (Real.rpow_nonneg (by linarith) _)
        _ = 5 * M₃ * (((N / U : ℕ) : ℝ) ^ ((3 : ℝ) / 25) * (N : ℝ) ^ (-s / 2)) := by
            have hcomb : ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10) =
                ((N / U : ℕ) : ℝ) ^ ((3 : ℝ) / 25) := by
              rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N / U))]; congr 1; norm_num
            calc ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * (5 * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10)) *
                  (M₃ * (N : ℝ) ^ (-s / 2))
                = 5 * M₃ * (((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10) *
                    (N : ℝ) ^ (-s / 2)) := by ring
              _ = _ := by rw [hcomb]
        _ ≤ 5 * M₃ * ((2 * Real.sqrt (N : ℝ)) ^ ((3 : ℝ) / 25) * (N : ℝ) ^ (-s / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) hNU_le (by norm_num))
              (Real.rpow_nonneg hN_pos.le _)
        _ ≤ 5 * M₃ * (2 * (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-s / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
              ← Real.rpow_mul hN_pos.le]
            have hexp : (1 : ℝ) / 2 * ((3 : ℝ) / 25) = (3 : ℝ) / 50 := by norm_num
            rw [hexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg hN_pos.le _))
              (Real.rpow_nonneg hN_pos.le _)
        _ = 10 * M₃ * (N : ℝ) ^ ((3 : ℝ) / 50 - s / 2) := by
            calc 5 * M₃ * (2 * (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-s / 2))
                = 10 * M₃ * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-s / 2)) := by ring
              _ = 10 * M₃ * (N : ℝ) ^ ((3 : ℝ) / 50 - s / 2) := by
                  rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ 10 * M₃ * (N : ℝ) ^ (-(37 : ℝ) / 100) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have hsum := hdiff.add hmain
  simpa [mul_comm] using hsum

private lemma tendsto_Lpartial_dconv3 {χ₁ χ₂ χ₃ : ℕ → ℝ} {M₁ M₂ M₃ s : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃)
    (hχ₁ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₁ n| ≤ M₁)
    (hχ₂ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₂ n| ≤ M₂)
    (hχ₃ : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ₃ n| ≤ M₃)
    (hχ₁1 : ∀ n, |χ₁ n| ≤ 1) (hχ₂1 : ∀ n, |χ₂ n| ≤ 1) (hχ₃1 : ∀ n, |χ₃ n| ≤ 1)
    (hs1 : (49 : ℝ) / 50 ≤ s) (hs2 : s ≤ 1) :
    Tendsto (fun N => Lpartial (dconv χ₁ (dconv χ₂ χ₃)) N s) atTop
      (nhds (Lval χ₁ s * Lval χ₂ s * Lval χ₃ s)) := by
  set h := dconv χ₂ χ₃
  set g := dconv χ₁ h
  have hs_pos : 0 < s := by linarith
  have hlim_sqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun n hn => Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
  have hmain : Tendsto (fun N => Lpartial h (Nat.sqrt N) s * Lval χ₁ s) atTop
      (nhds (Lval χ₂ s * Lval χ₃ s * Lval χ₁ s)) :=
    ((tendsto_Lpartial_dconv2 (by linarith) (by linarith) hχ₂ hχ₃ hχ₂1 hχ₃1 hs1 hs2).comp
      hlim_sqrt).mul_const (Lval χ₁ s)
  set C₂ : ℝ := 3 * Real.sqrt (M₂ * M₃)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hH_710 : ∀ n : ℕ, 1 ≤ n → |∑ d ∈ Icc 1 n, h d| ≤ C₂ * (n : ℝ) ^ ((7 : ℝ) / 10) := by
    intro n hn
    have hb := partial_sum_dconv2_le hM₂ hM₃ hχ₂ hχ₃ hχ₂1 hχ₃1 hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc |∑ d ∈ Icc 1 n, h d| ≤ 3 * Real.sqrt ((n : ℝ) * M₂ * M₃) := hb
      _ = C₂ * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          dsimp [C₂]
          have : (n : ℝ) * M₂ * M₃ = (M₂ * M₃) * (n : ℝ) := by ring
          rw [this, Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
            Real.sqrt_eq_rpow (n : ℝ)]; ring
      _ ≤ C₂ * (n : ℝ) ^ ((7 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) hC₂_nn
  have hdiff : Tendsto (fun N => Lpartial g N s - Lpartial h (Nat.sqrt N) s * Lval χ₁ s)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ =>
        5 * M₁ * (N : ℝ) ^ (-(43 : ℝ) / 100) + 120 * C₂ * (N : ℝ) ^ (-(2 : ℝ) / 25))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(43 : ℝ) / 100)) atTop (nhds 0) := by
        simpa [neg_div] using rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < (43 : ℝ) / 100)
      have h1' : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(43 : ℝ) / 100)) atTop (nhds 0) := by
        refine (h1.comp (tendsto_sub_atTop_nat 1)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp only [Function.comp_apply, Nat.sub_add_cancel hN]
      have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 25)) atTop (nhds 0) := by
        simpa [neg_div] using rpow_neg_tendsto_zero (by norm_num : (0 : ℝ) < (2 : ℝ) / 25)
      have h2' : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 : ℝ) / 25)) atTop (nhds 0) := by
        refine (h2.comp (tendsto_sub_atTop_nat 1)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp only [Function.comp_apply, Nat.sub_add_cancel hN]
      simpa using (h1'.const_mul (5 * M₁)).add (h2'.const_mul (120 * C₂))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    rw [Real.norm_eq_abs]
    set U : ℕ := Nat.sqrt N
    have hU1 : 1 ≤ U := Nat.le_sqrt.mpr (by omega)
    have hUN : U ≤ N := Nat.sqrt_le_self N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hU_le_sq : (U : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by positivity) hN_pos.le, sq]; exact_mod_cast Nat.sqrt_le N
    have hsq_le_2U : Real.sqrt (N : ℝ) ≤ 2 * (U : ℝ) := by
      have hlt : Real.sqrt (N : ℝ) < ((U + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_lt' (by positivity), sq]; exact_mod_cast Nat.lt_succ_sqrt N
      have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
      push_cast at hlt; linarith
    have hNU_le : ((N / U : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      calc ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
            rw [le_div_iff₀ hU_pos]; exact_mod_cast Nat.div_mul_le_self N U
        _ ≤ 2 * Real.sqrt (N : ℝ) := by
            rw [div_le_iff₀ hU_pos]
            calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hN_pos.le).symm
              _ ≤ Real.sqrt (N : ℝ) * (2 * (U : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsq_le_2U (Real.sqrt_nonneg _)
              _ = 2 * Real.sqrt (N : ℝ) * (U : ℝ) := by ring
    have hw_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        ((a * b : ℕ) : ℝ) ^ (-s) = (a : ℝ) ^ (-s) * (b : ℝ) ^ (-s) := by
      intro a b _ _; push_cast; exact Real.mul_rpow (by positivity) (by positivity)
    have hhyp := dirichlet_hyperbola χ₁ h (fun n => (n : ℝ) ^ (-s)) hU1 hUN hw_mul
    have hrew : Lpartial g N s - Lpartial h U s * Lval χ₁ s =
        (∑ d ∈ Icc 1 U, h d * (d : ℝ) ^ (-s) * (Lpartial χ₁ (N / d) s - Lval χ₁ s)) +
        (∑ k ∈ Icc 1 (N / U), χ₁ k * (k : ℝ) ^ (-s) *
          ∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)) := by
      unfold Lpartial at hhyp ⊢
      rw [hhyp, Finset.sum_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew]
    have hb1 : |∑ d ∈ Icc 1 U, h d * (d : ℝ) ^ (-s) * (Lpartial χ₁ (N / d) s - Lval χ₁ s)| ≤
        5 * M₁ * (N : ℝ) ^ (-(43 : ℝ) / 100) := by
      calc |∑ d ∈ Icc 1 U, h d * (d : ℝ) ^ (-s) * (Lpartial χ₁ (N / d) s - Lval χ₁ s)|
          ≤ ∑ d ∈ Icc 1 U, |h d * (d : ℝ) ^ (-s) * (Lpartial χ₁ (N / d) s - Lval χ₁ s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Icc 1 U, dconv (fun _ => 1) (fun _ => 1) d * (M₁ * (N : ℝ) ^ (-s)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Icc] at hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have htail := abs_Lval_sub_partial_le (by linarith) hχ₁ hs_pos (N / d)
            rw [abs_sub_comm] at htail
            have hdiv_lt : (N : ℝ) / (d : ℝ) < ((N / d + 1 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ hd_pos]
              have hmod := Nat.div_add_mod N d
              have hltm := Nat.mod_lt N (by omega : 0 < d)
              exact_mod_cast (by nlinarith : N < (N / d + 1) * d)
            have hpow_le : ((N / d + 1 : ℕ) : ℝ) ^ (-s) ≤ ((N : ℝ) / (d : ℝ)) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hN_pos hd_pos) hdiv_lt.le (by linarith)
            have hdiv_pow : ((N : ℝ) / (d : ℝ)) ^ (-s) = (N : ℝ) ^ (-s) * (d : ℝ) ^ s := by
              rw [Real.div_rpow hN_pos.le hd_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hd_pos.le, neg_neg]
            have hhd : |h d| ≤ dconv (fun _ => 1) (fun _ => 1) d :=
              abs_dconv_le (fun n _ => hχ₂1 n) (fun n _ => hχ₃1 n) hd.1
            have htau_nn : 0 ≤ dconv (fun _ => 1) (fun _ => 1) d := (abs_nonneg _).trans hhd
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
            calc |h d| * (d : ℝ) ^ (-s) * |Lpartial χ₁ (N / d) s - Lval χ₁ s|
                ≤ dconv (fun _ => 1) (fun _ => 1) d * (d : ℝ) ^ (-s) *
                    (M₁ * ((N : ℝ) / (d : ℝ)) ^ (-s)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hhd (Real.rpow_nonneg hd_pos.le _))
                    (htail.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith)))
                    (abs_nonneg _) (mul_nonneg htau_nn (Real.rpow_nonneg hd_pos.le _))
              _ = dconv (fun _ => 1) (fun _ => 1) d * (M₁ * (N : ℝ) ^ (-s)) *
                    ((d : ℝ) ^ (-s) * (d : ℝ) ^ s) := by rw [hdiv_pow]; ring
              _ = dconv (fun _ => 1) (fun _ => 1) d * (M₁ * (N : ℝ) ^ (-s)) := by
                  rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = (∑ d ∈ Icc 1 U, dconv (fun _ => 1) (fun _ => 1) d) * (M₁ * (N : ℝ) ^ (-s)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((U : ℝ) * (Real.log (U : ℝ) + 1)) * (M₁ * (N : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_right (sum_tau_le hU1) (by positivity)
        _ ≤ ((U : ℝ) * (5 * (U : ℝ) ^ ((1 : ℝ) / 10))) * (M₁ * (N : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (log_add_one_le_5_rpow (by exact_mod_cast hU1)) hU_pos.le)
              (by positivity)
        _ = 5 * M₁ * ((U : ℝ) ^ ((11 : ℝ) / 10) * (N : ℝ) ^ (-s)) := by
            have hU11 : (U : ℝ) * (U : ℝ) ^ ((1 : ℝ) / 10) = (U : ℝ) ^ ((11 : ℝ) / 10) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (U : ℝ)]
              rw [← Real.rpow_add hU_pos]; congr 1; norm_num
            calc (U : ℝ) * (5 * (U : ℝ) ^ ((1 : ℝ) / 10)) * (M₁ * (N : ℝ) ^ (-s))
                = 5 * M₁ * ((U : ℝ) * (U : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ (-s)) := by ring
              _ = _ := by rw [hU11]
        _ ≤ 5 * M₁ * ((Real.sqrt (N : ℝ)) ^ ((11 : ℝ) / 10) * (N : ℝ) ^ (-s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hU_pos.le hU_le_sq (by norm_num)) (Real.rpow_nonneg hN_pos.le _)
        _ = 5 * M₁ * (N : ℝ) ^ ((11 : ℝ) / 20 - s) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
            congr 2; ring
        _ ≤ 5 * M₁ * (N : ℝ) ^ (-(43 : ℝ) / 100) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hb2 : |∑ k ∈ Icc 1 (N / U), χ₁ k * (k : ℝ) ^ (-s) *
          ∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)| ≤
        120 * C₂ * (N : ℝ) ^ (-(2 : ℝ) / 25) := by
      have hNU1 : 1 ≤ N / U := Nat.div_pos hUN hU1
      have hU_pow : (U : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ 2 * (N : ℝ) ^ (-(7 : ℝ) / 50) := by
        have h1 : (U : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (U : ℝ) ^ (-(7 : ℝ) / 25) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hU1) (by linarith)
        have h2 : (U : ℝ) ^ (-(7 : ℝ) / 25) ≤ (Real.sqrt (N : ℝ) / 2) ^ (-(7 : ℝ) / 25) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have h3 : (Real.sqrt (N : ℝ) / 2) ^ (-(7 : ℝ) / 25) =
            (2 : ℝ) ^ ((7 : ℝ) / 25) * (N : ℝ) ^ (-(7 : ℝ) / 50) := by
          rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hN_pos.le]
          have h2e : -(-(7 : ℝ) / 25) = (7 : ℝ) / 25 := by norm_num
          have hexp : (1 : ℝ) / 2 * (-(7 : ℝ) / 25) = -(7 : ℝ) / 50 := by norm_num
          rw [h2e, hexp]; ring
        have h2p : (2 : ℝ) ^ ((7 : ℝ) / 25) ≤ 2 := by
          calc (2 : ℝ) ^ ((7 : ℝ) / 25) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc (U : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (2 : ℝ) ^ ((7 : ℝ) / 25) * (N : ℝ) ^ (-(7 : ℝ) / 50) := by
              rw [← h3]; exact h1.trans h2
          _ ≤ 2 * (N : ℝ) ^ (-(7 : ℝ) / 50) :=
              mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hN_pos.le _)
      have hinner : ∀ k ∈ Icc 1 (N / U),
          |∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)| ≤
            12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50) := by
        intro k _
        by_cases hk : U < N / k
        · have hb := abel_pow_tail_bound hC₂_nn hH_710 hs1 hU1 hk
          have hQ_le : ((N / k : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
            Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast hk.le) (by linarith)
          calc |∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)|
              ≤ C₂ * (6 * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) := hb.trans (by
                exact mul_le_mul_of_nonneg_left (by linarith) hC₂_nn)
            _ ≤ C₂ * (6 * (2 * (N : ℝ) ^ (-(7 : ℝ) / 50))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_pow (by norm_num)) hC₂_nn
            _ = 12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50) := by ring
        · have hemp : Icc (U + 1) (N / k) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, abs_zero]; positivity
      have h2rpow : (2 : ℝ) ^ ((3 : ℝ) / 25) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 25) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc |∑ k ∈ Icc 1 (N / U), χ₁ k * (k : ℝ) ^ (-s) *
              ∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)|
          ≤ ∑ k ∈ Icc 1 (N / U), |χ₁ k * (k : ℝ) ^ (-s) *
              ∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Icc 1 (N / U), (k : ℝ) ^ (-s) * (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
            calc |χ₁ k| * (k : ℝ) ^ (-s) * |∑ d ∈ Icc (U + 1) (N / k), h d * (d : ℝ) ^ (-s)|
                ≤ 1 * (k : ℝ) ^ (-s) * (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hχ₁1 k)
                    (Real.rpow_nonneg (by positivity) _)) (hinner k hk) (abs_nonneg _)
                    (mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
              _ = _ := by ring
        _ = (∑ k ∈ Icc 1 (N / U), (k : ℝ) ^ (-s)) * (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            rw [← Finset.sum_mul]
        _ ≤ (((N / U : ℕ) : ℝ) ^ (1 - s) * (Real.log ((N / U : ℕ) : ℝ) + 1)) *
              (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50)) :=
            mul_le_mul_of_nonneg_right (sum_rpow_neg_le hs2 hNU1) (by positivity)
        _ ≤ (((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * (5 * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10))) *
              (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            have hNU_ge1 : (1 : ℝ) ≤ ((N / U : ℕ) : ℝ) := by exact_mod_cast hNU1
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hNU_ge1 (by linarith))
              (log_add_one_le_5_rpow hNU_ge1)
              (by linarith [Real.log_nonneg hNU_ge1])
              (Real.rpow_nonneg (by linarith) _)
        _ = 60 * C₂ * (((N / U : ℕ) : ℝ) ^ ((3 : ℝ) / 25) * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            have hcomb : ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10) =
                ((N / U : ℕ) : ℝ) ^ ((3 : ℝ) / 25) := by
              rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N / U))]; congr 1; norm_num
            calc ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * (5 * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10)) *
                  (12 * C₂ * (N : ℝ) ^ (-(7 : ℝ) / 50))
                = 60 * C₂ * (((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 50) * ((N / U : ℕ) : ℝ) ^ ((1 : ℝ) / 10) *
                    (N : ℝ) ^ (-(7 : ℝ) / 50)) := by ring
              _ = _ := by rw [hcomb]
        _ ≤ 60 * C₂ * ((2 * Real.sqrt (N : ℝ)) ^ ((3 : ℝ) / 25) * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) hNU_le (by norm_num))
              (Real.rpow_nonneg hN_pos.le _)
        _ ≤ 60 * C₂ * (2 * (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
              ← Real.rpow_mul hN_pos.le]
            have hexp : (1 : ℝ) / 2 * ((3 : ℝ) / 25) = (3 : ℝ) / 50 := by norm_num
            rw [hexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg hN_pos.le _))
              (Real.rpow_nonneg hN_pos.le _)
        _ = 120 * C₂ * (N : ℝ) ^ (-(2 : ℝ) / 25) := by
            calc 60 * C₂ * (2 * (N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-(7 : ℝ) / 50))
                = 120 * C₂ * ((N : ℝ) ^ ((3 : ℝ) / 50) * (N : ℝ) ^ (-(7 : ℝ) / 50)) := by ring
              _ = 120 * C₂ * (N : ℝ) ^ (-(2 : ℝ) / 25) := by
                  rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    exact (abs_add_le _ _).trans (by linarith)
  have hsum := hdiff.add hmain
  have hmul : Lval χ₂ s * Lval χ₃ s * Lval χ₁ s = Lval χ₁ s * Lval χ₂ s * Lval χ₃ s := by ring
  rw [hmul] at hsum
  simpa using hsum

private noncomputable def hsFun (X s t : ℝ) : ℝ :=
  (X ^ (1 - s) * t ^ (-(1 : ℝ)) - t ^ (-s)) / (1 - s)

private lemma hsFun_abs_le {X s t : ℝ} (hX : 0 < X) (ht : 0 < t)
    (_hs1 : (49 : ℝ) / 50 ≤ s) (hs2 : s < 1) :
    |hsFun X s t| ≤ t ^ (-s) * max ((X / t) ^ (1 - s)) 1 * |Real.log (X / t)| := by
  set u : ℝ := X / t
  have hu : 0 < u := div_pos hX ht
  set a : ℝ := 1 - s
  have ha : 0 < a := by linarith
  have hrew : hsFun X s t = t ^ (-s) * ((u ^ a - 1) / a) := by
    unfold hsFun
    have h1 : X ^ a * t ^ (-(1 : ℝ)) = t ^ (-s) * u ^ a := by
      dsimp [u, a]
      rw [Real.div_rpow hX.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
      calc X ^ (1 - s) * t ^ (-(1 : ℝ))
          = X ^ (1 - s) * (t ^ (-s) * t ^ (-(1 - s))) := by
            rw [← Real.rpow_add ht]; congr 2; ring
        _ = t ^ (-s) * (X ^ (1 - s) * t ^ (-(1 - s))) := by ring
    rw [h1]; ring
  rw [hrew, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hmvt : |(u ^ a - 1) / a| ≤ max (u ^ a) 1 * |Real.log u| := by
    let φf : ℝ → ℝ := fun r => Real.exp (r * (a * Real.log u))
    have hderiv : ∀ r : ℝ, HasDerivAt φf (a * Real.log u * φf r) r := by
      intro r
      have h1 : HasDerivAt (fun x : ℝ => x * (a * Real.log u)) (a * Real.log u) r := by
        simpa using (hasDerivAt_id r).mul_const (a * Real.log u)
      have h2 := h1.exp
      have hval : Real.exp (r * (a * Real.log u)) * (a * Real.log u) = a * Real.log u * φf r := by
        dsimp [φf]; ring
      rw [← hval]; exact h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φf (fun r => a * Real.log u * φf r)
      zero_lt_one (fun r _ => (hderiv r).continuousAt.continuousWithinAt) (fun r _ => hderiv r)
    have hφ0 : φf 0 = 1 := by simp [φf]
    have hφ1 : φf 1 = u ^ a := by
      dsimp [φf]; rw [one_mul, Real.rpow_def_of_pos hu]; congr 1; ring
    rw [hφ1, hφ0, sub_zero, div_one] at hslope
    have hdiv_eq : (u ^ a - 1) / a = Real.log u * φf c := by
      rw [← hslope]; field_simp [ha.ne']
    rw [hdiv_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hφc_le : φf c ≤ max (u ^ a) 1 := by
      dsimp [φf]
      rcases le_or_gt 0 (a * Real.log u) with hnn | hneg
      · have : c * (a * Real.log u) ≤ 1 * (a * Real.log u) :=
          mul_le_mul_of_nonneg_right hc.2.le hnn
        have hle : Real.exp (c * (a * Real.log u)) ≤ u ^ a := by
          rw [← hφ1]; exact Real.exp_le_exp.mpr this
        exact hle.trans (le_max_left _ _)
      · have : c * (a * Real.log u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.1.le hneg.le
        have hle : Real.exp (c * (a * Real.log u)) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr this
        exact hle.trans (le_max_right _ _)
    calc |Real.log u| * φf c ≤ |Real.log u| * max (u ^ a) 1 :=
          mul_le_mul_of_nonneg_left hφc_le (abs_nonneg _)
      _ = max (u ^ a) 1 * |Real.log u| := mul_comm _ _
  calc t ^ (-s) * |(u ^ a - 1) / a|
      ≤ t ^ (-s) * (max (u ^ a) 1 * |Real.log u|) :=
        mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg ht.le _)
    _ = t ^ (-s) * max (u ^ a) 1 * |Real.log u| := by ring

private lemma hasDerivAt_hsFun {X s t : ℝ} (ht : 0 < t) (hs2 : s < 1) :
    HasDerivAt (hsFun X s) (-(t ^ (-(1 : ℝ)) * hsFun X s t + t ^ (-s - 1))) t := by
  unfold hsFun
  have hd1 : HasDerivAt (fun x : ℝ => X ^ (1 - s) * x ^ (-(1 : ℝ)))
      (X ^ (1 - s) * (-(1 : ℝ) * t ^ (-(1 : ℝ) - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _
  have hd2 : HasDerivAt (fun x : ℝ => x ^ (-s)) (-s * t ^ (-s - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd := (hd1.sub hd2).div_const (1 - s)
  have hval : (X ^ (1 - s) * (-(1 : ℝ) * t ^ (-(1 : ℝ) - 1)) - -s * t ^ (-s - 1)) / (1 - s) =
      -(t ^ (-(1 : ℝ)) * ((X ^ (1 - s) * t ^ (-(1 : ℝ)) - t ^ (-s)) / (1 - s)) + t ^ (-s - 1)) := by
    have h1 : t ^ (-(1 : ℝ)) * t ^ (-(1 : ℝ)) = t ^ (-(1 : ℝ) - 1) := by
      rw [← Real.rpow_add ht, sub_eq_add_neg]
    have h2 : t ^ (-(1 : ℝ)) * t ^ (-s) = t ^ (-s - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hne : 1 - s ≠ 0 := by linarith
    rw [← h1, ← h2]
    field_simp [hne]
    ring
  rw [← hval]
  exact hd


private lemma abel_hs_tail_bound_UV {g : ℕ → ℝ} {K s L1 Ls : ℝ} {U V : ℕ}
    (hK : 0 ≤ K) (hU1 : 1 ≤ U) (hV : 2 ≤ V)
    (hG : ∀ n : ℕ, 1 ≤ n → |∑ k ∈ Icc 1 n, g k| ≤ K * (n : ℝ) ^ ((7 : ℝ) / 10))
    (hs1 : (49 : ℝ) / 50 ≤ s) (hs2 : s < 1)
    (hL1 : Tendsto (fun N => Lpartial g N 1) atTop (nhds L1))
    (hLs : Tendsto (fun N => Lpartial g N s) atTop (nhds Ls)) :
    let X : ℕ := U * V
    |(((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) -
      ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ)| ≤
      54 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
  set X : ℕ := U * V
  have hP_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hP_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (by omega : 1 ≤ V)
  have hUX : U < X := by
    have : U * 1 < U * V := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    dsimp [X]; omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXU : (X : ℝ) / (U : ℝ) = (V : ℝ) := by
    have hXeq : (X : ℝ) = (U : ℝ) * (V : ℝ) := by push_cast [X]; ring
    rw [hXeq, mul_div_cancel_left₀ _ hU_pos.ne']
  have hderiv_le : ∀ t : ℝ, 0 < t →
      |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| ≤
        t ^ (-s - 1) * (max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1) := by
    intro t ht
    rw [abs_neg]
    have hhs := hsFun_abs_le hX_pos ht hs1 hs2
    have h1 : t ^ (-(1 : ℝ)) * t ^ (-s) = t ^ (-s - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc |t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1)|
        ≤ |t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t| + |t ^ (-s - 1)| := abs_add_le _ _
      _ = t ^ (-(1 : ℝ)) * |hsFun (X : ℝ) s t| + t ^ (-s - 1) := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _),
            abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      _ ≤ t ^ (-(1 : ℝ)) * (t ^ (-s) * max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)|) +
            t ^ (-s - 1) := by gcongr
      _ = t ^ (-s - 1) * (max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1) := by
          rw [← mul_assoc, ← mul_assoc, h1]; ring
  have hreg1 : ∀ t : ℝ, (U : ℝ) ≤ t → t ≤ (X : ℝ) →
      |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| ≤
        5 * (V : ℝ) ^ ((3 : ℝ) / 25) * t ^ (-s - 1) := by
    intro t htU htX
    have ht_pos : 0 < t := lt_of_lt_of_le hU_pos htU
    have h1le : (1 : ℝ) ≤ (X : ℝ) / t := (one_le_div ht_pos).mpr htX
    have hleP : (X : ℝ) / t ≤ (V : ℝ) := by
      rw [← hXU]; exact div_le_div_of_nonneg_left hX_pos.le hU_pos htU
    have hmax : max (((X : ℝ) / t) ^ (1 - s)) 1 ≤ (V : ℝ) ^ ((1 : ℝ) / 50) := by
      rw [max_le_iff]
      refine ⟨?_, Real.one_le_rpow hP_ge1 (by norm_num)⟩
      calc ((X : ℝ) / t) ^ (1 - s) ≤ (V : ℝ) ^ (1 - s) :=
            Real.rpow_le_rpow (by linarith) hleP (by linarith)
        _ ≤ (V : ℝ) ^ ((1 : ℝ) / 50) :=
            Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
    have hlog : |Real.log ((X : ℝ) / t)| ≤ 4 * (V : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [abs_of_nonneg (Real.log_nonneg h1le)]
      exact (Real.log_le_log (by linarith) hleP).trans (log_le_4_rpow hP_pos)
    have hcoef : max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1 ≤
        5 * (V : ℝ) ^ ((3 : ℝ) / 25) := by
      have h1P : (1 : ℝ) ≤ (V : ℝ) ^ ((3 : ℝ) / 25) := Real.one_le_rpow hP_ge1 (by norm_num)
      calc max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1
          ≤ (V : ℝ) ^ ((1 : ℝ) / 50) * (4 * (V : ℝ) ^ ((1 : ℝ) / 10)) + 1 := by
            linarith [mul_le_mul hmax hlog (abs_nonneg _) (Real.rpow_nonneg hP_pos.le _)]
        _ = 4 * (V : ℝ) ^ ((3 : ℝ) / 25) + 1 := by
            rw [mul_left_comm, ← Real.rpow_add hP_pos]; congr 2; norm_num
        _ ≤ 5 * (V : ℝ) ^ ((3 : ℝ) / 25) := by linarith
    calc |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))|
        ≤ t ^ (-s - 1) * (max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1) :=
          hderiv_le t ht_pos
      _ ≤ t ^ (-s - 1) * (5 * (V : ℝ) ^ ((3 : ℝ) / 25)) :=
          mul_le_mul_of_nonneg_left hcoef (Real.rpow_nonneg ht_pos.le _)
      _ = 5 * (V : ℝ) ^ ((3 : ℝ) / 25) * t ^ (-s - 1) := by ring
  have hreg2 : ∀ t : ℝ, (X : ℝ) ≤ t →
      |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| ≤
        5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) := by
    intro t htX
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos htX
    have hle1 : (X : ℝ) / t ≤ 1 := (div_le_one ht_pos).mpr htX
    have hmax : max (((X : ℝ) / t) ^ (1 - s)) 1 = 1 :=
      max_eq_right (Real.rpow_le_one (by positivity) hle1 (by linarith))
    have hlog : |Real.log ((X : ℝ) / t)| + 1 ≤ 5 * (t / (X : ℝ)) ^ ((1 : ℝ) / 10) := by
      have hneg : Real.log ((X : ℝ) / t) = -Real.log (t / (X : ℝ)) := by
        rw [Real.log_div hX_pos.ne' ht_pos.ne', Real.log_div ht_pos.ne' hX_pos.ne']; ring
      rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hX_pos).mpr htX))]
      exact log_add_one_le_5_rpow ((one_le_div hX_pos).mpr htX)
    calc |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))|
        ≤ t ^ (-s - 1) * (max (((X : ℝ) / t) ^ (1 - s)) 1 * |Real.log ((X : ℝ) / t)| + 1) :=
          hderiv_le t ht_pos
      _ = t ^ (-s - 1) * (|Real.log ((X : ℝ) / t)| + 1) := by rw [hmax, one_mul]
      _ ≤ t ^ (-s - 1) * (5 * (t / (X : ℝ)) ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht_pos.le _)
      _ = 5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) := by
          rw [Real.div_rpow ht_pos.le hX_pos.le, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le]
          calc t ^ (-s - 1) * (5 * (t ^ ((1 : ℝ) / 10) * (X : ℝ) ^ (-((1 : ℝ) / 10))))
              = 5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * (t ^ ((1 : ℝ) / 10) * t ^ (-s - 1)) := by
                rw [neg_div]; ring
            _ = 5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) := by
                rw [← Real.rpow_add ht_pos]; congr 2; ring
  have hlim_tot : Tendsto (fun Q : ℕ =>
      (∑ d ∈ Icc 1 Q, g d * hsFun (X : ℝ) s (d : ℝ)) -
      ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ))
      atTop (nhds ((((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) -
        ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ))) := by
    have h1 : Tendsto (fun Q : ℕ =>
        ((X : ℝ) ^ (1 - s) / (1 - s)) * Lpartial g Q 1 - (1 / (1 - s)) * Lpartial g Q s)
        atTop (nhds (((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls)) :=
      (hL1.const_mul _).sub (hLs.const_mul _)
    have h2 : ∀ Q : ℕ, ∑ d ∈ Icc 1 Q, g d * hsFun (X : ℝ) s (d : ℝ) =
        ((X : ℝ) ^ (1 - s) / (1 - s)) * Lpartial g Q 1 - (1 / (1 - s)) * Lpartial g Q s := by
      intro Q
      unfold Lpartial hsFun
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [h2]
    exact h1.sub_const _
  have hlim_rhs : Tendsto (fun Q : ℕ =>
      5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((4 : ℝ) / 5 - s) +
      54 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s))
      atTop (nhds (54 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s))) := by
    have hq : Tendsto (fun Q : ℕ => (Q : ℝ) ^ ((4 : ℝ) / 5 - s)) atTop (nhds 0) := by
      have hpos : 0 < s - (4 : ℝ) / 5 := by linarith
      have h0 := rpow_neg_tendsto_zero hpos
      refine (h0.comp (tendsto_sub_atTop_nat 1)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
      simp only [Function.comp_apply, Nat.sub_add_cancel hQ]
      congr 1; ring
    simpa using (hq.const_mul (5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10))).add_const _
  refine le_of_tendsto_of_tendsto hlim_tot.abs hlim_rhs ?_
  filter_upwards [Filter.eventually_gt_atTop X] with Q hQX
  have hUQ : U + 1 ≤ Q := by omega
  have hsplit_sum : (∑ d ∈ Icc 1 Q, g d * hsFun (X : ℝ) s (d : ℝ)) -
      ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ) =
      ∑ d ∈ Icc (U + 1) Q, g d * hsFun (X : ℝ) s (d : ℝ) := by
    have hunion : Icc 1 Q = Icc 1 U ∪ Icc (U + 1) Q := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 1 U) (Icc (U + 1) Q) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2; simp only [Finset.mem_Icc] at hd1 hd2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hsplit_sum, abel_full_identity g (fun d => hsFun (X : ℝ) s (d : ℝ)) (by omega) hUQ]
  have hU_sub : U + 1 - 1 = U := by omega
  rw [hU_sub]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hbQ : |(∑ k ∈ Icc 1 Q, g k) * hsFun (X : ℝ) s (Q : ℝ)| ≤
      5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((4 : ℝ) / 5 - s) := by
    rw [abs_mul]
    have hXQ : (X : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQX.le
    have hhsQ : |hsFun (X : ℝ) s (Q : ℝ)| ≤
        5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((1 : ℝ) / 10 - s) := by
      have h1 := hsFun_abs_le hX_pos hQ_pos hs1 hs2
      have hmax : max (((X : ℝ) / (Q : ℝ)) ^ (1 - s)) 1 = 1 :=
        max_eq_right (Real.rpow_le_one (by positivity) ((div_le_one hQ_pos).mpr hXQ) (by linarith))
      rw [hmax, mul_one] at h1
      have hlog : |Real.log ((X : ℝ) / (Q : ℝ))| ≤ 5 * ((Q : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 10) := by
        have hneg : Real.log ((X : ℝ) / (Q : ℝ)) = -Real.log ((Q : ℝ) / (X : ℝ)) := by
          rw [Real.log_div hX_pos.ne' hQ_pos.ne', Real.log_div hQ_pos.ne' hX_pos.ne']; ring
        rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hX_pos).mpr hXQ))]
        linarith [log_add_one_le_5_rpow ((one_le_div hX_pos).mpr hXQ)]
      calc |hsFun (X : ℝ) s (Q : ℝ)|
          ≤ (Q : ℝ) ^ (-s) * (5 * ((Q : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 10)) :=
            h1.trans (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hQ_pos.le _))
        _ = 5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((1 : ℝ) / 10 - s) := by
            rw [Real.div_rpow hQ_pos.le hX_pos.le, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le]
            calc (Q : ℝ) ^ (-s) * (5 * ((Q : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ (-((1 : ℝ) / 10))))
                = 5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * ((Q : ℝ) ^ ((1 : ℝ) / 10) * (Q : ℝ) ^ (-s)) := by
                  rw [neg_div]; ring
              _ = _ := by rw [← Real.rpow_add hQ_pos, sub_eq_add_neg]
    calc |∑ k ∈ Icc 1 Q, g k| * |hsFun (X : ℝ) s (Q : ℝ)|
        ≤ (K * (Q : ℝ) ^ ((7 : ℝ) / 10)) *
            (5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((1 : ℝ) / 10 - s)) :=
          mul_le_mul (hG Q (by omega)) hhsQ (abs_nonneg _) (by positivity)
      _ = 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((4 : ℝ) / 5 - s) := by
          calc K * (Q : ℝ) ^ ((7 : ℝ) / 10) *
                (5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * (Q : ℝ) ^ ((1 : ℝ) / 10 - s))
              = 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
                  ((Q : ℝ) ^ ((7 : ℝ) / 10) * (Q : ℝ) ^ ((1 : ℝ) / 10 - s)) := by ring
            _ = _ := by rw [← Real.rpow_add hQ_pos]; congr 2; ring
  have hbU : |(∑ k ∈ Icc 1 U, g k) * hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)| ≤
      4 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
    rw [abs_mul]
    have hU1_pos : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) := by positivity
    have hU1_leX : ((U + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUX
    have hU_leU1 : (U : ℝ) ≤ ((U + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ U
    have hhsU : |hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)| ≤
        4 * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ (-s) := by
      have h1 := hsFun_abs_le hX_pos hU1_pos hs1 hs2
      have h1le : (1 : ℝ) ≤ (X : ℝ) / ((U + 1 : ℕ) : ℝ) := (one_le_div hU1_pos).mpr hU1_leX
      have hleP : (X : ℝ) / ((U + 1 : ℕ) : ℝ) ≤ (V : ℝ) := by
        rw [← hXU]; exact div_le_div_of_nonneg_left hX_pos.le hU_pos hU_leU1
      have hmax : max (((X : ℝ) / ((U + 1 : ℕ) : ℝ)) ^ (1 - s)) 1 ≤ (V : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [max_le_iff]
        refine ⟨?_, Real.one_le_rpow hP_ge1 (by norm_num)⟩
        calc ((X : ℝ) / ((U + 1 : ℕ) : ℝ)) ^ (1 - s) ≤ (V : ℝ) ^ (1 - s) :=
              Real.rpow_le_rpow (by linarith) hleP (by linarith)
          _ ≤ (V : ℝ) ^ ((1 : ℝ) / 50) :=
              Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
      have hlog : |Real.log ((X : ℝ) / ((U + 1 : ℕ) : ℝ))| ≤ 4 * (V : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [abs_of_nonneg (Real.log_nonneg h1le)]
        exact (Real.log_le_log (by linarith) hleP).trans (log_le_4_rpow hP_pos)
      have hpowU : ((U + 1 : ℕ) : ℝ) ^ (-s) ≤ (U : ℝ) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hU_pos hU_leU1 (by linarith)
      calc |hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)|
          ≤ (U : ℝ) ^ (-s) * (V : ℝ) ^ ((1 : ℝ) / 50) * (4 * (V : ℝ) ^ ((1 : ℝ) / 10)) := by
            refine h1.trans ?_
            exact mul_le_mul
              (mul_le_mul hpowU hmax (by positivity) (Real.rpow_nonneg hU_pos.le _))
              hlog (abs_nonneg _) (by positivity)
        _ = 4 * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ (-s) := by
            calc (U : ℝ) ^ (-s) * (V : ℝ) ^ ((1 : ℝ) / 50) * (4 * (V : ℝ) ^ ((1 : ℝ) / 10))
                = 4 * ((V : ℝ) ^ ((1 : ℝ) / 50) * (V : ℝ) ^ ((1 : ℝ) / 10)) * (U : ℝ) ^ (-s) := by
                  ring
              _ = _ := by rw [← Real.rpow_add hP_pos]; congr 2; norm_num
    calc |∑ k ∈ Icc 1 U, g k| * |hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)|
        ≤ (K * (U : ℝ) ^ ((7 : ℝ) / 10)) * (4 * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ (-s)) :=
          mul_le_mul (hG U hU1) hhsU (abs_nonneg _) (by positivity)
      _ = 4 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
          calc K * (U : ℝ) ^ ((7 : ℝ) / 10) * (4 * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ (-s))
              = 4 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * ((U : ℝ) ^ ((7 : ℝ) / 10) * (U : ℝ) ^ (-s)) := by
                ring
            _ = _ := by rw [← Real.rpow_add hU_pos, sub_eq_add_neg]
  have hstep_diff : ∀ d : ℕ, 1 ≤ d →
      |hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ)| ≤
        ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
          |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    have hcont : ContinuousOn (fun t : ℝ => -(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1)))
        (Set.uIcc (d : ℝ) ((d + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
      have h1 := Real.continuousAt_rpow_const t (-(1 : ℝ)) (Or.inl ht_pos.ne')
      have h2 := Real.continuousAt_rpow_const t (-s) (Or.inl ht_pos.ne')
      have h3 := Real.continuousAt_rpow_const t (-s - 1) (Or.inl ht_pos.ne')
      have hhs_cont : ContinuousAt (hsFun (X : ℝ) s) t :=
        (((continuousAt_const.mul h1).sub h2).div_const _)
      exact ((h1.mul hhs_cont).add h3).neg.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_hsFun (lt_of_lt_of_le hd_pos (by rw [Set.uIcc_of_le hle] at ht; exact ht.1)) hs2)
      hcont.intervalIntegrable
    rw [abs_sub_comm, ← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hle
  have hsum_mid : |∑ d ∈ Icc (U + 1) (Q - 1),
        (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| ≤
      50 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
    have hunion : Icc (U + 1) (Q - 1) = Icc (U + 1) (X - 1) ∪ Icc X (Q - 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc (U + 1) (X - 1)) (Icc X (Q - 1)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2; simp only [Finset.mem_Icc] at hd1 hd2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hint_rpow : ∀ α : ℝ, ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun t : ℝ => t ^ α) MeasureTheory.volume a b := by
      intro α a b ha hab
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      intro t ht
      exact (Real.continuousAt_rpow_const t α
        (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
    have hsum_adj : ∀ α : ℝ, ∀ A B : ℕ, 1 ≤ A → A ≤ B →
        ∑ d ∈ Icc A (B - 1), ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ α =
          ∫ t in (A : ℝ)..(B : ℝ), t ^ α := by
      intro α A B hA hAB
      induction B, hAB using Nat.le_induction with
      | base =>
        have hemp : Icc A (A - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hemp]
      | succ k hk ih =>
        have hk1 : k + 1 - 1 = k := by omega
        rw [hk1]
        have hIcc : Icc A k = insert k (Icc A (k - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hint_rpow α (A : ℝ) (k : ℝ) (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hk))
          (hint_rpow α (k : ℝ) ((k + 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k))
    have hpart1 : |∑ d ∈ Icc (U + 1) (X - 1),
          (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| ≤
        20 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
      have hterm1 : ∀ d ∈ Icc (U + 1) (X - 1),
          |(∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| ≤
            5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
              ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
        rw [abs_mul]
        have hint_abs : IntervalIntegrable
            (fun t : ℝ => |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))|)
            MeasureTheory.volume (d : ℝ) ((d + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hle]
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
          have h1 := Real.continuousAt_rpow_const t (-(1 : ℝ)) (Or.inl ht_pos.ne')
          have h2 := Real.continuousAt_rpow_const t (-s) (Or.inl ht_pos.ne')
          have h3 := Real.continuousAt_rpow_const t (-s - 1) (Or.inl ht_pos.ne')
          have hhs_cont : ContinuousAt (hsFun (X : ℝ) s) t :=
            (((continuousAt_const.mul h1).sub h2).div_const _)
          exact ((h1.mul hhs_cont).add h3).neg.abs.continuousWithinAt
        have hint_le : ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
              |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| ≤
            ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
              5 * (V : ℝ) ^ ((3 : ℝ) / 25) * t ^ (-s - 1) := by
          refine intervalIntegral.integral_mono_on hle hint_abs
            ((hint_rpow (-s - 1) (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle).const_mul _)
            fun t ht => hreg1 t (le_trans (by exact_mod_cast (by omega : U ≤ d)) ht.1)
              (le_trans ht.2 (by exact_mod_cast (by omega : d + 1 ≤ X)))
        calc |∑ k ∈ Icc 1 d, g k| * |hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ)|
            ≤ (K * (d : ℝ) ^ ((7 : ℝ) / 10)) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), 5 * (V : ℝ) ^ ((3 : ℝ) / 25) * t ^ (-s - 1) :=
              mul_le_mul (hG d (by omega)) ((hstep_diff d (by omega)).trans hint_le)
                (abs_nonneg _) (by positivity)
          _ = 5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ (-s - 1) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
          _ ≤ 5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine intervalIntegral.integral_mono_on hle
                ((hint_rpow (-s - 1) (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle).const_mul _)
                (hint_rpow _ (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle) fun t ht => ?_
              have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
              calc (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ (-s - 1)
                  ≤ t ^ ((7 : ℝ) / 10) * t ^ (-s - 1) :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le ht.1 (by norm_num))
                      (Real.rpow_nonneg ht_pos.le _)
                _ = t ^ ((7 : ℝ) / 10 - s - 1) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc |∑ d ∈ Icc (U + 1) (X - 1),
              (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))|
          ≤ ∑ d ∈ Icc (U + 1) (X - 1),
              |(∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Icc (U + 1) (X - 1),
              5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) :=
            Finset.sum_le_sum hterm1
        _ = 5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
              ∫ t in ((U + 1 : ℕ) : ℝ)..(X : ℝ), t ^ ((7 : ℝ) / 10 - s - 1) := by
            rw [← Finset.mul_sum, hsum_adj _ (U + 1) X (by omega) hUX]
        _ = 5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
              ((((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) - (X : ℝ) ^ ((7 : ℝ) / 10 - s)) /
                (s - (7 : ℝ) / 10)) := by
            have heq : (fun t : ℝ => t ^ ((7 : ℝ) / 10 - s - 1)) =
                (fun t : ℝ => t ^ (-(s + 1 - (7 : ℝ) / 10))) := by ext t; congr 1; ring
            rw [heq, integral_rpow_neg_eq (by linarith) (by positivity) (by exact_mod_cast hUX)]
            have h1 : 1 - (s + 1 - (7 : ℝ) / 10) = (7 : ℝ) / 10 - s := by ring
            have h2 : s + 1 - (7 : ℝ) / 10 - 1 = s - (7 : ℝ) / 10 := by ring
            rw [h1, h2]
        _ ≤ 5 * K * (V : ℝ) ^ ((3 : ℝ) / 25) *
              ((U : ℝ) ^ ((7 : ℝ) / 10 - s) / ((7 : ℝ) / 25)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnum : ((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) - (X : ℝ) ^ ((7 : ℝ) / 10 - s) ≤
                (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
              have h1 := Real.rpow_le_rpow_of_nonpos hU_pos
                (by exact_mod_cast Nat.le_succ U : (U : ℝ) ≤ ((U + 1 : ℕ) : ℝ))
                (by linarith : (7 : ℝ) / 10 - s ≤ 0)
              linarith [Real.rpow_nonneg hX_pos.le ((7 : ℝ) / 10 - s)]
            calc (((U + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) - (X : ℝ) ^ ((7 : ℝ) / 10 - s)) /
                    (s - (7 : ℝ) / 10)
                ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) / (s - (7 : ℝ) / 10) :=
                  div_le_div_of_nonneg_right hnum (by linarith)
              _ ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) / ((7 : ℝ) / 25) :=
                  div_le_div_of_nonneg_left (Real.rpow_nonneg hU_pos.le _) (by norm_num) (by linarith)
        _ ≤ 20 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
            have hnn : 0 ≤ K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by positivity
            linarith
    have hpart2 : |∑ d ∈ Icc X (Q - 1),
          (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| ≤
        30 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
      have hterm2 : ∀ d ∈ Icc X (Q - 1),
          |(∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| ≤
            5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
              ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((4 : ℝ) / 5 - s - 1) := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
        rw [abs_mul]
        have hint_abs : IntervalIntegrable
            (fun t : ℝ => |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))|)
            MeasureTheory.volume (d : ℝ) ((d + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hle]
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
          have h1 := Real.continuousAt_rpow_const t (-(1 : ℝ)) (Or.inl ht_pos.ne')
          have h2 := Real.continuousAt_rpow_const t (-s) (Or.inl ht_pos.ne')
          have h3 := Real.continuousAt_rpow_const t (-s - 1) (Or.inl ht_pos.ne')
          have hhs_cont : ContinuousAt (hsFun (X : ℝ) s) t :=
            (((continuousAt_const.mul h1).sub h2).div_const _)
          exact ((h1.mul hhs_cont).add h3).neg.abs.continuousWithinAt
        have hint_le : ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
              |-(t ^ (-(1 : ℝ)) * hsFun (X : ℝ) s t + t ^ (-s - 1))| ≤
            ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
              5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) := by
          refine intervalIntegral.integral_mono_on hle hint_abs
            ((hint_rpow ((1 : ℝ) / 10 - s - 1) (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle).const_mul _)
            fun t ht => hreg2 t (le_trans (by exact_mod_cast hd.1) ht.1)
        calc |∑ k ∈ Icc 1 d, g k| * |hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ)|
            ≤ (K * (d : ℝ) ^ ((7 : ℝ) / 10)) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
                  5 * (X : ℝ) ^ (-(1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) :=
              mul_le_mul (hG d (by omega)) ((hstep_diff d (by omega)).trans hint_le)
                (abs_nonneg _) (by positivity)
          _ = 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ),
                  (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
          _ ≤ 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((4 : ℝ) / 5 - s - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine intervalIntegral.integral_mono_on hle
                ((hint_rpow _ (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle).const_mul _)
                (hint_rpow _ (d : ℝ) ((d + 1 : ℕ) : ℝ) hd_pos hle) fun t ht => ?_
              have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
              calc (d : ℝ) ^ ((7 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1)
                  ≤ t ^ ((7 : ℝ) / 10) * t ^ ((1 : ℝ) / 10 - s - 1) :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le ht.1 (by norm_num))
                      (Real.rpow_nonneg ht_pos.le _)
                _ = t ^ ((4 : ℝ) / 5 - s - 1) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc |∑ d ∈ Icc X (Q - 1),
              (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))|
          ≤ ∑ d ∈ Icc X (Q - 1),
              |(∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ Icc X (Q - 1),
              5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
                ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ ((4 : ℝ) / 5 - s - 1) :=
            Finset.sum_le_sum hterm2
        _ = 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
              ∫ t in (X : ℝ)..(Q : ℝ), t ^ ((4 : ℝ) / 5 - s - 1) := by
            rw [← Finset.mul_sum, hsum_adj _ X Q (by omega) hQX.le]
        _ = 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) *
              (((X : ℝ) ^ ((4 : ℝ) / 5 - s) - (Q : ℝ) ^ ((4 : ℝ) / 5 - s)) /
                (s - (4 : ℝ) / 5)) := by
            have heq : (fun t : ℝ => t ^ ((4 : ℝ) / 5 - s - 1)) =
                (fun t : ℝ => t ^ (-(s + 1 - (4 : ℝ) / 5))) := by ext t; congr 1; ring
            rw [heq, integral_rpow_neg_eq (by linarith) hX_pos (by exact_mod_cast hQX.le)]
            have h1 : 1 - (s + 1 - (4 : ℝ) / 5) = (4 : ℝ) / 5 - s := by ring
            have h2 : s + 1 - (4 : ℝ) / 5 - 1 = s - (4 : ℝ) / 5 := by ring
            rw [h1, h2]
        _ ≤ 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) * ((X : ℝ) ^ ((4 : ℝ) / 5 - s) / ((1 : ℝ) / 6)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnum : (X : ℝ) ^ ((4 : ℝ) / 5 - s) - (Q : ℝ) ^ ((4 : ℝ) / 5 - s) ≤
                (X : ℝ) ^ ((4 : ℝ) / 5 - s) := by
              linarith [Real.rpow_nonneg hQ_pos.le ((4 : ℝ) / 5 - s)]
            calc ((X : ℝ) ^ ((4 : ℝ) / 5 - s) - (Q : ℝ) ^ ((4 : ℝ) / 5 - s)) / (s - (4 : ℝ) / 5)
                ≤ (X : ℝ) ^ ((4 : ℝ) / 5 - s) / (s - (4 : ℝ) / 5) :=
                  div_le_div_of_nonneg_right hnum (by linarith)
              _ ≤ (X : ℝ) ^ ((4 : ℝ) / 5 - s) / ((1 : ℝ) / 6) :=
                  div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by norm_num) (by linarith)
        _ = 30 * K * (X : ℝ) ^ ((7 : ℝ) / 10 - s) := by
            calc 5 * K * (X : ℝ) ^ (-(1 : ℝ) / 10) * ((X : ℝ) ^ ((4 : ℝ) / 5 - s) / ((1 : ℝ) / 6))
                = 30 * K * ((X : ℝ) ^ (-(1 : ℝ) / 10) * (X : ℝ) ^ ((4 : ℝ) / 5 - s)) := by ring
              _ = _ := by rw [← Real.rpow_add hX_pos]; congr 2; ring
        _ ≤ 30 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
            have h1 : (X : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
              Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast hUX.le) (by linarith)
            have h2 : (1 : ℝ) ≤ (V : ℝ) ^ ((3 : ℝ) / 25) := Real.one_le_rpow hP_ge1 (by norm_num)
            have h3 : 30 * K * (X : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ 30 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            calc 30 * K * (X : ℝ) ^ ((7 : ℝ) / 10 - s)
                ≤ 30 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := h3
              _ = 30 * K * 1 * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by ring
              _ ≤ 30 * K * (V : ℝ) ^ ((3 : ℝ) / 25) * (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
                    (Real.rpow_nonneg hU_pos.le _)
    exact (abs_add_le _ _).trans (by linarith)
  calc |(∑ k ∈ Icc 1 Q, g k) * hsFun (X : ℝ) s (Q : ℝ) -
        (∑ k ∈ Icc 1 U, g k) * hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ) +
        ∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))|
      ≤ |(∑ k ∈ Icc 1 Q, g k) * hsFun (X : ℝ) s (Q : ℝ) -
          (∑ k ∈ Icc 1 U, g k) * hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)| +
        |∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ |(∑ k ∈ Icc 1 Q, g k) * hsFun (X : ℝ) s (Q : ℝ)| +
        |(∑ k ∈ Icc 1 U, g k) * hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ)| +
        |∑ d ∈ Icc (U + 1) (Q - 1),
          (∑ k ∈ Icc 1 d, g k) * (hsFun (X : ℝ) s (d : ℝ) - hsFun (X : ℝ) s ((d + 1 : ℕ) : ℝ))| := by
        linarith [abs_sub ((∑ k ∈ Icc 1 Q, g k) * hsFun (X : ℝ) s (Q : ℝ))
          ((∑ k ∈ Icc 1 U, g k) * hsFun (X : ℝ) s ((U + 1 : ℕ) : ℝ))]
    _ ≤ _ := by linarith


section CharsAndIdeals
open NumberField Ideal
open scoped NumberField nonZeroDivisors



-- Continuation inside namespace Erdos1140R2H2 (after quadChar, polya_vinogradov, dconv, chiRe, Lval, tendsto_div_sq_sum_dconv_one)

private lemma quadChar_isPrimitive_mod3 {m : ℕ} (hm : 0 < m) (hm4 : m % 4 = 3)
    (hsq : Squarefree m) :
    (quadChar m hm).IsPrimitive := by
  let _ : NeZero (4 * m) := ⟨by omega⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := (quadChar m hm).conductor_dvd_level
  by_contra hne
  have hlt : (quadChar m hm).conductor < 4 * m :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 < t := by nlinarith
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd t
  have hp_dvd : p ∣ 4 * m := dvd_trans hpt ⟨(quadChar m hm).conductor, by linarith⟩
  have hdiv_dvd : 4 * m / p ∣ 4 * m := Nat.div_dvd_of_dvd hp_dvd
  have hcdvd : (quadChar m hm).conductor ∣ 4 * m / p := by
    obtain ⟨t', ht'⟩ := hpt
    refine ⟨t', ?_⟩
    have hmul : (4 * m / p) * p = 4 * m := Nat.div_mul_cancel hp_dvd
    have hp0 : 0 < p := hp.pos
    have : (4 * m / p) * p = ((quadChar m hm).conductor * t') * p := by
      calc (4 * m / p) * p = 4 * m := hmul
        _ = (quadChar m hm).conductor * t := ht
        _ = (quadChar m hm).conductor * (p * t') := by rw [ht']
        _ = ((quadChar m hm).conductor * t') * p := by ring
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hfac : (quadChar m hm).FactorsThrough (4 * m / p) :=
    DirichletCharacter.FactorsThrough.mono (χ := quadChar m hm)
      (quadChar m hm).factorsThrough_conductor hcdvd hdiv_dvd
  have hdiv_pos : 0 < 4 * m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  let _ : NeZero (4 * m / p) := ⟨by omega⟩
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdiv_dvd).mp hfac
  by_cases hp2 : p = 2
  · have hm_odd : m % 2 = 1 := by omega
    have hcop : Nat.Coprime 4 m :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)).pow_left 2
    let e := ZMod.chineseRemainder hcop
    let xZ : ZMod (4 * m) := e.symm (3, 1)
    let x : ℕ := xZ.val
    have hx4Z : (x : ZMod 4) = 3 := by
      have h1 : (e xZ).1 = 3 := by simp [xZ]
      have h2 : (xZ.cast : ZMod 4) = 3 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_right 4 m)] at h2
      exact h2
    have hx4 : x % 4 = 3 := by
      have := congrArg ZMod.val hx4Z
      rw [ZMod.val_natCast] at this
      exact this.trans (by decide : (3 : ZMod 4).val = 3)
    have hxm : (x : ZMod m) = 1 := by
      have h1 : (e xZ).2 = 1 := by simp [xZ]
      have h2 : (xZ.cast : ZMod m) = 1 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_left m 4)] at h2
      exact h2
    have hx_cop : Nat.Coprime x (4 * m) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2
      · have hu : IsUnit ((x : ℕ) : ZMod m) := by rw [hxm]; exact isUnit_one
        exact (ZMod.isUnit_iff_coprime x m).mp hu
    have hdiv_eq : 4 * m / p = 2 * m := by rw [hp2]; omega
    have hdvd_2 : (2 : ℕ) ∣ x - 1 := by omega
    have hxm_mod : x % m = 1 % m := (ZMod.natCast_eq_natCast_iff x 1 m).mp (by simpa using hxm)
    have hx_ge1 : 1 ≤ x := by omega
    have hdvd_m : m ∣ x - 1 := (Nat.modEq_iff_dvd' hx_ge1).mp hxm_mod.symm
    have hcop2m : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)
    have hdvd_2m : 2 * m ∣ x - 1 := hcop2m.mul_dvd_of_dvd_of_dvd hdvd_2 hdvd_m
    have hmodeq : x ≡ 1 [MOD (4 * m / p)] := by
      rw [hdiv_eq]
      exact ((Nat.modEq_iff_dvd' hx_ge1).mpr hdvd_2m).symm
    have hx_mod_div : (x : ZMod (4 * m / p)) = 1 :=
      by simpa using (ZMod.natCast_eq_natCast_iff x 1 (4 * m / p)).mpr hmodeq
    have hx_unit : IsUnit (x : ZMod (4 * m)) := (ZMod.isUnit_iff_coprime x (4 * m)).mpr hx_cop
    have hmem : hx_unit.unit ∈ (ZMod.unitsMap hdiv_dvd).ker := by
      rw [MonoidHom.mem_ker]
      ext
      simpa [ZMod.unitsMap_def, hx_unit.unit_spec] using hx_mod_div
    have h1 := hker hmem
    rw [MonoidHom.mem_ker] at h1
    have hval1 : quadChar m hm (x : ZMod (4 * m)) = 1 := by
      have := congrArg Units.val h1
      simpa [hx_unit.unit_spec] using this
    have hval2 : quadChar m hm (x : ZMod (4 * m)) = -1 := by
      rw [quadChar_apply_nat]
      have hx2 : x % 2 ≠ 0 := by omega
      simp only [hx2, ↓reduceIte]
      have hrec := jacobiSym.quadratic_reciprocity_three_mod_four hm4 hx4
      have hxm_mod_z : (x : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by exact_mod_cast hxm_mod
      rw [hrec, jacobiSym.mod_left' hxm_mod_z, jacobiSym.one_left]
      norm_num
    rw [hval1] at hval2
    norm_num at hval2
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hcop4p : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr hp_odd).pow_left 2
    have hpm : p ∣ m := hcop4p.symm.dvd_of_dvd_mul_left hp_dvd
    obtain ⟨r, hr⟩ := hpm
    have hr_pos : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hr; omega
    let _ : NeZero r := ⟨hr_pos.ne'⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have hcop_pr : Nat.Coprime p r := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hpr
      have hpp : p * p ∣ m := by rw [hr]; exact mul_dvd_mul_left p hpr
      exact hp.not_isUnit (hsq p hpp)
    have hr_odd : Odd r := by
      have hm_odd : m % 2 = 1 := by omega
      rw [hr] at hm_odd
      exact Nat.odd_iff.mpr (by
        by_contra he
        have : r % 2 = 0 := by omega
        have : (p * r) % 2 = 0 := by rw [Nat.mul_mod, this]; norm_num
        omega)
    have hcop_p4r : Nat.Coprime p (4 * r) := hcop4p.symm.mul_right hcop_pr
    obtain ⟨a, ha_pos, ha_lt, ha_nr⟩ := exists_nonresidue_prime hp hp2
    let e := ZMod.chineseRemainder hcop_p4r
    let _ : NeZero (p * (4 * r)) := ⟨mul_ne_zero hp.ne_zero (mul_ne_zero (by decide) hr_pos.ne')⟩
    let xZ : ZMod (p * (4 * r)) := e.symm ((a : ZMod p), 1)
    let x : ℕ := xZ.val
    have hxp : (x : ZMod p) = (a : ZMod p) := by
      have h1 : (e xZ).1 = (a : ZMod p) := by simp [xZ]
      have h2 : (xZ.cast : ZMod p) = (a : ZMod p) := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_right p (4 * r))] at h2
      exact h2
    have hx4r : (x : ZMod (4 * r)) = 1 := by
      have h1 : (e xZ).2 = 1 := by simp [xZ]
      have h2 : (xZ.cast : ZMod (4 * r)) = 1 := by simpa [e, ZMod.chineseRemainder] using h1
      rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_left (4 * r) p)] at h2
      exact h2
    have h4m_eq : 4 * m = p * (4 * r) := by rw [hr]; ring
    have hdiv_eq : 4 * m / p = 4 * r := by
      rw [h4m_eq, Nat.mul_div_cancel_left _ hp.pos]
    have hx_cop : Nat.Coprime x (4 * m) := by
      rw [h4m_eq]
      refine Nat.Coprime.mul_right ?_ ?_
      · have hcop_ap : Nat.Coprime a p := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
          intro hd; have := Nat.le_of_dvd ha_pos hd; omega
        have hu : IsUnit ((x : ℕ) : ZMod p) := by
          rw [hxp]; exact (ZMod.isUnit_iff_coprime a p).mpr hcop_ap
        exact (ZMod.isUnit_iff_coprime x p).mp hu
      · have hu : IsUnit ((x : ℕ) : ZMod (4 * r)) := by rw [hx4r]; exact isUnit_one
        exact (ZMod.isUnit_iff_coprime x (4 * r)).mp hu
    have hx_mod_div : (x : ZMod (4 * m / p)) = 1 := by
      rw [hdiv_eq]; exact hx4r
    have hx_unit : IsUnit (x : ZMod (4 * m)) := (ZMod.isUnit_iff_coprime x (4 * m)).mpr hx_cop
    have hmem : hx_unit.unit ∈ (ZMod.unitsMap hdiv_dvd).ker := by
      rw [MonoidHom.mem_ker]
      ext
      simpa [ZMod.unitsMap_def, hx_unit.unit_spec] using hx_mod_div
    have h1 := hker hmem
    rw [MonoidHom.mem_ker] at h1
    have hval1 : quadChar m hm (x : ZMod (4 * m)) = 1 := by
      have := congrArg Units.val h1
      simpa [hx_unit.unit_spec] using this
    have hx4 : x % 4 = 1 := by
      have h1 : x % (4 * r) = 1 % (4 * r) := (ZMod.natCast_eq_natCast_iff x 1 (4 * r)).mp (by simpa using hx4r)
      have h2 := congrArg (· % 4) h1
      rw [Nat.mod_mod_of_dvd x (dvd_mul_right 4 r), Nat.mod_mod_of_dvd 1 (dvd_mul_right 4 r)] at h2
      exact h2
    have hval2 : quadChar m hm (x : ZMod (4 * m)) = -1 := by
      rw [quadChar_apply_nat]
      have hx2 : x % 2 ≠ 0 := by omega
      simp only [hx2, ↓reduceIte]
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      have hrec := jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hx4
      rw [hrec, hr, jacobiSym.mul_right]
      have hJp : jacobiSym (x : ℤ) p = -1 := by
        have hmod : (x : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff x a p).mp hxp
        rw [jacobiSym.mod_left' hmod, ha_nr]
      have hJr : jacobiSym (x : ℤ) r = 1 := by
        have h1 : x % (4 * r) = 1 % (4 * r) := (ZMod.natCast_eq_natCast_iff x 1 (4 * r)).mp (by simpa using hx4r)
        have h2 := congrArg (· % r) h1
        rw [Nat.mod_mod_of_dvd x (dvd_mul_left r 4), Nat.mod_mod_of_dvd 1 (dvd_mul_left r 4)] at h2
        have hmod : (x : ℤ) % (r : ℤ) = (1 : ℤ) % (r : ℤ) := by exact_mod_cast h2
        rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
      rw [hJp, hJr]; norm_num
    rw [hval1] at hval2
    norm_num at hval2

private def quadCharOne (m : ℕ) (hm1 : m % 4 = 1) : DirichletCharacter ℂ m where
  toFun x := (jacobiSym (x.val : ℤ) m : ℂ)
  map_one' := by
    have hm_pos : 0 < m := by omega
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; simp
    · have h1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
      simp [h1]
  map_mul' a b := by
    let _ : NeZero m := ⟨by omega⟩
    have hval : (a * b).val = (a.val * b.val) % m := ZMod.val_mul a b
    rw [hval]
    have hmod : (((a.val * b.val) % m : ℕ) : ℤ) % (m : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % (m : ℤ) := by
      push_cast; rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx := by
    let _ : NeZero m := ⟨by omega⟩
    have hnotcop : Nat.gcd x.val m ≠ 1 := by
      intro hcop
      have hu : IsUnit ((x.val : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime x.val m).mpr hcop
      rw [ZMod.natCast_zmod_val] at hu
      exact hx hu
    have hgc : (x.val : ℤ).gcd m ≠ 1 := by
      rw [Int.gcd_natCast_natCast]; exact hnotcop
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr hgc]
    simp

private lemma quadCharOne_apply_nat {m : ℕ} (hm1 : m % 4 = 1) (n : ℕ) :
    quadCharOne m hm1 (n : ZMod m) = (jacobiSym (n : ℤ) m : ℂ) := by
  let _ : NeZero m := ⟨by omega⟩
  change (jacobiSym ((n : ZMod m).val : ℤ) m : ℂ) = _
  rw [ZMod.val_natCast]
  have hmod : ((n % m : ℕ) : ℤ) % (m : ℤ) = (n : ℤ) % (m : ℤ) := by
    push_cast; rw [Int.emod_emod]
  rw [jacobiSym.mod_left' hmod]

private lemma quadCharOne_isReal {m : ℕ} (hm1 : m % 4 = 1) (n : ℕ) :
    quadCharOne m hm1 n = ((quadCharOne m hm1 n).re : ℂ) ∧
      ((quadCharOne m hm1 n).re = 0 ∨ (quadCharOne m hm1 n).re = 1 ∨
        (quadCharOne m hm1 n).re = -1) := by
  rw [quadCharOne_apply_nat]
  rcases jacobiSym.trichotomy (n : ℤ) m with h | h | h <;> simp [h]

private lemma quadCharOne_isPrimitive {m : ℕ} (hm : 1 < m) (hm1 : m % 4 = 1)
    (hsq : Squarefree m) :
    (quadCharOne m hm1).IsPrimitive := by
  let _ : NeZero m := ⟨by omega⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := (quadCharOne m hm1).conductor_dvd_level
  by_contra hne
  have hlt : (quadCharOne m hm1).conductor < m :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 < t := by nlinarith
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpt : p ∣ t := Nat.minFac_dvd t
  have hp_dvd : p ∣ m := dvd_trans hpt ⟨(quadCharOne m hm1).conductor, by linarith⟩
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hp_dvd; obtain ⟨k, hk⟩ := hp_dvd; omega
  have hdiv_dvd : m / p ∣ m := Nat.div_dvd_of_dvd hp_dvd
  have hcdvd : (quadCharOne m hm1).conductor ∣ m / p := by
    obtain ⟨t', ht'⟩ := hpt
    refine ⟨t', ?_⟩
    have hmul : (m / p) * p = m := Nat.div_mul_cancel hp_dvd
    have : (m / p) * p = ((quadCharOne m hm1).conductor * t') * p := by
      calc (m / p) * p = m := hmul
        _ = (quadCharOne m hm1).conductor * t := ht
        _ = (quadCharOne m hm1).conductor * (p * t') := by rw [ht']
        _ = ((quadCharOne m hm1).conductor * t') * p := by ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hfac : (quadCharOne m hm1).FactorsThrough (m / p) :=
    DirichletCharacter.FactorsThrough.mono (χ := quadCharOne m hm1)
      (quadCharOne m hm1).factorsThrough_conductor hcdvd hdiv_dvd
  have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  let _ : NeZero (m / p) := ⟨by omega⟩
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdiv_dvd).mp hfac
  obtain ⟨r, hr⟩ := hp_dvd
  have hr_pos : 0 < r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr; omega
  let _ : NeZero r := ⟨hr_pos.ne'⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcop_pr : Nat.Coprime p r := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpr
    have hpp : p * p ∣ m := by rw [hr]; exact mul_dvd_mul_left p hpr
    exact hp.not_isUnit (hsq p hpp)
  obtain ⟨a, ha_pos, ha_lt, ha_nr⟩ := exists_nonresidue_prime hp hp2
  let e := ZMod.chineseRemainder hcop_pr
  let _ : NeZero (p * r) := ⟨mul_ne_zero hp.ne_zero hr_pos.ne'⟩
  let xZ : ZMod (p * r) := e.symm ((a : ZMod p), 1)
  let x : ℕ := xZ.val
  have hxp : (x : ZMod p) = (a : ZMod p) := by
    have h1 : (e xZ).1 = (a : ZMod p) := by simp [xZ]
    have h2 : (xZ.cast : ZMod p) = (a : ZMod p) := by simpa [e, ZMod.chineseRemainder] using h1
    rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_right p r)] at h2
    exact h2
  have hxr : (x : ZMod r) = 1 := by
    have h1 : (e xZ).2 = 1 := by simp [xZ]
    have h2 : (xZ.cast : ZMod r) = 1 := by simpa [e, ZMod.chineseRemainder] using h1
    rw [← ZMod.natCast_zmod_val xZ, ZMod.cast_natCast (dvd_mul_left r p)] at h2
    exact h2
  have hdiv_eq : m / p = r := by rw [hr, Nat.mul_div_cancel_left _ hp.pos]
  have hx_cop : Nat.Coprime x m := by
    rw [hr]
    refine Nat.Coprime.mul_right ?_ ?_
    · have hcop_ap : Nat.Coprime a p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro hd; have := Nat.le_of_dvd ha_pos hd; omega
      have hu : IsUnit ((x : ℕ) : ZMod p) := by
        rw [hxp]; exact (ZMod.isUnit_iff_coprime a p).mpr hcop_ap
      exact (ZMod.isUnit_iff_coprime x p).mp hu
    · have hu : IsUnit ((x : ℕ) : ZMod r) := by rw [hxr]; exact isUnit_one
      exact (ZMod.isUnit_iff_coprime x r).mp hu
  have hx_mod_div : (x : ZMod (m / p)) = 1 := by rw [hdiv_eq]; exact hxr
  have hx_unit : IsUnit (x : ZMod m) := (ZMod.isUnit_iff_coprime x m).mpr hx_cop
  have hmem : hx_unit.unit ∈ (ZMod.unitsMap hdiv_dvd).ker := by
    rw [MonoidHom.mem_ker]
    ext
    simpa [ZMod.unitsMap_def, hx_unit.unit_spec] using hx_mod_div
  have h1 := hker hmem
  rw [MonoidHom.mem_ker] at h1
  have hval1 : quadCharOne m hm1 (x : ZMod m) = 1 := by
    have := congrArg Units.val h1
    simpa [hx_unit.unit_spec] using this
  have hval2 : quadCharOne m hm1 (x : ZMod m) = -1 := by
    rw [quadCharOne_apply_nat, hr, jacobiSym.mul_right]
    have hJp : jacobiSym (x : ℤ) p = -1 := by
      have hmod : (x : ℤ) % (p : ℤ) = (a : ℤ) % (p : ℤ) := by
        exact_mod_cast (ZMod.natCast_eq_natCast_iff x a p).mp hxp
      rw [jacobiSym.mod_left' hmod, ha_nr]
    have hJr : jacobiSym (x : ℤ) r = 1 := by
      have hmod : (x : ℤ) % (r : ℤ) = (1 : ℤ) % (r : ℤ) := by
        exact_mod_cast (ZMod.natCast_eq_natCast_iff x 1 r).mp (by simpa using hxr)
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
    rw [hJp, hJr]; norm_num
  rw [hval1] at hval2
  norm_num at hval2

/- Ideal norm counting for any real quadratic field Qsqrtd d -/

private lemma ideal_norm_mul_coprime (K : Type) [Field K] [NumberField K]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    Nat.card {I : Ideal (𝓞 K) // I.absNorm = m * n} =
      Nat.card {I : Ideal (𝓞 K) // I.absNorm = m} *
      Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} := by
  classical
  have hbez : (Ideal.span {(m : 𝓞 K)}) ⊔ (Ideal.span {(n : 𝓞 K)}) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h
    have h1 : (1 : 𝓞 K) = ((Nat.gcdA m n : ℤ) : 𝓞 K) * (m : 𝓞 K) +
        ((Nat.gcdB m n : ℤ) : 𝓞 K) * (n : 𝓞 K) := by
      have h' : (1 : ℤ) = (Nat.gcdA m n : ℤ) * (m : ℤ) + (Nat.gcdB m n : ℤ) * (n : ℤ) := by
        linear_combination h
      exact_mod_cast h'
    rw [h1]
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hsplit : ∀ I : Ideal (𝓞 K), I.absNorm = m * n →
      I = (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) ∧
      (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm = m ∧
      (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm = n := by
    intro I hI
    have hmn_mem : ((m * n : ℕ) : 𝓞 K) ∈ I := hI ▸ Ideal.absNorm_mem I
    have hAB_le : Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} ≤ I := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      simpa [Nat.cast_mul] using hmn_mem
    have hI_eq : I = (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) := by
      apply le_antisymm
      · calc I = I * ⊤ := (Ideal.mul_top I).symm
          _ = I * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by rw [hbez]
          _ = I * Ideal.span {(m : 𝓞 K)} ⊔ I * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup ..
          _ ≤ (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) := by
              refine sup_le ?_ ?_
              · calc I * Ideal.span {(m : 𝓞 K)} = Ideal.span {(m : 𝓞 K)} * I := mul_comm ..
                  _ ≤ (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) :=
                    Ideal.mul_mono le_sup_right le_sup_left
              · exact Ideal.mul_mono le_sup_left le_sup_right
      · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ hAB_le)
        · exact Ideal.mul_le_left
        · exact Ideal.mul_le_left
        · exact Ideal.mul_le_right
    have hnorm_prod : (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm *
        (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm = m * n := by
      rw [← map_mul, ← hI_eq, hI]
    have hdvd_m : (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm ∣ m ^ Module.finrank ℚ K := by
      have hle : Ideal.span {(m : 𝓞 K)} ≤ I ⊔ Ideal.span {(m : 𝓞 K)} := le_sup_right
      have hd := Ideal.absNorm_dvd_absNorm_of_le hle
      rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
    have hdvd_n : (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm ∣ n ^ Module.finrank ℚ K := by
      have hle : Ideal.span {(n : 𝓞 K)} ≤ I ⊔ Ideal.span {(n : 𝓞 K)} := le_sup_right
      have hd := Ideal.absNorm_dvd_absNorm_of_le hle
      rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
    have hcop_an : Nat.Coprime (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm n :=
      (hcop.pow_left _).coprime_dvd_left hdvd_m
    have hcop_bm : Nat.Coprime (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm m :=
      (hcop.symm.pow_left _).coprime_dvd_left hdvd_n
    have ha_dvd : (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm ∣ m :=
      hcop_an.dvd_of_dvd_mul_right ⟨_, hnorm_prod.symm⟩
    have hb_dvd : (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm ∣ n :=
      hcop_bm.dvd_of_dvd_mul_left ⟨(I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm, by rw [← hnorm_prod, mul_comm]⟩
    have ha_le : (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm ≤ m := Nat.le_of_dvd (by omega) ha_dvd
    have hb_le : (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm ≤ n := Nat.le_of_dvd (by omega) hb_dvd
    have ha_eq : (I ⊔ Ideal.span {(m : 𝓞 K)}).absNorm = m := by nlinarith
    have hb_eq : (I ⊔ Ideal.span {(n : 𝓞 K)}).absNorm = n := by nlinarith
    exact ⟨hI_eq, ha_eq, hb_eq⟩
  have hrecomb : ∀ (I₁ I₂ : Ideal (𝓞 K)), I₁.absNorm = m → I₂.absNorm = n →
      (I₁ * I₂) ⊔ Ideal.span {(m : 𝓞 K)} = I₁ ∧ (I₁ * I₂) ⊔ Ideal.span {(n : 𝓞 K)} = I₂ := by
    intro I₁ I₂ h1 h2
    have hm1 : (m : 𝓞 K) ∈ I₁ := h1 ▸ Ideal.absNorm_mem I₁
    have hn2 : (n : 𝓞 K) ∈ I₂ := h2 ▸ Ideal.absNorm_mem I₂
    have hspan_m : Ideal.span {(m : 𝓞 K)} ≤ I₁ := (Ideal.span_singleton_le_iff_mem _).mpr hm1
    have hspan_n : Ideal.span {(n : 𝓞 K)} ≤ I₂ := (Ideal.span_singleton_le_iff_mem _).mpr hn2
    constructor
    · apply le_antisymm
      · exact sup_le Ideal.mul_le_left hspan_m
      · calc I₁ = I₁ * ⊤ := (Ideal.mul_top I₁).symm
          _ = I₁ * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by rw [hbez]
          _ = I₁ * Ideal.span {(m : 𝓞 K)} ⊔ I₁ * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup ..
          _ ≤ (I₁ * I₂) ⊔ Ideal.span {(m : 𝓞 K)} := sup_le
              (Ideal.mul_le_right.trans le_sup_right)
              ((Ideal.mul_mono_right hspan_n).trans le_sup_left)
    · apply le_antisymm
      · exact sup_le Ideal.mul_le_right hspan_n
      · calc I₂ = I₂ * ⊤ := (Ideal.mul_top I₂).symm
          _ = I₂ * (Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)}) := by rw [hbez]
          _ = I₂ * Ideal.span {(m : 𝓞 K)} ⊔ I₂ * Ideal.span {(n : 𝓞 K)} := Ideal.mul_sup ..
          _ ≤ (I₁ * I₂) ⊔ Ideal.span {(n : 𝓞 K)} := sup_le
              ((by rw [mul_comm I₂]; exact Ideal.mul_mono_left hspan_m : I₂ * Ideal.span {(m : 𝓞 K)} ≤ I₁ * I₂).trans le_sup_left)
              (Ideal.mul_le_right.trans le_sup_right)
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ =>
        (⟨I ⊔ Ideal.span {(m : 𝓞 K)}, (hsplit I hI).2.1⟩,
         ⟨I ⊔ Ideal.span {(n : 𝓞 K)}, (hsplit I hI).2.2⟩)
      invFun := fun ⟨⟨I₁, h1⟩, ⟨I₂, h2⟩⟩ =>
        ⟨I₁ * I₂, by rw [map_mul, h1, h2]⟩
      left_inv := fun ⟨I, hI⟩ => Subtype.ext (hsplit I hI).1.symm
      right_inv := fun ⟨⟨I₁, h1⟩, ⟨I₂, h2⟩⟩ => by
        ext1
        · exact Subtype.ext (hrecomb I₁ I₂ h1 h2).1
        · exact Subtype.ext (hrecomb I₁ I₂ h1 h2).2 }

private lemma prime_ideal_norm_card {K : Type} [Field K] [NumberField K] {a b : ℤ}
    (j : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 K) {p : ℕ} (hp : p.Prime) :
    Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} =
      Nat.card {r : ZMod p // r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0} := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have h1re : (1 : QuadraticAlgebra ℤ a b).re = 1 := rfl
  have h1im : (1 : QuadraticAlgebra ℤ a b).im = 0 := rfl
  have h0re : (0 : QuadraticAlgebra ℤ a b).re = 0 := rfl
  have h0im : (0 : QuadraticAlgebra ℤ a b).im = 0 := rfl
  have homre : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b).re = 0 := rfl
  have homim : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b).im = 1 := rfl
  have hnat_q : ∀ k : ℕ, ((k : QuadraticAlgebra ℤ a b)).re = (k : ℤ) ∧
      ((k : QuadraticAlgebra ℤ a b)).im = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      simp [ih.1, ih.2, h1re, h1im]
  have hint_q : ∀ k : ℤ, ((k : QuadraticAlgebra ℤ a b)).re = k ∧
      ((k : QuadraticAlgebra ℤ a b)).im = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one]
      simp [ih.1, ih.2, h1re, h1im]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one]
      simp [ih.1, ih.2, h1re, h1im]
  let mkHom (r : ZMod p) (hr : r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0) :
      QuadraticAlgebra ℤ a b →+* ZMod p :=
    { toFun := fun z => (z.re : ZMod p) + (z.im : ZMod p) * r
      map_one' := by simp [h1re, h1im]
      map_zero' := by simp [h0re, h0im]
      map_add' := fun x y => by simp; ring
      map_mul' := fun x y => by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul]
        have hr2 : r ^ 2 = (b : ZMod p) * r + (a : ZMod p) := by linear_combination hr
        linear_combination -(x.im : ZMod p) * (y.im : ZMod p) * hr2 }
  let mkIdeal (r : ZMod p) (hr : r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0) : Ideal (𝓞 K) :=
    RingHom.ker ((mkHom r hr).comp j.symm.toRingHom)
  have hmkIdeal_norm (r : ZMod p) (hr : r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0) :
      (mkIdeal r hr).absNorm = p := by
    let f := (mkHom r hr).comp j.symm.toRingHom
    have hsur : Function.Surjective f := fun z => ⟨(z.val : 𝓞 K), by
      change (mkHom r hr) (j.symm (z.val : 𝓞 K)) = z
      rw [map_natCast]
      simp [mkHom, (hnat_q z.val).1, (hnat_q z.val).2]⟩
    exact (Nat.card_congr (f.quotientKerEquivOfSurjective hsur).toEquiv).trans
      (by simp [Nat.card_eq_fintype_card])
  have hprime_quot : ∀ (P : Ideal (𝓞 K)), P.absNorm = p →
      ∃ f : 𝓞 K →+* ZMod p, ∀ z, f z = 0 ↔ z ∈ P := by
    intro P hP
    letI := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ P)
    let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [← Nat.card_eq_fintype_card]; exact hP)
    refine ⟨u.symm.toRingHom.comp (Ideal.Quotient.mk P), fun z => ?_⟩
    change u.symm (Ideal.Quotient.mk P z) = 0 ↔ _
    rw [map_eq_zero_iff _ u.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hcoord : ∀ (f : 𝓞 K →+* ZMod p) (z : QuadraticAlgebra ℤ a b),
      f (j z) = (z.re : ZMod p) + (z.im : ZMod p) * f (j QuadraticAlgebra.omega) := by
    intro f z
    have hz : z = (z.re : QuadraticAlgebra ℤ a b) +
        (z.im : QuadraticAlgebra ℤ a b) * QuadraticAlgebra.omega := by
      ext
      · simp [(hint_q z.re).1, (hint_q z.im).1, (hint_q z.im).2, homre, homim]
      · simp [(hint_q z.re).2, (hint_q z.im).1, (hint_q z.im).2, homre, homim]
    conv_lhs => rw [hz]
    simp only [map_add, map_mul, map_intCast]
  have homega : ∀ (f : 𝓞 K →+* ZMod p),
      f (j QuadraticAlgebra.omega) ^ 2 - (b : ZMod p) * f (j QuadraticAlgebra.omega) - (a : ZMod p) = 0 := by
    intro f
    have hz : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b) ^ 2 -
        (b : QuadraticAlgebra ℤ a b) * QuadraticAlgebra.omega - (a : QuadraticAlgebra ℤ a b) = 0 := by
      ext
      · simp [pow_two, homre, homim, (hint_q b).1, (hint_q b).2, (hint_q a).1, h0re]
      · simp [pow_two, homre, homim, (hint_q b).1, (hint_q b).2, (hint_q a).2, h0im]
    have h0 := congrArg (fun x => f (j x)) hz
    simpa only [map_sub, map_pow, map_mul, map_intCast, map_zero] using h0
  refine (Nat.card_congr
    { toFun := fun ⟨r, hr⟩ => ⟨mkIdeal r hr, hmkIdeal_norm r hr⟩
      invFun := fun ⟨P, hP⟩ =>
        let f := (hprime_quot P hP).choose
        ⟨f (j QuadraticAlgebra.omega), homega f⟩
      left_inv := fun ⟨r, hr⟩ => by
        apply Subtype.ext
        set P := mkIdeal r hr
        have hP := hmkIdeal_norm r hr
        let f := (hprime_quot P hP).choose
        have hf := (hprime_quot P hP).choose_spec
        have hmem : j QuadraticAlgebra.omega - (r.val : 𝓞 K) ∈ P := by
          change (mkHom r hr) (j.symm (j QuadraticAlgebra.omega - (r.val : 𝓞 K))) = 0
          rw [map_sub, j.symm_apply_apply, map_natCast]
          simp only [mkHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, homre, homim,
            (hnat_q r.val).1, (hnat_q r.val).2, Int.cast_sub, Int.cast_zero, Int.cast_one,
            Int.cast_natCast, ZMod.natCast_zmod_val]
          ring
        have hf0 := (hf _).mpr hmem
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hf0
        exact hf0
      right_inv := fun ⟨P, hP⟩ => by
        apply Subtype.ext
        let f := (hprime_quot P hP).choose
        have hf := (hprime_quot P hP).choose_spec
        ext x
        obtain ⟨z, rfl⟩ := j.surjective x
        change (mkHom (f (j QuadraticAlgebra.omega)) (homega f)) (j.symm (j z)) = 0 ↔ j z ∈ P
        rw [j.symm_apply_apply]
        change (z.re : ZMod p) + (z.im : ZMod p) * f (j QuadraticAlgebra.omega) = 0 ↔ j z ∈ P
        rw [← hcoord f z, hf] }).symm

private lemma ideal_norm_prime_pow {K : Type} [Field K] [NumberField K]
    (hfr : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ,
      (Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 0 →
        Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e} = if 2 ∣ e then 1 else 0) ∧
      (Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 1 →
        Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e} = 1) ∧
      (Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 2 →
        Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e} = e + 1) := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  let Ip : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hIp_norm : Ip.absNorm = p ^ 2 := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hfr]
  have hprime_above : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ → p ∣ Q.absNorm →
      Q.absNorm = p ∨ Q = Ip := by
    intro Q hQ hQ0 hpQ
    letI : Q.IsMaximal := hQ.isMaximal hQ0
    obtain ⟨q, i, hipos, hqmem, hqprime, hqnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow (hqnorm ▸ hpQ))
    subst hpq
    have hle : Ip ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hqmem
    obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow hp).mp (hIp_norm ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
    interval_cases k
    · exact (hQ.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using heq))).elim
    · exact Or.inl (by simpa using heq)
    · exact Or.inr (SmallPrimes1140.of_le_same hle (hIp_norm.trans heq.symm)
        (by rw [heq]; exact hp2_pos.ne')).symm
  have hexists_pf : ∀ (e : ℕ) (I : Ideal (𝓞 K)), 1 ≤ e → I.absNorm = p ^ e →
      ∃ Q J : Ideal (𝓞 K), I = Q * J ∧ (Q.absNorm = p ∨ Q = Ip) := by
    intro e I he hI
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      rw [htop, Ideal.absNorm_top] at hI
      have := Nat.one_lt_pow (by omega : e ≠ 0) hp.one_lt
      omega
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hI
      exact (pow_ne_zero e hp.ne_zero) hI.symm
    obtain ⟨Q, hQmax, hIQ⟩ := Ideal.exists_le_maximal I hI_ne_top
    have hQ0 : Q ≠ ⊥ := fun h0 => hI_ne_bot (le_bot_iff.mp (h0 ▸ hIQ))
    have hQdvd : Q.absNorm ∣ p ^ e := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hIQ
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hQdvd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk_eq
      exact hQmax.ne_top (Ideal.absNorm_eq_one_iff.mp hk_eq)
    have hpQ : p ∣ Q.absNorm := by rw [hk_eq]; exact dvd_pow_self p (by omega)
    obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIQ
    exact ⟨Q, J, hIJ, hprime_above Q hQmax.isPrime hQ0 hpQ⟩
  have hfin_p : Finite {P : Ideal (𝓞 K) // P.absNorm = p} :=
    (Ideal.finite_setOfPred_absNorm_eq p).to_subtype
  have hmax_of_norm_p : ∀ P : Ideal (𝓞 K), P.absNorm = p → P.IsMaximal := by
    intro P hP
    letI := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ P)
    letI : Fact p.Prime := ⟨hp⟩
    let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [← Nat.card_eq_fintype_card]; exact hP)
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact u.symm.toMulEquiv.isField (Field.toIsField (ZMod p))
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro hc0
    have hnone : ∀ P : Ideal (𝓞 K), P.absNorm ≠ p := by
      intro P hP
      have hpos : 0 < Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} :=
        Nat.card_pos_iff.mpr ⟨⟨P, hP⟩, hfin_p⟩
      omega
    have hstruct : ∀ n : ℕ, ∀ I : Ideal (𝓞 K), I.absNorm = p ^ n → 2 ∣ n ∧ I = Ip ^ (n / 2) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro I hI
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨dvd_zero 2, ?_⟩
          rw [pow_zero] at hI
          simpa using Ideal.absNorm_eq_one_iff.mp hI
        · obtain ⟨Q, J, rfl, hQ | rfl⟩ := hexists_pf n I (by omega) hI
          · exact (hnone Q hQ).elim
          · rw [map_mul, hIp_norm] at hI
            have h2le : 2 ≤ n := by
              by_contra hlt
              have hn1 : n = 1 := by omega
              subst hn1; rw [pow_one] at hI
              have hJ0 : J.absNorm ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hI; exact hp.ne_zero hI.symm
              have hJ1 : 1 ≤ J.absNorm := Nat.pos_of_ne_zero hJ0
              have := hp.two_le
              nlinarith
            have hJnorm : J.absNorm = p ^ (n - 2) := by
              have hmul : p ^ 2 * J.absNorm = p ^ 2 * p ^ (n - 2) := by
                rw [hI, ← pow_add, show 2 + (n - 2) = n by omega]
              exact Nat.eq_of_mul_eq_mul_left hp2_pos hmul
            obtain ⟨hdvd, hJeq⟩ := ih (n - 2) (by omega) J hJnorm
            refine ⟨by obtain ⟨m, hm⟩ := hdvd; exact ⟨m + 1, by omega⟩, ?_⟩
            rw [hJeq, show n / 2 = (n - 2) / 2 + 1 by omega, pow_succ']
    by_cases h2 : 2 ∣ e
    · rw [if_pos h2]
      have hmem : (Ip ^ (e / 2)).absNorm = p ^ e := by
        rw [map_pow, hIp_norm, ← pow_mul, Nat.mul_div_cancel' h2]
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun ⟨I₁, h1⟩ ⟨I₂, h2'⟩ => Subtype.ext ((hstruct e I₁ h1).2.trans (hstruct e I₂ h2').2.symm)⟩,
        ⟨⟨Ip ^ (e / 2), hmem⟩⟩⟩
    · rw [if_neg h2]
      haveI : IsEmpty {I : Ideal (𝓞 K) // I.absNorm = p ^ e} :=
        ⟨fun ⟨I, hI⟩ => h2 (hstruct e I hI).1⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  · intro hc1
    obtain ⟨⟨P₀, hP₀_norm⟩, hP₀_uniq⟩ := (Nat.card_eq_one_iff_exists.mp hc1)
    have hP₀_eq : ∀ P : Ideal (𝓞 K), P.absNorm = p → P = P₀ :=
      fun P hP => congrArg Subtype.val (hP₀_uniq ⟨P, hP⟩)
    have hIp_eq : Ip = P₀ ^ 2 := by
      have hp_mem : (p : 𝓞 K) ∈ P₀ := hP₀_norm ▸ Ideal.absNorm_mem P₀
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem)
      have hQnorm : Q.absNorm = p := by
        have h1 : p * Q.absNorm = p * p := by
          calc p * Q.absNorm = P₀.absNorm * Q.absNorm := by rw [hP₀_norm]
            _ = (P₀ * Q).absNorm := (map_mul _ _ _).symm
            _ = Ip.absNorm := by rw [← hQ]
            _ = p * p := by rw [hIp_norm, sq]
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1
      dsimp [Ip]; rw [hQ, hP₀_eq Q hQnorm, sq]
    have hstruct : ∀ n : ℕ, ∀ I : Ideal (𝓞 K), I.absNorm = p ^ n → I = P₀ ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro I hI
        by_cases hn0 : n = 0
        · subst hn0; rw [pow_zero] at hI ⊢
          exact (Ideal.absNorm_eq_one_iff.mp hI).trans Ideal.one_eq_top.symm
        · obtain ⟨Q, J, rfl, hQ | rfl⟩ := hexists_pf n I (by omega) hI
          · rw [hP₀_eq Q hQ] at hI ⊢
            rw [map_mul, hP₀_norm] at hI
            have hJnorm : J.absNorm = p ^ (n - 1) := by
              have hmul : p * J.absNorm = p * p ^ (n - 1) := by
                rw [hI, ← pow_succ', show n - 1 + 1 = n by omega]
              exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
            rw [ih (n - 1) (by omega) J hJnorm, ← pow_succ', show n - 1 + 1 = n by omega]
          · rw [map_mul, hIp_norm] at hI
            have h2le : 2 ≤ n := by
              by_contra hlt
              have hn1 : n = 1 := by omega
              subst hn1; rw [pow_one] at hI
              have hJ0 : J.absNorm ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hI; exact hp.ne_zero hI.symm
              have hJ1 : 1 ≤ J.absNorm := Nat.pos_of_ne_zero hJ0
              have := hp.two_le; nlinarith
            have hJnorm : J.absNorm = p ^ (n - 2) := by
              have hmul : p ^ 2 * J.absNorm = p ^ 2 * p ^ (n - 2) := by
                rw [hI, ← pow_add, show 2 + (n - 2) = n by omega]
              exact Nat.eq_of_mul_eq_mul_left hp2_pos hmul
            rw [hIp_eq, ih (n - 2) (by omega) J hJnorm, ← pow_add, show 2 + (n - 2) = n by omega]
    have hmem : (P₀ ^ e).absNorm = p ^ e := by rw [map_pow, hP₀_norm]
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun ⟨I₁, h1⟩ ⟨I₂, h2'⟩ => Subtype.ext ((hstruct e I₁ h1).trans (hstruct e I₂ h2').symm)⟩,
      ⟨⟨P₀ ^ e, hmem⟩⟩⟩
  · intro hc2
    obtain ⟨⟨P₁, hP₁_norm⟩, ⟨P₂, hP₂_norm⟩, hPne_sub, hP_univ⟩ := Nat.card_eq_two_iff.mp hc2
    have hPne : P₁ ≠ P₂ := fun h => hPne_sub (Subtype.ext h)
    have hP_cases : ∀ P : Ideal (𝓞 K), P.absNorm = p → P = P₁ ∨ P = P₂ := by
      intro P hP
      have hmem : (⟨P, hP⟩ : {P : Ideal (𝓞 K) // P.absNorm = p}) ∈
          ({⟨P₁, hP₁_norm⟩, ⟨P₂, hP₂_norm⟩} : Set _) := by
        rw [hP_univ]; trivial
      rcases hmem with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    have hP₁_max : P₁.IsMaximal := hmax_of_norm_p P₁ hP₁_norm
    have hP₂_max : P₂.IsMaximal := hmax_of_norm_p P₂ hP₂_norm
    have hcop_P : IsCoprime P₁ P₂ := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      have h1 : P₁ = P₁ ⊔ P₂ := hP₁_max.eq_of_le hne_top le_sup_left
      have h2le1 : P₂ ≤ P₁ := le_sup_right.trans h1.ge
      exact hPne (hP₂_max.eq_of_le hP₁_max.ne_top h2le1).symm
    have hIp_eq : Ip = P₁ * P₂ := by
      have h1 : Ip ≤ P₁ := (Ideal.span_singleton_le_iff_mem _).mpr (hP₁_norm ▸ Ideal.absNorm_mem P₁)
      have h2 : Ip ≤ P₂ := (Ideal.span_singleton_le_iff_mem _).mpr (hP₂_norm ▸ Ideal.absNorm_mem P₂)
      have hle : Ip ≤ P₁ * P₂ := by
        rw [Ideal.mul_eq_inf_of_isCoprime hcop_P]
        exact le_inf h1 h2
      have hnorm : (P₁ * P₂).absNorm = p ^ 2 := by rw [map_mul, hP₁_norm, hP₂_norm, sq]
      exact SmallPrimes1140.of_le_same hle (hIp_norm.trans hnorm.symm) (by rw [hnorm]; exact hp2_pos.ne')
    have hsurj : ∀ n : ℕ, ∀ I : Ideal (𝓞 K), I.absNorm = p ^ n →
        ∃ k : ℕ, k ≤ n ∧ I = P₁ ^ k * P₂ ^ (n - k) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro I hI
        by_cases hn0 : n = 0
        · subst hn0; rw [pow_zero] at hI
          exact ⟨0, le_rfl, by simpa using Ideal.absNorm_eq_one_iff.mp hI⟩
        · obtain ⟨Q, J, rfl, hQ | rfl⟩ := hexists_pf n I (by omega) hI
          · rcases hP_cases Q hQ with rfl | rfl
            · rw [map_mul, hP₁_norm] at hI
              have hJnorm : J.absNorm = p ^ (n - 1) := by
                have hmul : p * J.absNorm = p * p ^ (n - 1) := by
                  rw [hI, ← pow_succ', show n - 1 + 1 = n by omega]
                exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
              obtain ⟨k, hk, hJeq⟩ := ih (n - 1) (by omega) J hJnorm
              refine ⟨k + 1, by omega, ?_⟩
              rw [hJeq, show n - (k + 1) = n - 1 - k by omega, pow_succ', mul_assoc]
            · rw [map_mul, hP₂_norm] at hI
              have hJnorm : J.absNorm = p ^ (n - 1) := by
                have hmul : p * J.absNorm = p * p ^ (n - 1) := by
                  rw [hI, ← pow_succ', show n - 1 + 1 = n by omega]
                exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
              obtain ⟨k, hk, hJeq⟩ := ih (n - 1) (by omega) J hJnorm
              refine ⟨k, by omega, ?_⟩
              rw [hJeq, show n - k = (n - 1 - k) + 1 by omega, pow_succ', mul_left_comm]
          · rw [map_mul, hIp_norm] at hI
            have h2le : 2 ≤ n := by
              by_contra hlt
              have hn1 : n = 1 := by omega
              subst hn1; rw [pow_one] at hI
              have hJ0 : J.absNorm ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hI; exact hp.ne_zero hI.symm
              have hJ1 : 1 ≤ J.absNorm := Nat.pos_of_ne_zero hJ0
              have := hp.two_le; nlinarith
            have hJnorm : J.absNorm = p ^ (n - 2) := by
              have hmul : p ^ 2 * J.absNorm = p ^ 2 * p ^ (n - 2) := by
                rw [hI, ← pow_add, show 2 + (n - 2) = n by omega]
              exact Nat.eq_of_mul_eq_mul_left hp2_pos hmul
            obtain ⟨k, hk, hJeq⟩ := ih (n - 2) (by omega) J hJnorm
            refine ⟨k + 1, by omega, ?_⟩
            rw [hIp_eq, hJeq, show n - (k + 1) = (n - 2 - k) + 1 by omega, pow_succ', pow_succ']
            exact mul_mul_mul_comm P₁ P₂ (P₁ ^ k) (P₂ ^ (n - 2 - k))
    have hP₁_ne0 : P₁ ≠ 0 := by
      intro h0; rw [show P₁ = ⊥ from h0, Ideal.absNorm_bot] at hP₁_norm; exact hp.ne_zero hP₁_norm.symm
    have hP₂_ne0 : P₂ ≠ 0 := by
      intro h0; rw [show P₂ = ⊥ from h0, Ideal.absNorm_bot] at hP₂_norm; exact hp.ne_zero hP₂_norm.symm
    have hinj : Function.Injective (fun k : Fin (e + 1) =>
        (⟨P₁ ^ k.val * P₂ ^ (e - k.val), by
          rw [map_mul, map_pow, map_pow, hP₁_norm, hP₂_norm, ← pow_add,
            show k.val + (e - k.val) = e by omega]⟩ : {I : Ideal (𝓞 K) // I.absNorm = p ^ e})) := by
      intro a b hab
      have heq : P₁ ^ a.val * P₂ ^ (e - a.val) = P₁ ^ b.val * P₂ ^ (e - b.val) :=
        congrArg Subtype.val hab
      by_contra hne
      have hwlog : ∀ u v : ℕ, u < v → v ≤ e → P₁ ^ u * P₂ ^ (e - u) = P₁ ^ v * P₂ ^ (e - v) → False := by
        intro u v huv hv h
        have hcommon_ne0 : P₁ ^ u * P₂ ^ (e - v) ≠ 0 :=
          mul_ne_zero (pow_ne_zero u hP₁_ne0) (pow_ne_zero (e - v) hP₂_ne0)
        have hfac : (P₁ ^ u * P₂ ^ (e - v)) * P₂ ^ (v - u) =
            (P₁ ^ u * P₂ ^ (e - v)) * P₁ ^ (v - u) := by
          have h1 : P₁ ^ u * P₂ ^ (e - v) * P₂ ^ (v - u) = P₁ ^ u * P₂ ^ (e - u) := by
            rw [mul_assoc, ← pow_add, show e - v + (v - u) = e - u by omega]
          have h2 : P₁ ^ u * P₂ ^ (e - v) * P₁ ^ (v - u) = P₁ ^ v * P₂ ^ (e - v) := by
            calc P₁ ^ u * P₂ ^ (e - v) * P₁ ^ (v - u)
                = (P₁ ^ u * P₁ ^ (v - u)) * P₂ ^ (e - v) := mul_right_comm _ _ _
              _ = P₁ ^ v * P₂ ^ (e - v) := by rw [← pow_add, show u + (v - u) = v by omega]
          rw [h1, h2, h]
        have hpow_eq : P₂ ^ (v - u) = P₁ ^ (v - u) := mul_left_cancel₀ hcommon_ne0 hfac
        have hle : P₂ ^ (v - u) ≤ P₁ := by
          rw [hpow_eq]
          exact Ideal.pow_le_self (by omega : v - u ≠ 0)
        have hP₂_le_P₁ : P₂ ≤ P₁ := hP₁_max.isPrime.le_of_pow_le hle
        exact hPne (hP₂_max.eq_of_le hP₁_max.ne_top hP₂_le_P₁).symm
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hwlog a.val b.val hlt (by omega) heq
      · exact hwlog b.val a.val hgt (by omega) heq.symm
    let eqv : Fin (e + 1) ≃ {I : Ideal (𝓞 K) // I.absNorm = p ^ e} :=
      Equiv.ofBijective _ ⟨hinj, fun ⟨I, hI⟩ => by
        obtain ⟨k, hk, hIeq⟩ := hsurj e I hI
        exact ⟨⟨k, by omega⟩, Subtype.ext hIeq.symm⟩⟩
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma quad_roots_card_mod2 {a b : ℤ} :
    (b % 2 = 0 → Nat.card {r : ZMod 2 // r ^ 2 - (b : ZMod 2) * r - (a : ZMod 2) = 0} = 1) ∧
    (b % 2 = 1 → a % 2 = 0 →
      Nat.card {r : ZMod 2 // r ^ 2 - (b : ZMod 2) * r - (a : ZMod 2) = 0} = 2) ∧
    (b % 2 = 1 → a % 2 = 1 →
      Nat.card {r : ZMod 2 // r ^ 2 - (b : ZMod 2) * r - (a : ZMod 2) = 0} = 0) := by
  have hb0 : b % 2 = 0 → (b : ZMod 2) = 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  have hb1 : b % 2 = 1 → (b : ZMod 2) = 1 := fun h => by
    have : ((b - 1 : ℤ) : ZMod 2) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    push_cast at this; exact sub_eq_zero.mp this
  have ha0 : a % 2 = 0 → (a : ZMod 2) = 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  have ha1 : a % 2 = 1 → (a : ZMod 2) = 1 := fun h => by
    have : ((a - 1 : ℤ) : ZMod 2) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
    push_cast at this; exact sub_eq_zero.mp this
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [hb0 h]
    by_cases ha : a % 2 = 0
    · rw [ha0 ha]; rw [Nat.card_eq_fintype_card]; decide
    · rw [ha1 (by omega)]; rw [Nat.card_eq_fintype_card]; decide
  · rw [hb1 h1, ha0 h2, Nat.card_eq_fintype_card]; decide
  · rw [hb1 h1, ha1 h2, Nat.card_eq_fintype_card]; decide

private lemma quad_roots_card_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) :
    let D : ℤ := b ^ 2 + 4 * a
    let _ : Fact p.Prime := ⟨hp⟩
    (legendreSym p D = 0 →
      Nat.card {r : ZMod p // r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0} = 1) ∧
    (legendreSym p D = 1 →
      Nat.card {r : ZMod p // r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0} = 2) ∧
    (legendreSym p D = -1 →
      Nat.card {r : ZMod p // r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0} = 0) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  set D : ℤ := b ^ 2 + 4 * a
  have h2ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := (Nat.dvd_prime Nat.prime_two).mp hd
    rcases this with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hsq_equiv : {r : ZMod p // r ^ 2 - (b : ZMod p) * r - (a : ZMod p) = 0} ≃
      {u : ZMod p // u ^ 2 = (D : ZMod p)} :=
    { toFun := fun ⟨r, hr⟩ => ⟨2 * r - (b : ZMod p), by
        have hD : (D : ZMod p) = (b : ZMod p) ^ 2 + 4 * (a : ZMod p) := by
          dsimp [D]; push_cast; rfl
        rw [hD]; linear_combination 4 * hr⟩
      invFun := fun ⟨u, hu⟩ => ⟨(u + (b : ZMod p)) / 2, by
        have hD : (D : ZMod p) = (b : ZMod p) ^ 2 + 4 * (a : ZMod p) := by
          dsimp [D]; push_cast; rfl
        rw [hD] at hu
        have h4ne : (4 : ZMod p) ≠ 0 := by
          have : (4 : ZMod p) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2ne h2ne
        apply mul_left_cancel₀ h4ne
        have : 4 * (((u + (b : ZMod p)) / 2) ^ 2 - (b : ZMod p) * ((u + (b : ZMod p)) / 2) -
            (a : ZMod p)) = u ^ 2 - ((b : ZMod p) ^ 2 + 4 * (a : ZMod p)) := by
          field_simp [h2ne]; ring
        rw [this, mul_zero]; linear_combination hu⟩
      left_inv := fun ⟨r, _⟩ => by apply Subtype.ext; field_simp [h2ne]; ring
      right_inv := fun ⟨u, _⟩ => by apply Subtype.ext; field_simp [h2ne]; ring }
  dsimp only
  rw [Nat.card_congr hsq_equiv]
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun hm1 => ?_⟩
  · have hD0 : (D : ZMod p) = 0 := (legendreSym.eq_zero_iff p D).mp h0
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ => by
        rw [hD0] at hu₁ hu₂
        exact Subtype.ext ((sq_eq_zero_iff.mp hu₁).trans (sq_eq_zero_iff.mp hu₂).symm)⟩,
      ⟨⟨0, by simp [hD0]⟩⟩⟩
  · have hDne : (D : ZMod p) ≠ 0 := by
      intro h0; rw [(legendreSym.eq_zero_iff p D).mpr h0] at h1; norm_num at h1
    have hDsq : IsSquare (D : ZMod p) := (legendreSym.eq_one_iff p hDne).mp h1
    obtain ⟨s, hs⟩ := hDsq
    have hs2 : s ^ 2 = (D : ZMod p) := by rw [sq]; exact hs.symm
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hs2; exact hDne hs2.symm
    have hs_ne_neg : s ≠ -s := by
      intro h
      have : (2 : ZMod p) * s = 0 := by linear_combination h
      exact (mul_ne_zero h2ne hs_ne0) this
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨s, hs2⟩, ⟨-s, by simp [hs2]⟩, fun h => hs_ne_neg (congrArg Subtype.val h), ?_⟩
    ext ⟨u, hu⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hs2.symm)
  · have hDnsq : ¬ IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hm1
    haveI : IsEmpty {u : ZMod p // u ^ 2 = (D : ZMod p)} :=
      ⟨fun ⟨u, hu⟩ => hDnsq ⟨u, by rw [← sq]; exact hu.symm⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private def fundDiscNat (d : ℕ) : ℕ := if d % 4 = 1 then d else 4 * d

private def fundChar (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ (fundDiscNat d) :=
  if h : d % 4 = 1 then
    (show d = fundDiscNat d by unfold fundDiscNat; rw [if_pos h]) ▸ quadCharOne d h
  else
    (show 4 * d = fundDiscNat d by unfold fundDiscNat; rw [if_neg h]) ▸ quadChar d (by omega)

private lemma fundChar_cast_prop {N₁ N₂ : ℕ} (h : N₁ = N₂) (χ : DirichletCharacter ℂ N₁)
    (P : ∀ (N : ℕ), DirichletCharacter ℂ N → Prop) (hP : P N₁ χ) :
    P N₂ (h ▸ χ) := by
  subst h; exact hP

private lemma fundChar_spec (d : ℕ) (hd : 1 < d) (hsq : Squarefree d) :
    let D := fundDiscNat d
    let _ : NeZero D := ⟨by unfold D fundDiscNat; split_ifs <;> omega⟩
    let χ := fundChar d hd
    χ.IsPrimitive ∧
    (∀ n : ℕ, χ (n : ZMod D) = ((χ (n : ZMod D)).re : ℂ) ∧
      ((χ (n : ZMod D)).re = 0 ∨ (χ (n : ZMod D)).re = 1 ∨ (χ (n : ZMod D)).re = -1)) ∧
    (∀ (p : ℕ) (hp : p.Prime),
      (p = 2 → if d % 4 = 1 then
        (d % 8 = 1 → chiRe χ 2 = 1) ∧ (d % 8 = 5 → chiRe χ 2 = -1)
        else chiRe χ 2 = 0) ∧
      (p ≠ 2 →
        let _ : Fact p.Prime := ⟨hp⟩
        chiRe χ p = (legendreSym p (d : ℤ) : ℝ))) := by
  let P : ∀ (D : ℕ), DirichletCharacter ℂ D → Prop := fun D χ =>
    ∀ (hNe : NeZero D),
      letI := hNe
      χ.IsPrimitive ∧
      (∀ n : ℕ, χ (n : ZMod D) = ((χ (n : ZMod D)).re : ℂ) ∧
        ((χ (n : ZMod D)).re = 0 ∨ (χ (n : ZMod D)).re = 1 ∨ (χ (n : ZMod D)).re = -1)) ∧
      (∀ (p : ℕ) (hp : p.Prime),
        (p = 2 → if d % 4 = 1 then
          (d % 8 = 1 → chiRe χ 2 = 1) ∧ (d % 8 = 5 → chiRe χ 2 = -1)
          else chiRe χ 2 = 0) ∧
        (p ≠ 2 →
          let _ : Fact p.Prime := ⟨hp⟩
          chiRe χ p = (legendreSym p (d : ℤ) : ℝ)))
  have hmain : P (fundDiscNat d) (fundChar d hd) := by
    have hd_mod : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
      have hnd : ¬ (4 : ℕ) ∣ d := by
        intro h4
        have h22 : 2 * 2 ∣ d := by simpa using h4
        exact Nat.prime_two.not_isUnit (hsq 2 h22)
      omega
    by_cases h1 : d % 4 = 1
    · unfold fundChar; rw [dif_pos h1]
      refine fundChar_cast_prop (show d = fundDiscNat d by unfold fundDiscNat; rw [if_pos h1])
        (quadCharOne d h1) P ?_
      intro hNe; letI := hNe
      refine ⟨quadCharOne_isPrimitive hd h1 hsq, quadCharOne_isReal h1,
        fun p hp => ⟨fun hp2 => ?_, fun hp2 => ?_⟩⟩
      · subst hp2
        rw [if_pos h1]
        constructor
        · intro hd8
          unfold chiRe
          rw [quadCharOne_apply_nat, Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
            ZMod.χ₈_nat_mod_eight, hd8]
          have hχ8 : ZMod.χ₈ (1 : ℕ) = 1 := by decide
          rw [hχ8]; simp
        · intro hd8
          unfold chiRe
          rw [quadCharOne_apply_nat, Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
            ZMod.χ₈_nat_mod_eight, hd8]
          have hχ8 : ZMod.χ₈ (5 : ℕ) = -1 := by decide
          rw [hχ8]; simp
      · letI : Fact p.Prime := ⟨hp⟩
        unfold chiRe
        rw [quadCharOne_apply_nat, jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two hp2) h1,
          ← jacobiSym.legendreSym.to_jacobiSym]
        simp
    · unfold fundChar; rw [dif_neg h1]
      refine fundChar_cast_prop (show 4 * d = fundDiscNat d by unfold fundDiscNat; rw [if_neg h1])
        (quadChar d (by omega)) P ?_
      intro hNe; letI := hNe
      have hprim : (quadChar d (by omega)).IsPrimitive := by
        rcases hd_mod with h | h | h
        · exact (h1 h).elim
        · exact quadChar_isPrimitive (by omega) h hsq
        · exact quadChar_isPrimitive_mod3 (by omega) h hsq
      refine ⟨hprim, quadChar_isReal (by omega), fun p hp => ⟨fun hp2 => ?_, fun hp2 => ?_⟩⟩
      · subst hp2; rw [if_neg h1]; unfold chiRe; rw [quadChar_apply_nat]; simp
      · letI : Fact p.Prime := ⟨hp⟩
        unfold chiRe
        rw [quadChar_apply_nat]
        have hp_odd : p % 2 ≠ 0 := by
          rcases hp.eq_two_or_odd with rfl | ho
          · exact (hp2 rfl).elim
          · omega
        simp only [hp_odd, ↓reduceIte, ← jacobiSym.legendreSym.to_jacobiSym]
        simp
  exact hmain ⟨by unfold fundDiscNat; split_ifs <;> omega⟩

private lemma dedekindZeta_residue_eq_Lval (d : ℕ) (hd : 1 < d) (hsq : Squarefree d)
    [Fact (Squarefree (d : ℤ))] [Fact ((d : ℤ) ≠ 1)] :
    NumberField.dedekindZeta_residue (Qsqrtd ((d : ℤ) : ℚ)) =
      Lval (chiRe (fundChar d hd)) 1 := by
  classical
  let K := Qsqrtd ((d : ℤ) : ℚ)
  let D := fundDiscNat d
  have hD_gt1 : 1 < D := by unfold D fundDiscNat; split_ifs <;> omega
  let _ : NeZero D := ⟨by omega⟩
  let χ := fundChar d hd
  obtain ⟨hprim, hreal, hprime_vals⟩ := fundChar_spec d hd hsq
  have hfr : Module.finrank ℚ K = 2 := Qsqrtd.finrank_ratAlgebra_eq_two ((d : ℤ) : ℚ)
  have hcard_eq : ∀ n : ℕ, 1 ≤ n →
      (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) = dconv (fun _ => 1) (chiRe χ) n := by
    have hf_mult : isMult (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ)) := by
      constructor
      · dsimp only
        have h1 : Nat.card {I : Ideal (𝓞 K) // I.absNorm = 1} = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          exact ⟨⟨fun ⟨I₁, h1⟩ ⟨I₂, h2⟩ =>
            Subtype.ext ((Ideal.absNorm_eq_one_iff.mp h1).trans (Ideal.absNorm_eq_one_iff.mp h2).symm)⟩,
            ⟨⟨⊤, Ideal.absNorm_top⟩⟩⟩
        rw [h1]; simp
      · intro a b hcop
        dsimp only
        by_cases ha : a = 0
        · subst ha
          have hb1 : b = 1 := (Nat.coprime_zero_left b).mp hcop
          subst hb1; simp
        · by_cases hb : b = 0
          · subst hb
            have ha1 : a = 1 := (Nat.coprime_zero_right a).mp hcop
            subst ha1; simp
          · exact_mod_cast ideal_norm_mul_coprime K (by omega) (by omega) hcop
    have hg_mult : isMult (dconv (fun _ => 1) (chiRe χ)) :=
      dconv_isMult ⟨rfl, fun _ _ _ => by ring⟩ (chiRe_isMult (fun n => (hreal n).1))
    have hprime_pow : ∀ (p e : ℕ), p.Prime →
        (Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e} : ℝ) =
          dconv (fun _ => 1) (chiRe χ) (p ^ e) := by
      intro p e hp
      have hcard_p_eq :
          (chiRe χ p = 0 → Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 1) ∧
          (chiRe χ p = 1 → Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 2) ∧
          (chiRe χ p = -1 → Nat.card {P : Ideal (𝓞 K) // P.absNorm = p} = 0) := by
        by_cases hd1 : d % 4 = 1
        · have hd1z : (d : ℤ) % 4 = 1 := by exact_mod_cast hd1
          let eO := Erdos1140R2H2Alg.ringOfIntegers_equiv_of_mod_four_eq_one (d : ℤ) hd1z
          let j : QuadraticAlgebra ℤ (((d : ℤ) - 1) / 4) 1 ≃ₐ[ℤ] 𝓞 K :=
            QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv eO.symm
          rw [prime_ideal_norm_card j hp]
          by_cases hp2 : p = 2
          · subst hp2
            have hv := (hprime_vals 2 hp).1 rfl
            rw [if_pos hd1] at hv
            have hd8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
            have ha_mod : (((d : ℤ) - 1) / 4) % 2 = if d % 8 = 1 then 0 else 1 := by omega
            rcases hd8 with h8 | h8
            · rw [hv.1 h8]
              refine ⟨by norm_num, fun _ => (quad_roots_card_mod2.2.1 (by norm_num) (by rw [ha_mod, if_pos h8])), by norm_num⟩
            · rw [hv.2 h8]
              refine ⟨by norm_num, by norm_num, fun _ => (quad_roots_card_mod2.2.2 (by norm_num) (by rw [ha_mod, if_neg (by omega)]))⟩
          · letI : Fact p.Prime := ⟨hp⟩
            have hv := (hprime_vals p hp).2 hp2
            have hD_eq : (1 : ℤ) ^ 2 + 4 * (((d : ℤ) - 1) / 4) = (d : ℤ) := by omega
            have hqr := quad_roots_card_odd hp hp2 (((d : ℤ) - 1) / 4) 1
            dsimp only at hqr
            rw [hD_eq] at hqr
            rw [hv]
            refine ⟨fun h => hqr.1 (by exact_mod_cast h), fun h => hqr.2.1 (by exact_mod_cast h),
              fun h => hqr.2.2 (by exact_mod_cast h)⟩
        · have hd4z : (d : ℤ) % 4 ≠ 1 := by omega
          let eO := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one
            (d : ℤ) hd4z
          let j : QuadraticAlgebra ℤ (d : ℤ) 0 ≃ₐ[ℤ] 𝓞 K :=
            QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv eO.symm
          rw [prime_ideal_norm_card j hp]
          by_cases hp2 : p = 2
          · subst hp2
            have hv := (hprime_vals 2 hp).1 rfl
            rw [if_neg hd1] at hv
            rw [hv]
            refine ⟨fun _ => quad_roots_card_mod2.1 (by norm_num), by norm_num, by norm_num⟩
          · letI : Fact p.Prime := ⟨hp⟩
            have hv := (hprime_vals p hp).2 hp2
            have hD_eq : (0 : ℤ) ^ 2 + 4 * (d : ℤ) = (2 : ℤ) * (2 : ℤ) * (d : ℤ) := by ring
            have hleg : legendreSym p ((0 : ℤ) ^ 2 + 4 * (d : ℤ)) = legendreSym p (d : ℤ) := by
              rw [hD_eq, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one]
              · simp
              · intro h2z
                have h2n : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2z
                rw [ZMod.natCast_eq_zero_iff] at h2n
                rcases (Nat.dvd_prime Nat.prime_two).mp h2n with h1 | h2
                · exact hp.ne_one h1
                · exact hp2 h2
            have hqr := quad_roots_card_odd hp hp2 (d : ℤ) 0
            dsimp only at hqr
            rw [hleg] at hqr
            rw [hv]
            refine ⟨fun h => hqr.1 (by exact_mod_cast h), fun h => hqr.2.1 (by exact_mod_cast h),
              fun h => hqr.2.2 (by exact_mod_cast h)⟩
      have hdconv_pe : dconv (fun _ => 1) (chiRe χ) (p ^ e) = ∑ i ∈ range (e + 1), (chiRe χ p) ^ i := by
        rw [dconv_comm, dconv_prime_pow hp e]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_one, chiRe_pow (fun n => (hreal n).1) p i]
      rw [hdconv_pe]
      have hnp := ideal_norm_prime_pow hfr hp e
      rcases (hreal p).2 with h0 | h1 | hm1
      · have h0' : chiRe χ p = 0 := h0
        rw [hnp.2.1 (hcard_p_eq.1 h0'), h0']
        simp only [Nat.cast_one]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi0; exact zero_pow hi0
        · simp
      · have h1' : chiRe χ p = 1 := h1
        rw [hnp.2.2 (hcard_p_eq.2.1 h1'), h1']
        simp
      · have hm1' : chiRe χ p = -1 := hm1
        rw [hnp.1 (hcard_p_eq.2.2 hm1'), hm1']
        clear hcard_p_eq hnp hdconv_pe
        induction e with
        | zero => simp
        | succ e ih =>
          rw [Finset.sum_range_succ, ← ih]
          by_cases he : 2 ∣ e
          · have he' : ¬ 2 ∣ e + 1 := by omega
            rw [if_pos he, if_neg he']
            obtain ⟨k, rfl⟩ := he
            rw [pow_succ, pow_mul]
            push_cast; norm_num
          · have he' : 2 ∣ e + 1 := by omega
            rw [if_neg he, if_pos he']
            obtain ⟨k, hk⟩ := he'
            rw [hk, pow_mul]
            push_cast; norm_num
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        have h1f : (Nat.card {I : Ideal (𝓞 K) // I.absNorm = 1} : ℝ) = 1 := hf_mult.1
        rw [h1f, hg_mult.1]
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        let e := n.factorization p
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        set m := n / p ^ e
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
        have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
        have hcop : Nat.Coprime (p ^ e) m := by
          refine Nat.Coprime.pow_left e ?_
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          exact Nat.not_dvd_ordCompl hp (by omega)
        have hm_lt : m < n := by
          have hpe_gt1 : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
          nlinarith
        have hmul_f : (Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e * m} : ℝ) =
            (Nat.card {I : Ideal (𝓞 K) // I.absNorm = p ^ e} : ℝ) *
            (Nat.card {I : Ideal (𝓞 K) // I.absNorm = m} : ℝ) := hf_mult.2 _ _ hcop
        rw [hn_eq, hmul_f, hg_mult.2 _ _ hcop, hprime_pow p e hp, ih m hm_lt (by omega)]
  have hlim_K : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 (N ^ 2), (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ)) / ((N ^ 2 : ℕ) : ℝ))
      atTop (nhds (NumberField.dedekindZeta_residue K)) := by
    have hsq_tend : Tendsto (fun N : ℕ => ((N ^ 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp hsq_tend).congr fun N => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    let eqv : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ^ 2} ≃
        Σ n : Icc 1 (N ^ 2), {I : Ideal (𝓞 K) // I.absNorm = n.val} :=
      { toFun := fun ⟨⟨I, hI⟩, hle⟩ =>
          ⟨⟨I.absNorm, Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr hI), hle⟩⟩,
           ⟨I, rfl⟩⟩
        invFun := fun ⟨⟨n, hn⟩, ⟨I, hIn⟩⟩ =>
          ⟨⟨I, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
            (by rw [hIn]; exact Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)⟩,
           by rw [hIn]; exact (Finset.mem_Icc.mp hn).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨n, hn⟩, ⟨I, hIn⟩⟩ => by
          dsimp only
          cases hIn
          rfl }
    haveI : ∀ n : Icc 1 (N ^ 2), Finite {I : Ideal (𝓞 K) // I.absNorm = n.val} :=
      fun n => (Ideal.finite_setOfPred_absNorm_eq n.val).to_subtype
    rw [Nat.card_congr eqv, Nat.card_sigma, Finset.sum_coe_sort (Icc 1 (N ^ 2))
      (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n})]
  have hM_nn : 0 ≤ Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D) : (1 : ℝ) ≤ (D : ℝ))])
  have hlim_L : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 (N ^ 2), dconv (fun _ => 1) (chiRe χ) n) / ((N ^ 2 : ℕ) : ℝ))
      atTop (nhds (Lval (chiRe χ) 1)) :=
    tendsto_div_sq_sum_dconv_one hM_nn (polya_vinogradov_re hD_gt1 hprim) (abs_chiRe_le_one hreal)
  have hlim_K' : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 (N ^ 2), dconv (fun _ => 1) (chiRe χ) n) / ((N ^ 2 : ℕ) : ℝ))
      atTop (nhds (NumberField.dedekindZeta_residue K)) :=
    hlim_K.congr fun N => by
      congr 1
      exact Finset.sum_congr rfl fun n hn => hcard_eq n (Finset.mem_Icc.mp hn).1
  exact tendsto_nhds_unique hlim_K' hlim_L




end CharsAndIdeals



-- Continuation inside namespace Erdos1140R2H2:
-- Product character chi3, general 4-fold nonnegativity & square lower bound,
-- Tatuzawa Step 1 (s0 = 79/80), Step 2 (V = sqrt P, U = P^2 * V, X = U * V), and OMA.solution.

private lemma dirichlet_sq_eq_one_of_isReal {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1)) :
    χ ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  have hval := hreal (x : ZMod N).val
  rw [ZMod.natCast_zmod_val] at hval
  have hne0 : χ (x : ZMod N) ≠ 0 := by
    intro h0
    have hmul : χ (x : ZMod N) * χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  rcases hval.2 with h0 | h1 | hm1
  · exfalso; apply hne0; rw [hval.1, h0]; simp
  · rw [hval.1, h1]; norm_num
  · rw [hval.1, hm1]; norm_num

private lemma isReal_of_dirichlet_sq_eq_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1) := by
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := congrArg (fun f : DirichletCharacter ℂ N => f (n : ZMod N)) hsq
      rw [sq, MulChar.mul_apply, MulChar.one_apply hu, ← sq] at this
      exact this
    rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]
  · rw [MulChar.map_nonunit χ hu]; simp

private lemma three_le_level_of_ne_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : 3 ≤ N := by
  by_contra hlt
  have hle : N ≤ 2 := by omega
  interval_cases N
  · exact NeZero.ne 0 rfl
  · exact hχ (Subsingleton.elim _ _)
  · apply hχ
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x; simp

private lemma crossLevelMul_ne_one_of_primitive_of_ne {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hNM : N ≠ M) :
    DirichletCharacter.mul χ ψ ≠ 1 := by
  intro hmul
  change DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ = 1 at hmul
  have hinv : DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ =
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have hcond := congrArg DirichletCharacter.conductor hinv
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel, hχ, hψ] at hcond
  exact hNM hcond

private lemma conductor_prime_dvd_of_xor {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    (hχ : χ.IsPrimitive) (hψsq : ψ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hpM : ¬ p ∣ M) :
    p ∣ (DirichletCharacter.mul χ ψ).conductor := by
  set χp := DirichletCharacter.mul χ ψ
  set Q := χp.conductor
  by_contra hpQ
  have hcancel : χp * DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ := by
    change (DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ) *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ = _
    rw [mul_assoc, ← sq, ← map_pow, hψsq, map_one, mul_one]
  have hdvd_lcm := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    χp (DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ)
  rw [hcancel, DirichletCharacter.conductor_changeLevel, hχ,
    DirichletCharacter.conductor_changeLevel] at hdvd_lcm
  have hcond_psi : ψ.conductor ∣ M := ψ.conductor_dvd_level
  have hL : Q.lcm ψ.conductor ∣ Q * M :=
    dvd_trans (Nat.lcm_dvd_mul Q ψ.conductor) (mul_dvd_mul_left Q hcond_psi)
  have hpQM : p ∣ Q * M := dvd_trans hpN (dvd_trans hdvd_lcm hL)
  rcases hp.dvd_mul.mp hpQM with h | h
  · exact hpQ h
  · exact hpM h

private lemma conductor_prime_dvd_of_xor_right {N M : ℕ}
    [NeZero N] [NeZero M] [NeZero (N.lcm M)]
    {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (hχsq : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (hpM : p ∣ M) :
    p ∣ (DirichletCharacter.mul χ ψ).conductor := by
  set χp := DirichletCharacter.mul χ ψ
  set Q := χp.conductor
  by_contra hpQ
  have hcancel : DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ * χp =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ := by
    change DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ *
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right N M) ψ) = _
    rw [← mul_assoc, ← sq, ← map_pow, hχsq, map_one, one_mul]
  have hdvd_lcm := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_left N M) χ) χp
  rw [hcancel, DirichletCharacter.conductor_changeLevel, hψ,
    DirichletCharacter.conductor_changeLevel] at hdvd_lcm
  have hcond_chi : χ.conductor ∣ N := χ.conductor_dvd_level
  have hL : χ.conductor.lcm Q ∣ N * Q :=
    dvd_trans (Nat.lcm_dvd_mul χ.conductor Q) (mul_dvd_mul_right hcond_chi Q)
  have hpNQ : p ∣ N * Q := dvd_trans hpM (dvd_trans hdvd_lcm hL)
  rcases hp.dvd_mul.mp hpNQ with h | h
  · exact hpN h
  · exact hpQ h

private lemma isMult_sq_ge_one_of_prime_pow {f : ℕ → ℝ} (hf : isMult f)
    (hprime : ∀ p e : ℕ, p.Prime → 1 ≤ f (p ^ (2 * e))) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ f (k ^ 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; simp [hf.1]
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      let e := k.factorization p
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd k)
      have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
      set m := k / p ^ e
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hk_eq : k = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hcop : Nat.Coprime (p ^ e) m := by
        refine Nat.Coprime.pow_left e ?_
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        exact Nat.not_dvd_ordCompl hp (by omega)
      have hm_lt : m < k := by
        have : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      have hsq_eq : k ^ 2 = p ^ (2 * e) * m ^ 2 := by
        rw [hk_eq, mul_pow, ← pow_mul, mul_comm e 2]
      have hcop_sq : Nat.Coprime (p ^ (2 * e)) (m ^ 2) := by
        rw [mul_comm 2 e, pow_mul]
        exact (hcop.pow_left 2).pow_right 2
      rw [hsq_eq, hf.2 _ _ hcop_sq]
      have h1 := hprime p e hp
      have h2 := ih m hm_lt (by omega)
      nlinarith

private lemma dconv_one_complMult_prime_pow_even {c : ℝ} {χ : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    (hχ : ∀ k : ℕ, χ (p ^ k) = c ^ k) (hc : c = 0 ∨ c = 1 ∨ c = -1) (e : ℕ) :
    1 ≤ dconv (fun _ => 1) χ (p ^ (2 * e)) := by
  rw [dconv_comm, dconv_prime_pow hp (2 * e)]
  have hsum : ∑ i ∈ range (2 * e + 1), χ (p ^ i) * (1 : ℝ) = ∑ i ∈ range (2 * e + 1), c ^ i := by
    refine Finset.sum_congr rfl fun i _ => by rw [mul_one, hχ i]
  rw [hsum]
  rcases hc with rfl | rfl | rfl
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; exact zero_pow hi0
    · simp
  · simp
  · clear hsum
    induction e with
    | zero => simp
    | succ e ih =>
      rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * e + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * e + 2) = 1 := by
        rw [show 2 * e + 2 = 2 * (e + 1) by omega, pow_mul]; norm_num
      rw [h1, h2]; linarith

private lemma dconv_one_chiRe_sq_ge_one {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hreal : ∀ n : ℕ, χ (n : ZMod N) = ((χ (n : ZMod N)).re : ℂ) ∧
      ((χ (n : ZMod N)).re = 0 ∨ (χ (n : ZMod N)).re = 1 ∨ (χ (n : ZMod N)).re = -1)) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ dconv (fun _ => 1) (chiRe χ) (k ^ 2) := by
  have hm : isMult (dconv (fun _ => 1) (chiRe χ)) :=
    dconv_isMult ⟨rfl, fun _ _ _ => by ring⟩ (chiRe_isMult (fun n => (hreal n).1))
  exact isMult_sq_ge_one_of_prime_pow hm fun p e hp =>
    dconv_one_complMult_prime_pow_even hp (chiRe_pow (fun n => (hreal n).1) p) (hreal p).2 e

private lemma four_conv_general_props {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂] [NeZero (D₁.lcm D₂)]
    {χ₁ : DirichletCharacter ℂ D₁} {χ₂ : DirichletCharacter ℂ D₂}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive) (hne : D₁ ≠ D₂)
    (hreal₁ : ∀ n : ℕ, χ₁ (n : ZMod D₁) = ((χ₁ (n : ZMod D₁)).re : ℂ) ∧
      ((χ₁ (n : ZMod D₁)).re = 0 ∨ (χ₁ (n : ZMod D₁)).re = 1 ∨ (χ₁ (n : ZMod D₁)).re = -1))
    (hreal₂ : ∀ n : ℕ, χ₂ (n : ZMod D₂) = ((χ₂ (n : ZMod D₂)).re : ℂ) ∧
      ((χ₂ (n : ZMod D₂)).re = 0 ∨ (χ₂ (n : ZMod D₂)).re = 1 ∨ (χ₂ (n : ZMod D₂)).re = -1)) :
    let χp := DirichletCharacter.mul χ₁ χ₂
    let χ₃ := χp.primitiveCharacter
    let f := dconv (fun _ => 1) (dconv (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃)))
    (∀ n : ℕ, 1 ≤ n → 0 ≤ f n) ∧ (∀ k : ℕ, 1 ≤ k → 1 ≤ f (k ^ 2)) := by
  dsimp only
  set χp := DirichletCharacter.mul χ₁ χ₂
  set D₃ := χp.conductor
  let _ : NeZero D₃ := ⟨χp.conductor_ne_zero⟩
  set χ₃ := χp.primitiveCharacter
  have hsq₁ : χ₁ ^ 2 = 1 := dirichlet_sq_eq_one_of_isReal hreal₁
  have hsq₂ : χ₂ ^ 2 = 1 := dirichlet_sq_eq_one_of_isReal hreal₂
  have hsqp : χp ^ 2 = 1 := by
    change (DirichletCharacter.changeLevel (Nat.dvd_lcm_left D₁ D₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right D₁ D₂) χ₂) ^ 2 = 1
    rw [mul_pow, ← map_pow, hsq₁, map_one, ← map_pow, hsq₂, map_one, one_mul]
  have hsq₃ : χ₃ ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective χp.conductor_dvd_level
    rw [map_pow, χp.changeLevel_primitiveCharacter, hsqp, map_one]
  have hreal₃ := isReal_of_dirichlet_sq_eq_one hsq₃
  set f := dconv (fun _ => 1) (dconv (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃)))
  have hf_mult : isMult f :=
    dconv_isMult ⟨rfl, fun _ _ _ => by ring⟩
      (dconv_isMult (chiRe_isMult (fun n => (hreal₁ n).1))
        (dconv_isMult (chiRe_isMult (fun n => (hreal₂ n).1))
          (chiRe_isMult (fun n => (hreal₃ n).1))))
  have hcm₁ := chiRe_complMult (fun n => (hreal₁ n).1)
  have hcm₂ := chiRe_complMult (fun n => (hreal₂ n).1)
  have hcm₃ := chiRe_complMult (fun n => (hreal₃ n).1)
  have dconv_comm_fun : ∀ a b : ℕ → ℝ, dconv a b = dconv b a := fun a b => funext (dconv_comm a b)
  have dconv_assoc_fun : ∀ a b c : ℕ → ℝ, dconv (dconv a b) c = dconv a (dconv b c) :=
    fun a b c => funext (dconv_assoc a b c)
  have hdconv_zero_pe : ∀ (g : ℕ → ℝ) (h : ℕ → ℝ) (p e : ℕ), p.Prime →
      h 1 = 1 → (∀ k : ℕ, 1 ≤ k → h (p ^ k) = 0) → dconv g h (p ^ e) = g (p ^ e) := by
    intro g h p e hp h1 h0
    rw [dconv_comm, dconv_prime_pow hp e]
    rw [Finset.sum_eq_single 0]
    · simp [h1]
    · intro i _ hi0
      rw [h0 i (by omega), zero_mul]
    · simp
  have hprime_eval : ∀ (p e : ℕ), p.Prime →
      0 ≤ f (p ^ e) ∧ (2 ∣ e → 1 ≤ f (p ^ e)) := by
    intro p e hp
    have hzero_of_dvd : ∀ {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M),
        p ∣ M → ∀ k : ℕ, 1 ≤ k → chiRe χ (p ^ k) = 0 := by
      intro M _ χ hpM k hk
      unfold chiRe
      have hnu : ¬ IsUnit ((p ^ k : ℕ) : ZMod M) := by
        intro hu
        have hcop := (ZMod.isUnit_iff_coprime (p ^ k) M).mp hu
        have hpd : p ∣ Nat.gcd (p ^ k) M := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpM
        rw [hcop.gcd_eq_one] at hpd
        exact hp.not_dvd_one hpd
      rw [MulChar.map_nonunit χ hnu]; simp
    have hpair_pe : ∀ (k : ℕ) (c : ℝ) (h : ℕ → ℝ), (∀ r, h (p ^ r) = c ^ r) → (c = 0 ∨ c = 1 ∨ c = -1) →
        0 ≤ dconv (fun _ => 1) h (p ^ k) ∧ (2 ∣ k → 1 ≤ dconv (fun _ => 1) h (p ^ k)) := by
      intro k c h hh hc
      refine ⟨dconv_one_complMult_prime_pow hp hh hc k, fun h2 => ?_⟩
      obtain ⟨j, rfl⟩ := h2
      exact dconv_one_complMult_prime_pow_even hp hh hc j
    by_cases hp1 : p ∣ D₁
    · by_cases hp2 : p ∣ D₂
      · -- p ∣ D₁ and p ∣ D₂: chi1(p^k) = chi2(p^k) = 0 for k >= 1
        have hfeq : f (p ^ e) = dconv (fun _ => 1) (chiRe χ₃) (p ^ e) := by
          dsimp [f]
          have h12 : dconv (fun _ => 1) (dconv (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃))) (p ^ e) =
              dconv (dconv (dconv (fun _ => 1) (chiRe χ₃)) (chiRe χ₂)) (chiRe χ₁) (p ^ e) := by
            rw [dconv_comm_fun (chiRe χ₂) (chiRe χ₃), dconv_comm_fun (chiRe χ₁),
              ← dconv_assoc_fun (fun _ => 1), ← dconv_assoc_fun (fun _ => 1)]
          rw [h12, hdconv_zero_pe _ (chiRe χ₁) p e hp hcm₁.1 (hzero_of_dvd χ₁ hp1),
            hdconv_zero_pe _ (chiRe χ₂) p e hp hcm₂.1 (hzero_of_dvd χ₂ hp2)]
        rw [hfeq]
        exact hpair_pe e (chiRe χ₃ p) (chiRe χ₃) (chiRe_pow (fun n => (hreal₃ n).1) p) (hreal₃ p).2
      · -- p ∣ D₁, ¬ p ∣ D₂ -> p ∣ D₃, so chi1 = chi3 = 0 on p^k
        have hp3 : p ∣ D₃ := conductor_prime_dvd_of_xor hprim₁ hsq₂ hp hp1 hp2
        have hfeq : f (p ^ e) = dconv (fun _ => 1) (chiRe χ₂) (p ^ e) := by
          dsimp [f]
          have h12 : dconv (fun _ => 1) (dconv (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃))) (p ^ e) =
              dconv (dconv (dconv (fun _ => 1) (chiRe χ₂)) (chiRe χ₃)) (chiRe χ₁) (p ^ e) := by
            rw [dconv_comm_fun (chiRe χ₁), ← dconv_assoc_fun (fun _ => 1), ← dconv_assoc_fun (fun _ => 1)]
          rw [h12, hdconv_zero_pe _ (chiRe χ₁) p e hp hcm₁.1 (hzero_of_dvd χ₁ hp1),
            hdconv_zero_pe _ (chiRe χ₃) p e hp hcm₃.1 (hzero_of_dvd χ₃ hp3)]
        rw [hfeq]
        exact hpair_pe e (chiRe χ₂ p) (chiRe χ₂) (chiRe_pow (fun n => (hreal₂ n).1) p) (hreal₂ p).2
    · by_cases hp2 : p ∣ D₂
      · -- ¬ p ∣ D₁, p ∣ D₂ -> p ∣ D₃, so chi2 = chi3 = 0 on p^k
        have hp3 : p ∣ D₃ := conductor_prime_dvd_of_xor_right hprim₂ hsq₁ hp hp1 hp2
        have hfeq : f (p ^ e) = dconv (fun _ => 1) (chiRe χ₁) (p ^ e) := by
          dsimp [f]
          have h12 : dconv (fun _ => 1) (dconv (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃))) (p ^ e) =
              dconv (dconv (dconv (fun _ => 1) (chiRe χ₁)) (chiRe χ₂)) (chiRe χ₃) (p ^ e) := by
            rw [← dconv_assoc_fun (fun _ => 1), ← dconv_assoc_fun (dconv (fun _ => 1) (chiRe χ₁))]
          rw [h12, hdconv_zero_pe _ (chiRe χ₃) p e hp hcm₃.1 (hzero_of_dvd χ₃ hp3),
            hdconv_zero_pe _ (chiRe χ₂) p e hp hcm₂.1 (hzero_of_dvd χ₂ hp2)]
        rw [hfeq]
        exact hpair_pe e (chiRe χ₁ p) (chiRe χ₁) (chiRe_pow (fun n => (hreal₁ n).1) p) (hreal₁ p).2
      · -- ¬ p ∣ D₁ and ¬ p ∣ D₂: chi3(p) = chi1(p) * chi2(p), and chi1(p), chi2(p) ∈ {1, -1}
        have hcop₁ : Nat.Coprime p D₁ := (Nat.Prime.coprime_iff_not_dvd hp).mpr hp1
        have hcop₂ : Nat.Coprime p D₂ := (Nat.Prime.coprime_iff_not_dvd hp).mpr hp2
        have hcop_lcm : Nat.Coprime p (D₁.lcm D₂) := by
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro hd; rcases hp.dvd_mul.mp (dvd_trans hd (Nat.lcm_dvd_mul D₁ D₂)) with h | h
          · exact hp1 h
          · exact hp2 h
        have hcop_lcm_z : IsCoprime (p : ℤ) ((D₁.lcm D₂ : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr hcop_lcm
        have hχ3_p : χ₃ (p : ZMod D₃) = χ₁ (p : ZMod D₁) * χ₂ (p : ZMod D₂) := by
          have hcl : DirichletCharacter.changeLevel χp.conductor_dvd_level χ₃ (p : ZMod (D₁.lcm D₂)) =
              χp (p : ZMod (D₁.lcm D₂)) := by
            rw [χp.changeLevel_primitiveCharacter]
          have h1 : DirichletCharacter.changeLevel χp.conductor_dvd_level χ₃ (p : ZMod (D₁.lcm D₂)) =
              χ₃ (p : ZMod D₃) := by
            simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₃ χp.conductor_dvd_level hcop_lcm_z
          have h2 : χp (p : ZMod (D₁.lcm D₂)) = χ₁ (p : ZMod D₁) * χ₂ (p : ZMod D₂) := by
            change (DirichletCharacter.changeLevel (Nat.dvd_lcm_left D₁ D₂) χ₁ *
              DirichletCharacter.changeLevel (Nat.dvd_lcm_right D₁ D₂) χ₂) (p : ZMod (D₁.lcm D₂)) = _
            rw [MulChar.mul_apply]
            have ha := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (Nat.dvd_lcm_left D₁ D₂) hcop_lcm_z
            have hb := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (Nat.dvd_lcm_right D₁ D₂) hcop_lcm_z
            simpa using congrArg₂ (· * ·) ha hb
          rw [← h1, hcl, h2]
        have hc3_eq : chiRe χ₃ p = chiRe χ₁ p * chiRe χ₂ p := by
          unfold chiRe
          rw [hχ3_p, (hreal₁ p).1, (hreal₂ p).1, ← Complex.ofReal_mul]
          simp
        have hu1 : IsUnit ((p : ℕ) : ZMod D₁) := (ZMod.isUnit_iff_coprime p D₁).mpr hcop₁
        have hu2 : IsUnit ((p : ℕ) : ZMod D₂) := (ZMod.isUnit_iff_coprime p D₂).mpr hcop₂
        have hc1_ne0 : chiRe χ₁ p ≠ 0 := by
          intro h0
          have h1eq : ((p : ℕ) : ZMod D₁) * ((hu1.unit⁻¹ : (ZMod D₁)ˣ) : ZMod D₁) = 1 := by
            have h : (hu1.unit : ZMod D₁) * ((hu1.unit⁻¹ : (ZMod D₁)ˣ) : ZMod D₁) = 1 := Units.mul_inv hu1.unit
            rwa [hu1.unit_spec] at h
          have hmul : χ₁ (p : ZMod D₁) * χ₁ ((hu1.unit⁻¹ : (ZMod D₁)ˣ) : ZMod D₁) = 1 := by
            rw [← map_mul, h1eq, map_one]
          rw [(hreal₁ p).1, show (χ₁ (p : ZMod D₁)).re = 0 from h0] at hmul
          norm_num at hmul
        have hc2_ne0 : chiRe χ₂ p ≠ 0 := by
          intro h0
          have h1eq : ((p : ℕ) : ZMod D₂) * ((hu2.unit⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) = 1 := by
            have h : (hu2.unit : ZMod D₂) * ((hu2.unit⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) = 1 := Units.mul_inv hu2.unit
            rwa [hu2.unit_spec] at h
          have hmul : χ₂ (p : ZMod D₂) * χ₂ ((hu2.unit⁻¹ : (ZMod D₂)ˣ) : ZMod D₂) = 1 := by
            rw [← map_mul, h1eq, map_one]
          rw [(hreal₂ p).1, show (χ₂ (p : ZMod D₂)).re = 0 from h0] at hmul
          norm_num at hmul
        have hconv_two : ∀ (g₁ g₂ : ℕ → ℝ),
            (∀ k, 0 ≤ g₁ (p ^ k)) → (∀ k, 0 ≤ g₂ (p ^ k)) →
            g₁ 1 = 1 → g₂ 1 = 1 →
            0 ≤ dconv g₁ g₂ (p ^ e) ∧ (1 ≤ g₁ (p ^ e) → 1 ≤ dconv g₁ g₂ (p ^ e)) := by
          intro g₁ g₂ hg₁ hg₂ h1₁ h1₂
          rw [dconv_prime_pow hp e]
          constructor
          · exact Finset.sum_nonneg fun i _ => mul_nonneg (hg₁ _) (hg₂ _)
          · intro hge
            have hemem : e ∈ range (e + 1) := Finset.mem_range.mpr (by omega)
            calc (1 : ℝ) ≤ g₁ (p ^ e) := hge
              _ = g₁ (p ^ e) * g₂ (p ^ (e - e)) := by simp [h1₂]
              _ ≤ ∑ i ∈ range (e + 1), g₁ (p ^ i) * g₂ (p ^ (e - i)) :=
                Finset.single_le_sum (f := fun i => g₁ (p ^ i) * g₂ (p ^ (e - i)))
                  (fun i _ => mul_nonneg (hg₁ _) (hg₂ _)) hemem
        -- Case split on (chi1 p, chi2 p) ∈ {±1} × {±1}:
        have h1_cases : chiRe χ₁ p = 1 ∨ chiRe χ₁ p = -1 := by
          rcases (hreal₁ p).2 with h0 | h1 | hm1
          · exact (hc1_ne0 h0).elim
          · exact Or.inl h1
          · exact Or.inr hm1
        have h2_cases : chiRe χ₂ p = 1 ∨ chiRe χ₂ p = -1 := by
          rcases (hreal₂ p).2 with h0 | h1 | hm1
          · exact (hc2_ne0 h0).elim
          · exact Or.inl h1
          · exact Or.inr hm1
        -- Pair up the two functions so each pair is (1 * χ) or (χ_a * χ_b) with product -1 or +1!
        have hneg_pair : ∀ (g₁ g₂ : ℕ → ℝ) (k : ℕ),
            (∀ r, g₁ (p ^ r) = (1 : ℝ) ^ r) → (∀ r, g₂ (p ^ r) = (-1 : ℝ) ^ r) →
            0 ≤ dconv g₁ g₂ (p ^ k) ∧ (2 ∣ k → 1 ≤ dconv g₁ g₂ (p ^ k)) := by
          intro g₁ g₂ k h1 h2
          have heq : dconv g₁ g₂ (p ^ k) = dconv (fun _ => 1) g₂ (p ^ k) := by
            rw [dconv_prime_pow hp k, dconv_prime_pow hp k]
            refine Finset.sum_congr rfl fun i _ => by rw [h1, one_pow]
          rw [heq]
          exact hpair_pe k (-1) g₂ h2 (Or.inr (Or.inr rfl))
        have hpos_pair : ∀ (g₁ g₂ : ℕ → ℝ) (k : ℕ),
            (∀ r, g₁ (p ^ r) = (1 : ℝ) ^ r) → (∀ r, g₂ (p ^ r) = (1 : ℝ) ^ r) →
            0 ≤ dconv g₁ g₂ (p ^ k) ∧ 1 ≤ dconv g₁ g₂ (p ^ k) := by
          intro g₁ g₂ k h1 h2
          rw [dconv_prime_pow hp k]
          have hsum : ∑ i ∈ range (k + 1), g₁ (p ^ i) * g₂ (p ^ (k - i)) = ((k + 1 : ℕ) : ℝ) := by
            trans ∑ _i ∈ range (k + 1), (1 : ℝ)
            · refine Finset.sum_congr rfl fun i _ => by rw [h1, h2]; norm_num
            · simp
          rw [hsum]
          exact ⟨by positivity, by exact_mod_cast (by omega : 1 ≤ k + 1)⟩
        have hneg_neg_pair : ∀ (g₁ g₂ : ℕ → ℝ) (k : ℕ),
            (∀ r, g₁ (p ^ r) = (-1 : ℝ) ^ r) → (∀ r, g₂ (p ^ r) = (-1 : ℝ) ^ r) →
            dconv g₁ g₂ (p ^ k) = (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) := by
          intro g₁ g₂ k h1 h2
          rw [dconv_prime_pow hp k]
          trans ∑ _i ∈ range (k + 1), (-1 : ℝ) ^ k
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [h1, h2, ← pow_add, show i + (k - i) = k by omega]
          · simp [mul_comm]
        rcases h1_cases with h1 | h1 <;> rcases h2_cases with h2 | h2
        · -- (1, 1, 1, 1)
          have h3 : chiRe χ₃ p = 1 := by rw [hc3_eq, h1, h2]; norm_num
          have hfeq : f (p ^ e) = dconv (dconv (fun _ => 1) (chiRe χ₁))
              (dconv (chiRe χ₂) (chiRe χ₃)) (p ^ e) := by
            dsimp [f]; rw [← dconv_assoc_fun]
          rw [hfeq]
          have hpA := fun k => hpos_pair (fun _ => 1) (chiRe χ₁) k (fun _ => by simp)
            (fun r => by rw [chiRe_pow (fun n => (hreal₁ n).1) p r, h1])
          have hpB := fun k => hpos_pair (chiRe χ₂) (chiRe χ₃) k
            (fun r => by rw [chiRe_pow (fun n => (hreal₂ n).1) p r, h2])
            (fun r => by rw [chiRe_pow (fun n => (hreal₃ n).1) p r, h3])
          have hc := hconv_two _ _ (fun k => (hpA k).1) (fun k => (hpB k).1)
            (by rw [dconv_one, hcm₁.1]; norm_num) (by rw [dconv_one, hcm₂.1, hcm₃.1]; norm_num)
          exact ⟨hc.1, fun _ => hc.2 (hpA e).2⟩
        · -- (1, 1, -1, -1): group as (1 * chi2) * (chi1 * chi3)
          have h3 : chiRe χ₃ p = -1 := by rw [hc3_eq, h1, h2]; norm_num
          have hfeq : f (p ^ e) = dconv (dconv (fun _ => 1) (chiRe χ₂))
              (dconv (chiRe χ₁) (chiRe χ₃)) (p ^ e) := by
            dsimp [f]
            rw [dconv_comm_fun (chiRe χ₁) (dconv (chiRe χ₂) (chiRe χ₃)),
              dconv_assoc_fun (chiRe χ₂) (chiRe χ₃) (chiRe χ₁),
              dconv_comm_fun (chiRe χ₃) (chiRe χ₁), ← dconv_assoc_fun (fun _ => 1)]
          rw [hfeq]
          have hpA := fun k => hneg_pair (fun _ => 1) (chiRe χ₂) k (fun _ => by simp)
            (fun r => by rw [chiRe_pow (fun n => (hreal₂ n).1) p r, h2])
          have hpB := fun k => hneg_pair (chiRe χ₁) (chiRe χ₃) k
            (fun r => by rw [chiRe_pow (fun n => (hreal₁ n).1) p r, h1])
            (fun r => by rw [chiRe_pow (fun n => (hreal₃ n).1) p r, h3])
          have hc := hconv_two _ _ (fun k => (hpA k).1) (fun k => (hpB k).1)
            (by rw [dconv_one, hcm₂.1]; norm_num) (by rw [dconv_one, hcm₁.1, hcm₃.1]; norm_num)
          exact ⟨hc.1, fun h2e => hc.2 ((hpA e).2 h2e)⟩
        · -- (1, -1, 1, -1): group as (1 * chi1) * (chi2 * chi3)
          have h3 : chiRe χ₃ p = -1 := by rw [hc3_eq, h1, h2]; norm_num
          have hfeq : f (p ^ e) = dconv (dconv (fun _ => 1) (chiRe χ₁))
              (dconv (chiRe χ₂) (chiRe χ₃)) (p ^ e) := by
            dsimp [f]; rw [← dconv_assoc_fun]
          rw [hfeq]
          have hpA := fun k => hneg_pair (fun _ => 1) (chiRe χ₁) k (fun _ => by simp)
            (fun r => by rw [chiRe_pow (fun n => (hreal₁ n).1) p r, h1])
          have hpB := fun k => hneg_pair (chiRe χ₂) (chiRe χ₃) k
            (fun r => by rw [chiRe_pow (fun n => (hreal₂ n).1) p r, h2])
            (fun r => by rw [chiRe_pow (fun n => (hreal₃ n).1) p r, h3])
          have hc := hconv_two _ _ (fun k => (hpA k).1) (fun k => (hpB k).1)
            (by rw [dconv_one, hcm₁.1]; norm_num) (by rw [dconv_one, hcm₂.1, hcm₃.1]; norm_num)
          exact ⟨hc.1, fun h2e => hc.2 ((hpA e).2 h2e)⟩
        · -- (1, -1, -1, 1): group as (1 * chi1) * (chi3 * chi2)
          have h3 : chiRe χ₃ p = 1 := by rw [hc3_eq, h1, h2]; norm_num
          have hfeq : f (p ^ e) = dconv (dconv (fun _ => 1) (chiRe χ₁))
              (dconv (chiRe χ₃) (chiRe χ₂)) (p ^ e) := by
            dsimp [f]; rw [dconv_comm_fun (chiRe χ₂) (chiRe χ₃), ← dconv_assoc_fun]
          rw [hfeq]
          have hpA := fun k => hneg_pair (fun _ => 1) (chiRe χ₁) k (fun _ => by simp)
            (fun r => by rw [chiRe_pow (fun n => (hreal₁ n).1) p r, h1])
          have hpB := fun k => hneg_pair (chiRe χ₃) (chiRe χ₂) k
            (fun r => by rw [chiRe_pow (fun n => (hreal₃ n).1) p r, h3])
            (fun r => by rw [chiRe_pow (fun n => (hreal₂ n).1) p r, h2])
          have hc := hconv_two _ _ (fun k => (hpA k).1) (fun k => (hpB k).1)
            (by rw [dconv_one, hcm₁.1]; norm_num) (by rw [dconv_one, hcm₃.1, hcm₂.1]; norm_num)
          exact ⟨hc.1, fun h2e => hc.2 ((hpA e).2 h2e)⟩
  exact ⟨isMult_nonneg_of_prime_pow hf_mult (fun p e hp => (hprime_eval p e hp).1),
    isMult_sq_ge_one_of_prime_pow hf_mult (fun p e hp => (hprime_eval p (2 * e) hp).2 ⟨e, rfl⟩)⟩

private lemma sum_sq_rpow_ge {f : ℕ → ℝ} {X : ℕ} {s : ℝ}
    (hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (hf_sq : ∀ k : ℕ, 1 ≤ k → 1 ≤ f (k ^ 2))
    (hX : 625 ≤ X) (hs : s ≤ 1) :
    (8 : ℝ) / 5 ≤ ∑ n ∈ Icc 1 X, f n * (n : ℝ) ^ (-s) := by
  have hreal_sum : (8 : ℝ) / 5 ≤ ∑ k ∈ Icc (1 : ℕ) 25, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    norm_num [Finset.sum_Icc_succ_top]
  have hsub : (Icc (1 : ℕ) 25).image (fun k : ℕ => k ^ 2) ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hinj : Set.InjOn (fun k : ℕ => k ^ 2) (Icc (1 : ℕ) 25 : Set ℕ) := by
    intro a ha b hb hab
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hab
  calc (8 : ℝ) / 5
      ≤ ∑ k ∈ Icc (1 : ℕ) 25, (1 : ℝ) / ((k : ℝ) ^ 2) := hreal_sum
    _ ≤ ∑ k ∈ Icc (1 : ℕ) 25, f (k ^ 2) * ((k ^ 2 : ℕ) : ℝ) ^ (-s) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hk2_ge1 : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k ^ 2)
        have hrpow : ((k ^ 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (-s) :=
          Real.rpow_le_rpow_of_exponent_le hk2_ge1 (by linarith)
        have h1eq : (1 : ℝ) / ((k : ℝ) ^ 2) = 1 * ((k ^ 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
          rw [one_mul, Real.rpow_neg_one, one_div]; push_cast; rfl
        rw [h1eq]
        exact mul_le_mul (hf_sq k hk.1) hrpow (Real.rpow_nonneg (by positivity) _) (by linarith [hf_sq k hk.1])
    _ = ∑ n ∈ (Icc (1 : ℕ) 25).image (fun k : ℕ => k ^ 2), f n * (n : ℝ) ^ (-s) :=
        (Finset.sum_image (f := fun n => f n * (n : ℝ) ^ (-s)) (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ n ∈ Icc 1 X, f n * (n : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
          mul_nonneg (hf_nn n (Finset.mem_Icc.mp hn).1) (Real.rpow_nonneg (by positivity) _)


private lemma nat_sqrt_bounds {N : ℕ} (hN : 4 ≤ N) :
    (1 : ℝ) / 2 * Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) ∧
    (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hle : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) hN_pos.le, sq]; exact_mod_cast Nat.sqrt_le N
  have hlt : Real.sqrt (N : ℝ) < ((Nat.sqrt N + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity), sq]; exact_mod_cast Nat.lt_succ_sqrt N
  have hge2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hge2r : (2 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hge2
  refine ⟨?_, hle⟩
  push_cast at hlt
  linarith

private lemma step1_tatuzawa {D : ℕ} [NeZero D] (hD_big : 2 ^ 32 ≤ D)
    {χD : DirichletCharacter ℂ D} (hprim : χD.IsPrimitive)
    (hreal : ∀ n : ℕ, χD (n : ZMod D) = ((χD (n : ZMod D)).re : ℂ) ∧
      ((χD (n : ZMod D)).re = 0 ∨ (χD (n : ZMod D)).re = 1 ∨ (χD (n : ZMod D)).re = -1))
    (hsmall : Lval (chiRe χD) 1 < (25 : ℝ)⁻¹ * (D : ℝ) ^ (-(1 : ℝ) / 16)) :
    Lval (chiRe χD) ((79 : ℝ) / 80) < 0 := by
  have hD_rbig : (2 : ℝ) ^ (32 : ℕ) ≤ (D : ℝ) := by exact_mod_cast hD_big
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  set χ : ℕ → ℝ := chiRe χD
  set M : ℝ := Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 1)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.log_nonneg hD_ge1])
  have hχ_pv : ∀ a b : ℕ, |∑ n ∈ Icc a b, χ n| ≤ M :=
    polya_vinogradov_re (by omega) hprim
  have hχ1 : ∀ n, |χ n| ≤ 1 := abs_chiRe_le_one hreal
  have hM_le : M ≤ 17 * (D : ℝ) ^ ((21 : ℝ) / 40) := by
    dsimp [M]
    rw [Real.sqrt_eq_rpow]
    calc (D : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (D : ℝ) + 1)
        ≤ (D : ℝ) ^ ((1 : ℝ) / 2) * (17 * (D : ℝ) ^ ((1 : ℝ) / 40)) :=
          mul_le_mul_of_nonneg_left (log_add_one_le_17_rpow hD_ge1) (Real.rpow_nonneg hD_pos.le _)
      _ = 17 * (D : ℝ) ^ ((21 : ℝ) / 40) := by
          rw [mul_left_comm, ← Real.rpow_add hD_pos]; congr 2; norm_num
  by_contra hge
  push_neg at hge
  let s₀ : ℝ := (79 : ℝ) / 80
  let V₁ : ℕ := Nat.sqrt D
  let U₁ : ℕ := D
  let X₁ : ℕ := U₁ * V₁
  have hV₁_ge : 2 ^ 16 ≤ V₁ := Nat.le_sqrt.mpr (by omega)
  have hU₁1 : 1 ≤ U₁ := by omega
  have hU₁X₁ : U₁ ≤ X₁ := by dsimp [X₁]; nlinarith
  have hX₁_div_U₁ : X₁ / U₁ = V₁ := Nat.mul_div_cancel_left V₁ (by omega)
  have hX₁_ge625 : 625 ≤ X₁ := by dsimp [X₁, U₁]; nlinarith
  have hsum_ge : (8 : ℝ) / 5 ≤ ∑ n ∈ Icc 1 X₁, dconv (fun _ => 1) χ n * (n : ℝ) ^ (-s₀) :=
    sum_sq_rpow_ge (dconv_one_chiRe_nonneg hreal) (dconv_one_chiRe_sq_ge_one hreal)
      hX₁_ge625 (by dsimp [s₀]; norm_num)
  have hw_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ((a * b : ℕ) : ℝ) ^ (-s₀) = (a : ℝ) ^ (-s₀) * (b : ℝ) ^ (-s₀) := by
    intro a b _ _; push_cast; exact Real.mul_rpow (by positivity) (by positivity)
  have hhyp := dirichlet_hyperbola (fun _ => 1) χ (fun n => (n : ℝ) ^ (-s₀)) hU₁1 hU₁X₁ hw_mul
  rw [hX₁_div_U₁] at hhyp
  simp only [one_mul] at hhyp
  obtain ⟨hV₁_lo, hV₁_hi⟩ := nat_sqrt_bounds (by omega : 4 ≤ D)
  have hV₁_pos : (0 : ℝ) < (V₁ : ℝ) := by positivity
  have hV₁_ge1 : (1 : ℝ) ≤ (V₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ V₁)
  have hX₁_le : (X₁ : ℝ) ≤ (D : ℝ) ^ ((3 : ℝ) / 2) := by
    have hX : (X₁ : ℝ) = (D : ℝ) * (V₁ : ℝ) := by push_cast [X₁, U₁]; rfl
    rw [hX]
    calc (D : ℝ) * (V₁ : ℝ) ≤ (D : ℝ) * Real.sqrt (D : ℝ) :=
          mul_le_mul_of_nonneg_left hV₁_hi hD_pos.le
      _ = (D : ℝ) ^ ((3 : ℝ) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos]; congr 1; norm_num
  have hX₁_ge : (1 : ℝ) / 2 * (D : ℝ) ^ ((3 : ℝ) / 2) ≤ (X₁ : ℝ) := by
    have hX : (X₁ : ℝ) = (D : ℝ) * (V₁ : ℝ) := by push_cast [X₁, U₁]; rfl
    rw [hX]
    calc (1 : ℝ) / 2 * (D : ℝ) ^ ((3 : ℝ) / 2)
        = (D : ℝ) * ((1 : ℝ) / 2 * Real.sqrt (D : ℝ)) := by
            conv_lhs => arg 2; rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
              Real.rpow_add hD_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
            ring
      _ ≤ (D : ℝ) * (V₁ : ℝ) := mul_le_mul_of_nonneg_left hV₁_lo hD_pos.le
  have hX₁_pow : (X₁ : ℝ) ^ ((1 : ℝ) / 80) ≤ (D : ℝ) ^ ((3 : ℝ) / 160) := by
    calc (X₁ : ℝ) ^ ((1 : ℝ) / 80) ≤ ((D : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 80) :=
          Real.rpow_le_rpow (by positivity) hX₁_le (by norm_num)
      _ = (D : ℝ) ^ ((3 : ℝ) / 160) := by
          rw [← Real.rpow_mul hD_pos.le]; congr 1; norm_num
  have hS1_le : ∑ d ∈ Icc 1 U₁, χ d * (d : ℝ) ^ (-s₀) * ∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) ≤
      (32 : ℝ) / 25 + (1 : ℝ) / 10 + (1 : ℝ) / 10 + (1 : ℝ) / 100 := by
    have hsplit_d : ∀ d ∈ Icc 1 U₁,
        χ d * (d : ℝ) ^ (-s₀) * ∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) =
          80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * (χ d * (d : ℝ) ^ (-(1 : ℝ))) +
          zetaVal s₀ * (χ d * (d : ℝ) ^ (-s₀)) +
          χ d * (d : ℝ) ^ (-s₀) *
            (∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) -
              ((((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) - 1) / (1 - s₀) + gammaVal s₀)) := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hY_pow : (d : ℝ) ^ (-s₀) * (((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) / (1 - s₀)) =
          80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * (d : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.div_rpow (by positivity) hd_pos.le]
        have hs_sub : (1 : ℝ) - s₀ = (1 : ℝ) / 80 := by dsimp [s₀]; norm_num
        rw [hs_sub]
        have hd_comb : (d : ℝ) ^ (-s₀) * ((d : ℝ) ^ ((1 : ℝ) / 80))⁻¹ = (d : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos]; congr 1; dsimp [s₀]; ring
        calc (d : ℝ) ^ (-s₀) * ((X₁ : ℝ) ^ ((1 : ℝ) / 80) / (d : ℝ) ^ ((1 : ℝ) / 80) / ((1 : ℝ) / 80))
            = 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * ((d : ℝ) ^ (-s₀) * ((d : ℝ) ^ ((1 : ℝ) / 80))⁻¹) := by ring
          _ = 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * (d : ℝ) ^ (-(1 : ℝ)) := by rw [hd_comb]
      have hzeta : ((((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) - 1) / (1 - s₀) + gammaVal s₀) =
          ((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) / (1 - s₀) + zetaVal s₀ := by
        unfold zetaVal; ring
      rw [hzeta]
      calc χ d * (d : ℝ) ^ (-s₀) * ∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀)
          = χ d * ((d : ℝ) ^ (-s₀) * (((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) / (1 - s₀))) +
            zetaVal s₀ * (χ d * (d : ℝ) ^ (-s₀)) +
            χ d * (d : ℝ) ^ (-s₀) *
              (∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) -
                (((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) / (1 - s₀) + zetaVal s₀)) := by ring
        _ = _ := by rw [hY_pow]; ring
    rw [Finset.sum_congr rfl hsplit_d, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hmain1 : 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * Lpartial χ U₁ 1 ≤
        (32 : ℝ) / 25 + (1 : ℝ) / 10 := by
      have htail := abs_Lval_sub_partial_le hM_nn hχ_pv (by norm_num : (0 : ℝ) < 1) U₁
      have hLpart_le : Lpartial χ U₁ 1 ≤ Lval χ 1 + M * (U₁ : ℝ) ^ (-(1 : ℝ)) := by
        have h1 : Lpartial χ U₁ 1 - Lval χ 1 ≤ M * ((U₁ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
          linarith [(abs_le.mp htail).1]
        have h2 : ((U₁ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ (U₁ : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_succ U₁) (by norm_num)
        nlinarith
      have htermA : 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * Lval χ 1 ≤ (32 : ℝ) / 25 := by
        have h2pow : (2 : ℝ) ^ (-(7 : ℝ) / 5) ≤ (2 : ℝ) / 5 := by
          have h5 : ((2 : ℝ) ^ (-(7 : ℝ) / 5)) ^ (5 : ℕ) ≤ ((2 : ℝ) / 5) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5) (by decide : 5 ≠ 0)).mp h5
        have hDpow : (D : ℝ) ^ (-(7 : ℝ) / 160) ≤ (2 : ℝ) / 5 := by
          calc (D : ℝ) ^ (-(7 : ℝ) / 160) ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ (-(7 : ℝ) / 160) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hD_rbig (by norm_num)
            _ = (2 : ℝ) ^ (-(7 : ℝ) / 5) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
            _ ≤ (2 : ℝ) / 5 := h2pow
        have hL1_nn : 0 ≤ Lval χ 1 := Lval_one_nonneg hM_nn hχ_pv hχ1 (dconv_one_chiRe_nonneg hreal)
        calc 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * Lval χ 1
            ≤ 80 * (D : ℝ) ^ ((3 : ℝ) / 160) * ((25 : ℝ)⁻¹ * (D : ℝ) ^ (-(1 : ℝ) / 16)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX₁_pow (by norm_num)) hsmall.le hL1_nn (by positivity)
          _ = (16 : ℝ) / 5 * ((D : ℝ) ^ ((3 : ℝ) / 160) * (D : ℝ) ^ (-(1 : ℝ) / 16)) := by ring
          _ = (16 : ℝ) / 5 * (D : ℝ) ^ (-(7 : ℝ) / 160) := by
              rw [← Real.rpow_add hD_pos]; congr 2; norm_num
          _ ≤ (16 : ℝ) / 5 * ((2 : ℝ) / 5) := mul_le_mul_of_nonneg_left hDpow (by norm_num)
          _ = (32 : ℝ) / 25 := by norm_num
      have htermB : 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * (M * (U₁ : ℝ) ^ (-(1 : ℝ))) ≤ (1 : ℝ) / 10 := by
        calc 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80) * (M * (U₁ : ℝ) ^ (-(1 : ℝ)))
            ≤ 80 * (D : ℝ) ^ ((3 : ℝ) / 160) * ((17 * (D : ℝ) ^ ((21 : ℝ) / 40)) * (D : ℝ) ^ (-(1 : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hX₁_pow (by norm_num))
                (mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (by positivity) _))
                (mul_nonneg hM_nn (Real.rpow_nonneg (by positivity) _)) (by positivity)
          _ = 1360 * ((D : ℝ) ^ ((3 : ℝ) / 160) * ((D : ℝ) ^ ((21 : ℝ) / 40) * (D : ℝ) ^ (-(1 : ℝ)))) := by ring
          _ = 1360 * (D : ℝ) ^ (-(73 : ℝ) / 160) := by
              rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 2; norm_num
          _ ≤ 1360 * (2 : ℝ) ^ (-14 : ℤ) :=
              mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hD_rbig (by norm_num) (by norm_num)) (by norm_num)
          _ ≤ (1 : ℝ) / 10 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hLpart_le (by positivity : (0 : ℝ) ≤ 80 * (X₁ : ℝ) ^ ((1 : ℝ) / 80))
      linarith
    have hmain2 : zetaVal s₀ * Lpartial χ U₁ s₀ ≤ (1 : ℝ) / 10 := by
      obtain ⟨hz_neg, hz_abs⟩ := zetaVal_bounds (s := s₀) (by dsimp [s₀]; norm_num) (by dsimp [s₀]; norm_num)
      have hz_80 : |zetaVal s₀| ≤ 80 := by
        have : (1 : ℝ) / (1 - s₀) = 80 := by dsimp [s₀]; norm_num
        linarith
      have htail := abs_Lval_sub_partial_le hM_nn hχ_pv (by dsimp [s₀]; norm_num : (0 : ℝ) < s₀) U₁
      have hrew : zetaVal s₀ * Lpartial χ U₁ s₀ =
          zetaVal s₀ * Lval χ s₀ + zetaVal s₀ * (Lpartial χ U₁ s₀ - Lval χ s₀) := by ring
      rw [hrew]
      have h1 : zetaVal s₀ * Lval χ s₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz_neg.le hge
      have h2 : zetaVal s₀ * (Lpartial χ U₁ s₀ - Lval χ s₀) ≤ (1 : ℝ) / 10 := by
        have habs : |zetaVal s₀ * (Lpartial χ U₁ s₀ - Lval χ s₀)| ≤ 80 * M * (D : ℝ) ^ (-s₀) := by
          rw [abs_mul, abs_sub_comm]
          have hU_le : ((U₁ + 1 : ℕ) : ℝ) ^ (-s₀) ≤ (D : ℝ) ^ (-s₀) :=
            Real.rpow_le_rpow_of_nonpos hD_pos (by exact_mod_cast Nat.le_succ D) (by dsimp [s₀]; norm_num)
          calc |zetaVal s₀| * |Lval χ s₀ - Lpartial χ U₁ s₀|
              ≤ 80 * (M * ((U₁ + 1 : ℕ) : ℝ) ^ (-s₀)) :=
                mul_le_mul hz_80 htail (abs_nonneg _) (by norm_num)
            _ ≤ 80 * (M * (D : ℝ) ^ (-s₀)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_le hM_nn) (by norm_num)
            _ = 80 * M * (D : ℝ) ^ (-s₀) := by ring
        calc zetaVal s₀ * (Lpartial χ U₁ s₀ - Lval χ s₀)
            ≤ |zetaVal s₀ * (Lpartial χ U₁ s₀ - Lval χ s₀)| := le_abs_self _
          _ ≤ 80 * M * (D : ℝ) ^ (-s₀) := habs
          _ ≤ 80 * (17 * (D : ℝ) ^ ((21 : ℝ) / 40)) * (D : ℝ) ^ (-(79 : ℝ) / 80) := by
              rw [show -s₀ = -(79 : ℝ) / 80 by dsimp [s₀]; ring]
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hD_pos.le _)
          _ = 1360 * (D : ℝ) ^ (-(37 : ℝ) / 80) := by
              rw [mul_assoc, mul_assoc, ← Real.rpow_add hD_pos]
              have hexp : (21 : ℝ) / 40 + -(79 : ℝ) / 80 = -(37 : ℝ) / 80 := by norm_num
              rw [hexp]; ring
          _ ≤ 1360 * (2 : ℝ) ^ (-14 : ℤ) :=
              mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hD_rbig (by norm_num) (by norm_num)) (by norm_num)
          _ ≤ (1 : ℝ) / 10 := by norm_num
      linarith
    have hrem : ∑ d ∈ Icc 1 U₁,
          χ d * (d : ℝ) ^ (-s₀) *
            (∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) -
              ((((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) - 1) / (1 - s₀) + gammaVal s₀)) ≤ (1 : ℝ) / 100 := by
      have hX₁_neg : (X₁ : ℝ) ^ (-s₀) ≤ 2 * (D : ℝ) ^ (-(237 : ℝ) / 160) := by
        calc (X₁ : ℝ) ^ (-s₀) ≤ ((1 : ℝ) / 2 * (D : ℝ) ^ ((3 : ℝ) / 2)) ^ (-s₀) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hX₁_ge (by dsimp [s₀]; norm_num)
          _ = ((1 : ℝ) / 2) ^ (-s₀) * ((D : ℝ) ^ ((3 : ℝ) / 2)) ^ (-s₀) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD_pos.le _)
          _ ≤ 2 * (D : ℝ) ^ (-(237 : ℝ) / 160) := by
              have hhalf : ((1 : ℝ) / 2) ^ (-s₀) ≤ 2 := by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
                calc (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [s₀]; norm_num)
                  _ = 2 := Real.rpow_one 2
              have hDp : ((D : ℝ) ^ ((3 : ℝ) / 2)) ^ (-s₀) = (D : ℝ) ^ (-(237 : ℝ) / 160) := by
                rw [← Real.rpow_mul hD_pos.le]; congr 1; dsimp [s₀]; norm_num
              rw [hDp]
              exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hD_pos.le _)
      calc ∑ d ∈ Icc 1 U₁,
              χ d * (d : ℝ) ^ (-s₀) *
                (∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) -
                  ((((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) - 1) / (1 - s₀) + gammaVal s₀))
          ≤ ∑ d ∈ Icc 1 U₁, (2 * (X₁ : ℝ) ^ (-s₀)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            simp only [Finset.mem_Icc] at hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hY1 : (1 : ℝ) ≤ (X₁ : ℝ) / (d : ℝ) := by
              rw [one_le_div hd_pos]; exact_mod_cast hd.2.trans hU₁X₁
            have hfl : Nat.floor ((X₁ : ℝ) / (d : ℝ)) = X₁ / d := Nat.floor_div_eq_div _ _
            have hem := sum_rpow_euler_maclaurin (s := s₀) (by dsimp [s₀]; norm_num) (by dsimp [s₀]; norm_num) hY1
            rw [hfl] at hem
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
            have hdiv_pow : ((X₁ : ℝ) / (d : ℝ)) ^ (-s₀) = (X₁ : ℝ) ^ (-s₀) * (d : ℝ) ^ s₀ := by
              rw [Real.div_rpow (by positivity) hd_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hd_pos.le, neg_neg]
            calc |χ d| * (d : ℝ) ^ (-s₀) *
                  |∑ k ∈ Icc 1 (X₁ / d), (k : ℝ) ^ (-s₀) -
                    ((((X₁ : ℝ) / (d : ℝ)) ^ (1 - s₀) - 1) / (1 - s₀) + gammaVal s₀)|
                ≤ 1 * (d : ℝ) ^ (-s₀) * (2 * ((X₁ : ℝ) / (d : ℝ)) ^ (-s₀)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hχ1 d) (Real.rpow_nonneg hd_pos.le _))
                    hem (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le _))
              _ = 2 * (X₁ : ℝ) ^ (-s₀) * ((d : ℝ) ^ (-s₀) * (d : ℝ) ^ s₀) := by rw [hdiv_pow]; ring
              _ = 2 * (X₁ : ℝ) ^ (-s₀) := by
                  rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = (D : ℝ) * (2 * (X₁ : ℝ) ^ (-s₀)) := by simp [U₁]
        _ ≤ (D : ℝ) * (2 * (2 * (D : ℝ) ^ (-(237 : ℝ) / 160))) := by gcongr
        _ = 4 * (D : ℝ) ^ (-(77 : ℝ) / 160) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (D : ℝ)]
            calc (D : ℝ) ^ (1 : ℝ) * (2 * (2 * (D : ℝ) ^ (-(237 : ℝ) / 160)))
                = 4 * ((D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(237 : ℝ) / 160)) := by ring
              _ = 4 * (D : ℝ) ^ (-(77 : ℝ) / 160) := by
                  rw [← Real.rpow_add hD_pos]; congr 2; norm_num
        _ ≤ 4 * (2 : ℝ) ^ (-15 : ℤ) :=
            mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hD_rbig (by norm_num) (by norm_num)) (by norm_num)
        _ ≤ (1 : ℝ) / 100 := by norm_num
    unfold Lpartial at hmain1 hmain2
    linarith only [hmain1, hmain2, hrem]
  have hS2_le : ∑ k ∈ Icc 1 V₁, (k : ℝ) ^ (-s₀) * ∑ d ∈ Icc (U₁ + 1) (X₁ / k), χ d * (d : ℝ) ^ (-s₀) ≤
      (1 : ℝ) / 50 := by
    have hinner : ∀ k ∈ Icc 1 V₁,
        |∑ d ∈ Icc (U₁ + 1) (X₁ / k), χ d * (d : ℝ) ^ (-s₀)| ≤ M * (D : ℝ) ^ (-s₀) := by
      intro k _
      by_cases hk : U₁ + 1 ≤ X₁ / k
      · have hb := abel_antitone_bound χ (fun d => (d : ℝ) ^ (-s₀)) (by omega) hk hM_nn
          (fun d _ => hχ_pv (U₁ + 1) d)
          (fun d _ => Real.rpow_nonneg (by positivity) _)
          (fun d hd => Real.rpow_le_rpow_of_nonpos
            (by exact_mod_cast (by simp only [Finset.mem_Icc] at hd; omega : 0 < d))
            (by exact_mod_cast Nat.le_succ d) (by dsimp [s₀]; norm_num))
        have hU_le : ((U₁ + 1 : ℕ) : ℝ) ^ (-s₀) ≤ (D : ℝ) ^ (-s₀) :=
          Real.rpow_le_rpow_of_nonpos hD_pos (by exact_mod_cast Nat.le_succ D) (by dsimp [s₀]; norm_num)
        exact hb.trans (mul_le_mul_of_nonneg_left hU_le hM_nn)
      · have hemp : Icc (U₁ + 1) (X₁ / k) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, abs_zero]
        exact mul_nonneg hM_nn (Real.rpow_nonneg hD_pos.le _)
    have hV₁_pow1 : (V₁ : ℝ) ^ ((1 : ℝ) / 80) ≤ (D : ℝ) ^ ((1 : ℝ) / 160) := by
      calc (V₁ : ℝ) ^ ((1 : ℝ) / 80) ≤ (Real.sqrt (D : ℝ)) ^ ((1 : ℝ) / 80) :=
            Real.rpow_le_rpow (by positivity) hV₁_hi (by norm_num)
        _ = (D : ℝ) ^ ((1 : ℝ) / 160) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]; congr 1; norm_num
    have hV₁_log : Real.log (V₁ : ℝ) + 1 ≤ 17 * (D : ℝ) ^ ((1 : ℝ) / 80) := by
      calc Real.log (V₁ : ℝ) + 1 ≤ 17 * (V₁ : ℝ) ^ ((1 : ℝ) / 40) := log_add_one_le_17_rpow hV₁_ge1
        _ ≤ 17 * (Real.sqrt (D : ℝ)) ^ ((1 : ℝ) / 40) := by
            gcongr
        _ = 17 * (D : ℝ) ^ ((1 : ℝ) / 80) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]; congr 2; norm_num
    calc ∑ k ∈ Icc 1 V₁, (k : ℝ) ^ (-s₀) * ∑ d ∈ Icc (U₁ + 1) (X₁ / k), χ d * (d : ℝ) ^ (-s₀)
        ≤ ∑ k ∈ Icc 1 V₁, (k : ℝ) ^ (-s₀) * (M * (D : ℝ) ^ (-s₀)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hinner k hk))
              (Real.rpow_nonneg (by positivity) _)
      _ = (∑ k ∈ Icc 1 V₁, (k : ℝ) ^ (-s₀)) * (M * (D : ℝ) ^ (-s₀)) := by rw [← Finset.sum_mul]
      _ ≤ ((V₁ : ℝ) ^ (1 - s₀) * (Real.log (V₁ : ℝ) + 1)) * (M * (D : ℝ) ^ (-s₀)) :=
          mul_le_mul_of_nonneg_right (sum_rpow_neg_le (by dsimp [s₀]; norm_num) (by omega))
            (mul_nonneg hM_nn (Real.rpow_nonneg hD_pos.le _))
      _ ≤ ((D : ℝ) ^ ((1 : ℝ) / 160) * (17 * (D : ℝ) ^ ((1 : ℝ) / 80))) *
            ((17 * (D : ℝ) ^ ((21 : ℝ) / 40)) * (D : ℝ) ^ (-(79 : ℝ) / 80)) := by
          have hs_sub : (1 : ℝ) - s₀ = (1 : ℝ) / 80 := by dsimp [s₀]; norm_num
          have hs_neg : -s₀ = -(79 : ℝ) / 80 := by dsimp [s₀]; ring
          rw [hs_sub, hs_neg]
          refine mul_le_mul
            (mul_le_mul hV₁_pow1 hV₁_log (by linarith [Real.log_nonneg hV₁_ge1]) (Real.rpow_nonneg hD_pos.le _))
            (mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hD_pos.le _))
            (mul_nonneg hM_nn (Real.rpow_nonneg hD_pos.le _)) (by positivity)
      _ = 289 * (D : ℝ) ^ (-(71 : ℝ) / 160) := by
          have hcomb : (D : ℝ) ^ ((1 : ℝ) / 160) * (D : ℝ) ^ ((1 : ℝ) / 80) *
              ((D : ℝ) ^ ((21 : ℝ) / 40) * (D : ℝ) ^ (-(79 : ℝ) / 80)) =
              (D : ℝ) ^ (-(71 : ℝ) / 160) := by
            rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
            congr 1; norm_num
          calc (D : ℝ) ^ ((1 : ℝ) / 160) * (17 * (D : ℝ) ^ ((1 : ℝ) / 80)) *
                (17 * (D : ℝ) ^ ((21 : ℝ) / 40) * (D : ℝ) ^ (-(79 : ℝ) / 80))
              = 289 * ((D : ℝ) ^ ((1 : ℝ) / 160) * (D : ℝ) ^ ((1 : ℝ) / 80) *
                  ((D : ℝ) ^ ((21 : ℝ) / 40) * (D : ℝ) ^ (-(79 : ℝ) / 80))) := by ring
            _ = 289 * (D : ℝ) ^ (-(71 : ℝ) / 160) := by rw [hcomb]
      _ ≤ 289 * (2 : ℝ) ^ (-14 : ℤ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hD_rbig (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (1 : ℝ) / 50 := by norm_num
  linarith

private lemma step2_hyperbola_tatuzawa {g : ℕ → ℝ} {L1 Ls s : ℝ} {P : ℕ}
    (hP_big : 2 ^ 64 ≤ P) (hs1 : (79 : ℝ) / 80 ≤ s) (hs2 : s < 1)
    (hG_bound : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, g k| ≤ (646 * (P : ℝ) ^ ((7 : ℝ) / 20)) * (n : ℝ) ^ ((7 : ℝ) / 10))
    (hg_abs : ∀ d : ℕ, 1 ≤ d → |g d| ≤ dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d)
    (hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ dconv (fun _ => 1) g n)
    (hf_sq : ∀ k : ℕ, 1 ≤ k → 1 ≤ dconv (fun _ => 1) g (k ^ 2))
    (hlim1 : Tendsto (fun N => Lpartial g N 1) atTop (nhds L1))
    (hlims : Tendsto (fun N => Lpartial g N s) atTop (nhds Ls)) :
    let V : ℕ := Nat.sqrt P
    let U : ℕ := P ^ 2 * V
    let X : ℕ := U * V
    (8 : ℝ) / 5 ≤ ((X : ℝ) ^ (1 - s) / (1 - s)) * L1 + zetaVal s * Ls + (1 : ℝ) / 5 := by
  have hP_rbig : (2 : ℝ) ^ (64 : ℕ) ≤ (P : ℝ) := by exact_mod_cast hP_big
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  set K : ℝ := 646 * (P : ℝ) ^ ((7 : ℝ) / 20)
  have hK_nn : 0 ≤ K := by positivity
  set V : ℕ := Nat.sqrt P
  set U : ℕ := P ^ 2 * V
  set X : ℕ := U * V
  have hV_ge : 2 ^ 32 ≤ V := Nat.le_sqrt.mpr (by omega)
  have hV2 : 2 ≤ V := by omega
  have hU1 : 1 ≤ U := by dsimp [U]; exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  have hUX : U ≤ X := by dsimp [X]; nlinarith
  have hX_div_U : X / U = V := Nat.mul_div_cancel_left V (by omega)
  have hX_ge625 : 625 ≤ X := by
    have hP2 : 625 ≤ P ^ 2 := by nlinarith
    have hU625 : 625 ≤ U := by dsimp [U]; nlinarith
    dsimp [X]; nlinarith
  have hsum_ge : (8 : ℝ) / 5 ≤ ∑ n ∈ Icc 1 X, dconv (fun _ => 1) g n * (n : ℝ) ^ (-s) :=
    sum_sq_rpow_ge hf_nn hf_sq hX_ge625 hs2.le
  have hw_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ((a * b : ℕ) : ℝ) ^ (-s) = (a : ℝ) ^ (-s) * (b : ℝ) ^ (-s) := by
    intro a b _ _; push_cast; exact Real.mul_rpow (by positivity) (by positivity)
  have hhyp := dirichlet_hyperbola (fun _ => 1) g (fun n => (n : ℝ) ^ (-s)) hU1 hUX hw_mul
  rw [hX_div_U] at hhyp
  simp only [one_mul] at hhyp
  obtain ⟨hV_lo, hV_hi⟩ := nat_sqrt_bounds (by omega : 4 ≤ P)
  have hV_pos : (0 : ℝ) < (V : ℝ) := by positivity
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (by omega : 1 ≤ V)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by positivity
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
  have hU_hi : (U : ℝ) ≤ (P : ℝ) ^ ((5 : ℝ) / 2) := by
    have hUeq : (U : ℝ) = (P : ℝ) ^ (2 : ℕ) * (V : ℝ) := by push_cast [U]; rfl
    rw [hUeq]
    calc (P : ℝ) ^ (2 : ℕ) * (V : ℝ) ≤ (P : ℝ) ^ (2 : ℕ) * Real.sqrt (P : ℝ) :=
          mul_le_mul_of_nonneg_left hV_hi (by positivity)
      _ = (P : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add hP_pos]; congr 1; norm_num
  have hU_lo : (1 : ℝ) / 2 * (P : ℝ) ^ ((5 : ℝ) / 2) ≤ (U : ℝ) := by
    have hUeq : (U : ℝ) = (P : ℝ) ^ (2 : ℕ) * (V : ℝ) := by push_cast [U]; rfl
    rw [hUeq]
    calc (1 : ℝ) / 2 * (P : ℝ) ^ ((5 : ℝ) / 2)
        = (P : ℝ) ^ (2 : ℕ) * ((1 : ℝ) / 2 * Real.sqrt (P : ℝ)) := by
            rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, show (5 : ℝ) / 2 = (2 : ℕ) + (1 : ℝ) / 2 by norm_num,
              Real.rpow_add hP_pos]; ring
      _ ≤ (P : ℝ) ^ (2 : ℕ) * (V : ℝ) := mul_le_mul_of_nonneg_left hV_lo (by positivity)
  have hX_lo : (1 : ℝ) / 4 * (P : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) := by
    have hXeq : (X : ℝ) = (U : ℝ) * (V : ℝ) := by push_cast [X]; rfl
    rw [hXeq]
    calc (1 : ℝ) / 4 * (P : ℝ) ^ (3 : ℕ)
        = ((1 : ℝ) / 2 * (P : ℝ) ^ ((5 : ℝ) / 2)) * ((1 : ℝ) / 2 * Real.sqrt (P : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
            calc (1 : ℝ) / 4 * (P : ℝ) ^ ((3 : ℕ) : ℝ)
                = (1 : ℝ) / 4 * ((P : ℝ) ^ ((5 : ℝ) / 2) * (P : ℝ) ^ ((1 : ℝ) / 2)) := by
                    rw [← Real.rpow_add hP_pos]; congr 2; norm_num
              _ = _ := by ring
      _ ≤ (U : ℝ) * (V : ℝ) := mul_le_mul hU_lo hV_lo (by positivity) (by positivity)
  have hU_pow : (U : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ 2 * (P : ℝ) ^ (-(23 : ℝ) / 32) := by
    calc (U : ℝ) ^ ((7 : ℝ) / 10 - s)
        ≤ (U : ℝ) ^ (-(23 : ℝ) / 80) :=
          Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith)
      _ ≤ ((1 : ℝ) / 2 * (P : ℝ) ^ ((5 : ℝ) / 2)) ^ (-(23 : ℝ) / 80) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hU_lo (by norm_num)
      _ = ((1 : ℝ) / 2) ^ (-(23 : ℝ) / 80) * ((P : ℝ) ^ ((5 : ℝ) / 2)) ^ (-(23 : ℝ) / 80) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
      _ ≤ 2 * (P : ℝ) ^ (-(23 : ℝ) / 32) := by
          have hhalf : ((1 : ℝ) / 2) ^ (-(23 : ℝ) / 80) ≤ 2 := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div, neg_neg]
            calc (2 : ℝ) ^ ((23 : ℝ) / 80) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have hPp : ((P : ℝ) ^ ((5 : ℝ) / 2)) ^ (-(23 : ℝ) / 80) = (P : ℝ) ^ (-(23 : ℝ) / 32) := by
            rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
          rw [hPp]
          exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hP_pos.le _)
  have hKU : K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ 1292 * (P : ℝ) ^ (-(59 : ℝ) / 160) := by
    calc K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)
        ≤ (646 * (P : ℝ) ^ ((7 : ℝ) / 20)) * (2 * (P : ℝ) ^ (-(23 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hU_pow hK_nn
      _ = 1292 * ((P : ℝ) ^ ((7 : ℝ) / 20) * (P : ℝ) ^ (-(23 : ℝ) / 32)) := by ring
      _ = 1292 * (P : ℝ) ^ (-(59 : ℝ) / 160) := by
          rw [← Real.rpow_add hP_pos]; congr 2; norm_num
  have hS1_split : ∑ d ∈ Icc 1 U, g d * (d : ℝ) ^ (-s) * ∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) =
      (∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ)) +
      gammaVal s * Lpartial g U s +
      ∑ d ∈ Icc 1 U, g d * (d : ℝ) ^ (-s) *
        (∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
          ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s)) := by
    unfold Lpartial
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hhs_eq : (d : ℝ) ^ (-s) * ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s)) =
        hsFun (X : ℝ) s (d : ℝ) := by
      unfold hsFun
      rw [Real.div_rpow (by positivity) hd_pos.le, div_eq_mul_inv ((X : ℝ) ^ (1 - s)),
        ← Real.rpow_neg hd_pos.le]
      have hd_comb : (d : ℝ) ^ (-s) * (d : ℝ) ^ (-(1 - s)) = (d : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      calc (d : ℝ) ^ (-s) * (((X : ℝ) ^ (1 - s) * (d : ℝ) ^ (-(1 - s)) - 1) / (1 - s))
          = ((X : ℝ) ^ (1 - s) * ((d : ℝ) ^ (-s) * (d : ℝ) ^ (-(1 - s))) - (d : ℝ) ^ (-s)) /
              (1 - s) := by ring
        _ = ((X : ℝ) ^ (1 - s) * (d : ℝ) ^ (-(1 : ℝ)) - (d : ℝ) ^ (-s)) / (1 - s) := by rw [hd_comb]
    calc g d * (d : ℝ) ^ (-s) * ∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s)
        = g d * ((d : ℝ) ^ (-s) * ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s))) +
          gammaVal s * (g d * (d : ℝ) ^ (-s)) +
          g d * (d : ℝ) ^ (-s) *
            (∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
              ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s)) := by ring
      _ = _ := by rw [hhs_eq]
  have hE1 : ∑ d ∈ Icc 1 U, g d * (d : ℝ) ^ (-s) *
        (∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
          ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s)) ≤ (1 : ℝ) / 100 := by
    have hX_neg : (X : ℝ) ^ (-s) ≤ 4 * (P : ℝ) ^ (-(237 : ℝ) / 80) := by
      calc (X : ℝ) ^ (-s) ≤ (X : ℝ) ^ (-(79 : ℝ) / 80) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (le_trans hU1 hUX)) (by linarith)
        _ ≤ ((1 : ℝ) / 4 * (P : ℝ) ^ (3 : ℕ)) ^ (-(79 : ℝ) / 80) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_lo (by norm_num)
        _ = ((1 : ℝ) / 4) ^ (-(79 : ℝ) / 80) * ((P : ℝ) ^ (3 : ℕ)) ^ (-(79 : ℝ) / 80) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (P : ℝ) ^ (-(237 : ℝ) / 80) := by
            have hq : ((1 : ℝ) / 4) ^ (-(79 : ℝ) / 80) ≤ 4 := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div, neg_neg]
              calc (4 : ℝ) ^ ((79 : ℝ) / 80) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := Real.rpow_one 4
            have hPp : ((P : ℝ) ^ (3 : ℕ)) ^ (-(79 : ℝ) / 80) = (P : ℝ) ^ (-(237 : ℝ) / 80) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
            rw [hPp]
            exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hP_pos.le _)
    calc ∑ d ∈ Icc 1 U, g d * (d : ℝ) ^ (-s) *
            (∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
              ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s))
        ≤ ∑ d ∈ Icc 1 U, dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d *
            (2 * (X : ℝ) ^ (-s)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hY1 : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [one_le_div hd_pos]; exact_mod_cast hd.2.trans hUX
          have hfl : Nat.floor ((X : ℝ) / (d : ℝ)) = X / d := Nat.floor_div_eq_div _ _
          have hem := sum_rpow_euler_maclaurin (by linarith) hs2 hY1
          rw [hfl] at hem
          have hdiv_pow : ((X : ℝ) / (d : ℝ)) ^ (-s) = (X : ℝ) ^ (-s) * (d : ℝ) ^ s := by
            rw [Real.div_rpow (by positivity) hd_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hd_pos.le, neg_neg]
          have htau3_nn : 0 ≤ dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d :=
            (abs_nonneg _).trans (hg_abs d hd.1)
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
          calc |g d| * (d : ℝ) ^ (-s) *
                |∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
                  ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s)|
              ≤ dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d * (d : ℝ) ^ (-s) *
                  (2 * ((X : ℝ) / (d : ℝ)) ^ (-s)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hg_abs d hd.1) (Real.rpow_nonneg hd_pos.le _))
                  hem (abs_nonneg _) (mul_nonneg htau3_nn (Real.rpow_nonneg hd_pos.le _))
            _ = dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d * (2 * (X : ℝ) ^ (-s)) *
                  ((d : ℝ) ^ (-s) * (d : ℝ) ^ s) := by rw [hdiv_pow]; ring
            _ = dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d * (2 * (X : ℝ) ^ (-s)) := by
                rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (∑ d ∈ Icc 1 U, dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d) *
            (2 * (X : ℝ) ^ (-s)) := by rw [← Finset.sum_mul]
      _ ≤ ((U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2) * (2 * (X : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_right (sum_tau3_le hU1) (by positivity)
      _ ≤ ((U : ℝ) * (17 * (U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2) * (2 * (4 * (P : ℝ) ^ (-(237 : ℝ) / 80))) := by
          have hlogU : (Real.log (U : ℝ) + 1) ^ 2 ≤ (17 * (U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 := by
            have h1 := log_add_one_le_17_rpow hU_ge1
            have h0 : 0 ≤ Real.log (U : ℝ) + 1 := by linarith [Real.log_nonneg hU_ge1]
            nlinarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogU hU_pos.le)
            (mul_le_mul_of_nonneg_left hX_neg (by norm_num)) (by positivity) (by positivity)
      _ = ((U : ℝ) * (17 * (U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2) * (8 * (P : ℝ) ^ (-(237 : ℝ) / 80)) := by ring
      _ ≤ (289 * (P : ℝ) ^ ((21 : ℝ) / 8)) * (8 * (P : ℝ) ^ (-(237 : ℝ) / 80)) := by
          have hU21 : (U : ℝ) * (17 * (U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 ≤ 289 * (P : ℝ) ^ ((21 : ℝ) / 8) := by
            have hsq : ((U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 = (U : ℝ) ^ ((1 : ℝ) / 20) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]; congr 1; norm_num
            have hUp : (U : ℝ) * (U : ℝ) ^ ((1 : ℝ) / 20) = (U : ℝ) ^ ((21 : ℝ) / 20) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (U : ℝ)]
              rw [← Real.rpow_add hU_pos]; congr 1; norm_num
            calc (U : ℝ) * (17 * (U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2
                = 289 * ((U : ℝ) * ((U : ℝ) ^ ((1 : ℝ) / 40)) ^ 2) := by ring
              _ = 289 * (U : ℝ) ^ ((21 : ℝ) / 20) := by rw [hsq, hUp]
              _ ≤ 289 * ((P : ℝ) ^ ((5 : ℝ) / 2)) ^ ((21 : ℝ) / 20) := by
                  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU_pos.le hU_hi (by norm_num)) (by norm_num)
              _ = 289 * (P : ℝ) ^ ((21 : ℝ) / 8) := by
                  rw [← Real.rpow_mul hP_pos.le]; congr 2; norm_num
          exact mul_le_mul_of_nonneg_right hU21 (by positivity)
      _ = 2312 * (P : ℝ) ^ (-(27 : ℝ) / 80) := by
          calc 289 * (P : ℝ) ^ ((21 : ℝ) / 8) * (8 * (P : ℝ) ^ (-(237 : ℝ) / 80))
              = 2312 * ((P : ℝ) ^ ((21 : ℝ) / 8) * (P : ℝ) ^ (-(237 : ℝ) / 80)) := by ring
            _ = 2312 * (P : ℝ) ^ (-(27 : ℝ) / 80) := by
                rw [← Real.rpow_add hP_pos]; congr 2; norm_num
      _ ≤ 2312 * (2 : ℝ) ^ (-21 : ℤ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hP_rbig (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (1 : ℝ) / 100 := by norm_num
  have hE2 : |gammaVal s * (Lpartial g U s - Ls)| ≤ (1 : ℝ) / 100 := by
    have htail_g : |Ls - Lpartial g U s| ≤ 5 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
      have hlim_rhs : Tendsto (fun Q : ℕ =>
          K * ((Q : ℝ) ^ ((7 : ℝ) / 10 - s) + 5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s)))
          atTop (nhds (5 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s))) := by
        have hq : Tendsto (fun Q : ℕ => (Q : ℝ) ^ ((7 : ℝ) / 10 - s)) atTop (nhds 0) := by
          have h0 := rpow_neg_tendsto_zero (by linarith : 0 < s - (7 : ℝ) / 10)
          refine (h0.comp (tendsto_sub_atTop_nat 1)).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
          simp only [Function.comp_apply, Nat.sub_add_cancel hQ]; congr 1; ring
        have hq' := (hq.add_const (5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s))).const_mul K
        simpa [mul_comm, mul_assoc, mul_left_comm] using hq'
      refine le_of_tendsto_of_tendsto ((hlims.sub_const _).abs) hlim_rhs ?_
      filter_upwards [Filter.eventually_gt_atTop U] with Q hUQ
      rw [Lpartial_sub_eq g s hUQ]
      exact abel_pow_tail_bound hK_nn hG_bound (by linarith) hU1 hUQ
    obtain ⟨hg0, hg1⟩ := gammaVal_bounds (by linarith : 0 < s)
    rw [abs_mul, abs_of_nonneg hg0, abs_sub_comm]
    calc gammaVal s * |Ls - Lpartial g U s|
        ≤ 1 * (5 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) :=
          mul_le_mul hg1 htail_g (abs_nonneg _) zero_le_one
      _ = 5 * (K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) := by ring
      _ ≤ 5 * (1292 * (P : ℝ) ^ (-(59 : ℝ) / 160)) := mul_le_mul_of_nonneg_left hKU (by norm_num)
      _ = 6460 * (P : ℝ) ^ (-(59 : ℝ) / 160) := by ring
      _ ≤ 6460 * (2 : ℝ) ^ (-23 : ℤ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hP_rbig (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (1 : ℝ) / 100 := by norm_num
  have hE3 : ∑ k ∈ Icc 1 V, (k : ℝ) ^ (-s) * ∑ d ∈ Icc (U + 1) (X / k), g d * (d : ℝ) ^ (-s) ≤
      (1 : ℝ) / 25 := by
    have hinner : ∀ k ∈ Icc 1 V,
        |∑ d ∈ Icc (U + 1) (X / k), g d * (d : ℝ) ^ (-s)| ≤ 6 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by
      intro k _
      by_cases hk : U < X / k
      · have hb := abel_pow_tail_bound (s := s) hK_nn hG_bound (by linarith) hU1 hk
        have hQ_le : ((X / k : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) ≤ (U : ℝ) ^ ((7 : ℝ) / 10 - s) :=
          Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast hk.le) (by linarith)
        exact hb.trans (by
          calc K * (((X / k : ℕ) : ℝ) ^ ((7 : ℝ) / 10 - s) + 5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s))
              ≤ K * ((U : ℝ) ^ ((7 : ℝ) / 10 - s) + 5 * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) :=
                mul_le_mul_of_nonneg_left (by linarith) hK_nn
            _ = 6 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s) := by ring)
      · have hemp : Icc (U + 1) (X / k) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, abs_zero]; positivity
    have hV_pow1 : (V : ℝ) ^ (1 - s) ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := by
      calc (V : ℝ) ^ (1 - s) ≤ (V : ℝ) ^ ((1 : ℝ) / 80) :=
            Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith)
        _ ≤ (Real.sqrt (P : ℝ)) ^ ((1 : ℝ) / 80) :=
            Real.rpow_le_rpow (by positivity) hV_hi (by norm_num)
        _ = (P : ℝ) ^ ((1 : ℝ) / 160) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
    have hV_log : Real.log (V : ℝ) + 1 ≤ 17 * (P : ℝ) ^ ((1 : ℝ) / 80) := by
      calc Real.log (V : ℝ) + 1 ≤ 17 * (V : ℝ) ^ ((1 : ℝ) / 40) := log_add_one_le_17_rpow hV_ge1
        _ ≤ 17 * (Real.sqrt (P : ℝ)) ^ ((1 : ℝ) / 40) := by gcongr
        _ = 17 * (P : ℝ) ^ ((1 : ℝ) / 80) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 2; norm_num
    calc ∑ k ∈ Icc 1 V, (k : ℝ) ^ (-s) * ∑ d ∈ Icc (U + 1) (X / k), g d * (d : ℝ) ^ (-s)
        ≤ ∑ k ∈ Icc 1 V, (k : ℝ) ^ (-s) * (6 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hinner k hk))
              (Real.rpow_nonneg (by positivity) _)
      _ = (∑ k ∈ Icc 1 V, (k : ℝ) ^ (-s)) * (6 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((V : ℝ) ^ (1 - s) * (Real.log (V : ℝ) + 1)) * (6 * K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) :=
          mul_le_mul_of_nonneg_right (sum_rpow_neg_le hs2.le (by omega)) (by positivity)
      _ ≤ ((P : ℝ) ^ ((1 : ℝ) / 160) * (17 * (P : ℝ) ^ ((1 : ℝ) / 80))) *
            (6 * (1292 * (P : ℝ) ^ (-(59 : ℝ) / 160))) := by
          refine mul_le_mul
            (mul_le_mul hV_pow1 hV_log (by linarith [Real.log_nonneg hV_ge1]) (Real.rpow_nonneg hP_pos.le _))
            (by linarith) (by positivity) (by positivity)
      _ = 131784 * (P : ℝ) ^ (-(7 : ℝ) / 20) := by
          have hcomb : (P : ℝ) ^ ((1 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 80) *
              (P : ℝ) ^ (-(59 : ℝ) / 160) = (P : ℝ) ^ (-(7 : ℝ) / 20) := by
            rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; norm_num
          calc (P : ℝ) ^ ((1 : ℝ) / 160) * (17 * (P : ℝ) ^ ((1 : ℝ) / 80)) *
                (6 * (1292 * (P : ℝ) ^ (-(59 : ℝ) / 160)))
              = 131784 * ((P : ℝ) ^ ((1 : ℝ) / 160) * (P : ℝ) ^ ((1 : ℝ) / 80) *
                  (P : ℝ) ^ (-(59 : ℝ) / 160)) := by ring
            _ = 131784 * (P : ℝ) ^ (-(7 : ℝ) / 20) := by rw [hcomb]
      _ ≤ 131784 * (2 : ℝ) ^ (-22 : ℤ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hP_rbig (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (1 : ℝ) / 25 := by norm_num
  have hE4 : |(((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) -
      ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ)| ≤ (7 : ℝ) / 50 := by
    have htb := abel_hs_tail_bound_UV hK_nn hU1 hV2 hG_bound (by linarith) hs2 hlim1 hlims
    have hV325 : (V : ℝ) ^ ((3 : ℝ) / 25) ≤ (P : ℝ) ^ ((3 : ℝ) / 50) := by
      calc (V : ℝ) ^ ((3 : ℝ) / 25) ≤ (Real.sqrt (P : ℝ)) ^ ((3 : ℝ) / 25) :=
            Real.rpow_le_rpow (by positivity) hV_hi (by norm_num)
        _ = (P : ℝ) ^ ((3 : ℝ) / 50) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
    calc |(((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) -
            ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ)|
        ≤ 54 * (V : ℝ) ^ ((3 : ℝ) / 25) * (K * (U : ℝ) ^ ((7 : ℝ) / 10 - s)) :=
          htb.trans_eq (by ring)
      _ ≤ 54 * (P : ℝ) ^ ((3 : ℝ) / 50) * (1292 * (P : ℝ) ^ (-(59 : ℝ) / 160)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV325 (by norm_num)) hKU (by positivity) (by positivity)
      _ = 69768 * ((P : ℝ) ^ ((3 : ℝ) / 50) * (P : ℝ) ^ (-(59 : ℝ) / 160)) := by ring
      _ = 69768 * (P : ℝ) ^ (-(247 : ℝ) / 800) := by
          rw [← Real.rpow_add hP_pos]; congr 2; norm_num
      _ ≤ 69768 * (2 : ℝ) ^ (-19 : ℤ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_two_pow hP_rbig (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ (7 : ℝ) / 50 := by norm_num
  have hzeta_eq : (((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) +
      gammaVal s * Ls =
      ((X : ℝ) ^ (1 - s) / (1 - s)) * L1 + zetaVal s * Ls := by
    unfold zetaVal; ring
  have hE4_lo : ∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ) ≤
      (((X : ℝ) ^ (1 - s) / (1 - s)) * L1 - (1 / (1 - s)) * Ls) + (7 : ℝ) / 50 := by
    linarith only [abs_le.mp hE4]
  have hE2_lo : gammaVal s * Lpartial g U s ≤ gammaVal s * Ls + (1 : ℝ) / 100 := by
    have hdiff : gammaVal s * Lpartial g U s - gammaVal s * Ls =
        gammaVal s * (Lpartial g U s - Ls) := by ring
    linarith only [abs_le.mp hE2, hdiff]
  have h1 : (8 : ℝ) / 5 ≤ (∑ d ∈ Icc 1 U, g d * hsFun (X : ℝ) s (d : ℝ)) +
      gammaVal s * Lpartial g U s +
      (∑ d ∈ Icc 1 U, g d * (d : ℝ) ^ (-s) *
        (∑ k ∈ Icc 1 (X / d), (k : ℝ) ^ (-s) -
          ((((X : ℝ) / (d : ℝ)) ^ (1 - s) - 1) / (1 - s) + gammaVal s))) +
      ∑ k ∈ Icc 1 V, (k : ℝ) ^ (-s) * ∑ d ∈ Icc (U + 1) (X / k), g d * (d : ℝ) ^ (-s) := by
    have h := hsum_ge
    rw [hhyp, hS1_split] at h
    exact h
  linarith only [h1, hE1, hE2_lo, hE3, hE4_lo, hzeta_eq]

private lemma Lderiv_bound_two_exc {f₃ : ℕ → ℝ} {M₃ : ℝ} {P N₀ : ℕ}
    (hM₃_nn : 0 ≤ M₃)
    (hf₃_pv : ∀ a b : ℕ, |∑ n ∈ Icc a b, f₃ n| ≤ M₃)
    (hf₃1 : ∀ n : ℕ, |f₃ n| ≤ 1)
    (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hlogP_ge44 : (44 : ℝ) ≤ Real.log (P : ℝ))
    (hM₃_le_P : M₃ ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1))
    (hN₀_ge4 : 4 ≤ N₀)
    (hN₀_lt : Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) < ((N₀ + 1 : ℕ) : ℝ))
    (hN₀_le_P35 : (N₀ : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 5))
    (hN₀1_le_P35 : ((N₀ + 1 : ℕ) : ℝ) ≤ 2 * (P : ℝ) ^ ((3 : ℝ) / 5))
    {ξ : ℝ} (hξ1 : (79 : ℝ) / 80 ≤ ξ) (hξ2 : ξ ≤ 1) :
    |Lderiv f₃ ξ| ≤ (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) := by linarith
  have hb := abs_Lderiv_le hM₃_nn hf₃_pv hf₃1 (by linarith) hξ2 hN₀_ge4
  have hN₀_rpow : (N₀ : ℝ) ^ (1 - ξ) ≤ (P : ℝ) ^ ((3 : ℝ) / 400) := by
    calc (N₀ : ℝ) ^ (1 - ξ) ≤ ((P : ℝ) ^ ((3 : ℝ) / 5)) ^ (1 - ξ) :=
          Real.rpow_le_rpow (by positivity) hN₀_le_P35 (by linarith)
      _ = (P : ℝ) ^ ((3 : ℝ) / 5 * (1 - ξ)) := by rw [← Real.rpow_mul hP_pos.le]
      _ ≤ (P : ℝ) ^ ((3 : ℝ) / 400) :=
          Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
  have hlogN₀ : Real.log (N₀ : ℝ) ≤ (3 : ℝ) / 5 * Real.log (P : ℝ) := by
    calc Real.log (N₀ : ℝ) ≤ Real.log ((P : ℝ) ^ ((3 : ℝ) / 5)) :=
          Real.log_le_log (by positivity) hN₀_le_P35
      _ = (3 : ℝ) / 5 * Real.log (P : ℝ) := Real.log_rpow hP_pos _
  have hlogN₀1 : Real.log ((N₀ + 1 : ℕ) : ℝ) ≤ (3 : ℝ) / 5 * Real.log (P : ℝ) + 1 := by
    have h2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc Real.log ((N₀ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (P : ℝ) ^ ((3 : ℝ) / 5)) :=
          Real.log_le_log (by positivity) hN₀1_le_P35
      _ = Real.log 2 + Real.log ((P : ℝ) ^ ((3 : ℝ) / 5)) :=
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hP_pos _).ne'
      _ = Real.log 2 + (3 : ℝ) / 5 * Real.log (P : ℝ) := by rw [Real.log_rpow hP_pos]
      _ ≤ (3 : ℝ) / 5 * Real.log (P : ℝ) + 1 := by linarith
  have hterm2 : M₃ * Real.log ((N₀ + 1 : ℕ) : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ (-ξ) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) := by
    have hfac : ((N₀ + 1 : ℕ) : ℝ) ^ (-ξ) =
        ((N₀ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) * ((N₀ + 1 : ℕ) : ℝ) ^ (1 - ξ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hMN : M₃ * ((N₀ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hM₃_le_P.trans hN₀_lt.le
    have hN1_pow : ((N₀ + 1 : ℕ) : ℝ) ^ (1 - ξ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((3 : ℝ) / 400) := by
      calc ((N₀ + 1 : ℕ) : ℝ) ^ (1 - ξ) ≤ (2 * (P : ℝ) ^ ((3 : ℝ) / 5)) ^ (1 - ξ) :=
            Real.rpow_le_rpow (by positivity) hN₀1_le_P35 (by linarith)
        _ = (2 : ℝ) ^ (1 - ξ) * ((P : ℝ) ^ ((3 : ℝ) / 5)) ^ (1 - ξ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP_pos.le _)
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((3 : ℝ) / 400) := by
            rw [← Real.rpow_mul hP_pos.le]
            exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith))
              (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg (by norm_num) _)
    calc M₃ * Real.log ((N₀ + 1 : ℕ) : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ (-ξ)
        = (M₃ * ((N₀ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ))) * ((N₀ + 1 : ℕ) : ℝ) ^ (1 - ξ) *
            Real.log ((N₀ + 1 : ℕ) : ℝ) := by rw [hfac]; ring
      _ ≤ 1 * ((2 : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((3 : ℝ) / 400)) *
            ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) := by
          have hlog1_nn : 0 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀ + 1))
          exact mul_le_mul
            (mul_le_mul hMN hN1_pow (Real.rpow_nonneg (by positivity) _) zero_le_one)
            hlogN₀1 hlog1_nn (by positivity)
      _ = _ := by ring
  have h2_80 : (2 : ℝ) ^ ((1 : ℝ) / 80) ≤ (6 : ℝ) / 5 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 80) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (6 : ℝ) / 5 := by
          have h4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ ((6 : ℝ) / 5) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by decide : 4 ≠ 0)).mp h4
  have hcomb : (N₀ : ℝ) ^ (1 - ξ) * Real.log (N₀ : ℝ) * (Real.log (N₀ : ℝ) + 1) +
      M₃ * Real.log ((N₀ + 1 : ℕ) : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ (-ξ) ≤
      (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
    have ht1 : (N₀ : ℝ) ^ (1 - ξ) * Real.log (N₀ : ℝ) * (Real.log (N₀ : ℝ) + 1) ≤
        (P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ)) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) := by
      have h0 : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀))
      exact mul_le_mul (mul_le_mul hN₀_rpow hlogN₀ h0 (Real.rpow_nonneg hP_pos.le _))
        (by linarith only [hlogN₀]) (by linarith only [h0]) (by positivity)
    have ht2 : M₃ * Real.log ((N₀ + 1 : ℕ) : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ (-ξ) ≤
        (P : ℝ) ^ ((3 : ℝ) / 400) * ((6 : ℝ) / 5 * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1)) := by
      have hnn : 0 ≤ (P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h2_80 hnn
      have h1 : (2 : ℝ) ^ ((1 : ℝ) / 80) * ((P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1)) =
          (2 : ℝ) ^ ((1 : ℝ) / 80) * (P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) := by ring
      have h2 : (6 : ℝ) / 5 * ((P : ℝ) ^ ((3 : ℝ) / 400) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1)) =
          (P : ℝ) ^ ((3 : ℝ) / 400) * ((6 : ℝ) / 5 * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1)) := by ring
      linarith only [hterm2, hmul, h1, h2]
    have hpoly : ((3 : ℝ) / 5 * Real.log (P : ℝ)) * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) +
        (6 : ℝ) / 5 * ((3 : ℝ) / 5 * Real.log (P : ℝ) + 1) ≤ ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
      nlinarith only [hlogP_ge44]
    have hmul_poly := mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hP_pos.le ((3 : ℝ) / 400))
    rw [mul_add, ← mul_assoc] at hmul_poly
    linarith only [ht1, ht2, hmul_poly]
  exact hb.trans hcomb

private lemma two_exceptions_subcaseB_false {f₁ f₂ f₃ : ℕ → ℝ} {M₁ M₂ M₃ : ℝ} {P X N₀ : ℕ}
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hM₃_nn : 0 ≤ M₃)
    (hf₁_pv : ∀ a b : ℕ, |∑ n ∈ Icc a b, f₁ n| ≤ M₁)
    (hf₂_pv : ∀ a b : ℕ, |∑ n ∈ Icc a b, f₂ n| ≤ M₂)
    (hf₃_pv : ∀ a b : ℕ, |∑ n ∈ Icc a b, f₃ n| ≤ M₃)
    (hf₃1 : ∀ n : ℕ, |f₃ n| ≤ 1)
    (hP_pos : (0 : ℝ) < (P : ℝ)) (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hlogP_ge44 : (44 : ℝ) ≤ Real.log (P : ℝ))
    (hM₃_le_P : M₃ ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1))
    (hL₁_nn : 0 ≤ Lval f₁ 1) (hL₂_nn : 0 ≤ Lval f₂ 1) (hL₃_nn : 0 ≤ Lval f₃ 1)
    (hL12_le : Lval f₁ 1 * Lval f₂ 1 ≤ (625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16))
    (hX_le_P3 : (X : ℝ) ≤ (P : ℝ) ^ (3 : ℕ))
    (hstep2 : ∀ s : ℝ, (79 : ℝ) / 80 ≤ s → s < 1 →
      (8 : ℝ) / 5 ≤ ((X : ℝ) ^ (1 - s) / (1 - s)) * (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1) +
        zetaVal s * (Lval f₁ s * Lval f₂ s * Lval f₃ s) + (1 : ℝ) / 5)
    (hN₀_ge4 : 4 ≤ N₀)
    (hN₀_lt : Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) < ((N₀ + 1 : ℕ) : ℝ))
    (hN₀_le_P35 : (N₀ : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 5))
    (hN₀1_le_P35 : ((N₀ + 1 : ℕ) : ℝ) ≤ 2 * (P : ℝ) ^ ((3 : ℝ) / 5))
    (hL₃_sign : Lval f₃ ((79 : ℝ) / 80) < 0) : False := by
  have hL₃_deriv_le : ∀ ξ : ℝ, (79 : ℝ) / 80 ≤ ξ → ξ ≤ 1 →
      |Lderiv f₃ ξ| ≤ (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 :=
    fun _ hξ1 hξ2 => Lderiv_bound_two_exc hM₃_nn hf₃_pv hf₃1 hP_pos hP_ge1 hlogP_ge44
      hM₃_le_P hN₀_ge4 hN₀_lt hN₀_le_P35 hN₀1_le_P35 hξ1 hξ2
  have hlog_bound : Real.log (P : ℝ) * (P : ℝ) ^ (-(7 : ℝ) / 800) ≤ 43 := by
    have h1 := log_le_rpow_div_e hP_pos (by norm_num : (0 : ℝ) < (7 : ℝ) / 800)
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP_pos.le (-(7 : ℝ) / 800))
    have hcancel : (P : ℝ) ^ ((7 : ℝ) / 800) / ((7 : ℝ) / 800 * Real.exp 1) * (P : ℝ) ^ (-(7 : ℝ) / 800) =
        1 / ((7 : ℝ) / 800 * Real.exp 1) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hP_pos, show (7 : ℝ) / 800 + -(7 : ℝ) / 800 = 0 by norm_num,
        Real.rpow_zero]
    rw [hcancel] at hmul
    have hle43 : 1 / ((7 : ℝ) / 800 * Real.exp 1) ≤ 43 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [he]
    linarith only [hmul, hle43]
  by_cases hL₃_zero : Lval f₃ 1 = 0
  · have hcont1 := (continuousOn_Lval hM₁_nn hf₁_pv).continuousWithinAt
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    have hcont2 := (continuousOn_Lval hM₂_nn hf₂_pv).continuousWithinAt
      (Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    have hL12_strict : |Lval f₁ 1 * Lval f₂ 1| < (600 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16) := by
      rw [abs_of_nonneg (mul_nonneg hL₁_nn hL₂_nn)]
      have hposP : 0 < (P : ℝ) ^ (-(1 : ℝ) / 16) := Real.rpow_pos_of_pos hP_pos _
      linarith only [hL12_le, hposP]
    have hcont12 : ContinuousWithinAt (fun t => |Lval f₁ t * Lval f₂ t|)
        (Set.Icc ((49 : ℝ) / 50) 1) 1 := (hcont1.mul hcont2).abs
    have hε_pos : 0 < (600 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16) - |Lval f₁ 1 * Lval f₂ 1| := by
      linarith only [hL12_strict]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont12 _ hε_pos
    set s : ℝ := max ((79 : ℝ) / 80) (1 - δ / 2)
    have hs1 : (79 : ℝ) / 80 ≤ s := le_max_left _ _
    have hs2 : s < 1 := max_lt (by norm_num) (by linarith only [hδ_pos])
    have hs_mem : s ∈ Set.Icc ((49 : ℝ) / 50) 1 := ⟨by linarith only [hs1], hs2.le⟩
    have hs_dist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith only [hs2])]; dsimp [s]
      have hle : 1 - δ / 2 ≤ max ((79 : ℝ) / 80) (1 - δ / 2) := le_max_right _ _
      linarith only [hle, hδ_pos]
    have h12_s : |Lval f₁ s * Lval f₂ s| ≤ (600 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16) := by
      have hd := hδ hs_mem hs_dist
      rw [Real.dist_eq] at hd
      linarith only [(abs_le.mp hd.le).2]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (Lval f₃) (Lderiv f₃) hs2
      ((continuousOn_Lval hM₃_nn hf₃_pv).mono (Set.Icc_subset_Icc (by linarith only [hs1]) le_rfl))
      (fun x hx => hasDerivAt_Lval hM₃_nn hf₃_pv ⟨by linarith only [hx.1, hs1], by linarith only [hx.2]⟩)
    have hL₃s : |Lval f₃ s| ≤ (1 - s) * ((P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2) := by
      have heq : Lval f₃ s = -(1 - s) * Lderiv f₃ ξ := by
        rw [hslope, hL₃_zero, zero_sub]
        field_simp [show 1 - s ≠ 0 by linarith only [hs2]]
      rw [heq, abs_mul, abs_neg, abs_of_pos (by linarith only [hs2] : 0 < 1 - s)]
      exact mul_le_mul_of_nonneg_left (hL₃_deriv_le ξ (by linarith only [hξ.1, hs1]) hξ.2.le) (by linarith only [hs2])
    have hz_abs := (zetaVal_bounds (by linarith only [hs1] : 0 < s) hs2).2
    have hsec : |zetaVal s * (Lval f₁ s * Lval f₂ s * Lval f₃ s)| ≤ (13 : ℝ) / 10 := by
      have hz3 : |zetaVal s| * |Lval f₃ s| ≤ (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
        calc |zetaVal s| * |Lval f₃ s|
            ≤ (1 / (1 - s)) * ((1 - s) * ((P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2)) :=
              mul_le_mul hz_abs hL₃s (abs_nonneg _) (by positivity)
          _ = (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
              field_simp [show 1 - s ≠ 0 by linarith only [hs2]]
      have hPpow : (P : ℝ) ^ (-(1 : ℝ) / 16) * (P : ℝ) ^ ((3 : ℝ) / 400) ≤ (P : ℝ) ^ (-(7 : ℝ) / 400) := by
        rw [← Real.rpow_add hP_pos]
        exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      rw [abs_mul, abs_mul]
      calc |zetaVal s| * (|Lval f₁ s * Lval f₂ s| * |Lval f₃ s|)
          = |Lval f₁ s * Lval f₂ s| * (|zetaVal s| * |Lval f₃ s|) := by ring
        _ ≤ ((600 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16)) *
              ((P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2) :=
            mul_le_mul h12_s hz3 (by positivity) (by positivity)
        _ = (600 : ℝ)⁻¹ * (25 : ℝ) / 64 * (((P : ℝ) ^ (-(1 : ℝ) / 16) * (P : ℝ) ^ ((3 : ℝ) / 400)) *
              (Real.log (P : ℝ)) ^ 2) := by ring
        _ ≤ (600 : ℝ)⁻¹ * (25 : ℝ) / 64 * ((P : ℝ) ^ (-(7 : ℝ) / 400) * (Real.log (P : ℝ)) ^ 2) := by
            gcongr
        _ = (600 : ℝ)⁻¹ * (25 : ℝ) / 64 * (Real.log (P : ℝ) * (P : ℝ) ^ (-(7 : ℝ) / 800)) ^ 2 := by
            have hsqP : ((P : ℝ) ^ (-(7 : ℝ) / 800)) ^ 2 = (P : ℝ) ^ (-(7 : ℝ) / 400) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
            rw [mul_pow, hsqP]; ring
        _ ≤ (600 : ℝ)⁻¹ * (25 : ℝ) / 64 * 43 ^ 2 := by
            have hnn : 0 ≤ Real.log (P : ℝ) * (P : ℝ) ^ (-(7 : ℝ) / 800) :=
              mul_nonneg (Real.log_nonneg hP_ge1) (Real.rpow_nonneg hP_pos.le _)
            nlinarith only [hnn, hlog_bound]
        _ ≤ (13 : ℝ) / 10 := by norm_num
    have hstep := hstep2 s hs1 hs2
    rw [hL₃_zero, mul_zero, mul_zero, zero_add] at hstep
    linarith only [hstep, (abs_le.mp hsec).2]
  · have hL₃_pos : 0 < Lval f₃ 1 := lt_of_le_of_ne hL₃_nn (Ne.symm hL₃_zero)
    have hcont3 : ContinuousOn (Lval f₃) (Set.Icc ((79 : ℝ) / 80) 1) :=
      (continuousOn_Lval hM₃_nn hf₃_pv).mono
        (Set.Icc_subset_Icc (by norm_num : (49 : ℝ) / 50 ≤ (79 : ℝ) / 80) le_rfl)
    have hivt := intermediate_value_Icc (by norm_num : (79 : ℝ) / 80 ≤ 1) hcont3
    obtain ⟨β, hβ_mem, hβ_zero⟩ := hivt ⟨hL₃_sign.le, hL₃_pos.le⟩
    have hβ_lt1 : β < 1 := by
      rcases eq_or_lt_of_le hβ_mem.2 with rfl | hlt
      · linarith only [hβ_zero, hL₃_pos]
      · exact hlt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (Lval f₃) (Lderiv f₃) hβ_lt1
      (hcont3.mono (Set.Icc_subset_Icc hβ_mem.1 le_rfl))
      (fun x hx => hasDerivAt_Lval hM₃_nn hf₃_pv ⟨by linarith only [hx.1, hβ_mem.1], by linarith only [hx.2]⟩)
    have hL₃_div : Lval f₃ 1 / (1 - β) ≤ (P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2 := by
      have heq : Lval f₃ 1 / (1 - β) = Lderiv f₃ ξ := by rw [hslope, hβ_zero, sub_zero]
      rw [heq]
      exact (le_abs_self _).trans (hL₃_deriv_le ξ (by linarith only [hξ.1, hβ_mem.1]) hξ.2.le)
    have hstep := hstep2 β hβ_mem.1 hβ_lt1
    rw [hβ_zero, mul_zero, mul_zero, add_zero] at hstep
    have hX_pow : (X : ℝ) ^ (1 - β) ≤ (P : ℝ) ^ ((3 : ℝ) / 80) := by
      calc (X : ℝ) ^ (1 - β) ≤ ((P : ℝ) ^ (3 : ℕ)) ^ (1 - β) :=
            Real.rpow_le_rpow (by positivity) hX_le_P3 (by linarith only [hβ_lt1])
        _ = (P : ℝ) ^ (3 * (1 - β)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1
        _ ≤ (P : ℝ) ^ ((3 : ℝ) / 80) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith only [hβ_mem.1])
    have hmainB : ((X : ℝ) ^ (1 - β) / (1 - β)) * (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1) ≤ (12 : ℝ) / 10 := by
      have hrew : ((X : ℝ) ^ (1 - β) / (1 - β)) * (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1) =
          (X : ℝ) ^ (1 - β) * (Lval f₁ 1 * Lval f₂ 1) * (Lval f₃ 1 / (1 - β)) := by ring
      rw [hrew]
      calc (X : ℝ) ^ (1 - β) * (Lval f₁ 1 * Lval f₂ 1) * (Lval f₃ 1 / (1 - β))
          ≤ (P : ℝ) ^ ((3 : ℝ) / 80) * ((625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16)) *
              ((P : ℝ) ^ ((3 : ℝ) / 400) * ((5 : ℝ) / 8 * Real.log (P : ℝ)) ^ 2) :=
            mul_le_mul
              (mul_le_mul hX_pow hL12_le (mul_nonneg hL₁_nn hL₂_nn) (Real.rpow_nonneg hP_pos.le _))
              hL₃_div (div_nonneg hL₃_nn (by linarith only [hβ_lt1])) (by positivity)
        _ = (1 : ℝ) / 1600 * (Real.log (P : ℝ) * (P : ℝ) ^ (-(7 : ℝ) / 800)) ^ 2 := by
            have hsqP : ((P : ℝ) ^ (-(7 : ℝ) / 800)) ^ 2 = (P : ℝ) ^ (-(7 : ℝ) / 400) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
            have hcomb : (P : ℝ) ^ ((3 : ℝ) / 80) * (P : ℝ) ^ (-(1 : ℝ) / 16) * (P : ℝ) ^ ((3 : ℝ) / 400) =
                (P : ℝ) ^ (-(7 : ℝ) / 400) := by
              rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; norm_num
            rw [mul_pow (Real.log (P : ℝ)), hsqP, ← hcomb]; ring
        _ ≤ (1 : ℝ) / 1600 * 43 ^ 2 := by
            have hnn : 0 ≤ Real.log (P : ℝ) * (P : ℝ) ^ (-(7 : ℝ) / 800) :=
              mul_nonneg (Real.log_nonneg hP_ge1) (Real.rpow_nonneg hP_pos.le _)
            nlinarith only [hnn, hlog_bound]
        _ ≤ (12 : ℝ) / 10 := by norm_num
    linarith only [hstep, hmainB]

private lemma two_exceptions_false {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    (hD₁_big : 2 ^ 32 ≤ D₁) (hD₂_big : 2 ^ 32 ≤ D₂) (hne : D₁ ≠ D₂)
    {χ₁ : DirichletCharacter ℂ D₁} {χ₂ : DirichletCharacter ℂ D₂}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive)
    (hreal₁ : ∀ n : ℕ, χ₁ (n : ZMod D₁) = ((χ₁ (n : ZMod D₁)).re : ℂ) ∧
      ((χ₁ (n : ZMod D₁)).re = 0 ∨ (χ₁ (n : ZMod D₁)).re = 1 ∨ (χ₁ (n : ZMod D₁)).re = -1))
    (hreal₂ : ∀ n : ℕ, χ₂ (n : ZMod D₂) = ((χ₂ (n : ZMod D₂)).re : ℂ) ∧
      ((χ₂ (n : ZMod D₂)).re = 0 ∨ (χ₂ (n : ZMod D₂)).re = 1 ∨ (χ₂ (n : ZMod D₂)).re = -1))
    (hsmall₁ : Lval (chiRe χ₁) 1 < (25 : ℝ)⁻¹ * (D₁ : ℝ) ^ (-(1 : ℝ) / 16))
    (hsmall₂ : Lval (chiRe χ₂) 1 < (25 : ℝ)⁻¹ * (D₂ : ℝ) ^ (-(1 : ℝ) / 16)) :
    False := by
  let _ : NeZero (D₁.lcm D₂) := ⟨Nat.lcm_ne_zero (by omega) (by omega)⟩
  set χp := DirichletCharacter.mul χ₁ χ₂
  set D₃ := χp.conductor
  let _ : NeZero D₃ := ⟨χp.conductor_ne_zero⟩
  set χ₃ := χp.primitiveCharacter
  have hχp_ne1 : χp ≠ 1 := crossLevelMul_ne_one_of_primitive_of_ne χ₁ χ₂ hprim₁ hprim₂ hne
  have hχ₃_ne1 : χ₃ ≠ 1 := by
    intro h1; apply hχp_ne1; rw [← χp.changeLevel_primitiveCharacter]
    change DirichletCharacter.changeLevel _ χ₃ = 1; rw [h1]; simp
  have hD₃_ge3 : 3 ≤ D₃ := three_le_level_of_ne_one χ₃ hχ₃_ne1
  have hprim₃ : χ₃.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χp
  have hsq₁ : χ₁ ^ 2 = 1 := dirichlet_sq_eq_one_of_isReal hreal₁
  have hsq₂ : χ₂ ^ 2 = 1 := dirichlet_sq_eq_one_of_isReal hreal₂
  have hsqp : χp ^ 2 = 1 := by
    change (DirichletCharacter.changeLevel (Nat.dvd_lcm_left D₁ D₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_lcm_right D₁ D₂) χ₂) ^ 2 = 1
    rw [mul_pow, ← map_pow, hsq₁, map_one, ← map_pow, hsq₂, map_one, one_mul]
  have hsq₃ : χ₃ ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective χp.conductor_dvd_level
    rw [map_pow, χp.changeLevel_primitiveCharacter, hsqp, map_one]
  have hreal₃ := isReal_of_dirichlet_sq_eq_one hsq₃
  set P : ℕ := D₁ * D₂
  have hP_big : 2 ^ 64 ≤ P := by
    calc 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by norm_num
      _ ≤ D₁ * D₂ := Nat.mul_le_mul hD₁_big hD₂_big
  have hP_rbig : (2 : ℝ) ^ (64 : ℕ) ≤ (P : ℝ) := by exact_mod_cast hP_big
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hD₃_le_P : D₃ ≤ P := Nat.le_of_dvd (by positivity)
    (dvd_trans χp.conductor_dvd_level (Nat.lcm_dvd_mul D₁ D₂))
  set f₁ : ℕ → ℝ := chiRe χ₁
  set f₂ : ℕ → ℝ := chiRe χ₂
  set f₃ : ℕ → ℝ := chiRe χ₃
  set M₁ : ℝ := Real.sqrt (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1)
  set M₂ : ℝ := Real.sqrt (D₂ : ℝ) * (Real.log (D₂ : ℝ) + 1)
  set M₃ : ℝ := Real.sqrt (D₃ : ℝ) * (Real.log (D₃ : ℝ) + 1)
  have hM₁_ge1 : 1 ≤ M₁ := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (D₁ : ℝ) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ D₁)
    have hlog1 : (1 : ℝ) ≤ Real.log (D₁ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D₁) : (1 : ℝ) ≤ (D₁ : ℝ))]
    dsimp [M₁]; nlinarith
  have hM₂_ge1 : 1 ≤ M₂ := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (D₂ : ℝ) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ D₂)
    have hlog1 : (1 : ℝ) ≤ Real.log (D₂ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D₂) : (1 : ℝ) ≤ (D₂ : ℝ))]
    dsimp [M₂]; nlinarith
  have hM₃_ge1 : 1 ≤ M₃ := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (D₃ : ℝ) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ D₃)
    have hlog1 : (1 : ℝ) ≤ Real.log (D₃ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D₃) : (1 : ℝ) ≤ (D₃ : ℝ))]
    dsimp [M₃]; nlinarith
  have hf₁_pv := polya_vinogradov_re (by omega) hprim₁
  have hf₂_pv := polya_vinogradov_re (by omega) hprim₂
  have hf₃_pv := polya_vinogradov_re (by omega) hprim₃
  have hf₁1 := abs_chiRe_le_one hreal₁
  have hf₂1 := abs_chiRe_le_one hreal₂
  have hf₃1 := abs_chiRe_le_one hreal₃
  have hM₃_le_P : M₃ ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) := by
    have hD₃_r : (D₃ : ℝ) ≤ (P : ℝ) := by exact_mod_cast hD₃_le_P
    exact mul_le_mul (Real.sqrt_le_sqrt hD₃_r)
      (by linarith [Real.log_le_log (by positivity) hD₃_r])
      (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D₃) : (1 : ℝ) ≤ (D₃ : ℝ))])
      (Real.sqrt_nonneg _)
  have hM₁_nn : 0 ≤ M₁ := by linarith only [hM₁_ge1]
  have hM₂_nn : 0 ≤ M₂ := by linarith only [hM₂_ge1]
  have hM₃_nn : 0 ≤ M₃ := by linarith only [hM₃_ge1]
  have hM123_le : 38 * (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3) ≤ 646 * (P : ℝ) ^ ((7 : ℝ) / 20) := by
    have hlog_sum : Real.log (D₁ : ℝ) + Real.log (D₂ : ℝ) = Real.log (P : ℝ) := by
      rw [← Real.log_mul (by exact_mod_cast (by omega : D₁ ≠ 0))
        (by exact_mod_cast (by omega : D₂ ≠ 0))]
      push_cast [P]; rfl
    have hlog_amgm : (Real.log (D₁ : ℝ) + 1) * (Real.log (D₂ : ℝ) + 1) ≤
        (1 : ℝ) / 4 * (Real.log (P : ℝ) + 2) ^ 2 := by
      rw [← hlog_sum]
      have hsq := sq_nonneg ((Real.log (D₁ : ℝ) + 1) - (Real.log (D₂ : ℝ) + 1))
      have hid : (1 : ℝ) / 4 * (Real.log (D₁ : ℝ) + Real.log (D₂ : ℝ) + 2) ^ 2 -
          (Real.log (D₁ : ℝ) + 1) * (Real.log (D₂ : ℝ) + 1) =
          (1 : ℝ) / 4 * ((Real.log (D₁ : ℝ) + 1) - (Real.log (D₂ : ℝ) + 1)) ^ 2 := by ring
      linarith only [hsq, hid]
    have hsqrt12 : Real.sqrt (D₁ : ℝ) * Real.sqrt (D₂ : ℝ) = Real.sqrt (P : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; push_cast [P]; rfl
    have hprod : M₁ * M₂ * M₃ ≤ (1 : ℝ) / 4 * (P : ℝ) * (Real.log (P : ℝ) + 2) ^ 3 := by
      have h12 : M₁ * M₂ ≤ Real.sqrt (P : ℝ) * ((1 : ℝ) / 4 * (Real.log (P : ℝ) + 2) ^ 2) := by
        calc M₁ * M₂ = (Real.sqrt (D₁ : ℝ) * Real.sqrt (D₂ : ℝ)) *
              ((Real.log (D₁ : ℝ) + 1) * (Real.log (D₂ : ℝ) + 1)) := by dsimp [M₁, M₂]; ring
          _ ≤ Real.sqrt (P : ℝ) * ((1 : ℝ) / 4 * (Real.log (P : ℝ) + 2) ^ 2) := by
              rw [hsqrt12]
              exact mul_le_mul_of_nonneg_left hlog_amgm (Real.sqrt_nonneg _)
      have hM₃_le_P2 : M₃ ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 2) :=
        hM₃_le_P.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
      calc M₁ * M₂ * M₃ ≤ (Real.sqrt (P : ℝ) * ((1 : ℝ) / 4 * (Real.log (P : ℝ) + 2) ^ 2)) *
            (Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 2)) :=
            mul_le_mul h12 hM₃_le_P2 hM₃_nn (by positivity)
        _ = (1 : ℝ) / 4 * (Real.sqrt (P : ℝ) * Real.sqrt (P : ℝ)) * (Real.log (P : ℝ) + 2) ^ 3 := by ring
        _ = (1 : ℝ) / 4 * (P : ℝ) * (Real.log (P : ℝ) + 2) ^ 3 := by rw [Real.mul_self_sqrt hP_pos.le]
    have hlogP_60 : Real.log (P : ℝ) + 2 ≤ (209 : ℝ) / 9 * (P : ℝ) ^ ((1 : ℝ) / 60) := by
      have h1 := log_le_rpow_div_e hP_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 60)
      have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hlog_le : Real.log (P : ℝ) ≤ (200 : ℝ) / 9 * (P : ℝ) ^ ((1 : ℝ) / 60) := by
        calc Real.log (P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 60) / ((1 : ℝ) / 60 * Real.exp 1) := h1
          _ ≤ (P : ℝ) ^ ((1 : ℝ) / 60) / ((1 : ℝ) / 60 * ((27 : ℝ) / 10)) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hP_pos.le _) (by positivity)
                (mul_le_mul_of_nonneg_left he (by norm_num))
          _ = (200 : ℝ) / 9 * (P : ℝ) ^ ((1 : ℝ) / 60) := by ring
      have h2_le : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 60) := by
        have h60 : (2 : ℝ) ^ (60 : ℕ) ≤ (P : ℝ) := by
          calc (2 : ℝ) ^ (60 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
            _ ≤ (P : ℝ) := hP_rbig
        calc (2 : ℝ) = ((2 : ℝ) ^ (60 : ℕ)) ^ ((1 : ℝ) / 60) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (P : ℝ) ^ ((1 : ℝ) / 60) := Real.rpow_le_rpow (by positivity) h60 (by norm_num)
      linarith only [hlog_le, h2_le]
    have hprod2 : M₁ * M₂ * M₃ ≤ (17 : ℝ) ^ (3 : ℕ) * (P : ℝ) ^ ((21 : ℝ) / 20) := by
      have hlog_nn : 0 ≤ Real.log (P : ℝ) + 2 := by linarith [Real.log_nonneg hP_ge1]
      have h3 : (Real.log (P : ℝ) + 2) ^ 3 ≤ ((209 : ℝ) / 9 * (P : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 :=
        pow_le_pow_left₀ hlog_nn hlogP_60 3
      have hP21 : (P : ℝ) * ((P : ℝ) ^ ((1 : ℝ) / 60)) ^ (3 : ℕ) = (P : ℝ) ^ ((21 : ℝ) / 20) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 60)) 3, ← Real.rpow_mul hP_pos.le,
          ← Real.rpow_add hP_pos]
        congr 1; norm_num
      calc M₁ * M₂ * M₃ ≤ (1 : ℝ) / 4 * (P : ℝ) * ((209 : ℝ) / 9 * (P : ℝ) ^ ((1 : ℝ) / 60)) ^ 3 :=
            hprod.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = ((1 : ℝ) / 4 * ((209 : ℝ) / 9) ^ (3 : ℕ)) * ((P : ℝ) * ((P : ℝ) ^ ((1 : ℝ) / 60)) ^ (3 : ℕ)) := by ring
        _ = ((1 : ℝ) / 4 * ((209 : ℝ) / 9) ^ (3 : ℕ)) * (P : ℝ) ^ ((21 : ℝ) / 20) := by rw [hP21]
        _ ≤ (17 : ℝ) ^ (3 : ℕ) * (P : ℝ) ^ ((21 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hP_pos.le _)
    have h13 : (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3) ≤ 17 * (P : ℝ) ^ ((7 : ℝ) / 20) := by
      calc (M₁ * M₂ * M₃) ^ ((1 : ℝ) / 3)
          ≤ ((17 : ℝ) ^ (3 : ℕ) * (P : ℝ) ^ ((21 : ℝ) / 20)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hprod2 (by norm_num)
        _ = ((17 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) * ((P : ℝ) ^ ((21 : ℝ) / 20)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hP_pos.le _)
        _ = 17 * (P : ℝ) ^ ((7 : ℝ) / 20) := by
            rw [← Real.rpow_natCast (17 : ℝ) 3, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul hP_pos.le]
            norm_num
    linarith only [h13]
  have hG_bound : ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Icc 1 n, dconv f₁ (dconv f₂ f₃) k| ≤
        (646 * (P : ℝ) ^ ((7 : ℝ) / 20)) * (n : ℝ) ^ ((7 : ℝ) / 10) := by
    intro n hn
    have h := partial_sum_dconv3_le hM₁_ge1 hM₂_ge1 hM₃_ge1 hf₁_pv hf₂_pv hf₃_pv hf₁1 hf₂1 hf₃1 hn
    exact h.trans (mul_le_mul_of_nonneg_right hM123_le (Real.rpow_nonneg (by positivity) _))
  have hg_abs : ∀ d : ℕ, 1 ≤ d →
      |dconv f₁ (dconv f₂ f₃) d| ≤ dconv (fun _ => 1) (dconv (fun _ => 1) (fun _ => 1)) d :=
    fun d hd => abs_dconv_le (fun n _ => hf₁1 n)
      (fun n hn => abs_dconv_le (fun k _ => hf₂1 k) (fun k _ => hf₃1 k) hn) hd
  obtain ⟨hf_nn, hf_sq⟩ := four_conv_general_props hprim₁ hprim₂ hne hreal₁ hreal₂
  have hL₁_neg : Lval f₁ ((79 : ℝ) / 80) < 0 := step1_tatuzawa hD₁_big hprim₁ hreal₁ hsmall₁
  have hL₂_neg : Lval f₂ ((79 : ℝ) / 80) < 0 := step1_tatuzawa hD₂_big hprim₂ hreal₂ hsmall₂
  have hL₁_nn : 0 ≤ Lval f₁ 1 := Lval_one_nonneg (by linarith) hf₁_pv hf₁1 (dconv_one_chiRe_nonneg hreal₁)
  have hL₂_nn : 0 ≤ Lval f₂ 1 := Lval_one_nonneg (by linarith) hf₂_pv hf₂1 (dconv_one_chiRe_nonneg hreal₂)
  have hL₃_nn : 0 ≤ Lval f₃ 1 := Lval_one_nonneg (by linarith) hf₃_pv hf₃1 (dconv_one_chiRe_nonneg hreal₃)
  have hL12_le : Lval f₁ 1 * Lval f₂ 1 ≤ (625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16) := by
    calc Lval f₁ 1 * Lval f₂ 1
        ≤ ((25 : ℝ)⁻¹ * (D₁ : ℝ) ^ (-(1 : ℝ) / 16)) * ((25 : ℝ)⁻¹ * (D₂ : ℝ) ^ (-(1 : ℝ) / 16)) :=
          mul_le_mul hsmall₁.le hsmall₂.le hL₂_nn (by positivity)
      _ = (625 : ℝ)⁻¹ * ((D₁ : ℝ) ^ (-(1 : ℝ) / 16) * (D₂ : ℝ) ^ (-(1 : ℝ) / 16)) := by ring
      _ = (625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; push_cast [P]; rfl
  set V : ℕ := Nat.sqrt P
  set U : ℕ := P ^ 2 * V
  set X : ℕ := U * V
  have hX_le_P3 : (X : ℝ) ≤ (P : ℝ) ^ (3 : ℕ) := by
    have hV2 : V * V ≤ P := Nat.sqrt_le P
    have hXle : X ≤ P ^ 3 := by
      calc X = P ^ 2 * (V * V) := by dsimp [X, U]; ring
        _ ≤ P ^ 2 * P := Nat.mul_le_mul_left (P ^ 2) hV2
        _ = P ^ 3 := by ring
    exact_mod_cast hXle
  have hstep2 : ∀ s : ℝ, (79 : ℝ) / 80 ≤ s → s < 1 →
      (8 : ℝ) / 5 ≤ ((X : ℝ) ^ (1 - s) / (1 - s)) * (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1) +
        zetaVal s * (Lval f₁ s * Lval f₂ s * Lval f₃ s) + (1 : ℝ) / 5 := fun s hs1 hs2 =>
    step2_hyperbola_tatuzawa hP_big hs1 hs2 hG_bound hg_abs hf_nn hf_sq
      (tendsto_Lpartial_dconv3 hM₁_ge1 hM₂_ge1 hM₃_ge1 hf₁_pv hf₂_pv hf₃_pv hf₁1 hf₂1 hf₃1
        (by norm_num) le_rfl)
      (tendsto_Lpartial_dconv3 hM₁_ge1 hM₂_ge1 hM₃_ge1 hf₁_pv hf₂_pv hf₃_pv hf₁1 hf₂1 hf₃1
        (by linarith) hs2.le)
  have hlogP_ge44 : (44 : ℝ) ≤ Real.log (P : ℝ) := by
    calc (44 : ℝ) ≤ 64 * (0.6931471803 : ℝ) := by norm_num
      _ ≤ 64 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ = Real.log ((2 : ℝ) ^ (64 : ℕ)) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ Real.log (P : ℝ) := Real.log_le_log (by positivity) hP_rbig
  have hlog_P_110 : Real.log (P : ℝ) + 1 ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := by
    have hlog_ant : Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 10) ≤
        Real.log ((2 : ℝ) ^ (64 : ℕ)) * ((2 : ℝ) ^ (64 : ℕ)) ^ (-(1 : ℝ) / 10) := by
      have h := log_mul_rpow_neg_antitone (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)
        (by rw [Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by positivity) hP_rbig
      simpa [neg_div] using h
    have h2pow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-(1 : ℝ) / 10) ≤ (1 : ℝ) / 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((64 : ℝ) * (-(1 : ℝ) / 10)) ≤ (2 : ℝ) ^ (-6 : ℤ) := by
            rw [← Real.rpow_intCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (1 : ℝ) / 64 := by norm_num
    have hlog64 : Real.log ((2 : ℝ) ^ (64 : ℕ)) ≤ 45 := by
      rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hprod_le : Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 10) ≤ (45 : ℝ) / 64 := by
      calc Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 10)
          ≤ 45 * ((1 : ℝ) / 64) :=
            hlog_ant.trans (mul_le_mul hlog64 h2pow (Real.rpow_nonneg (by positivity) _) (by norm_num))
        _ = (45 : ℝ) / 64 := by ring
    have hP110_ge64 : (64 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := by
      calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ ((6 : ℕ) : ℝ) := (Real.rpow_natCast 2 6).symm
        _ ≤ (2 : ℝ) ^ ((64 : ℝ) * ((1 : ℝ) / 10)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (64 : ℕ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hP_rbig (by norm_num)
    have hmul : Real.log (P : ℝ) ≤ (45 : ℝ) / 64 * (P : ℝ) ^ ((1 : ℝ) / 10) := by
      have hpos10 : 0 < (P : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hP_pos _
      have := mul_le_mul_of_nonneg_right hprod_le hpos10.le
      rwa [mul_assoc, ← Real.rpow_add hP_pos, show -(1 : ℝ) / 10 + (1 : ℝ) / 10 = 0 by norm_num,
        Real.rpow_zero, mul_one] at this
    linarith
  set N₀ : ℕ := Nat.floor (Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1))
  have hN₀_ge4 : 4 ≤ N₀ := by
    apply Nat.le_floor
    have hsq : (2 : ℝ) ^ (32 : ℕ) ≤ Real.sqrt (P : ℝ) := by
      rw [Real.le_sqrt (by positivity) hP_pos.le]
      calc ((2 : ℝ) ^ (32 : ℕ)) ^ 2 = (2 : ℝ) ^ (64 : ℕ) := by norm_num
        _ ≤ (P : ℝ) := hP_rbig
    have h4 : (4 : ℝ) ≤ Real.sqrt (P : ℝ) := by norm_num at hsq; linarith
    push_cast; nlinarith only [h4, hlogP_ge44]
  have hN₀_le : (N₀ : ℝ) ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) :=
    Nat.floor_le (by positivity)
  have hN₀_lt : Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) < ((N₀ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1))
  have hN₀_le_P35 : (N₀ : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 5) := by
    calc (N₀ : ℝ) ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) := hN₀_le
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 2) * (P : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left hlog_P_110 (Real.rpow_nonneg hP_pos.le _)
      _ = (P : ℝ) ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hP_pos]; congr 1; norm_num
  have hN₀1_le_P35 : ((N₀ + 1 : ℕ) : ℝ) ≤ 2 * (P : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hP_ge1 (by norm_num)
    push_cast; linarith
  by_cases hL₃_sign : 0 ≤ Lval f₃ ((79 : ℝ) / 80)
  · -- Subcase A: L₃(79/80) ≥ 0, so F(79/80) ≤ 0!
    have hstep := hstep2 ((79 : ℝ) / 80) le_rfl (by norm_num)
    have hF_nonpos : zetaVal ((79 : ℝ) / 80) *
        (Lval f₁ ((79 : ℝ) / 80) * Lval f₂ ((79 : ℝ) / 80) * Lval f₃ ((79 : ℝ) / 80)) ≤ 0 := by
      have hz_neg := (zetaVal_bounds (by norm_num : (0 : ℝ) < (79 : ℝ) / 80) (by norm_num)).1
      have h12_pos : 0 < Lval f₁ ((79 : ℝ) / 80) * Lval f₂ ((79 : ℝ) / 80) :=
        mul_pos_of_neg_of_neg hL₁_neg hL₂_neg
      exact mul_nonpos_of_nonpos_of_nonneg hz_neg.le (mul_nonneg h12_pos.le hL₃_sign)
    have hL₃_1_le : Lval f₃ 1 ≤ (13 : ℝ) / 22 * Real.log (P : ℝ) + (23 : ℝ) / 11 := by
      have hb := abs_Lval_one_le (by linarith) hf₃_pv hf₃1 (by omega : 1 ≤ N₀)
      have hdiv_le : M₃ / ((N₀ + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hM₃_le_P.trans hN₀_lt.le
      have hlog_N₀ : Real.log (N₀ : ℝ) ≤ (1 : ℝ) / 2 * Real.log (P : ℝ) + Real.log (Real.log (P : ℝ) + 1) := by
        calc Real.log (N₀ : ℝ) ≤ Real.log (Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1)) :=
              Real.log_le_log (by positivity) hN₀_le
          _ = Real.log (Real.sqrt (P : ℝ)) + Real.log (Real.log (P : ℝ) + 1) :=
              Real.log_mul (Real.sqrt_pos.mpr hP_pos).ne' (by positivity)
          _ = (1 : ℝ) / 2 * Real.log (P : ℝ) + Real.log (Real.log (P : ℝ) + 1) := by
              rw [Real.log_sqrt hP_pos.le]; ring
      have hloglog : Real.log (Real.log (P : ℝ) + 1) ≤ (Real.log (P : ℝ) + 1) / 32 + (247 : ℝ) / 100 := by
        have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Real.log (P : ℝ) + 1) / 32 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h32
        have hlog32 : Real.log (32 : ℝ) ≤ (347 : ℝ) / 100 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast
          linarith [Real.log_two_lt_d9]
        linarith
      linarith [(abs_le.mp hb).2]
    have hX_pow : (X : ℝ) ^ ((1 : ℝ) / 80) ≤ (P : ℝ) ^ ((3 : ℝ) / 80) := by
      calc (X : ℝ) ^ ((1 : ℝ) / 80) ≤ ((P : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 80) :=
            Real.rpow_le_rpow (by positivity) hX_le_P3 (by norm_num)
        _ = (P : ℝ) ^ ((3 : ℝ) / 80) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
    have h2_85 : (2 : ℝ) ^ (-(8 : ℝ) / 5) ≤ (1 : ℝ) / 3 := by
      have h5 : ((2 : ℝ) ^ (-(8 : ℝ) / 5)) ^ (5 : ℕ) ≤ ((1 : ℝ) / 3) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [show (-(8 : ℝ) / 5) * (5 : ℕ) = (-8 : ℤ) by norm_num, Real.rpow_intCast]
        norm_num
      exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3) (by decide : 5 ≠ 0)).mp h5
    have hP_140 : (P : ℝ) ^ (-(1 : ℝ) / 40) ≤ (1 : ℝ) / 3 := by
      calc (P : ℝ) ^ (-(1 : ℝ) / 40) ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ (-(1 : ℝ) / 40) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hP_rbig (by norm_num)
        _ = (2 : ℝ) ^ (-(8 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
        _ ≤ (1 : ℝ) / 3 := h2_85
    have hlogP_ant : Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 40) ≤
        Real.log ((2 : ℝ) ^ (64 : ℕ)) * ((2 : ℝ) ^ (64 : ℕ)) ^ (-(1 : ℝ) / 40) := by
      have h := log_mul_rpow_neg_antitone (by norm_num : (0 : ℝ) < (1 : ℝ) / 40)
        (by rw [Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]) (by positivity) hP_rbig
      simpa [neg_div] using h
    have hlogP_prod : Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 40) ≤ 15 := by
      have hlog64 : Real.log ((2 : ℝ) ^ (64 : ℕ)) ≤ 45 := by
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      have h64pow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-(1 : ℝ) / 40) ≤ (1 : ℝ) / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        simpa [show (64 : ℝ) * (-(1 : ℝ) / 40) = -(8 : ℝ) / 5 by norm_num] using h2_85
      calc Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 40)
          ≤ 45 * ((1 : ℝ) / 3) :=
            hlogP_ant.trans (mul_le_mul hlog64 h64pow (Real.rpow_nonneg (by positivity) _) (by norm_num))
        _ = 15 := by norm_num
    have hmainA : ((X : ℝ) ^ (1 - (79 : ℝ) / 80) / (1 - (79 : ℝ) / 80)) *
        (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1) ≤ (13 : ℝ) / 10 := by
      have hsub : (1 : ℝ) - (79 : ℝ) / 80 = (1 : ℝ) / 80 := by norm_num
      rw [hsub]
      calc ((X : ℝ) ^ ((1 : ℝ) / 80) / ((1 : ℝ) / 80)) * (Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1)
          ≤ (80 * (P : ℝ) ^ ((3 : ℝ) / 80)) *
              (((625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16)) * ((13 : ℝ) / 22 * Real.log (P : ℝ) + (23 : ℝ) / 11)) := by
            have h1 : (X : ℝ) ^ ((1 : ℝ) / 80) / ((1 : ℝ) / 80) ≤ 80 * (P : ℝ) ^ ((3 : ℝ) / 80) := by
              linarith
            have h2 : Lval f₁ 1 * Lval f₂ 1 * Lval f₃ 1 ≤
                ((625 : ℝ)⁻¹ * (P : ℝ) ^ (-(1 : ℝ) / 16)) * ((13 : ℝ) / 22 * Real.log (P : ℝ) + (23 : ℝ) / 11) :=
              mul_le_mul hL12_le hL₃_1_le hL₃_nn (by positivity)
            exact mul_le_mul h1 h2 (mul_nonneg (mul_nonneg hL₁_nn hL₂_nn) hL₃_nn) (by positivity)
        _ = (16 : ℝ) / 125 * ((13 : ℝ) / 22 * (Real.log (P : ℝ) * ((P : ℝ) ^ ((3 : ℝ) / 80) * (P : ℝ) ^ (-(1 : ℝ) / 16))) +
              (23 : ℝ) / 11 * ((P : ℝ) ^ ((3 : ℝ) / 80) * (P : ℝ) ^ (-(1 : ℝ) / 16))) := by ring
        _ = (16 : ℝ) / 125 * ((13 : ℝ) / 22 * (Real.log (P : ℝ) * (P : ℝ) ^ (-(1 : ℝ) / 40)) +
              (23 : ℝ) / 11 * (P : ℝ) ^ (-(1 : ℝ) / 40)) := by
            rw [← Real.rpow_add hP_pos]; congr 4 <;> norm_num
        _ ≤ (16 : ℝ) / 125 * ((13 : ℝ) / 22 * 15 + (23 : ℝ) / 11 * ((1 : ℝ) / 3)) := by
            gcongr
        _ ≤ (13 : ℝ) / 10 := by norm_num
    linarith
  · push_neg at hL₃_sign
    exact two_exceptions_subcaseB_false hM₁_nn hM₂_nn hM₃_nn hf₁_pv hf₂_pv hf₃_pv hf₃1
      hP_pos hP_ge1 hlogP_ge44 hM₃_le_P hL₁_nn hL₂_nn hL₃_nn hL12_le hX_le_P3 hstep2
      hN₀_ge4 hN₀_lt hN₀_le_P35 hN₀1_le_P35 hL₃_sign

end Erdos1140R2H2

theorem OMA.solution : OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2.H2 := by
  let Bad : Set ℤ := {D : ℤ | (2 : ℤ) ^ 32 ≤ D ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ NumberField.InfinitePlace.nrComplexPlaces K = 0 ∧
      NumberField.discr K = D ∧
      NumberField.dedekindZeta_residue K < (25 : ℝ)⁻¹ * (D : ℝ) ^ (-(1 / 16 : ℝ))}
  refine ⟨Bad, ?_, ?_⟩
  · intro D₁ h1 D₂ h2
    by_contra hne
    obtain ⟨hD₁_ge, K₁, instF₁, instN₁, hfr₁, hnc₁, hdisc₁, hres₁⟩ := h1
    obtain ⟨hD₂_ge, K₂, instF₂, instN₂, hfr₂, hnc₂, hdisc₂, hres₂⟩ := h2
    letI := instF₁; letI := instN₁
    letI := instF₂; letI := instN₂
    obtain ⟨d₁, hsq₁_f, hne1₁_f, hd₁_pos, ⟨eK₁⟩⟩ :=
      Erdos1140R2H2Alg.exists_squarefree_int_equiv K₁ hfr₁ hnc₁
    obtain ⟨d₂, hsq₂_f, hne1₂_f, hd₂_pos, ⟨eK₂⟩⟩ :=
      Erdos1140R2H2Alg.exists_squarefree_int_equiv K₂ hfr₂ hnc₂
    letI := hsq₁_f; letI := hne1₁_f
    letI := hsq₂_f; letI := hne1₂_f
    have hd₁_nat_eq : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg hd₁_pos.le
    have hd₂_nat_eq : (d₂.toNat : ℤ) = d₂ := Int.toNat_of_nonneg hd₂_pos.le
    have hd₁_gt1 : 1 < d₁.toNat := by have := hne1₁_f.out; omega
    have hd₂_gt1 : 1 < d₂.toNat := by have := hne1₂_f.out; omega
    have hsq₁_nat : Squarefree d₁.toNat := by
      have := hsq₁_f.out; rw [← hd₁_nat_eq] at this; exact Int.squarefree_natCast.mp this
    have hsq₂_nat : Squarefree d₂.toNat := by
      have := hsq₂_f.out; rw [← hd₂_nat_eq] at this; exact Int.squarefree_natCast.mp this
    have hdisc_Q₁ : NumberField.discr (Qsqrtd (d₁ : ℚ)) = (Erdos1140R2H2.fundDiscNat d₁.toNat : ℤ) := by
      unfold Erdos1140R2H2.fundDiscNat
      by_cases hm : d₁.toNat % 4 = 1
      · rw [if_pos hm, hd₁_nat_eq]
        exact Erdos1140R2H2Alg.discr_of_mod_four_eq_one d₁ (by omega)
      · rw [if_neg hm]
        push_cast; rw [hd₁_nat_eq]
        exact QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d₁ (by omega)
    have hdisc_Q₂ : NumberField.discr (Qsqrtd (d₂ : ℚ)) = (Erdos1140R2H2.fundDiscNat d₂.toNat : ℤ) := by
      unfold Erdos1140R2H2.fundDiscNat
      by_cases hm : d₂.toNat % 4 = 1
      · rw [if_pos hm, hd₂_nat_eq]
        exact Erdos1140R2H2Alg.discr_of_mod_four_eq_one d₂ (by omega)
      · rw [if_neg hm]
        push_cast; rw [hd₂_nat_eq]
        exact QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d₂ (by omega)
    have hD₁_eq : D₁ = (Erdos1140R2H2.fundDiscNat d₁.toNat : ℤ) := by
      rw [← hdisc₁, ← NumberField.discr_eq_discr_of_algEquiv (Qsqrtd (d₁ : ℚ)) eK₁, hdisc_Q₁]
    have hD₂_eq : D₂ = (Erdos1140R2H2.fundDiscNat d₂.toNat : ℤ) := by
      rw [← hdisc₂, ← NumberField.discr_eq_discr_of_algEquiv (Qsqrtd (d₂ : ℚ)) eK₂, hdisc_Q₂]
    have hres_Q₁ : NumberField.dedekindZeta_residue (Qsqrtd (d₁ : ℚ)) =
        Erdos1140R2H2.Lval (Erdos1140R2H2.chiRe (Erdos1140R2H2.fundChar d₁.toNat hd₁_gt1)) 1 := by
      haveI : Fact (Squarefree (d₁.toNat : ℤ)) := by rwa [hd₁_nat_eq]
      haveI : Fact ((d₁.toNat : ℤ) ≠ 1) := by rwa [hd₁_nat_eq]
      have hq : ((d₁.toNat : ℤ) : ℚ) = (d₁ : ℚ) := by exact_mod_cast hd₁_nat_eq
      let e1 : Qsqrtd (d₁ : ℚ) ≃ₐ[ℚ] Qsqrtd ((d₁.toNat : ℤ) : ℚ) :=
        (congrArg (fun q : ℚ => Qsqrtd (d₁ : ℚ) ≃ₐ[ℚ] Qsqrtd q) hq.symm).mp AlgEquiv.refl
      rw [Erdos1140R2H2Alg.dedekindZeta_residue_eq_of_algEquiv e1]
      exact Erdos1140R2H2.dedekindZeta_residue_eq_Lval d₁.toNat hd₁_gt1 hsq₁_nat
    have hres_Q₂ : NumberField.dedekindZeta_residue (Qsqrtd (d₂ : ℚ)) =
        Erdos1140R2H2.Lval (Erdos1140R2H2.chiRe (Erdos1140R2H2.fundChar d₂.toNat hd₂_gt1)) 1 := by
      haveI : Fact (Squarefree (d₂.toNat : ℤ)) := by rwa [hd₂_nat_eq]
      haveI : Fact ((d₂.toNat : ℤ) ≠ 1) := by rwa [hd₂_nat_eq]
      have hq : ((d₂.toNat : ℤ) : ℚ) = (d₂ : ℚ) := by exact_mod_cast hd₂_nat_eq
      let e2 : Qsqrtd (d₂ : ℚ) ≃ₐ[ℚ] Qsqrtd ((d₂.toNat : ℤ) : ℚ) :=
        (congrArg (fun q : ℚ => Qsqrtd (d₂ : ℚ) ≃ₐ[ℚ] Qsqrtd q) hq.symm).mp AlgEquiv.refl
      rw [Erdos1140R2H2Alg.dedekindZeta_residue_eq_of_algEquiv e2]
      exact Erdos1140R2H2.dedekindZeta_residue_eq_Lval d₂.toNat hd₂_gt1 hsq₂_nat
    rw [← Erdos1140R2H2Alg.dedekindZeta_residue_eq_of_algEquiv eK₁, hres_Q₁, hD₁_eq] at hres₁
    rw [← Erdos1140R2H2Alg.dedekindZeta_residue_eq_of_algEquiv eK₂, hres_Q₂, hD₂_eq] at hres₂
    let _ : NeZero (Erdos1140R2H2.fundDiscNat d₁.toNat) := ⟨by omega⟩
    let _ : NeZero (Erdos1140R2H2.fundDiscNat d₂.toNat) := ⟨by omega⟩
    obtain ⟨hprim₁, hreal₁, _⟩ := Erdos1140R2H2.fundChar_spec d₁.toNat hd₁_gt1 hsq₁_nat
    obtain ⟨hprim₂, hreal₂, _⟩ := Erdos1140R2H2.fundChar_spec d₂.toNat hd₂_gt1 hsq₂_nat
    exact Erdos1140R2H2.two_exceptions_false (by omega) (by omega) (by omega)
      hprim₁ hprim₂ hreal₁ hreal₂
      (by simpa [neg_div] using hres₁)
      (by simpa [neg_div] using hres₂)
  · intro K _ _ hfr hnc hnot hge
    by_contra hlt
    push_neg at hlt
    exact hnot ⟨hge, K, inferInstance, inferInstance, hfr, hnc, rfl, hlt⟩

