import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
The quadratic field, integrality, discriminant and real-place lemmas below are adapted
from WangFrankie/QuadraticNumberFields, revision a458ae67e9a10e91355afaebfdd55ecbceebc4bc,
and from the merged proof
proofs/Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H1.R1.H1.lean,
under the Apache 2.0 license. The prime-value criterion (necessary direction) is new.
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
open scoped nonZeroDivisors
open Ideal
namespace ClassGroup

section General

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- If every nonzero prime ideal divisor of a nonzero ideal has class in a subgroup
of the class group, then the ideal's class also lies in that subgroup. -/
theorem mk0_mem_subgroup_of_forall_prime_dvd_mem
    (H : Subgroup (ClassGroup R)) (I : Ideal R) (hI0 : I ≠ 0)
    (h : ∀ P : (Ideal R)⁰, (P : Ideal R).IsPrime → (P : Ideal R) ∣ I →
      mk0 P ∈ H) :
    mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ ∈ H := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      exact (hI0 rfl).elim
  | h₂ J hJ =>
      have hJtop : J = ⊤ := Ideal.isUnit_iff.mp hJ
      subst J
      have hmk : mk0 ⟨(⊤ : Ideal R), mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ = 1 := by
        rw [mk0_eq_one_iff]
        exact ⟨1, Ideal.span_singleton_one.symm⟩
      rw [hmk]
      exact H.one_mem
  | h₃ J P _hJ hP ih =>
      have hP0 : P ≠ 0 := hP.ne_zero
      have hJ0 : J ≠ 0 := right_ne_zero_of_mul hI0
      have hPmem : mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ ∈ H :=
        h ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
          (Ideal.isPrime_of_prime hP) (dvd_mul_right P J)
      have hJmem : mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩ ∈ H :=
        ih hJ0 fun Q hQ hQdvd => h Q hQ (hQdvd.mul_left P)
      have hmul := H.mul_mem hPmem hJmem
      rw [← map_mul (mk0 : (Ideal R)⁰ →* ClassGroup R)] at hmul
      simpa using hmul

end General

end ClassGroup
namespace NearSquare1140
lemma no_two {t:ℕ} (ht:2≤t) (x y:ℤ) : (x^2-((t:ℤ)^2+1)*y^2).natAbs≠2 := by
  have go : ∀ b a:ℕ, ((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2).natAbs≠2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a eq
      have e : (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=2 ∨ (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2= -2 := by omega
      by_cases bz:b=0
      · subst b; simp at e
        rcases e with e|e
        · have : (a:ℤ)≤1 := by nlinarith [show (0:ℤ)≤a by positivity]
          have aa : a≤1 := by omega
          interval_cases a <;> norm_num at e
        · nlinarith [sq_nonneg (a:ℤ)]
      have bpos : (1:ℤ)≤b := by omega
      have tpos : (2:ℤ)≤t := by omega
      have b2 : (1:ℤ)≤(b:ℤ)^2 := by nlinarith
      have gap := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℤ)≤t)
      have lo : ((t:ℤ)-1)*b<a := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤a) (mul_nonneg (by omega) (by positivity) : 0≤((t:ℤ)-1)*b)).mpr hh
        rcases e with e|e <;> nlinarith
      have hi : (a:ℤ)<((t:ℤ)+1)*b := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤((t:ℤ)+1)*b) (by positivity : (0:ℤ)≤a)).mpr hh
        rcases e with e|e <;> nlinarith
      let A:ℤ := ((t:ℤ)^2+1)*b-t*a
      let B:ℤ := t*b-a
      have bsmall : B.natAbs<b := by dsimp [B]; ring_nf at lo hi; omega
      apply ih B.natAbs bsmall A.natAbs
      have E : A^2-((t:ℤ)^2+1)*B^2= -((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2) := by dsimp [A,B]; ring
      simpa only [Int.natCast_natAbs,sq_abs] using (show (A^2-((t:ℤ)^2+1)*B^2).natAbs=2 by rw [E,Int.natAbs_neg,eq])
  simpa only [Int.natCast_natAbs,sq_abs] using go y.natAbs x.natAbs
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma coordinate_norm {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (a b:ℤ) :
    Algebra.norm ℤ (j ⟨a,b⟩)=a^2-d*b^2 := by
  rw [Algebra.norm_eq_of_algEquiv j,Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),QuadraticAlgebra.leftMulMatrix_eq,Matrix.det_fin_two]
  simp; ring

lemma prime_quot {K:Type} [Field K] [NumberField K] (P:Ideal (𝓞 K)) {p:ℕ} (hp:p.Prime) (norm:P.absNorm=p) :
    ∃ f:𝓞 K →+* ZMod p, ∀ z, f z=0 ↔ z∈P := by
  letI := (Ideal.absNorm_ne_zero_iff P).mp (norm ▸ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [←Nat.card_eq_fintype_card]; exact norm)
  refine ⟨u.symm.toRingHom.comp (Ideal.Quotient.mk P),fun z => ?_⟩
  change u.symm (Ideal.Quotient.mk P z)=0 ↔ _
  rw [map_eq_zero_iff _ u.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

lemma coord_eval {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) (a b:ℤ) :
    f (j ⟨a,b⟩)=(a:ZMod p)+(b:ZMod p)*f (j QuadraticAlgebra.omega) := by
  have z : (⟨a,b⟩:QuadraticAlgebra ℤ d 0)=(a:QuadraticAlgebra ℤ d 0)+(b:QuadraticAlgebra ℤ d 0)*QuadraticAlgebra.omega := by
    ext <;> simp
  rw [z]; simp only [map_add,map_mul,map_intCast]

lemma omega_eval {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) :
    f (j QuadraticAlgebra.omega)^2=(d:ZMod p) := by
  have z : (QuadraticAlgebra.omega:QuadraticAlgebra ℤ d 0)^2=d := by ext <;> simp [pow_two]
  simpa only [map_pow,map_intCast] using congrArg (fun x => f (j x)) z

lemma unique_norm_two {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (even:(d:ZMod 2)=0) :
    ∃ Q:(Ideal (𝓞 K))⁰,Q.val.absNorm=2 ∧ ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val := by
  classical
  let h : QuadraticAlgebra ℤ d 0 →+* ZMod 2 := {
    toFun := fun z => z.re
    map_one' := by change ((1:ℤ):ZMod 2)=1; norm_num
    map_zero' := by simp
    map_add' := by intro a b; simp
    map_mul' := by intro a b; simp [even] }
  let f := h.comp j.symm.toRingHom
  have sur : Function.Surjective f := fun z => ⟨(z.val:ℕ),by simp⟩
  have size : (RingHom.ker f).absNorm=2 := (Nat.card_congr (f.quotientKerEquivOfSurjective sur).toEquiv).trans (by simp [Nat.card_eq_fintype_card])
  refine ⟨⟨RingHom.ker f,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩,size,?_⟩
  intro D norm
  obtain ⟨g,hg⟩ := prime_quot D Nat.prime_two norm
  have gz : g (j QuadraticAlgebra.omega)=0 := by simpa only [even,pow_eq_zero_iff (by decide : 2≠0)] using omega_eval j g
  ext x
  obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective x
  rw [←hg,coord_eval j g,gz,mul_zero,add_zero]
  change (a:ZMod 2)=0 ↔ h (j.symm (j ⟨a,b⟩))=0
  rw [j.symm_apply_apply]; rfl

end
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma factor_at_two {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (unique : ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val)
    (P:(Ideal (𝓞 K))⁰) (x:𝓞 K) (mem:x∈P.val)
    (norm :(Ideal.span {x}).absNorm=P.val.absNorm*2) :
    ClassGroup.mk0 P=(ClassGroup.mk0 Q)⁻¹ := by
  obtain ⟨D,hd⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  have h : D=Q.val := unique D (Nat.eq_of_mul_eq_mul_left (Ideal.absNorm_pos_of_nonZeroDivisors P) (by simpa only [hd,map_mul] using norm))
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  refine ⟨x,?_,by simpa only [h] using hd.symm⟩
  intro hx; simp [hx] at norm
  exact (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P)) (by omega)

lemma class_two {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (nontrivial : ¬ Q.val.IsPrincipal) (selfinv:ClassGroup.mk0 Q=(ClassGroup.mk0 Q)⁻¹)
    (M:ℕ) (mink : ∀ c:ClassGroup (𝓞 K), ∃ I:(Ideal (𝓞 K))⁰,ClassGroup.mk0 I=c ∧ I.val.absNorm≤M)
    (small : ∀ P:(Ideal (𝓞 K))⁰, P.val.IsPrime → P.val.absNorm≤M →
      ClassGroup.mk0 P=1 ∨ ClassGroup.mk0 P=ClassGroup.mk0 Q) : NumberField.classNumber K=2 := by
  classical
  let g:=ClassGroup.mk0 Q
  have inv:g⁻¹=g := selfinv.symm
  have gs:g*g=1 := (congrArg (g*·) inv.symm).trans (mul_inv_cancel g)
  let H:Subgroup (ClassGroup (𝓞 K)) := {
    carrier := {x | x=1 ∨ x=g}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [gs]
    inv_mem' := by rintro _ (rfl|rfl) <;> simp [inv] }
  have all (c:ClassGroup (𝓞 K)) : c∈H := by
    obtain ⟨I,hi,hB⟩ := mink c
    rw [←hi]
    apply ClassGroup.mk0_mem_subgroup_of_forall_prime_dvd_mem H I.val (nonZeroDivisors.coe_ne_zero I)
    intro P hp dvd
    exact small P hp ((Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd dvd))).trans hB)
  change Fintype.card (ClassGroup (𝓞 K))=2
  rw [←Nat.card_eq_fintype_card,Nat.card_eq_two_iff' 1]
  exact ⟨g,fun e => nontrivial ((ClassGroup.mk0_eq_one_iff Q.prop).mp e), fun c hc => (show c=1 ∨ c=g from all c).resolve_left hc⟩
end
end NearSquare1140

open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
set_option maxHeartbeats 1800000 in
/-- If `0 < k < 2t`, the equation `|x^2 - (t^2+1)y^2| = k` has no integer solution
except possibly when `k` is a positive square (the case `y = 0`). -/
lemma no_norm_lt_two_t {t k : ℕ} (ht : 2 ≤ t) (hk : 0 < k) (hkt : k < 2 * t)
    (hns : ¬ IsSquare k) (x y : ℤ) :
    (x ^ 2 - ((t : ℤ) ^ 2 + 1) * y ^ 2).natAbs ≠ k := by
  have go : ∀ b a : ℕ, ((a : ℤ) ^ 2 - ((t : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2).natAbs ≠ k := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a eq
      have e : (a : ℤ) ^ 2 - ((t : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 = k ∨
          (a : ℤ) ^ 2 - ((t : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 = -((k : ℤ)) := by omega
      by_cases bz : b = 0
      · subst b; simp at e
        rcases e with e | e
        · exact hns ⟨a, by
            have : (a : ℤ) * a = k := by simpa [pow_two] using e
            exact (by exact_mod_cast this : a * a = k).symm⟩
        · nlinarith [sq_nonneg (a : ℤ)]
      have bpos : (1 : ℤ) ≤ b := by omega
      have tpos : (2 : ℤ) ≤ t := by omega
      have b2 : (1 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
      have hkZ : (k : ℤ) < 2 * t := by exact_mod_cast hkt
      have lo : ((t : ℤ) - 1) * b < a := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0 : ℤ) ≤ a)
          (mul_nonneg (by omega) (by positivity) : (0 : ℤ) ≤ ((t : ℤ) - 1) * b)).mpr hh
        rcases e with e | e <;> nlinarith
      have hi : (a : ℤ) < ((t : ℤ) + 1) * b := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0 : ℤ) ≤ ((t : ℤ) + 1) * b)
          (by positivity : (0 : ℤ) ≤ a)).mpr hh
        rcases e with e | e <;> nlinarith
      let A : ℤ := ((t : ℤ) ^ 2 + 1) * b - t * a
      let B : ℤ := (t : ℤ) * b - a
      have bsmall : B.natAbs < b := by dsimp [B]; ring_nf at lo hi; omega
      apply ih B.natAbs bsmall A.natAbs
      have E : A ^ 2 - ((t : ℤ) ^ 2 + 1) * B ^ 2 =
          -((a : ℤ) ^ 2 - ((t : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2) := by dsimp [A, B]; ring
      simpa only [Int.natCast_natAbs, sq_abs] using
        (show (A ^ 2 - ((t : ℤ) ^ 2 + 1) * B ^ 2).natAbs = k by rw [E, Int.natAbs_neg, eq])
  simpa only [Int.natCast_natAbs, sq_abs] using go y.natAbs x.natAbs

lemma not_isSquare_prime {p : ℕ} (hp : p.Prime) : ¬ IsSquare p :=
  hp.not_isSquare

lemma not_isSquare_two_mul_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ IsSquare (2 * p) := by
  rintro ⟨a, ha⟩
  have h2 : (2 : ℕ) ∣ a * a := ⟨p, ha.symm⟩
  have haeven : (2 : ℕ) ∣ a :=
    ((Nat.prime_two.dvd_mul).mp h2).elim id id
  obtain ⟨k, hk⟩ := haeven
  have : (2 : ℕ) ∣ p := by
    have hmul : 2 * p = 2 * (2 * k * k) := by
      calc 2 * p = a * a := ha
        _ = (2 * k) * (2 * k) := by rw [hk]
        _ = 2 * (2 * k * k) := by ring
    have hpkk : p = 2 * k * k :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    exact ⟨k * k, by rw [hpkk]; ring⟩
  exact hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp this).symm

lemma no_small_odd_prime_norm {t p : ℕ} (ht : 2 ≤ t) (hp : p.Prime) (hodd : p ≠ 2)
    (hplt : p < t) (x y : ℤ) :
    (x ^ 2 - ((t : ℤ) ^ 2 + 1) * y ^ 2).natAbs ≠ p ∧
    (x ^ 2 - ((t : ℤ) ^ 2 + 1) * y ^ 2).natAbs ≠ 2 * p := by
  have h1 : p < 2 * t := lt_of_lt_of_le hplt (by nlinarith : t ≤ 2 * t)
  have h2 : 2 * p < 2 * t := Nat.mul_lt_mul_of_pos_left hplt (by decide)
  exact ⟨no_norm_lt_two_t ht hp.pos h1 hp.not_isSquare x y,
    no_norm_lt_two_t ht (Nat.succ_mul_pos _ hp.pos) h2 (not_isSquare_two_mul_odd_prime hp hodd) x y⟩

lemma not_isSquare_t_sq_add_one {t : ℕ} (ht : 0 < t) :
    ¬ IsSquare (((t : ℤ) ^ 2 + 1 : ℤ)) := by
  rintro ⟨z, hz⟩
  have : z ^ 2 - (t : ℤ) ^ 2 = 1 := by linarith
  have : (z - (t : ℤ)) * (z + (t : ℤ)) = 1 := by ring_nf at this ⊢; linarith
  have hpos : (0 : ℤ) ≤ t := Nat.cast_nonneg _
  have hz0 : 0 ≤ z ∨ z ≤ 0 := le_or_gt 0 z |>.imp_right le_of_lt
  -- the only integer factorizations of 1 are 1*1 and (-1)*(-1)
  have : z - (t : ℤ) = 1 ∧ z + (t : ℤ) = 1 ∨
      z - (t : ℤ) = -1 ∧ z + (t : ℤ) = -1 := by
    have hmul := this
    have habs : (z - (t : ℤ)).natAbs = 1 := by
      have : (z - (t : ℤ)).natAbs * (z + (t : ℤ)).natAbs = 1 := by
        rw [← Int.natAbs_mul, hmul, Int.natAbs_one]
      exact Nat.eq_one_of_mul_eq_one_right this
    have : z - (t : ℤ) = 1 ∨ z - (t : ℤ) = -1 :=
      Int.natAbs_eq_iff.mp habs
    rcases this with h | h
    · exact Or.inl ⟨h, by nlinarith⟩
    · exact Or.inr ⟨h, by nlinarith⟩
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : t = 0 := by omega
    exact (Nat.ne_zero_of_lt ht) (by exact_mod_cast this)
  · have : t = 0 := by omega
    exact (Nat.ne_zero_of_lt ht) (by exact_mod_cast this)

lemma not_isSquare_rat_t_sq_add_one {t : ℕ} (ht : 0 < t) :
    ¬ IsSquare (((t : ℤ) ^ 2 + 1 : ℚ)) := by
  rintro ⟨q, hq⟩
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) := by
    have := Rat.num_div_den q
    field_simp [hd] at this
    linarith
  have hq' : (q.num : ℚ) ^ 2 = ((t : ℤ) ^ 2 + 1 : ℚ) * (q.den : ℚ) ^ 2 := by
    calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hmul]
      _ = q * q * (q.den : ℚ) ^ 2 := by ring
      _ = ((t : ℤ) ^ 2 + 1) * (q.den : ℚ) ^ 2 := by rw [hq]
  have hintq : q.num * q.num = ((t : ℤ) ^ 2 + 1) * ((q.den : ℤ) * q.den) := by
    have : (q.num : ℚ) * q.num = ((t : ℤ) ^ 2 + 1 : ℚ) * ((q.den : ℚ) * q.den) := by
      simpa [pow_two] using hq'
    exact_mod_cast this
  have hden : q.den ∣ q.num.natAbs * q.num.natAbs := by
    have : (q.den : ℤ) ∣ q.num * q.num :=
      ⟨((t : ℤ) ^ 2 + 1) * q.den, by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hintq⟩
    have := Int.natAbs_dvd_natAbs.mpr this
    simpa [Int.natAbs_mul] using this
  have hden1 : q.den = 1 :=
    (q.reduced.symm.mul_right q.reduced.symm).eq_one_of_dvd hden
  exact not_isSquare_t_sq_add_one ht ⟨q.num, by
    simp [hden1] at hintq
    simpa [pow_two] using hintq.symm⟩

/-- `n - 2 j^2` is strictly positive and at least 3 under the large-`t` hypotheses. -/
lemma term_pos {n t j : ℕ} (hshape : 2 * n = t ^ 2 + 1) (hlarge : 3045 < t)
    (hj : j ≤ 339) : 2 * j ^ 2 + 2 < n := by
  have ht : 3046 ≤ t := by omega
  have hn : (3046 ^ 2 + 1) / 2 ≤ n := by
    have : 3046 ^ 2 + 1 ≤ t ^ 2 + 1 := by nlinarith
    have : 2 * n = t ^ 2 + 1 := hshape
    omega
  have : 2 * 339 ^ 2 + 2 < (3046 ^ 2 + 1) / 2 := by norm_num
  have : 2 * j ^ 2 + 2 ≤ 2 * 339 ^ 2 + 2 := by
    have : j ^ 2 ≤ 339 ^ 2 := Nat.pow_le_pow_left hj 2
    omega
  omega

lemma sqrt_term_lt_t {n t j : ℕ} (hshape : 2 * n = t ^ 2 + 1) (hlarge : 3045 < t)
    (hj : j ≤ 339) : (n - 2 * j ^ 2).sqrt < t := by
  have hpos := term_pos hshape hlarge hj
  have hle : n - 2 * j ^ 2 ≤ n := Nat.sub_le _ _
  have hn : n = (t ^ 2 + 1) / 2 :=
    (Nat.div_eq_of_eq_mul_right (by decide) hshape.symm).symm
  have nlt : n < t ^ 2 := by
    have ht : 1 < t := by omega
    have : t ^ 2 + 1 < 2 * t ^ 2 := by nlinarith
    have : 2 * n < 2 * t ^ 2 := by
      rw [hshape]; exact this
    exact Nat.lt_of_mul_lt_mul_left this
  have : n.sqrt < t := (Nat.sqrt_lt').mpr (lt_of_lt_of_le nlt le_rfl)
  exact lt_of_le_of_lt (Nat.sqrt_le_sqrt hle) this

end NearSquare1140

open NumberField Ideal NearSquare1140
open scoped nonZeroDivisors

namespace Erdos1140PrimeValues
open QuadraticAlgebra

noncomputable section

lemma odd_n_of_odd_t {n t : ℕ} (hodd : Odd t) (hshape : 2 * n = t ^ 2 + 1) : Odd n := by
  obtain ⟨u, hu⟩ := hodd
  have : n = 2 * u ^ 2 + 2 * u + 1 := by
    rw [hu] at hshape; nlinarith
  exact ⟨u * (u + 1), by nlinarith⟩

lemma d_mod_four {n t : ℕ} (hodd : Odd t) (hshape : 2 * n = t ^ 2 + 1) :
    ((2 * n : ℤ) % 4) ≠ 1 := by
  obtain ⟨u, hu⟩ := hodd
  have ht : (t : ℤ) = 2 * u + 1 := by exact_mod_cast hu
  have hsq : (t : ℤ) ^ 2 % 4 = 1 := by
    rw [ht]; ring_nf; omega
  have : (2 * n : ℤ) = (t : ℤ) ^ 2 + 1 := by exact_mod_cast hshape
  omega

/-- The given generator realises `ℚ(√(t²+1))`. -/
noncomputable def genHom {K : Type*} [Field K] [Algebra ℚ K]
    (s : K) {d : ℤ} (hs : s * s = (d : ℚ) • (1 : K)) :
    QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨s, by
    simpa [Algebra.smul_def, zero_smul, add_zero] using hs⟩

lemma genHom_omega {K : Type*} [Field K] [Algebra ℚ K]
    (s : K) {d : ℤ} (hs : s * s = (d : ℚ) • (1 : K)) :
    genHom s hs ω = s := by
  have hfun : ∀ z, genHom s hs z = z.re • (1 : K) + z.im • s := fun _ => rfl
  rw [hfun, omega_re, omega_im]
  simp

lemma genHom_surjective {K : Type*} [Field K] [Algebra ℚ K]
    (s : K) {d : ℤ} (hs : s * s = (d : ℚ) • (1 : K))
    (hgen : Algebra.adjoin ℚ ({s} : Set K) = ⊤) :
    Function.Surjective (genHom s hs) := by
  have hle : Algebra.adjoin ℚ ({s} : Set K) ≤ AlgHom.range (genHom s hs) := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    refine ⟨ω, ?_⟩
    simp [genHom_omega, hx]
  have hrange : AlgHom.range (genHom s hs) = ⊤ :=
    top_unique (hgen.symm.trans_le hle)
  intro y
  have : y ∈ AlgHom.range (genHom s hs) := by
    rw [hrange]
    trivial
  exact this

end
end Erdos1140PrimeValues

open NumberField Ideal NearSquare1140 QuadraticNumberFields
open scoped nonZeroDivisors

namespace Erdos1140PrimeValues
open QuadraticAlgebra

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The two class-group elements, once the class number is already 2
and a non-principal involution `Q` is present. -/
lemma two_classes {K : Type} [Field K] [NumberField K]
    (Q : (Ideal (𝓞 K))⁰) (hclass : NumberField.classNumber K = 2)
    (notp : ¬ Q.val.IsPrincipal) (c : ClassGroup (𝓞 K)) :
    c = 1 ∨ c = ClassGroup.mk0 Q := by
  classical
  have h1 : (1 : ClassGroup (𝓞 K)) ≠ ClassGroup.mk0 Q := fun h =>
    notp ((ClassGroup.mk0_eq_one_iff Q.prop).mp h.symm)
  have hcard : Nat.card (ClassGroup (𝓞 K)) = 2 :=
    Nat.card_eq_fintype_card.trans hclass
  obtain ⟨g, _hg1, huniq⟩ := (Nat.card_eq_two_iff' (1 : ClassGroup (𝓞 K))).mp hcard
  have hQg : ClassGroup.mk0 Q = g := huniq _ h1.symm
  by_cases hc : c = 1
  · exact Or.inl hc
  · exact Or.inr ((huniq c hc).trans hQg.symm)

set_option maxHeartbeats 2000000 in
lemma s_sq_as_smul {K : Type} [Field K] [Algebra ℚ K] {t : ℕ} {s : K}
    (hsq : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) :
    s * s = (((t : ℤ) ^ 2 + 1 : ℚ) : ℚ) • (1 : K) := by
  have h1 : s * s = ((t ^ 2 + 1 : ℕ) : K) := by simpa [pow_two] using hsq
  have h2 : ((t ^ 2 + 1 : ℕ) : K) = (((t : ℤ) ^ 2 + 1 : ℚ)) • (1 : K) := by
    simp [Algebra.smul_def, eq_ratCast]
    norm_cast
  exact h1.trans h2

set_option maxHeartbeats 2000000 in
lemma odd_term {n t j : ℕ} (hodd : Odd t) (hshape : 2 * n = t ^ 2 + 1)
    (hpos : 2 * j ^ 2 < n) : Odd (n - 2 * j ^ 2) := by
  have hn : Odd n := odd_n_of_odd_t hodd hshape
  obtain ⟨u, hu⟩ := hn
  refine ⟨u - j ^ 2, ?_⟩
  omega

set_option maxHeartbeats 2000000 in
/-- The necessary prime-values criterion. -/
theorem criterion
    (n t : ℕ) (hn : n.Prime) (ht : t.Prime) (hodd : Odd t)
    (hshape : 2 * n = t ^ 2 + 1) (hlarge : 3045 < t)
    (K : Type) [Field K] [NumberField K] (s : K)
    (hsq : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K))
    (hgen : Algebra.adjoin ℚ ({s} : Set K) = ⊤)
    (hclass : NumberField.classNumber K = 2)
    (j : ℕ) (hj : j ≤ 339) : (n - 2 * j ^ 2).Prime := by
  classical
  have ht2 : 2 ≤ t := by have := ht.two_le; omega
  have ht0 : 0 < t := by omega
  have hterm : 2 * j ^ 2 + 2 < n := term_pos hshape hlarge hj
  have hsub : 2 * j ^ 2 < n := by omega
  have mpos : 2 < n - 2 * j ^ 2 := by omega
  let d : ℤ := (t : ℤ) ^ 2 + 1
  have form : d = (t : ℤ) ^ 2 + 1 := rfl
  have form' : d = 2 * n := by
    dsimp [d]; exact_mod_cast hshape.symm
  have oddn : Odd n := odd_n_of_odd_t hodd hshape
  have n2 : ¬ 2 ∣ n := by
    intro h
    have : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
    have : n % 2 = 1 := Nat.odd_iff.mp oddn
    omega
  have sfN : Squarefree (2 * n) :=
    (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr n2)).mpr
      ⟨Nat.prime_two.squarefree, hn.squarefree⟩
  have sf : Squarefree d := by
    simpa [form'] using (Int.squarefree_natCast.mpr sfN)
  have dne : d ≠ 1 := by
    have : 1 < d := by dsimp [d]; nlinarith
    omega
  have md : d % 4 ≠ 1 := by
    have hmd := d_mod_four hodd hshape
    simpa [form'] using hmd
  haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨by
    simpa [d] using not_isSquare_rat_t_sq_add_one ht0⟩
  have hs : s * s = (d : ℚ) • (1 : K) := by
    simpa [d] using s_sq_as_smul hsq
  let ψ : Qsqrtd (d : ℚ) →ₐ[ℚ] K := genHom s hs
  have ψ_surj : Function.Surjective ψ := genHom_surjective s hs hgen
  have ψ_inj : Function.Injective ψ := (ψ : Qsqrtd (d : ℚ) →+* K).injective
  let φ : QuadraticNumberFields.Zsqrtd d →+* K :=
    ψ.toRingHom.comp (QuadraticNumberFields.Zsqrtd.toQsqrtdHom d)
  have φ_inj : Function.Injective φ :=
    ψ_inj.comp (QuadraticNumberFields.Zsqrtd.toQsqrtdHom_injective d)
  have φ_int : ∀ z : QuadraticNumberFields.Zsqrtd d, IsIntegral ℤ (φ z) := fun z =>
    IsIntegral.map (A := ℚ) ψ (RingOfIntegers.isIntegral_toQsqrtd d z)
  have φ_ex : ∀ x : K, IsIntegral ℤ x → ∃ z : QuadraticNumberFields.Zsqrtd d, φ z = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := ψ_surj x
    have hy : IsIntegral ℤ y :=
      (isIntegral_algHom_iff (ψ.restrictScalars ℤ) ψ_inj).mp hx
    obtain ⟨z, hz⟩ :=
      RingOfIntegers.exists_zsqrtd_of_isIntegral_of_ne_one_mod_four d sf dne md hy
    exact ⟨z, by simp [φ, hz]⟩
  let e : 𝓞 K ≃+* QuadraticNumberFields.Zsqrtd d :=
    RingOfIntegers.ringOfIntegers_equiv_of_embedding K (QuadraticNumberFields.Zsqrtd d) φ φ_inj φ_ex φ_int
  let jj : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K :=
    RingOfIntegers.ringEquivToIntAlgEquiv e.symm
  have deven : (d : ZMod 2) = 0 := by
    have : (2 : ℤ) ∣ d := by
      obtain ⟨u, hu⟩ := hodd
      have : d = 2 * (2 * u * (u + 1) + 1) := by
        dsimp [d]
        have : (t : ℤ) = 2 * u + 1 := by exact_mod_cast hu
        rw [this]; ring
      exact ⟨_, this⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mpr this
  obtain ⟨Q, qn, uni⟩ := unique_norm_two jj deven
  have notp : ¬ Q.val.IsPrincipal := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := jj.surjective x
    apply no_two ht2 a b
    have hx' : Q.val = Ideal.span {jj ⟨a, b⟩} := by
      simpa [Ideal.submodule_span_eq] using hx
    simpa only [hx', Ideal.absNorm_span_singleton, coordinate_norm, form] using qn
  have rk : Module.finrank ℚ K = 2 := by
    let ψe : Qsqrtd (d : ℚ) ≃ₐ[ℚ] K := AlgEquiv.ofBijective ψ ⟨ψ_inj, ψ_surj⟩
    have hfin := LinearEquiv.finrank_eq ψe.toLinearEquiv
    have hqa := Qsqrtd.finrank_ratAlgebra_eq_finrank_quadraticAlgebra (d : ℚ)
    have h2 := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
    exact hfin.symm.trans (hqa.symm.trans h2)
  have qinv : ClassGroup.mk0 Q = (ClassGroup.mk0 Q)⁻¹ := by
    apply factor_at_two Q uni Q (2 : 𝓞 K)
    · simpa only [qn, Nat.cast_ofNat] using Ideal.absNorm_mem Q.val
    · change (Ideal.span {((2 : ℕ) : 𝓞 K)}).absNorm = _
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk, qn]
      decide
  -- now the prime-factor argument
  by_contra hnp
  let m := n - 2 * j ^ 2
  have hmpos : 0 < m := by omega
  have hmin : m.minFac.Prime := Nat.minFac_prime (ne_of_gt (by omega : 1 < m))
  have hmdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hmpos hnp
  have hp_lt : m.minFac < t :=
    lt_of_le_of_lt
      (Nat.le_sqrt.mpr (by simpa [m, pow_two] using hmsq))
      (sqrt_term_lt_t hshape hlarge hj)
  have hp_ne2 : m.minFac ≠ 2 := by
    have : Odd m := odd_term hodd hshape hsub
    intro h2
    have h2d : 2 ∣ m := by rw [← h2]; exact hmdvd
    have : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2d
    have : m % 2 = 1 := Nat.odd_iff.mp (odd_term hodd hshape hsub)
    omega
  let p := m.minFac
  have hp : p.Prime := hmin
  haveI : Fact p.Prime := ⟨hp⟩
  have hrest : n = m + 2 * j ^ 2 := (Nat.sub_add_cancel hsub.le).symm
  have hr2 : ((2 * (j : ℤ)) : ZMod p) ^ 2 = (d : ZMod p) := by
    have h2m : (p : ℕ) ∣ 2 * m := dvd_mul_of_dvd_right hmdvd 2
    have h2m0 : ((2 * m : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * m) p).mpr h2m
    have hsum : 2 * n = 2 * m + 4 * j ^ 2 := by
      rw [hrest]; ring
    have h2n : ((2 * n : ℕ) : ZMod p) = ((4 * j ^ 2 : ℕ) : ZMod p) := by
      rw [hsum, Nat.cast_add, h2m0, zero_add]
    have hd2n : (d : ZMod p) = ((2 * n : ℕ) : ZMod p) := by
      simp [form']
    have hsq : ((2 * (j : ℤ)) : ZMod p) ^ 2 = ((4 * j ^ 2 : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hsq, ← h2n, hd2n]
  let r : ZMod p := ((2 * (j : ℤ)) : ZMod p)
  have hr : r ^ 2 = (d : ZMod p) := hr2
  let hR : QuadraticNumberFields.Zsqrtd d →+* ZMod p :=
    { toFun := fun z => (z.re : ZMod p) + (z.im : ZMod p) * r
      map_one' := by simp
      map_zero' := by simp
      map_add' := by intro a b; simp; ring
      map_mul' := by
        intro a b
        have hre : ((a * b).re : ZMod p) = a.re * b.re + (d : ZMod p) * a.im * b.im := by
          simp
        have him : ((a * b).im : ZMod p) = a.re * b.im + a.im * b.re := by
          simp
        rw [hre, him, ← hr]
        ring }
  let f : 𝓞 K →+* ZMod p := hR.comp jj.symm.toRingHom
  have f_eval (a b : ℤ) : f (jj ⟨a, b⟩) = (a : ZMod p) + (b : ZMod p) * r := by
    simp [f, hR]
  have sur : Function.Surjective f := fun y => by
    refine ⟨jj ⟨(y.val : ℤ), 0⟩, ?_⟩
    simp [f_eval, ZMod.natCast_val]
  have size : (RingHom.ker f).absNorm = p :=
    (Nat.card_congr (f.quotientKerEquivOfSurjective sur).toEquiv).trans
      (by simp [Nat.card_eq_fintype_card, ZMod.card])
  let P : (Ideal (𝓞 K))⁰ :=
    ⟨RingHom.ker f, (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors).mp (by
      have : p ≠ 0 := hp.ne_zero
      omega)⟩
  have nP : P.val.absNorm = p := size
  have hcases := two_classes Q hclass notp (ClassGroup.mk0 P)
  rcases hcases with hprin | hcl
  · have : P.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff P.prop).mp hprin
    obtain ⟨x, hx⟩ := this
    obtain ⟨⟨a, b⟩, rfl⟩ := jj.surjective x
    have hnrm : (a ^ 2 - d * b ^ 2).natAbs = p := by
      have hx' : P.val = Ideal.span {jj ⟨a, b⟩} := by
        simpa [Ideal.submodule_span_eq] using hx
      simpa only [hx', Ideal.absNorm_span_singleton, coordinate_norm] using nP
    have := (no_small_odd_prime_norm ht2 hp hp_ne2 hp_lt a b).1
    exact this (by simpa [form] using hnrm)
  · let PQ : (Ideal (𝓞 K))⁰ := P * Q
    have h1 : ClassGroup.mk0 PQ = 1 := by
      have hm : ClassGroup.mk0 PQ = ClassGroup.mk0 P * ClassGroup.mk0 Q := map_mul _ _ _
      rw [hm, hcl]
      calc ClassGroup.mk0 Q * ClassGroup.mk0 Q
          = ClassGroup.mk0 Q * (ClassGroup.mk0 Q)⁻¹ := by nth_rw 2 [qinv]
        _ = 1 := mul_inv_cancel _
    have : PQ.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff PQ.prop).mp h1
    obtain ⟨x, hx⟩ := this
    obtain ⟨⟨a, b⟩, rfl⟩ := jj.surjective x
    have hnrm : (a ^ 2 - d * b ^ 2).natAbs = p * 2 := by
      have hx' : PQ.val = Ideal.span {jj ⟨a, b⟩} := by
        simpa [Ideal.submodule_span_eq] using hx
      have : PQ.val.absNorm = p * 2 := by
        change (P.val * Q.val).absNorm = _
        rw [map_mul, nP, qn]
      simpa only [hx', Ideal.absNorm_span_singleton, coordinate_norm] using this
    have := (no_small_odd_prime_norm ht2 hp hp_ne2 hp_lt a b).2
    exact this (by simpa [form, mul_comm] using hnrm)

end
end Erdos1140PrimeValues

theorem OMA.solution :
    OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n t hn ht hodd hshape hlarge K _instK _instNF s hsq hgen hclass
  exact Erdos1140PrimeValues.criterion n t hn ht hodd hshape hlarge K s hsq hgen hclass
