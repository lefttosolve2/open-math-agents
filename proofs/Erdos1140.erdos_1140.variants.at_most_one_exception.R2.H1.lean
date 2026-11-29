import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2
import Mathlib
/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
The quadratic field, integrality, discriminant and real-place lemmas below are adapted
from WangFrankie/QuadraticNumberFields, revision a458ae67e9a10e91355afaebfdd55ecbceebc4bc,
under the Apache 2.0 license. The class-number arguments adapt the merged R1.H1.R1.H1
and R1.H2.R1.H1 proofs, the shape lemmas follow R2, and the regulator/residue upper bound
implements the unit strategy from MechaNuggan's desk note 114249.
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


namespace Erdos1140R2H1
open Erdos1140 NumberField Ideal
open scoped nonZeroDivisors NumberField

private lemma shapeOne (n : ℕ) (hbig : 199 < n) (hp : n.Prime) (hm : n % 4 ≠ 3)
    (good : Erdos1140Prop n) :
    ∃ t : ℕ, t.Prime ∧ Odd t ∧ 2 * n = t ^ 2 + 1 := by
  letI : Fact n.Prime := ⟨hp⟩
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq hm
  have go (a b : ℕ) (hle : b ≤ a) (eq : a ^ 2 + b ^ 2 = n) :
      ∃ t : ℕ, t.Prime ∧ Odd t ∧ 2 * n = t ^ 2 + 1 := by
    have hne : a ≠ b := by
      rintro rfl
      have dvd : 2 ∣ n := ⟨a ^ 2, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dvd
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have dp : 0 < d := by omega
    have lt : 2 * b ^ 2 < n := by
      nlinarith [Nat.pow_lt_pow_left (show b < a by omega) (by decide : 2 ≠ 0)]
    have diff : n - 2 * b ^ 2 = d * (a + b) := by
      apply Nat.sub_eq_of_eq_add
      rw [← eq, hd]
      ring
    have pm := good.2 b lt
    rw [diff] at pm
    rcases Nat.prime_mul_iff.mp pm with ⟨_, one⟩ | ⟨pt, one⟩
    · have small : a = 1 ∧ b = 0 := by omega
      rw [small.1, small.2] at eq
      norm_num at eq
      omega
    · refine ⟨a + b, pt, pt.odd_of_ne_two (by omega), ?_⟩
      rw [one] at hd
      rw [← eq, hd]
      ring
  rcases le_total a b with ab | ba
  · exact go b a ab (by rwa [add_comm])
  · exact go a b ba h

private lemma square_mod (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : ∀ a : Fin 8, a.val ^ 2 % 8 = 0 ∨ a.val ^ 2 % 8 = 1 ∨ a.val ^ 2 % 8 = 4 := by decide
  simpa [Nat.pow_mod] using h ⟨x % 8, Nat.mod_lt _ (by decide)⟩

private lemma no_root {n : ℕ} (res : n % 4 = 3) (prop : Erdos1140Prop n)
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (le : p ^ 2 ≤ 2 * n) (a : ZMod p) :
    2 * a ^ 2 ≠ (n : ZMod p) := by
  intro eq
  let _ : Fact p.Prime := ⟨hp⟩
  let r := a.valMinAbs.natAbs
  have hr : r ≤ p / 2 := ZMod.natAbs_valMinAbs_le a
  have oddp := hp.eq_two_or_odd.resolve_left odd
  have pr : 2 * r + 1 ≤ p := by omega
  have sp := square_mod p
  have gap : p ^ 2 + 1 < 2 * n := by omega
  have hsq := Nat.pow_le_pow_left pr 2
  have room : 2 * r ^ 2 + p < n := by
    zify at pr gap ⊢
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ) - (2 * r + 1) by omega)
      (show 0 ≤ (p : ℤ) + (2 * r + 1) - 2 by omega)]
  have er : 2 * (r : ZMod p) ^ 2 = (n : ZMod p) := by
    change 2 * (a.valMinAbs.natAbs : ZMod p) ^ 2 = _
    rw [ZMod.natCast_natAbs_valMinAbs]
    split <;> simpa using eq
  have hd : p ∣ n - 2 * r ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [er, sub_self]
  have prime := prop.2 r (by omega)
  have e := (Nat.prime_dvd_prime_iff_eq hp prime).mp hd
  omega

private lemma nearest (n : ℕ) : ∃ k d : ℕ, d ≤ (2 * n).sqrt ∧
    (n = 2 * k ^ 2 + d ∨ 2 * k ^ 2 = n + d) := by
  let s := (2 * n).sqrt
  let j := s / 2
  have lo : s ^ 2 ≤ 2 * n := Nat.sqrt_le' _
  have hi : 2 * n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have cases : s = 2 * j ∨ s = 2 * j + 1 := by dsimp [j]; omega
  rcases cases with e | e
  · rw [e] at lo hi
    have low : 2 * j ^ 2 ≤ n := by nlinarith
    refine ⟨j, n - 2 * j ^ 2, ?_, Or.inl (by omega)⟩
    change n - 2 * j ^ 2 ≤ s
    rw [e]
    have up : n ≤ 2 * j ^ 2 + 2 * j := by nlinarith
    omega
  · rw [e] at lo hi
    have up : n ≤ 2 * (j + 1) ^ 2 := by nlinarith
    refine ⟨j + 1, 2 * (j + 1) ^ 2 - n, ?_, Or.inr (by omega)⟩
    change 2 * (j + 1) ^ 2 - n ≤ s
    rw [e]
    have h : 2 * (j + 1) ^ 2 ≤ n + (2 * j + 1) := by nlinarith
    omega

private lemma shapeThree {n : ℕ} (res : n % 4 = 3) (prop : Erdos1140Prop n)
    (one : ∀ x : ℕ, n ≠ 2 * x ^ 2 + 1) : ∃ y : ℕ, 2 * n + 2 = (4 * y) ^ 2 := by
  obtain ⟨k, d, le, h⟩ := nearest n
  have odd : d % 2 = 1 := by rcases h with h | h <;> omega
  have d1 : d = 1 := by
    by_contra hn
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hn
    have pd : p ∣ d := Nat.minFac_dvd _
    have pn : p ≠ 2 := by intro e; rw [e] at pd; omega
    have small : p ^ 2 ≤ 2 * n := Nat.le_sqrt'.mp ((Nat.le_of_dvd (by omega) pd).trans le)
    apply no_root res prop hp pn small (k : ZMod p)
    have zero := (ZMod.natCast_eq_zero_iff d p).mpr pd
    rcases h with h | h
    · have e := congrArg (fun x : ℕ => (x : ZMod p)) h
      push_cast at e
      simpa [zero] using e.symm
    · have e := congrArg (fun x : ℕ => (x : ZMod p)) h
      push_cast at e
      simpa [zero] using e
  subst d
  rcases h with h | h
  · exact (one k h).elim
  have ke : k % 2 = 0 := by
    have ks := square_mod k
    by_contra hn
    have : k ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; simp [show k % 2 = 1 by omega]
    omega
  refine ⟨k / 2, ?_⟩
  have ek : k = 2 * (k / 2) := by omega
  conv_lhs at h => rw [ek]
  nlinarith

private lemma inert_of_prop_one {n t : ℕ} (prop : Erdos1140Prop n) (shape : 2 * n = t ^ 2 + 1)
    (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) (hqt : q < t) :
    ¬ IsSquare ((2 * n : ℕ) : ZMod q) := by
  rintro ⟨u, hu⟩
  letI : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let a : ZMod q := u / 2
  have ha : 2 * a ^ 2 = (n : ZMod q) := by
    have h4 : (2 : ZMod q) * (2 * a ^ 2) = (2 : ZMod q) * (n : ZMod q) := by
      have hu' : u * u = 2 * (n : ZMod q) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hu.symm
      dsimp [a]
      field_simp [h2ne]
      linear_combination hu'
    exact mul_left_cancel₀ h2ne h4
  let r := a.valMinAbs.natAbs
  have hr : r ≤ q / 2 := ZMod.natAbs_valMinAbs_le a
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2r : 2 * r + 1 ≤ q := by omega
  have hsq_r : (2 * r + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h2r 2
  have hsq_qt : q ^ 2 + 1 ≤ t ^ 2 := by
    have : q + 1 ≤ t := by omega
    have h1 := Nat.pow_le_pow_left this 2
    nlinarith
  have room : 2 * r ^ 2 + q < n := by
    zify at h2r hsq_r hsq_qt shape ⊢
    nlinarith [mul_nonneg (show 0 ≤ (q : ℤ) - (2 * r + 1) by omega)
      (show 0 ≤ (q : ℤ) + (2 * r + 1) - 2 by omega)]
  have er : 2 * (r : ZMod q) ^ 2 = (n : ZMod q) := by
    change 2 * (a.valMinAbs.natAbs : ZMod q) ^ 2 = _
    rw [ZMod.natCast_natAbs_valMinAbs]
    split <;> simpa using ha
  have hd : q ∣ n - 2 * r ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [er, sub_self]
  have hpr := prop.2 r (by omega)
  have heq := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hd
  omega

set_option maxHeartbeats 1800000 in
private lemma classNumber_eq_two_of_shapeOne {n t : ℕ} (pn : n.Prime) (pt : t.Prime)
    (ot : Odd t) (shape : 2 * n = t ^ 2 + 1)
    (inert : ∀ q : ℕ, q.Prime → 2 < q → q < t → ¬ IsSquare ((2 * n : ℕ) : ZMod q))
    [Fact (Squarefree (2 * (n : ℤ)))] [Fact ((2 * (n : ℤ)) ≠ 1)] :
    NumberField.classNumber (Qsqrtd ((2 * (n : ℤ) : ℤ) : ℚ)) = 2 := by
  classical
  have tl : 3 ≤ t := by have := pt.two_le; obtain ⟨u, e⟩ := ot; omega
  have oddn : n % 2 = 1 := by
    obtain ⟨u, e⟩ := ot
    rw [e] at shape
    have he : n = 2 * u ^ 2 + 2 * u + 1 := by nlinarith
    omega
  set d : ℤ := 2 * (n : ℤ)
  have pos : 0 < d := by dsimp [d]; omega
  have md : d % 4 ≠ 1 := by dsimp [d]; omega
  have form : d = (t : ℤ) ^ 2 + 1 := by dsimp [d]; exact_mod_cast shape
  let K := Qsqrtd (d : ℚ)
  let e := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d md
  let j : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K :=
    QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv e.symm
  have rk := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  obtain ⟨Q, qn, uni⟩ := NearSquare1140.unique_norm_two j (by simp [d, show (2 : ZMod 2) = 0 from rfl])
  have notp : ¬ Q.val.IsPrincipal := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := j.surjective x
    apply NearSquare1140.no_two (show 2 ≤ t by omega) a b
    rw [submodule_span_eq] at hx
    simpa only [hx, Ideal.absNorm_span_singleton, NearSquare1140.coordinate_norm, form] using qn
  have qinv : ClassGroup.mk0 Q = (ClassGroup.mk0 Q)⁻¹ := by
    apply NearSquare1140.factor_at_two Q uni Q (2 : 𝓞 K)
    · simpa only [qn, Nat.cast_ofNat] using Ideal.absNorm_mem Q.val
    · change (Ideal.span {((2 : ℕ) : 𝓞 K)}).absNorm = _
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk, qn]; decide
  apply NearSquare1140.class_two Q notp qinv t
  · intro c
    obtain ⟨I, hc, B⟩ := NumberField.exists_ideal_in_class_of_norm_le c
    refine ⟨I, hc, ?_⟩
    rw [show NumberField.InfinitePlace.nrComplexPlaces K = 0 from
          Qsqrtd.nrComplexPlaces_eq_zero_of_pos d pos, rk,
      show NumberField.discr K = 4 * d from
          QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d md] at B
    have dp : (0 : ℝ) ≤ d := by exact_mod_cast pos.le
    norm_num [abs_of_nonneg dp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at B
    have aux : ((I.val.absNorm : ℝ)) ^ 2 ≤ d := by
      nlinarith [Real.sq_sqrt dp, Nat.cast_nonneg (α := ℝ) I.val.absNorm, Real.sqrt_nonneg (d : ℝ)]
    have ee : (d : ℝ) = (t : ℝ) ^ 2 + 1 := by exact_mod_cast form
    have bound : I.val.absNorm ^ 2 ≤ t ^ 2 + 1 := by exact_mod_cast (aux.trans_eq ee)
    by_contra! no
    nlinarith [Nat.pow_le_pow_left (show t + 1 ≤ I.val.absNorm by omega) 2]
  · intro P hP bound
    letI : P.val.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
    obtain ⟨p, i, _, pm, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
    have le : Ideal.span {(p : 𝓞 K)} ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr pm
    have size : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk]
    obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow hp).mp (size ▸ Ideal.absNorm_dvd_absNorm_of_le le)
    interval_cases k
    · exact (hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using eq))).elim
    · have nP : P.val.absNorm = p := by simpa using eq
      by_cases two : p = 2
      · right; have ePQ : P = Q := Subtype.ext (uni P.val (nP.trans two)); rw [ePQ]
      obtain ⟨f, hf⟩ := NearSquare1140.prime_quot P.val hp nP
      letI : Fact p.Prime := ⟨hp⟩
      let u := f (j QuadraticAlgebra.omega)
      have ur : u ^ 2 = ((2 * n : ℕ) : ZMod p) := by
        simpa only [d, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
          using NearSquare1140.omega_eval j f
      have eqp : p = t := by
        by_contra! hn
        exact inert p hp (by have := hp.two_le; omega) (by omega) ⟨u, by simpa [sq] using ur.symm⟩
      have tp : (t : ZMod p) = 0 := by rw [← eqp]; exact ZMod.natCast_self _
      have u1 : u ^ 2 = 1 := by rw [ur, shape]; push_cast; simp [tp]
      obtain ⟨b, hb, hz⟩ : ∃ b : ℤ, b ^ 2 = 1 ∧ ((t : ZMod p) + 1) + (b : ZMod p) * u = 0 := by
        rcases sq_eq_one_iff.mp u1 with v | v
        · exact ⟨-1, by norm_num, by simp [v, tp]⟩
        · exact ⟨1, by norm_num, by simp [v, tp]⟩
      let x := j ⟨(t : ℤ) + 1, b⟩
      have mem : x ∈ P.val := (hf x).mp (by
        simpa only [x, NearSquare1140.coord_eval, Int.cast_add, Int.cast_natCast, Int.cast_one, u]
          using hz)
      right
      rw [qinv]
      apply NearSquare1140.factor_at_two Q uni P x mem
      rw [Ideal.absNorm_span_singleton, NearSquare1140.coordinate_norm, nP, eqp]
      have nx : ((t : ℤ) + 1) ^ 2 - d * b ^ 2 = 2 * t := by rw [form, hb]; ring
      rw [nx, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_comm 2 t
    · left
      apply (ClassGroup.mk0_eq_one_iff P.prop).mpr
      exact ⟨(p : 𝓞 K), (SmallPrimes1140.of_le_same le (size.trans eq.symm)
        (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P))).symm⟩

set_option maxHeartbeats 1200000 in
private lemma classNumber_eq_one_of_shapeThree {n y : ℕ} (hn : n.Prime) (res : n % 4 = 3)
    (shape : 2 * n + 2 = (4 * y) ^ 2)
    (nonsq : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ≤ 2 * n → ∀ a : ZMod p, 2 * a ^ 2 ≠ (n : ZMod p))
    [Fact (Squarefree (2 * (n : ℤ)))] [Fact ((2 * (n : ℤ)) ≠ 1)] :
    NumberField.classNumber (Qsqrtd ((2 * (n : ℤ) : ℤ) : ℚ)) = 1 := by
  classical
  set d : ℤ := 2 * (n : ℤ)
  have dpos : 0 < d := by dsimp [d]; omega
  have modfour : d % 4 ≠ 1 := by dsimp [d]; omega
  let K := Qsqrtd (d : ℚ)
  let e := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d modfour
  let j : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K :=
    QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv e.symm
  let w : QuadraticAlgebra ℤ d 0 := ⟨0, 1⟩
  have ws : w ^ 2 = (d : QuadraticAlgebra ℤ d 0) := by
    ext <;> simp [w, pow_two]
  let t : 𝓞 K := j w
  have ts : t ^ 2 = (d : 𝓞 K) := by simpa only [map_pow, map_intCast] using congrArg j ws
  have rk := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  haveI : IsPrincipalIdealRing (𝓞 K) := by
    apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
    intro I hI bound
    let P : Ideal (𝓞 K) := I.val
    have nz : P ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
    letI : P.IsMaximal := hI.isMaximal nz
    change (P.absNorm : ℝ) ≤ _ at bound
    rw [show NumberField.InfinitePlace.nrComplexPlaces K = 0 from
          Qsqrtd.nrComplexPlaces_eq_zero_of_pos d dpos, rk,
      show NumberField.discr K = 4 * d from
          QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d modfour] at bound
    have dd : (0 : ℝ) ≤ d := by exact_mod_cast dpos.le
    norm_num [abs_of_nonneg dd, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at bound
    have small : P.absNorm ^ 2 ≤ 2 * n := by
      have := Real.sq_sqrt dd
      have h : (P.absNorm : ℝ) ^ 2 ≤ d := by
        nlinarith [Nat.cast_nonneg (α := ℝ) P.absNorm, Real.sqrt_nonneg (d : ℝ)]
      dsimp [d] at h
      exact_mod_cast h
    have pnz : P.absNorm ≠ 0 := fun z => nz (Ideal.absNorm_eq_zero_iff.mp z)
    obtain ⟨p, i, ipos, pm, hp, hi⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have le : span {(p : 𝓞 K)} ≤ P := (span_singleton_le_iff_mem _).2 pm
    have size : (span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
      rw [absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk]
    have dvd : P.absNorm ∣ p ^ 2 := size ▸ Ideal.absNorm_dvd_absNorm_of_le le
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp dvd
    interval_cases k
    · exact (hI.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hk'))).elim
    · have norm : P.absNorm = p := by simpa using hk'
      have qq := (Ideal.absNorm_ne_zero_iff P).mp pnz
      letI := Fintype.ofFinite (𝓞 K ⧸ P)
      let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [← Nat.card_eq_fintype_card]; exact norm)
      let f := u.symm.toRingHom.comp (Ideal.Quotient.mk P)
      have r : f t ^ 2 = 2 * (n : ZMod p) := by
        rw [← map_pow, ts, map_intCast]; simp [d]
      by_cases two : p = 2
      · rcases two with rfl
        have ft : f t = 0 := by
          simpa only [show (2 : ZMod 2) = 0 from rfl, zero_mul,
            pow_eq_zero_iff (by decide : 2 ≠ 0)] using r
        let v : 𝓞 K := (4 * y : ℕ) + t
        have vm : v ∈ P := by
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          apply u.symm.injective
          change f v = u.symm 0
          change f (((4 * y : ℕ) : 𝓞 K) + t) = _
          rw [map_add, map_natCast, ft, map_zero, Nat.cast_mul, Nat.cast_ofNat,
            show (4 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
        have nelem : Algebra.norm ℤ v = 2 := by
          let x : QuadraticAlgebra ℤ d 0 := (4 * y : ℕ) + w
          have jx : j x = v := by simp only [x, v, t, map_add, map_natCast]
          rw [← jx, Algebra.norm_eq_of_algEquiv j,
            Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),
            QuadraticAlgebra.leftMulMatrix_eq, Matrix.det_fin_two]
          have hs : 2 * (n : ℤ) + 2 = (4 * (y : ℤ)) ^ 2 := by exact_mod_cast shape
          simp [x, w, d, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> nlinarith
        have en : (Ideal.span {v}).absNorm = P.absNorm := by
          rw [Ideal.absNorm_span_singleton, nelem, norm]; decide
        exact ⟨v, (SmallPrimes1140.of_le_same ((Ideal.span_singleton_le_iff_mem _).mpr vm) en pnz).symm⟩
      · letI : Fact p.Prime := ⟨hp⟩
        have ht : (2 : ZMod p) ≠ 0 := by
          change ((2 : ℕ) : ZMod p) ≠ 0
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun z : p ∣ 2 => two ((Nat.dvd_prime Nat.prime_two).mp z |>.resolve_left hp.ne_one)
        apply False.elim (nonsq p hp two (norm ▸ small) ((f t) / 2) ?_)
        field_simp
        linear_combination r
    · exact ⟨(p : 𝓞 K), (SmallPrimes1140.of_le_same le (size.trans hk'.symm) pnz).symm⟩
  exact NumberField.classNumber_eq_one_iff.mpr inferInstance

private lemma regulator_le_log_of_pell_unit (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (hd : 0 < d) (hd4 : d % 4 ≠ 1) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hpell : a ^ 2 - d * b ^ 2 = 1 ∨ a ^ 2 - d * b ^ 2 = -1) :
    NumberField.Units.regulator (Qsqrtd (d : ℚ)) ≤
      Real.log ((a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)) := by
  classical
  let K := Qsqrtd (d : ℚ)
  let e := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d hd4
  let u₀ : QuadraticAlgebra ℤ d 0 := ⟨a, b⟩
  let v₀ : QuadraticAlgebra ℤ d 0 := if a ^ 2 - d * b ^ 2 = 1 then ⟨a, -b⟩ else ⟨-a, b⟩
  have h1z_re : (1 : QuadraticAlgebra ℤ d 0).re = 1 := rfl
  have h1z_im : (1 : QuadraticAlgebra ℤ d 0).im = 0 := rfl
  have huv : u₀ * v₀ = 1 := by
    rcases hpell with h | h
    · dsimp [u₀, v₀]; rw [if_pos h]; ext
      · simp [h1z_re]; linear_combination h
      · simp [h1z_im]; ring
    · dsimp [u₀, v₀]; rw [if_neg (by omega)]; ext
      · simp [h1z_re]; linear_combination -h
      · simp [h1z_im]; ring
  have hvu : v₀ * u₀ = 1 := by
    rw [mul_comm]; exact huv
  let u : (𝓞 K)ˣ :=
    { val := e.symm u₀
      inv := e.symm v₀
      val_inv := by rw [← map_mul, huv, map_one]
      inv_val := by rw [← map_mul, hvu, map_one] }
  have hu_coe : ((u : 𝓞 K) : K) = (a : K) + (b : K) * QuadraticAlgebra.omega := by
    have happ : QuadraticNumberFields.Zsqrtd.toQsqrtdHom d (e (e.symm u₀)) =
        ((e.symm u₀ : 𝓞 K) : K) := by
      simpa [e, QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one]
        using QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_of_embedding_apply
          (QuadraticNumberFields.Zsqrtd.toQsqrtdHom d)
          (QuadraticNumberFields.Zsqrtd.toQsqrtdHom_injective d)
          (fun _ hx => QuadraticNumberFields.RingOfIntegers.exists_zsqrtd_of_isIntegral_of_ne_one_mod_four
            d Fact.out Fact.out hd4 hx)
          (fun z => QuadraticNumberFields.RingOfIntegers.isIntegral_toQsqrtd d z)
          (e.symm u₀)
    rw [e.apply_symm_apply] at happ
    change ((e.symm u₀ : 𝓞 K) : K) = _
    rw [← happ]
    dsimp [K]
    ext <;> (simp [u₀]; rfl)
  set ε : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hε_gt1 : 1 < ε := by dsimp [ε]; nlinarith
  have hε_pos : 0 < ε := by linarith
  have hlogε_pos : 0 < Real.log ε := Real.log_pos hε_gt1
  have hplace_log : ∀ w : NumberField.InfinitePlace K,
      |Real.log (w ((u : 𝓞 K) : K))| = Real.log ε := by
    intro w
    have hsq : w.embedding (QuadraticAlgebra.omega : K) ^ 2 = ((d : ℚ) : ℂ) :=
      Qsqrtd.embedding_omega_sq w
    have hre_sq : (w.embedding (QuadraticAlgebra.omega : K)).re ^ 2 -
        (w.embedding (QuadraticAlgebra.omega : K)).im ^ 2 = (d : ℝ) := by
      have := congr_arg Complex.re hsq
      simp [sq, Complex.mul_re] at this; linarith
    have him_eq : 2 * (w.embedding (QuadraticAlgebra.omega : K)).re *
        (w.embedding (QuadraticAlgebra.omega : K)).im = 0 := by
      have := congr_arg Complex.im hsq
      simp [sq, Complex.mul_im] at this; linarith
    have him : (w.embedding (QuadraticAlgebra.omega : K)).im = 0 := by
      rcases mul_eq_zero.mp him_eq with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · rw [h] at hre_sq; simp at hre_sq
          nlinarith [sq_nonneg (w.embedding (QuadraticAlgebra.omega : K)).im]
      · exact h
    have hre2 : (w.embedding (QuadraticAlgebra.omega : K)).re ^ 2 = (Real.sqrt (d : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hd_pos.le]
      rw [him] at hre_sq
      nlinarith
    have hom : w.embedding (QuadraticAlgebra.omega : K) =
        ((w.embedding (QuadraticAlgebra.omega : K)).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hwu : w ((u : 𝓞 K) : K) =
        |(a : ℝ) + (b : ℝ) * (w.embedding (QuadraticAlgebra.omega : K)).re| := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq, hu_coe, map_add, map_mul,
        map_intCast, map_intCast, hom]
      norm_cast
    rw [hwu]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre2 with hr | hr
    · rw [hr, abs_of_pos hε_pos, abs_of_pos hlogε_pos]
    · rw [hr]
      set η : ℝ := (a : ℝ) + (b : ℝ) * (-Real.sqrt (d : ℝ))
      have hprod : η * ε = (a : ℝ) ^ 2 - (d : ℝ) * (b : ℝ) ^ 2 := by
        dsimp [η, ε]
        have hsd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        nlinarith [hsd]
      have habs_prod : |η| * ε = 1 := by
        rw [← abs_of_pos hε_pos, ← abs_mul, hprod]
        rcases hpell with h | h
        · have h' : (a : ℝ) ^ 2 - (d : ℝ) * (b : ℝ) ^ 2 = 1 := by exact_mod_cast h
          rw [h', abs_one]
        · have h' : (a : ℝ) ^ 2 - (d : ℝ) * (b : ℝ) ^ 2 = -1 := by exact_mod_cast h
          rw [h', abs_neg, abs_one]
      have hη_eq : |η| = ε⁻¹ := eq_inv_of_mul_eq_one_left habs_prod
      rw [hη_eq, Real.log_inv, abs_neg, abs_of_pos hlogε_pos]
  have : NumberField.IsTotallyReal K := Qsqrtd.isTotallyReal d hd
  have hnc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    Qsqrtd.nrComplexPlaces_eq_zero_of_pos d hd
  have hfr : Module.finrank ℚ K = 2 := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  have hnr : NumberField.InfinitePlace.nrRealPlaces K = 2 := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hcard : Fintype.card (NumberField.InfinitePlace K) = 2 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hnr, hnc]
  have hrank : NumberField.Units.rank K = 1 := by
    unfold NumberField.Units.rank; omega
  let w' : NumberField.InfinitePlace K := Classical.arbitrary _
  have hcard_ne : Fintype.card {w : NumberField.InfinitePlace K // w ≠ w'} =
      NumberField.Units.rank K := by
    have h1 : Fintype.card {w : NumberField.InfinitePlace K // w = w'} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hcard, hrank, h1]
  let eqv : {w : NumberField.InfinitePlace K // w ≠ w'} ≃ Fin (NumberField.Units.rank K) :=
    Fintype.equivFinOfCardEq hcard_ne
  let fam : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ := fun _ => u
  have hreg_fam : NumberField.Units.regOfFamily fam = Real.log ε := by
    rw [NumberField.Units.regOfFamily_eq_det fam w' eqv]
    have hcard1 : Fintype.card {w : NumberField.InfinitePlace K // w ≠ w'} = 1 :=
      hcard_ne.trans hrank
    letI : Unique {w : NumberField.InfinitePlace K // w ≠ w'} :=
      (Fintype.card_eq_one_iff_nonempty_unique.mp hcard1).some
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply, fam]
    have hw_real : (default : {w : NumberField.InfinitePlace K // w ≠ w'}).val.IsReal :=
      NumberField.IsTotallyReal.isReal _
    have hmult : ((default : {w : NumberField.InfinitePlace K // w ≠ w'}).val.mult : ℝ) = 1 := by
      simp [NumberField.InfinitePlace.mult, hw_real]
    rw [hmult, one_mul]
    exact hplace_log _
  have hdiv := NumberField.Units.regOfFamily_div_regulator fam
  have hreg_pos : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
  have hidx_pos : 0 < (Subgroup.closure (Set.range fam) ⊔ NumberField.Units.torsion K).index := by
    by_contra h0
    have h0' : (Subgroup.closure (Set.range fam) ⊔ NumberField.Units.torsion K).index = 0 := by omega
    rw [h0', Nat.cast_zero, div_eq_zero_iff] at hdiv
    rcases hdiv with h | h <;> linarith
  have hge1 : (1 : ℝ) ≤ NumberField.Units.regOfFamily fam / NumberField.Units.regulator K := by
    rw [hdiv]
    exact_mod_cast hidx_pos
  rw [one_le_div hreg_pos] at hge1
  linarith

private lemma residue_le_of_bounds {n : ℕ} (hn : 0 < n)
    [Fact (Squarefree (2 * (n : ℤ)))] [Fact ((2 * (n : ℤ)) ≠ 1)]
    (hclass : NumberField.classNumber (Qsqrtd ((2 * (n : ℤ) : ℤ) : ℚ)) ≤ 2)
    (hreg : NumberField.Units.regulator (Qsqrtd ((2 * (n : ℤ) : ℤ) : ℚ)) ≤
      Real.log (8 * (n : ℝ))) :
    NumberField.dedekindZeta_residue (Qsqrtd ((2 * (n : ℤ) : ℤ) : ℚ)) ≤
      4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
  set d : ℤ := 2 * (n : ℤ)
  let K := Qsqrtd (d : ℚ)
  have hd : 0 < d := by dsimp [d]; omega
  have hd4 : d % 4 ≠ 1 := by dsimp [d]; omega
  have hnc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    Qsqrtd.nrComplexPlaces_eq_zero_of_pos d hd
  have hfr : Module.finrank ℚ K = 2 := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  have hnr : NumberField.InfinitePlace.nrRealPlaces K = 2 := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hdiscr : NumberField.discr K = 8 * (n : ℤ) := by
    rw [QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d hd4]
    dsimp [d]; ring
  have htor : 2 ≤ NumberField.Units.torsionOrder K := by
    have hpos := NumberField.Units.torsionOrder_pos K
    obtain ⟨k, hk⟩ := NumberField.Units.even_torsionOrder K
    omega
  have htor_r : (2 : ℝ) ≤ (NumberField.Units.torsionOrder K : ℝ) := by exact_mod_cast htor
  have hclass_r : (NumberField.classNumber K : ℝ) ≤ 2 := by exact_mod_cast hclass
  have h8n_pos : (0 : ℝ) < 8 * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (8 * (n : ℝ)) := Real.sqrt_pos.mpr h8n_pos
  have hreg_pos : 0 ≤ NumberField.Units.regulator K := (NumberField.Units.regulator_pos K).le
  have hclass_nn : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
  rw [NumberField.dedekindZeta_residue_def, hnr, hnc, hdiscr]
  have habs : |((8 * (n : ℤ) : ℤ) : ℝ)| = 8 * (n : ℝ) := by
    push_cast
    exact abs_of_pos h8n_pos
  rw [habs]
  simp only [pow_zero, mul_one]
  have hnum : (2 : ℝ) ^ 2 * NumberField.Units.regulator K * (NumberField.classNumber K : ℝ) ≤
      8 * Real.log (8 * (n : ℝ)) := by
    have h1 : NumberField.Units.regulator K * (NumberField.classNumber K : ℝ) ≤
        Real.log (8 * (n : ℝ)) * 2 :=
      mul_le_mul hreg hclass_r hclass_nn (by linarith)
    linarith
  have hden : 2 * Real.sqrt (8 * (n : ℝ)) ≤
      (NumberField.Units.torsionOrder K : ℝ) * Real.sqrt (8 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right htor_r hsqrt_pos.le
  calc (2 : ℝ) ^ 2 * NumberField.Units.regulator K * (NumberField.classNumber K : ℝ) /
        ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt (8 * (n : ℝ)))
      ≤ 8 * Real.log (8 * (n : ℝ)) / (2 * Real.sqrt (8 * (n : ℝ))) := by
        exact div_le_div₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 8 * (n : ℝ) by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)]) hnum (by positivity) hden
    _ = 4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by ring

end Erdos1140R2H1

theorem OMA.solution : OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2.H1 := by
  intro n hbig hprop
  have hn_pos : 0 < n := hprop.1
  have hn_prime : n.Prime := by
    have h0 := hprop.2 0 (by simpa using hn_pos)
    simpa using h0
  have hn_odd : n % 2 = 1 := by
    rcases hn_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  set d : ℤ := 2 * (n : ℤ)
  have hsf : Squarefree (2 * n) :=
    (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).mpr
      ⟨Nat.prime_two.squarefree, hn_prime.squarefree⟩
  letI : Fact (Squarefree d) := ⟨by dsimp [d]; exact_mod_cast (Int.squarefree_natCast.mpr hsf)⟩
  letI : Fact (d ≠ 1) := ⟨by dsimp [d]; omega⟩
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hd4 : d % 4 ≠ 1 := by dsimp [d]; omega
  refine ⟨Qsqrtd (d : ℚ), inferInstance, inferInstance,
    Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ),
    Qsqrtd.nrComplexPlaces_eq_zero_of_pos d hd_pos,
    by rw [QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d hd4]; dsimp [d]; ring,
    ?_⟩
  apply Erdos1140R2H1.residue_le_of_bounds hn_pos
  · by_cases hmod : n % 4 = 3
    · have hone : ∀ x : ℕ, n ≠ 2 * x ^ 2 + 1 := by
        intro x hx
        have hp := hprop.2 x (by omega)
        rw [show n - 2 * x ^ 2 = 1 by omega] at hp
        exact Nat.not_prime_one hp
      obtain ⟨y, hy⟩ := Erdos1140R2H1.shapeThree hmod hprop hone
      have hc := Erdos1140R2H1.classNumber_eq_one_of_shapeThree hn_prime hmod hy
        (fun p hp hp2 hle a => Erdos1140R2H1.no_root hmod hprop hp hp2 hle a)
      omega
    · obtain ⟨t, ht_prime, ht_odd, hshape⟩ :=
        Erdos1140R2H1.shapeOne n (by omega) hn_prime hmod hprop
      have hc := Erdos1140R2H1.classNumber_eq_two_of_shapeOne hn_prime ht_prime ht_odd hshape
        (fun q hq hq2 hqt => Erdos1140R2H1.inert_of_prop_one hprop hshape q hq hq2 hqt)
      omega
  · by_cases hmod : n % 4 = 3
    · have hone : ∀ x : ℕ, n ≠ 2 * x ^ 2 + 1 := by
        intro x hx
        have hp := hprop.2 x (by omega)
        rw [show n - 2 * x ^ 2 = 1 by omega] at hp
        exact Nat.not_prime_one hp
      obtain ⟨y, hy⟩ := Erdos1140R2H1.shapeThree hmod hprop hone
      have hy_pos : 0 < y := by
        by_contra h0
        have hy0 : y = 0 := by omega
        rw [hy0] at hy; omega
      have hpell : (2 * (n : ℤ) + 1) ^ 2 - d * (4 * (y : ℤ)) ^ 2 = 1 := by
        have hy' : 2 * (n : ℤ) + 2 = (4 * (y : ℤ)) ^ 2 := by exact_mod_cast hy
        dsimp [d]; nlinarith
      have hreg := Erdos1140R2H1.regulator_le_log_of_pell_unit d hd_pos hd4
        (2 * (n : ℤ) + 1) (4 * (y : ℤ)) (by omega) (by omega) (Or.inl hpell)
      refine hreg.trans (Real.log_le_log ?_ ?_)
      · positivity
      · have hprod_sq : ((4 * (y : ℝ)) * Real.sqrt (d : ℝ)) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hd_pos.le)]
          have hy' : (4 * (y : ℝ)) ^ 2 = 2 * (n : ℝ) + 2 := by exact_mod_cast hy.symm
          have hd' : (d : ℝ) = 2 * (n : ℝ) := by exact_mod_cast (rfl : d = 2 * (n : ℤ))
          rw [hy', hd']; nlinarith
        have hprod_le : (4 * (y : ℝ)) * Real.sqrt (d : ℝ) ≤ 2 * (n : ℝ) + 1 := by
          nlinarith [Real.sqrt_nonneg (d : ℝ), show (0 : ℝ) ≤ (y : ℝ) by positivity,
            show (0 : ℝ) ≤ (n : ℝ) by positivity]
        have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        push_cast
        linarith
    · obtain ⟨t, ht_prime, ht_odd, hshape⟩ :=
        Erdos1140R2H1.shapeOne n (by omega) hn_prime hmod hprop
      have ht_pos : 0 < t := ht_prime.pos
      have hpell : (t : ℤ) ^ 2 - d * 1 ^ 2 = -1 := by
        have hs' : 2 * (n : ℤ) = (t : ℤ) ^ 2 + 1 := by exact_mod_cast hshape
        dsimp [d]; linarith
      have hreg := Erdos1140R2H1.regulator_le_log_of_pell_unit d hd_pos hd4
        (t : ℤ) 1 (by omega) (by omega) (Or.inr hpell)
      refine hreg.trans (Real.log_le_log ?_ ?_)
      · positivity
      · have hd' : (d : ℝ) = 2 * (n : ℝ) := by exact_mod_cast (rfl : d = 2 * (n : ℤ))
        have hs' : (t : ℝ) ^ 2 + 1 = 2 * (n : ℝ) := by exact_mod_cast hshape.symm
        have ht_le : (t : ℝ) ≤ 2 * (n : ℝ) := by
          nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht_pos]
        have hsq_le : Real.sqrt (d : ℝ) ≤ 2 * (n : ℝ) := by
          rw [Real.sqrt_le_left (by positivity), hd']
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          nlinarith
        push_cast
        linarith
