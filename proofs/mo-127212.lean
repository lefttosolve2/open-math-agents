import OMAStatements.S_mo_127212
import Mathlib

/-!
# Proof for MathOverflow 127212

Source: https://mathoverflow.net/questions/127212

We prove both parts of `OMA.S_mo_127212.main`:
1. Every prime ideal `P` of `ℤ[X, Y]` contracts to a prime ideal `P ∩ ℤ` of `ℤ`, which is either
   `(0)` or `(p)` for a rational prime `p`. In the `(0)` case, clearing denominators gives a prime
   ideal `J` of `ℚ[X, Y]` with `J.comap toGeneric = P`; in the `(p)` case, `ker (toFiber p) ≤ P`
   so `P.map (toFiber p)` is a prime ideal of `(ZMod p)[X, Y]` contracting to `P`.
2. When `ZXY ⧸ I` is finite over `ℤ` and `I ≤ P` with `P` maximal, `ZXY ⧸ P` is a field finite
   (hence integral) over `ℤ`; since `ℤ` is not a field, `ℤ → ZXY ⧸ P` cannot be injective, so `P`
   lies over `(p)` for some prime `p`, and `P.map (toFiber p)` is maximal containing `I.map (toFiber p)`.
   Conversely, pulling back a maximal ideal along the surjective map `toFiber p` yields a maximal
   ideal containing `I`.
-/

namespace OMA.P_mo_127212

open MvPolynomial OMA.S_mo_127212

private lemma exists_clear_denom (r : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℤ) (g : ZXY), d ≠ 0 ∧ r = MvPolynomial.C (d : ℚ)⁻¹ * toGeneric g := by
  induction r using MvPolynomial.induction_on with
  | C q =>
      refine ⟨(q.den : ℤ), MvPolynomial.C q.num, Int.natCast_ne_zero.mpr q.den_nz, ?_⟩
      have hq : q = ((q.den : ℚ)⁻¹ * (q.num : ℚ)) := by
        nth_rw 1 [← Rat.num_div_den q]
        rw [div_eq_inv_mul, mul_comm]
      have hmap : toGeneric (MvPolynomial.C q.num) = MvPolynomial.C (q.num : ℚ) := by
        simp [toGeneric]
      conv_lhs => rw [hq, map_mul]
      rw [← hmap]
      simp
  | add x y hx hy =>
      rcases hx with ⟨d₁, g₁, hd1, rfl⟩
      rcases hy with ⟨d₂, g₂, hd2, rfl⟩
      refine ⟨d₁ * d₂, MvPolynomial.C d₂ * g₁ + MvPolynomial.C d₁ * g₂, mul_ne_zero hd1 hd2, ?_⟩
      have hd1q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd1
      have hd2q : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd2
      have hmap_int : ∀ z : ℤ, toGeneric (MvPolynomial.C z) = MvPolynomial.C (z : ℚ) := fun z => by
        simp [toGeneric]
      rw [map_add, map_mul, map_mul, hmap_int d₂, hmap_int d₁]
      simp only [mul_add, ← mul_assoc, ← map_mul]
      push_cast
      congr 1 <;> congr 1 <;> congr 1 <;> field_simp [hd1q, hd2q]
  | mul_X x i hx =>
      rcases hx with ⟨d, g, hd, rfl⟩
      refine ⟨d, g * MvPolynomial.X i, hd, ?_⟩
      simp [toGeneric, mul_assoc]

private lemma toGeneric_injective : Function.Injective toGeneric := by
  apply MvPolynomial.map_injective
  exact Int.cast_injective

private lemma toFiber_surjective (p : ℕ) : Function.Surjective (toFiber p) := by
  apply MvPolynomial.map_surjective
  exact ZMod.intCast_surjective

private lemma exists_generic_prime (P : Ideal ZXY) [hP : P.IsPrime]
    (h0 : P.comap (algebraMap ℤ ZXY) = ⊥) :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P := by
  have hC_not_mem : ∀ d : ℤ, d ≠ 0 → MvPolynomial.C d ∉ P := by
    intro d hd hmem
    have hcom : d ∈ P.comap (algebraMap ℤ ZXY) := by simpa using hmem
    rw [h0, Ideal.mem_bot] at hcom
    exact hd hcom
  let carrier : Set (MvPolynomial (Fin 2) ℚ) :=
    {x | ∃ (d : ℤ) (f : ZXY), d ≠ 0 ∧ f ∈ P ∧ x = MvPolynomial.C (d : ℚ)⁻¹ * toGeneric f}
  let J : Ideal (MvPolynomial (Fin 2) ℚ) :=
    { carrier := carrier
      zero_mem' := ⟨1, 0, one_ne_zero, P.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨d₁, f₁, hd1, hf1, rfl⟩ ⟨d₂, f₂, hd2, hf2, rfl⟩
        refine ⟨d₁ * d₂, MvPolynomial.C d₂ * f₁ + MvPolynomial.C d₁ * f₂, mul_ne_zero hd1 hd2,
          P.add_mem (P.mul_mem_left _ hf1) (P.mul_mem_left _ hf2), ?_⟩
        have hd1q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd1
        have hd2q : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd2
        have hmap_int : ∀ z : ℤ, toGeneric (MvPolynomial.C z) = MvPolynomial.C (z : ℚ) := fun z => by
          simp [toGeneric]
        rw [map_add, map_mul, map_mul, hmap_int d₂, hmap_int d₁]
        simp only [mul_add, ← mul_assoc, ← map_mul]
        push_cast
        congr 1 <;> congr 1 <;> congr 1 <;> field_simp [hd1q, hd2q]
      smul_mem' := by
        rintro r x ⟨d, f, hd, hf, rfl⟩
        obtain ⟨d₀, g, hd0, rfl⟩ := exists_clear_denom r
        refine ⟨d₀ * d, g * f, mul_ne_zero hd0 hd, P.mul_mem_left g hf, ?_⟩
        simp only [smul_eq_mul, map_mul, Int.cast_mul, mul_inv]
        ring }
  have hJ_prime : J.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ J := htop ▸ Submodule.mem_top
      rcases h1 with ⟨d, f, hd, hf, heq⟩
      have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have h_mul : toGeneric (MvPolynomial.C d) = toGeneric f := by
        calc
          toGeneric (MvPolynomial.C d) = MvPolynomial.C (d : ℚ) * 1 := by
              simp [toGeneric]
          _ = MvPolynomial.C (d : ℚ) * (MvPolynomial.C (d : ℚ)⁻¹ * toGeneric f) := by
              rw [← heq]
          _ = toGeneric f := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hdq, map_one, one_mul]
      have hCf : MvPolynomial.C d = f := toGeneric_injective h_mul
      exact hC_not_mem d hd (hCf ▸ hf)
    · intro x y hxy
      obtain ⟨d₁, f₁, hd1, rfl⟩ := exists_clear_denom x
      obtain ⟨d₂, f₂, hd2, rfl⟩ := exists_clear_denom y
      rcases hxy with ⟨d, f, hd, hf, heq⟩
      have hd1q : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd1
      have hd2q : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd2
      have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have h_mul : toGeneric (MvPolynomial.C d * (f₁ * f₂)) =
          toGeneric (MvPolynomial.C (d₁ * d₂) * f) := by
        have hmap_int : ∀ z : ℤ, toGeneric (MvPolynomial.C z) = MvPolynomial.C (z : ℚ) := fun z => by
          simp [toGeneric]
        have h1 : (MvPolynomial.C (d : ℚ) * MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ)) *
            ((MvPolynomial.C (d₁ : ℚ)⁻¹ * toGeneric f₁) *
              (MvPolynomial.C (d₂ : ℚ)⁻¹ * toGeneric f₂)) =
            (MvPolynomial.C (d : ℚ) * MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ)) *
              (MvPolynomial.C (d : ℚ)⁻¹ * toGeneric f) := congrArg _ heq
        have hc1 : (MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ) : MvPolynomial (Fin 2) ℚ) *
            (MvPolynomial.C (d₁ : ℚ)⁻¹ * MvPolynomial.C (d₂ : ℚ)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul]
          have hq1 : ((d₁ * d₂ : ℤ) : ℚ) * ((d₁ : ℚ)⁻¹ * (d₂ : ℚ)⁻¹) = 1 := by
            push_cast
            field_simp [hd1q, hd2q]
          rw [hq1, map_one]
        have hc2 : (MvPolynomial.C (d : ℚ) : MvPolynomial (Fin 2) ℚ) *
            MvPolynomial.C (d : ℚ)⁻¹ = 1 := by
          rw [← map_mul]
          have hq2 : (d : ℚ) * (d : ℚ)⁻¹ = 1 := by field_simp [hdq]
          rw [hq2, map_one]
        rw [map_mul, map_mul, hmap_int d, map_mul, hmap_int (d₁ * d₂)]
        calc
          MvPolynomial.C (d : ℚ) * (toGeneric f₁ * toGeneric f₂)
              = 1 * (MvPolynomial.C (d : ℚ) * (toGeneric f₁ * toGeneric f₂)) := (one_mul _).symm
          _ = (MvPolynomial.C (d : ℚ) * MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ)) *
                  ((MvPolynomial.C (d₁ : ℚ)⁻¹ * toGeneric f₁) *
                    (MvPolynomial.C (d₂ : ℚ)⁻¹ * toGeneric f₂)) := by
                  rw [← hc1]; ring
          _ = (MvPolynomial.C (d : ℚ) * MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ)) *
                (MvPolynomial.C (d : ℚ)⁻¹ * toGeneric f) := h1
          _ = 1 * (MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ) * toGeneric f) := by
              rw [← hc2]; ring
          _ = MvPolynomial.C ((d₁ * d₂ : ℤ) : ℚ) * toGeneric f := one_mul _
      have h_eq : MvPolynomial.C d * (f₁ * f₂) = MvPolynomial.C (d₁ * d₂) * f :=
        toGeneric_injective h_mul
      have hmemP : MvPolynomial.C d * (f₁ * f₂) ∈ P := by
        rw [h_eq]
        exact P.mul_mem_left _ hf
      have hf12 : f₁ * f₂ ∈ P := (hP.mem_or_mem hmemP).resolve_left (hC_not_mem d hd)
      rcases hP.mem_or_mem hf12 with hf1 | hf2
      · left; exact ⟨d₁, f₁, hd1, hf1, rfl⟩
      · right; exact ⟨d₂, f₂, hd2, hf2, rfl⟩
  have hcom : J.comap toGeneric = P := by
    ext f
    constructor
    · intro hf
      change toGeneric f ∈ J at hf
      rcases hf with ⟨d, g, hd, hg, heq⟩
      have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have h_mul : toGeneric (MvPolynomial.C d * f) = toGeneric g := by
        calc
          toGeneric (MvPolynomial.C d * f) = MvPolynomial.C (d : ℚ) * toGeneric f := by
              simp [toGeneric]
          _ = MvPolynomial.C (d : ℚ) * (MvPolynomial.C (d : ℚ)⁻¹ * toGeneric g) := by rw [heq]
          _ = toGeneric g := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hdq, map_one, one_mul]
      have h_eq : MvPolynomial.C d * f = g := toGeneric_injective h_mul
      have hmemP : MvPolynomial.C d * f ∈ P := h_eq ▸ hg
      exact (hP.mem_or_mem hmemP).resolve_left (hC_not_mem d hd)
    · intro hf
      exact ⟨1, f, one_ne_zero, hf, by simp⟩
  exact ⟨J, hJ_prime, hcom⟩

private lemma comap_int_prime_cases (P : Ideal ZXY) [hP : P.IsPrime] :
    P.comap (algebraMap ℤ ZXY) = ⊥ ∨
      ∃ p : ℕ, p.Prime ∧ (p : ZXY) ∈ P := by
  let Q : Ideal ℤ := P.comap (algebraMap ℤ ZXY)
  have hQ_prime : Q.IsPrime := hP.comap _
  let a : ℤ := Submodule.IsPrincipal.generator Q
  have hQ_eq : Q = Ideal.span {a} := (Ideal.span_singleton_generator Q).symm
  by_cases ha : a = 0
  · left
    have hbot : Q = ⊥ := by simpa [ha] using hQ_eq
    exact hbot
  · right
    have hprime_a : Prime a := by
      rw [hQ_eq] at hQ_prime
      exact (Ideal.span_singleton_prime ha).mp hQ_prime
    have hp : a.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hprime_a
    refine ⟨a.natAbs, hp, ?_⟩
    have ha_mem : (a.natAbs : ℤ) ∈ Q := by
      rw [hQ_eq, Ideal.mem_span_singleton]
      exact Int.dvd_natAbs.mpr dvd_rfl
    have hmemP : algebraMap ℤ ZXY (a.natAbs : ℤ) ∈ P := ha_mem
    simpa using hmemP

private lemma ker_toFiber_le (P : Ideal ZXY) (p : ℕ) (hp_mem : (p : ZXY) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  rw [f.as_sum]
  refine P.sum_mem fun m _ => ?_
  have hcoeff : (((MvPolynomial.coeff m f : ℤ) : ZMod p)) = 0 := by
    have h0 : MvPolynomial.coeff m (toFiber p f) = 0 := by rw [hf]; simp
    rw [toFiber, MvPolynomial.coeff_map] at h0
    simpa using h0
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff m) p).mp hcoeff
  have hmon : MvPolynomial.monomial m (f.coeff m) =
      MvPolynomial.C (p : ℤ) * MvPolynomial.monomial m q := by
    rw [hq, MvPolynomial.C_mul_monomial]
  rw [hmon]
  have hCp : MvPolynomial.C (p : ℤ) ∈ P := by simpa using hp_mem
  exact P.mul_mem_right _ hCp

private lemma map_isMaximal_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (P : Ideal R) [hP : P.IsMaximal]
    (hker : RingHom.ker f ≤ P) : (P.map f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  have hcom : (P.map f).comap f = P := by
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  constructor
  · intro h1
    have h1' : (1 : R) ∈ (P.map f).comap f := by simpa using h1
    rw [hcom] at h1'
    exact (Ideal.isMaximal_iff.mp hP).1 h1'
  · intro K x hle hx_not hxK
    obtain ⟨r, rfl⟩ := hf x
    have hr_not : r ∉ P := fun hr => hx_not (Ideal.mem_map_of_mem f hr)
    have hPK : P ≤ K.comap f := Ideal.map_le_iff_le_comap.mp hle
    have hrK : r ∈ K.comap f := hxK
    have h1R : (1 : R) ∈ K.comap f := (Ideal.isMaximal_iff.mp hP).2 (K.comap f) r hPK hr_not hrK
    simpa using h1R

theorem mo_127212_proof : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hP
      rcases comap_int_prime_cases P with h0 | ⟨p, hp, hp_mem⟩
      · left
        exact exists_generic_prime P h0
      · right
        refine ⟨p, hp, P.map (toFiber p), ?_, ?_⟩
        · exact Ideal.map_isPrime_of_surjective (toFiber_surjective p) (ker_toFiber_le P p hp_mem)
        · rw [Ideal.comap_map_of_surjective (toFiber p) (toFiber_surjective p),
            ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (ker_toFiber_le P p hp_mem)]
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
      · exact hJ.comap toGeneric
      · exact hJ.comap (toFiber p)
  · intro I hfin P
    constructor
    · rintro ⟨hIP, hP_max⟩
      have hP_prime : P.IsPrime := hP_max.isPrime
      rcases comap_int_prime_cases P with h0 | ⟨p, hp, hp_mem⟩
      · exfalso
        let φ : (ZXY ⧸ I) →ₗ[ℤ] (ZXY ⧸ P) := (Ideal.Quotient.factorₐ ℤ hIP).toLinearMap
        have hφ_surj : Function.Surjective φ := Ideal.Quotient.factor_surjective hIP
        have hfin_P : Module.Finite ℤ (ZXY ⧸ P) := Module.Finite.of_surjective φ hφ_surj
        have hint_P : Algebra.IsIntegral ℤ (ZXY ⧸ P) := Algebra.IsIntegral.of_finite ℤ (ZXY ⧸ P)
        have hinj : Function.Injective (algebraMap ℤ (ZXY ⧸ P)) := by
          rw [RingHom.injective_iff_ker_eq_bot]
          ext n
          simp only [RingHom.mem_ker, Ideal.mem_bot]
          change Ideal.Quotient.mk P (algebraMap ℤ ZXY n) = 0 ↔ n = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hmem : n ∈ P.comap (algebraMap ℤ ZXY) ↔ algebraMap ℤ ZXY n ∈ P := Iff.rfl
          rw [← hmem, h0, Ideal.mem_bot]
        have hfield_Z : IsField ℤ :=
          isField_of_isIntegral_of_isField hinj (Ideal.Quotient.field P).toIsField
        exact Int.not_isField hfield_Z
      · refine ⟨p, hp, P.map (toFiber p), ?_, Ideal.map_mono hIP, ?_⟩
        · exact map_isMaximal_of_surjective (toFiber p) (toFiber_surjective p) P
            (ker_toFiber_le P p hp_mem)
        · rw [Ideal.comap_map_of_surjective (toFiber p) (toFiber_surjective p),
            ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (ker_toFiber_le P p hp_mem)]
    · rintro ⟨p, _, J, hJ_max, hIJ, rfl⟩
      refine ⟨Ideal.map_le_iff_le_comap.mp hIJ, ?_⟩
      exact Ideal.comap_isMaximal_of_surjective (toFiber p) (toFiber_surjective p)

end OMA.P_mo_127212

open OMA.P_mo_127212

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := mo_127212_proof
