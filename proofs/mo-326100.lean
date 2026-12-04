import OMAStatements.S_mo_326100
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-326100`: `Spec ℂ → Spec ℝ` has no nonempty subscheme with connected geometric fiber

Take `A = ℝ` and `B = ℂ`. Then `A` is a Noetherian integral domain, and `B` is a finite flat
`A`-algebra. For every field `K` over `ℝ`, every element of `ℂ ⊗[ℝ] K` has a unique decomposition
`1 ⊗ₜ a + I ⊗ₜ b` with `a, b ∈ K`, so `ℂ ⊗[ℝ] K` is nontrivial and reduced (since `(a² - b², 2ab) = 0`
in a characteristic-zero field forces `a = b = 0`).

Because `ℂ` is a field, its only proper ideal is `I = ⊥`. Over the algebraically closed field
`K = ℂ`, the ring `R = (ℂ ⧸ ⊥) ⊗[ℝ] ℂ` contains the nontrivial idempotent
`e = mk (1 / 2) ⊗ₜ 1 + mk (I / 2) ⊗ₜ (-I)` satisfying `e * (1 - e) = 0`, while the two algebra
homomorphisms `z ⊗ w ↦ z * w` and `z ⊗ w ↦ conj z * w` show that `basicOpen e` and
`basicOpen (1 - e)` are disjoint nonempty open sets covering `PrimeSpectrum R`, contradicting
connectedness.
-/

namespace OMA.S_mo_326100.ProofAux

open scoped TensorProduct

private noncomputable def toPair (K : Type) [Field K] [Algebra ℝ K] :
    (ℂ ⊗[ℝ] K) →ₗ[ℝ] K × K :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℝ (fun (z : ℂ) (k : K) => (algebraMap ℝ K z.re * k, algebraMap ℝ K z.im * k))
      (fun z₁ z₂ k => by
        apply Prod.ext <;>
          simp only [Complex.add_re, Complex.add_im, map_add, add_mul, Prod.fst_add, Prod.snd_add])
      (fun r z k => by
        apply Prod.ext
        · simp [Algebra.smul_def, mul_assoc]
        · simp [Algebra.smul_def, mul_assoc])
      (fun z k₁ k₂ => by
        apply Prod.ext <;> simp only [mul_add, Prod.fst_add, Prod.snd_add])
      (fun r z k => by
        apply Prod.ext <;>
          simp [Algebra.smul_def, mul_left_comm])

private lemma toPair_tmul (K : Type) [Field K] [Algebra ℝ K] (z : ℂ) (k : K) :
    toPair K (z ⊗ₜ[ℝ] k) = (algebraMap ℝ K z.re * k, algebraMap ℝ K z.im * k) := by
  simp [toPair]

private lemma toPair_one_I (K : Type) [Field K] [Algebra ℝ K] (a b : K) :
    toPair K ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) = (a, b) := by
  rw [map_add, toPair_tmul, toPair_tmul]
  apply Prod.ext <;>
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      map_one, map_zero, one_mul, zero_mul, Prod.fst_add, Prod.snd_add, add_zero, zero_add]

private lemma decomp_tmul (K : Type) [Field K] [Algebra ℝ K] (x : ℂ ⊗[ℝ] K) :
    x = (1 : ℂ) ⊗ₜ[ℝ] (toPair K x).1 + Complex.I ⊗ₜ[ℝ] (toPair K x).2 := by
  induction x using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, Prod.fst_zero, Prod.snd_zero, TensorProduct.tmul_zero, add_zero]
  | tmul z k =>
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz]
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, toPair_tmul]
      simp only [Algebra.smul_def]
  | add x y ihx ihy =>
      rw [map_add, Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
      conv_lhs => rw [ihx, ihy]
      abel

private lemma fiber_nontrivial_and_reduced (K : Type) [Field K] [Algebra ℝ K] :
    Nontrivial (ℂ ⊗[ℝ] K) ∧ IsReduced (ℂ ⊗[ℝ] K) := by
  constructor
  · refine ⟨⟨(1 : ℂ) ⊗ₜ[ℝ] (1 : K), 0, fun h => ?_⟩⟩
    have h1 := congrArg (fun x => (toPair K x).1) h
    rw [toPair_tmul, map_zero, Prod.fst_zero] at h1
    simp only [Complex.one_re, map_one, mul_one] at h1
    exact one_ne_zero h1
  · rw [isReduced_iff_pow_one_lt 2 one_lt_two]
    intro x hx2
    set a : K := (toPair K x).1
    set b : K := (toPair K x).2
    have hx : x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := decomp_tmul K x
    have hsq : x ^ 2 = (1 : ℂ) ⊗ₜ[ℝ] (a ^ 2 - b ^ 2) + Complex.I ⊗ₜ[ℝ] (2 * a * b) := by
      rw [sq, hx, add_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Complex.I_mul_I]
      rw [show (-1 : ℂ) ⊗ₜ[ℝ] (b * b) = -((1 : ℂ) ⊗ₜ[ℝ] (b * b)) by rw [TensorProduct.neg_tmul]]
      rw [sub_eq_add_neg, TensorProduct.tmul_add, TensorProduct.tmul_neg, sq, sq,
        show (2 : K) * a * b = a * b + b * a by ring, TensorProduct.tmul_add]
      abel
    have hpair := congrArg (toPair K) hx2
    rw [hsq, toPair_one_I, map_zero] at hpair
    have hre : a ^ 2 - b ^ 2 = 0 := congrArg Prod.fst hpair
    have him : 2 * a * b = 0 := congrArg Prod.snd hpair
    have h2ne : (2 : K) ≠ 0 := by
      intro h2
      have hinv := congrArg (algebraMap ℝ K) (by norm_num : (2 : ℝ) * (2 : ℝ)⁻¹ = 1)
      rw [map_mul, map_ofNat, map_one, h2, zero_mul] at hinv
      exact zero_ne_one hinv
    have hab : a * b = 0 := by
      rw [mul_assoc] at him
      exact (mul_eq_zero.mp him).resolve_left h2ne
    have hab0 : a = 0 ∧ b = 0 := by
      rcases mul_eq_zero.mp hab with ha | hb
      · refine ⟨ha, ?_⟩
        rw [ha, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hre
        exact eq_zero_of_pow_eq_zero hre
      · refine ⟨?_, hb⟩
        rw [hb, zero_pow two_ne_zero, sub_zero] at hre
        exact eq_zero_of_pow_eq_zero hre
    rw [hx, hab0.1, hab0.2, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

lemma main_disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro hmain
  have : Module.Flat ℝ ℂ := Module.Flat.of_free
  obtain ⟨I, hI_ne, _, hconn⟩ := hmain ℝ ℂ fiber_nontrivial_and_reduced
  have hI_bot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI_ne
  subst hI_bot
  have hspec : IsConnected (Set.univ : Set (PrimeSpectrum ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] ℂ))) :=
    hconn ℂ
  let R := (ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] ℂ
  let q : (ℂ ⧸ (⊥ : Ideal ℂ)) →ₐ[ℝ] ℂ := (AlgEquiv.quotientBot ℝ ℂ).toAlgHom
  let φ₁ : R →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift q (AlgHom.id ℝ ℂ) (fun _ _ => mul_comm _ _)
  let φ₂ : R →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (Complex.conjAe.toAlgHom.comp q) (AlgHom.id ℝ ℂ)
      (fun _ _ => mul_comm _ _)
  let mk : ℂ →+* (ℂ ⧸ (⊥ : Ideal ℂ)) := Ideal.Quotient.mk ⊥
  let e : R := mk (1 / 2) ⊗ₜ[ℝ] (1 : ℂ) + mk (Complex.I / 2) ⊗ₜ[ℝ] (-Complex.I)
  have h1me : 1 - e = mk (1 / 2) ⊗ₜ[ℝ] (1 : ℂ) + mk (Complex.I / 2) ⊗ₜ[ℝ] Complex.I := by
    symm
    apply eq_sub_of_add_eq'
    have hsum : e + (mk (1 / 2) ⊗ₜ[ℝ] (1 : ℂ) + mk (Complex.I / 2) ⊗ₜ[ℝ] Complex.I) =
        (mk (1 / 2) + mk (1 / 2)) ⊗ₜ[ℝ] (1 : ℂ) +
          mk (Complex.I / 2) ⊗ₜ[ℝ] (-Complex.I + Complex.I) := by
      dsimp only [e]
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    rw [hsum, ← map_add, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, map_one,
      neg_add_cancel, TensorProduct.tmul_zero, add_zero, ← Algebra.TensorProduct.one_def]
  have he_prod : e * (1 - e) = 0 := by
    rw [h1me]
    dsimp only [e, R]
    rw [add_mul, mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
    have h1 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
    have h2 : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
      rw [div_mul_div_comm, Complex.I_mul_I]
      norm_num
    have h3 : (1 / 2 : ℂ) * (Complex.I / 2) = Complex.I / 4 := by ring
    have h4 : (Complex.I / 2) * (1 / 2 : ℂ) = Complex.I / 4 := by ring
    have h5 : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
    simp only [h1, h2, h3, h4, h5, one_mul, mul_one, map_neg,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  have hq : ∀ x : ℂ, q (mk x) = x := fun x => AlgEquiv.quotientBot_mk (R := ℝ) (S := ℂ) x
  have hconj : ∀ x : ℂ, Complex.conjAe.toAlgHom x = starRingEnd ℂ x := fun _ => rfl
  have hφ1_e : φ₁ e = 1 := by
    dsimp only [e, φ₁, R]
    rw [map_add]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp only [hq, AlgHom.id_apply, mul_one]
    have hI : Complex.I / 2 * -Complex.I = 1 / 2 := by
      rw [mul_neg, div_mul_eq_mul_div, Complex.I_mul_I]
      ring
    rw [hI]
    norm_num
  have hφ2_1me : φ₂ (1 - e) = 1 := by
    rw [h1me]
    dsimp only [φ₂, R]
    rw [map_add]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp only [AlgHom.comp_apply, hq, hconj, AlgHom.id_apply, mul_one, map_div₀,
      map_one, map_ofNat, Complex.conj_I]
    have hI : -Complex.I / 2 * Complex.I = 1 / 2 := by
      rw [neg_div, neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]
      ring
    rw [hI]
    norm_num
  let P₁ : PrimeSpectrum R := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime φ₁.toRingHom⟩
  let P₂ : PrimeSpectrum R := ⟨RingHom.ker φ₂.toRingHom, RingHom.ker_isPrime φ₂.toRingHom⟩
  have hP₁ : P₁ ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hmem
    change φ₁ e = 0 at hmem
    rw [hφ1_e] at hmem
    exact one_ne_zero hmem
  have hP₂ : P₂ ∈ (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R)) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hmem
    change φ₂ (1 - e) = 0 at hmem
    rw [hφ2_1me] at hmem
    exact one_ne_zero hmem
  have hcov : (Set.univ : Set (PrimeSpectrum R)) ⊆
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) ∪
        (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R)) := by
    intro P _
    by_contra h
    rw [Set.mem_union, not_or] at h
    rcases h with ⟨h1, h2⟩
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not] at h1 h2
    have h1mem : (1 : R) ∈ P.asIdeal := by
      have hsum : e + (1 - e) = 1 := by abel
      rw [← hsum]
      exact P.asIdeal.add_mem h1 h2
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal h1mem isUnit_one)
  obtain ⟨P, _, hPe, hP1me⟩ := hspec.isPreconnected
    (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))
    (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R))
    (PrimeSpectrum.basicOpen e).isOpen
    (PrimeSpectrum.basicOpen (1 - e)).isOpen
    hcov
    ⟨P₁, Set.mem_univ P₁, hP₁⟩
    ⟨P₂, Set.mem_univ P₂, hP₂⟩
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hPe hP1me
  have h0mem : e * (1 - e) ∈ P.asIdeal := he_prod ▸ P.asIdeal.zero_mem
  exact (P.isPrime.mem_or_mem h0mem).elim hPe hP1me

end OMA.S_mo_326100.ProofAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) :=
  OMA.S_mo_326100.ProofAux.main_disproof
