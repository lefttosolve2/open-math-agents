import OMAStatements.S_mo_411951
import Mathlib

/-! Disproof. `A = ℤ + x ℚ[x]` (realised as pairs `(n, f)` with `n = f(0)`) is an integrally
closed domain in which `2 A` is the maximal ideal `2 ℤ + x ℚ[x]`, of height `2`
(chain `0 < x ℚ[x] < 2 A`). With `A₀ = ℤ` and `I₀ = (2)`, every finitely generated
`ℤ`-subalgebra `S` is Noetherian, so `2 S` has height at most `1` by Krull's principal
ideal theorem. -/

namespace OMA.P_mo_411951

noncomputable section

/-- The ring `ℤ + x ℚ[x]`, as pairs `(n, f)` with `f(0) = n`. -/
def A : Subring (ℤ × Polynomial ℚ) where
  carrier := {p | (p.1 : ℚ) = p.2.coeff 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Int.cast_mul,
      Polynomial.mul_coeff_zero] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Polynomial.coeff_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
      Polynomial.coeff_neg] at *
    rw [ha]

abbrev R : Type := ↥A

theorem mem_A (p : ℤ × Polynomial ℚ) : p ∈ A ↔ (p.1 : ℚ) = p.2.coeff 0 := Iff.rfl

/-- The constant term, as an integer. -/
def φ : R →+* ℤ := (RingHom.fst ℤ (Polynomial ℚ)).comp A.subtype

/-- The inclusion into `ℚ[x]`. -/
def ι : R →+* Polynomial ℚ := (RingHom.snd ℤ (Polynomial ℚ)).comp A.subtype

theorem ι_injective : Function.Injective ι := by
  intro p q h
  have h2 : p.1.2 = q.1.2 := h
  have h1 : p.1.1 = q.1.1 := by
    have hp := p.2
    have hq := q.2
    rw [mem_A] at hp hq
    exact_mod_cast (hp.trans (h2 ▸ hq.symm))
  exact Subtype.ext (Prod.ext h1 h2)

instance : IsDomain R := ι_injective.isDomain ι

abbrev K : Type := FractionRing (Polynomial ℚ)

instance algRP : Algebra R (Polynomial ℚ) := ι.toAlgebra

theorem algebraMap_RK (y : R) :
    algebraMap R K y = algebraMap (Polynomial ℚ) K (ι y) :=
  IsScalarTower.algebraMap_apply R (Polynomial ℚ) K y

theorem algebraMap_RK_injective : Function.Injective (algebraMap R K) := by
  intro y z h
  rw [algebraMap_RK, algebraMap_RK] at h
  exact ι_injective (IsFractionRing.injective (Polynomial ℚ) K h)

instance : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
  algebraMap_RK_injective

/-- `x f` lies in `A` for every `f`. -/
def xmul (f : Polynomial ℚ) : R := ⟨(0, Polynomial.X * f), by simp [mem_A]⟩

theorem algebraMap_xmul (f : Polynomial ℚ) :
    algebraMap R K (xmul f) = algebraMap (Polynomial ℚ) K (Polynomial.X * f) :=
  algebraMap_RK _

instance : IsFractionRing R K := by
  refine IsFractionRing.of_field R K (fun z => ?_)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) z
  refine ⟨xmul a, xmul b, ?_⟩
  rw [algebraMap_xmul, algebraMap_xmul, map_mul, map_mul]
  have hX : algebraMap (Polynomial ℚ) K Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) K)).mpr Polynomial.X_ne_zero
  rw [mul_div_mul_left _ _ hX]

instance : IsIntegrallyClosed R := by
  refine (isIntegrallyClosed_iff K).mpr (fun {x} hx => ?_)
  have hx' : IsIntegral (Polynomial ℚ) x := hx.tower_top
  obtain ⟨f, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  have hf : IsIntegral R f :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R (Polynomial ℚ) K)
      (IsFractionRing.injective (Polynomial ℚ) K)).mp hx
  have h0 : IsIntegral ℤ (Polynomial.constantCoeff f) := by
    refine IsIntegral.map_of_comp_eq φ Polynomial.constantCoeff ?_ hf
    ext p
    simp only [RingHom.coe_comp, Function.comp_apply, algebraMap_int_eq, eq_intCast]
    exact p.2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff (K := ℚ).mp h0
  refine ⟨⟨(n, f), ?_⟩, ?_⟩
  · rw [mem_A]
    simpa using hn
  · rw [algebraMap_RK]
    rfl

theorem two_not_unit : ¬ IsUnit (2 : R) := by
  intro h
  have := h.map φ
  rw [map_ofNat] at this
  rcases Int.isUnit_iff.mp this with h | h <;> omega

/-- The kernel of the constant term, `x ℚ[x]`. -/
def Q : Ideal R := RingHom.ker φ

theorem height_ge (P : Ideal R) [P.IsPrime] (h2 : (2 : R) ∈ P) : 2 ≤ P.height := by
  have hQP : Q ≤ P := by
    intro q hq
    have hq0 : q.1.1 = 0 := hq
    let r : R := ⟨(0, Polynomial.C (1 / 2 : ℚ) * q.1.2), by
      rw [mem_A]
      have := q.2
      rw [mem_A, hq0] at this
      simp [Polynomial.mul_coeff_zero, ← this]⟩
    have : q = r * 2 := by
      apply Subtype.ext
      apply Prod.ext
      · show q.1.1 = 0 * 2
        simp [hq0]
      · show q.1.2 = Polynomial.C (1 / 2 : ℚ) * q.1.2 * 2
        rw [mul_comm, ← mul_assoc,
          show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          ← Polynomial.C_mul]
        norm_num
    rw [this]
    exact P.mul_mem_left r h2
  have h2Q : (2 : R) ∉ Q := by
    intro h
    have : φ 2 = 0 := h
    rw [map_ofNat] at this
    omega
  have hQP' : Q < P := lt_of_le_of_ne hQP (fun h => h2Q (h ▸ h2))
  have hQne : Q ≠ ⊥ := by
    intro h
    have hmem : xmul 1 ∈ Q := by
      show φ (xmul 1) = 0
      rfl
    rw [h, Ideal.mem_bot] at hmem
    have := congrArg ι hmem
    simp [ι, xmul] at this
  have : Q.IsPrime := RingHom.ker_isPrime φ
  have hbQ : (⊥ : Ideal R) < Q := bot_lt_iff_ne_bot.mpr hQne
  have hb : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime hbQ
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime hQP'
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal R).height + 1 + 1 := by gcongr; exact zero_le
    _ ≤ Q.height + 1 := by gcongr
    _ ≤ P.height := e2

end

end OMA.P_mo_411951

open OMA.P_mo_411951 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro h
  let I₀ : Ideal (⊥ : Subalgebra ℤ R) := Ideal.span {2}
  have hmap : I₀.map (⊥ : Subalgebra ℤ R).val.toRingHom = Ideal.span {(2 : R)} := by
    simp only [I₀, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨S, hS, hfg, hht⟩ := h R ⊥ Subalgebra.fg_bot I₀ ⟨{2}, by simp [I₀]⟩
    (by rw [hmap, Ne, Ideal.span_singleton_eq_top]; exact two_not_unit)
    (by
      rw [hmap, Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ (fun P hP => ?_)
      have := hP.isPrime
      exact height_ge P (hP.1.2 (Ideal.subset_span rfl)))
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).mp hfg
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hmapS : I₀.map (Subalgebra.inclusion hS).toRingHom = Ideal.span {(2 : S)} := by
    simp only [I₀, Ideal.map_span, Set.image_singleton]
    rfl
  rw [hmapS] at hht
  have hnu : ¬ IsUnit (2 : S) := by
    intro hu
    have := hu.map S.val
    rw [map_ofNat] at this
    exact two_not_unit this
  have := Ideal.height_span_singleton_le_one hnu
  have := hht.trans this
  norm_num at this
