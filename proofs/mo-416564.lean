import OMAStatements.S_mo_416564
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FiniteType

/-!
# Residually trivial K-algebras (MathOverflow 416564)

We prove two characterizations of `Residually K A` for a field `K` and a `K`-algebra `A`:
1. `Residually K A` holds if and only if for every `a : A` and every family `b : K → A`,
   the elements `1 - (a - algebraMap K A c) * b c` generate the unit ideal.
2. When `A` is of finite type over `K`, `Residually K A` holds if and only if either `K` is
   algebraically closed or `A ⧸ nilradical A` is `K`-isomorphic to `Fin n → K` for some `n : ℕ`.

For the forward direction of (2) when `K` is not algebraically closed, we pass to the reduced
Noetherian quotient `B := A ⧸ nilradical A`, show via Noether normalization and going-up that
every prime ideal of `B` is maximal (using an irreducible polynomial over `K` with no root in `K`),
and apply the Chinese Remainder Theorem to the finitely many minimal primes of `B`.
-/

namespace OMA.P_mo_416564

open OMA.S_mo_416564

private lemma residually_iff_span_eq_top (K A : Type*) [Field K] [CommRing A] [Algebra K A] :
    Residually K A ↔ ∀ (a : A) (b : K → A),
      Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) = ⊤ := by
  constructor
  · intro hR a b
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨c, hc⟩ := (hR m hm).2 (Ideal.Quotient.mk m a)
    have hmem : a - algebraMap K A c ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      change Ideal.Quotient.mk m a - algebraMap K (A ⧸ m) c = 0
      rw [hc, sub_self]
    have hgen : 1 - (a - algebraMap K A c) * b c ∈ m :=
      hle (Ideal.subset_span ⟨c, rfl⟩)
    have h1 : (1 : A) ∈ m := by
      have hmul : (a - algebraMap K A c) * b c ∈ m := m.mul_mem_right (b c) hmem
      simpa using m.add_mem hgen hmul
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  · intro h m hm
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    refine ⟨RingHom.injective (algebraMap K (A ⧸ m)), fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hno
    push Not at hno
    have hne : ∀ c : K, Ideal.Quotient.mk m (a - algebraMap K A c) ≠ 0 := by
      intro c hc
      rw [map_sub, sub_eq_zero] at hc
      exact hno c hc.symm
    choose b hb using fun c : K ↦
      Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk m (a - algebraMap K A c))⁻¹)
    have hle : Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) ≤ m := by
      rw [Ideal.span_le]
      rintro _ ⟨c, rfl⟩
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul,
        hb c, mul_inv_cancel₀ (hne c), sub_self]
    rw [h a b, top_le_iff] at hle
    exact hm.ne_top hle

private lemma residually_of_surjective {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (hR : Residually K A) : Residually K B := by
  intro m hm
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  let m' : Ideal A := m.comap f.toRingHom
  have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective f.toRingHom hf
  refine ⟨RingHom.injective (algebraMap K (B ⧸ m)), fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨c, hc⟩ := (hR m' hm').2 (Ideal.Quotient.mk m' a)
  refine ⟨c, ?_⟩
  have hmem : a - algebraMap K A c ∈ m' := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change Ideal.Quotient.mk m' a - algebraMap K (A ⧸ m') c = 0
    rw [hc, sub_self]
  have hmem' : f a - algebraMap K B c ∈ m := by
    have : f (a - algebraMap K A c) ∈ m := hmem
    simpa [map_sub, AlgHom.commutes] using this
  rw [← sub_eq_zero]
  have h0 : Ideal.Quotient.mk m (f a - algebraMap K B c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem'
  rw [map_sub] at h0
  change algebraMap K (B ⧸ m) c - Ideal.Quotient.mk m (f a) = 0
  rw [← neg_eq_zero, neg_sub]
  exact h0

private lemma residually_of_isAlgClosed {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsAlgClosed K] : Residually K A := by
  intro m hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have : Algebra.IsIntegral K (A ⧸ m) := Algebra.IsIntegral.of_finite K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private lemma residually_of_quotient_nilradical_equiv {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {n : ℕ} (e : (A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) : Residually K A := by
  intro m hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  refine ⟨RingHom.injective (algebraMap K (A ⧸ m)), fun x ↦ ?_⟩
  have hnil : nilradical A ≤ m := nilradical_le_prime m
  let q : (A ⧸ nilradical A) →ₐ[K] (A ⧸ m) :=
    Ideal.Quotient.liftₐ (nilradical A) (Ideal.Quotient.mkₐ K m) (fun a ha ↦ by
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hnil ha)
  let ψ : (Fin n → K) →ₐ[K] (A ⧸ m) := q.comp e.symm.toAlgHom
  have hψ_surj : Function.Surjective ψ := by
    have hq_surj : Function.Surjective q := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (nilradical A) a, rfl⟩
    exact hq_surj.comp e.symm.surjective
  have hsum : ∑ i : Fin n, ψ (Pi.single i (1 : K)) = 1 := by
    rw [← map_sum]
    have h1 : (∑ i : Fin n, Pi.single i (1 : K)) = (1 : Fin n → K) := by
      ext j
      simp
    rw [h1, map_one]
  have hex : ∃ i : Fin n, ψ (Pi.single i (1 : K)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (1 : A ⧸ m) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun i _ ↦ hall i
    exact one_ne_zero h0
  obtain ⟨i, hi⟩ := hex
  obtain ⟨f, rfl⟩ := hψ_surj x
  refine ⟨f i, ?_⟩
  have hmul : f * Pi.single i (1 : K) = algebraMap K (Fin n → K) (f i) * Pi.single i (1 : K) := by
    ext j
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have hψmul := congr_arg ψ hmul
  simp only [map_mul, AlgHom.commutes] at hψmul
  exact (mul_right_cancel₀ hi hψmul).symm

private lemma isMaximal_of_isPrime_of_residually {K B : Type*} [Field K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hR : Residually K B)
    (g : Polynomial K) (hg_irr : Irreducible g) (hg_no_root : ∀ c : K, g.eval c ≠ 0)
    (p : Ideal B) [hp : p.IsPrime] : p.IsMaximal := by
  let D := B ⧸ p
  have : IsDomain D := Ideal.Quotient.isDomain p
  have : Algebra.FiniteType K D :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective
  have hRD : Residually K D :=
    residually_of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective hR
  obtain ⟨s, f, hf_inj, hf_int⟩ := exists_integral_inj_algHom_of_fg K D
  rcases s with _ | s'
  · have hfieldD : IsField D := by
      let : Algebra (MvPolynomial (Fin 0) K) D := f.toRingHom.toAlgebra
      have : Algebra.IsIntegral (MvPolynomial (Fin 0) K) D := ⟨hf_int⟩
      have hfield0 : IsField (MvPolynomial (Fin 0) K) :=
        (MvPolynomial.isEmptyRingEquiv K (Fin 0)).toMulEquiv.isField (Field.toIsField K)
      exact isField_of_isIntegral_of_isField' hfield0
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient p |>.mpr hfieldD
  · exfalso
    have : Fact (Irreducible g) := ⟨hg_irr⟩
    let i₀ : Fin (s' + 1) := 0
    let ev : MvPolynomial (Fin (s' + 1)) K →ₐ[K] AdjoinRoot g :=
      MvPolynomial.aeval fun j ↦ if j = i₀ then AdjoinRoot.root g else 0
    have hev_surj : Function.Surjective ev := by
      intro z
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
      refine ⟨Polynomial.aeval (MvPolynomial.X i₀) q, ?_⟩
      have hcomp : ev (Polynomial.aeval (MvPolynomial.X i₀) q) =
          Polynomial.aeval (ev (MvPolynomial.X i₀)) q := by
        simpa using (Polynomial.aeval_algHom_apply ev (MvPolynomial.X i₀) q).symm
      rw [hcomp]
      simp [ev, AdjoinRoot.aeval_eq]
    let M₀ : Ideal (MvPolynomial (Fin (s' + 1)) K) := RingHom.ker ev.toRingHom
    have hM₀_max : M₀.IsMaximal := by
      have hbot : (⊥ : Ideal (AdjoinRoot g)).IsMaximal := Ideal.bot_isMaximal
      have hker : M₀ = (⊥ : Ideal (AdjoinRoot g)).comap ev.toRingHom := rfl
      rw [hker]
      exact Ideal.comap_isMaximal_of_surjective ev.toRingHom hev_surj
    let : Algebra (MvPolynomial (Fin (s' + 1)) K) D := f.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin (s' + 1)) K) D := ⟨hf_int⟩
    have hker_le : RingHom.ker (algebraMap (MvPolynomial (Fin (s' + 1)) K) D) ≤ M₀ := by
      have : RingHom.ker f.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hf_inj
      change RingHom.ker f.toRingHom ≤ M₀
      rw [this]
      exact bot_le
    obtain ⟨M, hM_max, hM_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral M₀ hker_le
    have hg_in_M₀ : Polynomial.aeval (MvPolynomial.X i₀) g ∈ M₀ := by
      change ev (Polynomial.aeval (MvPolynomial.X i₀) g) = 0
      have hcomp : ev (Polynomial.aeval (MvPolynomial.X i₀) g) =
          Polynomial.aeval (ev (MvPolynomial.X i₀)) g := by
        simpa using (Polynomial.aeval_algHom_apply ev (MvPolynomial.X i₀) g).symm
      rw [hcomp]
      simp [ev, AdjoinRoot.aeval_eq]
    have hg_in_M : Polynomial.aeval (f (MvPolynomial.X i₀)) g ∈ M := by
      have hmem : Polynomial.aeval (MvPolynomial.X i₀) g ∈
          M.comap (algebraMap (MvPolynomial (Fin (s' + 1)) K) D) :=
        hM_comap.symm ▸ hg_in_M₀
      have happly : f (Polynomial.aeval (MvPolynomial.X i₀) g) ∈ M := hmem
      have hcomp : f (Polynomial.aeval (MvPolynomial.X i₀) g) =
          Polynomial.aeval (f (MvPolynomial.X i₀)) g := by
        simpa using (Polynomial.aeval_algHom_apply f (MvPolynomial.X i₀) g).symm
      rwa [hcomp] at happly
    let : Field (D ⧸ M) := Ideal.Quotient.field M
    obtain ⟨c, hc⟩ := (hRD M hM_max).2 (Ideal.Quotient.mk M (f (MvPolynomial.X i₀)))
    have hroot_quot : Polynomial.aeval (algebraMap K (D ⧸ M) c) g = 0 := by
      rw [hc]
      have hcomp : (Ideal.Quotient.mkₐ K M) (Polynomial.aeval (f (MvPolynomial.X i₀)) g) =
          Polynomial.aeval ((Ideal.Quotient.mkₐ K M) (f (MvPolynomial.X i₀))) g := by
        simpa using (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K M)
          (f (MvPolynomial.X i₀)) g).symm
      change Polynomial.aeval ((Ideal.Quotient.mkₐ K M) (f (MvPolynomial.X i₀))) g = 0
      rw [← hcomp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg_in_M
    have heval : algebraMap K (D ⧸ M) (g.eval c) = 0 := by
      rwa [Polynomial.aeval_algebraMap_apply] at hroot_quot
    have hzero : g.eval c = 0 :=
      (RingHom.injective (algebraMap K (D ⧸ M))) (by simpa using heval)
    exact hg_no_root c hzero

private lemma equiv_pi_of_residually_of_not_isAlgClosed {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (hR : Residually K A) (hNotAC : ¬ IsAlgClosed K) :
    ∃ n : ℕ, Nonempty ((A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) := by
  have hex_g : ∃ g : Polynomial K, Irreducible g ∧ ∀ c : K, g.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hNotAC
    exact IsAlgClosed.of_exists_root K fun p _ hirr ↦ hall p hirr
  obtain ⟨g, hg_irr, hg_no_root⟩ := hex_g
  let B := A ⧸ nilradical A
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (nilradical A))
      Ideal.Quotient.mk_surjective
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hRB : Residually K B :=
    residually_of_surjective (Ideal.Quotient.mkₐ K (nilradical A))
      Ideal.Quotient.mk_surjective hR
  have hB_reduced : IsReduced B := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, hk⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    obtain ⟨m, hm⟩ := hk
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨k * m, by rw [pow_mul]; exact hm⟩
  have hall_max : ∀ p : Ideal B, p.IsPrime → p.IsMaximal := fun p hp ↦
    @isMaximal_of_isPrime_of_residually K B _ _ _ _ hRB g hg_irr hg_no_root p hp
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  let : Fintype (minimalPrimes B) := hfin.fintype
  let n : ℕ := Fintype.card (minimalPrimes B)
  let eIdx : Fin n ≃ minimalPrimes B := (Fintype.equivFin (minimalPrimes B)).symm
  let m : Fin n → Ideal B := fun i ↦ (eIdx i).1
  have hm_max : ∀ i : Fin n, (m i).IsMaximal := fun i ↦
    hall_max (m i) (eIdx i).2.1.1
  have hm_coprime : Pairwise fun i j ↦ IsCoprime (m i) (m j) := by
    intro i j hij
    have hne : m i ≠ m j := fun h ↦ hij (eIdx.injective (Subtype.ext h))
    exact Ideal.isCoprime_iff_sup_eq.mpr ((hm_max i).coprime_of_ne (hm_max j) hne)
  have hinf_bot : (⨅ i : Fin n, m i) = ⊥ := by
    have hmin_eq : minimalPrimes B = {p : Ideal B | p.IsPrime} := by
      ext p
      constructor
      · intro hp
        exact hp.1.1
      · intro hp
        refine ⟨⟨hp, bot_le⟩, fun q hq hqp ↦ ?_⟩
        have hq_max : q.IsMaximal := hall_max q hq.1
        exact le_of_eq (hq_max.eq_of_le hp.ne_top hqp).symm
    have hinf_sInf : (⨅ i : Fin n, m i) = sInf (minimalPrimes B) := by
      apply le_antisymm
      · refine le_sInf fun p hp ↦ ?_
        have : m (eIdx.symm ⟨p, hp⟩) = p := by simp [m]
        rw [← this]
        exact iInf_le m _
      · exact le_iInf fun i ↦ sInf_le (eIdx i).2
    rw [hinf_sInf, hmin_eq, ← nilradical_eq_sInf B]
    exact nilradical_eq_zero B
  let eCRT : (B ⧸ ⨅ i : Fin n, m i) ≃+* (∀ i : Fin n, B ⧸ m i) :=
    Ideal.quotientInfRingEquivPiQuotient m hm_coprime
  let eBot : B ≃+* (B ⧸ ⨅ i : Fin n, m i) :=
    (RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq hinf_bot).symm
  let eFactor : ∀ i : Fin n, (B ⧸ m i) ≃ₐ[K] K := fun i ↦
    (AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ m i)) (hRB (m i) (hm_max i))).symm
  let eAll : B ≃+* (Fin n → K) :=
    (eBot.trans eCRT).trans (RingEquiv.piCongrRight fun i ↦ (eFactor i).toRingEquiv)
  refine ⟨n, ⟨AlgEquiv.ofRingEquiv (f := eAll) (fun c ↦ ?_)⟩⟩
  ext i
  change eFactor i (Ideal.Quotient.mk (m i) (algebraMap K B c)) = algebraMap K (Fin n → K) c i
  have h1 : Ideal.Quotient.mk (m i) (algebraMap K B c) = Algebra.ofId K (B ⧸ m i) c := rfl
  rw [h1]
  exact (AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ m i)) (hRB (m i) (hm_max i))).symm_apply_apply c

end OMA.P_mo_416564

theorem OMA.solution : type_of% @OMA.S_mo_416564.main := by
  intro K A _ _ _
  refine ⟨OMA.P_mo_416564.residually_iff_span_eq_top K A, fun hft ↦ ?_⟩
  have : Algebra.FiniteType K A := hft
  constructor
  · intro hR
    by_cases hAC : IsAlgClosed K
    · exact Or.inl hAC
    · exact Or.inr (OMA.P_mo_416564.equiv_pi_of_residually_of_not_isAlgClosed hR hAC)
  · rintro (hAC | ⟨n, ⟨e⟩⟩)
    · exact OMA.P_mo_416564.residually_of_isAlgClosed
    · exact OMA.P_mo_416564.residually_of_quotient_nilradical_equiv e
