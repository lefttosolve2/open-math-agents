import OMAStatements.S_arxiv_2302_13175
import Mathlib

namespace OMA.S_arxiv_2302_13175

lemma jac_Z : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
    have := (Ideal.mem_sInf.1 hx) ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at this
    have h1 := Int.natAbs_dvd_natAbs.2 this
    simp only [Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hx0) h1
    omega
  · have hmax : P.IsMaximal := by
      rcases (Submodule.IsPrincipal.principal P) with ⟨a, rfl⟩
      have ha : a ≠ 0 := by
        intro h; apply h0; simp [h]
      exact PrincipalIdealRing.isMaximal_of_irreducible
        ((Ideal.span_singleton_prime ha).1 hP).irreducible
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma j_finite_of (K : Type) [Field K] (s : Finset K) (hs : Submodule.span ℤ (s : Set K) = ⊤)
    (a : ℤ) (ha : a ≠ 0) (hak : (a : K) = 0) : Finite K := by
  classical
  have hpos : 0 < a.natAbs := Int.natAbs_pos.2 ha
  let F : (s → Fin a.natAbs) → K := fun c => ∑ i : s, (((c i : ℕ) : ℤ) • (i : K))
  apply Finite.of_surjective F
  intro x
  have hx : x ∈ Submodule.span ℤ (s : Set K) := by rw [hs]; trivial
  obtain ⟨f, -, rfl⟩ := (Submodule.mem_span_finset).1 hx
  refine ⟨fun i => ⟨((f i) % a).toNat, ?_⟩, ?_⟩
  · have h1 := Int.emod_nonneg (f i) ha
    have h2 := Int.emod_lt (f i) ha
    have h3 : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
    omega
  · simp only [F]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 := Int.emod_nonneg (f i) ha
    rw [Int.toNat_of_nonneg h1]
    have h4 : f i = (f i) % a + a * (f i / a) := by rw [Int.emod_def]; ring
    have h5 : (a * (f i / a)) • (i : K) = 0 := by
      rw [mul_comm, mul_smul, zsmul_eq_mul (i : K) a, hak, zero_mul, smul_zero]
    conv_rhs => rw [h4]
    rw [add_smul, h5, add_zero]

theorem j_main : ∀ (k : ℕ) (J : Ideal (MvPolynomial (Fin k) ℤ)) [J.IsMaximal],
    Finite (MvPolynomial (Fin k) ℤ ⧸ J) := by
  intro k J hJ
  letI : Field (MvPolynomial (Fin k) ℤ ⧸ J) := Ideal.Quotient.field J
  haveI := jac_Z
  have hint := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing J
  set φ := (Ideal.Quotient.mk J).comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ) with hφ
  have hφ' : φ = algebraMap ℤ (MvPolynomial (Fin k) ℤ ⧸ J) := RingHom.ext_int _ _
  have hker : (Ideal.comap φ ⊥).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' φ hint ⊥
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (Ideal.comap φ ⊥)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    have : (⊥ : Ideal ℤ).IsMaximal := by
      have e : Ideal.comap φ ⊥ = ⊥ := by rw [ha]; simp
      rw [← e]; exact hker
    have h2 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; omega
    have := this.eq_of_le h2 bot_le
    have h3 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by rw [this]; exact Submodule.mem_span_singleton_self 2
    simp at h3
  have hak : ((a : ℤ) : MvPolynomial (Fin k) ℤ ⧸ J) = 0 := by
    have hmem : a ∈ Ideal.comap φ ⊥ := by rw [ha]; exact Submodule.mem_span_singleton_self a
    rw [Ideal.mem_comap, Ideal.mem_bot] at hmem
    rw [← hmem, hφ']; simp
  haveI : Algebra.IsIntegral ℤ (MvPolynomial (Fin k) ℤ ⧸ J) := by
    constructor
    intro x
    have := hint x
    rw [hφ'] at this
    exact this
  haveI : Algebra.FiniteType ℤ (MvPolynomial (Fin k) ℤ ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J)
      (Ideal.Quotient.mkₐ_surjective ℤ J)
  haveI : Module.Finite ℤ (MvPolynomial (Fin k) ℤ ⧸ J) := Algebra.IsIntegral.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := MvPolynomial (Fin k) ℤ ⧸ J)
  exact j_finite_of _ s hs a ha0 hak

end OMA.S_arxiv_2302_13175

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  exact OMA.S_arxiv_2302_13175.j_main
