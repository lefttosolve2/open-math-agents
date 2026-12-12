import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Artin approximation for algebraic power series over a field of characteristic 0
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.ArtinApprox)
-- Credit: @Oceanswave

/-!
# Artin Approximation for Algebraic Power Series

This file proves `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1.H1`:
over a field `k` of characteristic `0`, any formal power series solution
`y : Fin n → MvPowerSeries (Fin d) k` to a finite system of polynomial equations over
`MvPolynomial (Fin d) k` can be approximated modulo `maximalIdeal ^ c` by an algebraic power
series solution `a : Fin n → MvPowerSeries (Fin d) k`.
-/

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section BaseHelpers

instance instIsDomainMvPowerSeries (k : Type*) [Field k] (d : ℕ) :
    IsDomain (MvPowerSeries (Fin d) k) :=
  NoZeroDivisors.to_isDomain _

lemma powerSeries_ker_constantCoeff (R : Type*) [CommRing R] :
    RingHom.ker (PowerSeries.constantCoeff (R := R)) =
      Ideal.span {(PowerSeries.X : PowerSeries R)} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [Ideal.mem_span_singleton]
    have h := PowerSeries.eq_X_mul_shift_add_const f
    rw [hf, map_zero, add_zero] at h
    exact ⟨_, h⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp

theorem mvPowerSeries_mem_maximalIdeal_iff_constantCoeff {R σ : Type*}
    [CommRing R] [IsLocalRing R] {φ : MvPowerSeries σ R} :
    φ ∈ maximalIdeal (MvPowerSeries σ R) ↔
      MvPowerSeries.constantCoeff φ ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    ← mem_nonunits_iff, ← mem_maximalIdeal]

theorem mvPowerSeries_X_mem_maximalIdeal (k : Type*) [Field k] {σ : Type*} (i : σ) :
    (MvPowerSeries.X i : MvPowerSeries σ k) ∈ maximalIdeal (MvPowerSeries σ k) := by
  rw [mvPowerSeries_mem_maximalIdeal_iff_constantCoeff]
  simp

theorem mvPowerSeries_ker_constantCoeff_fin_eq_span_range_X (n : ℕ) (R : Type*) [CommRing R] :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := R)) =
      Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) := by
  induction n generalizing R with
  | zero =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    rw [RingHom.mem_ker] at hφ
    have h0 : φ = 0 := (MvPowerSeries.isEmptyEquiv (Fin 0) R).injective (by simpa using hφ)
    exact h0 ▸ zero_mem _
  | succ n ih =>
    refine le_antisymm (fun φ hφ ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [RingHom.mem_ker] at hφ
      let e := MvPowerSeries.finSuccEquiv R n
      let f : PowerSeries (MvPowerSeries (Fin n) R) := e φ
      let f0 : MvPowerSeries (Fin n) R := PowerSeries.constantCoeff f
      have hf_ker : f - PowerSeries.C f0 ∈ RingHom.ker PowerSeries.constantCoeff := by
        rw [RingHom.mem_ker, map_sub, PowerSeries.constantCoeff_C, sub_self]
      rw [powerSeries_ker_constantCoeff, Ideal.mem_span_singleton] at hf_ker
      obtain ⟨g, hg⟩ := hf_ker
      have hf0_eq : f0 = PowerSeries.coeff 0 (e φ) :=
        congrFun PowerSeries.coeff_zero_eq_constantCoeff.symm (e φ)
      have hf0_const : MvPowerSeries.constantCoeff f0 = 0 := by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hf0_eq,
          MvPowerSeries.coeff_coeff_finSuccEquiv, Finsupp.cons_zero_zero,
          MvPowerSeries.coeff_zero_eq_constantCoeff, hφ]
      have hf0_mem : f0 ∈ Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n))) :=
        ih R ▸ RingHom.mem_ker.mpr hf0_const
      have hφ_decomp : φ = MvPowerSeries.X 0 * e.symm g + e.symm (PowerSeries.C f0) := by
        apply e.injective
        rw [map_add, map_mul, MvPowerSeries.finSuccEquiv_X_zero, e.apply_symm_apply,
          e.apply_symm_apply]
        exact eq_add_of_sub_eq hg
      rw [hφ_decomp]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)) ?_
      have hC_mem : e.symm (PowerSeries.C f0) ∈
          (Ideal.span (Set.range (MvPowerSeries.X (R := R) (σ := Fin n)))).map
            (e.symm.toRingHom.comp PowerSeries.C) :=
        Ideal.mem_map_of_mem _ hf0_mem
      rw [Ideal.map_span] at hC_mem
      refine Ideal.span_mono ?_ hC_mem
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j.succ, ?_⟩
      apply e.injective
      simp [e]
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]

theorem mvPowerSeries_maximalIdeal_eq_span_range_X (k : Type*) [Field k] (d : ℕ) :
    maximalIdeal (MvPowerSeries (Fin d) k) =
      Ideal.span (Set.range (MvPowerSeries.X (R := k) (σ := Fin d))) := by
  rw [← mvPowerSeries_ker_constantCoeff_fin_eq_span_range_X]
  ext φ
  rw [mvPowerSeries_mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot,
    RingHom.mem_ker]

noncomputable def varsIdeal (σ R : Type*) [Semiring R] : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))

theorem varsIdeal_def (σ R : Type*) [Semiring R] :
    varsIdeal σ R = Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) :=
  rfl

private lemma finite_of_degree_eq {σ : Type*} [Finite σ] (n : ℕ) :
    {d : σ →₀ ℕ | d.degree = n}.Finite := by
  have : Fintype σ := Fintype.ofFinite σ
  let f : (σ → Fin (n + 1)) → (σ →₀ ℕ) :=
    fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i).1)
  refine (Set.finite_range f).subset fun d hd ↦ ?_
  have hd' : d.degree = n := hd
  have hle : ∀ i : σ, d i < n + 1 := fun i ↦ by
    have h1 : d i ≤ d.degree := by
      rw [Finsupp.degree]
      by_cases hi : i ∈ d.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    omega
  refine ⟨fun i ↦ ⟨d i, hle i⟩, ?_⟩
  ext i
  simp [f]

private lemma exists_le_degree_eq {σ : Type*} (d : σ →₀ ℕ) (n : ℕ) (h : n ≤ d.degree) :
    ∃ e : σ →₀ ℕ, e ≤ d ∧ e.degree = n := by
  classical
  induction n generalizing d with
  | zero => exact ⟨0, bot_le, by simp⟩
  | succ n ih =>
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let d' : σ →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d' + Finsupp.single i 1 = d := by
      ext j
      simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · omega
    have hdeg' : n ≤ d'.degree := by
      have h1 : d'.degree + (Finsupp.single i 1).degree = d.degree := by
        rw [← map_add, hd_eq]
      rw [Finsupp.degree_single] at h1
      omega
    obtain ⟨e', he'_le, he'_deg⟩ := ih d' hdeg'
    refine ⟨e' + Finsupp.single i 1, ?_, ?_⟩
    · rw [← hd_eq]
      exact add_le_add he'_le le_rfl
    · rw [map_add, he'_deg, Finsupp.degree_single]

private lemma monomial_one_mem_varsIdeal_pow {σ R : Type*} [CommSemiring R] (e : σ →₀ ℕ) :
    MvPowerSeries.monomial e (1 : R) ∈ varsIdeal σ R ^ e.degree := by
  have hmem : MvPolynomial.monomial e (1 : R) ∈
      MvPolynomial.idealOfVars σ R ^ e.degree :=
    (MvPolynomial.mem_pow_idealOfVars_iff e.degree _).mpr fun x hx ↦ by
      classical
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
      split_ifs at hx with hxe
      · subst hxe; exact le_rfl
      · exact absurd rfl hx
  have hmap :=
    Ideal.mem_map_of_mem (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R)) hmem
  rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp] at hmap
  simpa [varsIdeal_def, Function.comp_def] using hmap

theorem sub_truncTotal_mem_varsIdeal_pow {σ R : Type*} [CommRing R] [Finite σ]
    (f : MvPowerSeries σ R) (n : ℕ) :
    f - (f.truncTotal n : MvPowerSeries σ R) ∈ varsIdeal σ R ^ n := by
  classical
  let S := (finite_of_degree_eq (σ := σ) n).toFinset
  have hexists : ∀ d : σ →₀ ℕ, n ≤ d.degree → ∃ e ∈ S, e ≤ d := fun d hd ↦ by
    obtain ⟨e, hed, hdeg⟩ := exists_le_degree_eq d n hd
    exact ⟨e, (finite_of_degree_eq n).mem_toFinset.mpr hdeg, hed⟩
  let pick : {d : σ →₀ ℕ // n ≤ d.degree} → S := fun d ↦
    ⟨Classical.choose (hexists d.1 d.2), (Classical.choose_spec (hexists d.1 d.2)).1⟩
  have hpick_le : ∀ d : {d : σ →₀ ℕ // n ≤ d.degree}, (pick d : σ →₀ ℕ) ≤ d.1 :=
    fun d ↦ (Classical.choose_spec (hexists d.1 d.2)).2
  let q : S → MvPowerSeries σ R := fun e u ↦
    if hnd : n ≤ (e.1 + u).degree then
      if pick ⟨e.1 + u, hnd⟩ = e then MvPowerSeries.coeff (e.1 + u) f else 0
    else 0
  have hsum : f - (f.truncTotal n : MvPowerSeries σ R) =
      ∑ e ∈ S.attach, MvPowerSeries.monomial e.1 (1 : R) * q e := by
    ext d
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite, map_sum]
    by_cases hd : d.degree < n
    · rw [if_pos hd, sub_self, eq_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have he_deg : e.1.degree = n := (finite_of_degree_eq n).mem_toFinset.mp e.2
      rw [MvPowerSeries.coeff_monomial_mul]
      split_ifs with hed
      · exfalso
        have := Finsupp.degree_mono hed
        omega
      · rfl
    · have hnd : n ≤ d.degree := not_lt.mp hd
      rw [if_neg hd, sub_zero, eq_comm]
      rw [Finset.sum_eq_single (pick ⟨d, hnd⟩)]
      · let e₀ := pick ⟨d, hnd⟩
        have hle : (e₀ : σ →₀ ℕ) ≤ d := hpick_le ⟨d, hnd⟩
        rw [MvPowerSeries.coeff_monomial_mul, if_pos hle, one_mul]
        change (if h : n ≤ ((e₀ : σ →₀ ℕ) + (d - (e₀ : σ →₀ ℕ))).degree then
            if pick ⟨_, h⟩ = e₀ then MvPowerSeries.coeff _ f else 0 else 0) =
          MvPowerSeries.coeff d f
        have hadd : (e₀ : σ →₀ ℕ) + (d - (e₀ : σ →₀ ℕ)) = d :=
          add_tsub_cancel_of_le hle
        simp [e₀, hadd, hnd]
      · intro e _ hne
        rw [MvPowerSeries.coeff_monomial_mul]
        split_ifs with hed
        · rw [one_mul]
          change (if h : n ≤ (e.1 + (d - e.1)).degree then
              if pick ⟨e.1 + (d - e.1), h⟩ = e then
                MvPowerSeries.coeff (e.1 + (d - e.1)) f else 0 else 0) = 0
          have hadd : e.1 + (d - e.1) = d := add_tsub_cancel_of_le hed
          simp [hadd, hnd, hne.symm]
        · rfl
      · intro hmem
        exact absurd (Finset.mem_attach S _) hmem
  rw [hsum]
  refine Submodule.sum_mem _ fun e _ ↦ Ideal.mul_mem_right _ _ ?_
  have he_deg : e.1.degree = n := (finite_of_degree_eq n).mem_toFinset.mp e.2
  exact he_deg ▸ monomial_one_mem_varsIdeal_pow e.1

noncomputable def jacobiMatrixAt {R σ ι : Type*} [CommRing R]
    (f : σ → MvPolynomial ι R) (a : ι → R) : Matrix σ ι R :=
  Matrix.of fun i j ↦ MvPolynomial.eval a (MvPolynomial.pderiv j (f i))

@[simp]
theorem jacobiMatrixAt_apply {R σ ι : Type*} [CommRing R]
    (f : σ → MvPolynomial ι R) (a : ι → R) (i : σ) (j : ι) :
    jacobiMatrixAt f a i j = MvPolynomial.eval a (MvPolynomial.pderiv j (f i)) := rfl

end BaseHelpers

end BigCohenMacaulay

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial

section Defs

private noncomputable def polyFracToPSFrac (k : Type*) [Field k] (d : ℕ) :
    FractionRing (MvPolynomial (Fin d) k) →+* FractionRing (MvPowerSeries (Fin d) k) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPowerSeries (Fin d) k)
      (FractionRing (MvPowerSeries (Fin d) k))).comp MvPolynomial.coeToMvPowerSeries.ringHom)
    ((IsFractionRing.injective (MvPowerSeries (Fin d) k) _).comp
      (MvPolynomial.coe_injective (R := k) (σ := Fin d)))

private lemma polyFracToPSFrac_comp (k : Type*) [Field k] (d : ℕ) :
    (polyFracToPSFrac k d).comp (algebraMap (MvPolynomial (Fin d) k) _) =
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k))).comp
        MvPolynomial.coeToMvPowerSeries.ringHom :=
  RingHom.ext fun a ↦ by
  change polyFracToPSFrac k d (algebraMap (MvPolynomial (Fin d) k) _ a) =
    algebraMap (MvPowerSeries (Fin d) k) _ ((a : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k)
  rw [polyFracToPSFrac, IsFractionRing.lift_algebraMap]
  rfl

private lemma isIntegral_frac_of_isAlgebraic {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : IsAlgebraic (MvPolynomial (Fin d) k) f) :
    let alg : Algebra (FractionRing (MvPolynomial (Fin d) k))
      (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
    @IsIntegral (FractionRing (MvPolynomial (Fin d) k)) (FractionRing (MvPowerSeries (Fin d) k))
      _ _ alg
      (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) := by
  intro alg
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨P, hP0, hPf⟩ := hf
  have hlK : algebraMap A K P.leadingCoeff ≠ 0 := by
    intro h0
    apply Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact IsFractionRing.injective A K (h0.trans (map_zero _).symm)
  let c : K := (algebraMap A K P.leadingCoeff)⁻¹
  let Q : K[X] := Polynomial.C c * P.map (algebraMap A K)
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : Q.natDegree = (P.map (algebraMap A K)).natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlK)
    rw [hdeg, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)]
    change c * algebraMap A K (P.coeff P.natDegree) = 1
    exact inv_mul_cancel₀ hlK
  refine ⟨Q, hQ_monic, ?_⟩
  change Polynomial.eval₂ (polyFracToPSFrac k d) (algebraMap B L f) Q = 0
  have hcomm : (polyFracToPSFrac k d).comp (algebraMap A K) =
      (algebraMap B L).comp (algebraMap A B) := polyFracToPSFrac_comp k d
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hcomm,
    ← Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f]
  have hpf0 : Polynomial.eval₂ (algebraMap A B) f P = 0 := hPf
  rw [hpf0, map_zero, mul_zero]

private lemma isAlgebraic_of_isIntegral_frac {k : Type*} [Field k] {d : ℕ}
    {f : MvPowerSeries (Fin d) k}
    (hf : ∃ Q : (FractionRing (MvPolynomial (Fin d) k))[X], Q.Monic ∧
      Polynomial.eval₂ (polyFracToPSFrac k d)
        (algebraMap (MvPowerSeries (Fin d) k) (FractionRing (MvPowerSeries (Fin d) k)) f) Q = 0) :
    IsAlgebraic (MvPolynomial (Fin d) k) f := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨Q, hQ_monic, hQ_eval⟩ := hf
  have hsurj : ∀ i : Q.support, ∃ (num : A) (den : A⁰),
      Q.coeff i.1 = algebraMap A K num * (algebraMap A K den)⁻¹ := fun i ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj A⁰ (Q.coeff i.1)
    have hdne : algebraMap A K (den : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    exact ⟨num, den, by rw [← div_eq_mul_inv, (eq_div_iff hdne).mpr hnd]⟩
  choose num den hnd using hsurj
  let D_sub : A⁰ := ∏ i : Q.support, den i
  let P : A[X] := ∑ i : Q.support,
    Polynomial.monomial i.1 (num i * (∏ j ∈ Finset.univ.erase i, (den j : A)))
  have hPQ : algebraMap A K (D_sub : A) • Q = P.map (algebraMap A K) := by
    ext n
    rw [← Polynomial.C_mul', Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hn : n ∈ Q.support
    · let i₀ : Q.support := ⟨n, hn⟩
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod,
          i₀]
        dsimp only [D_sub]
        rw [show (D_sub : A) = ∏ j : Q.support, (den j : A) from
            map_prod (Submonoid.subtype A⁰) den Finset.univ, map_prod,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ algebraMap A K (den j : A))
          (Finset.mem_univ ⟨n, hn⟩), hnd ⟨n, hn⟩]
        have hdne : algebraMap A K (den ⟨n, hn⟩ : A) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den ⟨n, hn⟩).2
        field_simp [hdne]
      · intro j _ hji
        rw [Polynomial.coeff_monomial, ite_eq_right_iff]
        exact fun h ↦ False.elim (hji (Subtype.ext h))
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
      intro j _
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hn (h ▸ j.2))
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, smul_eq_zero] at hPQ
    have hd_ne : algebraMap A K (D_sub : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D_sub.2
    exact hQ_monic.ne_zero (hPQ.resolve_left hd_ne)
  refine ⟨P, hP0, ?_⟩
  apply IsFractionRing.injective B L
  rw [map_zero, Polynomial.aeval_def]
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
      (polyFracToPSFrac k d).comp (algebraMap A K) := (polyFracToPSFrac_comp k d).symm
  rw [Polynomial.hom_eval₂ P (algebraMap A B) (algebraMap B L) f, hcomm,
    ← Polynomial.eval₂_map, ← hPQ, Polynomial.eval₂_smul, hQ_eval, mul_zero]

theorem algPowSer_mul_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f * g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hmul := (isIntegral_frac_of_isAlgebraic hf).mul (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_mul] at hmul
  exact isAlgebraic_of_isIntegral_frac hmul

theorem algPowSer_add_mem {k : Type*} [Field k] {d : ℕ} {f g : MvPowerSeries (Fin d) k}
    (hf : IsAlgebraic (MvPolynomial (Fin d) k) f)
    (hg : IsAlgebraic (MvPolynomial (Fin d) k) g) :
    IsAlgebraic (MvPolynomial (Fin d) k) (f + g) := by
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) k))
    (FractionRing (MvPowerSeries (Fin d) k)) := (polyFracToPSFrac k d).toAlgebra
  have hadd := (isIntegral_frac_of_isAlgebraic hf).add (isIntegral_frac_of_isAlgebraic hg)
  rw [← map_add] at hadd
  exact isAlgebraic_of_isIntegral_frac hadd

/-- The subalgebra of `MvPowerSeries (Fin d) k` consisting of power series algebraic over
`MvPolynomial (Fin d) k`. -/
noncomputable def AlgPowSer (k : Type*) [Field k] (d : ℕ) :
    Subalgebra (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) where
  carrier := {f | IsAlgebraic (MvPolynomial (Fin d) k) f}
  mul_mem' hf hg := algPowSer_mul_mem hf hg
  add_mem' hf hg := algPowSer_add_mem hf hg
  algebraMap_mem' p := isAlgebraic_algebraMap p

noncomputable instance instAlgebraAlgPowSer (k : Type*) [Field k] (d : ℕ) :
    Algebra (MvPolynomial (Fin d) k) (AlgPowSer k d) :=
  Subalgebra.algebra (AlgPowSer k d)

variable {k : Type*} [Field k] {d : ℕ}

theorem mem_algPowSer_iff (f : MvPowerSeries (Fin d) k) :
    f ∈ AlgPowSer k d ↔ IsAlgebraic (MvPolynomial (Fin d) k) f :=
  Iff.rfl

private lemma exists_coeff_zero_ne_zero_of_aeval_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {x : L} (hx0 : x ≠ 0) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval x P = 0 →
      ∃ Q : K[X], Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0
  | 0, P, hdeg, hP0, hPx => by
    refine ⟨P, ?_, hPx⟩
    intro h0
    apply hP0
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h0]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi)]
  | n + 1, P, hdeg, hP0, hPx => by
    by_cases hc0 : P.coeff 0 = 0
    · have hPX : Polynomial.X * P.divX = P := by
        have h := Polynomial.X_mul_divX_add P
        rw [hc0, map_zero, add_zero] at h
        exact h
      have hdiv0 : P.divX ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hPX
        exact hP0 hPX.symm
      have hdeg_div : P.divX.natDegree + 1 = P.natDegree := by
        conv_rhs => rw [← hPX, mul_comm, Polynomial.natDegree_mul_X hdiv0]
      have hax : Polynomial.aeval x P.divX = 0 := by
        have hmul : Polynomial.aeval x (Polynomial.X * P.divX) = 0 := by rw [hPX, hPx]
        rw [map_mul, Polynomial.aeval_X] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left hx0
      exact exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 n P.divX (by omega) hdiv0 hax
    · exact ⟨P, hc0, hPx⟩

private lemma isIntegral_inv_of_isIntegral_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx0 : x ≠ 0) (hx : IsIntegral K x) :
    x⁻¹ ∈ integralClosure K L := by
  have hx_keep : IsIntegral K x := hx
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨Q, hQ0, hQx⟩ :=
    exists_coeff_zero_ne_zero_of_aeval_eq_zero hx0 P.natDegree P le_rfl hP.ne_zero hPx
  let R : K[X] := Q.divX
  have hQR : Polynomial.C (Q.coeff 0) + Polynomial.X * R = Q := by
    rw [add_comm]
    exact Polynomial.X_mul_divX_add Q
  have hRx : algebraMap K L (Q.coeff 0) + x * Polynomial.aeval x R = 0 := by
    have := congrArg (Polynomial.aeval x) hQR
    simp only [hQx, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
    exact this
  have hq0 : algebraMap K L (Q.coeff 0) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective K L).ne hQ0
  have h1 : algebraMap K L (Q.coeff 0) * x⁻¹ + Polynomial.aeval x R = 0 := by
    have hmul := congrArg (fun t ↦ x⁻¹ * t) hRx
    simp only [mul_zero] at hmul
    rw [mul_add, mul_comm (x⁻¹) (algebraMap K L (Q.coeff 0)), ← mul_assoc,
      inv_mul_cancel₀ hx0, one_mul] at hmul
    exact hmul
  have hinv : x⁻¹ = algebraMap K L (-(Q.coeff 0)⁻¹) * Polynomial.aeval x R := by
    rw [map_neg, map_inv₀, neg_mul]
    have h2 : algebraMap K L (Q.coeff 0) * x⁻¹ = -Polynomial.aeval x R :=
      eq_neg_of_add_eq_zero_left h1
    calc x⁻¹ = (algebraMap K L (Q.coeff 0))⁻¹ * (algebraMap K L (Q.coeff 0) * x⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      _ = -((algebraMap K L (Q.coeff 0))⁻¹ * Polynomial.aeval x R) := by
          rw [h2, mul_neg]
  rw [hinv, mem_integralClosure_iff]
  refine IsIntegral.mul isIntegral_algebraMap ?_
  have hx_pow : ∀ m : ℕ, IsIntegral K (x ^ m) := fun m ↦ by
    induction m with
    | zero => simpa using isIntegral_one
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hx_keep
  rw [Polynomial.aeval_eq_sum_range]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact IsIntegral.mul isIntegral_algebraMap (hx_pow i)

theorem mem_algPowSer_of_isAlgebraic_root {b : MvPowerSeries (Fin d) k}
    {P : (AlgPowSer k d)[X]} (hP : P ≠ 0)
    (hb : Polynomial.eval₂ (AlgPowSer k d).val.toRingHom b P = 0) :
    b ∈ AlgPowSer k d := by
  let A := MvPolynomial (Fin d) k
  let B := MvPowerSeries (Fin d) k
  let K := FractionRing A
  let L := FractionRing B
  let _ : Algebra K L := (polyFracToPSFrac k d).toAlgebra
  let I : Subalgebra K L := integralClosure K L
  let toI : AlgPowSer k d →+* I :=
    RingHom.codRestrict ((algebraMap B L).comp (AlgPowSer k d).val.toRingHom) I
      fun x ↦ isIntegral_frac_of_isAlgebraic (show x.1 ∈ AlgPowSer k d from x.2)
  have hinj_toI : Function.Injective toI := fun x y hxy ↦
    Subtype.coe_injective <| IsFractionRing.injective B L (congrArg Subtype.val hxy)
  let PI : I[X] := P.map toI
  have hPI0 : PI ≠ 0 := (Polynomial.map_ne_zero_iff hinj_toI).mpr hP
  have hPI_eval : Polynomial.aeval (algebraMap B L b) PI = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap I L).comp toI = (algebraMap B L).comp (AlgPowSer k d).val.toRingHom :=
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂ P (AlgPowSer k d).val.toRingHom (algebraMap B L) b, hb,
      map_zero]
  have hc0 : (PI.leadingCoeff : L) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective I L).ne (Polynomial.leadingCoeff_ne_zero.mpr hPI0)
  have hcinv : (PI.leadingCoeff : L)⁻¹ ∈ I :=
    isIntegral_inv_of_isIntegral_field hc0 PI.leadingCoeff.2
  let cinv : I := ⟨(PI.leadingCoeff : L)⁻¹, hcinv⟩
  let QI : I[X] := Polynomial.C cinv * PI
  have hQI_monic : QI.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hcinv0 : cinv ≠ 0 := fun h ↦
      inv_ne_zero hc0 (congrArg Subtype.val h)
    rw [Polynomial.natDegree_C_mul hcinv0, Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff]
    apply Subtype.ext
    change (PI.leadingCoeff : L)⁻¹ * (PI.leadingCoeff : L) = 1
    exact inv_mul_cancel₀ hc0
  have hint_I : IsIntegral I (algebraMap B L b) := ⟨QI, hQI_monic, by
    rw [← Polynomial.aeval_def, map_mul, hPI_eval, mul_zero]⟩
  have htrans : IsIntegral K (algebraMap B L b) := by
    have _ : Algebra.IsIntegral K I := ⟨fun x ↦ by
      obtain ⟨Q, hQm, hQe⟩ := x.2
      refine ⟨Q, hQm, ?_⟩
      apply Subtype.ext
      have hhom := Polynomial.hom_eval₂ Q (algebraMap K I) I.val.toRingHom x
      have hcomp : I.val.toRingHom.comp (algebraMap K I) = algebraMap K L := rfl
      rw [hcomp] at hhom
      exact hhom.trans hQe⟩
    exact isIntegral_trans (R := K) (A := I) (algebraMap B L b) hint_I
  exact isAlgebraic_of_isIntegral_frac htrans

theorem inv_mem_algPowSer_unit (u : (MvPowerSeries (Fin d) k)ˣ)
    (hu : (u : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d) :
    ((u⁻¹ : (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d := by
  let P : (AlgPowSer k d)[X] :=
    Polynomial.C ⟨(u : MvPowerSeries (Fin d) k), hu⟩ * Polynomial.X - 1
  refine mem_algPowSer_of_isAlgebraic_root (P := P) ?_ ?_
  · intro hP0
    have h1 := congrArg (fun q : (AlgPowSer k d)[X] ↦ q.coeff 0) hP0
    simp [P] at h1
  · simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Subalgebra.coe_val]
    rw [u.mul_inv, sub_self]

theorem inv_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d)
    (h0 : constantCoeff f ≠ 0) :
    (((isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit⁻¹ :
      (MvPowerSeries (Fin d) k)ˣ) : MvPowerSeries (Fin d) k) ∈ AlgPowSer k d :=
  inv_mem_algPowSer_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).unit hf

end Defs

section LocalAndHenselian

/-- Constant-coefficient ring homomorphism on `AlgPowSer k d`. -/
noncomputable def algConst (k : Type*) [Field k] (d : ℕ) : AlgPowSer k d →+* k :=
  (MvPowerSeries.constantCoeff (σ := Fin d) (R := k)).comp (AlgPowSer k d).val.toRingHom

variable {k : Type*} [Field k] {d : ℕ}

theorem algConst_surjective : Function.Surjective (algConst k d) := fun c ↦
  ⟨⟨MvPowerSeries.C c, by
    rw [mem_algPowSer_iff]
    refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.C c), Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sub_eq_zero]
    change MvPowerSeries.C c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) (MvPolynomial.C c)
    change algebraMap k (MvPowerSeries (Fin d) k) c =
      algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)
        (algebraMap k (MvPolynomial (Fin d) k) c)
    exact IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k) c⟩,
    by simp [algConst]⟩

theorem isUnit_algPowSer_iff (f : AlgPowSer k d) :
    IsUnit f ↔ algConst k d f ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : algConst k d ((u : AlgPowSer k d) * (u⁻¹ : (AlgPowSer k d)ˣ)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    let v : AlgPowSer k d :=
      ⟨(hu.unit⁻¹ : (MvPowerSeries (Fin d) k)ˣ), inv_mem_algPowSer_unit hu.unit f.2⟩
    refine isUnit_iff_exists_inv.mpr ⟨v, Subtype.ext hu.unit.mul_inv⟩

noncomputable instance instIsLocalRingAlgPowSer : IsLocalRing (AlgPowSer k d) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
    rw [isUnit_algPowSer_iff, isUnit_algPowSer_iff, map_sub, map_one]
    by_cases h0 : algConst k d f = 0
    · right; simp [h0]
    · left; exact h0

theorem maximalIdeal_algPowSer_eq :
    maximalIdeal (AlgPowSer k d) = RingHom.ker (algConst k d) := by
  ext f
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_ne_iff, RingHom.mem_ker]

theorem algPowSer_mem_maximalIdeal_iff (f : AlgPowSer k d) :
    f ∈ maximalIdeal (AlgPowSer k d) ↔ constantCoeff (f : MvPowerSeries (Fin d) k) = 0 := by
  rw [maximalIdeal_algPowSer_eq, RingHom.mem_ker]
  rfl

private lemma isHenselian_mvPowerSeries (P : (MvPowerSeries (Fin d) k)[X]) (hP : P.Monic)
    (a₀ : MvPowerSeries (Fin d) k)
    (ha₀ : P.eval a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k))
    (hd : IsUnit (P.derivative.eval a₀)) :
    ∃ a : MvPowerSeries (Fin d) k,
      P.IsRoot a ∧ a - a₀ ∈ maximalIdeal (MvPowerSeries (Fin d) k) := by
  let I := Ideal.span (Set.range (MvPowerSeries.X (R := k) (σ := Fin d)))
  have hI : I = maximalIdeal (MvPowerSeries (Fin d) k) :=
    (mvPowerSeries_maximalIdeal_eq_span_range_X k d).symm
  have _ : IsAdicComplete I (MvPowerSeries (Fin d) k) := inferInstance
  have hhens : HenselianRing (MvPowerSeries (Fin d) k) I := IsAdicComplete.henselianRing _ _
  have ha₀' : P.eval a₀ ∈ I := hI ▸ ha₀
  have hd' : IsUnit (Ideal.Quotient.mk I (P.derivative.eval a₀)) :=
    hd.map (Ideal.Quotient.mk I)
  obtain ⟨a, ha₁, ha₂⟩ := hhens.is_henselian P hP a₀ ha₀' hd'
  exact ⟨a, ha₁, hI ▸ ha₂⟩

noncomputable instance instHenselianLocalRingAlgPowSer :
    HenselianLocalRing (AlgPowSer k d) where
  is_henselian P hP a₀ ha₀ hd := by
    let B := MvPowerSeries (Fin d) k
    let valHom : AlgPowSer k d →+* B := (AlgPowSer k d).val.toRingHom
    let P_B : B[X] := P.map valHom
    have hP_B : P_B.Monic := hP.map valHom
    have hev : P_B.eval (a₀ : B) = valHom (P.eval a₀) := by
      simpa [P_B, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P (RingHom.id _) valHom a₀).symm
    have hdev : P_B.derivative.eval (a₀ : B) = valHom (P.derivative.eval a₀) := by
      simpa [P_B, Polynomial.derivative_map, Polynomial.eval_map, valHom] using
        (Polynomial.hom_eval₂ P.derivative (RingHom.id _) valHom a₀).symm
    have ha₀_B : P_B.eval (a₀ : B) ∈ maximalIdeal B := by
      rw [hev, mvPowerSeries_mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
      exact (algPowSer_mem_maximalIdeal_iff _).mp ha₀
    have hd_B : IsUnit (P_B.derivative.eval (a₀ : B)) := by
      rw [hdev]
      exact hd.map valHom
    obtain ⟨b, hb_root, hb_mem⟩ := isHenselian_mvPowerSeries P_B hP_B (a₀ : B) ha₀_B hd_B
    have hb_alg : b ∈ AlgPowSer k d :=
      mem_algPowSer_of_isAlgebraic_root hP.ne_zero
        (by simpa [P_B, Polynomial.eval_map, valHom] using hb_root)
    refine ⟨⟨b, hb_alg⟩, ?_, ?_⟩
    · apply Subtype.ext
      have hev_b : valHom (P.eval ⟨b, hb_alg⟩) = P_B.eval b := by
        simpa [P_B, Polynomial.eval_map, valHom] using
          Polynomial.hom_eval₂ P (RingHom.id _) valHom ⟨b, hb_alg⟩
      exact hev_b.trans hb_root
    · rw [algPowSer_mem_maximalIdeal_iff]
      simpa using mvPowerSeries_mem_maximalIdeal_iff_constantCoeff.mp hb_mem

end LocalAndHenselian

section ShiftAndEvZero

variable (k : Type*) [Field k] (d : ℕ)

/-- The `i`-th coordinate variable in `AlgPowSer k d`. -/
noncomputable def algX (i : Fin d) : AlgPowSer k d :=
  ⟨X i, by
    rw [← MvPolynomial.coe_X]
    exact (AlgPowSer k d).algebraMap_mem (MvPolynomial.X i)⟩

@[simp]
theorem coe_algX (i : Fin d) : ((algX k d i : AlgPowSer k d) : MvPowerSeries (Fin d) k) = X i :=
  rfl

private lemma mvPowerSeries_X_ne_zero (i : Fin d) : (X i : MvPowerSeries (Fin d) k) ≠ 0 := by
  intro h0
  have h1 := congrArg (coeff (Finsupp.single i 1)) h0
  simp at h1

/-- Inclusion `MvPowerSeries (Fin d) k →+* MvPowerSeries (Fin (d + 1)) k` shifting variables
`X i ↦ X i.succ`. -/
noncomputable def shiftPS : MvPowerSeries (Fin d) k →+* MvPowerSeries (Fin (d + 1)) k :=
  (finSuccEquiv k d).symm.toRingHom.comp PowerSeries.C

@[simp]
theorem shiftPS_X (i : Fin d) : shiftPS k d (X i) = X i.succ := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

@[simp]
theorem shiftPS_C (a : k) : shiftPS k d (C a) = C a := by
  simp [shiftPS, AlgEquiv.symm_apply_eq]

@[simp]
theorem finSuccEquiv_shiftPS (f : MvPowerSeries (Fin d) k) :
    finSuccEquiv k d (shiftPS k d f) = PowerSeries.C f := by
  simp [shiftPS]

private lemma shiftPS_coe_mvPolynomial (p : MvPolynomial (Fin d) k) :
    shiftPS k d (p : MvPowerSeries (Fin d) k) =
      ((MvPolynomial.rename Fin.succ p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coe_C, shiftPS_C]
  | add p q hp hq => simp [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, shiftPS_X]

theorem shiftPS_mem_algPowSer {f : MvPowerSeries (Fin d) k} (hf : f ∈ AlgPowSer k d) :
    shiftPS k d f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  let ren : MvPolynomial (Fin d) k →+* MvPolynomial (Fin (d + 1)) k :=
    (MvPolynomial.rename Fin.succ).toRingHom
  refine ⟨P.map ren, (Polynomial.map_ne_zero_iff
    (MvPolynomial.rename_injective (Fin.succ : Fin d → Fin (d + 1))
      (Fin.succ_injective d))).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp ren) =
      (shiftPS k d).comp (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) := by
    apply RingHom.ext
    intro p
    exact (shiftPS_coe_mvPolynomial k d p).symm
  rw [hcomp, ← Polynomial.hom_eval₂ P _ (shiftPS k d) f]
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)) f
      P = 0 := hPf
  rw [hf0, map_zero]

/-- Shift inclusion `AlgPowSer k d →+* AlgPowSer k (d + 1)` sending `algX i` to `algX i.succ`. -/
noncomputable def algShift : AlgPowSer k d →+* AlgPowSer k (d + 1) :=
  RingHom.codRestrict ((shiftPS k d).comp (AlgPowSer k d).val.toRingHom) (AlgPowSer k (d + 1))
    fun f ↦ shiftPS_mem_algPowSer k d f.2

@[simp]
theorem coe_algShift (f : AlgPowSer k d) :
    ((algShift k d f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shiftPS k d (f : MvPowerSeries (Fin d) k) :=
  rfl

@[simp]
theorem algShift_algX (i : Fin d) : algShift k d (algX k d i) = algX k (d + 1) i.succ :=
  Subtype.ext (shiftPS_X k d i)

/-- Setting `X 0 = 0` on `MvPowerSeries (Fin (d + 1)) k`. -/
noncomputable def evZeroPS : MvPowerSeries (Fin (d + 1)) k →+* MvPowerSeries (Fin d) k :=
  PowerSeries.constantCoeff.comp (finSuccEquiv k d).toRingHom

@[simp]
theorem evZeroPS_X_zero : evZeroPS k d (X 0) = 0 := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_X_succ (i : Fin d) : evZeroPS k d (X i.succ) = X i := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_C (a : k) : evZeroPS k d (C a) = C a := by
  simp [evZeroPS]

@[simp]
theorem evZeroPS_shiftPS (f : MvPowerSeries (Fin d) k) :
    evZeroPS k d (shiftPS k d f) = f := by
  simp [evZeroPS, shiftPS]

private noncomputable def evZeroPoly :
    MvPolynomial (Fin (d + 1)) k →+* MvPolynomial (Fin d) k :=
  (MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin d) k) MvPolynomial.X)).toRingHom

private lemma evZeroPS_coe_mvPolynomial (p : MvPolynomial (Fin (d + 1)) k) :
    evZeroPS k d (p : MvPowerSeries (Fin (d + 1)) k) =
      ((evZeroPoly k d p : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evZeroPoly, MvPolynomial.coe_C, evZeroPS_C]
  | add p q hp hq => simp [evZeroPoly, MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero => simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, evZeroPS_X_zero]
    | succ i =>
      simp [evZeroPoly, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, evZeroPS_X_succ]

private lemma exists_factor_X_zero_of_evZeroPoly_eq_zero {p : MvPolynomial (Fin (d + 1)) k}
    (hp : evZeroPoly k d p = 0) :
    ∃ q : MvPolynomial (Fin (d + 1)) k, p = MvPolynomial.X 0 * q := by
  let φ := MvPolynomial.finSuccEquiv k d
  have hconst : (φ p).coeff 0 = 0 := by
    have hcoeff : ∀ (r : MvPolynomial (Fin (d + 1)) k),
        evZeroPoly k d r = (φ r).coeff 0 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [evZeroPoly, φ, MvPolynomial.finSuccEquiv_X_zero]
        | succ i =>
          rw [map_mul, map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, ← ha]
          simp [evZeroPoly]
    rw [← hcoeff p, hp]
  have hX : Polynomial.X * (φ p).divX = φ p := by
    have h := Polynomial.X_mul_divX_add (φ p)
    rw [hconst, map_zero, add_zero] at h
    exact h
  refine ⟨φ.symm (φ p).divX, ?_⟩
  apply φ.injective
  rw [map_mul, φ.apply_symm_apply]
  have hX0 : φ (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  rw [hX0, hX]

private lemma evZeroPS_mem_algPowSer_aux :
    ∀ n : ℕ, ∀ {f : MvPowerSeries (Fin (d + 1)) k}, ∀ P : (MvPolynomial (Fin (d + 1)) k)[X],
      P ≠ 0 → Polynomial.aeval f P = 0 →
      (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree ≤ n →
      evZeroPS k d f ∈ AlgPowSer k d
  | n, f, P, hP0, hPf, hdeg => by
    by_cases hmap : P.map (evZeroPoly k d) = 0
    · cases n with
      | zero =>
        exfalso
        have hlc0 : evZeroPoly k d P.leadingCoeff = 0 := by
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff P.natDegree) hmap
          simpa [Polynomial.coeff_map] using this
        obtain ⟨q, hq⟩ := exists_factor_X_zero_of_evZeroPoly_eq_zero k d hlc0
        have hq0 : q ≠ 0 := fun h ↦ by
          apply Polynomial.leadingCoeff_ne_zero.mpr hP0
          rw [hq, h, mul_zero]
        let q' := MvPolynomial.finSuccEquiv k d q
        have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hq0
        have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
            q'.natDegree + 1 := by
          rw [hq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
          exact Polynomial.natDegree_mul_X hq'0
        omega
      | succ m =>
        have hfac : ∀ j, ∃ q : MvPolynomial (Fin (d + 1)) k,
            P.coeff j = MvPolynomial.X 0 * q := fun j ↦ by
          apply exists_factor_X_zero_of_evZeroPoly_eq_zero k d
          have := congrArg (fun q : (MvPolynomial (Fin d) k)[X] ↦ q.coeff j) hmap
          simpa [Polynomial.coeff_map] using this
        choose q hq using hfac
        let Q : (MvPolynomial (Fin (d + 1)) k)[X] :=
          ∑ j ∈ P.support, Polynomial.monomial j (q j)
        have hPQ : Polynomial.C (MvPolynomial.X 0) * Q = P := by
          ext j
          rw [Polynomial.coeff_C_mul]
          by_cases hj : j ∈ P.support
          · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
            · simp [hq j]
            · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
            · intro hmem; exact (hmem hj).elim
          · rw [Polynomial.notMem_support_iff.mp hj]
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
            · rw [mul_zero]
            · intro i hi
              simp only [Polynomial.coeff_monomial]
              split_ifs with hij
              · exact (hj (hij ▸ hi)).elim
              · rfl
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [← hPQ, h, mul_zero])
        have hQf : Polynomial.aeval f Q = 0 := by
          have hmul : Polynomial.aeval f (Polynomial.C (MvPolynomial.X 0) * Q) = 0 := by
            rw [hPQ, hPf]
          rw [map_mul, Polynomial.aeval_C] at hmul
          have hX0f : (algebraMap (MvPolynomial (Fin (d + 1)) k)
              (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) ≠ 0 := by
            rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k)
                (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = MvPowerSeries.X 0 from
              MvPolynomial.coe_X 0]
            exact mvPowerSeries_X_ne_zero k (d + 1) 0
          exact (mul_eq_zero.mp hmul).resolve_left hX0f
        have hdeg_Q : (MvPolynomial.finSuccEquiv k d Q.leadingCoeff).natDegree ≤ m := by
          have hPQ_deg : P.natDegree = Q.natDegree := by
            rw [← hPQ, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero 0)]
          have hlc_eq : P.leadingCoeff = MvPolynomial.X 0 * Q.leadingCoeff := by
            rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hPQ_deg, ← hPQ,
              Polynomial.coeff_C_mul]
          have hQl0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
          let q' := MvPolynomial.finSuccEquiv k d Q.leadingCoeff
          have hq'0 : q' ≠ 0 := (MvPolynomial.finSuccEquiv k d).map_ne_zero_iff.mpr hQl0
          have hdeg1 : (MvPolynomial.finSuccEquiv k d P.leadingCoeff).natDegree =
              q'.natDegree + 1 := by
            rw [hlc_eq, map_mul, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
            exact Polynomial.natDegree_mul_X hq'0
          have hq1 : q'.natDegree + 1 ≤ m + 1 := by
            rw [← hdeg1]
            exact hdeg
          exact Nat.le_of_succ_le_succ hq1
        exact evZeroPS_mem_algPowSer_aux m Q hQ0 hQf hdeg_Q
    · refine ⟨P.map (evZeroPoly k d), hmap, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : ((algebraMap (MvPolynomial (Fin d) k) (MvPowerSeries (Fin d) k)).comp
          (evZeroPoly k d)) = (evZeroPS k d).comp
          (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
        apply RingHom.ext
        intro p
        exact (evZeroPS_coe_mvPolynomial k d p).symm
      rw [hcomp, ← Polynomial.hom_eval₂ P _ (evZeroPS k d) f]
      have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
      rw [hf0, map_zero]

theorem evZeroPS_mem_algPowSer {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    evZeroPS k d f ∈ AlgPowSer k d := by
  obtain ⟨P, hP0, hPf⟩ := hf
  exact evZeroPS_mem_algPowSer_aux k d _ P hP0 hPf le_rfl

/-- Evaluation at `X 0 = 0` as a ring homomorphism `AlgPowSer k (d + 1) →+* AlgPowSer k d`. -/
noncomputable def algEvZero : AlgPowSer k (d + 1) →+* AlgPowSer k d :=
  RingHom.codRestrict ((evZeroPS k d).comp (AlgPowSer k (d + 1)).val.toRingHom) (AlgPowSer k d)
    fun f ↦ evZeroPS_mem_algPowSer k d f.2

@[simp]
theorem coe_algEvZero (f : AlgPowSer k (d + 1)) :
    ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
      evZeroPS k d (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

@[simp]
theorem algEvZero_algShift (f : AlgPowSer k d) :
    algEvZero k d (algShift k d f) = f :=
  Subtype.ext (evZeroPS_shiftPS k d (f : MvPowerSeries (Fin d) k))

theorem algEvZero_algX_zero : algEvZero k d (algX k (d + 1) 0) = 0 :=
  Subtype.ext (evZeroPS_X_zero k d)

theorem algEvZero_algX_succ (i : Fin d) :
    algEvZero k d (algX k (d + 1) i.succ) = algX k d i :=
  Subtype.ext (evZeroPS_X_succ k d i)

end ShiftAndEvZero

section Shear

variable (k : Type*) [Field k] (d : ℕ)

/-- Coordinate shear family `X 0 ↦ X 0`, `X i.succ ↦ X i.succ + c i * X 0`. -/
noncomputable def shearFamily (c : Fin d → k) :
    Fin (d + 1) → MvPowerSeries (Fin (d + 1)) k :=
  Fin.cases (X 0) (fun i ↦ X i.succ + C (c i) * X 0)

theorem constantCoeff_shearFamily (c : Fin d → k) (j : Fin (d + 1)) :
    constantCoeff (shearFamily k d c j) = 0 := by
  cases j using Fin.cases <;> simp [shearFamily]

theorem hasSubst_shearFamily (c : Fin d → k) : HasSubst (shearFamily k d c) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_shearFamily k d c)

private lemma subst_shearFamily_comp (c : Fin d → k) :
    (fun s ↦ subst (shearFamily k d c) (shearFamily k d (-c) s)) = X := by
  funext j
  cases j using Fin.cases with
  | zero => simp [shearFamily, subst_X (hasSubst_shearFamily k d c)]
  | succ i =>
    simp only [shearFamily, Fin.cases_succ, Pi.neg_apply]
    rw [subst_add (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_mul (hasSubst_shearFamily k d c), subst_X (hasSubst_shearFamily k d c),
      subst_C]
    simp only [shearFamily, Fin.cases_succ, Fin.cases_zero, map_neg]
    ring

/-- Coordinate shear `k`-algebra automorphism of `MvPowerSeries (Fin (d + 1)) k`. -/
noncomputable def shearPS (c : Fin d → k) :
    MvPowerSeries (Fin (d + 1)) k ≃ₐ[k] MvPowerSeries (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom
    (substAlgHom (hasSubst_shearFamily k d c))
    (substAlgHom (hasSubst_shearFamily k d (-c)))
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d (-c)) (hasSubst_shearFamily k d c),
        subst_shearFamily_comp k d c, subst_self, id_eq])
    (AlgHom.ext fun f ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
      rw [subst_comp_subst_apply (hasSubst_shearFamily k d c) (hasSubst_shearFamily k d (-c))]
      have hcomp := subst_shearFamily_comp k d (-c)
      simp only [neg_neg] at hcomp
      rw [hcomp, subst_self, id_eq])

@[simp]
theorem shearPS_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    shearPS k d c f = subst (shearFamily k d c) f := by
  change (substAlgHom (hasSubst_shearFamily k d c)) f = _
  rw [substAlgHom_apply]

@[simp]
theorem shearPS_symm_apply (c : Fin d → k) (f : MvPowerSeries (Fin (d + 1)) k) :
    (shearPS k d c).symm f = subst (shearFamily k d (-c)) f := by
  change (substAlgHom (hasSubst_shearFamily k d (-c))) f = _
  rw [substAlgHom_apply]

private noncomputable def shearPoly (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

private noncomputable def shearPolyEquiv (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPoly k d c) (shearPoly k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPoly]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPoly,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

theorem shearPS_mem_algPowSer {c : Fin d → k} {f : MvPowerSeries (Fin (d + 1)) k}
    (hf : f ∈ AlgPowSer k (d + 1)) :
    shearPS k d c f ∈ AlgPowSer k (d + 1) := by
  obtain ⟨P, hP0, hPf⟩ := hf
  refine ⟨P.map (shearPolyEquiv k d c).toRingEquiv.toRingHom,
    (Polynomial.map_ne_zero_iff (shearPolyEquiv k d c).injective).mpr hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : ((algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)).comp (shearPolyEquiv k d c).toRingEquiv.toRingHom) =
      (shearPS k d c).toRingEquiv.toRingHom.comp
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k)) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq]
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((shearPolyEquiv k d c) ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a)) =
        (shearPS k d c) ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          ((algebraMap k (MvPolynomial (Fin (d + 1)) k)) a))
      rw [(shearPolyEquiv k d c).commutes a,
        ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (d + 1)) k)
          (MvPowerSeries (Fin (d + 1)) k),
        AlgEquiv.commutes (shearPS k d c) a]
    | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
    | mul_X a j ha =>
      simp only [map_mul]
      rw [ha]
      congr 1
      change (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
          (shearPoly k d c (MvPolynomial.X j)) =
        (shearPS k d c)
          ((algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X j))
      simp only [shearPoly, MvPolynomial.aeval_X, shearPS_apply]
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cases_zero, show (algebraMap (MvPolynomial (Fin (d + 1)) k)
            (MvPowerSeries (Fin (d + 1)) k)) (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0,
          subst_X (hasSubst_shearFamily k d c)]
        rfl
      | succ i =>
        rw [Fin.cases_succ, map_add, map_mul]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X i.succ) = X i.succ from MvPolynomial.coe_X i.succ]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.C (c i)) = C (c i) from MvPolynomial.coe_C (c i)]
        rw [show (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
            (MvPolynomial.X 0) = X 0 from MvPolynomial.coe_X 0]
        rw [subst_X (hasSubst_shearFamily k d c)]
        rfl
  rw [hcomp]
  have hhom := Polynomial.hom_eval₂ P
    (algebraMap (MvPolynomial (Fin (d + 1)) k) (MvPowerSeries (Fin (d + 1)) k))
    (shearPS k d c).toRingEquiv.toRingHom f
  have hf0 : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k)
      (MvPowerSeries (Fin (d + 1)) k)) f P = 0 := hPf
  rw [hf0, map_zero] at hhom
  exact hhom.symm

/-- Coordinate shear `k`-algebra automorphism of `AlgPowSer k (d + 1)`. -/
noncomputable def algShear (c : Fin d → k) :
    AlgPowSer k (d + 1) ≃ₐ[k] AlgPowSer k (d + 1) :=
  AlgEquiv.ofBijective
    { toFun := fun f ↦ ⟨shearPS k d c f.1, shearPS_mem_algPowSer k d f.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext ((shearPS k d c).commutes r) }
    ⟨fun x y hxy ↦ Subtype.ext ((shearPS k d c).injective (congrArg Subtype.val hxy)),
      fun y ↦ ⟨⟨(shearPS k d c).symm y.1, by
        simpa [shearPS_symm_apply] using shearPS_mem_algPowSer k d (c := -c) y.2⟩,
        Subtype.ext ((shearPS k d c).apply_symm_apply y.1)⟩⟩

@[simp]
theorem coe_algShear (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    ((algShear k d c f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      shearPS k d c (f : MvPowerSeries (Fin (d + 1)) k) :=
  rfl

private lemma exists_mvPolynomial_eval_ne_zero [Infinite k] :
    ∀ n : ℕ, ∀ Q : MvPolynomial (Fin n) k, Q ≠ 0 →
      ∃ c : Fin n → k, MvPolynomial.eval c Q ≠ 0
  | 0, Q, hQ => ⟨Fin.elim0, fun h0 ↦ hQ <| by
    have heval : MvPolynomial.eval Fin.elim0 Q = Q.coeff 0 := by
      clear hQ h0
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, ha, hb]; rfl
      | mul_X a j _ => exact Fin.elim0 j
    have hcoeff0 : Q.coeff 0 = 0 := heval.symm.trans h0
    ext α
    have hα : α = 0 := Subsingleton.elim α 0
    simpa [hα] using hcoeff0⟩
  | n + 1, Q, hQ => by
    let P : (MvPolynomial (Fin n) k)[X] := MvPolynomial.finSuccEquiv k n Q
    have hP0 : P ≠ 0 := (MvPolynomial.finSuccEquiv k n).map_ne_zero_iff.mpr hQ
    obtain ⟨c', hc'⟩ := exists_mvPolynomial_eval_ne_zero n P.leadingCoeff
      (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    let P1 : k[X] := P.map (MvPolynomial.eval c' : MvPolynomial (Fin n) k →+* k)
    have hP1 : P1 ≠ 0 := fun h0 ↦ by
      apply hc'
      have := congrArg (fun q : k[X] ↦ q.coeff P.natDegree) h0
      simpa [P1] using this
    classical
    obtain ⟨c0, hc0_notMem⟩ := Infinite.exists_notMem_finset P1.roots.toFinset
    have hc0 : P1.eval c0 ≠ 0 := fun h0 ↦
      hc0_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP1).mpr h0))
    refine ⟨Fin.cons c0 c', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c0 c') Q = P1.eval c0 := by
      clear hQ hP0 hc' hP1 hc0 hc0_notMem
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp [P, P1, MvPolynomial.finSuccEquiv_apply]
      | add a b ha hb => simp [P, P1, map_add, ha, hb]
      | mul_X a j ha =>
        cases j using Fin.cases with
        | zero => simp [P, P1, MvPolynomial.finSuccEquiv_X_zero, ha]
        | succ i => simp [P, P1, MvPolynomial.finSuccEquiv_X_succ, ha]
    rw [hev]
    exact hc0

theorem exists_shear_constantCoeff_finSuccEquiv_ne_zero [Infinite k]
    {f : MvPowerSeries (Fin (d + 1)) k} (hf : f ≠ 0) :
    ∃ (c : Fin d → k) (m : ℕ),
      constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) ≠ 0 := by
  have hcoeff : ∃ α : Fin (d + 1) →₀ ℕ, coeff α f ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (MvPowerSeries.ext h0)
  obtain ⟨α, hα⟩ := hcoeff
  let m : ℕ := α.sum (fun _ n ↦ n)
  let evalX0 : MvPowerSeries (Fin (d + 1)) k →+* PowerSeries k :=
    (PowerSeries.map (constantCoeff (σ := Fin d) (R := k))).comp
      (MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom
  have hevalX0_coeff : ∀ (m' : ℕ) (g : MvPowerSeries (Fin (d + 1)) k),
      PowerSeries.coeff m' (evalX0 g) = coeff (Finsupp.single 0 m') g := by
    intro m' g
    have hcons : Finsupp.cons m' (0 : Fin d →₀ ℕ) = Finsupp.single 0 m' := by
      ext j; cases j using Fin.cases <;> simp
    simp [evalX0, ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons]
  have hevalX0_X0 : evalX0 (X 0) = PowerSeries.X := by
    simp [evalX0]
  have hevalX0_Xs : ∀ i : Fin d, evalX0 (X i.succ) = 0 := by
    intro i; simp [evalX0]
  have hevalX0_C : ∀ r : k, evalX0 (C r) = PowerSeries.C r := by
    intro r; simp [evalX0]
  have hprod : ∀ (c : Fin d → k) (β : Fin (d + 1) →₀ ℕ),
      evalX0 (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
        PowerSeries.C (∏ i : Fin d, (c i) ^ (β i.succ)) *
          PowerSeries.X ^ (∑ s : Fin (d + 1), β s) := by
    intro c β
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      map_prod, Fin.prod_univ_succ]
    simp only [shearFamily, Fin.cases_zero, Fin.cases_succ, map_pow, hevalX0_X0,
      map_add, map_mul, hevalX0_Xs, hevalX0_C, zero_add]
    have hpow : (∏ x : Fin d, (PowerSeries.C (c x) * PowerSeries.X) ^ β x.succ) =
        PowerSeries.C (∏ x : Fin d, (c x) ^ β x.succ) *
          PowerSeries.X ^ (∑ x : Fin d, β x.succ) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hpow, Fin.sum_univ_succ, pow_add]
    ring
  let B_m : Finset (Fin (d + 1) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (d + 1) → Fin (m + 1))).image
      (fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ)))
  let S_m : Finset (Fin (d + 1) →₀ ℕ) := B_m.filter (fun β ↦ ∑ s : Fin (d + 1), β s = m)
  have hmem_Sm : ∀ β : Fin (d + 1) →₀ ℕ,
      β ∈ S_m ↔ ∑ s : Fin (d + 1), β s = m := fun β ↦ by
    simp only [S_m, B_m, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun hsum ↦ ⟨⟨fun i ↦ ⟨β i, Nat.lt_succ_of_le <| by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, ?_⟩,
      hsum⟩⟩
    ext i; rfl
  let Q : MvPolynomial (Fin d) k :=
    ∑ β ∈ S_m, MvPolynomial.C (coeff β f) * ∏ i : Fin d, (MvPolynomial.X i) ^ (β i.succ)
  have hQ_eval : ∀ c : Fin d → k,
      MvPolynomial.eval c Q =
        constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) := by
    intro c
    have hcons : Finsupp.cons m (0 : Fin d →₀ ℕ) = Finsupp.single 0 m := by
      ext j; cases j using Fin.cases <;> simp
    have h1 : constantCoeff (PowerSeries.coeff m (finSuccEquiv k d (shearPS k d c f))) =
        coeff (Finsupp.single 0 m) (subst (shearFamily k d c) f) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv, hcons, shearPS_apply]
    rw [h1, coeff_subst (hasSubst_shearFamily k d c)]
    have hterm : ∀ β : Fin (d + 1) →₀ ℕ,
        coeff β f • coeff (Finsupp.single 0 m) (β.prod fun s n ↦ (shearFamily k d c s) ^ n) =
          if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0 := fun β ↦ by
      rw [← hevalX0_coeff m, hprod c β, smul_eq_mul, PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hmem_Sm β).mpr h1.symm) h2
      · exact absurd ((hmem_Sm β).mp h2).symm h1
      · simp
    simp_rw [hterm]
    rw [finsum_eq_sum_of_support_subset (s := S_m) _ (fun β hβ ↦ by
      by_contra hnot
      have h0 : (if β ∈ S_m then coeff β f * ∏ i : Fin d, (c i) ^ (β i.succ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      exact (Function.mem_support.mp hβ) h0)]
    rw [Finset.sum_congr rfl fun β hβ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
    simp [Q]
  have hQ0 : Q ≠ 0 := by
    intro h0
    let eα : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i.succ)
    have hcoeff_eα : Q.coeff eα = coeff α f := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
      · simp only [MvPolynomial.coeff_C_mul]
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ α i.succ) =
            MvPolynomial.monomial eα (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eα
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        simp [hprodX]
      · intro β hβ hβα
        simp only [MvPolynomial.coeff_C_mul]
        let eβ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ β i.succ)
        have hprodX : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) k) ^ β i.succ) =
            MvPolynomial.monomial eβ (1 : k) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset eβ
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
        rw [hprodX, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hβα
          have hsucc : ∀ i : Fin d, β i.succ = α i.succ := fun i ↦ by
            have := congrArg (fun g : Fin d →₀ ℕ ↦ g i) heq
            simpa [eβ, eα] using this
          have hsumβ := (hmem_Sm β).mp hβ
          have hsumα : ∑ s : Fin (d + 1), α s = m := by
            dsimp [m]
            exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
          rw [Fin.sum_univ_succ] at hsumβ hsumα
          have h0eq : β 0 = α 0 := by
            have hsum_succ : ∑ i : Fin d, β i.succ = ∑ i : Fin d, α i.succ :=
              Finset.sum_congr rfl fun i _ ↦ hsucc i
            omega
          ext j
          cases j using Fin.cases with
          | zero => exact h0eq
          | succ i => exact hsucc i
        · simp
      · intro hnot
        exfalso
        apply hnot
        rw [hmem_Sm]
        dsimp [m]
        exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
    have hzero := congrArg (fun q : MvPolynomial (Fin d) k ↦ q.coeff eα) h0
    simp only [hcoeff_eα] at hzero
    exact hα hzero
  obtain ⟨c, hc⟩ := exists_mvPolynomial_eval_ne_zero k d Q hQ0
  refine ⟨c, m, ?_⟩
  rw [← hQ_eval c]
  exact hc

end Shear

section IdealAndPower

variable (k : Type*) [Field k]

theorem maximalIdeal_algPowSer_eq_span_X :
    ∀ d : ℕ, maximalIdeal (AlgPowSer k d) = Ideal.span (Set.range (algX k d))
  | 0 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i)
    intro f hf
    rw [algPowSer_mem_maximalIdeal_iff] at hf
    have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
      have he : e = 0 := Subsingleton.elim e 0
      simpa [he] using hf
    simp [hf0]
  | d + 1 => by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro f hf
      have hf_mem : f ∈ maximalIdeal (AlgPowSer k (d + 1)) := hf
      have hev_mem : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) := by
        rw [algPowSer_mem_maximalIdeal_iff] at hf_mem ⊢
        have hev_def : ((algEvZero k d f : AlgPowSer k d) : MvPowerSeries (Fin d) k) =
            PowerSeries.constantCoeff (finSuccEquiv k d (f : MvPowerSeries (Fin (d + 1)) k)) :=
          rfl
        rw [hev_def, ← coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
          Finsupp.cons_zero_zero, coeff_zero_eq_constantCoeff_apply]
        exact hf_mem
      have hspan_d := maximalIdeal_algPowSer_eq_span_X d
      have hev_span : algEvZero k d f ∈ Ideal.span (Set.range (algX k d)) := hspan_d ▸ hev_mem
      have hshift_span : algShift k d (algEvZero k d f) ∈
          Ideal.span (Set.range (algX k (d + 1))) := by
        have hle : Ideal.map (algShift k d) (Ideal.span (Set.range (algX k d))) ≤
            Ideal.span (Set.range (algX k (d + 1))) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨i.succ, (algShift_algX k d i).symm⟩
        exact hle (Ideal.mem_map_of_mem _ hev_span)
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      let shiftg := PowerSeries.mk fun p ↦
        PowerSeries.coeff (p + 1) (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have eqg := PowerSeries.eq_X_mul_shift_add_const
        (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k))
      have hconst0 : PowerSeries.constantCoeff
          (finSuccEquiv k d (g : MvPowerSeries (Fin (d + 1)) k)) = 0 := by
        change evZeroPS k d (g : MvPowerSeries (Fin (d + 1)) k) = 0
        simp [g]
      rw [hconst0, map_zero, add_zero] at eqg
      let q_B : MvPowerSeries (Fin (d + 1)) k := (finSuccEquiv k d).symm shiftg
      have hgq : (g : MvPowerSeries (Fin (d + 1)) k) = X 0 * q_B := by
        apply (finSuccEquiv k d).injective
        rw [eqg, map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq_alg : q_B ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq, sub_self])
      have hg_eq : g = algX k (d + 1) 0 * ⟨q_B, hq_alg⟩ := Subtype.ext hgq
      have hg_span : g ∈ Ideal.span (Set.range (algX k (d + 1))) := by
        rw [hg_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_span hg_span
    · rintro _ ⟨i, rfl⟩
      change algX k (d + 1) i ∈ maximalIdeal (AlgPowSer k (d + 1))
      rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_algPowSer_iff, not_not]
      simp [algConst]

private lemma sup_ideal_pow_succ {R : Type*} [CommRing R] (L J : Ideal R) (M : ℕ) :
    (L ⊔ J) ^ (M + 1) = L * (L ⊔ J) ^ M ⊔ J ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    refine le_antisymm ?_ ?_
    · calc (L ⊔ J) ^ (m + 1 + 1) = (L ⊔ J) * (L ⊔ J) ^ (m + 1) := pow_succ' _ _
        _ = (L ⊔ J) * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := by rw [ih]
        _ = L * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) ⊔
              J * (L * (L ⊔ J) ^ m ⊔ J ^ (m + 1)) := Ideal.sup_mul _ _ _
        _ = L * (L ⊔ J) ^ (m + 1) ⊔
              (J * (L * (L ⊔ J) ^ m) ⊔ J * J ^ (m + 1)) := by
            conv_lhs => lhs; rw [← ih]
            conv_lhs => rhs; rw [Ideal.mul_sup]
        _ ≤ L * (L ⊔ J) ^ (m + 1) ⊔ J ^ (m + 1 + 1) := by
            refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) ?_)
            · calc J * (L * (L ⊔ J) ^ m) = L * (J * (L ⊔ J) ^ m) := by ring
                _ ≤ L * ((L ⊔ J) * (L ⊔ J) ^ m) :=
                    Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)
                _ = L * (L ⊔ J) ^ (m + 1) := by rw [← pow_succ']
            · rw [← pow_succ']
              exact le_sup_right
    · refine sup_le ?_ ?_
      · exact (Ideal.mul_mono_left le_sup_left).trans_eq (pow_succ' _ _).symm
      · exact Ideal.pow_right_mono le_sup_right _

theorem mem_maximalIdeal_pow_iff_mvPowerSeries :
    ∀ (d M : ℕ) (f : AlgPowSer k d),
      f ∈ maximalIdeal (AlgPowSer k d) ^ M ↔
        (f : MvPowerSeries (Fin d) k) ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ M
  | d, 0, f => by simp
  | 0, M + 1, f => by
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k 0).val.toRingHom (maximalIdeal (AlgPowSer k 0)) ≤
          maximalIdeal (MvPowerSeries (Fin 0) k) := by
        rw [maximalIdeal_algPowSer_eq_span_X k 0, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, _⟩, _⟩
        exact Fin.elim0 i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      have hf_max : (f : MvPowerSeries (Fin 0) k) ∈ maximalIdeal (MvPowerSeries (Fin 0) k) :=
        Ideal.pow_le_self (Nat.succ_ne_zero M) hf
      rw [mvPowerSeries_mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot, Ideal.mem_bot]
        at hf_max
      have hf0 : f = 0 := Subtype.ext <| MvPowerSeries.ext fun e ↦ by
        have he : e = 0 := Subsingleton.elim e 0
        simpa [he] using hf_max
      simp [hf0]
  | d + 1, M + 1, f => by
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    constructor
    · intro hf
      have hle : Ideal.map (AlgPowSer k (d + 1)).toSubring.subtype
          (maximalIdeal (AlgPowSer k (d + 1))) ≤ maximalIdeal B := by
        rw [maximalIdeal_algPowSer_eq_span_X k (d + 1), Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change (X i : B) ∈ maximalIdeal B
        exact mvPowerSeries_X_mem_maximalIdeal k i
      have hpow := Ideal.pow_right_mono hle (M + 1)
      rw [← Ideal.map_pow] at hpow
      exact hpow (Ideal.mem_map_of_mem _ hf)
    · intro hf
      let L : Ideal B := Ideal.span {(X 0 : B)}
      let J : Ideal B := Ideal.map (shiftPS k d) (maximalIdeal Bd)
      have hmaxB : maximalIdeal B = L ⊔ J := by
        rw [mvPowerSeries_maximalIdeal_eq_span_range_X k (d + 1)]
        refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) ?_)
        · rintro _ ⟨j, rfl⟩
          cases j using Fin.cases with
          | zero => exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          | succ i =>
            rw [← shiftPS_X k d i]
            exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (shiftPS k d)
              (mvPowerSeries_X_mem_maximalIdeal k i))
        · rintro _ rfl
          exact Ideal.subset_span ⟨0, rfl⟩
        · change Ideal.map (shiftPS k d) (maximalIdeal Bd) ≤
            Ideal.span (Set.range (X : Fin (d + 1) → B))
          rw [mvPowerSeries_maximalIdeal_eq_span_range_X k d, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [shiftPS_X]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
      have hpow_B : (f : B) ∈ L * (maximalIdeal B) ^ M ⊔ J ^ (M + 1) := by
        rw [hmaxB, ← sup_ideal_pow_succ L J M, ← hmaxB]
        exact hf
      rw [Submodule.mem_sup] at hpow_B
      obtain ⟨lx, hlx, hj, hhj, hsum⟩ := hpow_B
      have hev_lx : evZeroPS k d lx = 0 := by
        have hle : Ideal.map (evZeroPS k d) L = ⊥ := by
          rw [Ideal.map_span, Ideal.span_eq_bot]
          rintro _ ⟨_, rfl, rfl⟩
          exact evZeroPS_X_zero k d
        have hmul_le : L * (maximalIdeal B) ^ M ≤ L := Ideal.mul_le_left
        have hmem_L : evZeroPS k d lx ∈ Ideal.map (evZeroPS k d) L :=
          Ideal.mem_map_of_mem _ (hmul_le hlx)
        rw [hle, Ideal.mem_bot] at hmem_L
        exact hmem_L
      have hev_hj : evZeroPS k d hj ∈ maximalIdeal Bd ^ (M + 1) := by
        have hle : Ideal.map (evZeroPS k d) J ≤ maximalIdeal Bd := by
          rw [Ideal.map_map]
          have hcomp : (evZeroPS k d).comp (shiftPS k d) = RingHom.id Bd := by
            ext1 x; exact evZeroPS_shiftPS k d x
          simp [hcomp]
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hhj)
      have hev_f : evZeroPS k d (f : B) ∈ maximalIdeal Bd ^ (M + 1) := by
        rw [← hsum, map_add, hev_lx, zero_add]
        exact hev_hj
      have hev_alg : algEvZero k d f ∈ maximalIdeal (AlgPowSer k d) ^ (M + 1) :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries d (M + 1) (algEvZero k d f)).mpr hev_f
      have hshift_alg : algShift k d (algEvZero k d f) ∈
          maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
            maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨i.succ, rfl⟩
        have hpow := Ideal.pow_right_mono hle (M + 1)
        rw [← Ideal.map_pow] at hpow
        exact hpow (Ideal.mem_map_of_mem _ hev_alg)
      have hsub_hj : hj - shiftPS k d (evZeroPS k d hj) ∈ L * (maximalIdeal B) ^ M := by
        rw [← Ideal.map_pow] at hhj
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hhj
        · rintro _ ⟨j, hj_mem, rfl⟩
          rw [evZeroPS_shiftPS, sub_self]
          exact Ideal.zero_mem _
        · rw [map_zero, map_zero, sub_zero]
          exact Ideal.zero_mem _
        · intro a b _ _ ha hb
          rw [map_add, map_add, add_sub_add_comm]
          exact Ideal.add_mem _ ha hb
        · intro b y hy_mem hy
          simp only [smul_eq_mul]
          have hdecomp : b * y - shiftPS k d (evZeroPS k d (b * y)) =
              (b - shiftPS k d (evZeroPS k d b)) * y +
                shiftPS k d (evZeroPS k d b) * (y - shiftPS k d (evZeroPS k d y)) := by
            rw [map_mul, map_mul]; ring
          rw [hdecomp]
          refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hy)
          have hker : evZeroPS k d (b - shiftPS k d (evZeroPS k d b)) = 0 := by simp
          have hconst0 : PowerSeries.constantCoeff
              (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b))) = 0 := hker
          have eqb := PowerSeries.eq_X_mul_shift_add_const
            (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))
          rw [hconst0, map_zero, add_zero] at eqb
          have hb_X : b - shiftPS k d (evZeroPS k d b) ∈ L := by
            refine Ideal.mem_span_singleton.mpr ⟨(finSuccEquiv k d).symm
              (PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1)
                (finSuccEquiv k d (b - shiftPS k d (evZeroPS k d b)))), ?_⟩
            apply (finSuccEquiv k d).injective
            conv_lhs => rw [eqb]
            rw [map_mul, finSuccEquiv_X_zero, (finSuccEquiv k d).apply_symm_apply]
          have hy_pow : y ∈ (maximalIdeal B) ^ M := by
            have hle : J ^ (M + 1) ≤ (maximalIdeal B) ^ M :=
              (Ideal.pow_right_mono (by rw [hmaxB]; exact le_sup_right) (M + 1)).trans
                (Ideal.pow_le_pow_right (Nat.le_succ M))
            rw [← Ideal.map_pow] at hle
            exact hle hy_mem
          exact Ideal.mul_mem_mul hb_X hy_pow
      let g : AlgPowSer k (d + 1) := f - algShift k d (algEvZero k d f)
      have hg_in_LM : (g : B) ∈ L * (maximalIdeal B) ^ M := by
        have heq : (g : B) = lx + (hj - shiftPS k d (evZeroPS k d hj)) := by
          have hgval : (g : B) = (f : B) - shiftPS k d (evZeroPS k d (f : B)) := rfl
          rw [hgval, ← hsum, map_add, hev_lx, zero_add]
          ring
        rw [heq]
        exact Ideal.add_mem _ hlx hsub_hj
      have hLM_mul : ∀ z ∈ L * (maximalIdeal B) ^ M,
          ∃ q₀ ∈ (maximalIdeal B) ^ M, z = X 0 * q₀ := by
        intro z hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
          exact ⟨r * b, Ideal.mul_mem_left _ r hb, by ring⟩
        · rintro x y ⟨qx, hqx, rfl⟩ ⟨qy, hqy, rfl⟩
          exact ⟨qx + qy, Ideal.add_mem _ hqx hqy, by ring⟩
      obtain ⟨q₀, hq₀_mem, hgq₀⟩ := hLM_mul (g : B) hg_in_LM
      let P : (AlgPowSer k (d + 1))[X] :=
        Polynomial.C (algX k (d + 1) 0) * Polynomial.X - Polynomial.C g
      have hP0 : P ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (AlgPowSer k (d + 1))[X] ↦ p.coeff 1) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero,
          Polynomial.coeff_zero] at this
        have hX0 : ((algX k (d + 1) 0 : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
            0 := by
          simpa using congrArg Subtype.val this
        exact mvPowerSeries_X_ne_zero k (d + 1) 0 hX0
      have hq₀_alg : q₀ ∈ AlgPowSer k (d + 1) :=
        mem_algPowSer_of_isAlgebraic_root hP0 (by
          simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val,
            coe_algX, ← hgq₀, sub_self])
      have hq₀_alg_mem : ⟨q₀, hq₀_alg⟩ ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ M :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries (d + 1) M ⟨q₀, hq₀_alg⟩).mpr hq₀_mem
      have hg_alg_mem : g ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ (M + 1) := by
        have hg_eq : g = algX k (d + 1) 0 * ⟨q₀, hq₀_alg⟩ := Subtype.ext hgq₀
        have hX0_mem : algX k (d + 1) 0 ∈ maximalIdeal (AlgPowSer k (d + 1)) := by
          rw [maximalIdeal_algPowSer_eq_span_X k (d + 1)]
          exact Ideal.subset_span ⟨0, rfl⟩
        rw [hg_eq, pow_succ']
        exact Ideal.mul_mem_mul hX0_mem hq₀_alg_mem
      have hf_eq : f = algShift k d (algEvZero k d f) + g := by simp [g]
      rw [hf_eq]
      exact Ideal.add_mem _ hshift_alg hg_alg_mem

end IdealAndPower


section EvalX0

/-- Embedding `(AlgPowSer k d)[X] →+* AlgPowSer k (d + 1)` evaluating `X` at
`algX k (d + 1) 0`. -/
noncomputable def evalX0Alg (k : Type*) [Field k] (d : ℕ) :
    (AlgPowSer k d)[X] →+* AlgPowSer k (d + 1) :=
  Polynomial.eval₂RingHom (algShift k d) (algX k (d + 1) 0)

@[simp]
theorem evalX0Alg_C {k : Type*} [Field k] {d : ℕ} (a : AlgPowSer k d) :
    evalX0Alg k d (Polynomial.C a) = algShift k d a :=
  Polynomial.eval₂_C _ _

@[simp]
theorem evalX0Alg_X {k : Type*} [Field k] {d : ℕ} :
    evalX0Alg k d Polynomial.X = algX k (d + 1) 0 :=
  Polynomial.eval₂_X _ _

theorem evalX0Alg_eq_sum {k : Type*} [Field k] {d : ℕ} (r : (AlgPowSer k d)[X]) :
    evalX0Alg k d r = ∑ i ∈ r.support, algShift k d (r.coeff i) * (algX k (d + 1) 0) ^ i := by
  rw [evalX0Alg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
  rfl

@[simp]
theorem coe_evalX0Alg {k : Type*} [Field k] {d : ℕ} (F : (AlgPowSer k d)[X]) :
    MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d F : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (F.map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k)) := by
  refine congrFun (congrArg DFunLike.coe (Polynomial.ringHom_ext'
    (f := ((MvPowerSeries.finSuccEquiv k d).toRingEquiv.toRingHom.comp
      (AlgPowSer k (d + 1)).val.toRingHom).comp (evalX0Alg k d))
    (g := Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom (AlgPowSer k d).val.toRingHom)) ?_ ?_)) F
  · refine RingHom.ext fun a ↦ ?_
    change MvPowerSeries.finSuccEquiv k d
        ((evalX0Alg k d (Polynomial.C a) : AlgPowSer k (d + 1)) :
          MvPowerSeries (Fin (d + 1)) k) =
      ((Polynomial.C a).map (AlgPowSer k d).val.toRingHom : PowerSeries (MvPowerSeries (Fin d) k))
    rw [evalX0Alg_C, coe_algShift, finSuccEquiv_shiftPS, Polynomial.map_C, Polynomial.coe_C]
    rfl
  · simp [MvPowerSeries.finSuccEquiv_X_zero]


end EvalX0

end BigCohenMacaulay

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section TruncationAndOrder

variable {k : Type*} [Field k]

/-- For a power series `f` in `d` variables, `f - f.truncTotal N` lies in `maximalIdeal ^ N`. -/
theorem sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f - (f.truncTotal N : MvPowerSeries (Fin d) k) ∈
      maximalIdeal (MvPowerSeries (Fin d) k) ^ N := by
  rw [mvPowerSeries_maximalIdeal_eq_span_range_X k d]
  exact sub_truncTotal_mem_varsIdeal_pow f N

/-- For an algebraic power series `f : AlgPowSer k d`, `f - (truncTotal N f)` lies in
`maximalIdeal (AlgPowSer k d) ^ N`. -/
theorem sub_truncTotal_mem_maximalIdeal_pow_algPowSer {d : ℕ}
    (f : AlgPowSer k d) (N : ℕ) :
    f - algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)
        ((f : MvPowerSeries (Fin d) k).truncTotal N) ∈
      maximalIdeal (AlgPowSer k d) ^ N := by
  rw [mem_maximalIdeal_pow_iff_mvPowerSeries]
  exact sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (f : MvPowerSeries (Fin d) k) N

private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  classical
  change (a + b).sum (fun _ (n : ℕ) ↦ n) =
    a.sum (fun _ (n : ℕ) ↦ n) + b.sum (fun _ (n : ℕ) ↦ n)
  exact Finsupp.sum_add_index' (h := fun _ (n : ℕ) ↦ n) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma coeff_eq_zero_of_mem_varsIdeal_pow {σ R : Type*} [CommRing R]
    {N : ℕ} {f : MvPowerSeries σ R} (hf : f ∈ varsIdeal σ R ^ N) :
    ∀ m : σ →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  classical
  induction N generalizing f with
  | zero => intro m hm; exact (Nat.not_lt_zero _ hm).elim
  | succ N ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have key : ∀ a ∈ varsIdeal σ R,
          ∀ m : σ →₀ ℕ, m.degree < N + 1 → MvPowerSeries.coeff m (a * b) = 0 := by
        intro a ha
        rw [varsIdeal_def] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩ m hm
          rw [MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 = Finsupp.single i 1
          · have hdeg1 : p.1.degree = 1 := by rw [hp1, Finsupp.degree_single]
            have hdeg_m : m.degree = p.1.degree + p.2.degree := by
              rw [← hp_sum, finsupp_degree_add]
            rw [ih hb p.2 (by omega), mul_zero]
          · rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, zero_mul]
        · intro m _; rw [zero_mul, map_zero]
        · intro x y _ _ hx hy m hm; rw [add_mul, map_add, hx m hm, hy m hm, add_zero]
        · intro c x _ hx m hm
          rw [smul_eq_mul, mul_assoc, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hdeg_m : m.degree = p.1.degree + p.2.degree := by
            rw [← hp_sum, finsupp_degree_add]
          rw [hx p.2 (by omega), mul_zero]
      exact key a ha
    · intro x y hx hy m hm
      rw [map_add, hx m hm, hy m hm, add_zero]

/-- Characterization of `(maximalIdeal (MvPowerSeries (Fin d) k)) ^ N` via total-degree
truncation. -/
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔ f.truncTotal N = 0 := by
  constructor
  · intro hf
    rw [mvPowerSeries_maximalIdeal_eq_span_range_X k d] at hf
    ext m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact coeff_eq_zero_of_mem_varsIdeal_pow hf m hm
    · rfl
  · intro h0
    have hsub := sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries f N
    rwa [h0, MvPolynomial.coe_zero, sub_zero] at hsub

/-- Characterization of `(maximalIdeal (MvPowerSeries (Fin d) k)) ^ N` by vanishing of low-degree
coefficients. -/
theorem mem_maximalIdeal_pow_mvPowerSeries_iff_coeff {d : ℕ}
    (f : MvPowerSeries (Fin d) k) (N : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N ↔
      ∀ m : Fin d →₀ ℕ, m.degree < N → MvPowerSeries.coeff m f = 0 := by
  rw [mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal, MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have := h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ (hn hm).elim)]
      at this
    simpa using this
  · intro h m
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    change (if m.degree < N then MvPowerSeries.coeff m f else 0) =
      (0 : MvPolynomial (Fin d) k).coeff m
    rw [show (0 : MvPolynomial (Fin d) k).coeff m = 0 from by simp]
    split_ifs with hm
    · exact h m hm
    · rfl

/-- Any nonzero power series `g : MvPowerSeries (Fin d) k` avoids some power of `maximalIdeal`. -/
theorem exists_notMem_maximalIdeal_pow_of_ne_zero {d : ℕ}
    {g : MvPowerSeries (Fin d) k} (hg : g ≠ 0) :
    ∃ M : ℕ, g ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ M := by
  have hex : ∃ m : Fin d →₀ ℕ, MvPowerSeries.coeff m g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (MvPowerSeries.ext h)
  obtain ⟨m, hm⟩ := hex
  refine ⟨m.degree + 1, fun hmem ↦ hm ?_⟩
  exact (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff g (m.degree + 1)).mp hmem m
    (Nat.lt_succ_self _)

private lemma coeff_mul_eq_sum_homogeneousComponent {d : ℕ}
    (f g : MvPowerSeries (Fin d) k) {d₁ d₂ : ℕ}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0)
    (hg : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0)
    {m : Fin d →₀ ℕ} (hm : m.degree = d₁ + d₂) :
    MvPowerSeries.coeff m (f * g) =
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg_sum : p.1.degree + p.2.degree = d₁ + d₂ := by
    rw [← finsupp_degree_add, hp_sum, hm]
  by_cases hp1 : p.1.degree = d₁
  · have hp2 : p.2.degree = d₂ := by omega
    have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) =
        MvPowerSeries.coeff p.1 f := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim)]
    have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) =
        MvPowerSeries.coeff p.2 g := by
      rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h hp2).elim)]
    rw [h1, h2]
  · rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have h1 : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hf p.1 hlt, h1, zero_mul, zero_mul]
    · have hp2 : p.2.degree < d₂ := by omega
      have h2 : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent,
          ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_lt hp2 h).elim)]
      rw [hg p.2 hp2, h2, mul_zero, mul_zero]

/-- **Order cancellation in `MvPowerSeries`**: if `f ∉ maximalIdeal ^ (e + 1)` and
`f * g ∈ maximalIdeal ^ (c + e)`, then `g ∈ maximalIdeal ^ c`. -/
theorem mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries {d : ℕ}
    {f g : MvPowerSeries (Fin d) k} {c e : ℕ}
    (hf : f ∉ maximalIdeal (MvPowerSeries (Fin d) k) ^ (e + 1))
    (hfg : f * g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ (c + e)) :
    g ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c := by
  by_contra hg
  have h1 : (f.truncTotal (e + 1)).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hf ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal f (e + 1)).mpr h0)
  have h2 : (g.truncTotal c).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    exact fun h0 ↦ hg ((mem_maximalIdeal_pow_mvPowerSeries_iff_truncTotal g c).mpr h0)
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := (f.truncTotal (e + 1)).support.exists_min_image
    Finsupp.degree h1
  obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := (g.truncTotal c).support.exists_min_image
    Finsupp.degree h2
  set d₁ := m₁.degree
  set d₂ := m₂.degree
  have hd₁_le : d₁ ≤ e := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hgt
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hgt (by omega)).elim)
  have hd₂_lt : d₂ < c := by
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite] at hmem'
    by_contra hge
    exact hmem' (ite_eq_right_iff.mpr fun h ↦ (hge h).elim)
  have hf_below : ∀ m : Fin d →₀ ℕ, m.degree < d₁ → MvPowerSeries.coeff m f = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (f.truncTotal (e + 1)).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₁_min m hmem
    omega
  have hg_below : ∀ m : Fin d →₀ ℕ, m.degree < d₂ → MvPowerSeries.coeff m g = 0 := by
    intro m hm
    by_contra hnz
    have hmem : m ∈ (g.truncTotal c).support := by
      rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal_eq_ite]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by omega)).elim)]
      exact hnz
    have := hm₂_min m hmem
    omega
  have hfc : f.homogeneousComponent d₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₁) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₁_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)] at hmem'
    exact hmem' h1
  have hgc : g.homogeneousComponent d₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPowerSeries.coeff m₂) h0
    rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      map_zero] at h1
    have hmem' := MvPolynomial.mem_support_iff.mp hm₂_mem
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ (h hd₂_lt).elim)] at hmem'
    exact hmem' h1
  have hprod_ne : f.homogeneousComponent d₁ * g.homogeneousComponent d₂ ≠ 0 :=
    mul_ne_zero hfc hgc
  have hex : ∃ m : Fin d →₀ ℕ,
      MvPowerSeries.coeff m (f.homogeneousComponent d₁ * g.homogeneousComponent d₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod_ne (MvPowerSeries.ext h)
  obtain ⟨m, hm_ne⟩ := hex
  have hm_deg : m.degree = d₁ + d₂ := by
    by_contra hne
    apply hm_ne
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp1 : p.1.degree = d₁
    · have hp2 : p.2.degree ≠ d₂ := by
        intro h2
        apply hne
        rw [← hp_sum, finsupp_degree_add, hp1, h2]
      have hz : MvPowerSeries.coeff p.2 (g.homogeneousComponent d₂) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]
      rw [hz, mul_zero]
    · have hz : MvPowerSeries.coeff p.1 (f.homogeneousComponent d₁) = 0 := by
        rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]
      rw [hz, zero_mul]
  have hfg_m := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (f * g) (c + e)).mp hfg m
    (by omega)
  rw [coeff_mul_eq_sum_homogeneousComponent f g hf_below hg_below hm_deg] at hfg_m
  exact hm_ne hfg_m

end TruncationAndOrder

section EvalCongruence

/-- If two evaluation points agree modulo an ideal `I`, then evaluating any `MvPolynomial` over
any base ring gives congruent values modulo `I`. -/
theorem eval₂_sub_eval₂_mem_of_sub_mem {R A σ : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (I : Ideal A) {x y : σ → A} (hxy : ∀ i, x i - y i ∈ I)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ x P - MvPolynomial.eval₂ φ y P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, sub_self]; exact I.zero_mem
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    have heq : MvPolynomial.eval₂ φ x p * x i - MvPolynomial.eval₂ φ y p * y i =
        (MvPolynomial.eval₂ φ x p - MvPolynomial.eval₂ φ y p) * x i +
          MvPolynomial.eval₂ φ y p * (x i - y i) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (hxy i))

/-- `algShift k d` maps `maximalIdeal (AlgPowSer k d) ^ N` into
`maximalIdeal (AlgPowSer k (d + 1)) ^ N`. -/
theorem algShift_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : AlgPowSer k d} (hf : f ∈ maximalIdeal (AlgPowSer k d) ^ N) :
    algShift k d f ∈ maximalIdeal (AlgPowSer k (d + 1)) ^ N := by
  have hle : Ideal.map (algShift k d) (maximalIdeal (AlgPowSer k d)) ≤
      maximalIdeal (AlgPowSer k (d + 1)) := by
    rw [maximalIdeal_algPowSer_eq_span_X k d, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [algShift_algX, maximalIdeal_algPowSer_eq_span_X k (d + 1)]
    exact Ideal.subset_span ⟨i.succ, rfl⟩
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

/-- `shiftPS k d` maps `maximalIdeal (MvPowerSeries (Fin d) k) ^ N` into
`maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ N`. -/
theorem shiftPS_mem_maximalIdeal_pow {k : Type*} [Field k] {d N : ℕ}
    {f : MvPowerSeries (Fin d) k} (hf : f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ N) :
    shiftPS k d f ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ N := by
  have hle : Ideal.map (shiftPS k d) (maximalIdeal (MvPowerSeries (Fin d) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    rw [mvPowerSeries_maximalIdeal_eq_span_range_X k d, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [shiftPS_X]
    exact mvPowerSeries_X_mem_maximalIdeal k i.succ
  have hpow := Ideal.pow_right_mono hle N
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hf)

/-- Compatibility of `evalX0Alg` and `MvPolynomial.finSuccEquiv` on `(d + 1)`-variable
polynomials. -/
theorem evalX0Alg_map_finSuccEquiv {k : Type*} [Field k] (d : ℕ)
    (u : MvPolynomial (Fin (d + 1)) k) :
    evalX0Alg k d ((MvPolynomial.finSuccEquiv k d u).map
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) u := by
  apply Subtype.ext
  apply (MvPowerSeries.finSuccEquiv k d).injective
  rw [coe_evalX0Alg, Polynomial.map_map]
  change ((Polynomial.map ((AlgPowSer k d).val.toRingHom.comp
      (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)))
      (MvPolynomial.finSuccEquiv k d u) : (MvPowerSeries (Fin d) k)[X]) :
      PowerSeries (MvPowerSeries (Fin d) k)) =
    MvPowerSeries.finSuccEquiv k d (u : MvPowerSeries (Fin (d + 1)) k)
  induction u using MvPolynomial.induction_on with
  | C c =>
    have hc₁ : (AlgPowSer k d).val.toRingHom
        ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.C c)) =
        MvPowerSeries.C c := by
      change ((MvPolynomial.C c : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
        MvPowerSeries.C c
      exact MvPolynomial.coe_C c
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) (MvPolynomial (Fin d) k)[X],
      Polynomial.algebraMap_eq, Polynomial.map_C, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
      hc₁, Polynomial.coe_C]
    change PowerSeries.C (MvPowerSeries.C c) =
      MvPowerSeries.finSuccEquiv k d
        ((MvPolynomial.C c : MvPolynomial (Fin (d + 1)) k) : MvPowerSeries (Fin (d + 1)) k)
    rw [MvPolynomial.coe_C, MvPowerSeries.finSuccEquiv_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add]
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hp]
    congr 1
    cases j using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
    | succ i =>
      have hx₁ : (AlgPowSer k d).val.toRingHom
          ((algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) (MvPolynomial.X i)) =
          MvPowerSeries.X i := by
        change ((MvPolynomial.X i : MvPolynomial (Fin d) k) : MvPowerSeries (Fin d) k) =
          MvPowerSeries.X i
        exact MvPolynomial.coe_X i
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, RingHom.comp_apply, hx₁,
        Polynomial.coe_C, MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]

end EvalCongruence

section DistinguishedModAndJacobian

/-- If a polynomial `p : A[X]` divides in `A⟦X⟧` a polynomial `g : A[X]` and `p` is
distinguished at `maximalIdeal A`, then `p ∣ g` in `A[X]`. -/
theorem polynomial_dvd_of_coe_dvd_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {p g : A[X]}
    (hp : p.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdvd : (p : A⟦X⟧) ∣ (g : A⟦X⟧)) :
    p ∣ g := by
  have heq : Ideal.Quotient.mk (Ideal.span {p}) g = 0 := by
    apply hp.algEquivQuotient.injective
    rw [map_zero, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    change Ideal.Quotient.mk (Ideal.span {(p : A⟦X⟧)}) (g : A⟦X⟧) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp heq)

/-- If `f : A[X]` has `deg f < natDegree Q` and `(Q : A⟦X⟧) ∣ (f : A⟦X⟧)` where `Q` is
distinguished at `maximalIdeal A`, then `f = 0`. -/
theorem eq_zero_of_degree_lt_of_distinguished_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {Q f : A[X]}
    (hQ : Q.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hdeg : f.degree < Q.natDegree)
    (hdvd : (Q : A⟦X⟧) ∣ (f : A⟦X⟧)) :
    f = 0 := by
  by_contra hf0
  obtain ⟨q, hq⟩ := polynomial_dvd_of_coe_dvd_powerSeries hQ hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hf0 hq
  have hle : Q.natDegree ≤ f.natDegree := by
    rw [hq, hQ.monic.natDegree_mul' hq0]
    exact Nat.le_add_right _ _
  have hlt : f.natDegree < Q.natDegree := by
    rw [Polynomial.degree_eq_natDegree hf0] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg
  omega

/-- Substitution homomorphism restricting variables `Fin n` to `Fin r` along `μ : Fin r ↪ Fin n`,
fixing remaining variables at `a₀ : Fin n → R`. -/
noncomputable def restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin r) R := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦
    if h : ∃ j : Fin r, μ j = i then MvPolynomial.X (Classical.choose h)
    else MvPolynomial.C (a₀ i))

@[simp]
theorem restrictVarsHom_C {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (c : R) :
    restrictVarsHom μ a₀ (MvPolynomial.C c) = MvPolynomial.C c := by
  classical
  simp [restrictVarsHom]

theorem restrictVarsHom_X_apply {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) :
    restrictVarsHom μ a₀ (MvPolynomial.X (μ j)) = MvPolynomial.X j := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · congr 1
    exact μ.injective (Classical.choose_spec h)
  · exact (h ⟨j, rfl⟩).elim

theorem restrictVarsHom_X_of_notMem {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) {i : Fin n} (hi : i ∉ Set.range μ) :
    restrictVarsHom μ a₀ (MvPolynomial.X i) = MvPolynomial.C (a₀ i) := by
  classical
  dsimp only [restrictVarsHom]
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (hi ⟨j, hj⟩).elim
  · rfl

/-- Evaluating `restrictVarsHom μ a₀ p` at `b : Fin r → R` agrees with evaluating `p` at the
merged vector extending `b` by `a₀` outside `Set.range μ`. -/
theorem eval_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (b : Fin r → R) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval b (restrictVarsHom μ a₀ p) =
      MvPolynomial.eval (fun i ↦
        if h : ∃ j : Fin r, μ j = i then b (Classical.choose h) else a₀ i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    by_cases h : ∃ j : Fin r, μ j = i
    · obtain ⟨j, rfl⟩ := h
      rw [restrictVarsHom_X_apply, MvPolynomial.eval_X, MvPolynomial.eval_X]
      split_ifs with h'
      · rw [μ.injective (Classical.choose_spec h')]
      · exact (h' ⟨j, rfl⟩).elim
    · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp [h]

/-- Partial derivatives commute with `restrictVarsHom`. -/
theorem pderiv_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (j : Fin r) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (restrictVarsHom μ a₀ p) =
      restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hp, map_add, map_mul, map_mul]
    have hX : MvPolynomial.pderiv j (restrictVarsHom μ a₀ (MvPolynomial.X i)) =
        restrictVarsHom μ a₀ (MvPolynomial.pderiv (μ j) (MvPolynomial.X i)) := by
      by_cases h : ∃ j' : Fin r, μ j' = i
      · obtain ⟨j', rfl⟩ := h
        rw [restrictVarsHom_X_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
        by_cases hjj : j = j'
        · subst hjj; simp
        · have hne : μ j' ≠ μ j := fun heq ↦ hjj (μ.injective heq).symm
          simp [hjj, hne]
      · rw [restrictVarsHom_X_of_notMem _ _ h, MvPolynomial.pderiv_C]
        have hne : i ≠ μ j := fun heq ↦ h ⟨j, heq.symm⟩
        rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, map_zero]
    rw [hX]

/-- Determinant of the restricted lower-triangular square Jacobian equals the product of the
diagonal coordinate derivatives. -/
theorem det_jacobiMatrixAt_restrictVarsHom {R : Type*} [CommRing R] {n r : ℕ}
    (μ : Fin r ↪ Fin n) (a₀ : Fin n → R) (h : Fin r → MvPolynomial (Fin n) R)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) :
    (jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))).det =
      ∏ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv (μ j) (h j)) := by
  classical
  let M := jacobiMatrixAt (fun j ↦ restrictVarsHom μ a₀ (h j)) (fun j ↦ a₀ (μ j))
  have hlower : M.IsLowerTriangular := by
    intro j j' hlt
    simp only [M, jacobiMatrixAt_apply, pderiv_restrictVarsHom, htri j j' hlt, map_zero]
  rw [Matrix.det_of_isLowerTriangular M hlower]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [M, jacobiMatrixAt_apply, pderiv_restrictVarsHom, eval_restrictVarsHom]
  have heq : (fun i : Fin n ↦
      if h : ∃ j' : Fin r, μ j' = i then a₀ (μ (Classical.choose h)) else a₀ i) = a₀ := by
    funext i
    split_ifs with h
    · rw [Classical.choose_spec h]
    · rfl
  rw [heq]

end DistinguishedModAndJacobian

end BigCohenMacaulay

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial

section MultivariableHensel

/- ### Part 1: Multivariate Quadratic Taylor Expansion and Contraction -/

private noncomputable def shiftMvPoly {R : Type*} [CommRing R] {r : ℕ} (a₀ : Fin r → R) :
    MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a₀ j))

private lemma eval_shiftMvPoly {R : Type*} [CommRing R] {r : ℕ}
    (a₀ v : Fin r → R) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.eval v (shiftMvPoly a₀ p) = MvPolynomial.eval (v + a₀) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shiftMvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [shiftMvPoly]

private lemma pderiv_shiftMvPoly {R : Type*} [CommRing R] {r : ℕ}
    (a₀ : Fin r → R) (j : Fin r) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.pderiv j (shiftMvPoly a₀ p) = shiftMvPoly a₀ (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shiftMvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : shiftMvPoly a₀ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a₀ i) := by
      simp [shiftMvPoly]
    rw [map_mul, hX, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      map_add (shiftMvPoly a₀), map_mul (shiftMvPoly a₀), map_mul (shiftMvPoly a₀),
      hX, hp, map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X]
    by_cases hji : i = j
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

private noncomputable def quadTaylorRem {R : Type*} [CommRing R] {r : ℕ}
    (a₀ : Fin r → R) (p : MvPolynomial (Fin r) R) : MvPolynomial (Fin r) R :=
  shiftMvPoly a₀ p - MvPolynomial.C (MvPolynomial.eval a₀ p) -
    ∑ j : Fin r, MvPolynomial.C (MvPolynomial.eval a₀ (MvPolynomial.pderiv j p)) * MvPolynomial.X j

private lemma eval_add_eq_taylor {R : Type*} [CommRing R] {r : ℕ}
    (a₀ v : Fin r → R) (p : MvPolynomial (Fin r) R) :
    MvPolynomial.eval (a₀ + v) p =
      MvPolynomial.eval a₀ p +
      (∑ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv j p) * v j) +
      MvPolynomial.eval v (quadTaylorRem a₀ p) := by
  have h1 : MvPolynomial.eval v (quadTaylorRem a₀ p) =
      MvPolynomial.eval (v + a₀) p - MvPolynomial.eval a₀ p -
      ∑ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv j p) * v j := by
    simp [quadTaylorRem, eval_shiftMvPoly]
  rw [h1, add_comm a₀ v]
  ring

private lemma coeff_eq_eval_zero_pderiv_single {R : Type*} [CommRing R] {r : ℕ}
    (j : Fin r) (g : MvPolynomial (Fin r) R) :
    g.coeff (Finsupp.single j 1) = MvPolynomial.eval 0 (MvPolynomial.pderiv j g) := by
  have h1 : MvPolynomial.eval 0 (MvPolynomial.pderiv j g) =
      (MvPolynomial.pderiv j g).coeff 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [h1, MvPolynomial.coeff_pderiv]
  simp

private lemma degree_ge_two_of_mem_support_quadTaylorRem {R : Type*} [CommRing R] {r : ℕ}
    (a₀ : Fin r → R) (p : MvPolynomial (Fin r) R)
    {e : Fin r →₀ ℕ} (he : e ∈ (quadTaylorRem a₀ p).support) :
    2 ≤ e.degree := by
  by_contra hlt
  have hlt2 : e.degree < 2 := Nat.lt_of_not_ge hlt
  have hzero : (quadTaylorRem a₀ p).coeff e = 0 := by
    interval_cases hdeg : e.degree
    · have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp hdeg
      subst he0
      have h0 : (quadTaylorRem a₀ p).coeff 0 = MvPolynomial.eval 0 (quadTaylorRem a₀ p) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      rw [h0, quadTaylorRem, map_sub, map_sub, eval_shiftMvPoly, zero_add, MvPolynomial.eval_C,
        map_sum, Finset.sum_eq_zero (fun _ _ ↦ by simp), sub_self, sub_zero]
    · have hne0 : e ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hjpos : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have he_eq : e = Finsupp.single j 1 := by
        ext i
        by_cases hij : i = j
        · subst hij
          have hle : e i ≤ e.degree := by
            rw [Finsupp.degree]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
          simp only [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_apply, if_neg (Ne.symm hij)]
          by_contra hne
          have hi_mem : i ∈ e.support := Finsupp.mem_support_iff.mpr hne
          have hsum_ge : e j + e i ≤ e.degree := by
            rw [Finsupp.degree]
            have hsub : ({j, i} : Finset (Fin r)) ⊆ e.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hj
              · rwa [Finset.mem_singleton.mp hx']
            have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ e x) hsub
            rw [Finset.sum_pair (Ne.symm hij)] at hle
            exact hle
          have hipos : 0 < e i := Nat.pos_of_ne_zero hne
          omega
      rw [he_eq, coeff_eq_eval_zero_pderiv_single]
      have hpd : MvPolynomial.pderiv j (quadTaylorRem a₀ p) =
          shiftMvPoly a₀ (MvPolynomial.pderiv j p) -
            MvPolynomial.C (MvPolynomial.eval a₀ (MvPolynomial.pderiv j p)) := by
        rw [quadTaylorRem, map_sub, map_sub, pderiv_shiftMvPoly, MvPolynomial.pderiv_C, sub_zero,
          map_sum, Finset.sum_eq_single j]
        · simp [MvPolynomial.pderiv_X]
        · intro i _ hij
          simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]
        · intro hj'; exact (hj' (Finset.mem_univ j)).elim
      rw [hpd, map_sub, eval_shiftMvPoly, zero_add, MvPolynomial.eval_C, sub_self]
  exact (MvPolynomial.mem_support_iff.mp he) hzero

private noncomputable def rescaleQuad {R : Type*} [CommRing R] {r : ℕ}
    (Δ : R) (q : MvPolynomial (Fin r) R) : MvPolynomial (Fin r) R :=
  ∑ e ∈ q.support, MvPolynomial.monomial e (Δ ^ (e.degree - 2) * q.coeff e)

private lemma degree_ge_two_of_mem_support_rescaleQuad {R : Type*} [CommRing R] {r : ℕ}
    (Δ : R) {q : MvPolynomial (Fin r) R} (hq : ∀ e ∈ q.support, 2 ≤ e.degree)
    {e : Fin r →₀ ℕ} (he : e ∈ (rescaleQuad Δ q).support) :
    2 ≤ e.degree := by
  by_contra hlt
  have hne : (rescaleQuad Δ q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  apply hne
  dsimp only [rescaleQuad]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · subst h; exact (hlt (hq e' he')).elim
  · rfl

private lemma finsupp_degree_eq_sum_univ {r : ℕ} (e : Fin r →₀ ℕ) :
    e.degree = ∑ i : Fin r, e i :=
  Finsupp.sum_fintype e (fun _ n ↦ n) (fun _ ↦ rfl)

private lemma eval_smul_eq_sq_mul_rescaleQuad {R : Type*} [CommRing R] {r : ℕ}
    (Δ : R) {q : MvPolynomial (Fin r) R} (hq : ∀ e ∈ q.support, 2 ≤ e.degree)
    (u : Fin r → R) :
    MvPolynomial.eval (fun j ↦ Δ * u j) q = Δ ^ 2 * MvPolynomial.eval u (rescaleQuad Δ q) := by
  rw [MvPolynomial.eval_eq', rescaleQuad, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have heprod : (e.prod fun i n ↦ u i ^ n) = ∏ i : Fin r, u i ^ e i :=
    Finsupp.prod_fintype e (fun i n ↦ u i ^ n) (fun _ ↦ pow_zero _)
  have hprod : (∏ i : Fin r, (Δ * u i) ^ e i) =
      Δ ^ e.degree * (∏ i : Fin r, u i ^ e i) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← finsupp_degree_eq_sum_univ]
  rw [heprod, hprod]
  have hdeg : 2 + (e.degree - 2) = e.degree := Nat.add_sub_of_le (hq e he)
  have hpow : Δ ^ e.degree = Δ ^ 2 * Δ ^ (e.degree - 2) := by
    rw [← pow_add, hdeg]
  rw [hpow]
  ring

private lemma prod_univ_mem_ideal_pow_of_mem {R : Type*} [CommRing R] {r : ℕ}
    {J : Ideal R} {u : Fin r → R} (hu : ∀ j, u j ∈ J) (e : Fin r →₀ ℕ) :
    (∏ i : Fin r, u i ^ e i) ∈ J ^ e.degree := by
  rw [finsupp_degree_eq_sum_univ]
  have h1 : ∀ (s : Finset (Fin r)),
      (∏ j ∈ s, u j ^ e j) ∈ J ^ (∑ j ∈ s, e j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hu a) (e a)) ih
  exact h1 Finset.univ

private lemma eval_mem_ideal_sq_of_degree_ge_two {R : Type*} [CommRing R] {r : ℕ}
    {J : Ideal R} {q : MvPolynomial (Fin r) R} (hq : ∀ e ∈ q.support, 2 ≤ e.degree)
    {u : Fin r → R} (hu : ∀ j, u j ∈ J) :
    MvPolynomial.eval u q ∈ J ^ 2 := by
  rw [MvPolynomial.eval_eq']
  refine Submodule.sum_mem _ fun e he ↦ Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (hq e he) (prod_univ_mem_ideal_pow_of_mem hu e)

private lemma pow_sub_pow_mem_mul {R : Type*} [CommRing R] {J I : Ideal R}
    (_hIJ : I ≤ J) {x y : R} (hx : x ∈ J) (hy : y ∈ J) (hxy : x - y ∈ I) :
    ∀ n : ℕ, (2 ≤ n → x ^ n - y ^ n ∈ J * I) ∧ (x ^ n - y ^ n ∈ I) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun h ↦ by omega, ?_⟩
      simpa using hxy
    | succ k =>
      have hsplit : x ^ (k + 2) - y ^ (k + 2) =
          x ^ (k + 1) * (x - y) + y * (x ^ (k + 1) - y ^ (k + 1)) := by ring
      have hxpow : x ^ (k + 1) ∈ J :=
        Ideal.pow_le_self (Nat.succ_ne_zero k) (Ideal.pow_mem_pow hx (k + 1))
      have h1 : x ^ (k + 1) * (x - y) ∈ J * I := Ideal.mul_mem_mul hxpow hxy
      have h2 : y * (x ^ (k + 1) - y ^ (k + 1)) ∈ J * I := Ideal.mul_mem_mul hy ih.2
      have hJI : x ^ (k + 2) - y ^ (k + 2) ∈ J * I := by
        rw [hsplit]
        exact Ideal.add_mem _ h1 h2
      exact ⟨fun _ ↦ hJI, Ideal.mul_le_right hJI⟩

private lemma prod_univ_sub_prod_univ_mem_mul {R : Type*} [CommRing R] {r : ℕ}
    {J I : Ideal R} (hIJ : I ≤ J) {u v : Fin r → R}
    (hu : ∀ j, u j ∈ J) (hv : ∀ j, v j ∈ J) (huv : ∀ j, u j - v j ∈ I)
    (e : Fin r →₀ ℕ) :
    (2 ≤ e.degree → (∏ i : Fin r, u i ^ e i) - (∏ i : Fin r, v i ^ e i) ∈ J * I) ∧
    ((∏ i : Fin r, u i ^ e i) - (∏ i : Fin r, v i ^ e i) ∈ I) := by
  have hgen : ∀ (s : Finset (Fin r)),
      (2 ≤ ∑ j ∈ s, e j → (∏ j ∈ s, u j ^ e j) - (∏ j ∈ s, v j ^ e j) ∈ J * I) ∧
      (1 ≤ ∑ j ∈ s, e j → (∏ j ∈ s, u j ^ e j) ∈ J ∧ (∏ j ∈ s, v j ^ e j) ∈ J) ∧
      ((∏ j ∈ s, u j ^ e j) - (∏ j ∈ s, v j ^ e j) ∈ I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rcases ih with ⟨ih2, ih1, ihI⟩
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow_a := pow_sub_pow_mem_mul hIJ (hu a) (hv a) (huv a) (e a)
      have hsplit : u a ^ e a * (∏ j ∈ s, u j ^ e j) - v a ^ e a * (∏ j ∈ s, v j ^ e j) =
          (∏ j ∈ s, u j ^ e j) * (u a ^ e a - v a ^ e a) +
            v a ^ e a * ((∏ j ∈ s, u j ^ e j) - (∏ j ∈ s, v j ^ e j)) := by ring
      have hI : u a ^ e a * (∏ j ∈ s, u j ^ e j) - v a ^ e a * (∏ j ∈ s, v j ^ e j) ∈ I := by
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpow_a.2) (Ideal.mul_mem_left _ _ ihI)
      have h1 : 1 ≤ e a + ∑ j ∈ s, e j →
          u a ^ e a * (∏ j ∈ s, u j ^ e j) ∈ J ∧ v a ^ e a * (∏ j ∈ s, v j ^ e j) ∈ J := by
        intro hge
        by_cases hea : 1 ≤ e a
        · exact ⟨Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow (hu a) (e a))),
            Ideal.mul_mem_right _ _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow (hv a) (e a)))⟩
        · have hs1 : 1 ≤ ∑ j ∈ s, e j := by omega
          exact ⟨Ideal.mul_mem_left _ _ (ih1 hs1).1, Ideal.mul_mem_left _ _ (ih1 hs1).2⟩
      have h2 : 2 ≤ e a + ∑ j ∈ s, e j →
          u a ^ e a * (∏ j ∈ s, u j ^ e j) - v a ^ e a * (∏ j ∈ s, v j ^ e j) ∈ J * I := by
        intro hge
        rw [hsplit]
        by_cases hea : e a = 0
        · rw [hea, pow_zero, pow_zero, sub_self, mul_zero, zero_add, one_mul]
          exact ih2 (by omega)
        · by_cases hs0 : ∑ j ∈ s, e j = 0
          · have hsub0 : (∏ j ∈ s, u j ^ e j) - (∏ j ∈ s, v j ^ e j) = 0 := by
              have hz : ∀ j ∈ s, e j = 0 := fun j hj ↦ by
                have := Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hj
                omega
              have hu1 : (∏ j ∈ s, u j ^ e j) = 1 :=
                Finset.prod_eq_one fun j hj ↦ by rw [hz j hj, pow_zero]
              have hv1 : (∏ j ∈ s, v j ^ e j) = 1 :=
                Finset.prod_eq_one fun j hj ↦ by rw [hz j hj, pow_zero]
              rw [hu1, hv1, sub_self]
            rw [hsub0, mul_zero, add_zero]
            exact Ideal.mul_mem_left _ _ (hpow_a.1 (by omega))
          · have hs1 : 1 ≤ ∑ j ∈ s, e j := by omega
            have ha1 : 1 ≤ e a := by omega
            have ht1 : (∏ j ∈ s, u j ^ e j) * (u a ^ e a - v a ^ e a) ∈ J * I :=
              Ideal.mul_mem_mul (ih1 hs1).1 hpow_a.2
            have ht2 : v a ^ e a * ((∏ j ∈ s, u j ^ e j) - (∏ j ∈ s, v j ^ e j)) ∈ J * I :=
              Ideal.mul_mem_mul
                (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow (hv a) (e a))) ihI
            exact Ideal.add_mem _ ht1 ht2
      exact ⟨h2, h1, hI⟩
  rw [finsupp_degree_eq_sum_univ]
  exact ⟨(hgen Finset.univ).1, (hgen Finset.univ).2.2⟩

private lemma eval_sub_eval_mem_mul_of_degree_ge_two {R : Type*} [CommRing R] {r : ℕ}
    {J I : Ideal R} (hIJ : I ≤ J) {q : MvPolynomial (Fin r) R}
    (hq : ∀ e ∈ q.support, 2 ≤ e.degree) {u v : Fin r → R}
    (hu : ∀ j, u j ∈ J) (hv : ∀ j, v j ∈ J) (huv : ∀ j, u j - v j ∈ I) :
    MvPolynomial.eval u q - MvPolynomial.eval v q ∈ J * I := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e he ↦ ?_
  rw [← mul_sub]
  exact Ideal.mul_mem_left _ _ ((prod_univ_sub_prod_univ_mem_mul hIJ hu hv huv e).1 (hq e he))

/- ### Part 2: Complete-Ring Cramer-Bourbaki Fixed Point in `MvPowerSeries` -/

private lemma exists_fixedPoint_of_contraction
    {k : Type*} [Field k] {d r K : ℕ} (hK : 0 < K)
    (Φ : (Fin r → MvPowerSeries (Fin d) k) → (Fin r → MvPowerSeries (Fin d) k))
    (hΦ_mem : ∀ w : Fin r → MvPowerSeries (Fin d) k,
      (∀ l, w l ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K) →
      ∀ i, Φ w i ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K)
    (hΦ_contr : ∀ (I : Ideal (MvPowerSeries (Fin d) k)),
      I ≤ maximalIdeal (MvPowerSeries (Fin d) k) ^ K →
      ∀ w₁ w₂ : Fin r → MvPowerSeries (Fin d) k,
      (∀ l, w₁ l ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K) →
      (∀ l, w₂ l ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K) →
      (∀ l, w₁ l - w₂ l ∈ I) →
      ∀ i, Φ w₁ i - Φ w₂ i ∈ (maximalIdeal (MvPowerSeries (Fin d) k) ^ K) * I)
    (hΦ_cont : ∀ (M : ℕ) (w₁ w₂ : Fin r → MvPowerSeries (Fin d) k),
      (∀ l, w₁ l - w₂ l ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ M) →
      ∀ i, Φ w₁ i - Φ w₂ i ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ M) :
    ∃ wLim : Fin r → MvPowerSeries (Fin d) k,
      (∀ l, wLim l ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K) ∧
      (∀ i, Φ wLim i = wLim i) := by
  let B := MvPowerSeries (Fin d) k
  let J : Ideal B := maximalIdeal B ^ K
  have hJ_le : J ≤ maximalIdeal B := Ideal.pow_le_self hK.ne'
  let wSeq : ℕ → (Fin r → B) := fun t ↦ Nat.rec 0 (fun _ prev ↦ Φ prev) t
  have hwSeq_mem : ∀ t l, wSeq t l ∈ J := fun t ↦ by
    induction t with
    | zero => intro l; exact J.zero_mem
    | succ t ih => exact hΦ_mem (wSeq t) ih
  have hwSeq_step : ∀ t l, wSeq (t + 1) l - wSeq t l ∈ J ^ (t + 1) := fun t ↦ by
    induction t with
    | zero =>
      intro l
      change Φ 0 l - 0 ∈ J ^ 1
      rw [sub_zero, pow_one]
      exact hΦ_mem 0 (fun _ ↦ J.zero_mem) l
    | succ t ih =>
      intro l
      change Φ (wSeq (t + 1)) l - Φ (wSeq t) l ∈ J ^ (t + 2)
      rw [pow_succ']
      exact hΦ_contr (J ^ (t + 1)) (Ideal.pow_le_self (Nat.succ_ne_zero t))
        (wSeq (t + 1)) (wSeq t) (hwSeq_mem (t + 1)) (hwSeq_mem t) ih l
  have hJpow_le : ∀ t : ℕ, J ^ t ≤ maximalIdeal B ^ t := fun t ↦ Ideal.pow_right_mono hJ_le t
  have hwSeq_coeff_eq : ∀ (l : Fin r) (α : Fin d →₀ ℕ) (t₁ k_step : ℕ),
      α.degree < t₁ →
      MvPowerSeries.coeff α (wSeq (t₁ + k_step) l) = MvPowerSeries.coeff α (wSeq t₁ l) := by
    intro l α t₁ k_step hlt
    induction k_step with
    | zero => rfl
    | succ m ih =>
      have hdiff : wSeq (t₁ + m + 1) l - wSeq (t₁ + m) l ∈ maximalIdeal B ^ (t₁ + m + 1) :=
        hJpow_le (t₁ + m + 1) (hwSeq_step (t₁ + m) l)
      have hc0 : MvPowerSeries.coeff α (wSeq (t₁ + m + 1) l - wSeq (t₁ + m) l) = 0 :=
        (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff _ _).mp hdiff α (by omega)
      rw [map_sub, sub_eq_zero] at hc0
      rw [← Nat.add_assoc]
      exact hc0.trans ih
  let wLim : Fin r → B := fun l α ↦ MvPowerSeries.coeff α (wSeq (α.degree + 1) l)
  have hwLim_sub : ∀ (t : ℕ) (l : Fin r), wLim l - wSeq t l ∈ maximalIdeal B ^ t := by
    intro t l
    rw [mem_maximalIdeal_pow_mvPowerSeries_iff_coeff]
    intro α hα
    rw [map_sub, sub_eq_zero]
    change MvPowerSeries.coeff α (wSeq (α.degree + 1) l) = MvPowerSeries.coeff α (wSeq t l)
    have hsplit : t = (α.degree + 1) + (t - (α.degree + 1)) := by omega
    rw [hsplit]
    exact (hwSeq_coeff_eq l α (α.degree + 1) (t - (α.degree + 1)) (Nat.lt_succ_self _)).symm
  have hwLim_mem : ∀ l : Fin r, wLim l ∈ J := fun l ↦ by
    have h1 := hwLim_sub K l
    have h2 := hwSeq_mem K l
    have hadd : wLim l = (wLim l - wSeq K l) + wSeq K l := by ring
    rw [hadd]
    exact Ideal.add_mem _ h1 h2
  have hΦ_fix : ∀ i : Fin r, Φ wLim i = wLim i := by
    intro i
    by_contra hne
    have hsub_ne : Φ wLim i - wLim i ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨M, hM⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hsub_ne
    apply hM
    have h1 : Φ wLim i - Φ (wSeq M) i ∈ maximalIdeal B ^ M :=
      hΦ_cont M wLim (wSeq M) (hwLim_sub M) i
    have h2 : Φ (wSeq M) i - wLim i ∈ maximalIdeal B ^ M := by
      have hsub := Submodule.neg_mem _ (hwLim_sub (M + 1) i)
      rw [neg_sub] at hsub
      exact Ideal.pow_le_pow_right (Nat.le_succ M) hsub
    have hsum : Φ wLim i - wLim i = (Φ wLim i - Φ (wSeq M) i) + (Φ (wSeq M) i - wLim i) := by
      ring
    rw [hsum]
    exact Ideal.add_mem _ h1 h2
  exact ⟨wLim, hwLim_mem, hΦ_fix⟩

private lemma exists_mvPowerSeries_hensel_lift
    {k : Type*} [Field k] {d r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) (MvPowerSeries (Fin d) k))
    (a₀ : Fin r → MvPowerSeries (Fin d) k)
    {K : ℕ} (hK : 0 < K)
    (hdet : (jacobiMatrixAt f a₀).det ≠ 0)
    (hf : ∀ i : Fin r, MvPolynomial.eval a₀ (f i) ∈
      Ideal.span {(jacobiMatrixAt f a₀).det ^ 2} *
        maximalIdeal (MvPowerSeries (Fin d) k) ^ K) :
    ∃ b : Fin r → MvPowerSeries (Fin d) k,
      (∀ i : Fin r, MvPolynomial.eval b (f i) = 0) ∧
      (∀ j : Fin r, b j - a₀ j ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ K) ∧
      (jacobiMatrixAt f b).det ≠ 0 := by
  classical
  let B := MvPowerSeries (Fin d) k
  let J : Ideal B := maximalIdeal B ^ K
  have hJ_le : J ≤ maximalIdeal B := Ideal.pow_le_self hK.ne'
  let M₀ : Matrix (Fin r) (Fin r) B := jacobiMatrixAt f a₀
  let Δ : B := M₀.det
  have hΔ_ne : Δ ≠ 0 := hdet
  have hex_v : ∀ i : Fin r, ∃ v ∈ J, MvPolynomial.eval a₀ (f i) = Δ ^ 2 * v := fun i ↦ by
    obtain ⟨v, hv, heq⟩ := Ideal.mem_span_singleton_mul.mp (hf i)
    exact ⟨v, hv, heq.symm⟩
  choose v hv_mem hv_eq using hex_v
  let Q : Fin r → MvPolynomial (Fin r) B := fun i ↦ quadTaylorRem a₀ (f i)
  have hQ_deg : ∀ i : Fin r, ∀ e ∈ (Q i).support, 2 ≤ e.degree :=
    fun i _ he ↦ degree_ge_two_of_mem_support_quadTaylorRem a₀ (f i) he
  let Qs : Fin r → MvPolynomial (Fin r) B := fun i ↦ rescaleQuad Δ (Q i)
  have hQs_deg : ∀ i : Fin r, ∀ e ∈ (Qs i).support, 2 ≤ e.degree :=
    fun i _ he ↦ degree_ge_two_of_mem_support_rescaleQuad Δ (hQ_deg i) he
  let adjMul : (Fin r → B) → (Fin r → B) := fun w j ↦ ∑ l : Fin r, M₀.adjugate j l * w l
  have hadj_mem : ∀ (I : Ideal B) (w : Fin r → B), (∀ l, w l ∈ I) →
      ∀ j, adjMul w j ∈ I := fun I w hw j ↦
    Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_left I _ (hw l)
  have hadj_sub : ∀ (I : Ideal B) (w₁ w₂ : Fin r → B), (∀ l, w₁ l - w₂ l ∈ I) →
      ∀ j, adjMul w₁ j - adjMul w₂ j ∈ I := fun I w₁ w₂ hw j ↦ by
    dsimp only [adjMul]
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [← mul_sub]
    exact Ideal.mul_mem_left I _ (hw l)
  let Φ : (Fin r → B) → (Fin r → B) :=
    fun w i ↦ -v i - MvPolynomial.eval (adjMul w) (Qs i)
  have hΦ_mem : ∀ w : Fin r → B, (∀ l, w l ∈ J) → ∀ i, Φ w i ∈ J := fun w hw i ↦ by
    dsimp only [Φ]
    refine Ideal.sub_mem _ (Submodule.neg_mem _ (hv_mem i)) ?_
    exact Ideal.pow_le_self (by decide)
      (eval_mem_ideal_sq_of_degree_ge_two (hQs_deg i) (hadj_mem J w hw))
  have hΦ_contr : ∀ (I : Ideal B), I ≤ J → ∀ w₁ w₂ : Fin r → B,
      (∀ l, w₁ l ∈ J) → (∀ l, w₂ l ∈ J) → (∀ l, w₁ l - w₂ l ∈ I) →
      ∀ i, Φ w₁ i - Φ w₂ i ∈ J * I := fun I hIJ w₁ w₂ hw₁ hw₂ hsub i ↦ by
    have heq : Φ w₁ i - Φ w₂ i =
        -(MvPolynomial.eval (adjMul w₁) (Qs i) - MvPolynomial.eval (adjMul w₂) (Qs i)) := by
      dsimp only [Φ]; ring
    rw [heq]
    exact Submodule.neg_mem _ (eval_sub_eval_mem_mul_of_degree_ge_two hIJ (hQs_deg i)
      (hadj_mem J w₁ hw₁) (hadj_mem J w₂ hw₂) (hadj_sub I w₁ w₂ hsub))
  have hΦ_cont : ∀ (M : ℕ) (w₁ w₂ : Fin r → B),
      (∀ l, w₁ l - w₂ l ∈ maximalIdeal B ^ M) →
      ∀ i, Φ w₁ i - Φ w₂ i ∈ maximalIdeal B ^ M := fun M w₁ w₂ hsub i ↦ by
    have heq : Φ w₁ i - Φ w₂ i =
        -(MvPolynomial.eval (adjMul w₁) (Qs i) - MvPolynomial.eval (adjMul w₂) (Qs i)) := by
      dsimp only [Φ]; ring
    rw [heq]
    refine Submodule.neg_mem _ ?_
    exact eval₂_sub_eval₂_mem_of_sub_mem (RingHom.id B) (maximalIdeal B ^ M)
      (hadj_sub (maximalIdeal B ^ M) w₁ w₂ hsub) (Qs i)
  obtain ⟨wLim, hwLim_mem, hΦ_fix⟩ :=
    exists_fixedPoint_of_contraction hK Φ hΦ_mem hΦ_contr hΦ_cont
  let u : Fin r → B := adjMul wLim
  have hu_mem : ∀ j : Fin r, u j ∈ J := hadj_mem J wLim hwLim_mem
  let b : Fin r → B := fun j ↦ a₀ j + Δ * u j
  have hb_sub : ∀ j : Fin r, b j - a₀ j ∈ J := fun j ↦ by
    have heq : b j - a₀ j = Δ * u j := by dsimp only [b]; ring
    rw [heq]
    exact Ideal.mul_mem_left J Δ (hu_mem j)
  have hb_sol : ∀ i : Fin r, MvPolynomial.eval b (f i) = 0 := by
    intro i
    have htay := eval_add_eq_taylor a₀ (fun j ↦ Δ * u j) (f i)
    have hlin : (∑ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv j (f i)) * (Δ * u j)) =
        Δ ^ 2 * wLim i := by
      have hmul : (∑ j : Fin r, M₀ i j * u j) = Δ * wLim i := by
        have hma : M₀ * M₀.adjugate = Δ • (1 : Matrix (Fin r) (Fin r) B) :=
          Matrix.mul_adjugate M₀
        have hvec : (M₀ * M₀.adjugate).mulVec wLim i =
            (Δ • (1 : Matrix (Fin r) (Fin r) B)).mulVec wLim i :=
          congrFun (congrArg (fun M ↦ M.mulVec wLim) hma) i
        rw [← Matrix.mulVec_mulVec] at hvec
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hvec
        simpa [Matrix.mulVec, dotProduct, u, adjMul] using hvec
      calc (∑ j : Fin r, MvPolynomial.eval a₀ (MvPolynomial.pderiv j (f i)) * (Δ * u j))
          = Δ * (∑ j : Fin r, M₀ i j * u j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [M₀, jacobiMatrixAt_apply]; ring
        _ = Δ * (Δ * wLim i) := by rw [hmul]
        _ = Δ ^ 2 * wLim i := by ring
    have hquad : MvPolynomial.eval (fun j ↦ Δ * u j) (quadTaylorRem a₀ (f i)) =
        Δ ^ 2 * MvPolynomial.eval u (Qs i) :=
      eval_smul_eq_sq_mul_rescaleQuad Δ (hQ_deg i) u
    have hb_eq : b = a₀ + (fun j ↦ Δ * u j) := rfl
    rw [hb_eq, htay, hv_eq i, hlin, hquad]
    have hfix := hΦ_fix i
    dsimp only [Φ] at hfix
    calc Δ ^ 2 * v i + Δ ^ 2 * wLim i + Δ ^ 2 * MvPolynomial.eval u (Qs i)
        = Δ ^ 2 * (wLim i - (-v i - MvPolynomial.eval u (Qs i))) := by ring
      _ = Δ ^ 2 * (wLim i - wLim i) := by rw [hfix]
      _ = 0 := by ring
  have hdet_b : (jacobiMatrixAt f b).det ≠ 0 := by
    have hdiff_entry : ∀ i j : Fin r,
        jacobiMatrixAt f b i j - M₀ i j ∈ Ideal.span {Δ} * J := fun i j ↦ by
      simp only [jacobiMatrixAt_apply, M₀]
      have hb_diff : ∀ l : Fin r, b l - a₀ l ∈ Ideal.span {Δ} * J := fun l ↦ by
        have heq : b l - a₀ l = Δ * u l := by dsimp only [b]; ring
        rw [heq]
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (hu_mem l)
      exact eval₂_sub_eval₂_mem_of_sub_mem (RingHom.id B) (Ideal.span {Δ} * J) hb_diff
        (MvPolynomial.pderiv j (f i))
    have hex_N : ∀ i j : Fin r, ∃ n ∈ J, jacobiMatrixAt f b i j - M₀ i j = Δ * n := fun i j ↦ by
      obtain ⟨n, hn, heq⟩ := Ideal.mem_span_singleton_mul.mp (hdiff_entry i j)
      exact ⟨n, hn, heq.symm⟩
    choose N hN_mem hN_eq using hex_N
    let Nmat : Matrix (Fin r) (Fin r) B := Matrix.of N
    have hJ_eq : jacobiMatrixAt f b = M₀ + Δ • Nmat := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nmat, Matrix.of_apply]
      exact eq_add_of_sub_eq' (hN_eq i j)
    have hprod_eq : M₀.adjugate * jacobiMatrixAt f b =
        Δ • ((1 : Matrix (Fin r) (Fin r) B) + M₀.adjugate * Nmat) := by
      rw [hJ_eq, mul_add, Matrix.adjugate_mul, Matrix.mul_smul, smul_add]
    have hdet_eq : M₀.adjugate.det * (jacobiMatrixAt f b).det =
        Δ ^ r * ((1 : Matrix (Fin r) (Fin r) B) + M₀.adjugate * Nmat).det := by
      rw [← Matrix.det_mul, hprod_eq, Matrix.det_smul, Fintype.card_fin]
    have hconst_det : MvPowerSeries.constantCoeff
        (((1 : Matrix (Fin r) (Fin r) B) + M₀.adjugate * Nmat).det) = 1 := by
      rw [RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin d) (R := k))]
      have hmap_eq : (MvPowerSeries.constantCoeff (σ := Fin d) (R := k)).mapMatrix
          ((1 : Matrix (Fin r) (Fin r) B) + M₀.adjugate * Nmat) = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add]
        have hAN_mem : (M₀.adjugate * Nmat) i j ∈ J := by
          rw [Matrix.mul_apply]
          exact Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_left J _ (hN_mem l j)
        have hAN_c0 : MvPowerSeries.constantCoeff ((M₀.adjugate * Nmat) i j) = 0 := by
          have hm : (M₀.adjugate * Nmat) i j ∈ maximalIdeal B := hJ_le hAN_mem
          simpa using mvPowerSeries_mem_maximalIdeal_iff_constantCoeff.mp hm
        rw [hAN_c0, add_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [hmap_eq, Matrix.det_one]
    have hunit_ne : ((1 : Matrix (Fin r) (Fin r) B) + M₀.adjugate * Nmat).det ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hconst_det
      exact zero_ne_one hconst_det
    intro hdet0
    rw [hdet0, mul_zero] at hdet_eq
    exact mul_ne_zero (pow_ne_zero r hΔ_ne) hunit_ne hdet_eq.symm
  exact ⟨b, hb_sol, hb_sub, hdet_b⟩

/- ### Part 3: Subfield Derivations and Algebraicity of Nondegenerate Roots in CharZero -/

private structure IsSubfieldDeriv {L : Type*} [Field L] (K E : Subfield L) (D : L → L) : Prop where
  map_add : ∀ x ∈ E, ∀ y ∈ E, D (x + y) = D x + D y
  map_mul : ∀ x ∈ E, ∀ y ∈ E, D (x * y) = x * D y + y * D x
  map_const : ∀ c ∈ K, D c = 0

private lemma IsSubfieldDeriv.map_zero {L : Type*} [Field L] {K E : Subfield L}
    {D : L → L} (hD : IsSubfieldDeriv K E D) : D 0 = 0 :=
  hD.map_const 0 K.zero_mem

private lemma IsSubfieldDeriv.map_one {L : Type*} [Field L] {K E : Subfield L}
    {D : L → L} (hD : IsSubfieldDeriv K E D) : D 1 = 0 :=
  hD.map_const 1 K.one_mem

private lemma isSubfieldDeriv_eval₂ {L : Type*} [Field L] {K E : Subfield L}
    (hKE : K ≤ E) {D : L → L} (hD : IsSubfieldDeriv K E D)
    {r : ℕ} (α : Fin r → L) (hα : ∀ j, α j ∈ E) (p : MvPolynomial (Fin r) K) :
    MvPolynomial.eval₂ K.subtype α p ∈ E ∧
    D (MvPolynomial.eval₂ K.subtype α p) =
      ∑ j : Fin r, MvPolynomial.eval₂ K.subtype α (MvPolynomial.pderiv j p) * D (α j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂_C]
    refine ⟨hKE c.2, ?_⟩
    simp [hD.map_const c.1 c.2]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add]
    refine ⟨E.add_mem hp.1 hq.1, ?_⟩
    rw [hD.map_add _ hp.1 _ hq.1, hp.2, hq.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, MvPolynomial.eval₂_add, add_mul]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    refine ⟨E.mul_mem hp.1 (hα i), ?_⟩
    rw [hD.map_mul _ hp.1 _ (hα i), hp.2, mul_comm (MvPolynomial.eval₂ K.subtype α p) (D (α i)),
      Finset.mul_sum]
    have hsplit : (∑ j : Fin r, MvPolynomial.eval₂ K.subtype α (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * D (α j)) =
        (∑ j : Fin r, (MvPolynomial.eval₂ K.subtype α (MvPolynomial.pderiv j p) * α i) * D (α j)) +
        (∑ j : Fin r, (MvPolynomial.eval₂ K.subtype α p * (if j = i then (1 : L) else 0)) * D (α j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_X]
      by_cases hji : j = i
      · subst hji; simp [add_mul]
      · simp [hji]
    rw [hsplit]
    have h2 : (∑ j : Fin r, (MvPolynomial.eval₂ K.subtype α p * (if j = i then (1 : L) else 0)) * D (α j)) =
        D (α i) * MvPolynomial.eval₂ K.subtype α p := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h2, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma extend_subfieldDeriv_simple_alg {L : Type*} [Field L] [CharZero L]
    {K F : Subfield L} (hKF : K ≤ F) {D : L → L} (hD : IsSubfieldDeriv K F D)
    {x : L} (hx_alg : IsAlgebraic F x) :
    let F' := Subfield.closure ((F : Set L) ∪ {x})
    ∃ D' : L → L, IsSubfieldDeriv K F' D' ∧ ∀ y ∈ F, D' y = D y := by
  classical
  intro F'
  let P : F[X] := minpoly F x
  have hP_int : IsIntegral F x := hx_alg.isIntegral
  have hP_irred : Irreducible P := minpoly.irreducible hP_int
  have hP_monic : P.Monic := minpoly.monic hP_int
  have hP_eval : Polynomial.eval₂ F.subtype x P = 0 := by
    have h := minpoly.aeval F x
    rw [Polynomial.aeval_def] at h
    exact h
  have hchar0_F : CharZero F := ⟨fun m n h ↦
    @Nat.cast_injective L _ ‹CharZero L› m n (by simpa using congrArg Subtype.val h)⟩
  have hP_sep : P.Separable := hP_irred.separable
  have hP_deriv_ne : Polynomial.eval₂ F.subtype x P.derivative ≠ 0 := by
    intro h0
    have hdv : P ∣ P.derivative := minpoly.dvd F x (by
      rw [Polynomial.aeval_def]; exact h0)
    have hderiv0 : P.derivative = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdv hne
      have hlt : P.derivative.natDegree < P.natDegree :=
        Polynomial.natDegree_derivative_lt (by
          intro hdeg0
          have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hdeg0
          exact hP_irred.not_isUnit (hP1 ▸ isUnit_one))
      omega
    have hcop : IsCoprime P P.derivative := hP_sep
    rw [hderiv0, isCoprime_zero_right] at hcop
    exact hP_irred.not_isUnit hcop
  have hF'_eq : ∀ z ∈ F', ∃ q : F[X], z = Polynomial.eval₂ F.subtype x q := by
    let imgSub : Subfield L := {
      carrier := Set.range (Polynomial.eval₂ F.subtype x)
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, by simp⟩
      neg_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨-p, by simp⟩
      mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, by simp⟩
      inv_mem' := by
        rintro _ ⟨q, rfl⟩
        by_cases hq0 : Polynomial.eval₂ F.subtype x q = 0
        · rw [hq0, inv_zero]; exact ⟨0, by simp⟩
        · have hndvd : ¬ P ∣ q := fun hdv ↦ by
            obtain ⟨r, rfl⟩ := hdv
            rw [Polynomial.eval₂_mul, hP_eval, zero_mul] at hq0
            exact hq0 rfl
          have hcop : IsCoprime P q := (hP_irred.coprime_iff_not_dvd).mpr hndvd
          obtain ⟨a, b, hab⟩ := hcop
          have hev := congrArg (Polynomial.eval₂ F.subtype x) hab
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP_eval, mul_zero, zero_add,
            Polynomial.eval₂_one] at hev
          refine ⟨b, ?_⟩
          exact eq_inv_of_mul_eq_one_left hev
    }
    have hle : F' ≤ imgSub := Subfield.closure_le.mpr fun z hz ↦ by
      rcases hz with hzF | rfl
      · exact ⟨Polynomial.C ⟨z, hzF⟩, by simp⟩
      · exact ⟨Polynomial.X, by simp⟩
    intro z hz
    obtain ⟨q, hq⟩ := hle hz
    exact ⟨q, hq.symm⟩
  let Dcoeff : F[X] → L := fun q ↦ ∑ i ∈ q.support, D (q.coeff i : L) * x ^ i
  let β : L := -(Dcoeff P) / Polynomial.eval₂ F.subtype x P.derivative
  let Dpoly : F[X] → L := fun q ↦ Dcoeff q + Polynomial.eval₂ F.subtype x q.derivative * β
  have hDcoeff_eq : ∀ (q : F[X]) (N : ℕ), q.support ⊆ Finset.range N →
      Dcoeff q = ∑ i ∈ Finset.range N, D (q.coeff i : L) * x ^ i := by
    intro q N hsub
    dsimp only [Dcoeff]
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi]
    simp [hD.map_zero]
  have hDcoeff_add : ∀ p q : F[X], Dcoeff (p + q) = Dcoeff p + Dcoeff q := by
    intro p q
    let N := max p.natDegree q.natDegree + 2
    have hp : p.support ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
    have hq : q.support ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
    have hpq : (p + q).support ⊆ Finset.range N :=
      Finset.Subset.trans Polynomial.support_add (Finset.union_subset hp hq)
    rw [hDcoeff_eq (p + q) N hpq, hDcoeff_eq p N hp, hDcoeff_eq q N hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_add, Subfield.coe_add, hD.map_add _ (p.coeff i).2 _ (q.coeff i).2, add_mul]
  have hDcoeff_C_mul : ∀ (c : F) (q : F[X]),
      Dcoeff (Polynomial.C c * q) = D (c : L) * Polynomial.eval₂ F.subtype x q + (c : L) * Dcoeff q := by
    intro c q
    let N := q.natDegree + 2
    have hq : q.support ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
    have hcq : (Polynomial.C c * q).support ⊆ Finset.range N := fun i hi ↦
      hq (Polynomial.mem_support_iff.mpr fun h0 ↦
        Polynomial.mem_support_iff.mp hi (by rw [Polynomial.coeff_C_mul, h0, mul_zero]))
    rw [hDcoeff_eq (Polynomial.C c * q) N hcq, hDcoeff_eq q N hq,
      Polynomial.eval₂_eq_sum_range' F.subtype (by omega : q.natDegree < N),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Subfield.coe_mul, hD.map_mul _ c.2 _ (q.coeff i).2]
    change (c.1 * D (q.coeff i).1 + (q.coeff i).1 * D c.1) * x ^ i =
      D c.1 * ((q.coeff i).1 * x ^ i) + c.1 * (D (q.coeff i).1 * x ^ i)
    ring
  have hDcoeff_X_mul : ∀ q : F[X], Dcoeff (Polynomial.X * q) = x * Dcoeff q := by
    intro q
    let N := q.natDegree + 2
    have hq : q.support ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
    have hXq : (Polynomial.X * q).support ⊆ Finset.range (N + 1) := fun i hi ↦ by
      rw [Polynomial.mem_support_iff] at hi
      cases i with
      | zero => simp at hi
      | succ j =>
        rw [Polynomial.coeff_X_mul] at hi
        have hj : j ∈ q.support := Polynomial.mem_support_iff.mpr hi
        exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (hq hj)))
    rw [hDcoeff_eq (Polynomial.X * q) (N + 1) hXq, hDcoeff_eq q N hq,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Polynomial.coeff_X_mul_zero, ZeroMemClass.coe_zero, hD.map_zero, zero_mul, add_zero,
      pow_succ']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_X_mul]
    ring
  have hDcoeff_mul : ∀ p q : F[X],
      Dcoeff (p * q) = Polynomial.eval₂ F.subtype x p * Dcoeff q +
        Polynomial.eval₂ F.subtype x q * Dcoeff p := by
    intro p q
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [add_mul, hDcoeff_add, h₁, h₂, Polynomial.eval₂_add, hDcoeff_add]
      ring
    | monomial n a =>
      induction n with
      | zero =>
        rw [Polynomial.monomial_zero_left, hDcoeff_C_mul]
        have hDC : Dcoeff (Polynomial.C a) = D (a : L) := by
          rw [hDcoeff_eq (Polynomial.C a) 1 (fun i hi ↦ by
            have := Polynomial.mem_support_iff.mp hi
            rw [Polynomial.coeff_C] at this
            split_ifs at this with h0
            · subst h0; exact Finset.mem_range.mpr Nat.zero_lt_one
            · exact (this rfl).elim)]
          simp
        rw [Polynomial.eval₂_C, hDC]
        change D a.1 * Polynomial.eval₂ F.subtype x q + a.1 * Dcoeff q =
          a.1 * Dcoeff q + Polynomial.eval₂ F.subtype x q * D a.1
        ring
      | succ m ihm =>
        have hmon : Polynomial.monomial (m + 1) a = Polynomial.X * Polynomial.monomial m a := by
          ext i
          cases i with
          | zero => simp
          | succ j => simp [Polynomial.coeff_monomial]
        rw [hmon, mul_assoc, hDcoeff_X_mul, ihm, hDcoeff_X_mul, Polynomial.eval₂_mul,
          Polynomial.eval₂_X]
        ring
  have hDpoly_add : ∀ p q : F[X], Dpoly (p + q) = Dpoly p + Dpoly q := by
    intro p q
    dsimp only [Dpoly]
    rw [hDcoeff_add, Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  have hDpoly_mul : ∀ p q : F[X],
      Dpoly (p * q) = Polynomial.eval₂ F.subtype x p * Dpoly q +
        Polynomial.eval₂ F.subtype x q * Dpoly p := by
    intro p q
    dsimp only [Dpoly]
    rw [hDcoeff_mul, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul]
    ring
  have hDpoly_P : Dpoly P = 0 := by
    dsimp only [Dpoly, β]
    field_simp [hP_deriv_ne]
    ring
  have hDpoly_eq_of_eval : ∀ p q : F[X],
      Polynomial.eval₂ F.subtype x p = Polynomial.eval₂ F.subtype x q →
      Dpoly p = Dpoly q := by
    intro p q heq
    have h0 : Polynomial.eval₂ F.subtype x (p - q) = 0 := by
      rw [Polynomial.eval₂_sub, heq, sub_self]
    have hdv : P ∣ p - q := minpoly.dvd F x (by rw [Polynomial.aeval_def]; exact h0)
    obtain ⟨r, hr⟩ := hdv
    have hp : p = q + P * r := eq_add_of_sub_eq' hr
    rw [hp, hDpoly_add, hDpoly_mul, hP_eval, hDpoly_P]
    ring
  let D' : L → L := fun z ↦
    if h : ∃ q : F[X], z = Polynomial.eval₂ F.subtype x q then Dpoly (Classical.choose h) else 0
  have hD'_eval : ∀ q : F[X], D' (Polynomial.eval₂ F.subtype x q) = Dpoly q := fun q ↦ by
    have hex : ∃ q' : F[X], Polynomial.eval₂ F.subtype x q = Polynomial.eval₂ F.subtype x q' :=
      ⟨q, rfl⟩
    dsimp only [D']
    rw [dif_pos hex]
    exact hDpoly_eq_of_eval _ q (Classical.choose_spec hex).symm
  have hD'_F : ∀ y ∈ F, D' y = D y := fun y hy ↦ by
    have h1 : y = Polynomial.eval₂ F.subtype x (Polynomial.C ⟨y, hy⟩) := by simp
    rw [h1, hD'_eval]
    dsimp only [Dpoly]
    rw [Polynomial.derivative_C, Polynomial.eval₂_zero, zero_mul, add_zero]
    rw [hDcoeff_eq (Polynomial.C ⟨y, hy⟩) 1 (fun i hi ↦ by
      have := Polynomial.mem_support_iff.mp hi
      rw [Polynomial.coeff_C] at this
      split_ifs at this with h0
      · subst h0; exact Finset.mem_range.mpr Nat.zero_lt_one
      · exact (this rfl).elim)]
    simp
  refine ⟨D', ?_, hD'_F⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨p, rfl⟩ := hF'_eq u hu
    obtain ⟨q, rfl⟩ := hF'_eq v hv
    rw [← Polynomial.eval₂_add, hD'_eval, hD'_eval, hD'_eval, hDpoly_add]
  · intro u hu v hv
    obtain ⟨p, rfl⟩ := hF'_eq u hu
    obtain ⟨q, rfl⟩ := hF'_eq v hv
    rw [← Polynomial.eval₂_mul, hD'_eval, hD'_eval, hD'_eval, hDpoly_mul]
  · intro c hc
    rw [hD'_F c (hKF hc), hD.map_const c hc]

private lemma isAlgebraic_of_nondeg_poly_roots {L : Type*} [Field L] [CharZero L]
    (K : Subfield L) {r : ℕ} (f : Fin r → MvPolynomial (Fin r) K) (α : Fin r → L)
    (hf : ∀ i : Fin r, MvPolynomial.eval₂ K.subtype α (f i) = 0)
    (hdet : (Matrix.of fun i j : Fin r ↦
      MvPolynomial.eval₂ K.subtype α (MvPolynomial.pderiv j (f i))).det ≠ 0) :
    ∀ j : Fin r, IsAlgebraic K (α j) := by
  classical
  let φ (S' : Finset (Fin r)) : MvPolynomial S' K →+* L :=
    MvPolynomial.eval₂Hom K.subtype (fun i ↦ α i.1)
  let cands : Finset (Finset (Fin r)) :=
    (Finset.univ : Finset (Finset (Fin r))).filter (fun S' ↦ Function.Injective (φ S'))
  have h_empty_mem : (∅ : Finset (Fin r)) ∈ cands := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp : φ ∅ = K.subtype.comp (MvPolynomial.isEmptyRingEquiv K (∅ : Finset (Fin r))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [φ, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        have hce : (MvPolynomial.isEmptyRingEquiv K (∅ : Finset (Fin r))) (MvPolynomial.C c) = c := by
          rw [← MvPolynomial.algebraMap_eq]
          exact (MvPolynomial.isEmptyAlgEquiv K (∅ : Finset (Fin r))).commutes c
        rw [hce]
      · intro i; exact (Finset.notMem_empty i.1 i.2).elim
    rw [hcomp]
    exact Subtype.val_injective.comp (RingEquiv.injective _)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, h_empty_mem⟩
  have hS_inj : Function.Injective (φ S) := (Finset.mem_filter.mp hS_mem).2
  let K_S : Subfield L := Subfield.closure ((K : Set L) ∪ Set.image α (S : Set (Fin r)))
  have hK_le_KS : K ≤ K_S := fun x hx ↦
    Subfield.subset_closure (show x ∈ (K : Set L) ∪ Set.image α (S : Set (Fin r)) from Or.inl hx)
  have hφS_mem : ∀ p : MvPolynomial S K, φ S p ∈ K_S := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show φ S (MvPolynomial.C c) = (c : L) by simp [φ]]
      exact hK_le_KS c.2
    | add p q hp hq => rw [map_add]; exact K_S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine K_S.mul_mem hp ?_
      rw [show φ S (MvPolynomial.X i) = α i.1 by simp [φ]]
      exact Subfield.subset_closure
        (show α i.1 ∈ (K : Set L) ∪ Set.image α (S : Set (Fin r)) from Or.inr ⟨i.1, i.2, rfl⟩)
  have hKS_frac : ∀ z ∈ K_S, ∃ u v : MvPolynomial S K, v ≠ 0 ∧ z = φ S u / φ S v := by
    let fracSub : Subfield L := {
      carrier := {z : L | ∃ u v : MvPolynomial S K, v ≠ 0 ∧ z = φ S u / φ S v}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        have h1 : φ S v₁ ≠ 0 := fun h ↦ hv₁ (hS_inj (h.trans (map_zero _).symm))
        have h2 : φ S v₂ ≠ 0 := fun h ↦ hv₂ (hS_inj (h.trans (map_zero _).symm))
        refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
        simp only [map_add, map_mul]
        field_simp [h1, h2]
      neg_mem' := by
        rintro _ ⟨u, v, hv, rfl⟩
        exact ⟨-u, v, hv, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
        simp only [map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨u, v, hv, rfl⟩
        by_cases hu : u = 0
        · rw [hu, map_zero, zero_div, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨v, u, hu, by simp [inv_div]⟩
    }
    have hle : K_S ≤ fracSub := Subfield.closure_le.mpr fun z hz ↦ by
      rcases hz with hzK | ⟨j, hjS, rfl⟩
      · exact ⟨MvPolynomial.C ⟨z, hzK⟩, 1, one_ne_zero, by simp [φ]⟩
      · exact ⟨MvPolynomial.X ⟨j, hjS⟩, 1, one_ne_zero, by simp [φ]⟩
    exact fun z hz ↦ hle hz
  have hα_alg_KS : ∀ j : Fin r, IsAlgebraic K_S (α j) := by
    intro j
    by_cases hj : j ∈ S
    · have hj_mem : α j ∈ K_S :=
        Subfield.subset_closure
          (show α j ∈ (K : Set L) ∪ Set.image α (S : Set (Fin r)) from Or.inr ⟨j, hj, rfl⟩)
      refine ⟨Polynomial.X - Polynomial.C ⟨α j, hj_mem⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self _
    · let S' := insert j S
      have hcard : S.card < S'.card := by
        rw [Finset.card_insert_of_notMem hj]; exact Nat.lt_succ_self _
      have hnot_inj : ¬ Function.Injective (φ S') := fun hinj ↦ by
        have hmem : S' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩
        have hle := hS_max S' hmem
        omega
      have hex_ker : ∃ p : MvPolynomial S' K, p ≠ 0 ∧ φ S' p = 0 := by
        by_contra hall
        push Not at hall
        exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun p hp ↦ by
          by_contra hp0; exact hall p hp0 hp)
      obtain ⟨p, hp0, hφp⟩ := hex_ker
      let split : MvPolynomial S' K →+* (MvPolynomial S K)[X] :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun x ↦
          if hx : x.1 = j then Polynomial.X
          else Polynomial.C (MvPolynomial.X ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      let unsplit : (MvPolynomial S K)[X] →+* MvPolynomial S' K :=
        Polynomial.eval₂RingHom
          (MvPolynomial.rename fun x : S ↦ (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : S')).toRingHom
          (MvPolynomial.X ⟨j, Finset.mem_insert_self j S⟩)
      have hcomp_id : unsplit.comp split = RingHom.id (MvPolynomial S' K) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [split, unsplit]
        · intro x
          simp only [RingHom.comp_apply, RingHom.id_apply, split, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_X]
          split_ifs with hx
          · simp only [unsplit, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            congr 1; exact Subtype.ext hx.symm
          · simp [unsplit]
      have hsp0 : split p ≠ 0 := fun h0 ↦ hp0 (by
        have := congrArg unsplit h0
        rw [map_zero] at this
        have hid := RingHom.congr_fun hcomp_id p
        simpa using hid.symm.trans this)
      have hev_split : Polynomial.eval₂ (φ S) (α j) (split p) = φ S' p := by
        clear hp0 hφp hsp0
        induction p using MvPolynomial.induction_on with
        | C c => simp [split, φ]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a x ha =>
          rw [map_mul, map_mul, Polynomial.eval₂_mul, ha]
          congr 1
          simp only [split, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, φ]
          split_ifs with hx
          · rw [Polynomial.eval₂_X, hx]
          · simp
      let toKS : MvPolynomial S K →+* K_S := (φ S).codRestrict K_S.toSubring hφS_mem
      have htoKS_inj : Function.Injective toKS := fun a b hab ↦
        hS_inj (congrArg Subtype.val hab)
      let Q : K_S[X] := (split p).map toKS
      have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff htoKS_inj).mpr hsp0
      refine ⟨Q, hQ0, ?_⟩
      change Polynomial.eval₂ K_S.subtype (α j) Q = 0
      rw [Polynomial.eval₂_map]
      have hcomp_sub : K_S.subtype.comp toKS = φ S := rfl
      rw [hcomp_sub, hev_split, hφp]
  by_cases hS_empty : S = ∅
  · subst hS_empty
    have hKS_eq : K_S = K := by
      dsimp only [K_S]
      simp [Subfield.closure_eq]
    intro j
    obtain ⟨Q, hQ0, hQev⟩ := hα_alg_KS j
    let eK : K_S ≃+* K := RingEquiv.subfieldCongr hKS_eq
    refine ⟨Q.map eK.toRingHom, (Polynomial.map_ne_zero_iff eK.injective).mpr hQ0, ?_⟩
    change Polynomial.eval₂ K.subtype (α j) (Q.map eK.toRingHom) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : K.subtype.comp eK.toRingHom = K_S.subtype := by
      ext x; rfl
    rw [hcomp]
    exact hQev
  · exfalso
    obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let s₀_sub : S := ⟨s₀, hs₀⟩
    let D₀ : L → L := fun z ↦
      if h : ∃ u v : MvPolynomial S K, v ≠ 0 ∧ z = φ S u / φ S v then
        let u := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h)
        (φ S v * φ S (MvPolynomial.pderiv s₀_sub u) -
          φ S u * φ S (MvPolynomial.pderiv s₀_sub v)) / (φ S v) ^ 2
      else 0
    have hD₀_wd : ∀ (u₁ v₁ u₂ v₂ : MvPolynomial S K), v₁ ≠ 0 → v₂ ≠ 0 →
        φ S u₁ / φ S v₁ = φ S u₂ / φ S v₂ →
        (φ S v₁ * φ S (MvPolynomial.pderiv s₀_sub u₁) -
          φ S u₁ * φ S (MvPolynomial.pderiv s₀_sub v₁)) / (φ S v₁) ^ 2 =
        (φ S v₂ * φ S (MvPolynomial.pderiv s₀_sub u₂) -
          φ S u₂ * φ S (MvPolynomial.pderiv s₀_sub v₂)) / (φ S v₂) ^ 2 := by
      intro u₁ v₁ u₂ v₂ hv₁ hv₂ heq
      have hfv₁ : φ S v₁ ≠ 0 := fun h ↦ hv₁ (hS_inj (h.trans (map_zero _).symm))
      have hfv₂ : φ S v₂ ≠ 0 := fun h ↦ hv₂ (hS_inj (h.trans (map_zero _).symm))
      have hcross_L : φ S (u₁ * v₂) = φ S (u₂ * v₁) := by
        rw [map_mul, map_mul]
        exact (div_eq_div_iff hfv₁ hfv₂).mp heq
      have hcross : u₁ * v₂ = u₂ * v₁ := hS_inj hcross_L
      have hpd := congrArg (fun p ↦ φ S (MvPolynomial.pderiv s₀_sub p)) hcross
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul] at hpd
      have hcr : φ S u₁ * φ S v₂ = φ S u₂ * φ S v₁ := by
        simpa [map_mul] using hcross_L
      field_simp [hfv₁, hfv₂]
      linear_combination (φ S v₁ * φ S v₂) * hpd -
        (φ S v₂ * φ S (MvPolynomial.pderiv s₀_sub v₁) +
          φ S v₁ * φ S (MvPolynomial.pderiv s₀_sub v₂)) * hcr
    have hD₀_frac : ∀ (u v : MvPolynomial S K), v ≠ 0 →
        D₀ (φ S u / φ S v) =
          (φ S v * φ S (MvPolynomial.pderiv s₀_sub u) -
            φ S u * φ S (MvPolynomial.pderiv s₀_sub v)) / (φ S v) ^ 2 := by
      intro u v hv
      have hex : ∃ u' v' : MvPolynomial S K, v' ≠ 0 ∧ φ S u / φ S v = φ S u' / φ S v' :=
        ⟨u, v, hv, rfl⟩
      dsimp only [D₀]
      rw [dif_pos hex]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      exact hD₀_wd _ _ u v hspec.1 hv hspec.2.symm
    have hD₀ : IsSubfieldDeriv K K_S D₀ := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨u₁, v₁, hv₁, rfl⟩ := hKS_frac x hx
        obtain ⟨u₂, v₂, hv₂, rfl⟩ := hKS_frac y hy
        have hfv₁ : φ S v₁ ≠ 0 := fun h ↦ hv₁ (hS_inj (h.trans (map_zero _).symm))
        have hfv₂ : φ S v₂ ≠ 0 := fun h ↦ hv₂ (hS_inj (h.trans (map_zero _).symm))
        have hsum : φ S u₁ / φ S v₁ + φ S u₂ / φ S v₂ =
            φ S (u₁ * v₂ + u₂ * v₁) / φ S (v₁ * v₂) := by
          simp only [map_add, map_mul]; field_simp [hfv₁, hfv₂]
        rw [hsum, hD₀_frac _ _ (mul_ne_zero hv₁ hv₂), hD₀_frac u₁ v₁ hv₁, hD₀_frac u₂ v₂ hv₂]
        simp only [map_add, MvPolynomial.pderiv_mul, map_mul]
        field_simp [hfv₁, hfv₂]
        ring
      · intro x hx y hy
        obtain ⟨u₁, v₁, hv₁, rfl⟩ := hKS_frac x hx
        obtain ⟨u₂, v₂, hv₂, rfl⟩ := hKS_frac y hy
        have hfv₁ : φ S v₁ ≠ 0 := fun h ↦ hv₁ (hS_inj (h.trans (map_zero _).symm))
        have hfv₂ : φ S v₂ ≠ 0 := fun h ↦ hv₂ (hS_inj (h.trans (map_zero _).symm))
        have hprod : φ S u₁ / φ S v₁ * (φ S u₂ / φ S v₂) =
            φ S (u₁ * u₂) / φ S (v₁ * v₂) := by
          simp only [map_mul, div_mul_div_comm]
        rw [hprod, hD₀_frac _ _ (mul_ne_zero hv₁ hv₂), hD₀_frac u₁ v₁ hv₁, hD₀_frac u₂ v₂ hv₂]
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
        field_simp [hfv₁, hfv₂]
        ring
      · intro c hc
        have h1 : c = φ S (MvPolynomial.C ⟨c, hc⟩) / φ S 1 := by simp [φ]
        rw [h1, hD₀_frac _ 1 one_ne_zero]
        simp
    have hD₀_s₀ : D₀ (α s₀) = 1 := by
      have h1 : α s₀ = φ S (MvPolynomial.X s₀_sub) / φ S 1 := by simp [φ, s₀_sub]
      rw [h1, hD₀_frac _ 1 one_ne_zero]
      simp [MvPolynomial.pderiv_X]
    have hext : ∀ m : ℕ, m ≤ r →
        ∃ (E : Subfield L) (D : L → L),
          K_S ≤ E ∧ (∀ j : Fin r, j.1 < m → α j ∈ E) ∧
          IsSubfieldDeriv K E D ∧ ∀ y ∈ K_S, D y = D₀ y := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨K_S, D₀, le_rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim, hD₀, fun _ _ ↦ rfl⟩
      | succ m ih =>
        intro hm
        obtain ⟨E, D, hKS_E, hmem_E, hD_E, hD_agree⟩ := ih (Nat.le_of_succ_le hm)
        let jm : Fin r := ⟨m, hm⟩
        have hα_alg_E : IsAlgebraic E (α jm) := by
          obtain ⟨Q, hQ0, hQev⟩ := hα_alg_KS jm
          let incl : K_S →+* E := Subfield.inclusion hKS_E
          have hincl_inj : Function.Injective incl := fun a b h ↦
            Subtype.ext (congrArg (Subtype.val : E → L) h)
          refine ⟨Q.map incl, (Polynomial.map_ne_zero_iff hincl_inj).mpr hQ0, ?_⟩
          change Polynomial.eval₂ E.subtype (α jm) (Q.map incl) = 0
          rw [Polynomial.eval₂_map]
          have hcomp : E.subtype.comp incl = K_S.subtype := rfl
          rw [hcomp]
          exact hQev
        obtain ⟨D', hD', hD'_agree⟩ :=
          extend_subfieldDeriv_simple_alg (hK_le_KS.trans hKS_E) hD_E hα_alg_E
        let E' := Subfield.closure ((E : Set L) ∪ {α jm})
        have hE_E' : E ≤ E' := fun z hz ↦ Subfield.subset_closure (Or.inl hz)
        refine ⟨E', D', hKS_E.trans hE_E', ?_, hD', fun y hy ↦ (hD'_agree y (hKS_E hy)).trans (hD_agree y hy)⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hE_E' (hmem_E j hlt)
        · have hj_eq : j = jm := Fin.ext heq
          rw [hj_eq]
          exact Subfield.subset_closure (Or.inr rfl)
    obtain ⟨E, D, hKS_E, hα_E, hD_E, hD_agree⟩ := hext r le_rfl
    let Jmat : Matrix (Fin r) (Fin r) L :=
      Matrix.of fun i j ↦ MvPolynomial.eval₂ K.subtype α (MvPolynomial.pderiv j (f i))
    let vec : Fin r → L := fun j ↦ D (α j)
    have hmul0 : Jmat.mulVec vec = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Jmat, Matrix.of_apply, vec, Pi.zero_apply]
      have hchain := (isSubfieldDeriv_eval₂ (hK_le_KS.trans hKS_E) hD_E α
        (fun j ↦ hα_E j j.2) (f i)).2
      rw [hf i, hD_E.map_zero] at hchain
      exact hchain.symm
    have hadj0 : (Jmat.adjugate * Jmat).mulVec vec = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj0
    have hs0_eq := congrFun hadj0 s₀
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec] at hs0_eq
    have hDs₀ : D (α s₀) = 1 := by
      have hs₀_mem : α s₀ ∈ K_S :=
        Subfield.subset_closure
          (show α s₀ ∈ (K : Set L) ∪ Set.image α (S : Set (Fin r)) from Or.inr ⟨s₀, hs₀, rfl⟩)
      rw [hD_agree (α s₀) hs₀_mem, hD₀_s₀]
    rw [hDs₀, mul_one] at hs0_eq
    exact hdet hs0_eq

/-- **Multivariable Cramer-Bourbaki Hensel Lifting for `AlgPowSer k d`** in characteristic `0`:
any square polynomial system `f` over `AlgPowSer k d` at an approximate solution `a₀` whose
Jacobian determinant `Δ` is nonzero and whose residuals lie in `(Δ^2) * m^K` (`K > 0`) lifts
to an exact solution `b : Fin r → AlgPowSer k d` with `b j - a₀ j ∈ m^K`. -/
theorem exists_algPowSer_mvPolynomial_eval_eq_zero_of_det_ne_zero
    {k : Type*} [Field k] [CharZero k] {d r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) (AlgPowSer k d))
    (a₀ : Fin r → AlgPowSer k d)
    {K : ℕ} (hK : 0 < K)
    (hdet : (jacobiMatrixAt f a₀).det ≠ 0)
    (hf : ∀ i : Fin r, MvPolynomial.eval a₀ (f i) ∈
      Ideal.span {(jacobiMatrixAt f a₀).det ^ 2} * maximalIdeal (AlgPowSer k d) ^ K) :
    ∃ b : Fin r → AlgPowSer k d,
      (∀ i : Fin r, MvPolynomial.eval b (f i) = 0) ∧
      (∀ j : Fin r, b j - a₀ j ∈ maximalIdeal (AlgPowSer k d) ^ K) := by
  classical
  let A := AlgPowSer k d
  let B := MvPowerSeries (Fin d) k
  let valA : A →+* B := A.toSubring.subtype
  have hvalA_inj : Function.Injective valA := Subtype.val_injective
  let fB : Fin r → MvPolynomial (Fin r) B := fun i ↦ MvPolynomial.map valA (f i)
  let a₀B : Fin r → B := fun j ↦ valA (a₀ j)
  have hjac_eq : ∀ (x : Fin r → A),
      jacobiMatrixAt fB (fun j ↦ valA (x j)) = valA.mapMatrix (jacobiMatrixAt f x) := fun x ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [jacobiMatrixAt_apply, fB, RingHom.mapMatrix_apply, Matrix.map_apply,
      MvPolynomial.pderiv_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.id_comp]
    exact (MvPolynomial.hom_eval₂ (MvPolynomial.pderiv j (f i)) (RingHom.id A) valA x).symm
  have hdetB_eq : (jacobiMatrixAt fB a₀B).det = valA (jacobiMatrixAt f a₀).det := by
    rw [hjac_eq a₀, ← RingHom.map_det]
  have hdetB_ne : (jacobiMatrixAt fB a₀B).det ≠ 0 := by
    rw [hdetB_eq]
    exact fun h0 ↦ hdet (hvalA_inj (h0.trans (map_zero valA).symm))
  have hfB : ∀ i : Fin r, MvPolynomial.eval a₀B (fB i) ∈
      Ideal.span {(jacobiMatrixAt fB a₀B).det ^ 2} * maximalIdeal B ^ K := fun i ↦ by
    obtain ⟨w, hw_mem, hw_eq⟩ := Ideal.mem_span_singleton_mul.mp (hf i)
    have hw_B : valA w ∈ maximalIdeal B ^ K :=
      (mem_maximalIdeal_pow_iff_mvPowerSeries k d K w).mp hw_mem
    have hev_eq : MvPolynomial.eval a₀B (fB i) = valA (MvPolynomial.eval a₀ (f i)) := by
      simp only [fB, a₀B, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
        RingHom.id_comp]
      exact (MvPolynomial.hom_eval₂ (f i) (RingHom.id A) valA a₀).symm
    rw [hev_eq, ← hw_eq, map_mul, map_pow, ← hdetB_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hw_B
  obtain ⟨bB, hbB_sol, hbB_sub, hbB_det⟩ :=
    exists_mvPowerSeries_hensel_lift fB a₀B hK hdetB_ne hfB
  let R₀ := MvPolynomial (Fin d) k
  let K₀ := FractionRing R₀
  let L := FractionRing B
  let _ : Algebra K₀ L := (polyFracToPSFrac k d).toAlgebra
  have hchar0_B : CharZero B :=
    charZero_of_injective_ringHom (f := MvPowerSeries.C (σ := Fin d) (R := k))
      MvPowerSeries.C_injective
  have _ : CharZero L :=
    charZero_of_injective_ringHom (f := algebraMap B L) (IsFractionRing.injective B L)
  let K_alg : Subfield L := {
    carrier := {z : L | IsIntegral K₀ z}
    zero_mem' := isIntegral_zero
    one_mem' := isIntegral_one
    add_mem' := fun hx hy ↦ hx.add hy
    neg_mem' := fun hx ↦ hx.neg
    mul_mem' := fun hx hy ↦ hx.mul hy
    inv_mem' := fun {x} hx ↦ by
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero]; exact isIntegral_zero
      · exact isIntegral_inv_of_isIntegral_field hx0 hx
  }
  let toK : A →+* K_alg := {
    toFun := fun a ↦ ⟨algebraMap B L (a : B), isIntegral_frac_of_isAlgebraic a.2⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun x y ↦ Subtype.ext (by simp)
    map_zero' := Subtype.ext (by simp)
    map_add' := fun x y ↦ Subtype.ext (by simp)
  }
  have htoK_comp : K_alg.subtype.comp toK = (algebraMap B L).comp valA := rfl
  let fK : Fin r → MvPolynomial (Fin r) K_alg := fun i ↦ MvPolynomial.map toK (f i)
  let α : Fin r → L := fun j ↦ algebraMap B L (bB j)
  have hev_K : ∀ p : MvPolynomial (Fin r) A,
      MvPolynomial.eval₂ K_alg.subtype α (MvPolynomial.map toK p) =
        algebraMap B L (MvPolynomial.eval bB (MvPolynomial.map valA p)) := fun p ↦ by
    rw [MvPolynomial.eval₂_map, htoK_comp]
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    exact (MvPolynomial.hom_eval₂ p valA (algebraMap B L) bB).symm
  have hfK_zero : ∀ i : Fin r, MvPolynomial.eval₂ K_alg.subtype α (fK i) = 0 := fun i ↦ by
    dsimp only [fK]
    rw [hev_K (f i), hbB_sol i, map_zero]
  have hdetK_ne : (Matrix.of fun i j : Fin r ↦
      MvPolynomial.eval₂ K_alg.subtype α (MvPolynomial.pderiv j (fK i))).det ≠ 0 := by
    have hmat : (Matrix.of fun i j : Fin r ↦
        MvPolynomial.eval₂ K_alg.subtype α (MvPolynomial.pderiv j (fK i))) =
        (algebraMap B L).mapMatrix (jacobiMatrixAt fB bB) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        jacobiMatrixAt_apply, fK, fB, MvPolynomial.pderiv_map]
      exact hev_K (MvPolynomial.pderiv j (f i))
    rw [hmat, ← RingHom.map_det]
    exact fun h0 ↦ hbB_det (IsFractionRing.injective B L (h0.trans (map_zero _).symm))
  have hα_alg : ∀ j : Fin r, IsAlgebraic K_alg (α j) :=
    isAlgebraic_of_nondeg_poly_roots K_alg fK α hfK_zero hdetK_ne
  have hbB_mem_A : ∀ j : Fin r, bB j ∈ A := fun j ↦ by
    have h_int_K : IsIntegral K_alg (α j) := (hα_alg j).isIntegral
    have h_int_K0 : IsIntegral K₀ (α j) := by
      obtain ⟨Q, hQ_monic, hQ_ev⟩ := h_int_K
      let Icl : Subalgebra K₀ L := integralClosure K₀ L
      let toIcl : K_alg →+* Icl := {
        toFun := fun c ↦ ⟨c.1, c.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
      }
      have hα_int_Icl : IsIntegral Icl (α j) := by
        refine ⟨Q.map toIcl, hQ_monic.map toIcl, ?_⟩
        change Polynomial.eval₂ Icl.val.toRingHom (α j) (Q.map toIcl) = 0
        rw [Polynomial.eval₂_map]
        have hcomp : Icl.val.toRingHom.comp toIcl = K_alg.subtype := rfl
        rw [hcomp]
        exact hQ_ev
      exact isIntegral_trans (R := K₀) (A := Icl) (α j) hα_int_Icl
    rw [mem_algPowSer_iff]
    exact isAlgebraic_of_isIntegral_frac h_int_K0
  let b : Fin r → A := fun j ↦ ⟨bB j, hbB_mem_A j⟩
  refine ⟨b, fun i ↦ ?_, fun j ↦ ?_⟩
  · apply hvalA_inj
    rw [map_zero]
    have hev_eq : valA (MvPolynomial.eval b (f i)) = MvPolynomial.eval bB (fB i) := by
      simp only [fB, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
        RingHom.id_comp]
      exact MvPolynomial.hom_eval₂ (f i) (RingHom.id A) valA b
    exact hev_eq.trans (hbB_sol i)
  · rw [mem_maximalIdeal_pow_iff_mvPowerSeries]
    exact hbB_sub j

end MultivariableHensel

end BigCohenMacaulay

/-
# Characteristic-0 Triangular Jacobian Reduction

Given an injective ring homomorphism `val : R₀ →+* B` from a characteristic-`0` Noetherian
integral domain `R₀` to an integral domain `B`, and a point `y : Fin n → B`, let
`P = RingHom.ker (MvPolynomial.eval₂Hom val y)`.
By extracting a maximal algebraically independent subset of variables over `FractionRing R₀` and
successively taking minimal polynomials, we produce a lower-triangular system `h : Fin r →
MvPolynomial (Fin n) R₀` inside `P` with nonvanishing diagonal Jacobian entries modulo `P` that
generates `P` up to a single multiplier `s ∉ P`.
-/


namespace BigCohenMacaulay

section JacobianReduction

open MvPolynomial
open scoped IntermediateField

private lemma pderiv_rename_eq_zero_of_notMem {R σ τ : Type*} [CommRing R]
    {f : σ → τ} (v : τ) (hv : v ∉ Set.range f) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv v (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp, smul_zero, add_zero,
      MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨i, h⟩ hv),
      smul_zero]

private lemma pderiv_eval₂_poly_of_pderiv_eq_zero {R σ : Type*} [CommRing R]
    (v : σ) (Q : Polynomial (MvPolynomial σ R))
    (hQ : ∀ i : ℕ, MvPolynomial.pderiv v (Q.coeff i) = 0) :
    MvPolynomial.pderiv v (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) := by
  classical
  have hQsum : Q = ∑ i ∈ Q.support, Polynomial.C (Q.coeff i) * Polynomial.X ^ i :=
    Q.as_sum_support_C_mul_X_pow
  have hL : MvPolynomial.pderiv v
      (Q.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v)) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz, hQ i, smul_zero, add_zero, smul_eq_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  have hR : Q.derivative.eval₂ (RingHom.id (MvPolynomial σ R)) (MvPolynomial.X v) =
      ∑ i ∈ Q.support,
        Q.coeff i * ((i : MvPolynomial σ R) * (MvPolynomial.X v) ^ (i - 1)) := by
    conv_lhs =>
      rw [hQsum, Polynomial.derivative_sum, ← Polynomial.coe_eval₂RingHom, map_sum,
        Polynomial.coe_eval₂RingHom]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, map_natCast]
  exact hL.trans hR.symm

private lemma clearDenom_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (p : MvPolynomial σ K) :
    ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * p := by
  classical
  have hcoef : ∀ α : p.support, ∃ u v : A, ι v ≠ 0 ∧ p.coeff α.1 = ι u / ι v :=
    fun α ↦ hsurj (p.coeff α.1)
  choose u den hden_ne hcoeff_eq using hcoef
  let V : A := ∏ α : p.support, den α
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro α _
    exact hden_ne α
  let q : MvPolynomial σ A := ∑ α : p.support,
    MvPolynomial.monomial α.1 (u α * ∏ β ∈ Finset.univ.erase α, den β)
  refine ⟨V, q, hV_ne, ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  by_cases hα : α ∈ p.support
  · let α₀ : p.support := ⟨α, hα⟩
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α₀]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, map_mul, map_prod, α₀]
      dsimp only [V]
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun β ↦ ι (den β))
        (Finset.mem_univ ⟨α, hα⟩), hcoeff_eq ⟨α, hα⟩]
      have hd : ι (den ⟨α, hα⟩) ≠ 0 := hden_ne ⟨α, hα⟩
      field_simp [hd]
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hβα (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α₀))
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    dsimp only [q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero, map_zero]
    intro β _
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hα (h ▸ β.2))

private lemma clearDenom_poly_mvPolynomial {A K σ : Type*} [CommRing A]
    [Field K] (ι : A →+* K)
    (hsurj : ∀ c : K, ∃ u v : A, ι v ≠ 0 ∧ c = ι u / ι v)
    (Q : Polynomial (MvPolynomial σ K)) :
    ∃ (v : A) (Q₀ : Polynomial (MvPolynomial σ A)),
      ι v ≠ 0 ∧
      Q₀.map (MvPolynomial.map ι) = Polynomial.C (MvPolynomial.C (ι v)) * Q := by
  classical
  have hterm : ∀ i : Q.support, ∃ (v : A) (q : MvPolynomial σ A),
      ι v ≠ 0 ∧ MvPolynomial.map ι q = MvPolynomial.C (ι v) * Q.coeff i.1 :=
    fun i ↦ clearDenom_mvPolynomial ι hsurj (Q.coeff i.1)
  choose den q_coeff hden_ne hq_eq using hterm
  let V : A := ∏ i : Q.support, den i
  have hV_ne : ι V ≠ 0 := by
    dsimp only [V]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro i _
    exact hden_ne i
  let Q₀ : Polynomial (MvPolynomial σ A) := ∑ i : Q.support,
    Polynomial.monomial i.1
      (MvPolynomial.C (∏ j ∈ Finset.univ.erase i, den j) * q_coeff i)
  refine ⟨V, Q₀, hV_ne, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hi : i ∈ Q.support
  · let i₀ : Q.support := ⟨i, hi⟩
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, map_mul,
        MvPolynomial.map_C, hq_eq i₀, i₀]
      dsimp only [V]
      rw [← mul_assoc, ← MvPolynomial.C_mul, map_prod, map_prod,
        Finset.prod_erase_mul Finset.univ (fun j ↦ ι (den j)) (Finset.mem_univ ⟨i, hi⟩)]
    · intro j _ hji
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      exact fun h ↦ False.elim (hji (Subtype.ext h))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i₀))
  · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
    dsimp only [Q₀]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ False.elim (hi (h ▸ j.2))

private lemma exists_poly_lift_to_fin_mvPolynomial {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j))
    (k : ℕ) (hk : k ≤ r) :
    let F := IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
    let ev : MvPolynomial (Fin k) K →ₐ[K] L :=
      MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
    ∀ x : F, ∃ p : MvPolynomial (Fin k) K, ev p = x.1 := by
  intro F ev x
  have hSub : F.toSubalgebra = Algebra.adjoin K (Set.image α {a : Fin r | a.1 < k}) := by
    refine IntermediateField.adjoin_toSubalgebra_of_isAlgebraic ?_
    rintro _ ⟨a, _, rfl⟩
    exact hAlg a
  have hrange : Set.image α {a : Fin r | a.1 < k} =
      Set.range (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩
  have hx_mem : x.1 ∈ ev.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, ← hrange, ← hSub]
    exact x.2
  exact hx_mem

private lemma finPoly_eq_range_embed_eval {K : Type*} [CommRing K] (j : ℕ) :
    ∀ p : MvPolynomial (Fin (j + 1)) K,
      ∃ P : Polynomial (MvPolynomial (Fin j) K),
        p = P.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
          (MvPolynomial.X (Fin.last j)) := by
  intro p
  let e : MvPolynomial (Fin (j + 1)) K →+* Polynomial (MvPolynomial (Fin j) K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (Fin.lastCases Polynomial.X (fun k ↦ Polynomial.C (MvPolynomial.X k)))
  refine ⟨e p, ?_⟩
  have hcomp :
      (Polynomial.eval₂RingHom (MvPolynomial.rename Fin.castSucc).toRingHom
        (MvPolynomial.X (Fin.last j))).comp e =
      RingHom.id (MvPolynomial (Fin (j + 1)) K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro i
      cases i using Fin.lastCases with
      | last => simp [e]
      | cast k => simp [e]
  exact (congrFun (congrArg DFunLike.coe hcomp) p).symm

private lemma extract_max_alg_basis
    {R₀ L : Type*} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [Field L] {n : ℕ}
    (toL : MvPolynomial (Fin n) R₀ →+* L)
    (hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀))) :
    ∃ (S : Finset (Fin n)) (r : ℕ) (μ : Fin r ↪ Fin n) (K_S : Subfield L)
      (ιS : MvPolynomial S R₀ →+* K_S),
      (∀ j : Fin r, μ j ∉ S) ∧
      (∀ u : MvPolynomial S R₀, (ιS u : L) = toL (MvPolynomial.rename Subtype.val u)) ∧
      Function.Injective ιS ∧
      (∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v) ∧
      (∀ j : Fin r, IsAlgebraic K_S (toL (MvPolynomial.X (μ j)))) ∧
      (∀ i : Fin n, i ∉ S → ∃ j : Fin r, μ j = i) := by
  classical
  let K₀ := FractionRing R₀
  let toK : K₀ →+* L := IsFractionRing.lift hC_inj
  have htoK_inj : Function.Injective toK := toK.injective
  let φK (S' : Finset (Fin n)) : MvPolynomial S' K₀ →+* L :=
    MvPolynomial.eval₂Hom toK (fun i ↦ toL (MvPolynomial.X i.1))
  let cands : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun S' ↦ Function.Injective (φK S'))
  have h_empty_mem : (∅ : Finset (Fin n)) ∈ cands := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp : φK ∅ =
        toK.comp (MvPolynomial.isEmptyRingEquiv K₀ (∅ : Finset (Fin n))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [φK, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        have hce : (MvPolynomial.isEmptyRingEquiv K₀ (∅ : Finset (Fin n))) (MvPolynomial.C c) = c := by
          rw [← MvPolynomial.algebraMap_eq]
          exact (MvPolynomial.isEmptyAlgEquiv K₀ (∅ : Finset (Fin n))).commutes c
        rw [hce]
      · intro i; exact (Finset.notMem_empty i.1 i.2).elim
    rw [hcomp]
    exact htoK_inj.comp (RingEquiv.injective _)
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, h_empty_mem⟩
  have hS_inj : Function.Injective (φK S) := (Finset.mem_filter.mp hS_mem).2
  let φS : MvPolynomial S R₀ →+* L :=
    toL.comp (MvPolynomial.rename (Subtype.val : S → Fin n)).toRingHom
  have hφS_factor : φS = (φK S).comp (MvPolynomial.map (algebraMap R₀ K₀)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φS, φK, toK, IsFractionRing.lift_algebraMap]
    · intro i; simp [φS, φK]
  have hφS_inj : Function.Injective φS := by
    rw [hφS_factor]
    exact hS_inj.comp (MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K₀))
  let K_S : Subfield L :=
    { carrier := {x : L | ∃ u v : MvPolynomial S R₀, φS v ≠ 0 ∧ x = φS u / φS v}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, v₁ * v₂, by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂,
          by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hv₁ hv₂,
          mul_comm (φS v₁) (φS u₂)]
      neg_mem' := by
        rintro _ ⟨u, v, hv, rfl⟩
        exact ⟨-u, v, hv, by rw [map_neg, neg_div]⟩
      inv_mem' := by
        rintro x ⟨u, v, hv, rfl⟩
        by_cases hu : φS u = 0
        · refine ⟨0, 1, by simp, ?_⟩; simp [hu]
        · exact ⟨v, u, hu, by rw [inv_div]⟩ }
  let ιS : MvPolynomial S R₀ →+* K_S :=
    RingHom.codRestrict φS K_S (fun u ↦ ⟨u, 1, by simp, by simp⟩)
  have hιS_inj : Function.Injective ιS := fun x y hxy ↦ hφS_inj (congrArg Subtype.val hxy)
  have hιS_surj :
      ∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v := by
    rintro ⟨x, u, v, hv, rfl⟩
    refine ⟨u, v, fun h0 ↦ hv (congrArg Subtype.val h0), Subtype.ext rfl⟩
  have htoK_mem : ∀ c : K₀, toK c ∈ K_S := fun c ↦ by
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R₀) c
    have hd_ne : algebraMap R₀ K₀ (den : R₀) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors den.2
    have hden_L : φS (MvPolynomial.C (den : R₀)) ≠ 0 := by
      rw [hφS_factor, RingHom.comp_apply, MvPolynomial.map_C]
      change φK S (MvPolynomial.C (algebraMap R₀ K₀ (den : R₀))) ≠ 0
      simp only [φK, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact (map_ne_zero_iff toK htoK_inj).mpr hd_ne
    refine ⟨MvPolynomial.C num, MvPolynomial.C (den : R₀), hden_L, ?_⟩
    rw [eq_div_iff hden_L]
    have h1 := congrArg toK hnd
    rw [map_mul] at h1
    simp only [φS, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, toK, IsFractionRing.lift_algebraMap] at h1 ⊢
    exact h1
  let toKS : K₀ →+* K_S := RingHom.codRestrict toK K_S htoK_mem
  let φKS : MvPolynomial S K₀ →+* K_S :=
    MvPolynomial.eval₂Hom toKS (fun i ↦ ιS (MvPolynomial.X i))
  have hφKS_sub : K_S.subtype.comp φKS = φK S := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φKS, toKS, φK]
    · intro i; simp [φKS, ιS, φS, φK]
  have hφKS_inj : Function.Injective φKS := fun a b hab ↦
    hS_inj (by
      have := congrArg K_S.subtype hab
      change (K_S.subtype.comp φKS) a = (K_S.subtype.comp φKS) b at this
      rwa [hφKS_sub] at this)
  let T : Finset (Fin n) := Finset.univ \ S
  let eT : T ≃ Fin T.card := T.equivFin
  let μ : Fin T.card ↪ Fin n :=
    ⟨fun j ↦ (eT.symm j).1, Subtype.coe_injective.comp eT.symm.injective⟩
  have hμ_notMem : ∀ j : Fin T.card, μ j ∉ S :=
    fun j ↦ (Finset.mem_sdiff.mp (eT.symm j).2).2
  refine ⟨S, T.card, μ, K_S, ιS, hμ_notMem, fun u ↦ rfl, hιS_inj, hιS_surj, ?_, ?_⟩
  · intro j
    let S' : Finset (Fin n) := insert (μ j) S
    have hcard : S.card < S'.card := by
      rw [Finset.card_insert_of_notMem (hμ_notMem j)]; exact Nat.lt_succ_self _
    have hnot_inj : ¬ Function.Injective (φK S') := fun hinj ↦ by
      have hle := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
      omega
    obtain ⟨p, hp0, hp_eval⟩ : ∃ p : MvPolynomial S' K₀, p ≠ 0 ∧ φK S' p = 0 := by
      by_contra hnone; push Not at hnone
      exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun a ha ↦
        by_contra fun ha0 ↦ hnone a ha0 ha)
    let eOpt : Option S ≃ S' :=
      { toFun := fun o ↦ match o with
          | none => ⟨μ j, Finset.mem_insert_self _ _⟩
          | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        invFun := fun i ↦ if h : i.1 = μ j then none
          else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun o ↦ by
          cases o with
          | none => simp
          | some i =>
            have hne : i.1 ≠ μ j := fun h ↦ hμ_notMem j (h ▸ i.2)
            simp [hne]
        right_inv := fun i ↦ by
          by_cases h : i.1 = μ j
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    let ePoly : MvPolynomial S' K₀ ≃ₐ[K₀] Polynomial (MvPolynomial S K₀) :=
      (MvPolynomial.renameEquiv K₀ eOpt.symm).trans (MvPolynomial.optionEquivLeft K₀ S)
    let q : Polynomial K_S := (ePoly p).map φKS
    have hq0 : q ≠ 0 :=
      (Polynomial.map_ne_zero_iff hφKS_inj).mpr ((ePoly.map_ne_zero_iff).mpr hp0)
    refine ⟨q, hq0, ?_⟩
    have hcomp : (Polynomial.aeval (toL (MvPolynomial.X (μ j)))).toRingHom.comp
        ((Polynomial.mapRingHom φKS).comp ePoly.toRingHom) = φK S' := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.C c))) = φK S' (MvPolynomial.C c)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
          MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
        have hc_eq : (K_S.subtype.comp φKS) (MvPolynomial.C c) = φK S (MvPolynomial.C c) :=
          congrFun (congrArg DFunLike.coe hφKS_sub) (MvPolynomial.C c)
        change K_S.subtype (φKS (MvPolynomial.C c)) = φK S' (MvPolynomial.C c)
        exact hc_eq.trans (by simp [φK])
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom]
        change Polynomial.aeval (toL (MvPolynomial.X (μ j)))
          (Polynomial.map φKS (ePoly (MvPolynomial.X i))) = φK S' (MvPolynomial.X i)
        dsimp only [ePoly]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        by_cases hi : i.1 = μ j
        · have he : eOpt.symm i = none := by dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X]
          simp [φK, hi]
        · have he : eOpt.symm i = some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩ := by
            dsimp [eOpt]; simp [hi]
          rw [he, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
          let si : S := ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
          have hxi : (K_S.subtype.comp φKS) (MvPolynomial.X si) = φK S (MvPolynomial.X si) :=
            congrFun (congrArg DFunLike.coe hφKS_sub) _
          exact hxi.trans (by simp [φK, si])
    exact (congrFun (congrArg DFunLike.coe hcomp) p).trans hp_eval
  · intro i hi
    have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    exact ⟨eT ⟨i, hiT⟩, by simp [μ]⟩

private lemma triangular_system_generates_in_field
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (α : Fin r → L) (hAlg : ∀ j : Fin r, IsAlgebraic K (α j)) :
    ∃ (q : (j : Fin r) → Polynomial (MvPolynomial (Fin j.1) K)),
      (∀ j : Fin r, (q j).Monic) ∧
      (∀ j : Fin r,
        (q j).map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom =
          (minpoly (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})) (α j)).map
            (IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom) ∧
      (∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
        MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩) p = 0 →
        p ∈ Ideal.span (Set.range (fun a : Fin k ↦
          let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
          let inj : Fin (a.1 + 1) ↪ Fin k :=
            ⟨fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩,
              fun _ _ hb ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hb)⟩
          MvPolynomial.rename inj
            ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom
              (MvPolynomial.X (Fin.last a.1)))))) := by
  classical
  let F : ℕ → IntermediateField K L := fun k ↦
    IntermediateField.adjoin K (Set.image α {a : Fin r | a.1 < k})
  let ev : (k : ℕ) → k ≤ r → MvPolynomial (Fin k) K →ₐ[K] L := fun k hk ↦
    MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)
  have hev_mem : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K), ev k hk p ∈ F k := by
    intro k hk p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact (F k).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact (F k).add_mem hp hq
    | mul_X p a hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact (F k).mul_mem hp (IntermediateField.subset_adjoin _ _
        ⟨⟨a.1, lt_of_lt_of_le a.isLt hk⟩, a.isLt, rfl⟩)
  let evSub (k : ℕ) (hk : k ≤ r) : MvPolynomial (Fin k) K →ₐ[K] (F k).toSubalgebra :=
    (ev k hk).codRestrict (F k).toSubalgebra (hev_mem k hk)
  have hevSub_surj : ∀ (k : ℕ) (hk : k ≤ r), Function.Surjective (evSub k hk) := by
    intro k hk x
    obtain ⟨p, hp⟩ := exists_poly_lift_to_fin_mvPolynomial α hAlg k hk x
    exact ⟨p, Subtype.ext hp⟩
  have hlift_poly : ∀ j : Fin r, ∃ (q : Polynomial (MvPolynomial (Fin j.1) K)),
      q.Monic ∧
      q.map (evSub j.1 (le_of_lt j.2)).toRingHom = minpoly (F j.1) (α j) := by
    intro j
    let m := minpoly (F j.1) (α j)
    have hm_monic : m.Monic := minpoly.monic (hAlg j).isIntegral.tower_top
    choose c hc using fun i : ℕ ↦ hevSub_surj j.1 (le_of_lt j.2) (m.coeff i)
    let d := m.natDegree
    let q : Polynomial (MvPolynomial (Fin j.1) K) :=
      Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (c i)
    have hq_monic : q.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range d, Polynomial.monomial i (c i)).degree <
          (d : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro i hi
        rw [Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun t ht ↦
          Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp ht; omega)
      exact Polynomial.monic_X_pow_add hdeg_sum
    refine ⟨q, hq_monic, ?_⟩
    refine Polynomial.ext fun i ↦ ?_
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only [q]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hid : i = d
    · subst hid
      simp only [↓reduceIte, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero, add_zero, map_one, ← Polynomial.leadingCoeff, hm_monic.leadingCoeff]
      intro t ht
      simp [(Finset.mem_range.mp ht).ne]
    · have hlt_or : i < d ∨ d < i := lt_or_gt_of_ne hid
      rcases hlt_or with hlt | hgt
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial_same]; exact hc i
        · intro t _ hti; simp [Polynomial.coeff_monomial, hti]
        · intro hi'; exact False.elim (hi' (Finset.mem_range.mpr hlt))
      · simp only [hid, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_zero, map_zero]
        · dsimp only [m, d] at hgt ⊢
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro t ht
          have hti : t ≠ i := fun h ↦ by have := Finset.mem_range.mp ht; omega
          simp [Polynomial.coeff_monomial, hti]
  choose q hq_monic hq_map using hlift_poly
  have hq_map' : ∀ j : Fin r, (q j).map (ev j.1 (le_of_lt j.2)).toRingHom =
      (minpoly (F j.1) (α j)).map (F j.1).val.toRingHom := fun j ↦ by
    have hcomp : (ev j.1 (le_of_lt j.2)).toRingHom =
        (F j.1).val.toRingHom.comp (evSub j.1 (le_of_lt j.2)).toRingHom := rfl
    rw [hcomp, ← Polynomial.map_map, hq_map j]
  let H_q (k : ℕ) (hk : k ≤ r) (a : Fin k) : MvPolynomial (Fin k) K :=
    let j : Fin r := ⟨a.1, lt_of_lt_of_le a.isLt hk⟩
    let inj : Fin (a.1 + 1) → Fin k :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q j).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_ideal : ∀ (k : ℕ) (hk : k ≤ r) (p : MvPolynomial (Fin k) K),
      ev k hk p = 0 → p ∈ Ideal.span (Set.range (H_q k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk p hp
      have hp_const : p = MvPolynomial.C (p.coeff 0) := by
        ext α; have hα : α = 0 := Subsingleton.elim α 0; subst hα; simp
      rw [hp_const, MvPolynomial.aeval_C] at hp
      have hc0 : p.coeff 0 = 0 := (algebraMap K L).injective (by simpa using hp)
      rw [hp_const, hc0, map_zero]
      exact Ideal.zero_mem _
    | succ k ih =>
      intro hk p hp
      let j : Fin r := ⟨k, hk⟩
      let castEmb : MvPolynomial (Fin k) K →+* MvPolynomial (Fin (k + 1)) K :=
        (MvPolynomial.rename Fin.castSucc).toRingHom
      let Xk : MvPolynomial (Fin (k + 1)) K := MvPolynomial.X (Fin.last k)
      obtain ⟨P, hP_eq⟩ := finPoly_eq_range_embed_eval (K := K) k p
      let qk : Polynomial (MvPolynomial (Fin k) K) := q j
      let qm : Polynomial (MvPolynomial (Fin k) K) := P %ₘ qk
      let qq : Polynomial (MvPolynomial (Fin k) K) := P /ₘ qk
      have hdiv := Polynomial.modByMonic_add_div P qk
      have hp_decomp :
          p = qk.eval₂ castEmb Xk * qq.eval₂ castEmb Xk + qm.eval₂ castEmb Xk := by
        have h1 : p = (qm + qk * qq).eval₂ castEmb Xk := by rw [hdiv]; exact hP_eq
        rw [h1, Polynomial.eval₂_add, Polynomial.eval₂_mul, add_comm (qm.eval₂ castEmb Xk)]
      have hqm_deg : qm.degree < (minpoly (F k) (α j)).degree := by
        have h1 : qm.degree < qk.degree := Polynomial.degree_modByMonic_lt P (hq_monic j)
        have h2 : qk.degree = (minpoly (F k) (α j)).degree := by
          change (q j).degree = (minpoly (F j.1) (α j)).degree
          rw [← hq_map j, (hq_monic j).degree_map]
        exact h2 ▸ h1
      let toF : MvPolynomial (Fin k) K →+* F k := (evSub k (Nat.le_of_lt hk)).toRingHom
      have hcomp_eval : (ev (k + 1) hk : MvPolynomial (Fin (k + 1)) K →+* L).comp castEmb =
          (F k).val.toRingHom.comp toF := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [castEmb, toF, ev, evSub]
        · intro a
          rw [RingHom.comp_apply, RingHom.comp_apply]
          change ev (k + 1) hk (MvPolynomial.rename Fin.castSucc (MvPolynomial.X a)) =
            (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a))
          rw [MvPolynomial.rename_X]
          have hL : ev (k + 1) hk (MvPolynomial.X a.castSucc) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            dsimp only [ev]; rw [MvPolynomial.aeval_X]; simp
          have hR : (F k).val (evSub k (Nat.le_of_lt hk) (MvPolynomial.X a)) =
              α ⟨a.1, lt_of_lt_of_le a.isLt (Nat.le_of_lt hk)⟩ := by
            change ev k (Nat.le_of_lt hk) (MvPolynomial.X a) = _
            dsimp only [ev]; rw [MvPolynomial.aeval_X]
          exact hL.trans hR.symm
      have heval_poly : ∀ Q : Polynomial (MvPolynomial (Fin k) K),
          ev (k + 1) hk (Q.eval₂ castEmb Xk) =
            Polynomial.eval₂ (F k).val.toRingHom (α j) (Q.map toF) := fun Q ↦ by
        rw [← AlgHom.coe_toRingHom (ev (k + 1) hk), Polynomial.hom_eval₂,
          AlgHom.coe_toRingHom, hcomp_eval, Polynomial.eval₂_map]
        simp [Xk, ev, j]
      have hqm_ev : Polynomial.eval₂ (F k).val.toRingHom (α j) (qm.map toF) = 0 := by
        have hp_ev : ev (k + 1) hk p = 0 := hp
        rw [hp_decomp, map_add, map_mul, heval_poly qk, heval_poly qm] at hp_ev
        have hqk_zero : Polynomial.eval₂ (F k).val.toRingHom (α j) (qk.map toF) = 0 := by
          change Polynomial.eval₂ (algebraMap (↥(F j.1)) L) (α j)
            ((q j).map (evSub j.1 (le_of_lt j.2)).toRingHom) = 0
          rw [hq_map j, ← Polynomial.aeval_def]
          exact minpoly.aeval (F j.1) (α j)
        rw [hqk_zero, zero_mul, zero_add] at hp_ev
        exact hp_ev
      have hqm_zero : qm.map toF = 0 := by
        by_contra hnz
        have hqm_ev' : Polynomial.eval₂ (algebraMap (↥(F k)) L) (α j) (qm.map toF) = 0 :=
          hqm_ev
        have hdvd : minpoly (F k) (α j) ∣ qm.map toF :=
          minpoly.dvd (F k) (α j) (by simpa [Polynomial.aeval_def] using hqm_ev')
        have hle := Polynomial.degree_le_of_dvd hdvd hnz
        have hlt : (qm.map toF).degree < (minpoly (F k) (α j)).degree :=
          (Polynomial.degree_map_le (f := toF) (p := qm)).trans_lt hqm_deg
        exact absurd hle (not_le_of_gt hlt)
      have hqm_coeffs :
          ∀ i : ℕ, qm.coeff i ∈ Ideal.span (Set.range (H_q k (Nat.le_of_lt hk))) :=
        fun i ↦ ih (Nat.le_of_lt hk) (qm.coeff i) (by
          have := congrArg (fun r : Polynomial (F k) ↦ (r.coeff i).1) hqm_zero
          rw [Polynomial.coeff_map, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at this
          exact this)
      have hqm_mem : qm.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hsum : qm = ∑ i ∈ qm.support, Polynomial.C (qm.coeff i) * Polynomial.X ^ i :=
          qm.as_sum_support_C_mul_X_pow
        rw [hsum, ← Polynomial.coe_eval₂RingHom, map_sum]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        refine Ideal.mul_mem_right _ _ ?_
        have hsub : Ideal.map castEmb (Ideal.span (Set.range (H_q k (Nat.le_of_lt hk)))) ≤
            Ideal.span (Set.range (H_q (k + 1) hk)) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
          have ha_eq : castEmb (H_q k (Nat.le_of_lt hk) a) =
              H_q (k + 1) hk ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := by
            dsimp only [castEmb, H_q]
            change MvPolynomial.rename Fin.castSucc (MvPolynomial.rename _ _) =
              MvPolynomial.rename _ _
            rw [MvPolynomial.rename_rename]
            rfl
          rw [ha_eq]
          exact Ideal.subset_span ⟨⟨a.1, Nat.lt_succ_of_lt a.2⟩, rfl⟩
        exact hsub (Ideal.mem_map_of_mem castEmb (hqm_coeffs i))
      have hqk_mem : qk.eval₂ castEmb Xk ∈ Ideal.span (Set.range (H_q (k + 1) hk)) := by
        have hlast : H_q (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ = qk.eval₂ castEmb Xk := by
          dsimp only [H_q]
          have hid : (fun b : Fin (k + 1) ↦ (⟨b.1,
              lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt (Nat.lt_succ_self k))⟩ : Fin (k + 1))) =
              id := funext fun _ ↦ Fin.ext rfl
          rw [hid, MvPolynomial.rename_id]
          rfl
        rw [← hlast]
        exact Ideal.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      rw [hp_decomp]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hqk_mem) hqm_mem
  exact ⟨q, hq_monic, hq_map', hH_ideal⟩

private lemma clear_denom_span_mul {R₀ K_S : Type*} [CommRing R₀] [Field K_S]
    {n r : ℕ} {S : Finset (Fin n)}
    (ιS : MvPolynomial S R₀ →+* K_S) (hιS_inj : Function.Injective ιS)
    (hιS_surj : ∀ c : K_S, ∃ u v : MvPolynomial S R₀, ιS v ≠ 0 ∧ c = ιS u / ιS v)
    (embedR : MvPolynomial (Fin r) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀)
    (projR : MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin r) (MvPolynomial S R₀))
    (hembed_C : ∀ u : MvPolynomial S R₀, embedR (MvPolynomial.C u) = MvPolynomial.rename Subtype.val u)
    (hembed_proj : ∀ p : MvPolynomial (Fin n) R₀, embedR (projR p) = p)
    (h : Fin r → MvPolynomial (Fin n) R₀)
    (H_in : Fin r → MvPolynomial (Fin r) K_S)
    (denQ : Fin r → MvPolynomial S R₀) (hdenQ_ne : ∀ a : Fin r, ιS (denQ a) ≠ 0)
    (hH_in_proj : ∀ a : Fin r, MvPolynomial.map ιS (projR (h a)) = MvPolynomial.C (ιS (denQ a)) * H_in a)
    (g : MvPolynomial (Fin n) R₀)
    (hmem_span : MvPolynomial.map ιS (projR g) ∈ Ideal.span (Set.range H_in)) :
    ∃ s_g : MvPolynomial S R₀,
      ιS s_g ≠ 0 ∧ (MvPolynomial.rename Subtype.val s_g) * g ∈ Ideal.span (Set.range h) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem_span
  choose v_c c₀ hv_c hc₀ using fun a : Fin r ↦
    clearDenom_mvPolynomial ιS hιS_surj (c a)
  let V : MvPolynomial S R₀ := (∏ a : Fin r, v_c a) * (∏ a : Fin r, denQ a)
  have hV_ne : ιS V ≠ 0 := by
    dsimp only [V]
    rw [map_mul, map_prod, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hv_c a)
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hdenQ_ne a)
  let c₁ : Fin r → MvPolynomial (Fin r) (MvPolynomial S R₀) := fun a ↦
    MvPolynomial.C ((∏ b ∈ Finset.univ.erase a, v_c b) *
      (∏ b ∈ Finset.univ.erase a, denQ b)) * c₀ a
  have hmap_eq : MvPolynomial.map ιS (MvPolynomial.C V * projR g) =
      MvPolynomial.map ιS (∑ a : Fin r, c₁ a * projR (h a)) := by
    rw [map_mul, MvPolynomial.map_C, ← hc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_eq_mul, map_mul (MvPolynomial.map ιS), hH_in_proj a]
    dsimp only [c₁]
    rw [map_mul (MvPolynomial.map ιS), MvPolynomial.map_C, hc₀ a]
    dsimp only [V]
    simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (v_c b)))
        (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun b ↦ MvPolynomial.C (ιS (denQ b)))
        (Finset.mem_univ a)]
    ring
  have hproj_eq : MvPolynomial.C V * projR g = ∑ a : Fin r, c₁ a * projR (h a) :=
    (MvPolynomial.map_injective ιS hιS_inj) hmap_eq
  have happly := congrArg embedR hproj_eq
  rw [map_mul, hembed_C V, hembed_proj g, map_sum] at happly
  refine ⟨V, hV_ne, ?_⟩
  rw [happly]
  refine Ideal.sum_mem _ fun a _ ↦ ?_
  rw [map_mul, hembed_proj (h a)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)

/-- **Elementary Characteristic-0 Triangular Jacobian Reduction**:
Given an injective homomorphism `val : R₀ →+* B` from a characteristic-`0` Noetherian integral
domain `R₀` into an integral domain `B`, and a point `y : Fin n → B`, let
`P = RingHom.ker (MvPolynomial.eval₂Hom val y)`.
Then there exist `r : ℕ`, an injection `μ : Fin r ↪ Fin n`, a lower-triangular system
`h : Fin r → MvPolynomial (Fin n) R₀`,
and a multiplier `s : MvPolynomial (Fin n) R₀` such that:
* every `h j` belongs to `P`;
* `MvPolynomial.pderiv (μ j') (h j) = 0` whenever `j.1 < j'.1`;
* `MvPolynomial.pderiv (μ j) (h j) ∉ P` for every `j`;
* `s ∉ P`; and
* `s * g ∈ Ideal.span (Set.range h)` for every `g ∈ P`. -/
theorem exists_triangular_jacobian_of_prime
    {R₀ B : Type*} [CommRing R₀] [IsDomain R₀] [IsNoetherianRing R₀] [CharZero R₀]
    [CommRing B] [IsDomain B] (val : R₀ →+* B) (hval : Function.Injective val)
    {n : ℕ} (y : Fin n → B) :
    let P := RingHom.ker (MvPolynomial.eval₂Hom val y)
    ∃ (r : ℕ) (μ : Fin r ↪ Fin n) (h : Fin r → MvPolynomial (Fin n) R₀)
      (s : MvPolynomial (Fin n) R₀),
      (∀ j : Fin r, h j ∈ P) ∧
      (∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0) ∧
      (∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P) ∧
      s ∉ P ∧
      ∀ g ∈ P, s * g ∈ Ideal.span (Set.range h) := by
  classical
  intro P
  let Q := MvPolynomial (Fin n) R₀ ⧸ P
  have _ : P.IsPrime := RingHom.ker_isPrime _
  let L := FractionRing Q
  let toL : MvPolynomial (Fin n) R₀ →+* L := (algebraMap Q L).comp (Ideal.Quotient.mk P)
  have htoL_zero : ∀ p, toL p = 0 ↔ p ∈ P := fun p ↦ by
    dsimp only [toL]
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective Q L),
      Ideal.Quotient.eq_zero_iff_mem]
  have hC_inj : Function.Injective
      (toL.comp (MvPolynomial.C : R₀ →+* MvPolynomial (Fin n) R₀)) :=
    (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
      rw [RingHom.comp_apply, htoL_zero, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C] at hr
      exact hval (hr.trans (map_zero val).symm)
  obtain ⟨S, r, μ, K_S, ιS, hμ_notMem, hιS_val, hιS_inj, hιS_surj, hAlg, hS_compl⟩ :=
    extract_max_alg_basis toL hC_inj
  have hchar0_L : CharZero L := charZero_of_injective_ringHom hC_inj
  have _ : CharZero K_S := ⟨fun m n h ↦
    @Nat.cast_injective L _ hchar0_L m n (by simpa using congrArg K_S.subtype h)⟩
  let α : Fin r → L := fun j ↦ toL (MvPolynomial.X (μ j))
  obtain ⟨q, hq_monic, hq_map, hH_ideal⟩ :=
    triangular_system_generates_in_field (K := K_S) (L := L) α hAlg
  have hclear : ∀ j : Fin r, ∃ (den : MvPolynomial S R₀)
      (Q₀ : Polynomial (MvPolynomial (Fin j.1) (MvPolynomial S R₀))),
      ιS den ≠ 0 ∧
      Q₀.map (MvPolynomial.map ιS) = Polynomial.C (MvPolynomial.C (ιS den)) * q j := fun j ↦
    clearDenom_poly_mvPolynomial ιS hιS_surj (q j)
  choose denQ Q₀ hdenQ_ne hQ₀_eq using hclear
  let embedStep (k : ℕ) (hk : k ≤ r) :
      MvPolynomial (Fin k) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename Subtype.val).toRingHom
      (fun a : Fin k ↦ MvPolynomial.X (μ ⟨a.1, lt_of_lt_of_le a.isLt hk⟩))
  let h : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦
    ((Q₀ j).map (embedStep j.1 (le_of_lt j.2))).eval₂
      (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))
  have hembed_comp_toL : ∀ (k : ℕ) (hk : k ≤ r),
      toL.comp (embedStep k hk) =
      (MvPolynomial.aeval (fun a : Fin k ↦ α ⟨a.1, lt_of_lt_of_le a.isLt hk⟩)).toRingHom.comp
        (MvPolynomial.map ιS) := by
    intro k hk
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [embedStep, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact (hιS_val p).symm
    · intro a
      simp [embedStep, α]
  have hh_mem : ∀ j : Fin r, h j ∈ P := fun j ↦ by
    rw [← htoL_zero]
    dsimp only [h]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map]
    rw [hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, hQ₀_eq j,
      Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (p := q j),
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      ← Polynomial.eval₂_eq_eval_map]
    change _ * Polynomial.eval₂
      (algebraMap (IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})) L)
      (α j) (minpoly _ (α j)) = 0
    rw [← Polynomial.aeval_def, minpoly.aeval _ (α j), mul_zero]
  have hembed_notMem_vars : ∀ (k : ℕ) (hk : k ≤ r) (j' : Fin r) (hkj : k ≤ j'.1)
      (p : MvPolynomial (Fin k) (MvPolynomial S R₀)),
      MvPolynomial.pderiv (μ j') (embedStep k hk p) = 0 := by
    intro k hk j' hkj p
    induction p using MvPolynomial.induction_on with
    | C u =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      refine pderiv_rename_eq_zero_of_notMem (μ j') ?_ u
      rintro ⟨i, hi⟩
      exact hμ_notMem j' (hi ▸ i.2)
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, add_zero]
    | mul_X p₁ a hp₁ =>
      simp only [embedStep, MvPolynomial.coe_eval₂Hom, map_mul,
        MvPolynomial.eval₂_X] at hp₁ ⊢
      rw [Derivation.leibniz, hp₁, smul_zero, add_zero, MvPolynomial.pderiv_X, Pi.single_apply,
        ite_eq_right_iff.mpr (fun heq ↦ by
          have ha : (⟨a.1, lt_of_lt_of_le a.isLt hk⟩ : Fin r) = j' := μ.injective heq
          have hval : a.1 = j'.1 := congrArg Fin.val ha
          omega), smul_zero]
  have hh_pderiv_zero : ∀ j j' : Fin r, j.1 < j'.1 →
      MvPolynomial.pderiv (μ j') (h j) = 0 := fun j j' hjj' ↦ by
    dsimp only [h]
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    change MvPolynomial.pderiv (μ j')
      (Q₁.eval₂ (RingHom.id (MvPolynomial (Fin n) R₀)) (MvPolynomial.X (μ j))) = 0
    have hQsum : Q₁ = ∑ i ∈ Q₁.support, Polynomial.C (Q₁.coeff i) * Polynomial.X ^ i :=
      Q₁.as_sum_support_C_mul_X_pow
    conv_lhs =>
      rw [hQsum, ← Polynomial.coe_eval₂RingHom, map_sum, Polynomial.coe_eval₂RingHom]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      RingHom.id_apply, Derivation.leibniz]
    have hc0 : MvPolynomial.pderiv (μ j') (Q₁.coeff i) = 0 := by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j' (le_of_lt hjj') _
    have hX0 : MvPolynomial.pderiv (μ j')
        ((MvPolynomial.X (μ j) : MvPolynomial (Fin n) R₀) ^ i) = 0 := by
      rw [MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (μ.injective.ne (Fin.ne_of_lt hjj')), mul_zero]
    rw [hc0, hX0, smul_zero, smul_zero, add_zero]
  have hh_pderiv_diag : ∀ j : Fin r, MvPolynomial.pderiv (μ j) (h j) ∉ P := fun j hmem ↦ by
    rw [← htoL_zero] at hmem
    dsimp only [h] at hmem
    let Q₁ := (Q₀ j).map (embedStep j.1 (le_of_lt j.2))
    have hQ₁_zero : ∀ i : ℕ, MvPolynomial.pderiv (μ j) (Q₁.coeff i) = 0 := fun i ↦ by
      dsimp only [Q₁]; rw [Polynomial.coeff_map]
      exact hembed_notMem_vars j.1 (le_of_lt j.2) j le_rfl _
    rw [pderiv_eval₂_poly_of_pderiv_eq_zero (μ j) Q₁ hQ₁_zero] at hmem
    dsimp only [Q₁] at hmem
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.derivative_map, Polynomial.eval₂_map,
      hembed_comp_toL j.1 (le_of_lt j.2), ← Polynomial.eval₂_map, ← Polynomial.derivative_map,
      hQ₀_eq j, Polynomial.derivative_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_eq_eval_map (p := (q j).derivative), ← Polynomial.derivative_map,
      show Polynomial.map (MvPolynomial.aeval (fun a : Fin j.1 ↦
          α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom (q j) =
        Polynomial.map (IntermediateField.adjoin K_S
          (Set.image α {a : Fin r | a.1 < j.1})).val.toRingHom
          (minpoly (IntermediateField.adjoin K_S
            (Set.image α {a : Fin r | a.1 < j.1})) (α j))
        from hq_map j,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] at hmem
    have hden_ne : (K_S.subtype (ιS (denQ j))) ≠ 0 :=
      fun h0 ↦ hdenQ_ne j (K_S.subtype_injective h0)
    have hden_unit : ((MvPolynomial.aeval (fun a : Fin j.1 ↦
        α ⟨a.1, lt_of_lt_of_le a.isLt (le_of_lt j.2)⟩)).toRingHom
          (MvPolynomial.C (ιS (denQ j)))) ≠ 0 := by
      simpa using hden_ne
    let F_j := IntermediateField.adjoin K_S (Set.image α {a : Fin r | a.1 < j.1})
    have hderiv_ne : Polynomial.eval₂ (algebraMap F_j L) (α j)
        (minpoly F_j (α j)).derivative ≠ 0 := by
      have hsep : (minpoly F_j (α j)).Separable :=
        (minpoly.irreducible (hAlg j).isIntegral.tower_top).separable
      simpa only [Polynomial.aeval_def] using
        hsep.aeval_derivative_ne_zero (minpoly.aeval F_j (α j))
    exact mul_ne_zero hden_unit hderiv_ne hmem
  let splitEquiv : Fin n ≃ S ⊕ Fin r :=
    { toFun := fun i ↦ if hi : i ∈ S then Sum.inl ⟨i, hi⟩
        else Sum.inr (Classical.choose (hS_compl i hi))
      invFun := fun s ↦ match s with
        | Sum.inl i => i.1
        | Sum.inr j => μ j
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, Classical.choose_spec (hS_compl i hi)]
      right_inv := fun s ↦ by
        rcases s with i | j
        · simp [i.2]
        · simp only [hμ_notMem j, ↓reduceDIte]
          exact congrArg Sum.inr
            (μ.injective (Classical.choose_spec (hS_compl (μ j) (hμ_notMem j)))) }
  let embedR : MvPolynomial (Fin r) (MvPolynomial S R₀) →+* MvPolynomial (Fin n) R₀ :=
    embedStep r le_rfl
  let projR : MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin r) (MvPolynomial S R₀) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (fun i ↦ match splitEquiv i with
        | Sum.inl s => MvPolynomial.C (MvPolynomial.X s)
        | Sum.inr j => MvPolynomial.X j)
  have hembed_proj : embedR.comp projR = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [embedR, projR, embedStep]
    · intro i
      simp only [RingHom.comp_apply]
      cases hsp : splitEquiv i with
      | inl s =>
        have hi : i = s.1 := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
      | inr j =>
        have hi : i = μ j := (splitEquiv.left_inv i).symm.trans (congrArg splitEquiv.symm hsp)
        dsimp only [projR]
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rw [hsp, hi]
        simp [embedR, embedStep]
  let H_in (a : Fin r) : MvPolynomial (Fin r) K_S :=
    let inj : Fin (a.1 + 1) → Fin r :=
      fun b ↦ ⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩
    MvPolynomial.rename inj
      ((q a).eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last a.1)))
  have hH_in_proj : ∀ a : Fin r,
      MvPolynomial.map ιS (projR (h a)) = MvPolynomial.C (ιS (denQ a)) * H_in a := fun a ↦ by
    have hcomp_inj : projR.comp (embedStep a.1 (le_of_lt a.2)) = (MvPolynomial.rename
        (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro u
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
        induction u using MvPolynomial.induction_on with
        | C c => simp [projR]
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
        | mul_X p s hp =>
          rw [map_mul, map_mul, MvPolynomial.rename_X, hp]
          simp only [projR, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
          have hsp : splitEquiv s.1 = Sum.inl s := by simp [splitEquiv, s.2]
          rw [hsp]
          exact (map_mul MvPolynomial.C p (MvPolynomial.X s)).symm
      · intro b
        simp only [RingHom.comp_apply, embedStep, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, projR]
        have hsp : splitEquiv (μ ⟨b.1, lt_of_lt_of_le b.isLt (le_of_lt a.2)⟩) =
            Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩ :=
          splitEquiv.apply_symm_apply (Sum.inr ⟨b.1, lt_trans b.isLt a.2⟩)
        rw [hsp]
    have hproj_X : projR (MvPolynomial.X (μ a)) = MvPolynomial.X a := by
      have hsp : splitEquiv (μ a) = Sum.inr a :=
        splitEquiv.apply_symm_apply (Sum.inr a)
      simp [projR, hsp]
    dsimp only [h, H_in]
    rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map, hcomp_inj, hproj_X,
      Polynomial.hom_eval₂, MvPolynomial.map_X]
    let renA : MvPolynomial (Fin a.1) (MvPolynomial S R₀) →+*
        MvPolynomial (Fin r) (MvPolynomial S R₀) :=
      (MvPolynomial.rename (fun b : Fin a.1 ↦ (⟨b.1, lt_trans b.isLt a.2⟩ : Fin r))).toRingHom
    let renB : MvPolynomial (Fin (a.1 + 1)) K_S →+* MvPolynomial (Fin r) K_S :=
      (MvPolynomial.rename (fun b : Fin (a.1 + 1) ↦
        (⟨b.1, lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt a.isLt)⟩ : Fin r))).toRingHom
    have hcomm : (MvPolynomial.map ιS).comp renA =
        (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom).comp
          (MvPolynomial.map ιS) := by
      apply MvPolynomial.ringHom_ext
      · intro u; simp [renA, renB]
      · intro b; simp [renA, renB, Fin.castSucc]
    rw [show (Q₀ a).eval₂ ((MvPolynomial.map ιS).comp renA) (MvPolynomial.X a) =
        ((Q₀ a).map (MvPolynomial.map ιS)).eval₂
          (renB.comp (MvPolynomial.rename Fin.castSucc).toRingHom)
          (renB (MvPolynomial.X (Fin.last a.1))) from by
        rw [hcomm, ← Polynomial.eval₂_map]; congr 1; simp [renB, Fin.last],
      ← Polynomial.hom_eval₂, hQ₀_eq a, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, renB]
  have hembed_C : ∀ u : MvPolynomial S R₀,
      embedR (MvPolynomial.C u) = MvPolynomial.rename Subtype.val u := fun u ↦ by
    simp only [embedR, embedStep, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hembed_proj_apply : ∀ p : MvPolynomial (Fin n) R₀, embedR (projR p) = p := fun p ↦ by
    have h := RingHom.congr_fun hembed_proj p
    rwa [RingHom.comp_apply, RingHom.id_apply] at h
  have hgen_mul : ∀ g ∈ P, ∃ s_g : MvPolynomial S R₀,
      ιS s_g ≠ 0 ∧ (MvPolynomial.rename Subtype.val s_g) * g ∈ Ideal.span (Set.range h) := by
    intro g hg
    have hev_g : (MvPolynomial.aeval fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩)
        (MvPolynomial.map ιS (projR g)) = 0 := by
      change (MvPolynomial.aeval
          fun a : Fin r ↦ α ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩).toRingHom
        (MvPolynomial.map ιS (projR g)) = 0
      rw [← RingHom.comp_apply, ← hembed_comp_toL r le_rfl, RingHom.comp_apply,
        hembed_proj_apply g, htoL_zero]
      exact hg
    have hmem_span : MvPolynomial.map ιS (projR g) ∈ Ideal.span (Set.range H_in) :=
      hH_ideal r le_rfl (MvPolynomial.map ιS (projR g)) hev_g
    exact clear_denom_span_mul ιS hιS_inj hιS_surj embedR projR hembed_C hembed_proj_apply
      h H_in denQ hdenQ_ne hH_in_proj g hmem_span
  have hP_fg : P.FG := IsNoetherian.noetherian P
  obtain ⟨G, hG⟩ := hP_fg
  choose s_g hs_g_ne hs_g_mem using fun g : G ↦ hgen_mul g.1 (hG ▸ Ideal.subset_span g.2)
  let s_S : MvPolynomial S R₀ := ∏ g : G, s_g g
  have hs_S_ne : ιS s_S ≠ 0 := by
    dsimp only [s_S]; rw [map_prod, Finset.prod_ne_zero_iff]; exact fun g _ ↦ hs_g_ne g
  let s : MvPolynomial (Fin n) R₀ := MvPolynomial.rename Subtype.val s_S
  refine ⟨r, μ, h, s, hh_mem, hh_pderiv_zero, hh_pderiv_diag, ?_, ?_⟩
  · rw [← htoL_zero]
    intro h0
    exact hs_S_ne (Subtype.ext ((hιS_val s_S).trans h0))
  · intro g hg
    rw [← hG] at hg
    refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha) hg
    intro g₀ hg₀
    let g_idx : G := ⟨g₀, hg₀⟩
    have hs_dvd : MvPolynomial.rename Subtype.val (s_g g_idx) ∣ s :=
      map_dvd (MvPolynomial.rename Subtype.val)
        (Finset.dvd_prod_of_mem s_g (Finset.mem_univ g_idx))
    obtain ⟨q_s, hqs⟩ := hs_dvd
    rw [hqs, mul_assoc, mul_left_comm]
    exact Ideal.mul_mem_left _ q_s (hs_g_mem g_idx)

end JacobianReduction

end BigCohenMacaulay


namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section ShearTransport

variable (k : Type*) [Field k] (d : ℕ)

/-- Coordinate shear `k`-algebra endomorphism on `(d + 1)`-variable polynomials. -/
noncomputable def shearPolyAlg (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

/-- Coordinate shear `k`-algebra automorphism on `(d + 1)`-variable polynomials matching
`shearPS` and `algShear`. -/
noncomputable def shearPolyHom (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPolyAlg k d c) (shearPolyAlg k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

@[simp]
theorem shearPolyHom_symm (c : Fin d → k) :
    (shearPolyHom k d c).symm = shearPolyHom k d (-c) :=
  AlgEquiv.ext fun _ ↦ rfl

private lemma coe_algShear_symm (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    (((algShear k d c).symm f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (shearPS k d c).symm (f : MvPowerSeries (Fin (d + 1)) k) := by
  apply (shearPS k d c).injective
  rw [← coe_algShear, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem shearPS_coe_mvPolynomial (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    shearPS k d c (p : MvPowerSeries (Fin (d + 1)) k) =
      ((shearPolyHom k d c p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, (shearPolyHom k d c).commutes, MvPolynomial.algebraMap_eq]
    simp only [MvPolynomial.coe_C]
    change (shearPS k d c) (algebraMap k (MvPowerSeries (Fin (d + 1)) k) a) =
      algebraMap k (MvPowerSeries (Fin (d + 1)) k) a
    exact (shearPS k d c).commutes a
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.coe_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.coe_X, shearPS_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d c)]
    have hj : (shearPolyHom k d c (MvPolynomial.X j) : MvPolynomial (Fin (d + 1)) k) =
        shearPolyAlg k d c (MvPolynomial.X j) := rfl
    have hsf : shearFamily k d c j = Fin.cases (MvPowerSeries.X 0)
        (fun i ↦ MvPowerSeries.X i.succ + MvPowerSeries.C (c i) * MvPowerSeries.X 0) j := rfl
    rw [hj, shearPolyAlg, MvPolynomial.aeval_X, hsf]
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero, MvPolynomial.coe_X]
    | succ i =>
      simp only [Fin.cases_succ, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_C,
        MvPolynomial.coe_X]

theorem algShear_symm_algebraMap (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    (algShear k d c).symm (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c).symm p) := by
  apply Subtype.ext
  have hcoe : ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p :
      AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (p : MvPowerSeries (Fin (d + 1)) k) := rfl
  rw [coe_algShear_symm, shearPolyHom_symm, shearPS_symm_apply, hcoe, ← shearPS_apply]
  exact shearPS_coe_mvPolynomial k d (-c) p

theorem shearPS_symm_mem_maximalIdeal_pow (c : Fin d → k) (M : ℕ)
    {g : MvPowerSeries (Fin (d + 1)) k}
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M) :
    (shearPS k d c).symm g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M := by
  have hle : Ideal.map (shearPS k d c).symm.toRingHom
      (maximalIdeal (MvPowerSeries (Fin (d + 1)) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    conv_lhs =>
      rw [mvPowerSeries_maximalIdeal_eq_span_range_X k (d + 1)]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change (shearPS k d c).symm (X j) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
    rw [shearPS_symm_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d (-c))]
    cases j using Fin.cases with
    | zero =>
      change X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact mvPowerSeries_X_mem_maximalIdeal k (0 : Fin (d + 1))
    | succ i =>
      change X i.succ + C (-c i) * X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact Ideal.add_mem _ (mvPowerSeries_X_mem_maximalIdeal k i.succ)
        (Ideal.mul_mem_left _ _ (mvPowerSeries_X_mem_maximalIdeal k (0 : Fin (d + 1))))
  have hpow := Ideal.pow_right_mono hle M
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hg)

theorem eval₂_shearPS {n : ℕ} (c : Fin d → k)
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom (fun j ↦ shearPS k d c (y j))
        (MvPolynomial.map (shearPolyHom k d c).toRingHom p) =
      shearPS k d c (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y p) := by
  rw [MvPolynomial.eval₂_map]
  have hcomp : MvPolynomial.coeToMvPowerSeries.ringHom.comp (shearPolyHom k d c).toRingHom =
      (shearPS k d c).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext
    intro r
    exact (shearPS_coe_mvPolynomial k d c r).symm
  rw [hcomp]
  exact (MvPolynomial.hom_eval₂ p MvPolynomial.coeToMvPowerSeries.ringHom
    (shearPS k d c).toRingHom y).symm

theorem eval₂_algShear_symm {n : ℕ} (c : Fin d → k)
    (a' : Fin n → AlgPowSer k (d + 1))
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (algShear k d c).symm (a' j)) p =
      (algShear k d c).symm
        (MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a'
          (MvPolynomial.map (shearPolyHom k d c).toRingHom p)) := by
  rw [MvPolynomial.eval₂_map]
  have h1 : (algShear k d c).symm.toRingHom.comp
      ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
        (shearPolyHom k d c).toRingHom) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) := by
    apply RingHom.ext
    intro r
    change (algShear k d c).symm
      (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c) r)) = _
    rw [algShear_symm_algebraMap, AlgEquiv.symm_apply_apply]
  have hhom := MvPolynomial.hom_eval₂ p
    ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
      (shearPolyHom k d c).toRingHom)
    (algShear k d c).symm.toRingHom a'
  rw [h1] at hhom
  exact hhom.symm

end ShearTransport

section ApproxSteps

/-- Unit-Jacobian step (`e = 0`): if `constantCoeff (eval₂ y δ₀) ≠ 0`, square multivariable
Hensel lifting yields an algebraic solution congruent to `y` modulo `𝔪 ^ c`. -/
private lemma approx_step_unit {k : Type*} [Field k] [CharZero k] {d m n r : ℕ}
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hδ_unit : MvPowerSeries.constantCoeff
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) ≠ 0)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let valA : A →+* B := A.val.toRingHom
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  let a₀ : Fin n → A := fun j ↦ algHom ((y j).truncTotal K)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ K := fun j ↦ by
    have hsub := Submodule.neg_mem _ (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (y j) K)
    rw [neg_sub] at hsub
    exact hsub
  let hA : Fin r → MvPolynomial (Fin n) A := fun j ↦ MvPolynomial.map algHom (h j)
  let hR : Fin r → MvPolynomial (Fin r) A := fun j ↦ restrictVarsHom μ a₀ (hA j)
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri]
    rw [map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_sub : valA (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B ^ K := by
    rw [hdet_eq, hval_eval]
    exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub δ₀
  have hdet_mem_m : valA (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B :=
    Ideal.pow_le_self hK_pos.ne' hdet_sub
  have hdet_const : MvPowerSeries.constantCoeff
      (valA (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det) ≠ 0 := by
    have hc0 : MvPowerSeries.constantCoeff
        (valA (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
          MvPolynomial.eval₂ coeHom y δ₀) = 0 := by
      simpa using mvPowerSeries_mem_maximalIdeal_iff_constantCoeff.mp hdet_mem_m
    rw [map_sub, sub_eq_zero] at hc0
    rw [hc0]
    exact hδ_unit
  have hdet_unit : IsUnit (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det :=
    (isUnit_algPowSer_iff _).mpr hdet_const
  let J : Ideal A := maximalIdeal A ^ K
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈ J :=
    fun k' ↦ by
      have heq : (fun i : Fin n ↦
          if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
          else a₀ i) = a₀ := by
        funext i
        split_ifs with h'
        · rw [Classical.choose_spec h']
        · rfl
      rw [eval_restrictVarsHom, heq, mem_maximalIdeal_pow_iff_mvPowerSeries]
      change valA (MvPolynomial.eval a₀ (hA k')) ∈ maximalIdeal B ^ K
      rw [hval_eval (h k')]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub (h k')
      rwa [hh_zero k', sub_zero] at hdiff
  have hdet_ne : (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ≠ 0 := hdet_unit.ne_zero
  have hh_mem_sq : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈
      Ideal.span {(jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ^ 2} * maximalIdeal A ^ K := fun k' ↦ by
    have hspan_top : Ideal.span {(jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ^ 2} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr (hdet_unit.pow 2)
    rw [hspan_top, Ideal.top_mul]
    exact hh_mem k'
  obtain ⟨b, hb_sol, hb_mem⟩ :=
    exists_algPowSer_mvPolynomial_eval_eq_zero_of_det_ne_zero hR (fun j ↦ a₀ (μ j)) hK_pos
      hdet_ne hh_mem_sq
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_mem (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
    have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
      (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
    have hsum := Ideal.add_mem _ h1 (ha₀_sub i)
    have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
    rwa [hadd] at hsum
  refine ⟨a, ?_, fun j ↦ Ideal.pow_le_pow_right hc_le (ha_sub_y j)⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro h0
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq : valA (MvPolynomial.eval₂ algHom a s) =
          MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s :=
        MvPolynomial.hom_eval₂ s algHom valA a
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

section DistinguishedPolySetup

/-- Variables for the `(d + 1) → d` Weierstrass reduction: `e` monic polynomial coefficients
`C_l` and `n * (2 * e)` remainder coefficients `Z_{j, t}`. -/
private abbrev RedVar (e n : ℕ) := Fin e ⊕ (Fin n × Fin (2 * e))

/-- Coefficient polynomial ring over `MvPolynomial (Fin d) k` in the reduction variables
`RedVar e n`. -/
private abbrev RedRing (k : Type*) [Field k] (d e n : ℕ) :=
  MvPolynomial (RedVar e n) (MvPolynomial (Fin d) k)

/-- Lifting `(d + 1)`-variable polynomials into `(RedRing k d e n)[X]` via
`MvPolynomial.finSuccEquiv k d`. -/
private noncomputable def liftToRedPoly (k : Type*) [Field k] (d e n : ℕ) :
    MvPolynomial (Fin (d + 1)) k →+* (RedRing k d e n)[X] :=
  (Polynomial.mapRingHom MvPolynomial.C).comp (MvPolynomial.finSuccEquiv k d).toRingHom

/-- Universal monic degree-`e` polynomial `X ^ e + ∑_{l < e} C_l * X ^ l` in
`(RedRing k d e n)[X]`. -/
private noncomputable def redQ (k : Type*) [Field k] (d e n : ℕ) : (RedRing k d e n)[X] :=
  Polynomial.X ^ e +
    ∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) * Polynomial.X ^ l.1

private lemma redQ_tail_degree_lt (k : Type*) [Field k] (d e n : ℕ) (_he : 0 < e) :
    (∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) *
        Polynomial.X ^ l.1 : (RedRing k d e n)[X]).degree <
      (Polynomial.X ^ e : (RedRing k d e n)[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun l _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le l.1 _).trans_lt (WithBot.coe_lt_coe.mpr l.isLt)

private lemma redQ_degree (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).degree = e := by
  rw [redQ, Polynomial.degree_add_eq_left_of_degree_lt (redQ_tail_degree_lt k d e n he),
    Polynomial.degree_X_pow]

private lemma redQ_monic (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).Monic :=
  (Polynomial.monic_X_pow e).add_of_left (redQ_tail_degree_lt k d e n he)

/-- Universal remainder polynomial `∑_{t < 2 * e} Z_{j, t} * X ^ t` in `(RedRing k d e n)[X]`. -/
private noncomputable def redR (k : Type*) [Field k] (d e n : ℕ) (j : Fin n) :
    (RedRing k d e n)[X] :=
  ∑ t : Fin (2 * e),
    Polynomial.C (MvPolynomial.X (Sum.inr (j, t) : RedVar e n)) * Polynomial.X ^ t.1

/-- Universal polynomial substitution `X_j ↦ Q ^ 2 * q_j + R_j` in `(RedRing k d e n)[X]`. -/
private noncomputable def redSub (k : Type*) [Field k] (d e n : ℕ)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    (RedRing k d e n)[X] :=
  MvPolynomial.eval₂ (liftToRedPoly k d e n)
    (fun j ↦ redQ k d e n ^ 2 * liftToRedPoly k d e n (q j) + redR k d e n j) p

private lemma map_liftToRedPoly {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (φ : RedRing k d e n →+* A) (r : MvPolynomial (Fin (d + 1)) k) :
    (liftToRedPoly k d e n r).map φ =
      (MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C) := by
  rw [liftToRedPoly, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
  rfl

private lemma map_redQ {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) :
    (redQ k d e n).map (MvPolynomial.eval₂Hom f u) =
      Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u (Sum.inl l)) * Polynomial.X ^ l.1 := by
  simp only [redQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma map_redR {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) (j : Fin n) :
    (redR k d e n j).map (MvPolynomial.eval₂Hom f u) =
      ∑ t : Fin (2 * e), Polynomial.C (u (Sum.inr (j, t))) * Polynomial.X ^ t.1 := by
  simp only [redR, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma map_redSub {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (φ : RedRing k d e n →+* A) :
    (redSub k d e n q p).map φ =
      MvPolynomial.eval₂ ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom)
        (fun j ↦ ((redQ k d e n).map φ) ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ.comp MvPolynomial.C)) +
          ((redR k d e n j).map φ)) p := by
  rw [redSub, ← Polynomial.coe_mapRingHom,
    MvPolynomial.hom_eval₂ p (liftToRedPoly k d e n) (Polynomial.mapRingHom φ)]
  congr 1
  · apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
    exact map_liftToRedPoly φ r
  · funext j
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow]
    rw [map_liftToRedPoly]

private lemma eval_distinguished_sum {A : Type*} [CommRing A] (e : ℕ) (Q : A[X])
    (hQ_deg : Q.natDegree = e) (hQ_monic : Q.Monic) :
    Q = Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1 := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  by_cases hm : m < e
  · have hne : m ≠ e := Nat.ne_of_lt hm
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_add,
      Finset.sum_eq_single (⟨m, hm⟩ : Fin e)]
    · simp
    · intro l _ hl
      have hlm : m ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
      simp [hlm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hm
    have hsum0 : (∑ l : Fin e, (Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1).coeff m) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hlm : m ≠ l.1 := by omega
        simp [hlm]
    rw [hsum0, add_zero]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ← hQ_deg, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hgt h).elim)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt)

private lemma eval_lt_sum {A : Type*} [CommRing A] (m : ℕ) (r : A[X]) (hr : r.degree < m) :
    r = ∑ t : Fin m, Polynomial.C (r.coeff t.1) * Polynomial.X ^ t.1 := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < m
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
    · simp
    · intro t _ ht
      have htn : n ≠ t.1 := fun h ↦ ht (Fin.ext h.symm)
      simp [htn]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hn
    have hzero : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      hr.trans_le (WithBot.coe_le_coe.mpr hn)
    rw [hzero]
    exact (Finset.sum_eq_zero fun t _ ↦ by
      have htn : n ≠ t.1 := by omega
      simp [htn]).symm

private lemma evalX0Alg_eval_redSub {k : Type*} [Field k] {d e n : ℕ}
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (u : RedVar e n → AlgPowSer k d)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    evalX0Alg k d ((redSub k d e n q p).map
        (MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u)) =
      MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (evalX0Alg k d ((redQ k d e n).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) ^ 2 *
          algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) (q j) +
          evalX0Alg k d ((redR k d e n j).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) p := by
  let φ : RedRing k d e n →+* AlgPowSer k d :=
    MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u
  have hcomp : φ.comp MvPolynomial.C =
      algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d) := by
    apply RingHom.ext
    intro c
    simp [φ]
  rw [map_redSub q p φ,
    MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      (evalX0Alg k d)]
  congr 1
  · apply RingHom.ext
    intro r
    change evalX0Alg k d ((MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C)) = _
    rw [hcomp]
    exact evalX0Alg_map_finSuccEquiv d r
  · funext j
    simp only [map_add, map_mul, map_pow, hcomp, evalX0Alg_map_finSuccEquiv]
    rfl

private lemma mvPowerSeries_isAdicComplete' (k : Type*) [Field k] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [mvPowerSeries_maximalIdeal_eq_span_range_X k d]
  infer_instance

end DistinguishedPolySetup

private lemma approx_distinguished_red_ih {k : Type*} [Field k] {d n r e : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (Q_PS : (MvPowerSeries (Fin d) k)[X])
    (u_PS : PowerSeries (MvPowerSeries (Fin d) k))
    (he_pos : 0 < e) (hQ_deg : Q_PS.natDegree = e)
    (hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin d) k)))
    (hΔ_eq : MvPowerSeries.finSuccEquiv k d
        (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) =
      (Q_PS : PowerSeries (MvPowerSeries (Fin d) k)) * u_PS)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (q_PS : Fin n → PowerSeries (MvPowerSeries (Fin d) k))
    (r_PS : Fin n → (MvPowerSeries (Fin d) k)[X])
    (hy_div : ∀ j : Fin n, MvPowerSeries.finSuccEquiv k d (y j) =
      ((Q_PS ^ 2 : (MvPowerSeries (Fin d) k)[X]) : PowerSeries (MvPowerSeries (Fin d) k)) *
        q_PS j +
      (r_PS j : PowerSeries (MvPowerSeries (Fin d) k)))
    (hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ))
    (N : ℕ) :
    ∃ u_alg : RedVar e n → AlgPowSer k d,
      let φ_alg := MvPolynomial.eval₂Hom
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u_alg
      (∀ v : RedVar e n, (u_alg v : MvPowerSeries (Fin d) k) -
          Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1) v ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N) ∧
      (∀ k' : Fin r, (redQ k d e n).map φ_alg ^ 2 ∣ (redSub k d e n q (h k')).map φ_alg) ∧
      ((redQ k d e n).map φ_alg ∣
        (redSub k d e n q (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))).map φ_alg) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Q2_red : (RedRing k d e n)[X] := redQ k d e n ^ 2
  have hQ2_monic : Q2_red.Monic := (redQ_monic k d e n he_pos).pow 2
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  let eqH : Fin r → Fin (2 * e) → RedRing k d e n :=
    fun k' t ↦ ((redSub k d e n q (h k')) %ₘ Q2_red).coeff t.1
  let eqD : Fin e → RedRing k d e n :=
    fun l ↦ ((redSub k d e n q δ₀) %ₘ (redQ k d e n)).coeff l.1
  let u₀ : RedVar e n → Bd :=
    Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1)
  let φ₀ : RedRing k d e n →+* Bd :=
    MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom u₀
  have hφ₀_C : φ₀.comp MvPolynomial.C = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext; intro a
    simp [φ₀]
  have hQ_φ₀ : (redQ k d e n).map φ₀ = Q_PS := by
    rw [map_redQ u₀ MvPolynomial.coeToMvPowerSeries.ringHom]
    exact (eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic).symm
  have hQ2_φ₀ : Q2_red.map φ₀ = Q_PS ^ 2 := by
    simp [Q2_red, Polynomial.map_pow, hQ_φ₀]
  have hR_φ₀ : ∀ j : Fin n, (redR k d e n j).map φ₀ = r_PS j := fun j ↦ by
    rw [map_redR u₀ MvPolynomial.coeToMvPowerSeries.ringHom j]
    exact (eval_lt_sum (2 * e) (r_PS j) (hr_deg j)).symm
  let coeSub : Fin n → PowerSeries Bd := fun j ↦
    ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * MvPowerSeries.finSuccEquiv k d (q j : B) +
      (r_PS j : PowerSeries Bd)
  have hcoeSub_diff : ∀ j : Fin n,
      ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        coeSub j - MvPowerSeries.finSuccEquiv k d (y j) := fun j ↦ by
    refine ⟨MvPowerSeries.finSuccEquiv k d (q j : B) - q_PS j, ?_⟩
    rw [hy_div j]; dsimp only [coeSub]; ring
  have heval_redSub_φ₀ : ∀ p : MvPolynomial (Fin n) R₀,
      (((redSub k d e n q p).map φ₀ : Bd[X]) : PowerSeries Bd) =
        MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          coeSub p := by
    intro p
    rw [map_redSub q p φ₀]
    have h1 := MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      Polynomial.coeToPowerSeries.ringHom
      (fun j ↦ (redQ k d e n).map φ₀ ^ 2 *
        ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
        (redR k d e n j).map φ₀)
    have hcoef : Polynomial.coeToPowerSeries.ringHom.comp
        ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom) =
        (MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom := by
      apply RingHom.ext; intro r₀
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coeToPowerSeries.ringHom_apply]
      rw [hφ₀_C]
      change ((MvPolynomial.finSuccEquiv k d r₀ : Rd[X]).map
          MvPolynomial.coeToMvPowerSeries.ringHom : PowerSeries Bd) =
        MvPowerSeries.finSuccEquiv k d (r₀ : B)
      clear h1 p
      induction r₀ using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k Rd Rd[X], Polynomial.algebraMap_eq,
          Polynomial.map_C, Polynomial.coe_C, MvPolynomial.algebraMap_eq]
        change PowerSeries.C ((MvPolynomial.C a : Rd) : Bd) =
          MvPowerSeries.finSuccEquiv k d ((MvPolynomial.C a : R₀) : B)
        rw [MvPolynomial.coe_C, MvPolynomial.coe_C]
        exact (MvPowerSeries.finSuccEquiv_C a).symm
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add,
          hr₁, hr₂]
      | mul_X r₁ i hr₁ =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hr₁]
        congr 1
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
        | succ i' =>
          simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.coe_C,
            MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]
          change PowerSeries.C ((MvPolynomial.X i' : Rd) : Bd) =
            PowerSeries.C (MvPowerSeries.X i')
          rw [MvPolynomial.coe_X]
    have hvars : (fun j ↦ Polynomial.coeToPowerSeries.ringHom
        ((redQ k d e n).map φ₀ ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
          (redR k d e n j).map φ₀)) = coeSub := by
      funext j
      have hqj : Polynomial.coeToPowerSeries.ringHom
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) =
          MvPowerSeries.finSuccEquiv k d (q j : B) := by
        have h := congrArg (fun f : R₀ →+* PowerSeries Bd ↦ f (q j)) hcoef
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom] at h
        exact h.trans rfl
      simp only [map_add, map_mul, map_pow, hQ_φ₀, hR_φ₀, hqj,
        Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coe_pow]
      rfl
    rw [hcoef, hvars] at h1
    exact h1
  have heval_eqH_zero : ∀ k' : Fin r, ∀ t : Fin (2 * e), φ₀ (eqH k' t) = 0 := by
    intro k' t
    have hrem : (redSub k d e n q (h k') %ₘ Q2_red).map φ₀ =
        (redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) := by
      rw [Polynomial.map_modByMonic φ₀ hQ2_monic, hQ2_φ₀]
    have hdvd_diff : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k')).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ (h k')]
      have hy_ps : MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) (h k') = 0 := by
        have hhom := MvPolynomial.hom_eval₂ (h k') MvPolynomial.coeToMvPowerSeries.ringHom
          (MvPowerSeries.finSuccEquiv k d).toRingHom y
        have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
            fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
        rw [hfun] at hhom
        rw [← hhom, hh_zero k', map_zero]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hcoeSub_diff j)) (h k')
      rw [hy_ps, sub_zero] at hdiff
      exact Ideal.mem_span_singleton.mp hdiff
    have hdvd_rem : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k') %ₘ Q2_red).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) : Bd[X]) =
          (redSub k d e n q (h k')).map φ₀ -
            (Q_PS ^ 2) * ((redSub k d e n q (h k')).map φ₀ /ₘ (Q_PS ^ 2)) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ (Q_PS ^ 2))
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ₀).degree <
        (Q_PS ^ 2).natDegree := by
      have hnat : (Q_PS ^ 2).natDegree = 2 * e := by
        rw [hQ_dist.monic.natDegree_pow, hQ_deg, mul_comm]
      rw [hnat, hrem]
      refine (Polynomial.degree_modByMonic_lt _ (hQ_dist.monic.pow 2)).trans_eq ?_
      rw [Polynomial.degree_eq_natDegree (hQ_dist.monic.pow 2).ne_zero, hnat]
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ2_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff t.1) hrem0
    simpa [eqH, Polynomial.coeff_map] using this
  have heval_eqD_zero : ∀ l : Fin e, φ₀ (eqD l) = 0 := by
    intro l
    have hrem : (redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ =
        (redSub k d e n q δ₀).map φ₀ %ₘ Q_PS := by
      rw [Polynomial.map_modByMonic φ₀ (redQ_monic k d e n he_pos), hQ_φ₀]
    have hQ_dvd_Q2 : (Q_PS : PowerSeries Bd) ∣ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) := by
      rw [sq, Polynomial.coe_mul]; exact dvd_mul_right _ _
    have hdvd_diff : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ δ₀]
      have hsub := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {(Q_PS : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hQ_dvd_Q2.trans (hcoeSub_diff j))) δ₀
      have hhom := (MvPolynomial.hom_eval₂ δ₀ MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPowerSeries.finSuccEquiv k d).toRingHom y).symm
      have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
          fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
      rw [hfun] at hhom
      change MvPolynomial.eval₂ _ (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) δ₀ =
        MvPowerSeries.finSuccEquiv k d
          (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀) at hhom
      rw [hhom, hΔ_eq] at hsub
      have hmem := Ideal.add_mem _ hsub (Ideal.mem_span_singleton.mpr ⟨u_PS, rfl⟩)
      rw [sub_add_cancel] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    have hdvd_rem : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q δ₀).map φ₀ %ₘ Q_PS : Bd[X]) =
          (redSub k d e n q δ₀).map φ₀ -
            Q_PS * ((redSub k d e n q δ₀).map φ₀ /ₘ Q_PS) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ Q_PS)
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀).degree <
        Q_PS.natDegree := by
      rw [hrem]
      refine (Polynomial.degree_modByMonic_lt _ hQ_dist.monic).trans_eq ?_
      exact Polynomial.degree_eq_natDegree hQ_dist.monic.ne_zero
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff l.1) hrem0
    simpa [eqD, Polynomial.coeff_map] using this
  let varEq := Fintype.equivFin (RedVar e n)
  let eqType := (Fin r × Fin (2 * e)) ⊕ Fin e
  let sysEq := Fintype.equivFin eqType
  let sysFin : Fin (Fintype.card eqType) →
      MvPolynomial (Fin (Fintype.card (RedVar e n))) Rd :=
    fun i ↦ MvPolynomial.rename varEq (Sum.elim (fun p ↦ eqH p.1 p.2) eqD (sysEq.symm i))
  let yFin : Fin (Fintype.card (RedVar e n)) → Bd := fun i ↦ u₀ (varEq.symm i)
  have hsysFin_zero : ∀ i : Fin (Fintype.card eqType),
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom yFin (sysFin i) = 0 := by
    intro i
    dsimp only [sysFin]
    rw [MvPolynomial.eval₂_rename]
    have hcomp : yFin ∘ varEq = u₀ := by funext v; simp [yFin]
    rw [hcomp]
    rcases sysEq.symm i with ⟨k', t⟩ | l
    · exact heval_eqH_zero k' t
    · exact heval_eqD_zero l
  obtain ⟨aFin, haFin_sol, haFin_sub⟩ := ih sysFin yFin hsysFin_zero N
  let u_alg : RedVar e n → Ad := fun v ↦ aFin (varEq v)
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  have hQ_alg_monic : ((redQ k d e n).map φ_alg).Monic :=
    (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : ((redQ k d e n).map φ_alg).natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  have hQ2_alg_monic : (((redQ k d e n).map φ_alg) ^ 2).Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : (((redQ k d e n).map φ_alg) ^ 2).natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  refine ⟨u_alg, fun v ↦ by simpa [u_alg, yFin] using haFin_sub (varEq v), ?_, ?_⟩
  · intro k'
    have hrem_zero :
        (redSub k d e n q (h k')).map φ_alg %ₘ ((redQ k d e n).map φ_alg ^ 2) = 0 := by
      rw [← Polynomial.map_pow, ← show Q2_red = redQ k d e n ^ 2 from rfl,
        ← Polynomial.map_modByMonic φ_alg hQ2_monic]
      refine Polynomial.ext fun t ↦ ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases ht : t < 2 * e
      · have hi := haFin_sol (sysEq (Sum.inl (k', ⟨t, ht⟩)))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at ht
        have hlt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ_alg).degree < (2 * e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg hQ2_monic,
            show Q2_red.map φ_alg = (redQ k d e n).map φ_alg ^ 2 by simp [Q2_red]]
          refine (Polynomial.degree_modByMonic_lt _ hQ2_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ2_alg_monic.ne_zero, hQ2_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr ht))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ2_alg_monic).mp hrem_zero
  · have hrem_zero : (redSub k d e n q δ₀).map φ_alg %ₘ (redQ k d e n).map φ_alg = 0 := by
      rw [← Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
      refine Polynomial.ext fun l ↦ ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hl : l < e
      · have hi := haFin_sol (sysEq (Sum.inr ⟨l, hl⟩))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at hl
        have hlt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ_alg).degree < (e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
          refine (Polynomial.degree_modByMonic_lt _ hQ_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ_alg_monic.ne_zero, hQ_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr hl))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ_alg_monic).mp hrem_zero

private lemma approx_distinguished_approx_sol {k : Type*} [Field k] {d n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (K : ℕ) :
    let e := ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat
    ∃ (a₀ : Fin n → AlgPowSer k (d + 1)) (q_elem v : AlgPowSer k (d + 1)),
      (∀ j : Fin n, (a₀ j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (K + 2 * e)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (e + 1)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ^ 2 ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (2 * e + 1)) ∧
      IsUnit v ∧
      MvPolynomial.eval a₀
        (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v ∧
      (∀ k' : Fin r, ∃ w : AlgPowSer k (d + 1),
        (w : MvPowerSeries (Fin (d + 1)) k) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ K ∧
        MvPolynomial.eval a₀
          (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
            (h k')) = q_elem ^ 2 * w) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Δ_y : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀
  let Δ_PS : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y
  set e : ℕ := (Δ_PS.map (residue Bd)).order.toNat
  obtain ⟨Q_PS, u_PS, hWP⟩ := PowerSeries.exists_isWeierstrassFactorization hΔ_reg
  have hQ_deg : Q_PS.natDegree = e := hWP.natDegree_eq_toNat_order_map
  have hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal Bd) := hWP.isDistinguishedAt
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  have hQ2_reg : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) ≠ 0 := by
    have hmap : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        (((Q_PS ^ 2).map (residue Bd) : (ResidueField Bd)[X]) :
          PowerSeries (ResidueField Bd)) := by
      rw [Polynomial.polynomial_map_coe]
    rw [hmap]
    exact mod_cast Polynomial.map_monic_ne_zero (f := residue Bd) hQ2_dist.monic
  have hQ2_ord : (((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd)).order.toNat =
      2 * e := by
    have h1 : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        PowerSeries.X ^ (2 * e) := by
      erw [Polynomial.coe_pow, map_pow, ← Polynomial.polynomial_map_coe, hQ_dist.map_eq_X_pow,
        hQ_deg, Polynomial.coe_pow, Polynomial.coe_X, ← pow_mul, mul_comm e 2]
    rw [h1, PowerSeries.order_X_pow]
    simp
  let y_PS : Fin n → PowerSeries Bd := fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)
  let q_PS : Fin n → PowerSeries Bd :=
    fun j ↦ y_PS j /ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  let r_PS : Fin n → Bd[X] :=
    fun j ↦ y_PS j %ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  have hy_div : ∀ j : Fin n,
      y_PS j = ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * q_PS j + (r_PS j : PowerSeries Bd) :=
    fun j ↦ PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod (y_PS j) hQ2_reg
  have hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ) := fun j ↦ by
    have hlt :=
      PowerSeries.degree_weierstrassMod_lt (y_PS j) ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
    rwa [hQ2_ord] at hlt
  let N : ℕ := K + 2 * e
  let q : Fin n → R₀ := fun j ↦ ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)).truncTotal N
  obtain ⟨u_alg, hu_sub, hQ2_dvd_H, hQ_dvd_D⟩ :=
    approx_distinguished_red_ih ih μ h y hh_zero Q_PS u_PS he_pos hQ_deg hQ_dist hWP.eq_mul
      q q_PS r_PS hy_div hr_deg N
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  let Q_alg : Ad[X] := (redQ k d e n).map φ_alg
  have hQ_alg_monic : Q_alg.Monic := (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : Q_alg.natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  let Q2_alg : Ad[X] := Q_alg ^ 2
  have hQ2_alg_monic : Q2_alg.Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : Q2_alg.natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  let q_elem : A := evalX0Alg k d Q_alg
  have heq_alg : Ad.val.toRingHom.comp φ_alg =
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom
        (fun v ↦ (u_alg v : Bd)) := by
    apply RingHom.ext; intro x
    exact MvPolynomial.hom_eval₂ x (algebraMap Rd Ad) Ad.val.toRingHom u_alg
  have hQ_diff : (q_elem : B) -
      (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) ∈ maximalIdeal B ^ N := by
    have hdiff_ps : (Q_alg.map Ad.val.toRingHom - Q_PS : Bd[X]) =
        ∑ l : Fin e, Polynomial.C ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) *
          Polynomial.X ^ l.1 := by
      have hQ_algB : Q_alg.map Ad.val.toRingHom =
          Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u_alg (Sum.inl l) : Bd) *
            Polynomial.X ^ l.1 := by
        dsimp only [Q_alg]
        rw [Polynomial.map_map, heq_alg, map_redQ]
      rw [hQ_algB]
      conv_lhs => rhs; rw [eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← sub_mul, ← map_sub]
    have hdiff_coe : ((q_elem : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) =
        ∑ l : Fin e, shiftPS k d ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) * X 0 ^ l.1 := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change MvPowerSeries.finSuccEquiv k d ((evalX0Alg k d Q_alg : B) - _) = _
      rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
        finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
    rw [hdiff_coe]
    refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ ?_
    exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inl l))
  let a₀ : Fin n → A := fun j ↦
    q_elem ^ 2 * algebraMap R₀ A (q j) + evalX0Alg k d ((redR k d e n j).map φ_alg)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ N := fun j ↦ by
    have h2 : (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) ∈
        maximalIdeal B ^ N := by
      have hdiff_ps : (((redR k d e n j).map φ_alg).map Ad.val.toRingHom - r_PS j : Bd[X]) =
          ∑ t : Fin (2 * e),
            Polynomial.C ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) *
              Polynomial.X ^ t.1 := by
        have hR_algB : ((redR k d e n j).map φ_alg).map Ad.val.toRingHom =
            ∑ t : Fin (2 * e), Polynomial.C (u_alg (Sum.inr (j, t)) : Bd) *
              Polynomial.X ^ t.1 := by
          rw [Polynomial.map_map, heq_alg, map_redR]
        rw [hR_algB]
        conv_lhs => rhs; rw [eval_lt_sum (2 * e) (r_PS j) (hr_deg j)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← sub_mul, ← map_sub]
      have hdiff_coe : ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) =
          ∑ t : Fin (2 * e),
            shiftPS k d ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) * X 0 ^ t.1 := by
        apply (MvPowerSeries.finSuccEquiv k d).injective
        rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
          ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
          finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
      rw [hdiff_coe]
      refine Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_right _ _ ?_
      exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inr (j, t)))
    have h3 : ((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) ∈
        maximalIdeal B ^ N := by
      have hsub := Submodule.neg_mem _
        (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries
          ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) N)
      rw [neg_sub] at hsub; exact hsub
    have hQ2_diff : (q_elem : B) ^ 2 -
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 ∈
        maximalIdeal B ^ N := by
      have heq : (q_elem : B) ^ 2 -
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 =
          ((q_elem : B) - (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) *
            ((q_elem : B) + (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) := by
        ring
      rw [heq]; exact Ideal.mul_mem_right _ _ hQ_diff
    have hy_orig : y j =
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
          (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) +
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change y_PS j = _
      rw [map_add, map_mul, map_pow, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply, ← Polynomial.coe_pow]
      exact hy_div j
    have ha₀_val : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
        (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
    have hcomb : (a₀ j : B) - y j =
        ((q_elem : B) ^ 2 -
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2) *
          ((q j : R₀) : B) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
            (((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) +
          ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
            (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) := by
      have ha₀_val' : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
          (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
      rw [ha₀_val', hy_orig]
      set xq : B := (q_elem : B)
      set xQ : B := (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)
      set xqj : B := ((q j : R₀) : B)
      set xqp : B := (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)
      set xr : B := (evalX0Alg k d ((redR k d e n j).map φ_alg) : B)
      set xrp : B := (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)
      ring
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hQ2_diff)
      (Ideal.mul_mem_left _ _ h3)) h2
  have hq_elem_notMem : (q_elem : B) ∉ maximalIdeal B ^ (e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (q_elem : B) (e + 1)).mp hmem
      (Finsupp.single 0 e) (by simp)
    have hcons : Finsupp.cons e (0 : Fin d →₀ ℕ) = Finsupp.single 0 e := by
      ext j; cases j using Fin.cases <;> simp
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 e) (q_elem : B) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff e (MvPowerSeries.finSuccEquiv k d (q_elem : B))) := by
      rw [← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ_alg_deg, ← Polynomial.leadingCoeff, hQ_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  have hq_elem2_notMem : ((q_elem : B) ^ 2) ∉ maximalIdeal B ^ (2 * e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff ((q_elem : B) ^ 2) (2 * e + 1)).mp
      hmem (Finsupp.single 0 (2 * e)) (by rw [Finsupp.degree_single]; omega)
    have hcons : Finsupp.cons (2 * e) (0 : Fin d →₀ ℕ) = Finsupp.single 0 (2 * e) := by
      ext j; cases j using Fin.cases <;> simp
    have hq2_eq : (q_elem : B) ^ 2 = (evalX0Alg k d Q2_alg : B) := by
      simp [q_elem, Q2_alg]
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 (2 * e)) ((q_elem : B) ^ 2) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff (2 * e)
            (MvPowerSeries.finSuccEquiv k d (evalX0Alg k d Q2_alg : B))) := by
      rw [hq2_eq, ← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv,
        coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ2_alg_deg, ← Polynomial.leadingCoeff, hQ2_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  obtain ⟨gD, hgD⟩ := hQ_dvd_D
  let v : A := evalX0Alg k d gD
  have hδ₀_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) = q_elem * v := by
    have h1 := congrArg (evalX0Alg k d) hgD
    rw [map_mul, evalX0Alg_eval_redSub] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, q_elem, v, algHom, δ₀] using h1
  have hv_unit : IsUnit v := by
    have hdiff_δ : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y ∈
        maximalIdeal B ^ N := by
      rw [hval_eval δ₀]
      exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub δ₀
    let u_y : B := (MvPowerSeries.finSuccEquiv k d).symm u_PS
    have hΔ_eq : Δ_y = (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) * u_y := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change Δ_PS = _
      rw [map_mul, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply]
      exact hWP.eq_mul
    have hmul_mem : (q_elem : B) * ((v : B) - u_y) ∈ maximalIdeal B ^ (K + e + e) := by
      have hval_fac : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) =
          (q_elem : B) * (v : B) := by
        rw [hδ₀_fac]; rfl
      have hcomb : (q_elem : B) * ((v : B) - u_y) =
          (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) *
              u_y := by
        rw [hval_fac, hΔ_eq]; ring
      rw [hcomb]
      have hmemN : (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) * u_y ∈
          maximalIdeal B ^ N :=
        Ideal.add_mem _ hdiff_δ (Ideal.mul_mem_right _ _ (neg_mem_iff.mp (by rwa [neg_sub])))
      exact Ideal.pow_le_pow_right (by omega : K + e + e ≤ N) hmemN
    have hv_sub : (v : B) - u_y ∈ maximalIdeal B ^ (K + e) :=
      mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem_notMem hmul_mem
    have hv_sub1 : (v : B) - u_y ∈ maximalIdeal B :=
      Ideal.pow_le_self (by omega : K + e ≠ 0) hv_sub
    have hu_unit : IsUnit u_y :=
      hWP.isUnit.map (MvPowerSeries.finSuccEquiv k d).symm.toRingEquiv.toRingHom
    have hu_const : MvPowerSeries.constantCoeff u_y ≠ 0 :=
      (MvPowerSeries.isUnit_iff_constantCoeff.mp hu_unit).ne_zero
    have hv_const : MvPowerSeries.constantCoeff (v : B) ≠ 0 := by
      have hc0 : MvPowerSeries.constantCoeff ((v : B) - u_y) = 0 := by
        simpa using mvPowerSeries_mem_maximalIdeal_iff_constantCoeff.mp hv_sub1
      rw [map_sub, sub_eq_zero] at hc0
      rw [hc0]; exact hu_const
    exact (isUnit_algPowSer_iff v).mpr hv_const
  refine ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, hq_elem2_notMem, hv_unit, hδ₀_fac, ?_⟩
  intro k'
  obtain ⟨gH, hgH⟩ := hQ2_dvd_H k'
  let w : A := evalX0Alg k d gH
  have hh_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    have h1 := congrArg (evalX0Alg k d) hgH
    rw [map_mul, evalX0Alg_eval_redSub, map_pow] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, algHom] using h1
  have hw_memB : (w : B) ∈ maximalIdeal B ^ K := by
    refine mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem2_notMem ?_
    change valA (q_elem ^ 2 * w) ∈ maximalIdeal B ^ (K + 2 * e)
    rw [← hh_fac, hval_eval (h k')]
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub (h k')
    rwa [hh_zero k', sub_zero] at hdiff
  exact ⟨w, hw_memB, hh_fac⟩

/-- Abstract Hensel lifting step over an arbitrary Henselian local domain `A`.
Keeping `A` abstract avoids `whnf` unfolding `AlgPowSer` during Henselian lifting. -/
private lemma approx_hensel_abstract {k : Type*} [Field k] [CharZero k] {d : ℕ}
    {R₀ : Type*} [CommRing R₀] {m n r : ℕ} (algHom : R₀ →+* AlgPowSer k d)
    (F : Fin m → MvPolynomial (Fin n) R₀) (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) R₀) (s : MvPolynomial (Fin n) R₀)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (a₀ : Fin n → AlgPowSer k d) (q_elem v : AlgPowSer k d) (hq_ne : q_elem ≠ 0) (hv_unit : IsUnit v)
    (hδ₀_fac : MvPolynomial.eval a₀
      (MvPolynomial.map algHom (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v)
    {K : ℕ} (hK_pos : 0 < K)
    (hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal (AlgPowSer k d) ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w)
    (hs_ne_J : ∀ a : Fin n → AlgPowSer k d,
      (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal (AlgPowSer k d) ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0) :
    ∃ a : Fin n → AlgPowSer k d,
      (∀ i : Fin m, MvPolynomial.eval₂ algHom a (F i) = 0) ∧
      (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal (AlgPowSer k d) ^ K) := by
  classical
  let A := AlgPowSer k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let hA : Fin r → MvPolynomial (Fin n) A := fun k' ↦ MvPolynomial.map algHom (h k')
  let hR : Fin r → MvPolynomial (Fin r) A := fun k' ↦ restrictVarsHom μ a₀ (hA k')
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri, map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_ne : (jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ≠ 0 := by
    rw [hdet_eq, hδ₀_fac]
    exact mul_ne_zero hq_ne hv_unit.ne_zero
  let J : Ideal A := maximalIdeal A ^ K
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈
      Ideal.span {(jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ^ 2} * J := by
    intro k'
    have heq : (fun i : Fin n ↦
        if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
        else a₀ i) = a₀ := by
      funext i
      split_ifs with h'
      · rw [Classical.choose_spec h']
      · rfl
    rw [eval_restrictVarsHom, heq, hdet_eq, hδ₀_fac]
    obtain ⟨w, hw_memA, hh_fac⟩ := hw_mem k'
    let uinv : A := (hv_unit.unit⁻¹ : Aˣ)
    have hh_eq : MvPolynomial.eval a₀ (hA k') = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by
      dsimp only [hA]
      rw [hh_fac]
      calc q_elem ^ 2 * w = q_elem ^ 2 * ((v * uinv) ^ 2 * w) := by simp [uinv]
        _ = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by ring
    rw [hh_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left J _ hw_memA)
  obtain ⟨b, hb_sol, hb_in_J⟩ :=
    exists_algPowSer_mvPolynomial_eval_eq_zero_of_det_ne_zero hR (fun j ↦ a₀ (μ j)) hK_pos
      hdet_ne hh_mem
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_in_J (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  refine ⟨a, ?_, ha_sub_a₀⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := hs_ne_J a ha_sub_a₀
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

/-- Distinguished-Weierstrass step (`0 < e`): reduces `(d + 1)`-variable triangular equations
modulo `Q^2` and `Q` to `d` variables, applies the induction hypothesis at `d`, lifts via
Cramer–Bourbaki multivariable Hensel lifting, and cancels the non-unit factor by order
cancellation. -/
private lemma approx_step_distinguished {k : Type*} [Field k] [CharZero k] {d m n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  set e : ℕ := ((MvPowerSeries.finSuccEquiv k d
    (MvPolynomial.eval₂ coeHom y δ₀)).map (residue (MvPowerSeries (Fin d) k))).order.toNat
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  have hKN : K ≤ K + 2 * e := Nat.le_add_right K (2 * e)
  obtain ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, _, hv_unit, hδ₀_fac, hq2_h⟩ :=
    approx_distinguished_approx_sol ih y μ h hh_zero hΔ_reg he_pos K
  have hq_elem_ne : q_elem ≠ 0 := fun h0 ↦
    hq_elem_notMem (by rw [h0, ZeroMemClass.coe_zero]; exact Ideal.zero_mem _)
  have hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal A ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    intro k'
    obtain ⟨w, hw_memB, hh_fac⟩ := hq2_h k'
    exact ⟨w, (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K w).mpr hw_memB, hh_fac⟩
  have hs_ne_J : ∀ a : Fin n → A, (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro a ha_sub_a₀ h0
    have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
      have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
      have h2 : (a₀ i : B) - y i ∈ maximalIdeal B ^ K :=
        Ideal.pow_le_pow_right hKN (ha₀_sub i)
      have hsum := Ideal.add_mem _ h1 h2
      have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
      rwa [hadd] at hsum
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq := MvPolynomial.hom_eval₂ s algHom valA a
      rw [show valA.comp algHom = coeHom from rfl] at heq
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  obtain ⟨a, ha_sol, ha_sub⟩ := approx_hensel_abstract algHom F μ h s htri hspan a₀ q_elem v
    hq_elem_ne hv_unit hδ₀_fac hK_pos hw_mem hs_ne_J
  refine ⟨a, ha_sol, fun j ↦ ?_⟩
  have h1 : (a j : B) - (a₀ j : B) ∈ maximalIdeal B ^ K :=
    (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub j)
  have h0 : (a₀ j : B) - y j ∈ maximalIdeal B ^ K :=
    Ideal.pow_le_pow_right hKN (ha₀_sub j)
  have hsum := Ideal.add_mem _ h1 h0
  have hadd : (a j : B) - (a₀ j : B) + ((a₀ j : B) - y j) = (a j : B) - y j := by ring
  rw [hadd] at hsum
  exact Ideal.pow_le_pow_right hc_le hsum

end ApproxSteps

section MainTheorem

/-- **Artin Approximation for `AlgPowSer`**:
Given a field `k` of characteristic `0`, a dimension `d : ℕ`, a finite system of polynomial
equations `F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k)`, a formal power series
solution `y : Fin n → MvPowerSeries (Fin d) k`, and a precision `c : ℕ`, there exists an
algebraic power series solution `a : Fin n → AlgPowSer k d` agreeing with `y` modulo
`maximalIdeal (MvPowerSeries (Fin d) k) ^ c`. -/
theorem exists_algPowSer_eval_eq_zero_of_mvPowerSeries
    (k : Type*) [Field k] [CharZero k] :
    ∀ (d : ℕ) {m n : ℕ}
      (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k))
      (y : Fin n → MvPowerSeries (Fin d) k),
      (∀ i : Fin m,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (F i) = 0) →
      ∀ c : ℕ, ∃ a : Fin n → AlgPowSer k d,
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))
            a (F i) = 0) ∧
        (∀ j : Fin n,
          (a j : MvPowerSeries (Fin d) k) - y j ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c)
  | 0, m, n, F, y, hy, c => by
    let a : Fin n → AlgPowSer k 0 := fun j ↦
      algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)
        (MvPolynomial.C (MvPowerSeries.constantCoeff (y j)))
    have ha_eq : ∀ j : Fin n, (a j : MvPowerSeries (Fin 0) k) = y j := fun j ↦ by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0
      subst hα
      change MvPowerSeries.constantCoeff
          ((MvPolynomial.C (MvPowerSeries.constantCoeff (y j)) : MvPolynomial (Fin 0) k) :
            MvPowerSeries (Fin 0) k) =
        MvPowerSeries.constantCoeff (y j)
      simp [MvPolynomial.coe_C]
    refine ⟨a, fun i ↦ ?_, fun j ↦ by rw [ha_eq j, sub_self]; exact Ideal.zero_mem _⟩
    apply Subtype.ext
    change ((MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) a (F i) :
        AlgPowSer k 0) : MvPowerSeries (Fin 0) k) = 0
    have hhom := MvPolynomial.hom_eval₂ (F i)
      (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) (AlgPowSer k 0).val.toRingHom a
    rw [show (AlgPowSer k 0).val.toRingHom.comp
        (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) =
        MvPolynomial.coeToMvPowerSeries.ringHom from rfl] at hhom
    change (AlgPowSer k 0).val.toRingHom _ = 0
    rw [hhom]
    have hfun : (fun j ↦ (AlgPowSer k 0).val.toRingHom (a j)) = y := funext ha_eq
    rw [hfun]
    exact hy i
  | d + 1, m, n, F, y, hy, c => by
    let R₀ := MvPolynomial (Fin (d + 1)) k
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    let evY : MvPolynomial (Fin n) R₀ →+* B :=
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom y
    let P : Ideal (MvPolynomial (Fin n) R₀) := RingHom.ker evY
    have hP_prime : P.IsPrime := RingHom.ker_isPrime evY
    have hmemP : ∀ i : Fin m, F i ∈ P := fun i ↦ RingHom.mem_ker.mpr (hy i)
    obtain ⟨r, μ, h, s, hh_mem, htri, hdiag, hs_notMem, hspanP⟩ :=
      exists_triangular_jacobian_of_prime
        MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPolynomial.coe_injective (R := k) (σ := Fin (d + 1))) y
    let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
    have hδ₀_notMem : δ₀ ∉ P := fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := (hP_prime.prod_mem_iff).mp hmem
      exact hdiag j hj
    have hδ₀_ne : evY δ₀ ≠ 0 := fun h0 ↦ hδ₀_notMem (RingHom.mem_ker.mpr h0)
    have hs_ne : evY s ≠ 0 := fun h0 ↦ hs_notMem (RingHom.mem_ker.mpr h0)
    have hδ_ne : evY (s * δ₀) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs_ne hδ₀_ne
    obtain ⟨csh, m_ord, hm_ord⟩ :=
      exists_shear_constantCoeff_finSuccEquiv_ne_zero k d hδ_ne
    let shPoly := (shearPolyHom k d csh).toRingHom
    let F' : Fin m → MvPolynomial (Fin n) R₀ := fun i ↦ MvPolynomial.map shPoly (F i)
    let h' : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦ MvPolynomial.map shPoly (h j)
    let s' : MvPolynomial (Fin n) R₀ := MvPolynomial.map shPoly s
    let y' : Fin n → B := fun j ↦ shearPS k d csh (y j)
    have hh'_zero : ∀ j : Fin r,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (h' j) = 0 := fun j ↦ by
      have hj : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0 :=
        RingHom.mem_ker.mp (hh_mem j)
      rw [eval₂_shearPS, hj, map_zero]
    have htri' : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h' j) = 0 :=
      fun j j' hlt ↦ by rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
    let δ₀' : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h' j)
    have hδ₀'_eq : δ₀' = MvPolynomial.map shPoly δ₀ := by
      simp only [δ₀', δ₀, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.pderiv_map
    have hs'_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' ≠ 0 := by
      rw [eval₂_shearPS]
      exact fun h0 ↦ hs_ne ((shearPS k d csh).injective (h0.trans (map_zero _).symm))
    have hspan' : ∀ i : Fin m, s' * F' i ∈ Ideal.span (Set.range h') := fun i ↦ by
      have hmap : MvPolynomial.map shPoly (s * F i) ∈ Ideal.span (Set.range h') := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspanP (F i) (hmemP i))
        · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨j, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro p₁ p₂ _ _ hp₁ hp₂; rw [map_add]; exact Ideal.add_mem _ hp₁ hp₂
        · intro c' p _ hp; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hp
      rwa [map_mul] at hmap
    let Δ_y' : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' δ₀'
    let Δ_PS' : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y'
    have hΔ_reg : Δ_PS'.map (residue Bd) ≠ 0 := by
      have hprod_ne : (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀)))).map
          (residue Bd) ≠ 0 := by
        intro h0
        have hm := congrArg (PowerSeries.coeff m_ord) h0
        rw [PowerSeries.coeff_map, map_zero] at hm
        have hconst : MvPowerSeries.constantCoeff
            (PowerSeries.coeff m_ord
              (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))))) = 0 := by
          have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hm
          rwa [mvPowerSeries_mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot,
            Ideal.mem_bot] at hmem
        exact hm_ord hconst
      have hfac : MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))) =
          MvPowerSeries.finSuccEquiv k d
            (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s') * Δ_PS' := by
        have h1 : shearPS k d csh (evY (s * δ₀)) =
            MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' * Δ_y' := by
          change shearPS k d csh
              (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (s * δ₀)) = _
          rw [MvPolynomial.eval₂_mul, map_mul, ← eval₂_shearPS, ← eval₂_shearPS,
            ← hδ₀'_eq]
        rw [h1, map_mul]
      rw [hfac, map_mul] at hprod_ne
      exact right_ne_zero_of_mul hprod_ne
    have hstep' : ∃ a' : Fin n → AlgPowSer k (d + 1),
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap R₀ (AlgPowSer k (d + 1))) a' (F' i) = 0) ∧
        (∀ j : Fin n, (a' j : B) - y' j ∈ maximalIdeal B ^ c) := by
      rcases Nat.eq_zero_or_pos (Δ_PS'.map (residue Bd)).order.toNat with he0 | he_pos
      · have hunit : MvPowerSeries.constantCoeff Δ_y' ≠ 0 := by
          have hcoeff0 : PowerSeries.coeff 0 (Δ_PS'.map (residue Bd)) ≠ 0 :=
            he0 ▸ PowerSeries.coeff_order hΔ_reg
          rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff0
          intro hconst
          apply hcoeff0
          rw [IsLocalRing.residue_eq_zero_iff, mvPowerSeries_mem_maximalIdeal_iff_constantCoeff]
          have heq : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff Δ_PS') =
              MvPowerSeries.constantCoeff Δ_y' := by
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
              MvPowerSeries.coeff_coeff_finSuccEquiv,
              Finsupp.cons_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          rw [heq, hconst]
          exact Ideal.zero_mem _
        exact approx_step_unit F' y' μ h' s' hh'_zero htri' hunit hs'_ne hspan' c
      · exact approx_step_distinguished
          (exists_algPowSer_eval_eq_zero_of_mvPowerSeries k d)
          F' y' μ h' s' hh'_zero htri' hΔ_reg he_pos hs'_ne hspan' c
    obtain ⟨a', ha'_sol, ha'_sub⟩ := hstep'
    refine ⟨fun j ↦ (algShear k d csh).symm (a' j), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [eval₂_algShear_symm, ha'_sol i, map_zero]
    · have hsub : ((algShear k d csh).symm (a' j) : B) - y j =
          (shearPS k d csh).symm ((a' j : B) - y' j) := by
        rw [map_sub, coe_algShear_symm,
          show (shearPS k d csh).symm (y' j) = y j from (shearPS k d csh).symm_apply_apply (y j)]
      rw [hsub]
      exact shearPS_symm_mem_maximalIdeal_pow k (d := d) csh c (ha'_sub j)
end MainTheorem
end BigCohenMacaulay

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ _ d m n F y hy c
  obtain ⟨a, ha_sol, ha_sub⟩ :=
    BigCohenMacaulay.exists_algPowSer_eval_eq_zero_of_mvPowerSeries k d F y hy c
  refine ⟨fun j ↦ (a j : MvPowerSeries (Fin d) k), fun j ↦ (a j).2, fun i ↦ ?_, ha_sub⟩
  have h1 := congrArg (BigCohenMacaulay.AlgPowSer k d).toSubring.subtype (ha_sol i)
  rw [map_zero] at h1
  have hhom := MvPolynomial.hom_eval₂ (F i)
    (algebraMap (MvPolynomial (Fin d) k) (BigCohenMacaulay.AlgPowSer k d))
    (BigCohenMacaulay.AlgPowSer k d).toSubring.subtype a
  rw [show (BigCohenMacaulay.AlgPowSer k d).toSubring.subtype.comp
      (algebraMap (MvPolynomial (Fin d) k) (BigCohenMacaulay.AlgPowSer k d)) =
      MvPolynomial.coeToMvPowerSeries.ringHom from rfl] at hhom
  exact hhom.symm.trans h1
