import OMAStatements.S_mo_171805
import Mathlib

/-! Shared definitions and lemma statements for mo-171805.
Proof that the proportion of regular sequences tends to 1 (no Cohen-Macaulay theory needed:
mixed sequences with the variables, associated primes, and a Tonelli argument on coefficients). -/

open MeasureTheory



namespace MO171805

open RingTheory.Sequence IsLocalRing OMA.S_mo_171805

section Algebra

variable {n : ℕ} {k : Type} [Field k]

/-- The list `[s_0, …, s_{i-1}, X_i, …, X_{n-1}]`. -/
noncomputable def Klist (s : Fin n → MvPowerSeries (Fin n) k) (i : ℕ) :
    List (MvPowerSeries (Fin n) k) :=
  (List.ofFn s).take i ++ (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop i

/-- `f` has order `≥ t`: all coefficients of total degree `< t` vanish. -/
def OrdGe (t : ℕ) (f : MvPowerSeries (Fin n) k) : Prop :=
  ∀ d : Fin n →₀ ℕ, d.degree < t → MvPowerSeries.coeff d f = 0

theorem B_ker_phi (n : ℕ) (k : Type) [Field k] :
    RingHom.ker (PowerSeries.constantCoeff.comp
      ((MvPowerSeries.finSuccEquiv k n : MvPowerSeries (Fin (n + 1)) k ≃ₐ[k]
        PowerSeries (MvPowerSeries (Fin n) k)) :
          MvPowerSeries (Fin (n + 1)) k →+* PowerSeries (MvPowerSeries (Fin n) k))) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 1)) k)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, RingHom.comp_apply, ← PowerSeries.X_dvd_iff,
    ← MvPowerSeries.finSuccEquiv_X_zero]
  exact map_dvd_iff (MvPowerSeries.finSuccEquiv k n)

theorem B_phi_surj (n : ℕ) (k : Type) [Field k] :
    Function.Surjective (PowerSeries.constantCoeff.comp
      ((MvPowerSeries.finSuccEquiv k n : MvPowerSeries (Fin (n + 1)) k ≃ₐ[k]
        PowerSeries (MvPowerSeries (Fin n) k)) :
          MvPowerSeries (Fin (n + 1)) k →+* PowerSeries (MvPowerSeries (Fin n) k))) := by
  intro s
  refine ⟨(MvPowerSeries.finSuccEquiv k n).symm (PowerSeries.C s), ?_⟩
  simp

theorem B_X_reg (n : ℕ) (k : Type) [Field k] (j : Fin n) :
    IsSMulRegular (MvPowerSeries (Fin n) k) (MvPowerSeries.X j : MvPowerSeries (Fin n) k) := by
  intro a b h
  have hX : (MvPowerSeries.X j : MvPowerSeries (Fin n) k) ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) h0
    simp [MvPowerSeries.coeff_X] at this
  exact mul_left_cancel₀ hX h

open Pointwise in
theorem B_vars_succ (n : ℕ) (k : Type) [Field k]
    (ih : IsRegular (MvPowerSeries (Fin n) k)
      (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k))) :
    IsRegular (MvPowerSeries (Fin (n + 1)) k)
      (List.ofFn fun j : Fin (n + 1) => (MvPowerSeries.X j : MvPowerSeries (Fin (n + 1)) k)) := by
  set φ := (PowerSeries.constantCoeff.comp
      ((MvPowerSeries.finSuccEquiv k n : MvPowerSeries (Fin (n + 1)) k ≃ₐ[k]
        PowerSeries (MvPowerSeries (Fin n) k)) :
          MvPowerSeries (Fin (n + 1)) k →+* PowerSeries (MvPowerSeries (Fin n) k))) with hφ
  have h1 : ((MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 1)) k) •
      (⊤ : Submodule (MvPowerSeries (Fin (n + 1)) k) (MvPowerSeries (Fin (n + 1)) k))) =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 1)) k)} := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Ideal.mul_top _
  let e : QuotSMulTop (MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 1)) k)
      (MvPowerSeries (Fin (n + 1)) k) ≃+ MvPowerSeries (Fin n) k :=
    (Submodule.quotEquivOfEq _ _ h1).toAddEquiv.trans
      ((Ideal.quotEquivOfEq (B_ker_phi n k).symm).trans
        (RingHom.quotientKerEquivOfSurjective (B_phi_surj n k))).toAddEquiv
  have he_mk : ∀ y, e (Submodule.Quotient.mk y) = φ y := fun y => rfl
  have he : ∀ (r : MvPowerSeries (Fin (n + 1)) k) x, e (r • x) = φ r • e x := by
    intro r x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, he_mk, he_mk, smul_eq_mul, smul_eq_mul, map_mul]
  have hl : (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)) =
      (List.ofFn fun j : Fin n =>
        (MvPowerSeries.X j.succ : MvPowerSeries (Fin (n + 1)) k)).map φ := by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [φ, MvPowerSeries.finSuccEquiv_X_succ]
  rw [List.ofFn_succ, isRegular_cons_iff]
  refine ⟨B_X_reg (n + 1) k 0, ?_⟩
  refine (AddEquiv.isRegular_congr (e := e) ?_).mpr (hl ▸ ih)
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun r _ x => he r x

/-- [L1a] The variables form a regular sequence. -/
theorem vars_isRegular (n : ℕ) (k : Type) [Field k] :
    IsRegular (MvPowerSeries (Fin n) k)
      (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    exact IsRegular.nil _ _
  | succ n ih => exact B_vars_succ n k ih

/-- the `i`-th cofactor in the decomposition `f = ∑ X i * A_g f i` -/
noncomputable def A_g (f : MvPowerSeries (Fin n) k) (i : Fin n) : MvPowerSeries (Fin n) k :=
  fun e => if ∀ j < i, e j = 0 then MvPowerSeries.coeff (e + Finsupp.single i 1) f else 0

theorem A_coeff_X_mul_g (f : MvPowerSeries (Fin n) k) (i : Fin n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * A_g f i) =
      if Finsupp.single i 1 ≤ d ∧ ∀ j < i, d j = 0 then MvPowerSeries.coeff d f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hd : Finsupp.single i 1 ≤ d
  · have hsub : ∀ j < i, (d - Finsupp.single i 1 : Fin n →₀ ℕ) j = d j := by
      intro j hj
      simp [(ne_of_lt hj).symm]
    rw [if_pos hd, MvPowerSeries.coeff_apply, A_g, tsub_add_cancel_of_le hd]
    by_cases hc : ∀ j < i, d j = 0
    · rw [if_pos (fun j hj => (hsub j hj).trans (hc j hj)), if_pos ⟨hd, hc⟩]
    · rw [if_neg (fun (h : ∀ j < i, (d - Finsupp.single i 1 : Fin n →₀ ℕ) j = 0) =>
          hc (fun j hj => (hsub j hj).symm.trans (h j hj))),
        if_neg (fun h => hc h.2)]
  · rw [if_neg hd, if_neg (fun h => hd h.1)]

theorem A_decomp (f : MvPowerSeries (Fin n) k) (hf : MvPowerSeries.constantCoeff f = 0) :
    f = ∑ i, MvPowerSeries.X i * A_g f i := by
  ext d
  rw [map_sum]
  simp_rw [A_coeff_X_mul_g]
  by_cases hd0 : d = 0
  · subst hd0
    rw [Finset.sum_eq_zero]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · intro i _
      rw [if_neg]
      rintro ⟨h, -⟩
      have := h i
      simp at this
  · have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
    set i0 := d.support.min' hne with hi0
    rw [Finset.sum_eq_single i0]
    · rw [if_pos]
      refine ⟨?_, ?_⟩
      · rw [Finsupp.single_le_iff]
        have := Finset.min'_mem d.support hne
        rw [Finsupp.mem_support_iff] at this
        exact Nat.one_le_iff_ne_zero.mpr this
      · intro j hj
        by_contra hj'
        have := Finset.min'_le d.support j (Finsupp.mem_support_iff.mpr hj')
        exact absurd hj (not_lt.mpr this)
    · intro i _ hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rw [Finsupp.single_le_iff] at h1
      have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
      have hle := Finset.min'_le d.support i hmem
      have hlt : i0 < i := lt_of_le_of_ne hle (Ne.symm hi)
      have := Finset.min'_mem d.support hne
      rw [Finsupp.mem_support_iff] at this
      exact this (h2 i0 hlt)
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem A_X_mem_max (i : Fin n) :
    (MvPowerSeries.X i : MvPowerSeries (Fin n) k) ∈ maximalIdeal (MvPowerSeries (Fin n) k) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem A_constantCoeff_of_mem_max (f : MvPowerSeries (Fin n) k)
    (hf : f ∈ maximalIdeal (MvPowerSeries (Fin n) k)) : MvPowerSeries.constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at hf
  by_contra h
  exact hf (IsUnit.mk0 _ h)

/-- [L1b] The variables generate the maximal ideal. -/
theorem ofList_vars (n : ℕ) (k : Type) [Field k] :
    Ideal.ofList (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)) =
      maximalIdeal (MvPowerSeries (Fin n) k) := by
  apply le_antisymm
  · rw [Ideal.ofList, Ideal.span_le]
    intro r hr
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    exact A_X_mem_max j
  · intro f hf
    rw [A_decomp f (A_constantCoeff_of_mem_max f hf)]
    refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
    simp only [Set.mem_ofPred_eq, List.mem_ofFn]
    exact ⟨i, rfl⟩

theorem A_g_ordGe (t : ℕ) (f : MvPowerSeries (Fin n) k) (hf : OrdGe (t + 1) f) (i : Fin n) :
    OrdGe t (A_g f i) := by
  intro d hd
  rw [MvPowerSeries.coeff_apply, A_g]
  split_ifs
  · apply hf
    rw [map_add, Finsupp.degree_single]
    omega
  · rfl

/-- [L7] Order `≥ t` implies membership in `m ^ t`. -/
theorem mem_pow_of_ordGe (t : ℕ) (f : MvPowerSeries (Fin n) k) (hf : OrdGe t f) :
    f ∈ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ t := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    have h0 : MvPowerSeries.constantCoeff f = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hf 0 (by simp)
    rw [A_decomp f h0, pow_succ']
    exact Ideal.sum_mem _ (fun i _ =>
      Ideal.mul_mem_mul (A_X_mem_max i) (ih _ (A_g_ordGe t f hf i)))

theorem B_WithBot_cancel (d : WithBot ℕ∞) (n : ℕ) (h : d + (n : WithBot ℕ∞) = (n : WithBot ℕ∞)) :
    d = 0 := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ + (n : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_inj, top_add] at h'
      exact ENat.top_ne_natCast n h'
    | coe d =>
      have h' : (((d + n : ℕ) : ℕ∞) : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_inj, Nat.cast_inj] at h'
      have : d = 0 := by omega
      subst this
      rfl

/-- [L3] A regular sequence of length `n` in `k[[x_1..x_n]]` generates an `m`-primary ideal. -/
theorem primary_of_isRegular (l : List (MvPowerSeries (Fin n) k)) (hl : l.length = n)
    (hreg : IsRegular (MvPowerSeries (Fin n) k) l) :
    ∃ M : ℕ, (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M ≤ Ideal.ofList l := by
  have h1 := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ (vars_isRegular n k)
  rw [ofList_vars n k, ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance),
    List.length_ofFn, zero_add] at h1
  have h2 := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hreg
  rw [hl, ← h1] at h2
  have hd := B_WithBot_cancel _ n h2
  have hK : Ring.KrullDimLE 0 (MvPowerSeries (Fin n) k ⧸ Ideal.ofList l) := by
    rw [Ring.krullDimLE_iff, hd]
    rfl
  rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal] at hK
  have hrad : maximalIdeal (MvPowerSeries (Fin n) k) ≤ (Ideal.ofList l).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun J hJ => ?_
    exact le_of_eq (IsLocalRing.eq_maximalIdeal (hK J hJ)).symm
  exact Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)

end Algebra

section General

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

omit [IsNoetherianRing A] [IsLocalRing A] in
theorem C_ofList_smul_top (l : List A) :
    (Ideal.ofList l • (⊤ : Submodule A A)) = Ideal.ofList l := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

omit [IsNoetherianRing A] [IsLocalRing A] in
theorem C_smulReg_iff (l : List A) (r : A) :
    IsSMulRegular (A ⧸ (Ideal.ofList l • (⊤ : Submodule A A))) r ↔
      IsSMulRegular (A ⧸ Ideal.ofList l) r :=
  (Submodule.quotEquivOfEq _ _ (C_ofList_smul_top l)).isSMulRegular_congr r

omit [IsNoetherianRing A] in
theorem C_mem_max_of_isRegular {rs : List A} (h : IsRegular A rs) :
    ∀ r ∈ rs, r ∈ maximalIdeal A := by
  intro r hr
  refine IsLocalRing.le_maximalIdeal ?_ (Ideal.subset_span (s := {r | r ∈ rs}) hr)
  intro htop
  apply h.top_ne_smul
  change (⊤ : Submodule A A) = Ideal.span {r | r ∈ rs} • ⊤
  rw [htop, Submodule.top_smul]

omit [CommRing A] [IsNoetherianRing A] [IsLocalRing A] in
theorem C_perm (as bs : List A) (y : A) : (as ++ y :: bs).Perm (as ++ bs ++ [y]) := by
  rw [List.append_assoc]
  exact List.Perm.append_left as (List.perm_append_singleton y bs).symm

theorem C_reg_last (as bs : List A) (y : A) (hreg : IsRegular A (as ++ y :: bs)) :
    IsRegular A (as ++ bs ++ [y]) :=
  IsLocalRing.isRegular_of_perm hreg (C_perm as bs y)

theorem C_smulReg_y (as bs : List A) (y : A) (hreg : IsRegular A (as ++ y :: bs)) :
    IsSMulRegular (A ⧸ Ideal.ofList (as ++ bs)) y := by
  have h := (C_reg_last as bs y hreg).toIsWeaklyRegular
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
  exact (C_smulReg_iff _ _).mp h.2

/-- [L2a] If `as ++ y :: bs` is regular (`y ∈ m`), then no associated prime of
`A ⧸ (as ++ bs)` is the maximal ideal. -/
theorem ass_ne_max (as bs : List A) (y : A) (hy : y ∈ maximalIdeal A)
    (hreg : IsRegular A (as ++ y :: bs)) :
    ∀ P ∈ associatedPrimes A (A ⧸ Ideal.ofList (as ++ bs)), P ≠ maximalIdeal A := by
  intro P hP hPm
  have hyr := C_smulReg_y as bs y hreg
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hPp, x, hx⟩ := hP
  have hyP : y ∈ P := hPm ▸ hy
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hyP
  have hx0 : x = 0 := hyr (show y • x = y • (0 : A ⧸ Ideal.ofList (as ++ bs)) by
    rw [hyP, smul_zero])
  apply hPp.ne_top
  rw [hx, hx0, eq_top_iff]
  intro r _
  rw [Submodule.mem_colon_singleton, smul_zero]
  exact Submodule.zero_mem _

/-- [L2b] Replace `y` by an element `z ∈ m` regular on `A ⧸ (as ++ bs)`. -/
theorem step_regular (as bs : List A) (y z : A) (hy : y ∈ maximalIdeal A)
    (hz : z ∈ maximalIdeal A) (hreg : IsRegular A (as ++ y :: bs))
    (hzM : IsSMulRegular (A ⧸ Ideal.ofList (as ++ bs)) z) :
    IsRegular A (as ++ z :: bs) := by
  have hlast := C_reg_last as bs y hreg
  have hw : IsWeaklyRegular A (as ++ bs) :=
    ((isWeaklyRegular_append_iff A _ _).mp hlast.toIsWeaklyRegular).1
  have hmem : ∀ r ∈ as ++ bs ++ [z], r ∈ maximalIdeal A := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · exact C_mem_max_of_isRegular hlast r (List.mem_append_left _ hr)
    · rw [List.mem_singleton] at hr
      exact hr ▸ hz
  have hreg' : IsRegular A (as ++ bs ++ [z]) := by
    rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem,
      isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hw, (C_smulReg_iff _ _).mpr hzM⟩
  exact IsLocalRing.isRegular_of_perm hreg' (C_perm as bs z).symm

/-- [L2c] Replace `y` by `z ∈ m` such that `as ++ z :: bs` generates an `m`-primary ideal. -/
theorem step_primary (as bs : List A) (y z : A) (hy : y ∈ maximalIdeal A)
    (hz : z ∈ maximalIdeal A) (hreg : IsRegular A (as ++ y :: bs))
    (hprim : ∃ M : ℕ, (maximalIdeal A) ^ M ≤ Ideal.ofList (as ++ z :: bs)) :
    IsRegular A (as ++ z :: bs) := by
  obtain ⟨M, hM⟩ := hprim
  apply step_regular as bs y z hy hz hreg
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro x hzx
  by_contra hx0
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A x hx0
  have hzP : z ∈ P := hle (by rw [Submodule.mem_colon_singleton, Submodule.mem_bot]; exact hzx)
  have hann : Ideal.ofList (as ++ bs) ≤ P := by
    have := hP.annihilator_le
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
    exact this
  have hle2 : Ideal.ofList (as ++ z :: bs) ≤ P := by
    rw [Ideal.ofList_append, Ideal.ofList_cons]
    rw [Ideal.ofList_append] at hann
    refine sup_le (le_trans le_sup_left hann) (sup_le ?_ (le_trans le_sup_right hann))
    rw [Ideal.span_singleton_le_iff_mem]
    exact hzP
  have := hP.isPrime
  have hmP : maximalIdeal A ≤ P := Ideal.IsPrime.le_of_pow_le (hM.trans hle2)
  have hPm : P = maximalIdeal A :=
    le_antisymm (IsLocalRing.le_maximalIdeal hP.isPrime.ne_top) hmP
  exact ass_ne_max as bs y hy hreg P hP hPm

/-- [L9] Nakayama: `m^M ≤ I ⊔ m^(M+1)` implies `m^M ≤ I`. -/
theorem nakayama_pow (I : Ideal A) (M : ℕ)
    (h : (maximalIdeal A) ^ M ≤ I ⊔ (maximalIdeal A) ^ (M + 1)) : (maximalIdeal A) ^ M ≤ I := by
  have hfg : ((maximalIdeal A) ^ M : Submodule A A).FG := IsNoetherian.noetherian _
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) hfg
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rw [Ideal.smul_eq_mul, ← pow_succ']
  exact h

end General

section Assembly

variable {n : ℕ} {k : Type} [Field k]

/-- [A] If all `K_j` (`1 ≤ j ≤ i`) are `m`-primary, the mixed list `Klist s i` is regular. -/
theorem regular_of_primary (s : Fin n → MvPowerSeries (Fin n) k)
    (hs : ∀ j, s j ∈ maximalIdeal (MvPowerSeries (Fin n) k)) (i : ℕ) (hi : i ≤ n)
    (h : ∀ j, 1 ≤ j → j ≤ i →
      ∃ M : ℕ, (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M ≤ Ideal.ofList (Klist s j)) :
    IsRegular (MvPowerSeries (Fin n) k) (Klist s i) := by
  induction i with
  | zero =>
    simp only [Klist, List.take_zero, List.nil_append, List.drop_zero]
    exact vars_isRegular n k
  | succ i ih =>
    have hin : i < n := hi
    have hreg := ih (by omega) (fun j hj1 hj2 => h j hj1 (by omega))
    have hlenX : i < (List.ofFn fun j : Fin n =>
        (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).length := by
      rw [List.length_ofFn]; exact hin
    have hlenS : i < (List.ofFn s).length := by
      rw [List.length_ofFn]; exact hin
    have e1 : Klist s i = (List.ofFn s).take i ++ (MvPowerSeries.X ⟨i, hin⟩ ::
        (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop (i + 1)) := by
      unfold Klist
      rw [List.drop_eq_getElem_cons hlenX, List.getElem_ofFn]
    have e2 : Klist s (i + 1) = (List.ofFn s).take i ++ (s ⟨i, hin⟩ ::
        (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop (i + 1)) := by
      unfold Klist
      rw [List.take_succ_eq_append_getElem hlenS, List.getElem_ofFn, List.append_assoc,
        List.singleton_append]
    have hX : (MvPowerSeries.X ⟨i, hin⟩ : MvPowerSeries (Fin n) k) ∈
        maximalIdeal (MvPowerSeries (Fin n) k) := by
      rw [← ofList_vars n k]
      exact Ideal.subset_span (List.mem_ofFn.mpr ⟨⟨i, hin⟩, rfl⟩)
    rw [e1] at hreg
    rw [e2]
    refine step_primary _ _ _ _ hX (hs _) hreg ?_
    rw [← e2]
    exact h (i + 1) (by omega) le_rfl

end Assembly

section Measure

/-- coefficient space of one power series -/
abbrev Ω1 (n : ℕ) (k : Type) := (Fin n →₀ ℕ) → k

/-- the power series with coefficients `ω` (constant term forced to `0`) -/
def ser {n : ℕ} {k : Type} [Field k] (ω : Ω1 n k) : MvPowerSeries (Fin n) k :=
  fun e => if e = 0 then 0 else ω e

variable {k : Type} [Field k] [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k]

/-- uniform probability measure on `k` -/
noncomputable def unif (k : Type) [Fintype k] [Nonempty k] [MeasurableSpace k] : Measure k :=
  (PMF.uniformOfFintype k).toMeasure

/-- product measure on the coefficients of one power series -/
noncomputable def nu (n : ℕ) (k : Type) [Field k] [Fintype k] [MeasurableSpace k] :
    Measure (Ω1 n k) :=
  Measure.infinitePi (fun _ : (Fin n →₀ ℕ) => unif k)

/-- product measure on `n` power series -/
noncomputable def mu (n : ℕ) (k : Type) [Field k] [Fintype k] [MeasurableSpace k] :
    Measure (Fin n → Ω1 n k) :=
  Measure.pi (fun _ : Fin n => nu n k)

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_coeff_ser {n : ℕ} (ω : Ω1 n k) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (ser ω) = if e = 0 then 0 else ω e := rfl

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_ser_add {n : ℕ} (ω ω' : Ω1 n k) : ser (ω + ω') = ser ω + ser ω' := by
  ext e
  rw [map_add, D_coeff_ser, D_coeff_ser, D_coeff_ser]
  split_ifs <;> simp

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_coeff_zero_of_mem_max {n : ℕ} (g : MvPowerSeries (Fin n) k)
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin n) k)) :
    MvPowerSeries.coeff 0 g = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not] at hg
  exact hg

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_ordGe_sub {n : ℕ} (t : ℕ) (ω ω' : Ω1 n k)
    (h : ∀ e : Fin n →₀ ℕ, e.degree ≤ t → ω e = ω' e) : OrdGe (t + 1) (ser ω - ser ω') := by
  intro d hd
  rw [map_sub, D_coeff_ser, D_coeff_ser, h d (by omega), sub_self]

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_ordGe_sub_g {n : ℕ} (t : ℕ) (ω : Ω1 n k) (g : MvPowerSeries (Fin n) k)
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin n) k))
    (h : ∀ e : Fin n →₀ ℕ, e.degree ≤ t → ω e = MvPowerSeries.coeff e g) :
    OrdGe (t + 1) (ser ω - g) := by
  intro d hd
  rw [map_sub, D_coeff_ser]
  split_ifs with hd0
  · subst hd0
    rw [D_coeff_zero_of_mem_max g hg, sub_self]
  · rw [h d (by omega), sub_self]

omit [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_not_le {n : ℕ} (P : Ideal (MvPowerSeries (Fin n) k)) [P.IsPrime]
    (hP : P ≠ maximalIdeal (MvPowerSeries (Fin n) k)) (j : ℕ) :
    ¬ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ j ≤
      P ⊔ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (j + 1) := by
  intro h
  have h1 := Ideal.IsPrime.le_of_pow_le (nakayama_pow P j h)
  exact hP (le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) h1)

theorem D_two_mul_card_le {G : Type*} [AddGroup G] [Finite G] {H K : AddSubgroup G}
    (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨d, hd⟩ := AddSubgroup.card_dvd_of_le h.le
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hne : Nat.card H ≠ Nat.card K := by
    intro heq
    exact h.ne (AddSubgroup.eq_of_le_of_card_ge h.le heq.ge)
  have h2 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · interval_cases d
      · rw [mul_zero] at hd
        omega
      · rw [mul_one] at hd
        exact absurd hd.symm hne
    · exact hd2
  calc 2 * Nat.card H ≤ d * Nat.card H := Nat.mul_le_mul_right _ h2
    _ = Nat.card K := by rw [hd, mul_comm]

theorem D_card_chain {G : Type*} [AddGroup G] [Finite G] (W : ℕ → AddSubgroup G) (t : ℕ)
    (hlt : ∀ j, 1 ≤ j → j ≤ t → W (j + 1) < W j) :
    Nat.card (W (t + 1)) * 2 ^ t ≤ Nat.card G := by
  have key : ∀ i, i ≤ t → Nat.card (W (i + 1)) * 2 ^ i ≤ Nat.card G := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using Nat.card_le_card_of_injective _ (Subtype.coe_injective (p := fun x => x ∈ W 1))
    | succ i ih =>
      intro hi
      have h1 := D_two_mul_card_le (hlt (i + 1) (by omega) hi)
      have h2 := ih (by omega)
      calc Nat.card (W (i + 1 + 1)) * 2 ^ (i + 1) = 2 * Nat.card (W (i + 1 + 1)) * 2 ^ i := by
            ring
        _ ≤ Nat.card (W (i + 1)) * 2 ^ i := Nat.mul_le_mul_right _ h1
        _ ≤ Nat.card G := h2
  exact key t le_rfl

theorem D_unif_pi_singleton {ι : Type*} [Fintype ι] (x : ι → k) :
    Measure.pi (fun _ : ι => unif k) {x} = ∏ _i : ι, (Fintype.card k : ENNReal)⁻¹ := by
  have : IsProbabilityMeasure (unif k) := by unfold unif; infer_instance
  rw [Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unif, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

theorem D_count_le {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a : ENNReal) (ha : ∀ x, μ {x} = a)
    (S : Set α) (t : ℕ) (h : Nat.card S * 2 ^ t ≤ Nat.card α) : μ S ≤ 2⁻¹ ^ t := by
  have hS : μ S = (Nat.card S : ENNReal) * a := by
    have hfin : S.Finite := S.toFinite
    have e1 : μ S = μ (hfin.toFinset : Set α) := by rw [hfin.coe_toFinset]
    rw [e1, ← sum_measure_singleton, Finset.sum_congr rfl (fun x _ => ha x),
      Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hfin]
  have huniv : (Nat.card α : ENNReal) * a = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [← Finset.coe_univ, ← sum_measure_singleton, Finset.sum_congr rfl (fun x _ => ha x),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h1
    rw [Nat.card_eq_fintype_card]
    exact h1
  rw [← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, hS]
  calc (Nat.card S : ENNReal) * a * 2 ^ t = ((Nat.card S * 2 ^ t : ℕ) : ENNReal) * a := by
        push_cast
        ring
    _ ≤ (Nat.card α : ENNReal) * a := by
        gcongr
    _ = 1 := huniv

omit [MeasurableSpace k] [DiscreteMeasurableSpace k] in
theorem D_chain_card {n : ℕ} (P : Ideal (MvPowerSeries (Fin n) k)) [P.IsPrime]
    (hP : P ≠ maximalIdeal (MvPowerSeries (Fin n) k)) (t : ℕ) (E : Finset (Fin n →₀ ℕ))
    (hE : ∀ e : Fin n →₀ ℕ, e.degree ≤ t → e ∈ E)
    (ext : (E → k) → Ω1 n k) (hadd : ∀ c c', ext (c + c') = ext c + ext c')
    (hagree : ∀ c (e : E), ext c e = c e) :
    Nat.card {c : E → k | ser (ext c) ∈
       P ⊔ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (t + 1)} * 2 ^ t ≤ Nat.card (E → k) := by
  set m := maximalIdeal (MvPowerSeries (Fin n) k) with hm
  let L : (E → k) →+ MvPowerSeries (Fin n) k :=
    AddMonoidHom.mk' (fun c => ser (ext c)) (fun c c' => by simp only [hadd, D_ser_add])
  let W : ℕ → AddSubgroup (E → k) := fun j => (P ⊔ m ^ j).toAddSubgroup.comap L
  have hW : ∀ j c, c ∈ W j ↔ ser (ext c) ∈ P ⊔ m ^ j := fun j c => Iff.rfl
  have hlt : ∀ j, 1 ≤ j → j ≤ t → W (j + 1) < W j := by
    intro j hj1 hjt
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [hW] at hc ⊢
      exact (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ j)) P :
        P ⊔ m ^ (j + 1) ≤ P ⊔ m ^ j) hc
    · obtain ⟨g, hg, hgn⟩ := SetLike.not_le_iff_exists.mp (D_not_le P hP j)
      have hgm : g ∈ m := Ideal.pow_le_self (by omega) hg
      have hd : ser (ext (fun e => MvPowerSeries.coeff (e : Fin n →₀ ℕ) g)) - g ∈ m ^ (t + 1) :=
        mem_pow_of_ordGe _ _ (D_ordGe_sub_g t _ g hgm (fun e he => hagree _ ⟨e, hE e he⟩))
      refine ⟨fun e => MvPowerSeries.coeff (e : Fin n →₀ ℕ) g, ?_, ?_⟩
      · rw [hW]
        have := Ideal.add_mem _ (Ideal.mem_sup_right (S := P) hg)
          (Ideal.mem_sup_right (S := P) (Ideal.pow_le_pow_right (by omega : j ≤ t + 1) hd))
        simpa using this
      · rw [hW]
        intro hc
        apply hgn
        have := Ideal.sub_mem _ hc (Ideal.mem_sup_right (S := P)
          (Ideal.pow_le_pow_right (by omega : j + 1 ≤ t + 1) hd))
        simpa using this
  exact D_card_chain W t hlt

/-- [L4] A prime ideal other than `m` is a null set for `nu`. -/
theorem null_prime {n : ℕ} (P : Ideal (MvPowerSeries (Fin n) k)) [P.IsPrime]
    (hP : P ≠ maximalIdeal (MvPowerSeries (Fin n) k)) :
    nu n k {ω | ser ω ∈ P} = 0 := by
  have : IsProbabilityMeasure (unif k) := by unfold unif; infer_instance
  have key : ∀ t : ℕ, nu n k {ω | ser ω ∈ P} ≤ 2⁻¹ ^ t := by
    intro t
    let E : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := Fin n) t).toFinset
    have hE : ∀ e : Fin n →₀ ℕ, e.degree ≤ t → e ∈ E := fun e he =>
      (Set.Finite.mem_toFinset _).mpr he
    let ext : (E → k) → Ω1 n k := fun c e => if h : e ∈ E then c ⟨e, h⟩ else 0
    have hadd : ∀ c c', ext (c + c') = ext c + ext c' := by
      intro c c'
      funext e
      simp only [ext, Pi.add_apply]
      split_ifs <;> simp
    have hagree : ∀ c (e : E), ext c e = c e := by
      intro c e
      simp only [ext, dif_pos e.2]
    set S : Set (E → k) := {c : E → k | ser (ext c) ∈
       P ⊔ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (t + 1)} with hS
    have hcard := D_chain_card P hP t E hE ext hadd hagree
    have hsub : {ω | ser ω ∈ P} ⊆ cylinder E S := by
      intro ω hω
      rw [mem_cylinder]
      show ser (ext (E.restrict ω)) ∈ P ⊔ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (t + 1)
      have hd : ser ω - ser (ext (E.restrict ω)) ∈
          (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (t + 1) :=
        mem_pow_of_ordGe _ _ (D_ordGe_sub t _ _ (fun e he => by
          simp only [ext, dif_pos (hE e he), Finset.restrict]))
      have := Ideal.sub_mem _
        (Ideal.mem_sup_left (T :=(maximalIdeal (MvPowerSeries (Fin n) k)) ^ (t + 1)) hω)
        (Ideal.mem_sup_right (S := P) hd)
      simpa using this
    calc nu n k {ω | ser ω ∈ P} ≤ nu n k (cylinder E S) := measure_mono hsub
      _ = Measure.pi (fun _ : E => unif k) S := by
          unfold nu
          exact Measure.infinitePi_cylinder _ S.toFinite.measurableSet
      _ ≤ 2⁻¹ ^ t := D_count_le _ _ D_unif_pi_singleton S t hcard
  by_contra h0
  obtain ⟨t, ht⟩ := ENNReal.exists_inv_two_pow_lt h0
  exact absurd (key t) (not_le.mpr ht)

/-- [L5abs] Tonelli along one coordinate. -/
theorem null_of_sections {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {n : ℕ} (i : Fin n) (A B : Set (Fin n → X)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAi : ∀ ω y, ω ∈ A ↔ Function.update ω i y ∈ A)
    (hsec : ∀ ω ∈ A, ν {y | Function.update ω i y ∉ B} = 0) :
    Measure.pi (fun _ : Fin n => ν) (A \ B) = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hmp := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i)
    rw [← hmp.measure_preimage (hA.diff hB).nullMeasurableSet]
    rw [Measure.prod_apply_symm ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) => X) i).symm.measurable (hA.diff hB))]
    have hzero : ∀ y : Fin m → X, ν ((fun x => (x, y)) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm ⁻¹' (A \ B))) = 0 := by
      intro y
      by_cases hne : ((fun x => (x, y)) ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm ⁻¹' (A \ B))).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm (x0, y)
            ∈ A \ B := hx0
        refine measure_mono_null ?_ (hsec _ hx0'.1)
        intro x hx
        have hx' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm (x, y)
            ∈ A \ B := hx
        have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm (x, y) =
            Function.update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm
              (x0, y)) i x := by
          change Fin.insertNth (α := fun _ => X) i x y =
            Function.update (Fin.insertNth (α := fun _ => X) i x0 y) i x
          exact (Fin.update_insertNth (α := fun _ => X) i x0 x y).symm
        rw [heq] at hx'
        exact hx'.2
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    rw [lintegral_congr hzero, lintegral_zero]

/-- [L8] Sets depending on finitely many coordinates are measurable. -/
theorem measurableSet_of_finite_dep {n : ℕ} (F : Finset (Fin n →₀ ℕ)) (S : Set (Fin n → Ω1 n k))
    (hS : ∀ ω ω', (∀ j, ∀ e ∈ F, ω j e = ω' j e) → (ω ∈ S ↔ ω' ∈ S)) : MeasurableSet S := by
  let g : (Fin n → Ω1 n k) → (Fin n → F → k) := fun ω j e => ω j e
  have hg : Measurable g := by
    refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun e => ?_))
    exact (measurable_pi_apply (e : Fin n →₀ ℕ)).comp (measurable_pi_apply j)
  have hSeq : S = g ⁻¹' (g '' S) := by
    ext ω
    constructor
    · intro h
      exact ⟨ω, h, rfl⟩
    · rintro ⟨ω', h', heq⟩
      refine (hS ω' ω ?_).1 h'
      intro j e he
      exact congrFun (congrFun heq j) ⟨e, he⟩
  rw [hSeq]
  exact hg MeasurableSet.of_discrete

/-- exponent vector of a monomial of `Mon n N` -/
noncomputable def monE {n N : ℕ} (e : Mon n N) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e.1 i : ℕ))

/-- truncation of coefficient data to the monomials of `Mon n N` -/
noncomputable def trunc {n : ℕ} (N : ℕ) (ω : Fin n → Ω1 n k) : Fin n → Mon n N → k :=
  fun j e => ω j (monE e)

theorem E_monE_injective {n N : ℕ} : Function.Injective (monE : Mon n N → (Fin n →₀ ℕ)) := by
  intro a b h
  apply Subtype.ext
  funext i
  have := DFunLike.congr_fun h i
  simp only [monE, Finsupp.coe_equivFunOnFinite_symm] at this
  exact Fin.ext this

omit [DiscreteMeasurableSpace k] in
theorem E_unif_prob : IsProbabilityMeasure (unif k) := by
  unfold unif
  infer_instance

omit [DiscreteMeasurableSpace k] in
theorem E_nu_prob (n : ℕ) : IsProbabilityMeasure (nu n k) := by
  have := E_unif_prob (k := k)
  unfold nu
  infer_instance

omit [Field k] [Fintype k] [DiscreteMeasurableSpace k] in
theorem E_measurable_trunc (n N : ℕ) :
    Measurable (trunc (k := k) (n := n) N) := by
  refine measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun e => ?_))
  exact (measurable_pi_apply (monE e)).comp (measurable_pi_apply j)

theorem E_unif_singleton (a : k) : unif k {a} = (Fintype.card k : ENNReal)⁻¹ := by
  unfold unif
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a), PMF.uniformOfFintype_apply]

theorem E_mu_trunc_singleton (n N : ℕ) (c : Fin n → Mon n N → k) :
    mu n k (trunc N ⁻¹' {c}) =
      ∏ _j : Fin n, ∏ _e : Mon n N, (Fintype.card k : ENNReal)⁻¹ := by
  classical
  have := E_unif_prob (k := k)
  have := E_nu_prob (k := k) n
  let emb : Mon n N ↪ (Fin n →₀ ℕ) := ⟨monE, E_monE_injective⟩
  let t : Fin n → (Fin n →₀ ℕ) → Set k :=
    fun j => Function.extend monE (fun e => ({c j e} : Set k)) (fun _ => Set.univ)
  have hset : trunc N ⁻¹' {c} =
      Set.univ.pi (fun j => Set.pi (↑(Finset.univ.map emb)) (t j)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, t, emb, Function.Embedding.coeFn_mk,
      E_monE_injective.extend_apply, Set.mem_singleton_iff]
    constructor
    · intro h j e
      rw [← h]
      rfl
    · intro h
      funext j e
      exact h j e
  rw [hset]
  unfold mu
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold nu
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Finset.prod_map]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp only [t, emb, Function.Embedding.coeFn_mk, E_monE_injective.extend_apply]
  exact E_unif_singleton _

theorem E_map_trunc (n N : ℕ) :
    (mu n k).map (trunc N) = (PMF.uniformOfFintype (Fin n → Mon n N → k)).toMeasure := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (E_measurable_trunc n N) MeasurableSet.of_discrete,
    E_mu_trunc_singleton, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.uniformOfFintype_apply]
  simp [Fintype.card_pi, ENNReal.inv_pow]

/-- [L6] `P k n N` is the `mu`-probability that the truncation is regular. -/
theorem P_eq_mu (n N : ℕ) :
    (mu n k {ω | IsRegSeq k n N (trunc N ω)}).toReal = P k n N := by
  classical
  have h1 : {ω | IsRegSeq k n N (trunc N ω)} = trunc N ⁻¹' {c | IsRegSeq k n N c} := rfl
  rw [h1, ← Measure.map_apply (E_measurable_trunc n N) MeasurableSet.of_discrete, E_map_trunc,
    PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
  unfold P
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl

end Measure

section Trunc

variable {n : ℕ} {k : Type} [Field k]

theorem F_mem_max_of_coeff_zero (f : MvPowerSeries (Fin n) k)
    (hf : MvPowerSeries.coeff (0 : Fin n →₀ ℕ) f = 0) :
    f ∈ maximalIdeal (MvPowerSeries (Fin n) k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  exact not_isUnit_zero

theorem F_coeff_ser (ω : Ω1 n k) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (ser ω) = if d = 0 then 0 else ω d := rfl

/-- [L11a] `ser ω` lies in the maximal ideal. -/
theorem ser_mem_max (ω : Ω1 n k) : ser ω ∈ maximalIdeal (MvPowerSeries (Fin n) k) := by
  apply F_mem_max_of_coeff_zero
  rw [F_coeff_ser, if_pos rfl]

theorem F_monE_apply {N : ℕ} (e : Mon n N) (i : Fin n) : monE e i = (e.1 i : ℕ) := rfl

theorem F_monE_degree {N : ℕ} (e : Mon n N) : (monE e).degree = ∑ i, (e.1 i : ℕ) := by
  rw [Finsupp.degree_eq_sum]
  rfl

theorem F_monE_ne_zero {N : ℕ} (e : Mon n N) : monE e ≠ 0 := by
  intro h
  have h1 := F_monE_degree e
  rw [h, map_zero] at h1
  have h2 := e.2.1
  omega

theorem F_monE_inj {N : ℕ} : Function.Injective (monE (n := n) (N := N)) := by
  intro e e' h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h1 := DFunLike.congr_fun h i
  rw [F_monE_apply, F_monE_apply] at h1
  exact h1

theorem F_exists_monE {N : ℕ} (d : Fin n →₀ ℕ) (hd0 : d ≠ 0) (hdN : d.degree ≤ N) :
    ∃ e : Mon n N, monE e = d := by
  have h1 : d.degree ≠ 0 := fun h => hd0 ((Finsupp.degree_eq_zero_iff d).1 h)
  have hle : ∀ i, d i < N + 1 := fun i => by
    have := Finsupp.le_degree i d
    omega
  rw [Finsupp.degree_eq_sum] at h1 hdN
  refine ⟨⟨fun i => ⟨d i, hle i⟩, ?_, ?_⟩, ?_⟩
  · show 1 ≤ ∑ i, d i
    omega
  · exact hdN
  · ext i
    rfl

theorem F_prod_X_pow {N : ℕ} (e : Mon n N) :
    (∏ j : Fin n, MvPolynomial.X j ^ ((e.1 j : ℕ)) : MvPolynomial (Fin n) k) =
      MvPolynomial.monomial (monE e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
  · rfl
  · intro i
    exact pow_zero _

theorem F_coeff_poly {N : ℕ} (c : Mon n N → k) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (poly k n N c) = ∑ e : Mon n N, if monE e = d then c e else 0 := by
  unfold poly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [F_prod_X_pow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem F_coeff_poly_zero {N : ℕ} (c : Mon n N → k) :
    MvPolynomial.coeff 0 (poly k n N c) = 0 := by
  rw [F_coeff_poly]
  exact Finset.sum_eq_zero (fun e _ => if_neg (F_monE_ne_zero e))

theorem F_coeff_poly_monE {N : ℕ} (c : Mon n N → k) (e0 : Mon n N) :
    MvPolynomial.coeff (monE e0) (poly k n N c) = c e0 := by
  rw [F_coeff_poly, Finset.sum_eq_single e0]
  · rw [if_pos rfl]
  · intro e _ he
    rw [if_neg (fun h => he (F_monE_inj h))]
  · intro h
    exact absurd (Finset.mem_univ e0) h

/-- [L11b] the polynomials `poly` lie in the maximal ideal. -/
theorem poly_mem_max (N : ℕ) (c : Mon n N → k) :
    ((poly k n N c : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) ∈
      maximalIdeal (MvPowerSeries (Fin n) k) := by
  apply F_mem_max_of_coeff_zero
  rw [MvPolynomial.coeff_coe, F_coeff_poly_zero]

/-- [L11c] `ser ω` and the polynomial of its truncation agree up to degree `N`. -/
theorem ordGe_ser_sub_poly (N : ℕ) (ω : Ω1 n k) :
    OrdGe (N + 1) (ser ω - ((poly k n N (fun e => ω (monE e)) : MvPolynomial (Fin n) k) :
      MvPowerSeries (Fin n) k)) := by
  intro d hd
  rw [map_sub, F_coeff_ser, MvPolynomial.coeff_coe]
  by_cases h0 : d = 0
  · rw [if_pos h0, h0, F_coeff_poly_zero, sub_zero]
  · obtain ⟨e, rfl⟩ := F_exists_monE (N := N) d h0 (by omega)
    rw [if_neg h0, F_coeff_poly_monE, sub_self]

/-- [L11d] if `ω, ω'` agree on all exponents of degree `≤ M`, then `ser ω - ser ω'` has order
`≥ M + 1`. -/
theorem ordGe_ser_sub_ser (M : ℕ) (ω ω' : Ω1 n k)
    (h : ∀ e : Fin n →₀ ℕ, e.degree ≤ M → ω e = ω' e) : OrdGe (M + 1) (ser ω - ser ω') := by
  intro d hd
  rw [map_sub, F_coeff_ser, F_coeff_ser]
  split_ifs with h0
  · exact sub_self 0
  · rw [h d (by omega), sub_self]

theorem F_Klist_eq (s : Fin n → MvPowerSeries (Fin n) k) (i : ℕ) :
    Klist s i = List.ofFn (fun j : Fin n => if (j : ℕ) < i then s j else MvPowerSeries.X j) := by
  apply List.ext_getElem
  · simp only [Klist, List.length_append, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro idx h1 h2
    simp only [Klist, List.getElem_append, List.getElem_take, List.getElem_ofFn, List.getElem_drop,
      List.length_take, List.length_ofFn]
    have hn : idx < n := by simpa using h2
    by_cases hi : idx < i
    · rw [dif_pos (by omega), if_pos hi]
    · rw [dif_neg (by omega), if_neg hi]
      congr 1
      apply Fin.ext
      show i + (idx - min i n) = idx
      omega

theorem F_ofList_Klist_le (a b : Fin n → MvPowerSeries (Fin n) k)
    (J : Ideal (MvPowerSeries (Fin n) k)) (hab : ∀ j, a j - b j ∈ J) (i : ℕ) :
    Ideal.ofList (Klist a i) ≤ Ideal.ofList (Klist b i) ⊔ J := by
  refine Ideal.span_le.2 ?_
  intro x hx
  rw [Set.mem_ofPred_eq, F_Klist_eq, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  have hy : (if (j : ℕ) < i then b j else MvPowerSeries.X j) ∈ Ideal.ofList (Klist b i) := by
    apply Ideal.subset_span
    rw [Set.mem_ofPred_eq, F_Klist_eq, List.mem_ofFn]
    exact ⟨j, rfl⟩
  have hd : (if (j : ℕ) < i then a j else MvPowerSeries.X j) -
      (if (j : ℕ) < i then b j else MvPowerSeries.X j) ∈ J := by
    split_ifs
    · exact hab j
    · rw [sub_self]
      exact J.zero_mem
  have h3 := Ideal.add_mem _
    ((le_sup_left : Ideal.ofList (Klist b i) ≤ Ideal.ofList (Klist b i) ⊔ J) hy)
    ((le_sup_right : J ≤ Ideal.ofList (Klist b i) ⊔ J) hd)
  rwa [add_sub_cancel] at h3

/-- [L10] congruent generators give the same ideal modulo `J`. -/
theorem ofList_Klist_sup_congr (a b : Fin n → MvPowerSeries (Fin n) k) (J : Ideal (MvPowerSeries (Fin n) k))
    (hab : ∀ j, a j - b j ∈ J) (i : ℕ) :
    Ideal.ofList (Klist a i) ⊔ J = Ideal.ofList (Klist b i) ⊔ J := by
  apply le_antisymm
  · exact sup_le (F_ofList_Klist_le a b J hab i) le_sup_right
  · refine sup_le (F_ofList_Klist_le b a J (fun j => ?_) i) le_sup_right
    rw [← neg_sub]
    exact J.neg_mem (hab j)

end Trunc

section Prob

variable {n : ℕ} {k : Type} [Field k] [Fintype k] [MeasurableSpace k] [DiscreteMeasurableSpace k]

/-- the jet condition at level `M` for `K_i` -/
def Gset (n : ℕ) (k : Type) [Field k] (i M : ℕ) : Set (Fin n → Ω1 n k) :=
  {ω | (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M ≤
      Ideal.ofList (Klist (fun j => ser (ω j)) i) ⊔ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (M + 1)}

/-- `K_i` is `m`-primary -/
def Qset (n : ℕ) (k : Type) [Field k] (i : ℕ) : Set (Fin n → Ω1 n k) :=
  {ω | ∃ M : ℕ, (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M ≤
      Ideal.ofList (Klist (fun j => ser (ω j)) i)}

theorem F_Gset_congr (i M : ℕ) (ω ω' : Fin n → Ω1 n k)
    (h : ∀ j, ∀ e : Fin n →₀ ℕ, e.degree ≤ M → ω j e = ω' j e) :
    (ω ∈ Gset n k i M ↔ ω' ∈ Gset n k i M) := by
  have hJ : ∀ j, ser (ω j) - ser (ω' j) ∈ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (M + 1) :=
    fun j => mem_pow_of_ordGe _ _ (ordGe_ser_sub_ser M _ _ (h j))
  simp only [Gset, Set.mem_ofPred_eq]
  rw [ofList_Klist_sup_congr (fun j => ser (ω j)) (fun j => ser (ω' j)) _ hJ i]

/-- [G1] -/
theorem measurableSet_Gset (i M : ℕ) : MeasurableSet (Gset n k i M) := by
  classical
  refine measurableSet_of_finite_dep (insert 0 (Finset.univ.image (monE (n := n) (N := M)))) _ ?_
  intro ω ω' h
  apply F_Gset_congr
  intro j e he
  apply h j e
  by_cases h0 : e = 0
  · rw [h0]
    exact Finset.mem_insert_self _ _
  · obtain ⟨e', rfl⟩ := F_exists_monE e h0 he
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- [G2] -/
theorem Gset_mono (i : ℕ) : Monotone (fun M => Gset n k i M) := by
  apply monotone_nat_of_le_succ
  intro M ω hω
  simp only [Gset, Set.mem_ofPred_eq] at hω ⊢
  set m := maximalIdeal (MvPowerSeries (Fin n) k)
  set K := Ideal.ofList (Klist (fun j => ser (ω j)) i)
  calc m ^ (M + 1) = m * m ^ M := pow_succ' m M
    _ ≤ m * (K ⊔ m ^ (M + 1)) := Ideal.mul_mono_right hω
    _ = m * K ⊔ m * m ^ (M + 1) := Ideal.mul_sup _ _ _
    _ ≤ K ⊔ m ^ (M + 1 + 1) := by
      rw [← pow_succ']
      exact sup_le_sup_right Ideal.mul_le_right _

/-- [G3] -/
theorem Qset_eq_iUnion (i : ℕ) : Qset n k i = ⋃ M, Gset n k i M := by
  ext ω
  simp only [Qset, Gset, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, le_sup_of_le_left hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, nakayama_pow _ M hM⟩

theorem G_take_congr {α : Type*} {n : ℕ} (s s' : Fin n → α) (i : ℕ)
    (h : ∀ j : Fin n, (j : ℕ) < i → s j = s' j) :
    (List.ofFn s).take i = (List.ofFn s').take i := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    apply h
    simp only [List.length_take, List.length_ofFn] at h1
    show m < i
    omega

theorem G_Klist_congr (s s' : Fin n → MvPowerSeries (Fin n) k) (i : ℕ)
    (h : ∀ j : Fin n, (j : ℕ) < i → s j = s' j) : Klist s i = Klist s' i := by
  unfold Klist
  rw [G_take_congr s s' i h]

theorem G_Klist_split (s : Fin n → MvPowerSeries (Fin n) k) (i : ℕ) (hi : i < n) :
    Klist s i = (List.ofFn s).take i ++ (MvPowerSeries.X ⟨i, hi⟩ : MvPowerSeries (Fin n) k) ::
      (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop (i + 1) ∧
    Klist s (i + 1) = (List.ofFn s).take i ++ s ⟨i, hi⟩ ::
      (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop (i + 1) := by
  constructor
  · unfold Klist
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp
  · unfold Klist
    rw [List.take_add_one]
    simp [hi]

theorem G_Klist_length (s : Fin n → MvPowerSeries (Fin n) k) (i : ℕ) (hi : i ≤ n) :
    (Klist s i).length = n := by
  unfold Klist
  simp only [List.length_append, List.length_take, List.length_ofFn, List.length_drop]
  omega

/-- [Q] almost surely all `K_i` are `m`-primary. -/
theorem mu_compl_Q (n : ℕ) : mu n k (⋂ i ∈ Finset.Icc 1 n, Qset n k i)ᶜ = 0 := by
  have hQmeas : ∀ j, MeasurableSet (Qset n k j) := fun j => by
    rw [Qset_eq_iUnion]
    exact MeasurableSet.iUnion (fun M => measurableSet_Gset j M)
  have key : ∀ i, i ≤ n → mu n k (⋂ j ∈ Finset.Icc 1 i, Qset n k j)ᶜ = 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hi' : i < n := hi
      set A := ⋂ j ∈ Finset.Icc 1 i, Qset n k j with hA
      have hsplit : (⋂ j ∈ Finset.Icc 1 (i + 1), Qset n k j)ᶜ ⊆ Aᶜ ∪ (A \ Qset n k (i + 1)) := by
        intro ω hω
        by_cases h : ω ∈ A
        · right
          refine ⟨h, ?_⟩
          intro hq
          apply hω
          simp only [hA, Set.mem_iInter] at h ⊢
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rcases Nat.lt_or_ge j (i + 1) with h1 | h1
          · exact h j (by simp only [Finset.mem_Icc]; omega)
          · have : j = i + 1 := by omega
            subst this
            exact hq
        · left
          exact h
      refine measure_mono_null hsplit (measure_union_null (ih hi'.le) ?_)
      show Measure.pi (fun _ : Fin n => nu n k) (A \ Qset n k (i + 1)) = 0
      haveI : IsProbabilityMeasure (nu n k) := by
        unfold nu unif
        infer_instance
      apply null_of_sections (nu n k) ⟨i, hi'⟩ A (Qset n k (i + 1))
      · exact Finset.measurableSet_biInter _ (fun j _ => hQmeas j)
      · exact hQmeas (i + 1)
      · intro ω y
        simp only [hA, Set.mem_iInter, Qset, Set.mem_setOf_eq]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [G_Klist_congr (fun l => ser (Function.update ω ⟨i, hi'⟩ y l)) (fun l => ser (ω l)) j]
        intro l hl
        simp only [Finset.mem_Icc] at hj
        rw [Function.update_of_ne]
        intro h
        rw [h] at hl
        simp at hl
        omega
      · intro ω hω
        set s : Fin n → MvPowerSeries (Fin n) k := fun l => ser (ω l) with hs
        have hreg : IsRegular (MvPowerSeries (Fin n) k) (Klist s i) := by
          apply regular_of_primary s (fun j => ser_mem_max _) i hi'.le
          intro j hj1 hj2
          have h' := hω
          simp only [hA, Set.mem_iInter] at h'
          exact h' j (by simp only [Finset.mem_Icc]; omega)
        obtain ⟨h1, -⟩ := G_Klist_split s i hi'
        rw [h1] at hreg
        set as := (List.ofFn s).take i with has
        set bs := (List.ofFn fun j : Fin n => (MvPowerSeries.X j : MvPowerSeries (Fin n) k)).drop
          (i + 1) with hbs
        have hX : (MvPowerSeries.X ⟨i, hi'⟩ : MvPowerSeries (Fin n) k) ∈
            maximalIdeal (MvPowerSeries (Fin n) k) := by
          rw [← ofList_vars]
          apply Ideal.subset_span
          simp
        have hass := ass_ne_max as bs _ hX hreg
        have hfin := associatedPrimes.finite (MvPowerSeries (Fin n) k)
          (MvPowerSeries (Fin n) k ⧸ Ideal.ofList (as ++ bs))
        have hsub : {y | Function.update ω ⟨i, hi'⟩ y ∉ Qset n k (i + 1)} ⊆
            ⋃ P ∈ associatedPrimes (MvPowerSeries (Fin n) k)
              (MvPowerSeries (Fin n) k ⧸ Ideal.ofList (as ++ bs)), {y | ser y ∈ P} := by
          intro y hy
          by_contra hcon
          apply hy
          have hz : IsSMulRegular (MvPowerSeries (Fin n) k ⧸ Ideal.ofList (as ++ bs)) (ser y) := by
            rw [isSMulRegular_iff_right_eq_zero_of_smul]
            intro x hx
            by_contra hx0
            apply hcon
            have hmem : ser y ∈ ⋃ p ∈ associatedPrimes (MvPowerSeries (Fin n) k)
                (MvPowerSeries (Fin n) k ⧸ Ideal.ofList (as ++ bs)), (p : Set _) := by
              rw [biUnion_associatedPrimes_eq_zero_divisors]
              exact ⟨x, hx0, hx⟩
            simp only [Set.mem_iUnion] at hmem ⊢
            obtain ⟨p, hp, hyp⟩ := hmem
            exact ⟨p, hp, hyp⟩
          have hreg2 := step_regular as bs _ (ser y) hX (ser_mem_max y) hreg hz
          set s' : Fin n → MvPowerSeries (Fin n) k :=
            fun l => ser (Function.update ω ⟨i, hi'⟩ y l) with hs'
          obtain ⟨-, h2'⟩ := G_Klist_split s' i hi'
          have hts : (List.ofFn s').take i = as := by
            rw [has]
            apply G_take_congr
            intro j hj
            simp only [hs', hs]
            rw [Function.update_of_ne]
            intro h
            rw [h] at hj
            simp at hj
          have hsi : s' ⟨i, hi'⟩ = ser y := by
            simp [hs']
          have hK : Klist s' (i + 1) = as ++ ser y :: bs := by
            rw [h2', hts, hsi]
          show ∃ M : ℕ, (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M ≤ Ideal.ofList (Klist s' (i + 1))
          apply primary_of_isRegular (Klist s' (i + 1)) (G_Klist_length s' (i + 1) hi)
          rw [hK]
          exact hreg2
        refine measure_mono_null hsub ?_
        refine (measure_biUnion_null_iff hfin.countable).2 ?_
        intro P hP
        haveI : P.IsPrime := (show IsAssociatedPrime P _ from hP).isPrime
        exact null_prime P (hass P hP)
  exact key n le_rfl

/-- [R] the jet condition at level `M` forces regularity of the truncation at any `N ≥ M`. -/
theorem regSeq_of_G (M N : ℕ) (hMN : M ≤ N) (ω : Fin n → Ω1 n k)
    (hG : ∀ i ∈ Finset.Icc 1 n, ω ∈ Gset n k i M) : IsRegSeq k n N (trunc N ω) := by
  set p : Fin n → MvPowerSeries (Fin n) k := fun j =>
    ((poly k n N (trunc N ω j) : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) with hp
  have hdiff : ∀ j, p j - ser (ω j) ∈ (maximalIdeal (MvPowerSeries (Fin n) k)) ^ (M + 1) := by
    intro j
    have h1 := mem_pow_of_ordGe _ _ (ordGe_ser_sub_poly N (ω j))
    have h2 := neg_mem h1
    rw [neg_sub] at h2
    exact Ideal.pow_le_pow_right (by omega) h2
  have hprim : ∀ i, 1 ≤ i → i ≤ n →
      ∃ M' : ℕ, (maximalIdeal (MvPowerSeries (Fin n) k)) ^ M' ≤ Ideal.ofList (Klist p i) := by
    intro i h1 h2
    refine ⟨M, nakayama_pow _ M ?_⟩
    rw [ofList_Klist_sup_congr p (fun j => ser (ω j)) _ hdiff i]
    exact hG i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hreg := regular_of_primary p (fun j => poly_mem_max N _) n le_rfl hprim
  have hK : Klist p n = List.ofFn p := by
    rw [F_Klist_eq]
    congr 1
    funext j
    rw [if_pos j.isLt]
  unfold IsRegSeq
  rw [hK] at hreg
  exact hreg

end Prob

end MO171805

namespace MO171805

theorem G_final_aux (k : Type) [Field k] [Fintype k] [MeasurableSpace k]
    [DiscreteMeasurableSpace k] (n : ℕ) :
    Filter.Tendsto (fun N : ℕ => OMA.S_mo_171805.P k n N) Filter.atTop (nhds 1) := by
  haveI : IsProbabilityMeasure (nu n k) := by
    unfold nu unif
    infer_instance
  haveI : IsProbabilityMeasure (mu n k) := by
    unfold mu
    infer_instance
  set G : ℕ → Set (Fin n → Ω1 n k) := fun M => ⋂ i ∈ Finset.Icc 1 n, Gset n k i M with hG
  have hGmono : Monotone G := by
    intro a b hab
    simp only [hG]
    exact Set.iInter₂_mono (fun i _ => Gset_mono i hab)
  have hGU : ⋂ i ∈ Finset.Icc 1 n, Qset n k i ⊆ ⋃ M, G M := by
    intro ω hω
    simp only [Set.mem_iInter] at hω
    have hex : ∀ i ∈ Finset.Icc 1 n, ∃ M, ω ∈ Gset n k i M := by
      intro i hi
      have := hω i hi
      rw [Qset_eq_iUnion, Set.mem_iUnion] at this
      exact this
    choose! Mf hMf using hex
    refine Set.mem_iUnion.2 ⟨(Finset.Icc 1 n).sup Mf, ?_⟩
    simp only [hG, Set.mem_iInter]
    intro i hi
    exact Gset_mono i (Finset.le_sup hi) (hMf i hi)
  have hQ1 : mu n k (⋂ i ∈ Finset.Icc 1 n, Qset n k i) = 1 := by
    have hmeas : MeasurableSet (⋂ i ∈ Finset.Icc 1 n, Qset n k i) := by
      refine Finset.measurableSet_biInter _ (fun j _ => ?_)
      rw [Qset_eq_iUnion]
      exact MeasurableSet.iUnion (fun M => measurableSet_Gset j M)
    rw [← prob_compl_eq_zero_iff hmeas]
    exact mu_compl_Q n
  have hU1 : mu n k (⋃ M, G M) = 1 := by
    apply le_antisymm prob_le_one
    rw [← hQ1]
    exact measure_mono hGU
  have hlim : Filter.Tendsto (fun M => mu n k (G M)) Filter.atTop (nhds 1) := by
    rw [← hU1]
    exact tendsto_measure_iUnion_atTop hGmono
  have hlimR : Filter.Tendsto (fun M => (mu n k (G M)).toReal) Filter.atTop (nhds 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    simpa [Function.comp_def] using this
  have hPle : ∀ N, OMA.S_mo_171805.P k n N ≤ 1 := by
    intro N
    rw [← P_eq_mu n N]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hPge : ∀ M N, M ≤ N → (mu n k (G M)).toReal ≤ OMA.S_mo_171805.P k n N := by
    intro M N hMN
    rw [← P_eq_mu n N]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    simp only [hG, Set.mem_iInter] at hω
    exact regSeq_of_G M N hMN ω hω
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨M, hM⟩ := (Filter.eventually_atTop.1 ((tendsto_order.1 hlimR).1 a ha))
    refine Filter.eventually_atTop.2 ⟨M, fun N hN => lt_of_lt_of_le (hM M le_rfl) (hPge M N hN)⟩
  · exact Filter.Eventually.of_forall (fun N => lt_of_le_of_lt (hPle N) ha)

theorem final : ∀ (k : Type) [Field k] [Fintype k] (n : ℕ),
    Filter.Tendsto (fun N : ℕ => OMA.S_mo_171805.P k n N) Filter.atTop (nhds 1) := by
  intro k _ _ n
  letI : MeasurableSpace k := ⊤
  haveI : DiscreteMeasurableSpace k := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact G_final_aux k n

end MO171805


theorem OMA.solution : type_of% @OMA.S_mo_171805.main := MO171805.final
