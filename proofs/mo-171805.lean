import OMAStatements.S_mo_171805
import Mathlib

/-! Bound the density of bad polynomial systems by counting the possible common components over a finite field. -/

open OMA.S_mo_171805 in
open Classical in
open CategoryTheory CategoryTheory.Abelian in
open TensorProduct in
open scoped Pointwise in
open Finset (sum_eq_zero prod_eq_zero mem_univ sum_le_sum sum_add_distrib sum_congr le_sup mem_filter card_le_card mul_sum card_biUnion_le card_filter) in
open List (ofFn mem_cons_self length_map) in
open Submodule (inclusion inclusion_injective quotEquivOfEq mem_colon_singleton liftQ) in
open Nat (le_succ cast_lt find) in
open LinearMap (ker mem_ker congr_fun toSpanSingleton baseChange) in
open Ideal (ofList ofList_nil mul_top eq_top_of_isUnit_mem map_ofList comap_isPrime map_comap_of_surjective height mul_mem_right mem_comap mem_map_of_mem mk_ker map_comap_le span_le map_map comap comap_map_of_bijective comap_mono minimalPrimes ofList_cons) in
open Set (ncard_coe_finset disjoint_left) in
open Polynomial (algebra isLocalization algebraMap_eq natDegree degree_eq_natDegree coeff_C_mul aeval aeval_X aeval_C map_X mapAlgHom map_C leadingCoeff mapRingHom) in
open Function (Injective Surjective) in
open Filter (Tendsto atTop) in
set_option maxHeartbeats 6000000 in
open scoped Real in
open Polynomial (C map coeff_map map_surjective ker_mapRingHom) in
open Localization (AtPrime) in
open Fintype (card card_pos card_fin) in
open Ideal.Quotient (mk mk_surjective nontrivial_iff isDomain_iff_prime) in
open MvPolynomial (C coeff monomial eval map finSuccEquiv totalDegree_mul totalDegree C_mul constantCoeff algebraTensorAlgEquiv totalDegree_zero totalDegree_finsetSum totalDegree_finsetProd totalDegree_add isEmptyRingEquiv algHom_ext constantCoeff_eq totalDegree_C smul_eq_C_mul monomial_eq mem_support_iff eval_eq' C_ne_zero) in
open Finset (univ mem_biUnion mem_image) in
open MvPolynomial renaming X → mvX, aeval → mvAeval, algebraMap_eq → mvAlgebraMap_eq, aeval_X → mvAeval_X, aeval_C → mvAeval_C in
open RingTheory.Sequence (IsWeaklyRegular IsRegular isWeaklyRegular_cons_iff isWeaklyRegular_append_iff isWeaklyRegular_singleton_iff isWeaklyRegular_iff) in
open IsLocalRing (maximalIdeal) in
open Polynomial renaming X → pX, map_mul → pMap_mul in
open Ideal (subset_span span map map_mono mem_bot) in
open Module renaming Finite → modFinite in
open Ideal.Quotient renaming eq_zero_iff_mem → eq_zero_mem in
open Module (Flat finrank annihilator supportDim Free) in
open Submodule (span mem_bot sum_mem smul_mem subset_span) in
open LinearMap (range ker_eq_bot) in
open Ideal renaming height_add_one_le_of_lt_of_isPrime → height_add_isPrime in
open AlgHom (comp_apply) in
open Equiv (swap Perm) in
open AlgEquiv (commutes) in
theorem OMA.solution : type_of% @OMA.S_mo_171805.main := by
  have mvPowerSeries_flat (k : Type) [Field k] (n : ℕ) :
      Flat (MvPolynomial (Fin n) k) (MvPowerSeries (Fin n) k) :=
    Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).toLinearEquiv

  have poly_constCoeff (k : Type) [Field k] (n N : ℕ) (c : Mon n N → k) :
      constantCoeff (poly k n N c) = 0 := by
    unfold poly
    rw [map_sum]
    refine sum_eq_zero fun e _ => ?_
    rw [map_mul, MvPolynomial.constantCoeff_C, map_prod]
    have hpos : 0 < ∑ j : Fin n, (e.1 j : ℕ) := lt_of_lt_of_le Nat.zero_lt_one e.2.1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    have hprod : ∏ i : Fin n,
        constantCoeff ((mvX i : MvPolynomial (Fin n) k) ^ (e.1 i : ℕ)) = 0 := by
      refine prod_eq_zero (mem_univ j) ?_
      rw [map_pow, MvPolynomial.constantCoeff_X, zero_pow hj]
    rw [hprod, mul_zero]

  have poly_mem_maximalIdeal (k : Type) [Field k] (n N : ℕ) (c : Mon n N → k) :
      ((poly k n N c : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) ∈
        maximalIdeal (MvPowerSeries (Fin n) k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      ← constantCoeff_eq, poly_constCoeff]

  have isRegSeq (k : Type) [Field k] (n N : ℕ)
      (c : Fin n → Mon n N → k)
      (hreg : IsWeaklyRegular (MvPolynomial (Fin n) k)
        (ofFn fun i => poly k n N (c i))) :
      IsRegSeq k n N c := by
    have : Flat (MvPolynomial (Fin n) k) (MvPowerSeries (Fin n) k) :=
      mvPowerSeries_flat k n
    have hw := hreg.of_flat (S := MvPowerSeries (Fin n) k)
    have hmap : (ofFn fun i => poly k n N (c i)).map
        (algebraMap (MvPolynomial (Fin n) k) (MvPowerSeries (Fin n) k)) =
        ofFn fun i => ((poly k n N (c i) : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) := by
      rw [List.map_ofFn]
      congr 1
    rw [hmap] at hw
    refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
      (MvPowerSeries (Fin n) k) ?_ hw
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    exact poly_mem_maximalIdeal k n N (c i)

  have poly_totalDegree_le (k : Type) [Field k] (n N : ℕ) (c : Mon n N → k) :
      (poly k n N c).totalDegree ≤ N := by
    unfold poly
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun e _ => ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_finsetProd _ _) ?_
    refine le_trans (sum_le_sum fun j _ => le_of_eq (MvPolynomial.totalDegree_X_pow _ _)) e.2.2

  let polyLinear (k : Type) [Field k] (n N : ℕ) :
      (Mon n N → k) →ₗ[k] MvPolynomial (Fin n) k where
    toFun := poly k n N
    map_add' c₁ c₂ := by
      unfold poly
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      simp [Pi.add_apply, map_add, add_mul]
    map_smul' a c := by
      unfold poly
      rw [Finset.smul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, mul_assoc]

  let degLeSubmodule (k : Type) [Field k] (n d : ℕ) :
      Submodule k (MvPolynomial (Fin n) k) where
    carrier := { f | f.totalDegree ≤ d }
    zero_mem' := by simp
    add_mem' {a b} ha hb := le_trans (totalDegree_add a b) (max_le ha hb)
    smul_mem' r {f} hf := le_trans (MvPolynomial.totalDegree_smul_le r f) hf

  have degLeSubmodule_mono (k : Type) [Field k] (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
      degLeSubmodule k n d₁ ≤ degLeSubmodule k n d₂ :=
    fun _ hf => le_trans hf h

  have degLeSubmodule_fin (k : Type) [Field k] (n d : ℕ) :
      modFinite k (degLeSubmodule k n d) := by
    classical
    let S : Finset (MvPolynomial (Fin n) k) :=
      univ.image fun e : Fin n → Fin (d + 1) =>
        monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) (1 : k)
    have hle : degLeSubmodule k n d ≤ span k (S : Set (MvPolynomial (Fin n) k)) := by
      intro f hf
      rw [f.as_sum]
      refine sum_mem _ fun s hs => ?_
      have hdeg : s.sum (fun _ m => m) ≤ d := by
        have h1 : s.sum (fun _ m => m) ≤ f.totalDegree := by
          rw [totalDegree]
          exact le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
        exact le_trans h1 hf
      have hlt : ∀ j : Fin n, s j < d + 1 := fun j => by
        have hj : s j ≤ s.sum (fun _ m => m) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
        omega
      have hmon : monomial s (coeff s f) =
          coeff s f • monomial s (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon]
      refine smul_mem _ _ (subset_span ?_)
      rw [Finset.mem_coe]
      refine mem_image.mpr ⟨fun j => ⟨s j, hlt j⟩, mem_univ _, ?_⟩
      congr 1
      ext j
      simp
    have : modFinite k (span k (S : Set (MvPolynomial (Fin n) k))) :=
      modFinite.span_of_finite k S.finite_toSet
    exact modFinite.of_injective (inclusion hle) (inclusion_injective hle)

  have prod_X (k : Type) [Field k] (n : ℕ) (e : Fin n → ℕ) :
      (∏ j : Fin n, (mvX j : MvPolynomial (Fin n) k) ^ (e j)) =
        monomial (Finsupp.equivFunOnFinite.symm e) (1 : k) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp
    · intro j; simp

  have one_sup_range (k : Type) [Field k] (n N : ℕ) :
      degLeSubmodule k n N =
        span k {(1 : MvPolynomial (Fin n) k)} ⊔ range (polyLinear k n N) := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro f hf
      let g : MvPolynomial (Fin n) k := f - C (constantCoeff f)
      have hfg : f = constantCoeff f • (1 : MvPolynomial (Fin n) k) + g := by
        simp [g, smul_eq_C_mul]
      rw [hfg]
      refine Submodule.add_mem_sup (smul_mem _ _ (subset_span rfl)) ?_
      let c : Mon n N → k := fun e =>
        coeff (Finsupp.equivFunOnFinite.symm fun j => (e.1 j : ℕ)) g
      refine ⟨c, ?_⟩
      change poly k n N c = g
      ext s
      unfold poly
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ e : Mon n N,
          coeff s (C (c e) * ∏ j : Fin n, mvX j ^ (e.1 j : ℕ)) =
            if (Finsupp.equivFunOnFinite.symm fun j => (e.1 j : ℕ)) = s then c e else 0 := by
        intro e
        rw [prod_X, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      simp_rw [hterm]
      by_cases hs0 : s = 0
      · subst hs0
        have hconst : coeff 0 g = 0 := by
          simp [g, constantCoeff_eq]
        rw [hconst]
        refine sum_eq_zero fun e _ => ?_
        rw [if_neg]
        intro heq
        have hzero : ∀ j : Fin n, (e.1 j : ℕ) = 0 := fun j => by
          have := congrArg (fun t : Fin n →₀ ℕ => t j) heq
          simpa using this
        have hsum : ∑ j : Fin n, (e.1 j : ℕ) = 0 := sum_eq_zero fun j _ => hzero j
        have := e.2.1
        omega
      · by_cases hsdeg : s.sum (fun _ m => m) ≤ N
        · have hspos : 1 ≤ ∑ j : Fin n, s j := by
            have : ∑ j : Fin n, s j ≠ 0 := by
              intro h0
              apply hs0
              ext j
              exact (Finset.sum_eq_zero_iff.mp h0) j (mem_univ j)
            omega
          have hsum_eq : ∑ j : Fin n, s j = s.sum (fun _ m => m) :=
            (Finsupp.sum_fintype s (fun _ m => m) (fun _ => rfl)).symm
          have hlt : ∀ j : Fin n, s j < N + 1 := fun j => by
            have hj : s j ≤ ∑ i : Fin n, s i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
            omega
          let e₀ : Mon n N := ⟨fun j => ⟨s j, hlt j⟩, hspos, hsum_eq ▸ hsdeg⟩
          rw [Finset.sum_eq_single e₀]
          · have he₀ : (Finsupp.equivFunOnFinite.symm fun j => (e₀.1 j : ℕ)) = s := by
              ext j; simp [e₀]
            rw [if_pos he₀]
            simp [c, he₀]
          · intro e _ hne
            rw [if_neg]
            intro heq
            apply hne
            apply Subtype.ext
            funext j
            apply Fin.ext
            have := congrArg (fun t : Fin n →₀ ℕ => t j) heq
            simpa [e₀] using this
          · intro hmem; exact absurd (mem_univ e₀) hmem
        · have hzero : coeff s g = 0 := by
            have hgdeg : g.totalDegree ≤ N := by
              refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hf ?_)
              simp
            by_contra hne
            have hmem : s ∈ g.support := mem_support_iff.mpr hne
            have : s.sum (fun _ m => m) ≤ g.totalDegree := by
              rw [totalDegree]
              exact le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hmem
            exact hsdeg (le_trans this hgdeg)
          rw [hzero]
          refine sum_eq_zero fun e _ => ?_
          rw [if_neg]
          intro heq
          apply hsdeg
          rw [← heq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simpa using e.2.2
    · rw [Submodule.span_singleton_le_iff_mem]
      change (1 : MvPolynomial (Fin n) k).totalDegree ≤ N
      simp
    · rintro _ ⟨c, rfl⟩
      exact poly_totalDegree_le k n N c

  have prime_avoidance (k : Type) [Field k] [Fintype k] (n N : ℕ)
      (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime] (hnm : ¬ p.IsMaximal) :
      card k ^ N *
        (univ.filter fun c : Mon n N → k => poly k n N c ∈ p).card ≤
        card (Mon n N → k) := by
    let A := MvPolynomial (Fin n) k
    let π : A →ₗ[k] (A ⧸ p) := (Ideal.Quotient.mkₐ k p).toLinearMap
    let W : ℕ → Submodule k (A ⧸ p) := fun d => (degLeSubmodule k n d).map π
    have hWfin : ∀ d, modFinite k (W d) := fun d => by
      have := degLeSubmodule_fin k n d
      exact modFinite.map (degLeSubmodule k n d) π
    have hWmono : ∀ {d₁ d₂}, d₁ ≤ d₂ → W d₁ ≤ W d₂ := fun h =>
      Submodule.map_mono (degLeSubmodule_mono k n h)
    have hWstrict : ∀ d, W d < W (d + 1) := by
      intro d
      refine lt_of_le_of_ne (hWmono (le_succ d)) ?_
      intro heq
      have hstab : ∀ r, W (d + r) ≤ W d := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rintro _ ⟨f, hf, rfl⟩
          rw [f.as_sum, map_sum]
          refine sum_mem _ fun s hs => ?_
          have hsdeg : s.sum (fun _ m => m) ≤ d + r + 1 := by
            have : s.sum (fun _ m => m) ≤ f.totalDegree := by
              rw [totalDegree]
              exact le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
            exact le_trans this hf
          by_cases hle : s.sum (fun _ m => m) ≤ d + r
          · exact ih ⟨monomial s (coeff s f),
              le_trans (MvPolynomial.totalDegree_monomial_le s _) hle, rfl⟩
          · have hpos : 0 < s.sum (fun _ m => m) := by omega
            have hsne : s ≠ 0 := by
              intro h0; subst h0; simp at hpos
            obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < s j := by
              by_contra hall
              push Not at hall
              apply hsne
              ext i
              exact Nat.eq_zero_of_le_zero (hall i)
            let s' : Fin n →₀ ℕ := s - Finsupp.single j 1
            have hs_eq : s = s' + Finsupp.single j 1 := by
              ext i
              by_cases hij : i = j
              · subst hij; simp [s']; omega
              · simp [s', hij]
            have hs'deg : s'.sum (fun _ m => m) ≤ d + r := by
              have h1 : s.sum (fun _ m => m) = s'.sum (fun _ m => m) + 1 := by
                rw [hs_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
                simp
              omega
            have hm_mem : π (monomial s' (coeff s f)) ∈ W d :=
              ih ⟨monomial s' (coeff s f),
                le_trans (MvPolynomial.totalDegree_monomial_le s' _) hs'deg, rfl⟩
            obtain ⟨g, hg, hgp⟩ := hm_mem
            have hmul : monomial s (coeff s f) =
                mvX j * monomial s' (coeff s f) := by
              rw [hs_eq, add_comm, mvX, MvPolynomial.monomial_mul, one_mul]
            have hπmul : π (mvX j * monomial s' (coeff s f)) =
                π (mvX j * g) := by
              change mk p _ = mk p _
              rw [map_mul, map_mul]
              change mk p (mvX j) *
                π (monomial s' (coeff s f)) =
                mk p (mvX j) * π g
              rw [hgp]
            rw [hmul, hπmul, heq]
            refine ⟨mvX j * g, ?_, rfl⟩
            refine le_trans (totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_X]
            have : g.totalDegree ≤ d := hg
            omega
      have htop : W d = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨f, rfl⟩ := mk_surjective x
        exact hstab f.totalDegree ⟨f, Nat.le_add_left _ _, rfl⟩
      have : modFinite k (W d) := hWfin d
      have : modFinite k (A ⧸ p) :=
        modFinite.equiv (LinearEquiv.ofEq _ _ htop ≪≫ₗ Submodule.topEquiv)
      have : Algebra.IsIntegral k (A ⧸ p) := Algebra.IsIntegral.of_finite k (A ⧸ p)
      have hfield : IsField (A ⧸ p) :=
        (Algebra.IsIntegral.isField_iff_isField (R := k) (S := A ⧸ p)
          (FaithfulSMul.algebraMap_injective k (A ⧸ p))).mp (Field.toIsField k)
      exact hnm (Ideal.Quotient.maximal_ideal_iff_isField_quotient p |>.mpr hfield)
    have hW0 : 1 ≤ finrank k (W 0) := by
      have := hWfin 0
      have hne : W 0 ≠ ⊥ := by
        intro hbot
        have h1 : π 1 ∈ W 0 := ⟨1, show (1 : A).totalDegree ≤ 0 by simp, rfl⟩
        rw [hbot, mem_bot] at h1
        have : (1 : A ⧸ p) = 0 := h1
        exact one_ne_zero this
      exact Nat.pos_of_ne_zero fun h0 =>
        hne ((Submodule.finrank_eq_zero (R := k)).mp h0)
    have hWrank : ∀ d, d + 1 ≤ finrank k (W d) := by
      intro d
      induction d with
      | zero => simpa using hW0
      | succ d ih =>
        have := hWfin (d + 1)
        let U : Submodule k (W (d + 1)) := (W d).comap (W (d + 1)).subtype
        have hne : U ≠ ⊤ := by
          intro htop
          have hle : W (d + 1) ≤ W d := fun x hx => by
            have : (⟨x, hx⟩ : W (d + 1)) ∈ U := by rw [htop]; trivial
            exact this
          exact ne_of_lt (hWstrict d) (le_antisymm (hWmono (le_succ d)) hle)
        have hranklt : finrank k U < finrank k (W (d + 1)) :=
          Submodule.finrank_lt hne
        have heqU : finrank k U = finrank k (W d) := by
          refine LinearEquiv.finrank_eq ?_
          exact
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hWmono (le_succ d) x.2⟩, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heqU] at hranklt
        omega
    let L : (Mon n N → k) →ₗ[k] (A ⧸ p) := π.comp (polyLinear k n N)
    have hWN : W N = (span k {(1 : A)}).map π ⊔ range L := by
      dsimp [W]
      rw [one_sup_range, Submodule.map_sup, LinearMap.range_comp]
    have hrankL : N ≤ finrank k (range L) := by
      have h1 := hWrank N
      have := hWfin N
      have hle1 : (span k {(1 : A)}).map π ≤ W N := by
        rw [hWN]; exact le_sup_left
      have hle2 : range L ≤ W N := by
        rw [hWN]; exact le_sup_right
      have : modFinite k ((span k {(1 : A)}).map π) :=
        modFinite.of_injective (inclusion hle1) (inclusion_injective hle1)
      have : modFinite k (range L) :=
        modFinite.of_injective (inclusion hle2) (inclusion_injective hle2)
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        ((span k {(1 : A)}).map π) (range L)
      rw [← hWN] at hsup
      have hspan1 : finrank k ((span k {(1 : A)}).map π) = 1 := by
        rw [Submodule.map_span, Set.image_singleton]
        exact finrank_span_singleton (one_ne_zero : (1 : A ⧸ p) ≠ 0)
      omega
    have hker_card : (univ.filter fun c : Mon n N → k => poly k n N c ∈ p).card =
        card (ker L) := by
      rw [Fintype.card_of_subtype (univ.filter fun c : Mon n N → k => poly k n N c ∈ p)]
      intro c
      simp only [mem_filter, mem_univ, true_and, mem_ker, L,
        LinearMap.comp_apply, polyLinear, LinearMap.coe_mk, AddHom.coe_mk, π,
        Ideal.Quotient.mkₐ_eq_mk, AlgHom.toLinearMap_apply, eq_zero_mem]
    rw [hker_card]
    have hrank_eq := LinearMap.finrank_range_add_finrank_ker L
    have hcard_dom : card (Mon n N → k) =
        card k ^ finrank k (Mon n N → k) :=
      Module.card_eq_pow_finrank (K := k) (V := Mon n N → k)
    have hcard_ker : card (ker L) =
        card k ^ finrank k (ker L) :=
      Module.card_eq_pow_finrank (K := k) (V := ker L)
    rw [hcard_dom, hcard_ker, ← pow_add, ← hrank_eq]
    exact Nat.pow_le_pow_right card_pos (Nat.add_le_add_right hrankL _)

  have ext_subsingleton_of {R : Type} [CommRing R]
      {N X Y : ModuleCat.{0} R} (e : X ≅ Y) {j : ℕ}
      (h : Subsingleton (Ext N X j)) : Subsingleton (Ext N Y j) := by
    refine subsingleton_of_forall_eq 0 fun y => ?_
    have h0 : y.comp (Ext.mk₀ e.inv) (add_zero j) = 0 := h.elim _ 0
    have h1 := congrArg (fun z : Ext N X j => z.comp (Ext.mk₀ e.hom) (add_zero j)) h0
    rw [Ext.zero_comp, Ext.comp_assoc _ _ _ (add_zero j) (add_zero 0) (add_zero j),
      Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id] at h1
    exact h1

  have ext_zero {R : Type} [CommRing R]
      {N L : ModuleCat.{0} R} {r : R}
      (hr_ann : r ∈ annihilator R N) (hr_reg : IsSMulRegular L r) :
      Subsingleton (Ext N L 0) := by
    have hsub : Subsingleton (N →ₗ[R] L) :=
      IsSMulRegular.linearMap_subsingleton_of_mem_annihilator hr_reg hr_ann
    have hhom : Subsingleton (N ⟶ L) := by
      refine subsingleton_of_forall_eq 0 fun f => ?_
      ext x
      have := hsub.elim f.hom 0
      exact congr_fun this x
    exact Ext.homEquiv₀.subsingleton_congr.mpr hhom

  have ext_succ {R : Type} [CommRing R]
      {N L : ModuleCat.{0} R} {r : R} {j : ℕ}
      (hr_ann : r ∈ annihilator R N) (hr_reg : IsSMulRegular L r)
      (hq : Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop r L)) j)) :
      Subsingleton (Ext N L (j + 1)) := by
    let S := L.smulShortComplex r
    have hS : S.ShortExact := hr_reg.smulShortComplex_shortExact
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx0 : x.comp (Ext.mk₀ S.f) (add_zero (j + 1)) = 0 := by
      have h0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator (M := L) (N := N) hr_ann (j + 1)
      have h1 : ((Ext.mk₀ (r • 𝟙 L)).postcomp N (add_zero (j + 1))) x = 0 := by
        have := ConcreteCategory.congr_hom h0 x
        exact this
      exact h1
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ N hS x hx0 rfl
    have hzero : x₃ = 0 := hq.elim x₃ 0
    exact hx₃.symm.trans (by rw [hzero]; exact Ext.zero_comp N j hS.extClass (j + 1) rfl)

  have ext_quot_subsingleton {R : Type} [CommRing R]
      {N L : ModuleCat.{0} R} {r : R} {j : ℕ}
      (hr_reg : IsSMulRegular L r)
      (h0 : Subsingleton (Ext N L j)) (h1 : Subsingleton (Ext N L (j + 1))) :
      Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop r L)) j) := by
    let S := L.smulShortComplex r
    have hS : S.ShortExact := hr_reg.smulShortComplex_shortExact
    refine subsingleton_of_forall_eq 0 fun x₃ => ?_
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ N hS x₃ rfl (h1.elim _ 0)
    have hzero : x₂ = 0 := h0.elim x₂ 0
    exact hx₂.symm.trans (by rw [hzero]; exact Ext.zero_comp N j (Ext.mk₀ S.g) j (add_zero j))

  have ext_subsingleton {R : Type} [CommRing R]
      (N : ModuleCat.{0} R) :
      ∀ (rs : List R) (L : ModuleCat.{0} R),
        IsWeaklyRegular L rs →
        (∀ r ∈ rs, r ∈ annihilator R N) →
        ∀ j < rs.length, Subsingleton (Ext N L j)
    | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
    | r :: rs, L, hreg, hann, j, hj => by
      rw [isWeaklyRegular_cons_iff] at hreg
      have hr_ann : r ∈ annihilator R N := hann r (mem_cons_self ..)
      cases j with
      | zero => exact ext_zero hr_ann hreg.1
      | succ j =>
        have hj' : j < rs.length := Nat.lt_of_succ_lt_succ hj
        have ih := ext_subsingleton N rs (ModuleCat.of R (QuotSMulTop r L))
          hreg.2 (fun x hx => hann x (List.mem_cons_of_mem r hx)) j hj'
        exact ext_succ hr_ann hreg.1 ih

  have ext_quot {R : Type} [CommRing R]
      (N : ModuleCat.{0} R) :
      ∀ (rs : List R) (L : ModuleCat.{0} R) (m : ℕ),
        IsWeaklyRegular L rs →
        (∀ j < m, Subsingleton (Ext N L j)) →
        ∀ j, j + rs.length < m →
          Subsingleton (Ext N (ModuleCat.of R (L ⧸ (ofList rs • (⊤ : Submodule R L)))) j)
    | [], L, m, _, hL, j, hj => by
      have hbot : (ofList ([] : List R) • (⊤ : Submodule R L)) = ⊥ := by
        rw [ofList_nil, Submodule.bot_smul]
      exact ext_subsingleton_of (Submodule.quotEquivOfEqBot _ hbot).symm.toModuleIso (hL j hj)
    | r :: rs, L, m, hreg, hL, j, hj => by
      rw [isWeaklyRegular_cons_iff] at hreg
      have hm1 : 1 ≤ m := by simp at hj; omega
      have hQ : ∀ t < m - 1, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop r L)) t) := fun t ht =>
        ext_quot_subsingleton hreg.1 (hL t (by omega)) (hL (t + 1) (by omega))
      have ih := ext_quot N rs (ModuleCat.of R (QuotSMulTop r L)) (m - 1)
        hreg.2 hQ j (by simp at hj; omega)
      exact ext_subsingleton_of
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner L r rs).symm.toModuleIso ih

  have not_mem {R : Type} [CommRing R]
      [IsNoetherianRing R] {fs rs : List R} (hfs : IsWeaklyRegular R fs)
      (hrs : IsWeaklyRegular R rs) {P : Ideal R}
      (hfsP : ∀ f ∈ fs, f ∈ P) (hlen : rs.length < fs.length) :
      P ∉ associatedPrimes R (R ⧸ ofList rs) := by
    intro hP
    let N := ModuleCat.of R (R ⧸ P)
    have hann : ∀ f ∈ fs, f ∈ annihilator R N := fun f hf => by
      rw [Module.mem_annihilator]
      intro x
      obtain ⟨a, rfl⟩ := mk_surjective x
      change mk P (f * a) = 0
      rw [eq_zero_mem]
      exact P.mul_mem_right a (hfsP f hf)
    have hRext : ∀ j < fs.length, Subsingleton (Ext N (ModuleCat.of R R) j) :=
      ext_subsingleton N fs (ModuleCat.of R R) hfs hann
    have hQext : Subsingleton (Ext N
        (ModuleCat.of R (R ⧸ (ofList rs • (⊤ : Submodule R R)))) 0) :=
      ext_quot N rs (ModuleCat.of R R) fs.length hrs hRext 0 (by omega)
    have heqI : (ofList rs • (⊤ : Submodule R R)) = ofList rs := by
      rw [smul_eq_mul, mul_top]
    have hQext' : Subsingleton (Ext N (ModuleCat.of R (R ⧸ ofList rs)) 0) :=
      ext_subsingleton_of (quotEquivOfEq _ _ heqI).toModuleIso hQext
    have hhom : Subsingleton (N ⟶ ModuleCat.of R (R ⧸ ofList rs)) :=
      Ext.homEquiv₀.subsingleton_congr.mp hQext'
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
    obtain ⟨hPprime, x, hx⟩ := hP
    have hker : P ≤ ker (toSpanSingleton R (R ⧸ ofList rs) x) := by
      intro a ha
      rw [hx, mem_colon_singleton] at ha
      simpa [mem_ker] using ha
    let φ : (R ⧸ P) →ₗ[R] (R ⧸ ofList rs) :=
      liftQ P (toSpanSingleton R (R ⧸ ofList rs) x) hker
    have hφ0 : ModuleCat.ofHom φ = (0 : N ⟶ ModuleCat.of R (R ⧸ ofList rs)) :=
      hhom.elim _ 0
    have hx0 : x = 0 := by
      have h1 := ConcreteCategory.congr_hom hφ0 (mk P 1)
      have h2 : φ (Submodule.Quotient.mk 1) = 0 := h1
      rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul] at h2
      exact h2
    have h1mem : (1 : R) ∈ P := by
      rw [hx, mem_colon_singleton, one_smul, hx0]
      exact Submodule.zero_mem _
    exact hPprime.ne_top (eq_top_of_isUnit_mem P h1mem isUnit_one)

  let HasRegMaxGen (R : Type) [CommRing R] : Prop :=
    ∀ (p : Ideal R) [p.IsPrime],
      ∃ rs : List (AtPrime p),
        IsRegular (AtPrime p) rs ∧
        ofList rs = maximalIdeal (AtPrime p) ∧
        (rs.length : ℕ∞) = p.height

  have hasRegMaxGen_of_field (K : Type) [Field K] : HasRegMaxGen K := by
    intro p hp
    have hpbot : p = ⊥ := eq_bot_iff.mpr fun x hx => by
      by_contra hx0
      exact hp.ne_top (eq_top_of_isUnit_mem p hx (isUnit_iff_ne_zero.mpr hx0))
    refine ⟨[], IsRegular.nil _ _, ?_, ?_⟩
    · rw [ofList_nil]
      symm
      rw [← AtPrime.map_eq_maximalIdeal (I := p)]
      have hmap : map (algebraMap K (AtPrime p)) p =
          map (algebraMap K (AtPrime p)) ⊥ := congrArg _ hpbot
      rw [hmap, Ideal.map_bot]
    · simp [hpbot]

  have hasRegMaxGen {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
      {p₁ : Ideal R₁} [p₁.IsPrime] {p₂ : Ideal R₂} [p₂.IsPrime]
      (eL : AtPrime p₁ ≃+* AtPrime p₂)
      (hht : p₁.height = p₂.height)
      (h1 : ∃ rs : List (AtPrime p₁),
        IsRegular (AtPrime p₁) rs ∧
        ofList rs = maximalIdeal (AtPrime p₁) ∧
        (rs.length : ℕ∞) = p₁.height) :
      ∃ ts : List (AtPrime p₂),
        IsRegular (AtPrime p₂) ts ∧
        ofList ts = maximalIdeal (AtPrime p₂) ∧
        (ts.length : ℕ∞) = p₂.height := by
    obtain ⟨rs, hreg, hgen, hlen⟩ := h1
    refine ⟨rs.map eL, ?_, ?_, ?_⟩
    · exact (eL.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun r _ x => by simp [smul_eq_mul]))).mp hreg
    · rw [show rs.map eL = rs.map eL.toRingHom from rfl, ← map_ofList, hgen]
      exact IsLocalRing.map_ringEquiv_maximalIdeal eL
    · rw [length_map, hlen, hht]

  have hasRegMaxGen_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
      (e : R ≃+* S) (hR : HasRegMaxGen R) : HasRegMaxGen S := by
    intro q hq
    let p : Ideal R := q.comap e.toRingHom
    have : p.IsPrime := comap_isPrime e.toRingHom q
    let eL : AtPrime p ≃+* AtPrime q :=
      IsLocalization.ringEquivOfRingEquiv (M := p.primeCompl) (T := q.primeCompl)
        (AtPrime p) (AtPrime q) e
        (by
          ext y
          simp only [Submonoid.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact hx
          · intro hy
            refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            show e (e.symm y) ∉ q
            simpa using hy)
    have hht : p.height = q.height := by
      have hmap : p.map e.toRingHom = q := map_comap_of_surjective e.toRingHom e.surjective q
      exact (e.height_map p).symm.trans (congrArg height hmap)
    exact hasRegMaxGen eL hht (hR p)

  have hasRegMaxGen_local_poly {R : Type} [CommRing R] [IsLocalRing R]
      [IsNoetherianRing R]
      (rs : List R) (hreg_R : IsRegular R rs)
      (hgen_R : ofList rs = maximalIdeal R)
      (hlen_R : (rs.length : ℕ∞) = (maximalIdeal R).height)
      (pS : Ideal (Polynomial R)) [pS.IsPrime]
      (hcomap : pS.comap C = maximalIdeal R) :
      ∃ ts : List (AtPrime pS),
        IsRegular (AtPrime pS) ts ∧
        ofList ts = maximalIdeal (AtPrime pS) ∧
        (ts.length : ℕ∞) = pS.height := by
    have hflat : Flat R (Polynomial R) := Flat.of_free
    have hwr_S : IsWeaklyRegular (Polynomial R) (rs.map C) :=
      hreg_R.toIsWeaklyRegular.of_flat
    have hofList_S : ofList (rs.map C) =
        (maximalIdeal R).map C := by
      rw [← map_ofList, hgen_R]
    by_cases heq : pS = (maximalIdeal R).map C
    · refine ⟨(rs.map C).map (algebraMap (Polynomial R) (AtPrime pS)),
        ?_, ?_, ?_⟩
      · refine hwr_S.isRegular_of_isLocalization_of_mem (AtPrime pS) pS ?_
        intro r hr
        rw [heq, ← hofList_S]
        exact subset_span hr
      · rw [← map_ofList, hofList_S, ← heq, AtPrime.map_eq_maximalIdeal]
      · rw [length_map, length_map, hlen_R, heq, Polynomial.height_map_C]
    · have hmax : (pS.comap C).IsMaximal :=
        hcomap ▸ maximalIdeal.isMaximal R
      obtain ⟨y, hy_monic, hy_eq⟩ :=
        Polynomial.exists_monic_span_sup_map_eq R pS hmax (hcomap ▸ heq)
      rw [hcomap] at hy_eq
      have hy_reg : IsSMulRegular
          (Polynomial R ⧸ (ofList (rs.map C) •
            (⊤ : Submodule (Polynomial R) (Polynomial R))))
          y := by
        have heq_smul : (ofList (rs.map C) •
            (⊤ : Submodule (Polynomial R) (Polynomial R))) =
            (maximalIdeal R).map C := by
          rw [smul_eq_mul, mul_top, hofList_S]
        let eQ : (Polynomial R ⧸ (ofList (rs.map C) •
              (⊤ : Submodule (Polynomial R) (Polynomial R)))) ≃+*
            Polynomial (R ⧸ maximalIdeal R) :=
          (Ideal.quotientEquivAlgOfEq (Polynomial R) heq_smul).toRingEquiv.trans
            (Ideal.polynomialQuotientEquivQuotientPolynomial
              (maximalIdeal R)).symm
        have hne0 : eQ (mk _ y) ≠ 0 := by
          have hmap : eQ (mk _ y) =
              y.map (mk (maximalIdeal R)) := by
            change Polynomial.eval₂RingHom
              (C.comp (mk (maximalIdeal R))) pX y = _
            rfl
          rw [hmap]
          have : Nontrivial (R ⧸ maximalIdeal R) :=
            nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
          exact (hy_monic.map (mk (maximalIdeal R))).ne_zero
        intro a b hab
        apply eQ.injective
        have h1 : ∀ z, eQ (y • z) = eQ (mk _ y) * eQ z := fun z => by
          obtain ⟨u, rfl⟩ := mk_surjective z
          change eQ (mk _ (y * u)) = _
          rw [map_mul, map_mul]
        have hab' : eQ (mk _ y) * eQ a = eQ (mk _ y) * eQ b := by
          rw [← h1 a, ← h1 b]
          exact congrArg eQ hab
        exact mul_left_cancel₀ hne0 hab'
      have hwr_Sy : IsWeaklyRegular (Polynomial R) (rs.map C ++ [y]) := by
        rw [isWeaklyRegular_append_iff,
          isWeaklyRegular_singleton_iff]
        exact ⟨hwr_S, hy_reg⟩
      have hofList_Sy : ofList (rs.map C ++ [y]) = pS := by
        rw [Ideal.ofList_append, hofList_S, Ideal.ofList_singleton, ← hy_eq]
      let ts := (rs.map C ++ [y]).map (algebraMap (Polynomial R) (AtPrime pS))
      have hts_reg : IsRegular (AtPrime pS) ts := by
        refine hwr_Sy.isRegular_of_isLocalization_of_mem (AtPrime pS) pS ?_
        intro r hr
        rw [← hofList_Sy]
        exact subset_span hr
      have hts_gen : ofList ts = maximalIdeal (AtPrime pS) := by
        rw [← map_ofList, hofList_Sy, AtPrime.map_eq_maximalIdeal]
      refine ⟨ts, hts_reg, hts_gen, ?_⟩
      have hdim_eq :
          supportDim (AtPrime pS)
            (AtPrime pS ⧸ (ofList ts • (⊤ : Submodule _ _))) + ts.length =
            supportDim (AtPrime pS) (AtPrime pS) :=
        Module.supportDim_add_length_eq_supportDim_of_isRegular ts hts_reg
      have hsupp_self : supportDim (AtPrime pS) (AtPrime pS) =
          ringKrullDim (AtPrime pS) :=
        Module.supportDim_self_eq_ringKrullDim (AtPrime pS)
      have hkrull_pS : ringKrullDim (AtPrime pS) = (pS.height : WithBot ℕ∞) := by
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := AtPrime pS),
          ← IsLocalization.height_under pS.primeCompl,
          IsLocalization.AtPrime.under_maximalIdeal (AtPrime pS) pS]
      have hle1 : ((ts.length : ℕ∞) : WithBot ℕ∞) ≤ (pS.height : WithBot ℕ∞) := by
        rw [← hkrull_pS, ← hsupp_self, ← hdim_eq]
        have hnt : Nontrivial (AtPrime pS ⧸ (ofList ts • (⊤ : Submodule _ _))) :=
          hts_reg.quot_ofList_smul_nontrivial ⊤
        have hnbot : supportDim (AtPrime pS)
            (AtPrime pS ⧸ (ofList ts • (⊤ : Submodule _ _))) ≠ ⊥ :=
          (Module.supportDim_ne_bot_iff_nontrivial _ _).mpr hnt
        obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hnbot
        rw [← hd]
        exact WithBot.coe_le_coe.mpr le_add_self
      have hle2 : (pS.height : WithBot ℕ∞) ≤ ((ts.length : ℕ∞) : WithBot ℕ∞) := by
        rw [← hkrull_pS]
        refine le_trans (ringKrullDim_le_spanFinrank_maximalIdeal (AtPrime pS)) ?_
        rw [← hts_gen]
        have hsf : (ofList ts).spanFinrank ≤ ts.length := by
          classical
          have hfin : ({r | r ∈ ts} : Set (AtPrime pS)).Finite := ts.finite_toSet
          refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite hfin) ?_
          rw [← hfin.coe_toFinset, ncard_coe_finset]
          exact le_trans (card_le_card fun x hx => by
            simpa using hx : hfin.toFinset.card ≤ ts.toFinset.card) (List.toFinset_card_le ts)
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hsf)
      exact WithBot.coe_injective (le_antisymm hle1 hle2)

  have hasRegMaxGen_poly {R : Type} [CommRing R] [IsNoetherianRing R]
      (hR : HasRegMaxGen R) : HasRegMaxGen (Polynomial R) := by
    intro p hp
    let q := p.comap C
    let Rq := AtPrime q
    let S := Polynomial Rq
    let pc : Submonoid (Polynomial R) := Submonoid.map C.toMonoidHom q.primeCompl
    let _ : Algebra (Polynomial R) S := algebra R Rq
    have : IsLocalization pc S := isLocalization q.primeCompl Rq
    let pS : Ideal S := p.map (algebraMap (Polynomial R) S)
    have disj : Disjoint (pc : Set (Polynomial R)) (p : Set (Polynomial R)) := by
      refine disjoint_left.mpr fun a ha hap => ?_
      rcases ha with ⟨b, hb, rfl⟩
      exact hb hap
    have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc S p hp disj
    have : IsLocalization.AtPrime (AtPrime pS) p := by
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
        (AtPrime pS) pS
      exact (IsLocalization.under_map_of_isPrime_disjoint pc S hp disj).symm
    have hcomap : pS.comap C = maximalIdeal Rq := by
      rw [← IsLocalization.map_under q.primeCompl Rq (pS.comap C),
        ← IsLocalization.map_under q.primeCompl Rq (maximalIdeal Rq)]
      simp only [Ideal.comap_comap, S, pS]
      rw [← algebraMap_eq (R := Rq),
        ← IsScalarTower.algebraMap_eq R Rq (Polynomial Rq),
        IsScalarTower.algebraMap_eq R (Polynomial R) (Polynomial Rq), ← Ideal.comap_comap,
        ← Ideal.under_def (Polynomial R),
        IsLocalization.under_map_of_isPrime_disjoint pc S hp disj]
      simp [q, IsLocalization.AtPrime.under_maximalIdeal Rq q]
    obtain ⟨rs, hreg_q, hgen_q, hlen_q⟩ := hR q
    have hlen_q' : (rs.length : ℕ∞) = (maximalIdeal Rq).height := by
      rw [hlen_q, ← IsLocalization.height_under q.primeCompl (maximalIdeal Rq),
        IsLocalization.AtPrime.under_maximalIdeal Rq q]
    have hpheight : pS.height = p.height :=
      IsLocalization.height_map_of_disjoint pc p disj
    let eLoc : AtPrime pS ≃+* AtPrime p :=
      (IsLocalization.algEquiv p.primeCompl (AtPrime pS)
        (AtPrime p)).toRingEquiv
    exact hasRegMaxGen eLoc hpheight
      (hasRegMaxGen_local_poly rs hreg_q hgen_q hlen_q' pS hcomap)

  have hasRegMaxGen_mvPoly (K : Type) [Field K] :
      ∀ n : ℕ, HasRegMaxGen (MvPolynomial (Fin n) K)
    | 0 => hasRegMaxGen_of_ringEquiv (isEmptyRingEquiv K (Fin 0)).symm
        (hasRegMaxGen_of_field K)
    | n + 1 =>
      hasRegMaxGen_of_ringEquiv (finSuccEquiv K n).toRingEquiv.symm
        (hasRegMaxGen_poly (hasRegMaxGen_mvPoly K n))

  have length_le {R : Type} [CommRing R] [IsNoetherianRing R]
      {rs : List R} (hreg : IsWeaklyRegular R rs)
      {P : Ideal R} [P.IsPrime] (hle : ofList rs ≤ P) :
      (rs.length : ℕ∞) ≤ P.height := by
    let RP := AtPrime P
    have hRP_reg : IsRegular RP (rs.map (algebraMap R RP)) :=
      hreg.isRegular_of_isLocalization_of_mem RP P fun r hr => hle (subset_span hr)
    have hdim := Module.supportDim_add_length_eq_supportDim_of_isRegular
      (rs.map (algebraMap R RP)) hRP_reg
    rw [Module.supportDim_self_eq_ringKrullDim RP, length_map] at hdim
    have hkrull : ringKrullDim RP = (P.height : WithBot ℕ∞) := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := RP),
        ← IsLocalization.height_under P.primeCompl, IsLocalization.AtPrime.under_maximalIdeal RP P]
    have hnt := hRP_reg.quot_ofList_smul_nontrivial ⊤
    have hnbot : supportDim RP
        (RP ⧸ (ofList (rs.map (algebraMap R RP)) • (⊤ : Submodule RP RP))) ≠ ⊥ :=
      (Module.supportDim_ne_bot_iff_nontrivial _ _).mpr hnt
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hnbot
    rw [← hd, hkrull] at hdim
    have : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) := by
      rw [← hdim]
      exact WithBot.coe_le_coe.mpr le_add_self
    exact WithBot.coe_le_coe.mp this

  have height_eq {K : Type} [Field K] (n : ℕ)
      {rs : List (MvPolynomial (Fin n) K)}
      (hreg : IsWeaklyRegular (MvPolynomial (Fin n) K) rs)
      {P : Ideal (MvPolynomial (Fin n) K)}
      (hP : P ∈ associatedPrimes (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K ⧸ ofList rs)) :
      P.height = rs.length ∧ P ∈ (ofList rs).minimalPrimes := by
    let A := MvPolynomial (Fin n) K
    have hPprime : P.IsPrime := hP.isPrime
    have hle : ofList rs ≤ P := by
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
      obtain ⟨_, x, hx⟩ := hP
      intro a ha
      rw [hx, mem_colon_singleton]
      obtain ⟨b, rfl⟩ := mk_surjective x
      change mk (ofList rs) (a * b) = 0
      rw [eq_zero_mem]
      exact mul_mem_right b _ ha
    have hge : (rs.length : ℕ∞) ≤ P.height := length_le hreg hle
    obtain ⟨fs, hfs_reg, hfs_gen, hfs_len⟩ := hasRegMaxGen_mvPoly K n P
    let AP := AtPrime P
    have hAP_reg : IsRegular AP (rs.map (algebraMap A AP)) :=
      hreg.isRegular_of_isLocalization_of_mem AP P fun r hr => hle (subset_span hr)
    have hP_loc : maximalIdeal AP ∈
        associatedPrimes AP (AP ⧸ ofList (rs.map (algebraMap A AP))) := by
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP ⊢
      obtain ⟨_, x, hx⟩ := hP
      obtain ⟨a, rfl⟩ := mk_surjective x
      have hmemP : ∀ r : A, r ∈ P ↔ r * a ∈ ofList rs := fun r => by
        rw [hx, mem_colon_singleton, mem_bot]
        change mk (ofList rs) (r * a) = 0 ↔ _
        exact eq_zero_mem
      refine ⟨(maximalIdeal.isMaximal AP).isPrime,
        mk (ofList (rs.map (algebraMap A AP))) (algebraMap A AP a), ?_⟩
      ext z
      rw [mem_colon_singleton, mem_bot]
      change z ∈ maximalIdeal AP ↔
        mk (ofList (rs.map (algebraMap A AP))) (z * algebraMap A AP a) = 0
      rw [eq_zero_mem, ← map_ofList]
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      have hmul : IsLocalization.mk' AP r s * algebraMap A AP a = IsLocalization.mk' AP (r * a) s := by
        rw [← IsLocalization.mk'_one (M := P.primeCompl) AP a, ← IsLocalization.mk'_mul, mul_one]
      rw [hmul, ← AtPrime.map_eq_maximalIdeal (I := P)]
      rw [IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
      constructor
      · rintro ⟨t, ht, htr⟩
        refine ⟨t, ht, ?_⟩
        rw [← mul_assoc]
        exact (hmemP (t * r)).mp htr
      · rintro ⟨t, ht, htra⟩
        refine ⟨t, ht, ?_⟩
        rw [← mul_assoc] at htra
        exact (hmemP (t * r)).mpr htra
    have hle' : P.height ≤ rs.length := by
      rw [← hfs_len]
      by_contra hlt
      push Not at hlt
      have hlt_nat : (rs.map (algebraMap A AP)).length < fs.length := by
        rw [length_map]
        exact cast_lt.mp hlt
      exact not_mem hfs_reg.toIsWeaklyRegular
        hAP_reg.toIsWeaklyRegular (fun f hf => hfs_gen ▸ subset_span hf) hlt_nat hP_loc
    have heq : P.height = rs.length := le_antisymm hle' hge
    refine ⟨heq, ⟨⟨hPprime, hle⟩, fun Q hQ hQP => ?_⟩⟩
    have hQprime : Q.IsPrime := hQ.1
    have hQge : (rs.length : ℕ∞) ≤ Q.height := length_le hreg hQ.2
    by_contra hne
    have hlt : Q < P := lt_of_le_of_ne hQP (fun h => hne h.symm.le)
    have hstep := height_add_isPrime hlt
    rw [heq] at hstep
    have hcomb : (rs.length : ℕ∞) + 1 ≤ (rs.length : ℕ∞) :=
      le_trans (add_le_add_left hQge 1) hstep
    exact lt_irrefl _ ((ENat.add_one_le_iff (ENat.natCast_ne_top rs.length)).mp hcomb)

  have maximal_height_eq (K : Type) [Field K] :
      ∀ (n : ℕ) (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal], m.height = n
    | 0, m, hm => by
      have e := isEmptyRingEquiv K (Fin 0)
      have hbot : m = ⊥ := eq_bot_iff.mpr fun x hx => by
        by_contra hx0
        have hne : e x ≠ 0 := fun h0 => hx0 (e.injective (by simpa using h0))
        have hu : IsUnit x := by
          refine ⟨⟨x, e.symm (e x)⁻¹, ?_, ?_⟩, rfl⟩
          · apply e.injective; simp [hne]
          · apply e.injective; simp [hne]
        exact hm.ne_top (eq_top_of_isUnit_mem m hx hu)
      simp [hbot]
    | n + 1, m, hm => by
      let e := (finSuccEquiv K n).toRingEquiv
      let m' : Ideal (Polynomial (MvPolynomial (Fin n) K)) := m.map e
      have hm' : m'.IsMaximal := Ideal.map_isMaximal_of_equiv e
      let q : Ideal (MvPolynomial (Fin n) K) := m'.comap C
      have hq : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing m'
      have : m'.LiesOver q := ⟨rfl⟩
      have hht := Polynomial.height_eq_height_add_one q m'
      have hqht := maximal_height_eq K n q
      rw [← e.height_map m, show m.map e = m' from rfl, hht, hqht]
      simp

  have ratFunc_infin (k : Type) [Field k] : Infinite (RatFunc k) := by
    refine Infinite.of_injective
      (fun m : ℕ => algebraMap (Polynomial k) (RatFunc k) (pX ^ m)) ?_
    intro a b hab
    have h1 : (pX : Polynomial k) ^ a = pX ^ b :=
      IsFractionRing.injective (Polynomial k) (RatFunc k) hab
    have h2 := congrArg natDegree h1
    simpa using h2

  let mvPolyTensorEquiv {k K : Type} [Field k] [Field K]
      [Algebra k K] (n : ℕ) :
      let _ : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
        (map (algebraMap k K)).toAlgebra
      (MvPolynomial (Fin n) k ⊗[k] K) ≃ₗ[MvPolynomial (Fin n) k] MvPolynomial (Fin n) K := by
    let A := MvPolynomial (Fin n) k
    let AK := MvPolynomial (Fin n) K
    let _ : Algebra A AK := (map (algebraMap k K)).toAlgebra
    let e0 : A ⊗[k] K ≃ₗ[k] AK :=
      (TensorProduct.comm k A K).trans
        ((algebraTensorAlgEquiv k K).toLinearEquiv.restrictScalars k)
    exact
      { toFun := e0
        invFun := e0.symm
        left_inv := e0.left_inv
        right_inv := e0.right_inv
        map_add' := e0.map_add
        map_smul' := fun a x => by
          refine TensorProduct.induction_on x ?_ ?_ ?_
          · simp
          · intro p c
            change (algebraTensorAlgEquiv k K) (c ⊗ₜ[k] (a * p)) =
              map (algebraMap k K) a *
                (algebraTensorAlgEquiv k K) (c ⊗ₜ[k] p)
            simp only [MvPolynomial.algebraTensorAlgEquiv_tmul, map_mul, Algebra.smul_def]
            ring
          · intro x y hx hy
            dsimp only [RingHom.id_apply] at hx hy ⊢
            rw [smul_add, e0.map_add, e0.map_add, smul_add, hx, hy] }

  have mvPoly_map_flat {k K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ) :
      let _ : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
        (map (algebraMap k K)).toAlgebra
      Flat (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) := by
    let A := MvPolynomial (Fin n) k
    let AK := MvPolynomial (Fin n) K
    let _ : Algebra A AK := (map (algebraMap k K)).toAlgebra
    have hfree : Free A (A ⊗[k] K) := by
      let b := Module.Basis.ofVectorSpace k K
      exact Free.of_basis (b.baseChange A)
    have hflat : Flat A (A ⊗[k] K) := Flat.of_free
    exact Flat.of_linearEquiv (mvPolyTensorEquiv n).symm

  have ncard_le_baseChange {k K : Type} [Field k] [Field K]
      [Algebra k K] (n : ℕ) (rs : List (MvPolynomial (Fin n) k)) :
      (associatedPrimes (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸ ofList rs)).ncard ≤
        (associatedPrimes (MvPolynomial (Fin n) K)
          (MvPolynomial (Fin n) K ⧸ ofList
            (rs.map (map (algebraMap k K))))).ncard := by
    let A := MvPolynomial (Fin n) k
    let AK := MvPolynomial (Fin n) K
    let ι : A →+* AK := map (algebraMap k K)
    let _ : Algebra A AK := ι.toAlgebra
    have hflat : Flat A AK := mvPoly_map_flat n
    let I : Ideal A := ofList rs
    let IK : Ideal AK := ofList (rs.map ι)
    have hIK : IK = I.map (algebraMap A AK) := (map_ofList ι rs).symm
    have hfinK : (associatedPrimes AK (AK ⧸ IK)).Finite := associatedPrimes.finite AK (AK ⧸ IK)
    have hex : ∀ p ∈ associatedPrimes A (A ⧸ I),
        ∃ P ∈ associatedPrimes AK (AK ⧸ IK), P.comap ι = p := by
      intro p hp
      have hp' := hp
      rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp'
      obtain ⟨hp_prime, x, hx⟩ := hp'
      have hker : p ≤ ker (toSpanSingleton A (A ⧸ I) x) := fun a ha => by
        rw [hx, mem_colon_singleton] at ha
        simpa [mem_ker] using ha
      let φ : (A ⧸ p) →ₗ[A] (A ⧸ I) :=
        liftQ p (toSpanSingleton A (A ⧸ I) x) hker
      have hφ_inj : Injective φ := by
        rw [← ker_eq_bot, Submodule.ker_liftQ_eq_bot]
        intro a ha
        rw [mem_ker, LinearMap.toSpanSingleton_apply] at ha
        rw [hx, mem_colon_singleton, mem_bot]
        exact ha
      have hφ_tens : Injective (φ.lTensor AK) :=
        Flat.lTensor_preserves_injective_linearMap φ hφ_inj
      let eI : AK ⊗[A] (A ⧸ I) ≃ₗ[AK] (AK ⧸ IK) :=
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot AK I).symm.toLinearEquiv ≪≫ₗ
          quotEquivOfEq _ _ hIK.symm
      let eP : AK ⊗[A] (A ⧸ p) ≃ₗ[AK] (AK ⧸ p.map (algebraMap A AK)) :=
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot AK p).symm.toLinearEquiv
      have hψ_inj : Injective
          ((eI.toLinearMap.comp (baseChange AK φ)).comp eP.symm.toLinearMap) := by
        refine eI.injective.comp (hφ_tens.comp eP.symm.injective)
      have hnt_p : Nontrivial (AK ⧸ p.map (algebraMap A AK)) := by
        have hinj : ker (Algebra.linearMap k K) = ⊥ :=
          ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective k K)
        obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective hinj
        let Ψ : AK →ₗ[A] A :=
          (AlgebraTensorModule.rid k A A).toLinearMap.comp
            ((baseChange A ρ).comp (mvPolyTensorEquiv n).symm.toLinearMap)
        have hΨ1 : Ψ 1 = 1 := by
          have h1 : (mvPolyTensorEquiv n) (1 ⊗ₜ[k] (1 : K)) = (1 : AK) := by
            change (algebraTensorAlgEquiv k K) (1 ⊗ₜ[k] (1 : A)) = (1 : AK)
            simp [MvPolynomial.algebraTensorAlgEquiv_tmul]
          have hsymm : (mvPolyTensorEquiv n).symm (1 : AK) = 1 ⊗ₜ[k] (1 : K) :=
            (mvPolyTensorEquiv n).symm_apply_eq.mpr h1.symm
          have hρ1 : ρ 1 = 1 := by simpa using congr_fun hρ (1 : k)
          change AlgebraTensorModule.rid k A A
            ((baseChange A ρ) ((mvPolyTensorEquiv n).symm 1)) = 1
          rw [hsymm, LinearMap.baseChange_tmul, hρ1, AlgebraTensorModule.rid_tmul, one_smul]
        have hΨp : ∀ z ∈ p.map (algebraMap A AK), ∀ r : AK, Ψ (r * z) ∈ p := by
          intro z hz
          rw [map] at hz
          refine Submodule.span_induction ?_ (fun _ => by simp)
            (fun x y _ _ hx hy r => by rw [mul_add, map_add]; exact p.add_mem (hx r) (hy r))
            (fun s x _ hx r => by
              change Ψ (r * (s * x)) ∈ p
              rw [← mul_assoc]
              exact hx (r * s)) hz
          rintro _ ⟨a, ha, rfl⟩ r
          have hsmul : r * algebraMap A AK a = a • r := by
            rw [Algebra.smul_def, mul_comm]
          rw [hsmul, Ψ.map_smul, smul_eq_mul]
          exact p.mul_mem_right (Ψ r) ha
        refine nontrivial_iff.mpr fun htop => ?_
        have h1mem : (1 : AK) ∈ p.map (algebraMap A AK) := by rw [htop]; trivial
        have h1p : (1 : A) ∈ p := by
          have := hΨp 1 h1mem 1
          simpa [hΨ1] using this
        exact hp_prime.ne_top (eq_top_of_isUnit_mem p h1p isUnit_one)
      obtain ⟨P, hP⟩ := associatedPrimes.nonempty AK (AK ⧸ p.map (algebraMap A AK))
      have hP_IK : P ∈ associatedPrimes AK (AK ⧸ IK) :=
        IsAssociatedPrime.map_of_injective _ hP hψ_inj
      refine ⟨P, hP_IK, ?_⟩
      refine le_antisymm ?_ ?_
      · intro a ha
        by_contra hap
        have hreg_a : IsSMulRegular (A ⧸ p) a := by
          intro u v huv
          have hne : mk p a ≠ 0 := by
            rwa [Ne, eq_zero_mem]
          exact mul_left_cancel₀ hne huv
        have hreg_tens : IsSMulRegular (AK ⊗[A] (A ⧸ p)) a := hreg_a.lTensor AK
        have hreg_AK : IsSMulRegular (AK ⧸ p.map (algebraMap A AK)) (ι a) := by
          intro u v huv
          apply eP.symm.injective
          apply hreg_tens
          have hsmul : ∀ w : AK ⧸ p.map (algebraMap A AK),
              a • eP.symm w = eP.symm (ι a • w) := fun w => by
            rw [eP.symm.map_smul]
            exact (algebraMap_smul AK a (eP.symm w)).symm
          change a • eP.symm u = a • eP.symm v
          have huv' : ι a • u = ι a • v := huv
          rw [hsmul u, hsmul v, huv']
        have hmem : ι a ∈ ⋃ q ∈ associatedPrimes AK (AK ⧸ p.map (algebraMap A AK)), (q : Set AK) :=
          Set.mem_biUnion hP ha
        rw [biUnion_associatedPrimes_eq_compl_regular AK (AK ⧸ p.map (algebraMap A AK))] at hmem
        exact hmem hreg_AK
      · intro a ha
        have hP' := hP
        rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP'
        obtain ⟨_, y, hy⟩ := hP'
        rw [mem_comap, hy, mem_colon_singleton, mem_bot]
        obtain ⟨z, rfl⟩ := mk_surjective y
        change mk (p.map (algebraMap A AK)) (ι a * z) = 0
        rw [eq_zero_mem]
        exact mul_mem_right z _ (mem_map_of_mem _ ha)
    choose f hf_mem hf_comap using hex
    let g : associatedPrimes A (A ⧸ I) → associatedPrimes AK (AK ⧸ IK) :=
      fun p => ⟨f p.1 p.2, hf_mem p.1 p.2⟩
    have hg_inj : Injective g := by
      intro p₁ p₂ h
      apply Subtype.ext
      rw [← hf_comap p₁.1 p₁.2, ← hf_comap p₂.1 p₂.2]
      exact congrArg (fun q => q.1.comap ι) h
    have : Finite (associatedPrimes AK (AK ⧸ IK)) := hfinK.to_subtype
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective g hg_inj

  have exists_notMem {K V : Type} [Field K] [Infinite K]
      [AddCommGroup V] [Module K V] (S : Finset (Submodule K V))
      (hprop : ∀ W ∈ S, W ≠ ⊤) : ∃ v : V, ∀ W ∈ S, v ∉ W := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert W S hWS ih =>
      obtain ⟨v, hv⟩ := ih fun U hU => hprop U (Finset.mem_insert_of_mem hU)
      by_cases hvW : v ∈ W
      · have hWne : W ≠ ⊤ := hprop W (Finset.mem_insert_self W S)
        obtain ⟨w, hwW⟩ : ∃ w : V, w ∉ W := by
          by_contra hall
          push Not at hall
          exact hWne (eq_top_iff.mpr fun x _ => hall x)
        let bad : Submodule K V → Set K := fun U => { t : K | w + t • v ∈ U }
        have hbad_sub : ∀ U ∈ S, (bad U).Subsingleton := by
          intro U hU t₁ ht₁ t₂ ht₂
          by_contra hne
          have hdiff : (t₁ - t₂) • v ∈ U := by
            have heq : (t₁ - t₂) • v = (w + t₁ • v) - (w + t₂ • v) := by
              rw [sub_smul]; abel
            rw [heq]
            exact U.sub_mem ht₁ ht₂
          have hvU : v ∈ U := by
            have hinv := U.smul_mem (t₁ - t₂)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
          exact hv U hU hvU
        have hfin : (⋃ U ∈ (S : Set (Submodule K V)), bad U).Finite :=
          S.finite_toSet.biUnion fun U hU => (hbad_sub U hU).finite
        have hne_univ : (Set.univ \ ⋃ U ∈ (S : Set (Submodule K V)), bad U).Nonempty :=
          (Set.infinite_univ.sdiff hfin).nonempty
        obtain ⟨t, _, ht⟩ := hne_univ
        refine ⟨w + t • v, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hUS
        · intro hmem
          have : w ∈ U := by
            have heq : w = (w + t • v) - t • v := by abel
            rw [heq]
            exact U.sub_mem hmem (U.smul_mem t hvW)
          exact hwW this
        · intro hmem
          exact ht (Set.mem_biUnion hUS hmem)
      · refine ⟨v, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hUS
        · exact hvW
        · exact hv U hUS

  have poly_card_le {L : Type} [Field L] :
      ∀ (d : ℕ) (f : Polynomial L), f ≠ 0 → f.natDegree ≤ d →
        { Q : Ideal (Polynomial L) | Q.IsPrime ∧ f ∈ Q }.Finite ∧
          { Q : Ideal (Polynomial L) | Q.IsPrime ∧ f ∈ Q }.ncard ≤ f.natDegree := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hf hd
      let S : Set (Ideal (Polynomial L)) := { Q | Q.IsPrime ∧ f ∈ Q }
      by_cases hne : S.Nonempty
      · obtain ⟨Q₀, hQ₀prime, hfQ₀⟩ := hne
        have hQ₀bot : Q₀ ≠ ⊥ := fun hbot => hf (by rw [hbot, mem_bot] at hfQ₀; exact hfQ₀)
        let π : Polynomial L := Submodule.IsPrincipal.generator Q₀
        have hgen : Q₀ = span {π} := (Ideal.span_singleton_generator Q₀).symm
        have hπ0 : π ≠ 0 := fun h0 => hQ₀bot (by rw [hgen, h0, Ideal.span_singleton_zero])
        have hπ_prime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hgen ▸ hQ₀prime)
        have hQ₀max : Q₀.IsMaximal :=
          hgen ▸ PrincipalIdealRing.isMaximal_of_irreducible hπ_prime.irreducible
        have hπ_deg : 1 ≤ π.natDegree := by
          have hnu : ¬ IsUnit π := hπ_prime.not_isUnit
          rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hπ0] at hnu
          have : π.natDegree ≠ 0 := fun h0 => hnu (by simp [h0])
          omega
        have hdvd : π ∣ f := Ideal.mem_span_singleton.mp (hgen ▸ hfQ₀)
        obtain ⟨g, hfg⟩ := hdvd
        have hg0 : g ≠ 0 := fun h0 => hf (by simp [hfg, h0])
        have hdeg_sum : f.natDegree = π.natDegree + g.natDegree := by
          rw [hfg, Polynomial.natDegree_mul hπ0 hg0]
        have hg_lt : g.natDegree < d := by omega
        obtain ⟨hfin_g, hcard_g⟩ := ih g.natDegree hg_lt g hg0 le_rfl
        have hsub : S ⊆ insert Q₀ { Q : Ideal (Polynomial L) | Q.IsPrime ∧ g ∈ Q } := by
          intro Q ⟨hQprime, hfQ⟩
          rw [hfg] at hfQ
          rcases hQprime.mem_or_mem hfQ with hπQ | hgQ
          · left
            have hle : Q₀ ≤ Q := by rw [hgen, Ideal.span_singleton_le_iff_mem]; exact hπQ
            exact (hQ₀max.eq_of_le hQprime.ne_top hle).symm
          · right
            exact ⟨hQprime, hgQ⟩
        have hfin : S.Finite := (hfin_g.insert Q₀).subset hsub
        refine ⟨hfin, ?_⟩
        calc
          S.ncard ≤ (insert Q₀ { Q : Ideal (Polynomial L) | Q.IsPrime ∧ g ∈ Q }).ncard :=
            Set.ncard_le_ncard hsub (hfin_g.insert Q₀)
          _ ≤ { Q : Ideal (Polynomial L) | Q.IsPrime ∧ g ∈ Q }.ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ g.natDegree + 1 := Nat.add_le_add_right hcard_g 1
          _ ≤ π.natDegree + g.natDegree := by omega
          _ = f.natDegree := hdeg_sum.symm
      · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        change S.Finite ∧ S.ncard ≤ f.natDegree
        rw [hemp]
        exact ⟨Set.finite_empty, by simp⟩

  have C_of_isPrime {R : Type} [CommRing R] [IsNoetherianRing R]
      (p : Ideal R) [p.IsPrime] : (p.map C).height = p.height := by
    have hprime : (p.map C).IsPrime := by
      rw [← isDomain_iff_prime]
      exact (Ideal.polynomialQuotientEquivQuotientPolynomial p).symm.toMulEquiv.isDomain
        (Polynomial (R ⧸ p))
    have hlies : (p.map C).LiesOver p := by
      refine ⟨le_antisymm Ideal.le_comap_map fun r hr => ?_⟩
      rw [mem_comap] at hr
      have := (Ideal.mem_map_C_iff.mp hr) 0
      simpa using this
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p (p.map C)
    simpa [Ideal.map_quotient_self] using h

  have C_add_one {R : Type} [CommRing R] [IsNoetherianRing R]
      (P : Ideal (Polynomial R)) [P.IsPrime] :
      P.height ≤ (P.comap C).height + 1 := by
    let p := P.comap C
    have : p.IsPrime := comap_isPrime C P
    have : P.LiesOver p := ⟨rfl⟩
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
    refine add_le_add_right ?_ p.height
    let e : (Polynomial R ⧸ p.map C) ≃+* Polynomial (R ⧸ p) :=
      (Ideal.polynomialQuotientEquivQuotientPolynomial p).symm
    let Q : Ideal (Polynomial (R ⧸ p)) :=
      (P.map (mk (p.map C))).map e.toRingHom
    have hPmap_prime : (P.map (mk (p.map C))).IsPrime := by
      refine Ideal.map_isPrime_of_surjective mk_surjective ?_
      rw [mk_ker]
      exact map_comap_le
    have hQprime : Q.IsPrime := Ideal.map_isPrime_of_equiv e
    have hQcomap : Q.comap C = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := mk_surjective x
      rw [mem_bot, eq_zero_mem]
      have h1 : e.symm (C (mk p r)) ∈
          P.map (mk (p.map C)) := by
        have hx' : C (mk p r) ∈
            (P.map (mk (p.map C))).map e.toRingHom := hx
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx'
        obtain ⟨y, hy, hy_eq⟩ := hx'
        rw [← hy_eq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
        exact hy
      have h2 : e.symm (C (mk p r)) =
          mk (p.map C) (C r) := by
        simp [e, Ideal.polynomialQuotientEquivQuotientPolynomial]
      rw [h2] at h1
      have h3 : C r ∈ (P.map (mk (p.map C))).comap
          (mk (p.map C)) := h1
      rw [Ideal.comap_map_of_surjective _ mk_surjective] at h3
      change C r ∈ P ⊔ RingHom.ker (mk (p.map C)) at h3
      rw [mk_ker, sup_eq_left.mpr map_comap_le] at h3
      exact h3
    let L := FractionRing (R ⧸ p)
    let M : Submonoid (Polynomial (R ⧸ p)) :=
      Submonoid.map C.toMonoidHom (nonZeroDivisors (R ⧸ p))
    let _ : Algebra (Polynomial (R ⧸ p)) (Polynomial L) := algebra (R ⧸ p) L
    have : IsLocalization M (Polynomial L) := isLocalization (nonZeroDivisors (R ⧸ p)) L
    have hdisj : Disjoint (M : Set (Polynomial (R ⧸ p))) (Q : Set (Polynomial (R ⧸ p))) := by
      refine disjoint_left.mpr fun a ha haQ => ?_
      rcases ha with ⟨b, hb, rfl⟩
      have hb0 : b = 0 := by
        have : b ∈ Q.comap C := haQ
        rwa [hQcomap, mem_bot] at this
      rw [hb0] at hb
      exact zero_notMem_nonZeroDivisors hb
    have hQht : (Q.map (algebraMap (Polynomial (R ⧸ p)) (Polynomial L))).height = Q.height :=
      IsLocalization.height_map_of_disjoint M Q hdisj
    have hQL_prime : (Q.map (algebraMap (Polynomial (R ⧸ p)) (Polynomial L))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial L) Q hQprime hdisj
    have hQL_le : ((Q.map (algebraMap (Polynomial (R ⧸ p)) (Polynomial L))).height : WithBot ℕ∞) ≤
        ringKrullDim (Polynomial L) :=
      Ideal.height_le_ringKrullDim_of_ne_top hQL_prime.ne_top
    have hdimL : ringKrullDim (Polynomial L) = (1 : WithBot ℕ∞) := by
      rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField L),
        zero_add]
    rw [hdimL, hQht] at hQL_le
    have hQeq : (P.map (mk (p.map C))).height = Q.height :=
      (e.height_map _).symm
    change (P.map (mk (p.map C))).height ≤ 1
    rw [hQeq]
    exact WithBot.coe_le_coe.mp hQL_le

  let wdegLe {K : Type} [Field K] {m : ℕ} (D : ℕ)
      (p : Polynomial (MvPolynomial (Fin m) K)) : Prop :=
    ∀ k, p.coeff k ≠ 0 → (p.coeff k).totalDegree + k ≤ D

  have wdegLe_mono {K : Type} [Field K] {m D₁ D₂ : ℕ}
      {p : Polynomial (MvPolynomial (Fin m) K)} (h : wdegLe D₁ p) (hle : D₁ ≤ D₂) :
      wdegLe D₂ p := fun k hk => le_trans (h k hk) hle

  have wdegLe_zero {K : Type} [Field K] {m D : ℕ} :
      wdegLe D (0 : Polynomial (MvPolynomial (Fin m) K)) := fun _ hk => absurd rfl hk

  have wdegLe_add {K : Type} [Field K] {m D : ℕ}
      {p q : Polynomial (MvPolynomial (Fin m) K)} (hp : wdegLe D p) (hq : wdegLe D q) :
      wdegLe D (p + q) := by
    intro k hk
    rw [Polynomial.coeff_add] at hk ⊢
    refine le_trans (Nat.add_le_add_right (totalDegree_add _ _) k) ?_
    rw [← max_add_add_right]
    refine max_le ?_ ?_
    · by_cases h0 : p.coeff k = 0
      · rw [h0, totalDegree_zero, zero_add]
        have hq0 : q.coeff k ≠ 0 := by intro h; apply hk; simp [h0, h]
        exact le_trans (Nat.le_add_left k _) (hq k hq0)
      · exact hp k h0
    · by_cases h0 : q.coeff k = 0
      · rw [h0, totalDegree_zero, zero_add]
        have hp0 : p.coeff k ≠ 0 := by intro h; apply hk; simp [h0, h]
        exact le_trans (Nat.le_add_left k _) (hp k hp0)
      · exact hq k h0

  have wdegLe_neg {K : Type} [Field K] {m D : ℕ}
      {p : Polynomial (MvPolynomial (Fin m) K)} (hp : wdegLe D p) :
      wdegLe D (-p) := by
    intro k hk
    rw [Polynomial.coeff_neg] at hk ⊢
    rw [MvPolynomial.totalDegree_neg]
    exact hp k (neg_ne_zero.mp hk)

  have wdegLe_sub {K : Type} [Field K] {m D : ℕ}
      {p q : Polynomial (MvPolynomial (Fin m) K)} (hp : wdegLe D p) (hq : wdegLe D q) :
      wdegLe D (p - q) := by
    rw [sub_eq_add_neg]
    exact wdegLe_add hp (wdegLe_neg hq)

  have wdegLe_C {K : Type} [Field K] {m D₁ D₂ r : ℕ}
      {a : MvPolynomial (Fin m) K} {p : Polynomial (MvPolynomial (Fin m) K)}
      (ha : a.totalDegree ≤ D₁) (hp : wdegLe D₂ p) :
      wdegLe (D₁ + r + D₂) (C a * pX ^ r * p) := by
    intro k hk
    rw [mul_assoc, coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hk ⊢
    split_ifs at hk ⊢ with hle
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul hk
      have hp0 : p.coeff (k - r) ≠ 0 := right_ne_zero_of_mul hk
      have h1 := totalDegree_mul a (p.coeff (k - r))
      have h2 := hp (k - r) hp0
      omega
    · simp at hk

  have mul_X_pow {K : Type} [Field K] {m D r : ℕ}
      {p : Polynomial (MvPolynomial (Fin m) K)} (hp : wdegLe D p) :
      wdegLe (D + r) (p * pX ^ r) := by
    intro k hk
    rw [Polynomial.coeff_mul_X_pow'] at hk ⊢
    split_ifs at hk ⊢ with hle
    · have h1 := hp (k - r) hk
      omega
    · exact absurd rfl hk

  have wdegLe_finSuccEquiv {K : Type} [Field K] {m D : ℕ}
      {f : MvPolynomial (Fin (m + 1)) K} (hf : f.totalDegree ≤ D) :
      wdegLe D (finSuccEquiv K m f) := fun k hk =>
    le_trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f k hk) hf

  have wdegLe_modByMonic {K : Type} [Field K] {m : ℕ}
      {P₀ : Polynomial (MvPolynomial (Fin m) K)} (hP₀ : P₀.Monic)
      (hP₀deg : wdegLe P₀.natDegree P₀) :
      ∀ (deg : ℕ) (W : ℕ) (q : Polynomial (MvPolynomial (Fin m) K)),
        q.natDegree ≤ deg → wdegLe W q → wdegLe W (q %ₘ P₀) := by
    intro deg
    induction deg using Nat.strong_induction_on with
    | h deg ih =>
      intro W q hqdeg hqW
      by_cases hlt : q.natDegree < P₀.natDegree
      · have hmod : q %ₘ P₀ = q := by
          by_cases hq0 : q = 0
          · subst hq0; simp
          · exact (Polynomial.modByMonic_eq_self_iff hP₀).mpr
              (by rw [degree_eq_natDegree hq0, degree_eq_natDegree hP₀.ne_zero];
                  exact cast_lt.mpr hlt)
        rw [hmod]
        exact hqW
      · by_cases hq0 : q = 0
        · subst hq0; simpa using hqW
        · push Not at hlt
          by_cases hd0 : P₀.natDegree = 0
          · have hP1 : P₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP₀ hd0
            rw [hP1, Polynomial.modByMonic_one]
            exact wdegLe_zero
          · let k := q.natDegree
            let d := P₀.natDegree
            have hk_pos : 0 < k := by omega
            let sub_term := C q.leadingCoeff * pX ^ (k - d) * P₀
            let q' := q - sub_term
            have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
            have hlc_deg : q.leadingCoeff.totalDegree + k ≤ W := hqW k hlc_ne
            have hsub_W : wdegLe W sub_term := by
              have h1 := wdegLe_C (a := q.leadingCoeff) (r := k - d)
                (D₁ := q.leadingCoeff.totalDegree) (D₂ := d) le_rfl hP₀deg
              exact wdegLe_mono h1 (by omega)
            have hq'_W : wdegLe W q' := wdegLe_sub hqW hsub_W
            have hmod_eq : q' %ₘ P₀ = q %ₘ P₀ := by
              have hdiff : q' - q = P₀ * (-(C q.leadingCoeff * pX ^ (k - d))) := by
                dsimp [q', sub_term]; ring
              have hdvd : P₀ ∣ q' - q := ⟨_, hdiff⟩
              have h1 := (Polynomial.modByMonic_eq_zero_iff_dvd hP₀).mpr hdvd
              rw [Polynomial.sub_modByMonic] at h1
              exact sub_eq_zero.mp h1
            have hq'_deg : q'.natDegree < k := by
              by_cases hq'0 : q' = 0
              · rw [hq'0, Polynomial.natDegree_zero]; exact hk_pos
              · have hmon : (pX ^ (k - d) * P₀ : Polynomial (MvPolynomial (Fin m) K)).Monic :=
                  (Polynomial.monic_X_pow (k - d)).mul hP₀
                have h1 : sub_term = C q.leadingCoeff * (pX ^ (k - d) * P₀) := by
                  dsimp [sub_term]; ring
                have hsub_deg : sub_term.degree = q.degree := by
                  rw [h1, Polynomial.degree_C_mul hlc_ne, Polynomial.degree_mul,
                    Polynomial.degree_X_pow, degree_eq_natDegree hP₀.ne_zero,
                    degree_eq_natDegree hq0]
                  exact_mod_cast Nat.sub_add_cancel hlt
                have hsub_lc : sub_term.leadingCoeff = q.leadingCoeff := by
                  rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff,
                    mul_one]
                have hlt_deg : q'.degree < q.degree :=
                  Polynomial.degree_sub_lt_left hsub_deg.symm hq0 hsub_lc.symm
                rw [degree_eq_natDegree hq'0, degree_eq_natDegree hq0] at hlt_deg
                exact cast_lt.mp hlt_deg
            rw [← hmod_eq]
            exact ih q'.natDegree (lt_of_lt_of_le hq'_deg hqdeg) W q' le_rfl hq'_W

  let mulMat {R : Type} [CommRing R]
      {P₀ : Polynomial R} (hP₀ : P₀.Monic) (f : Polynomial R) :
      Matrix (Fin P₀.natDegree) (Fin P₀.natDegree) R :=
    LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hP₀) (AdjoinRoot.powerBasisAux' hP₀)
      (Algebra.lmul R (AdjoinRoot P₀) (AdjoinRoot.mk P₀ f))

  have mulMat_apply {R : Type} [CommRing R]
      {P₀ : Polynomial R} (hP₀ : P₀.Monic) (f : Polynomial R)
      (l j : Fin P₀.natDegree) :
      mulMat hP₀ f l j = ((f * pX ^ (j : ℕ)) %ₘ P₀).coeff (l : ℕ) := by
    dsimp [mulMat]
    rw [LinearMap.toMatrix_apply]
    have hbj : AdjoinRoot.powerBasisAux' hP₀ j = AdjoinRoot.mk P₀ (pX ^ (j : ℕ)) := by
      rw [map_pow, AdjoinRoot.mk_X]
      exact (AdjoinRoot.powerBasis' hP₀).basis_eq_pow j
    rw [hbj]
    change (AdjoinRoot.powerBasisAux' hP₀).repr
      (AdjoinRoot.mk P₀ f * AdjoinRoot.mk P₀ (pX ^ (j : ℕ))) l = _
    rw [← map_mul, AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

  have det_mulMat_le {K : Type} [Field K] {m N : ℕ}
      {P₀ : Polynomial (MvPolynomial (Fin m) K)} (hP₀ : P₀.Monic)
      (hP₀deg : wdegLe P₀.natDegree P₀)
      {f : Polynomial (MvPolynomial (Fin m) K)} (hf : wdegLe N f) :
      (mulMat hP₀ f).det.totalDegree ≤ P₀.natDegree * N := by
    rw [Matrix.det_apply]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
    by_cases hprod0 : (∏ j : Fin P₀.natDegree, mulMat hP₀ f (σ j) j) = 0
    · rw [hprod0, totalDegree_zero]; exact Nat.zero_le _
    · have hentry : ∀ j : Fin P₀.natDegree,
          (mulMat hP₀ f (σ j) j).totalDegree + (σ j : ℕ) ≤ N + (j : ℕ) := by
        intro j
        have hne : mulMat hP₀ f (σ j) j ≠ 0 := by
          intro h0
          exact hprod0 (prod_eq_zero (mem_univ j) h0)
        rw [mulMat_apply] at hne ⊢
        exact wdegLe_modByMonic hP₀ hP₀deg _ (N + (j : ℕ)) _ le_rfl (mul_X_pow hf) (σ j : ℕ) hne
      have hsum_le : (∑ j : Fin P₀.natDegree, (mulMat hP₀ f (σ j) j).totalDegree) +
          ∑ j : Fin P₀.natDegree, (σ j : ℕ) ≤
          P₀.natDegree * N + ∑ j : Fin P₀.natDegree, (j : ℕ) := by
        rw [← sum_add_distrib]
        calc
          ∑ j : Fin P₀.natDegree, ((mulMat hP₀ f (σ j) j).totalDegree + (σ j : ℕ))
            ≤ ∑ j : Fin P₀.natDegree, (N + (j : ℕ)) := sum_le_sum fun j _ => hentry j
          _ = P₀.natDegree * N + ∑ j : Fin P₀.natDegree, (j : ℕ) := by
            rw [sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fin,
              smul_eq_mul]
      have hperm : ∑ j : Fin P₀.natDegree, (σ j : ℕ) = ∑ j : Fin P₀.natDegree, (j : ℕ) :=
        Equiv.sum_comp σ (fun j : Fin P₀.natDegree => (j : ℕ))
      rw [hperm] at hsum_le
      have h1 := totalDegree_finsetProd univ
        (fun j : Fin P₀.natDegree => mulMat hP₀ f (σ j) j)
      omega

  have C_det {R : Type} [CommRing R]
      {P₀ : Polynomial R} (hP₀ : P₀.Monic) (f : Polynomial R) :
      C (mulMat hP₀ f).det ∈ span ({P₀, f} : Set (Polynomial R)) := by
    have : Free R (AdjoinRoot P₀) := hP₀.free_adjoinRoot
    have : modFinite R (AdjoinRoot P₀) := hP₀.finite_adjoinRoot
    let b := AdjoinRoot.powerBasisAux' hP₀
    let Lmap := Algebra.lmul R (AdjoinRoot P₀) (AdjoinRoot.mk P₀ f)
    have hchar : (mulMat hP₀ f).charpoly = Lmap.charpoly := LinearMap.charpoly_toMatrix Lmap b
    have haeval_end : aeval Lmap (mulMat hP₀ f).charpoly = 0 := by
      rw [hchar]
      exact LinearMap.aeval_self_charpoly Lmap
    have haeval : aeval (AdjoinRoot.mk P₀ f) (mulMat hP₀ f).charpoly = 0 := by
      have h1 : Algebra.lmul R (AdjoinRoot P₀)
          (aeval (AdjoinRoot.mk P₀ f) (mulMat hP₀ f).charpoly) = 0 := by
        rw [← Polynomial.aeval_algHom_apply (Algebra.lmul R (AdjoinRoot P₀)), haeval_end]
      have h2 := congr_fun h1 1
      simpa using h2
    have hsplit := Polynomial.X_mul_divX_add (mulMat hP₀ f).charpoly
    have hcoeff0 : (mulMat hP₀ f).charpoly.coeff 0 = (-1 : R) ^ P₀.natDegree * (mulMat hP₀ f).det := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
        Matrix.det_neg, card_fin]
    have hrel : AdjoinRoot.mk P₀ f * aeval (AdjoinRoot.mk P₀ f) (mulMat hP₀ f).charpoly.divX +
        AdjoinRoot.mk P₀ (C ((-1 : R) ^ P₀.natDegree * (mulMat hP₀ f).det)) = 0 := by
      have := congrArg (aeval (AdjoinRoot.mk P₀ f)) hsplit
      rw [haeval, map_add, map_mul, aeval_X, aeval_C, hcoeff0] at this
      simpa [AdjoinRoot.mk_C] using this
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective
      (aeval (AdjoinRoot.mk P₀ f) (mulMat hP₀ f).charpoly.divX)
    rw [← hq, ← map_mul, ← map_add, AdjoinRoot.mk_eq_zero] at hrel
    obtain ⟨h, hh⟩ := hrel
    have hmem_neg : C ((-1 : R) ^ P₀.natDegree * (mulMat hP₀ f).det) ∈
        span ({P₀, f} : Set (Polynomial R)) := by
      have heq : C ((-1 : R) ^ P₀.natDegree * (mulMat hP₀ f).det) =
          P₀ * h + f * (-q) := by
        linear_combination hh
      rw [heq]
      refine Ideal.add_mem _ (mul_mem_right h _ (subset_span (Set.mem_insert _ _))) ?_
      exact mul_mem_right (-q) _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hunit : C ((-1 : R) ^ P₀.natDegree) *
        C ((-1 : R) ^ P₀.natDegree * (mulMat hP₀ f).det) =
        C (mulMat hP₀ f).det := by
      rw [← map_mul, ← mul_assoc, ← mul_pow]
      simp
    rw [← hunit]
    exact Ideal.mul_mem_left _ _ hmem_neg

  have map_det_mulMat {R L : Type} [CommRing R] [Field L]
      (φ : R →+* L) {P₀ : Polynomial R} (hP₀ : P₀.Monic) (f : Polynomial R) :
      φ (mulMat hP₀ f).det = 0 ↔
        ∃ Q : Ideal (Polynomial L), Q.IsPrime ∧ P₀.map φ ∈ Q ∧ f.map φ ∈ Q := by
    let P₀' := P₀.map φ
    have hP₀' : P₀'.Monic := hP₀.map φ
    let f' := f.map φ
    have hdeg : P₀'.natDegree = P₀.natDegree := hP₀.natDegree_map φ
    have hdet_eq : φ (mulMat hP₀ f).det = (mulMat hP₀' f').det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      let e : Fin P₀.natDegree ≃ Fin P₀'.natDegree := finCongr hdeg.symm
      rw [← Matrix.det_reindex_self e ((mulMat hP₀ f).map φ)]
      congr 1
      ext l j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        mulMat_apply, e, finCongr_symm_apply]
      rw [← coeff_map, Polynomial.map_modByMonic φ hP₀, pMap_mul,
        Polynomial.map_pow, map_X]
      rfl
    rw [hdet_eq]
    let b' := AdjoinRoot.powerBasisAux' hP₀'
    let Lmap := Algebra.lmul L (AdjoinRoot P₀') (AdjoinRoot.mk P₀' f')
    have hfree : Free L (AdjoinRoot P₀') := hP₀'.free_adjoinRoot
    have hfin : modFinite L (AdjoinRoot P₀') := hP₀'.finite_adjoinRoot
    have hdet_lmul : (mulMat hP₀' f').det = Lmap.det := LinearMap.det_toMatrix b' Lmap
    have hunit_iff : IsUnit (mulMat hP₀' f').det ↔ IsUnit (AdjoinRoot.mk P₀' f') := by
      rw [hdet_lmul, ← LinearMap.isUnit_iff_isUnit_det]
      constructor
      · intro hu
        obtain ⟨g, hg⟩ := hu
        have hsurj : Surjective Lmap := by
          intro y
          refine ⟨g.inv y, ?_⟩
          have h1 : g.val (g.inv y) = y := congr_fun g.val_inv y
          simpa [hg] using h1
        obtain ⟨y, hy⟩ := hsurj 1
        exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
      · intro hu
        obtain ⟨u, hu⟩ := hu
        let g : Module.End L (AdjoinRoot P₀') := Algebra.lmul L (AdjoinRoot P₀') u.inv
        refine ⟨⟨Lmap, g, ?_, ?_⟩, rfl⟩
        · ext x
          change AdjoinRoot.mk P₀' f' * (u.inv * x) = x
          rw [← hu, ← mul_assoc, u.val_inv, one_mul]
        · ext x
          change u.inv * (AdjoinRoot.mk P₀' f' * x) = x
          rw [← hu, ← mul_assoc, u.inv_val, one_mul]
    have hspan_iff : IsUnit (AdjoinRoot.mk P₀' f') ↔ span ({P₀', f'} : Set (Polynomial L)) = ⊤ := by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective u.inv
        have hmul : AdjoinRoot.mk P₀' (f' * g - 1) = 0 := by
          rw [map_sub, map_mul, map_one, ← hu, hg, u.val_inv, sub_self]
        rw [AdjoinRoot.mk_eq_zero] at hmul
        obtain ⟨h, hh⟩ := hmul
        rw [Ideal.eq_top_iff_one]
        have h1 : (1 : Polynomial L) = P₀' * (-h) + f' * g := by linear_combination -hh
        rw [h1]
        exact Ideal.add_mem _ (mul_mem_right (-h) _ (subset_span (Set.mem_insert _ _)))
          (mul_mem_right g _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · intro htop
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at htop
        obtain ⟨a, b, hab⟩ := htop
        refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk P₀' b, ?_⟩
        have := congrArg (AdjoinRoot.mk P₀') hab
        simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at this
        rw [mul_comm]
        exact this
    rw [← not_ne_iff, ← isUnit_iff_ne_zero, hunit_iff, hspan_iff]
    constructor
    · intro hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      exact ⟨M, hMmax.isPrime, hle (subset_span (Set.mem_insert _ _)),
        hle (subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
    · rintro ⟨Q, hQprime, hP₀Q, hfQ⟩ htop
      have hle : span ({P₀', f'} : Set (Polynomial L)) ≤ Q := by
        rw [span_le]
        rintro x (rfl | rfl) <;> assumption
      rw [htop] at hle
      exact hQprime.ne_top (top_le_iff.mp hle)

  let linearShearEquiv {K : Type} [Field K] {m : ℕ}
      (v' : Fin (m + 1) → K) (hv'0 : v' 0 ≠ 0) :
      MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    let φ_hom : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
      mvAeval fun i =>
        if i = 0 then C (v' 0) * mvX 0
        else mvX i + C (v' i) * mvX 0
    let ψ_hom : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
      mvAeval fun i =>
        if i = 0 then C (v' 0)⁻¹ * mvX 0
        else mvX i - C (v' i * (v' 0)⁻¹) * mvX 0
    AlgEquiv.ofAlgHom φ_hom ψ_hom
      (algHom_ext fun i => by
        simp only [comp_apply, AlgHom.id_apply]
        by_cases hi : i = 0
        · subst hi
          simp only [φ_hom, ψ_hom, mvAeval_X, ↓reduceIte, map_mul,
            mvAeval_C, mvAlgebraMap_eq]
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hv'0, map_one, one_mul]
        · simp only [φ_hom, ψ_hom, mvAeval_X, if_neg hi, ↓reduceIte,
            map_sub, map_mul, mvAeval_C, mvAlgebraMap_eq]
          rw [← mul_assoc, ← C_mul, ← C_mul, mul_assoc (v' i),
            inv_mul_cancel₀ hv'0, mul_one, add_sub_cancel_right])
      (algHom_ext fun i => by
        simp only [comp_apply, AlgHom.id_apply]
        by_cases hi : i = 0
        · subst hi
          simp only [φ_hom, ψ_hom, mvAeval_X, ↓reduceIte, map_mul,
            mvAeval_C, mvAlgebraMap_eq]
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hv'0, map_one, one_mul]
        · simp only [φ_hom, ψ_hom, mvAeval_X, if_neg hi, ↓reduceIte,
            map_add, map_mul, mvAeval_C, mvAlgebraMap_eq]
          rw [← mul_assoc, sub_add_cancel])

  have linearShearEquiv_X {K : Type} [Field K] {m : ℕ}
      (v' : Fin (m + 1) → K) (hv'0 : v' 0 ≠ 0) (i : Fin (m + 1)) :
      linearShearEquiv v' hv'0 (mvX i) =
        if i = 0 then C (v' 0) * mvX 0
        else mvX i + C (v' i) * mvX 0 := by
    simp only [linearShearEquiv, AlgEquiv.ofAlgHom_apply, mvAeval_X]

  have linearShearEquiv_totalDegree_le {K : Type} [Field K] {m : ℕ}
      (v' : Fin (m + 1) → K) (hv'0 : v' 0 ≠ 0) (f : MvPolynomial (Fin (m + 1)) K) :
      (linearShearEquiv v' hv'0 f).totalDegree ≤ f.totalDegree := by
    let Φ := linearShearEquiv v' hv'0
    change (Φ f).totalDegree ≤ f.totalDegree
    conv_lhs => rw [f.as_sum, map_sum]
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun t ht => ?_)
    have hmon : Φ (monomial t (coeff t f)) =
        C (coeff t f) *
          ∏ i : Fin (m + 1), (Φ (mvX i)) ^ (t i) := by
      rw [monomial_eq, map_mul, ← mvAlgebraMap_eq, commutes,
        mvAlgebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      congr 1
      exact Finset.prod_congr rfl fun i _ => map_pow Φ (mvX i) (t i)
    rw [hmon]
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_finsetProd _ _) ?_
    have hX : ∀ i : Fin (m + 1), (Φ (mvX i)).totalDegree ≤ 1 := by
      intro i
      change (linearShearEquiv v' hv'0 (mvX i)).totalDegree ≤ 1
      rw [linearShearEquiv_X]
      split_ifs
      · exact le_trans (totalDegree_mul _ _) (by simp)
      · exact le_trans (totalDegree_add _ _)
          (max_le (by simp) (le_trans (totalDegree_mul _ _) (by simp)))
    have hpow : ∀ i : Fin (m + 1), ((Φ (mvX i)) ^ t i).totalDegree ≤ t i := fun i =>
      le_trans (MvPolynomial.totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left (t i) (hX i))
    refine le_trans (sum_le_sum fun i _ => hpow i) ?_
    rw [← Finsupp.sum_fintype t (fun _ r => r) (fun _ => rfl)]
    exact MvPolynomial.le_totalDegree ht

  have eval0_coeff {K : Type} [Field K] {m : ℕ}
      (s₁ : MvPolynomial (Fin (m + 1)) K) (v : Fin (m + 1) → K)
      (e : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K))
      (heval0 : (mapAlgHom (mvAeval (0 : Fin m → K))).comp e.toAlgHom =
        mvAeval (fun i : Fin (m + 1) => C (v i) * pX))
      (d : ℕ) :
      eval 0 ((e s₁).coeff d) =
        eval v (MvPolynomial.homogeneousComponent d s₁) := by
    let eval0 : Polynomial (MvPolynomial (Fin m) K) →ₐ[K] Polynomial K :=
      mapAlgHom (mvAeval (0 : Fin m → K))
    have hcoeff_eq : eval 0 ((e s₁).coeff d) = ((eval0 (e s₁)).coeff d) := by
      change eval 0 ((e s₁).coeff d) =
        (map (mvAeval (0 : Fin m → K)).toRingHom (e s₁)).coeff d
      rw [coeff_map]
      change eval (0 : Fin m → K) ((e s₁).coeff d) =
        (mvAeval (0 : Fin m → K)) ((e s₁).coeff d)
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
      rfl
    rw [hcoeff_eq]
    have h1 : eval0 (e s₁) =
        mvAeval (fun i : Fin (m + 1) => C (v i) * pX) s₁ :=
      AlgHom.congr_fun heval0 s₁
    conv_lhs => rw [h1, s₁.as_sum, map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ t ∈ s₁.support,
        (mvAeval (fun i : Fin (m + 1) => C (v i) * pX)
          (monomial t (coeff t s₁))).coeff d =
        if t.degree = d then coeff t s₁ * ∏ i ∈ t.support, v i ^ t i else 0 := by
      intro t _
      rw [MvPolynomial.aeval_monomial, algebraMap_eq]
      have hprod : (t.prod fun i r => (C (v i) * pX) ^ r) =
          C (∏ i ∈ t.support, v i ^ t i) * pX ^ t.degree := by
        rw [Finsupp.prod]
        simp_rw [mul_pow, ← Polynomial.C_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases htd : d = t.degree
      · rw [if_pos htd, if_pos htd.symm]
      · rw [if_neg htd, if_neg (Ne.symm htd)]
    rw [sum_congr rfl hterm, ← Finset.sum_filter]
    rw [eval_eq', MvPolynomial.support_homogeneousComponent]
    refine sum_congr rfl fun t ht => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (mem_filter.mp ht).2]
    congr 1
    exact Finsupp.prod_fintype t (fun i r => v i ^ r) (fun _ => pow_zero _)

  let monicShearEquiv {K : Type} [Field K] {m : ℕ}
      (v : Fin (m + 1) → K) (j₀ : Fin (m + 1)) (hj₀ : v j₀ ≠ 0) :
      MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K) :=
    let σ : Perm (Fin (m + 1)) := swap j₀ 0
    have hv'0 : (v ∘ σ) 0 ≠ 0 := by simpa [σ] using hj₀
    (MvPolynomial.renameEquiv K σ).trans
      ((linearShearEquiv (v ∘ σ) hv'0).trans (finSuccEquiv K m))

  have monicShearEquiv_wdegLe {K : Type} [Field K] {m : ℕ}
      (v : Fin (m + 1) → K) (j₀ : Fin (m + 1)) (hj₀ : v j₀ ≠ 0)
      (f : MvPolynomial (Fin (m + 1)) K) :
      wdegLe f.totalDegree (monicShearEquiv v j₀ hj₀ f) := by
    dsimp only [monicShearEquiv]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    refine wdegLe_finSuccEquiv (le_trans (linearShearEquiv_totalDegree_le _ _ _) ?_)
    exact le_of_eq (MvPolynomial.totalDegree_renameEquiv (swap j₀ 0) f)

  have eval0_comp_monicShearEquiv {K : Type} [Field K] {m : ℕ}
      (v : Fin (m + 1) → K) (j₀ : Fin (m + 1)) (hj₀ : v j₀ ≠ 0) :
      (mapAlgHom (mvAeval (0 : Fin m → K))).comp
        (monicShearEquiv v j₀ hj₀).toAlgHom =
      mvAeval (fun i : Fin (m + 1) => C (v i) * pX) := by
    let σ : Perm (Fin (m + 1)) := swap j₀ 0
    let v' : Fin (m + 1) → K := v ∘ σ
    have hv'0 : v' 0 ≠ 0 := by simpa [v', σ] using hj₀
    have hfinC : ∀ c : K, finSuccEquiv K m (C c) =
        C (C c) := fun c => by
      rw [← mvAlgebraMap_eq, commutes, Polynomial.algebraMap_apply,
        mvAlgebraMap_eq]
    refine algHom_ext fun i => ?_
    rw [comp_apply, mvAeval_X]
    have heX : (monicShearEquiv v j₀ hj₀).toAlgHom (mvX i) =
        finSuccEquiv K m (linearShearEquiv v' hv'0 (mvX (σ i))) := by
      change finSuccEquiv K m
        (linearShearEquiv v' hv'0 (MvPolynomial.rename σ (mvX i))) = _
      rw [MvPolynomial.rename_X]
    rw [heX, linearShearEquiv_X]
    by_cases hσi : σ i = 0
    · rw [if_pos hσi, map_mul, hfinC, MvPolynomial.finSuccEquiv_X_zero]
      have hv'eq : v' 0 = v i := by
        change v (σ 0) = v i
        rw [← hσi]
        simp [σ]
      rw [hv'eq]
      change map (mvAeval (0 : Fin m → K)).toRingHom
        (C (C (v i)) * pX) = _
      rw [pMap_mul, map_C, map_X]
      simp
    · rw [if_neg hσi, map_add, map_mul, hfinC, MvPolynomial.finSuccEquiv_X_zero]
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hσi
      rw [hk, MvPolynomial.finSuccEquiv_X_succ]
      have hv'eq : v' (σ i) = v i := by simp [v', σ]
      rw [← hk, hv'eq]
      change map (mvAeval (0 : Fin m → K)).toRingHom
        (C (mvX k) + C (C (v i)) * pX) = _
      rw [Polynomial.map_add, pMap_mul, map_C, map_C,
        map_X]
      simp

  have exists_monic_finSuccEquiv {K : Type} [Field K] [Infinite K] {m : ℕ}
      (s₁ : MvPolynomial (Fin (m + 1)) K) (hd_pos : 1 ≤ s₁.totalDegree) :
      ∃ (e : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin m) K)) (u : Kˣ),
        (∀ f, wdegLe f.totalDegree (e f)) ∧
        (C (C (u : K)) * e s₁).Monic ∧
        (C (C (u : K)) * e s₁).natDegree = s₁.totalDegree := by
    let d := s₁.totalDegree
    let h := MvPolynomial.homogeneousComponent d s₁
    have hh_ne : h ≠ 0 := by
      have hsup : s₁.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hempty
        rw [hempty, totalDegree_zero] at hd_pos
        omega
      obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_mem_eq_sup s₁.support hsup
        (fun t : Fin (m + 1) →₀ ℕ => t.sum fun _ r => r)
      have ht_deg : t.degree = d := by
        rw [Finsupp.degree]
        exact ht_max.symm
      intro h0
      have hc := congrArg (coeff t) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos ht_deg, MvPolynomial.coeff_zero] at hc
      exact mem_support_iff.mp ht_mem hc
    obtain ⟨v, hv⟩ : ∃ v : Fin (m + 1) → K, eval v h ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hh_ne (MvPolynomial.funext fun x => by rw [hall x, map_zero])
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hv0 : v = 0 := funext hall
      rw [hv0] at hv
      have hval0 : eval (0 : Fin (m + 1) → K) h = 0 := by
        rw [eval_eq']
        refine sum_eq_zero fun t ht => ?_
        rw [MvPolynomial.support_homogeneousComponent] at ht
        have htd : t.degree = d := (mem_filter.mp ht).2
        have hpos : 0 < t.sum (fun _ r => r) := by
          change 0 < t.degree; omega
        obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), t j ≠ 0 := by
          by_contra h0; push Not at h0
          have : t = 0 := by ext i; exact h0 i
          rw [this] at hpos; simp at hpos
        have hprod : (∏ i : Fin (m + 1), (0 : Fin (m + 1) → K) i ^ t i) = 0 := by
          refine prod_eq_zero (mem_univ j) ?_
          simp [zero_pow hj]
        rw [hprod, mul_zero]
      exact hv hval0
    let e := monicShearEquiv v j₀ hj₀
    have he_wdeg : ∀ f, wdegLe f.totalDegree (e f) := monicShearEquiv_wdegLe v j₀ hj₀
    have hconst_d : (e s₁).coeff d = C (eval v h) := by
      have hdeg_le : ((e s₁).coeff d).totalDegree = 0 := by
        by_cases h0 : (e s₁).coeff d = 0
        · simp [h0]
        · have := he_wdeg s₁ d h0
          omega
      have hC : (e s₁).coeff d = C (eval 0 ((e s₁).coeff d)) := by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_le]
        simp
      rw [hC]
      apply congrArg C
      exact eval0_coeff s₁ v e (eval0_comp_monicShearEquiv v j₀ hj₀) d
    have hgt_zero : ∀ k > d, (e s₁).coeff k = 0 := by
      intro k hk
      by_contra hne
      have := he_wdeg s₁ k hne
      omega
    have hnatDeg : (e s₁).natDegree = d :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt_zero)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hconst_d]; exact C_ne_zero.mpr hv))
    let u : Kˣ := Units.mk0 (eval v h)⁻¹ (inv_ne_zero hv)
    have hu0 : (C (u : K) : MvPolynomial (Fin m) K) ≠ 0 :=
      C_ne_zero.mpr u.ne_zero
    have hdeg_u : (C (C (u : K)) * e s₁).natDegree = d := by
      rw [Polynomial.natDegree_C_mul hu0, hnatDeg]
    have hmonic_u : (C (C (u : K)) * e s₁).Monic := by
      rw [Polynomial.Monic, leadingCoeff, hdeg_u, coeff_C_mul, hconst_d,
        ← C_mul]
      simp [u, Units.val_mk0, inv_mul_cancel₀ hv]
    exact ⟨e, u, he_wdeg, hmonic_u, hdeg_u⟩

  have fiber_card_le {R : Type} [CommRing R]
      {P₀ : Polynomial R} (hP₀_monic : P₀.Monic)
      {I : Ideal (Polynomial R)} (hP₀_mem : P₀ ∈ I)
      {p : Ideal R} (hp_prime : p.IsPrime) :
      { P ∈ I.minimalPrimes | P.comap C = p }.Finite ∧
      { P ∈ I.minimalPrimes | P.comap C = p }.ncard ≤ P₀.natDegree := by
    have : p.IsPrime := hp_prime
    let L := FractionRing (R ⧸ p)
    let φp : R →+* L := (algebraMap (R ⧸ p) L).comp (mk p)
    let ψ₁ : Polynomial R →+* Polynomial (R ⧸ p) := mapRingHom (mk p)
    let M : Submonoid (Polynomial (R ⧸ p)) :=
      Submonoid.map C.toMonoidHom (nonZeroDivisors (R ⧸ p))
    let _ : Algebra (Polynomial (R ⧸ p)) (Polynomial L) := algebra (R ⧸ p) L
    have : IsLocalization M (Polynomial L) := isLocalization (nonZeroDivisors (R ⧸ p)) L
    let ψ : Polynomial R →+* Polynomial L := mapRingHom φp
    have hψ_comp : ψ = (algebraMap (Polynomial (R ⧸ p)) (Polynomial L)).comp ψ₁ := by
      ext b
      · simp [ψ, ψ₁, φp]
      · simp [ψ, ψ₁]
    let S_L : Set (Ideal (Polynomial L)) := { Q | Q.IsPrime ∧ P₀.map φp ∈ Q }
    have hP₀p_ne : P₀.map φp ≠ 0 := (hP₀_monic.map φp).ne_zero
    obtain ⟨hSL_fin, hSL_card⟩ :=
      poly_card_le (P₀.map φp).natDegree (P₀.map φp) hP₀p_ne le_rfl
    have hSL_le : S_L.ncard ≤ P₀.natDegree := by
      rwa [hP₀_monic.natDegree_map φp] at hSL_card
    let F : Set (Ideal (Polynomial R)) := { P ∈ I.minimalPrimes | P.comap C = p }
    have hmap_in : Set.MapsTo (map ψ) F S_L := by
      rintro P ⟨hPmin, hPcomap⟩
      have hPprime : P.IsPrime := hPmin.1.1
      have hψ₁_surj : Surjective ψ₁ :=
        map_surjective _ mk_surjective
      have hker₁ : RingHom.ker ψ₁ ≤ P := by
        rw [ker_mapRingHom, mk_ker, ← hPcomap]
        exact map_comap_le
      have hP₁_prime : (P.map ψ₁).IsPrime := Ideal.map_isPrime_of_surjective hψ₁_surj hker₁
      have hP₁_comap : (P.map ψ₁).comap ψ₁ = P := by
        rw [Ideal.comap_map_of_surjective _ hψ₁_surj]
        exact sup_eq_left.mpr hker₁
      have hdisj : Disjoint (M : Set (Polynomial (R ⧸ p))) (P.map ψ₁ : Set (Polynomial (R ⧸ p))) := by
        refine disjoint_left.mpr fun a ha haP₁ => ?_
        rcases ha with ⟨b, hb, rfl⟩
        obtain ⟨r, rfl⟩ := mk_surjective b
        have hrP : C r ∈ P := by
          rw [← hP₁_comap, mem_comap]
          simpa [ψ₁] using haP₁
        have hrp : r ∈ p := hPcomap ▸ hrP
        have hb0 : mk p r = 0 := eq_zero_mem.mpr hrp
        rw [hb0] at hb
        exact zero_notMem_nonZeroDivisors hb
      rw [hψ_comp, ← map_map]
      refine ⟨IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial L) (P.map ψ₁) hP₁_prime hdisj, ?_⟩
      rw [map_map, ← hψ_comp]
      exact mem_map_of_mem ψ (hPmin.1.2 hP₀_mem)
    have hmap_inj : Set.InjOn (map ψ) F := by
      rintro P₁ ⟨hP₁min, hP₁comap⟩ P₂ ⟨hP₂min, hP₂comap⟩ heq
      have hback : ∀ P ∈ F, (P.map ψ).comap ψ = P := by
        rintro P ⟨hPmin, hPcomap⟩
        have hPprime : P.IsPrime := hPmin.1.1
        have hψ₁_surj : Surjective ψ₁ :=
          map_surjective _ mk_surjective
        have hker₁ : RingHom.ker ψ₁ ≤ P := by
          rw [ker_mapRingHom, mk_ker, ← hPcomap]
          exact map_comap_le
        have hP₁_prime : (P.map ψ₁).IsPrime := Ideal.map_isPrime_of_surjective hψ₁_surj hker₁
        have hP₁_comap : (P.map ψ₁).comap ψ₁ = P := by
          rw [Ideal.comap_map_of_surjective _ hψ₁_surj]
          exact sup_eq_left.mpr hker₁
        have hdisj : Disjoint (M : Set (Polynomial (R ⧸ p))) (P.map ψ₁ : Set (Polynomial (R ⧸ p))) := by
          refine disjoint_left.mpr fun a ha haP₁ => ?_
          rcases ha with ⟨b, hb, rfl⟩
          obtain ⟨r, rfl⟩ := mk_surjective b
          have hrP : C r ∈ P := by
            rw [← hP₁_comap, mem_comap]
            simpa [ψ₁] using haP₁
          have hrp : r ∈ p := hPcomap ▸ hrP
          have hb0 : mk p r = 0 := eq_zero_mem.mpr hrp
          rw [hb0] at hb
          exact zero_notMem_nonZeroDivisors hb
        rw [hψ_comp, ← map_map]
        change (((P.map ψ₁).map (algebraMap (Polynomial (R ⧸ p)) (Polynomial L))).comap
          (algebraMap (Polynomial (R ⧸ p)) (Polynomial L))).comap ψ₁ = P
        have hu := IsLocalization.under_map_of_isPrime_disjoint M (Polynomial L) hP₁_prime hdisj
        rw [Ideal.under_def] at hu
        rw [hu, hP₁_comap]
      rw [← hback P₁ ⟨hP₁min, hP₁comap⟩, ← hback P₂ ⟨hP₂min, hP₂comap⟩, heq]
    have hF_fin : F.Finite := Set.Finite.of_finite_image (hSL_fin.subset hmap_in.image_subset) hmap_inj
    refine ⟨hF_fin, ?_⟩
    have h1 : F.ncard = (map ψ '' F).ncard := hmap_inj.ncard_image.symm
    rw [h1]
    exact le_trans (Set.ncard_le_ncard hmap_in.image_subset hSL_fin) hSL_le

  have le_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
      (e : R ≃+* S) (I : Ideal R) :
      I.minimalPrimes.ncard = (I.map e.toRingHom).minimalPrimes.ncard := by
    let f : Ideal R ≃ Ideal S :=
      { toFun := map e.toRingHom
        invFun := comap e.toRingHom
        left_inv := fun J => comap_map_of_bijective (I := J) e.toRingHom e.bijective
        right_inv := fun J => map_comap_of_surjective e.toRingHom e.surjective J }
    have himg : f '' I.minimalPrimes = (I.map e.toRingHom).minimalPrimes := by
      ext Q
      simp only [Set.mem_image]
      constructor
      · rintro ⟨P, hP, rfl⟩
        have : P.IsPrime := hP.1.1
        refine ⟨⟨Ideal.map_isPrime_of_equiv e, map_mono hP.1.2⟩, fun Q' hQ' hle => ?_⟩
        have : Q'.IsPrime := hQ'.1
        have hQ'c : Q'.comap e.toRingHom ∈ { q : Ideal R | q.IsPrime ∧ I ≤ q } :=
          ⟨comap_isPrime e.toRingHom Q',
            (comap_map_of_bijective (I := I) e.toRingHom e.bijective) ▸ comap_mono hQ'.2⟩
        have hsub : Q'.comap e.toRingHom ≤ P :=
          (comap_map_of_bijective (I := P) e.toRingHom e.bijective) ▸ comap_mono hle
        have hback := hP.2 hQ'c hsub
        exact (map_comap_of_surjective e.toRingHom e.surjective Q') ▸ map_mono hback
      · intro hQ
        have : Q.IsPrime := hQ.1.1
        refine ⟨Q.comap e.toRingHom, ?_, map_comap_of_surjective e.toRingHom e.surjective Q⟩
        refine ⟨⟨comap_isPrime e.toRingHom Q,
          (comap_map_of_bijective (I := I) e.toRingHom e.bijective) ▸ comap_mono hQ.1.2⟩,
          fun P' hP' hle => ?_⟩
        have : P'.IsPrime := hP'.1
        have hP'm : P'.map e.toRingHom ∈ { q : Ideal S | q.IsPrime ∧ I.map e.toRingHom ≤ q } :=
          ⟨Ideal.map_isPrime_of_equiv e, map_mono hP'.2⟩
        have hsub : P'.map e.toRingHom ≤ Q :=
          (map_comap_of_surjective e.toRingHom e.surjective Q) ▸ map_mono hle
        have hback := hQ.2 hP'm hsub
        exact (comap_map_of_bijective (I := P') e.toRingHom e.bijective) ▸ comap_mono hback
    rw [← himg, Set.ncard_image_of_injective _ f.injective]

  have minimalPrimes_ncard_le {K : Type} [Field K] [Infinite K] :
      ∀ (i : ℕ) (n N : ℕ), 1 ≤ N →
        ∀ rs : List (MvPolynomial (Fin n) K),
          rs.length = i →
          IsWeaklyRegular (MvPolynomial (Fin n) K) rs →
          (∀ s ∈ rs, s.totalDegree ≤ N) →
          (ofList rs).minimalPrimes.ncard ≤ N ^ (2 ^ i - 1)
    | 0, n, N, _, rs, hlen, _, _ => by
      rw [List.length_eq_zero_iff.mp hlen, ofList_nil]
      have hmin : (⊥ : Ideal (MvPolynomial (Fin n) K)).minimalPrimes = {⊥} := by
        ext P
        simp only [minimalPrimes, Set.mem_singleton_iff]
        constructor
        · intro hP
          exact le_antisymm (hP.2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le) bot_le
        · rintro rfl
          exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ => bot_le⟩
      rw [hmin]
      simp
    | i + 1, 0, N, _, rs, hlen, hreg, _ => by
      cases rs with
      | nil => simp at hlen
      | cons s₁ rs' =>
        rw [isWeaklyRegular_cons_iff] at hreg
        have hs₁0 : s₁ ≠ 0 := by
          intro h0
          have := hreg.1 (show s₁ * 1 = s₁ * 0 by simp [h0])
          exact one_ne_zero this
        have e := isEmptyRingEquiv K (Fin 0)
        have hunit : IsUnit s₁ := by
          have hne : e s₁ ≠ 0 := fun h0 => hs₁0 (e.injective (by simpa using h0))
          refine ⟨⟨s₁, e.symm (e s₁)⁻¹, ?_, ?_⟩, rfl⟩
          · apply e.injective; simp [hne]
          · apply e.injective; simp [hne]
        have htop : ofList (s₁ :: rs') = ⊤ :=
          eq_top_of_isUnit_mem _ (subset_span (mem_cons_self ..)) hunit
        have hemp : (ofList (s₁ :: rs')).minimalPrimes = ∅ := by
          rw [htop]
          ext P
          simp only [minimalPrimes, Set.mem_empty_iff_false, iff_false]
          intro hP
          exact hP.1.1.ne_top (top_le_iff.mp hP.1.2)
        rw [hemp]
        simp
    | i + 1, m + 1, N, hN, rs, hlen, hreg, hdeg => by
      cases rs with
      | nil => simp at hlen
      | cons s₁ rs' =>
        have hlen' : rs'.length = i := by simpa using hlen
        have hreg_cons := hreg
        rw [isWeaklyRegular_cons_iff] at hreg_cons
        have hs₁0 : s₁ ≠ 0 := by
          intro h0
          have := hreg_cons.1 (show s₁ * 1 = s₁ * 0 by simp [h0])
          exact one_ne_zero this
        by_cases hd0 : s₁.totalDegree = 0
        · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
          have hc0 : coeff 0 s₁ ≠ 0 := fun h0 => hs₁0 (by rw [hC, h0, map_zero])
          have hunit : IsUnit s₁ := by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map C
          have htop : ofList (s₁ :: rs') = ⊤ :=
            eq_top_of_isUnit_mem _ (subset_span (mem_cons_self ..)) hunit
          have hemp : (ofList (s₁ :: rs')).minimalPrimes = ∅ := by
            rw [htop]
            ext P
            simp only [minimalPrimes, Set.mem_empty_iff_false, iff_false]
            intro hP
            exact hP.1.1.ne_top (top_le_iff.mp hP.1.2)
          rw [hemp]
          simp
        · have hd_pos : 1 ≤ s₁.totalDegree := Nat.pos_of_ne_zero hd0
          have hd_le : s₁.totalDegree ≤ N := hdeg s₁ (mem_cons_self ..)
          obtain ⟨e, u, he_wdeg, hP₀_monic, hP₀_deg⟩ := exists_monic_finSuccEquiv s₁ hd_pos
          let B := MvPolynomial (Fin m) K
          let P₀ : Polynomial B := C (C (u : K)) * e s₁
          let rsB : List (Polynomial B) := rs'.map e
          have hP₀_wdeg : wdegLe P₀.natDegree P₀ := by
            rw [hP₀_deg]
            have h1 := wdegLe_C (a := C (u : K)) (r := 0) (D₁ := 0)
              (D₂ := s₁.totalDegree) (by simp) (he_wdeg s₁)
            simpa [P₀] using h1
          have hrsB_wdeg : ∀ f ∈ rsB, wdegLe N f := by
            intro f hf
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
            exact wdegLe_mono (he_wdeg s) (hdeg s (List.mem_cons_of_mem s₁ hs))
          have hwr_e : IsWeaklyRegular (Polynomial B) ((s₁ :: rs').map e) :=
            (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
              (List.forall₂_same.mpr fun r _ x => by simp [smul_eq_mul]))).mp hreg
          have hu : IsUnit (C (C (u : K)) : Polynomial B) :=
            (u.isUnit.map C).map C
          have hspan_P₀ : span {P₀} = span {e s₁} := by
            refine Ideal.span_singleton_eq_span_singleton.mpr ⟨hu.unit⁻¹, ?_⟩
            change P₀ * (↑hu.unit⁻¹ : Polynomial B) = e s₁
            have hmul : (↑hu.unit⁻¹ : Polynomial B) * C (C (u : K)) = 1 :=
              hu.unit.inv_val
            calc
              P₀ * (↑hu.unit⁻¹ : Polynomial B)
                = (↑hu.unit⁻¹ : Polynomial B) * C (C (u : K)) * e s₁ := by
                  dsimp [P₀]; ring
              _ = e s₁ := by rw [hmul, one_mul]
          have hwr_P₀ : IsWeaklyRegular (Polynomial B) (P₀ :: rsB) := by
            rw [List.map_cons, isWeaklyRegular_cons_iff] at hwr_e
            rw [isWeaklyRegular_cons_iff]
            refine ⟨?_, ?_⟩
            · intro a b hab
              apply hwr_e.1
              have hab' : C (C (u : K)) * (e s₁ * a) =
                  C (C (u : K)) * (e s₁ * b) := by
                simpa [P₀, smul_eq_mul, mul_assoc] using hab
              exact hu.mul_left_cancel hab'
            · have hsmul_eq : (P₀ • (⊤ : Submodule (Polynomial B) (Polynomial B))) =
                  (e s₁ • (⊤ : Submodule (Polynomial B) (Polynomial B))) := by
                rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
                  hspan_P₀]
              exact ((quotEquivOfEq _ _ hsmul_eq).isWeaklyRegular_congr rsB).mpr hwr_e.2
          have hI_eq : ofList (P₀ :: rsB) = (ofList (s₁ :: rs')).map e.toRingHom := by
            rw [map_ofList, List.map_cons, ofList_cons, ofList_cons, hspan_P₀]
            rfl
          let I : Ideal (Polynomial B) := ofList (P₀ :: rsB)
          have hmin_eq : (ofList (s₁ :: rs')).minimalPrimes.ncard = I.minimalPrimes.ncard := by
            rw [le_of_ringEquiv e.toRingEquiv, ← hI_eq]
          rw [hmin_eq]
          have hbuild : ∀ k ≤ i, ∃ gs : List B,
              gs.length = k ∧
              IsWeaklyRegular B gs ∧
              (∀ g ∈ gs, C g ∈ I ∧ g.totalDegree ≤ N ^ 2) := by
            intro k
            induction k with
            | zero =>
              intro _
              exact ⟨[], rfl, IsWeaklyRegular.nil _ _, by simp⟩
            | succ k ihk =>
              intro hki
              obtain ⟨gs, hgs_len, hgs_reg, hgs_prop⟩ := ihk (Nat.le_of_succ_le hki)
              let Ass := associatedPrimes B (B ⧸ ofList gs)
              have hAss_fin : Ass.Finite := associatedPrimes.finite B (B ⧸ ofList gs)
              let linComb : (Fin i → K) → Polynomial B := fun lam =>
                ∑ j : Fin i, C (C (lam j)) * rsB[j.1]'(by simp [rsB, hlen'])
              have hlin_mem : ∀ lam : Fin i → K, linComb lam ∈ I := fun lam => by
                refine Ideal.sum_mem I fun j _ => Ideal.mul_mem_left I _ ?_
                exact subset_span (List.mem_cons_of_mem P₀ (List.getElem_mem _))
              have hlin_wdeg : ∀ lam : Fin i → K, wdegLe N (linComb lam) := by
                intro lam
                have hsum : ∀ (S : Finset (Fin i)),
                    wdegLe N (∑ j ∈ S, C (C (lam j)) *
                      rsB[j.1]'(by simp [rsB, hlen'])) := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simpa using wdegLe_zero
                  | @insert j S hjS ihS =>
                    rw [Finset.sum_insert hjS]
                    refine wdegLe_add ?_ ihS
                    have h1 := wdegLe_C (a := C (lam j))
                      (p := rsB[j.1]'(by simp [rsB, hlen'])) (r := 0) (D₁ := 0) (D₂ := N)
                      (by simp) (hrsB_wdeg _ (List.getElem_mem (by simp [rsB, hlen'])))
                    simpa using h1
                exact hsum univ
              have hbad_q : ∀ q ∈ Ass, ∃ Wset : Finset (Submodule K (Fin i → K)),
                  (∀ W ∈ Wset, W ≠ ⊤) ∧
                  ∀ lam : Fin i → K, (mulMat hP₀_monic (linComb lam)).det ∈ q →
                    ∃ W ∈ Wset, lam ∈ W := by
                intro q hq
                have hq_prime : q.IsPrime := hq.isPrime
                have hq_ht : q.height = k := by
                  have := (height_eq m hgs_reg hq).1
                  rwa [hgs_len] at this
                let L := FractionRing (B ⧸ q)
                let φq : B →+* L := (algebraMap (B ⧸ q) L).comp (mk q)
                have hker_φq : RingHom.ker φq = q := by
                  ext b
                  simp only [RingHom.mem_ker, φq, RingHom.comp_apply]
                  rw [map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q) L),
                    eq_zero_mem]
                have hP₀q_ne : P₀.map φq ≠ 0 := (hP₀_monic.map φq).ne_zero
                let SQ : Set (Ideal (Polynomial L)) := { Q | Q.IsPrime ∧ P₀.map φq ∈ Q }
                have hSQ_fin : SQ.Finite :=
                  (poly_card_le (P₀.map φq).natDegree (P₀.map φq)
                    hP₀q_ne le_rfl).1
                let subOfQ : Ideal (Polynomial L) → Submodule K (Fin i → K) := fun Q =>
                  { carrier := { lam | (linComb lam).map φq ∈ Q }
                    zero_mem' := by simp [linComb]
                    add_mem' := fun {a b} ha hb => by
                      have hadd : linComb (a + b) = linComb a + linComb b := by
                        simp only [linComb, Pi.add_apply, map_add, add_mul, sum_add_distrib]
                      change (linComb (a + b)).map φq ∈ Q
                      rw [hadd, Polynomial.map_add]
                      exact Q.add_mem ha hb
                    smul_mem' := fun c {a} ha => by
                      have hsmul : linComb (c • a) = C (C c) * linComb a := by
                        simp only [linComb, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum,
                          mul_assoc]
                      change (linComb (c • a)).map φq ∈ Q
                      rw [hsmul, pMap_mul]
                      exact Q.mul_mem_left _ ha }
                classical
                refine ⟨hSQ_fin.toFinset.image subOfQ, ?_, ?_⟩
                · intro W hW
                  obtain ⟨Q, hQmem, rfl⟩ := mem_image.mp hW
                  have ⟨hQprime, hP₀Q⟩ : Q.IsPrime ∧ P₀.map φq ∈ Q := hSQ_fin.mem_toFinset.mp hQmem
                  intro htop
                  let Q_B : Ideal (Polynomial B) := Q.comap (mapRingHom φq)
                  have hQB_prime : Q_B.IsPrime := comap_isPrime _ Q
                  have hI_le : I ≤ Q_B := by
                    dsimp [I]
                    rw [ofList_cons, sup_le_iff, Ideal.span_singleton_le_iff_mem]
                    refine ⟨hP₀Q, ?_⟩
                    rw [span_le]
                    intro f hf
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
                    have hj_lt : j < i := by simpa [rsB, hlen'] using hj
                    let ej : Fin i → K := Pi.single ⟨j, hj_lt⟩ (1 : K)
                    have hej_mem : ej ∈ subOfQ Q := by rw [htop]; trivial
                    have hlin_ej : linComb ej = rsB[j] := by
                      dsimp [linComb, ej]
                      rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
                      · simp
                      · intro j' _ hj'ne
                        simp [Pi.single_eq_of_ne hj'ne]
                      · intro hmem; exact absurd (mem_univ _) hmem
                    simpa [subOfQ, Q_B, hlin_ej] using hej_mem
                  have hQB_comap : Q_B.comap C = q := by
                    ext b
                    simp only [Q_B, mem_comap, Polynomial.coe_mapRingHom, map_C]
                    have hmemq : b ∈ q ↔ φq b = 0 :=
                      (SetLike.ext_iff.mp hker_φq b).symm.trans RingHom.mem_ker
                    rw [hmemq]
                    constructor
                    · intro hbQ
                      by_contra hne
                      have hu : IsUnit (C (φq b)) := (isUnit_iff_ne_zero.mpr hne).map C
                      exact hQprime.ne_top (eq_top_of_isUnit_mem Q hbQ hu)
                    · intro hb0; rw [hb0, map_zero]; exact Q.zero_mem
                  have hge : ((i + 1 : ℕ) : ℕ∞) ≤ Q_B.height := by
                    have := length_le hwr_P₀ hI_le
                    simpa [rsB, hlen'] using this
                  have hle_Q : Q_B.height ≤ q.height + 1 := by
                    rw [← hQB_comap]
                    exact C_add_one Q_B
                  rw [hq_ht] at hle_Q
                  have hcomb : ((i + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
                    simpa [Nat.cast_add] using le_trans hge hle_Q
                  have hnat := Nat.cast_le.mp hcomb
                  omega
                · intro lam hdet
                  have h0 : φq (mulMat hP₀_monic (linComb lam)).det = 0 := by
                    rwa [← RingHom.mem_ker, hker_φq]
                  obtain ⟨Q, hQprime, hP₀Q, hfQ⟩ := (map_det_mulMat φq hP₀_monic _).mp h0
                  refine ⟨subOfQ Q, mem_image.mpr ⟨Q, hSQ_fin.mem_toFinset.mpr ⟨hQprime, hP₀Q⟩, rfl⟩,
                    hfQ⟩
              classical
              choose Wset hWprop hWcov using hbad_q
              let allW : Finset (Submodule K (Fin i → K)) :=
                hAss_fin.toFinset.biUnion fun q =>
                  if hq : q ∈ Ass then Wset q hq else ∅
              have hallW_prop : ∀ W ∈ allW, W ≠ ⊤ := by
                intro W hW
                obtain ⟨q, hqmem, hWq⟩ := mem_biUnion.mp hW
                have hq : q ∈ Ass := hAss_fin.mem_toFinset.mp hqmem
                rw [dif_pos hq] at hWq
                exact hWprop q hq W hWq
              obtain ⟨lam, hlam⟩ := exists_notMem allW hallW_prop
              let g : B := (mulMat hP₀_monic (linComb lam)).det
              have hg_reg : IsSMulRegular (B ⧸ (ofList gs • (⊤ : Submodule B B))) g := by
                have heq_smul : (ofList gs • (⊤ : Submodule B B)) = ofList gs := by
                  rw [smul_eq_mul, mul_top]
                rw [(quotEquivOfEq _ _ heq_smul).isSMulRegular_congr g]
                by_contra hnot
                have hmem : g ∈ ({r : B | IsSMulRegular (B ⧸ ofList gs) r}ᶜ : Set B) := hnot
                rw [← biUnion_associatedPrimes_eq_compl_regular B (B ⧸ ofList gs)] at hmem
                simp only [Set.mem_iUnion] at hmem
                obtain ⟨q, hq, hgq⟩ := hmem
                obtain ⟨W, hW, hlamW⟩ := hWcov q hq lam hgq
                have hWall : W ∈ allW :=
                  mem_biUnion.mpr ⟨q, hAss_fin.mem_toFinset.mpr hq, by rw [dif_pos hq]; exact hW⟩
                exact hlam W hWall hlamW
              have hgs'_reg : IsWeaklyRegular B (gs ++ [g]) := by
                rw [isWeaklyRegular_append_iff,
                  isWeaklyRegular_singleton_iff]
                exact ⟨hgs_reg, hg_reg⟩
              have hg_I : C g ∈ I := by
                have hspan_le : span ({P₀, linComb lam} : Set (Polynomial B)) ≤ I := by
                  rw [span_le]
                  rintro x (rfl | rfl)
                  · exact subset_span (mem_cons_self ..)
                  · exact hlin_mem lam
                exact hspan_le (C_det hP₀_monic (linComb lam))
              have hg_deg : g.totalDegree ≤ N ^ 2 := by
                calc
                  g.totalDegree ≤ P₀.natDegree * N :=
                    det_mulMat_le hP₀_monic hP₀_wdeg (hlin_wdeg lam)
                  _ ≤ N * N := Nat.mul_le_mul_right N (hP₀_deg ▸ hd_le)
                  _ = N ^ 2 := (sq N).symm
              refine ⟨gs ++ [g], by simp [hgs_len], hgs'_reg, fun x hx => ?_⟩
              rcases List.mem_append.mp hx with h | h
              · exact hgs_prop x h
              · rw [List.mem_singleton.mp h]
                exact ⟨hg_I, hg_deg⟩
          obtain ⟨gs, hgs_len, hgs_reg, hgs_prop⟩ := hbuild i le_rfl
          have hN2 : 1 ≤ N ^ 2 := by nlinarith
          have hgs_min : (ofList gs).minimalPrimes.ncard ≤ (N ^ 2) ^ (2 ^ i - 1) :=
            minimalPrimes_ncard_le i m (N ^ 2) hN2 gs hgs_len hgs_reg fun g hg => (hgs_prop g hg).2
          have hmaps : ∀ P ∈ I.minimalPrimes, P.comap C ∈ (ofList gs).minimalPrimes := by
            intro P hP
            have hPprime : P.IsPrime := hP.1.1
            have hP_ass : P ∈ associatedPrimes (Polynomial B) (Polynomial B ⧸ I) := by
              have hsub := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
                (R := Polynomial B) (M := Polynomial B ⧸ I)
              have hann : annihilator (Polynomial B) (Polynomial B ⧸ I) = I := by
                ext x
                rw [Module.mem_annihilator]
                constructor
                · intro hx
                  have h1 : mk I (x * 1) = 0 := hx (mk I 1)
                  rwa [mul_one, eq_zero_mem] at h1
                · intro hx y
                  obtain ⟨z, rfl⟩ := mk_surjective y
                  change mk I (x * z) = 0
                  rw [eq_zero_mem]
                  exact I.mul_mem_right z hx
              rw [hann] at hsub
              exact hsub hP
            have hP_ht : P.height = (i + 1 : ℕ) := by
              let P_A : Ideal (MvPolynomial (Fin (m + 1)) K) := P.comap e.toRingHom
              have hPA_ass : P_A ∈ associatedPrimes (MvPolynomial (Fin (m + 1)) K)
                  (MvPolynomial (Fin (m + 1)) K ⧸ ofList (s₁ :: rs')) := by
                rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP_ass ⊢
                obtain ⟨_, x, hx⟩ := hP_ass
                obtain ⟨a, rfl⟩ := mk_surjective x
                refine ⟨comap_isPrime e.toRingHom P,
                  mk (ofList (s₁ :: rs')) (e.symm a), ?_⟩
                ext r
                rw [mem_colon_singleton, mem_bot, mem_comap, hx,
                  mem_colon_singleton, mem_bot]
                change mk I (e r * a) = 0 ↔
                  mk (ofList (s₁ :: rs')) (r * e.symm a) = 0
                rw [eq_zero_mem, eq_zero_mem]
                dsimp only [I]
                rw [hI_eq]
                have heq : e (r * e.symm a) = e r * a := by simp
                rw [← heq]
                constructor
                · intro hmem
                  have := comap_map_of_bijective (I := ofList (s₁ :: rs'))
                    e.toRingHom e.bijective
                  rw [← this]
                  exact hmem
                · intro hmem
                  exact mem_map_of_mem e.toRingHom hmem
              have hPA_ht := (height_eq (m + 1) hreg hPA_ass).1
              have hmapP : P_A.map e.toRingEquiv = P :=
                map_comap_of_surjective e.toRingHom e.surjective P
              rw [← hmapP, e.toRingEquiv.height_map P_A, hPA_ht]
              simp [hlen']
            let p := P.comap C
            have hp_prime : p.IsPrime := comap_isPrime C P
            have hgs_le_p : ofList gs ≤ p := by
              rw [span_le]
              intro g hg
              exact hP.1.2 (hgs_prop g hg).1
            have hp_ge : (i : ℕ∞) ≤ p.height := by
              have := length_le hgs_reg hgs_le_p
              rwa [hgs_len] at this
            have hpmap_lt : p.map C < P := by
              refine lt_of_le_of_ne map_comap_le ?_
              intro heq
              have hP₀_in : P₀ ∈ p.map C := heq ▸ hP.1.2 (subset_span (mem_cons_self ..))
              have h1_in : (1 : B) ∈ p := by
                have := (Ideal.mem_map_C_iff.mp hP₀_in) P₀.natDegree
                rwa [← leadingCoeff, hP₀_monic.leadingCoeff] at this
              exact hp_prime.ne_top (eq_top_of_isUnit_mem p h1_in isUnit_one)
            have hp_prime_map : (p.map C).IsPrime := by
              rw [← isDomain_iff_prime]
              exact (Ideal.polynomialQuotientEquivQuotientPolynomial p).symm.toMulEquiv.isDomain
                (Polynomial (B ⧸ p))
            have hstep := height_add_isPrime hpmap_lt
            rw [C_of_isPrime p, hP_ht] at hstep
            have hp_le : p.height ≤ i := by
              have h1 : p.height + 1 ≤ (i : ℕ∞) + 1 := by simpa [Nat.cast_add] using hstep
              exact WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤) |>.mp h1
            have hp_eq : p.height = i := le_antisymm hp_le hp_ge
            refine ⟨⟨hp_prime, hgs_le_p⟩, fun q hq hqp => ?_⟩
            have : q.IsPrime := hq.1
            have hq_ge : (i : ℕ∞) ≤ q.height := by
              have := length_le hgs_reg hq.2
              rwa [hgs_len] at this
            by_contra hne
            have hlt : q < p := lt_of_le_of_ne hqp (fun h => hne h.symm.le)
            have hst := height_add_isPrime hlt
            rw [hp_eq] at hst
            have hcomb : (i : ℕ∞) + 1 ≤ (i : ℕ∞) := le_trans (add_le_add_left hq_ge 1) hst
            exact lt_irrefl _ ((ENat.add_one_le_iff (ENat.natCast_ne_top i)).mp hcomb)
          have hfiber : ∀ p ∈ (ofList gs).minimalPrimes,
              { P ∈ I.minimalPrimes | P.comap C = p }.Finite ∧
              { P ∈ I.minimalPrimes | P.comap C = p }.ncard ≤ N := by
            intro p hp
            have hP₀_mem : P₀ ∈ I := subset_span (mem_cons_self ..)
            obtain ⟨hfin, hcard⟩ := fiber_card_le hP₀_monic hP₀_mem hp.1.1
            exact ⟨hfin, le_trans hcard (by rw [hP₀_deg]; exact hd_le)⟩
          have hgs_fin : (ofList gs).minimalPrimes.Finite :=
            Ideal.finite_minimalPrimes_of_isNoetherianRing B (ofList gs)
          have hI_sub : I.minimalPrimes ⊆
              ⋃ p ∈ (ofList gs).minimalPrimes, { P ∈ I.minimalPrimes | P.comap C = p } := by
            intro P hP
            exact Set.mem_biUnion (hmaps P hP) ⟨hP, rfl⟩
          classical
          have hI_fin : I.minimalPrimes.Finite :=
            (hgs_fin.biUnion fun p hp => (hfiber p hp).1).subset hI_sub
          have hcard_le : I.minimalPrimes.ncard ≤ (ofList gs).minimalPrimes.ncard * N := by
            calc
              I.minimalPrimes.ncard
                ≤ (⋃ p ∈ (ofList gs).minimalPrimes,
                    { P ∈ I.minimalPrimes | P.comap C = p }).ncard :=
                  Set.ncard_le_ncard hI_sub (hgs_fin.biUnion fun p hp => (hfiber p hp).1)
              _ = (hgs_fin.toFinset.biUnion fun p =>
                    if hp : p ∈ (ofList gs).minimalPrimes then (hfiber p hp).1.toFinset else ∅).card := by
                  rw [← ncard_coe_finset]
                  congr 1
                  ext P
                  simp only [Finset.coe_biUnion, Set.mem_iUnion, Set.Finite.mem_toFinset, Finset.mem_coe]
                  constructor
                  · rintro ⟨p, hp, hP⟩
                    refine ⟨p, hp, ?_⟩
                    rw [dif_pos hp, Set.Finite.mem_toFinset]
                    exact hP
                  · rintro ⟨p, hp, hP⟩
                    rw [dif_pos hp, Set.Finite.mem_toFinset] at hP
                    exact ⟨p, hp, hP⟩
              _ ≤ ∑ p ∈ hgs_fin.toFinset,
                    (if hp : p ∈ (ofList gs).minimalPrimes then (hfiber p hp).1.toFinset else ∅).card :=
                  card_biUnion_le
              _ ≤ ∑ _p ∈ hgs_fin.toFinset, N := by
                  refine sum_le_sum fun p hp => ?_
                  have hp' : p ∈ (ofList gs).minimalPrimes := hgs_fin.mem_toFinset.mp hp
                  rw [dif_pos hp', ← ncard_coe_finset, (hfiber p hp').1.coe_toFinset]
                  exact (hfiber p hp').2
              _ = hgs_fin.toFinset.card * N := by simp
              _ = (ofList gs).minimalPrimes.ncard * N := by
                  rw [← ncard_coe_finset, hgs_fin.coe_toFinset]
          have hexp : 2 * (2 ^ i - 1) + 1 = 2 ^ (i + 1) - 1 := by
            have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
            rw [pow_succ']
            omega
          calc
            I.minimalPrimes.ncard
              ≤ (ofList gs).minimalPrimes.ncard * N := hcard_le
            _ ≤ (N ^ 2) ^ (2 ^ i - 1) * N := Nat.mul_le_mul_right N hgs_min
            _ = N ^ (2 * (2 ^ i - 1) + 1) := by rw [← pow_mul, pow_succ]
            _ = N ^ (2 ^ (i + 1) - 1) := by rw [hexp]

  have ncard_le_poly {k : Type} [Field k] (n N : ℕ) (hN : 1 ≤ N)
      (rs : List (MvPolynomial (Fin n) k))
      (hreg : IsWeaklyRegular (MvPolynomial (Fin n) k) rs)
      (hdeg : ∀ s ∈ rs, s.totalDegree ≤ N) :
      (associatedPrimes (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸ ofList rs)).ncard ≤ N ^ (2 ^ rs.length - 1) := by
    let K := RatFunc k
    have : Infinite K := ratFunc_infin k
    let ι : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) K := map (algebraMap k K)
    let _ : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) := ι.toAlgebra
    have hflat : Flat (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
      mvPoly_map_flat n
    have hregK : IsWeaklyRegular (MvPolynomial (Fin n) K) (rs.map ι) :=
      hreg.of_flat
    have hdegK : ∀ s ∈ rs.map ι, s.totalDegree ≤ N := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      refine le_trans ?_ (hdeg t ht)
      rw [totalDegree, totalDegree]
      exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap k K) t)
    have hsub : associatedPrimes (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K ⧸ ofList (rs.map ι)) ⊆
        (ofList (rs.map ι)).minimalPrimes := fun P hP =>
      (height_eq n hregK hP).2
    have hmin_fin : (ofList (rs.map ι)).minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) K) _
    calc
      (associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ ofList rs)).ncard
        ≤ (associatedPrimes (MvPolynomial (Fin n) K)
            (MvPolynomial (Fin n) K ⧸ ofList (rs.map ι))).ncard :=
          ncard_le_baseChange (K := K) n rs
      _ ≤ (ofList (rs.map ι)).minimalPrimes.ncard := Set.ncard_le_ncard hsub hmin_fin
      _ ≤ N ^ (2 ^ (rs.map ι).length - 1) :=
          minimalPrimes_ncard_le (rs.map ι).length n N hN (rs.map ι) rfl hregK hdegK
      _ = N ^ (2 ^ rs.length - 1) := by rw [length_map]

  have not_isRegSeq (k : Type) [Field k] [Fintype k] (n N : ℕ) (hN : 1 ≤ N) :
      card k ^ N *
        (univ.filter fun c : Fin n → Mon n N → k => ¬ IsRegSeq k n N c).card ≤
        (∑ i : Fin n, N ^ (2 ^ (i : ℕ) - 1)) * card (Fin n → Mon n N → k) := by
    let A := MvPolynomial (Fin n) k
    let Ω := Mon n N → k
    let pref : (i : Fin n) → (Fin n → Ω) → List A := fun i c =>
      ofFn fun j : Fin i.1 => poly k n N (c ⟨j.1, lt_trans j.2 i.2⟩)
    let Bad : Fin n → Finset (Fin n → Ω) := fun i =>
      univ.filter fun c : Fin n → Ω =>
        IsWeaklyRegular A (pref i c) ∧
          ¬ IsSMulRegular (A ⧸ ofList (pref i c)) (poly k n N (c i))
    have hcover : (univ.filter fun c : Fin n → Ω => ¬ IsRegSeq k n N c) ⊆
        univ.biUnion Bad := by
      intro c hc
      rw [mem_filter] at hc
      have hnot_wr : ¬ IsWeaklyRegular A (ofFn fun i => poly k n N (c i)) :=
        fun hwr => hc.2 (isRegSeq k n N c hwr)
      rw [isWeaklyRegular_iff] at hnot_wr
      push Not at hnot_wr
      have hex : ∃ m : ℕ, ∃ hm : m < n,
          ¬ IsSMulRegular
            (A ⧸ (ofList ((ofFn fun i => poly k n N (c i)).take m) • (⊤ : Submodule A A)))
            ((ofFn fun i => poly k n N (c i))[m]'(by simp [hm])) := by
        obtain ⟨m, hm, hnot⟩ := hnot_wr
        have hmn : m < n := by simpa using hm
        exact ⟨m, hmn, hnot⟩
      let m := find hex
      obtain ⟨hm, hnotm⟩ := Nat.find_spec hex
      have htake : ∀ r (hr : r ≤ n),
          (ofFn fun i : Fin n => poly k n N (c i)).take r =
            ofFn fun j : Fin r => poly k n N (c ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
        intro r hr
        refine List.ext_getElem (by simp [hr]) fun idx h1 h2 => ?_
        simp
      have hpref_wr : IsWeaklyRegular A (pref ⟨m, hm⟩ c) := by
        rw [isWeaklyRegular_iff]
        intro j hj
        have hjm : j < m := by simpa [pref] using hj
        have hnot_ex := Nat.find_min hex hjm
        push Not at hnot_ex
        have hj_reg := hnot_ex (lt_trans hjm hm)
        have htake_eq : (pref ⟨m, hm⟩ c).take j =
            (ofFn fun i : Fin n => poly k n N (c i)).take j := by
          rw [htake j (le_of_lt (lt_trans hjm hm))]
          refine List.ext_getElem (by simp [pref, le_of_lt hjm]) fun idx h1 h2 => ?_
          simp [pref]
        have hget_eq : (pref ⟨m, hm⟩ c)[j]'hj =
            (ofFn fun i : Fin n => poly k n N (c i))[j]'(by simp [lt_trans hjm hm]) := by
          simp [pref]
        rw [htake_eq, hget_eq]
        exact hj_reg
      have hnot_m' : ¬ IsSMulRegular (A ⧸ ofList (pref ⟨m, hm⟩ c)) (poly k n N (c ⟨m, hm⟩)) := by
        have hsmul_eq : (ofList ((ofFn fun i => poly k n N (c i)).take m) •
            (⊤ : Submodule A A)) = ofList (pref ⟨m, hm⟩ c) := by
          rw [smul_eq_mul, mul_top, htake m (le_of_lt hm)]
        have hget_m : (ofFn fun i => poly k n N (c i))[m]'(by simp; exact hm) =
            poly k n N (c ⟨m, hm⟩) := by simp
        rw [hget_m] at hnotm
        intro hreg_m
        exact hnotm ((quotEquivOfEq _ _ hsmul_eq).isSMulRegular_congr _ |>.mpr hreg_m)
      exact mem_biUnion.mpr ⟨⟨m, hm⟩, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, hpref_wr, hnot_m'⟩⟩
    have hbad_bound : ∀ i : Fin n,
        card k ^ N * (Bad i).card ≤ N ^ (2 ^ (i : ℕ) - 1) * card (Fin n → Ω) := by
      intro i
      let Rest := { j : Fin n // j ≠ i } → Ω
      let e : (Fin n → Ω) ≃ Ω × Rest :=
        { toFun := fun c => (c i, fun j => c j.1)
          invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          left_inv := fun c => by funext j; by_cases h : j = i <;> simp [h]
          right_inv := fun p => by
            refine Prod.ext (by simp) ?_
            funext j
            simp [j.2] }
      let prefRest : Rest → List A := fun r =>
        ofFn fun j : Fin i.1 => poly k n N (r ⟨⟨j.1, lt_trans j.2 i.2⟩, fun h => by
          have := congrArg Fin.val h; exact Nat.ne_of_lt j.2 this⟩)
      have hpref_eq : ∀ p : Ω × Rest, pref i (e.symm p) = prefRest p.2 := by
        intro p
        dsimp [pref, prefRest, e]
        congr 1; funext j
        have hne : (⟨j.1, lt_trans j.2 i.2⟩ : Fin n) ≠ i := fun h =>
          Nat.ne_of_lt j.2 (congrArg Fin.val h)
        simp [hne]
      have hcard_eq : (Bad i).card =
          ∑ r : Rest, (univ.filter fun x : Ω =>
            IsWeaklyRegular A (prefRest r) ∧
            ¬ IsSMulRegular (A ⧸ ofList (prefRest r)) (poly k n N x)).card := by
        have h1 : (Bad i).card =
            (univ.filter fun p : Ω × Rest =>
              IsWeaklyRegular A (prefRest p.2) ∧
              ¬ IsSMulRegular (A ⧸ ofList (prefRest p.2)) (poly k n N p.1)).card := by
          refine Finset.card_bij (fun c _ => e c) (fun c hc => ?_) (fun c₁ _ c₂ _ h => e.injective h)
            (fun p hp => ?_)
          · rw [mem_filter] at hc ⊢
            refine ⟨mem_univ _, ?_⟩
            have hpeq : prefRest (e c).2 = pref i c := by
              rw [← hpref_eq (e c), e.symm_apply_apply]
            simpa [hpeq, e] using hc.2
          · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            rw [mem_filter] at hp ⊢
            refine ⟨mem_univ _, ?_⟩
            rw [hpref_eq p]
            simpa [e] using hp.2
        rw [h1, card_filter, Fintype.sum_prod_type_right]
        refine sum_congr rfl fun r _ => ?_
        rw [card_filter]
      rw [hcard_eq, mul_sum]
      have hfiber_le : ∀ r : Rest,
          card k ^ N * (univ.filter fun x : Ω =>
            IsWeaklyRegular A (prefRest r) ∧
            ¬ IsSMulRegular (A ⧸ ofList (prefRest r)) (poly k n N x)).card ≤
          N ^ (2 ^ (i : ℕ) - 1) * card Ω := by
        intro r
        by_cases hwr : IsWeaklyRegular A (prefRest r)
        · let rs := prefRest r
          let Ass := associatedPrimes A (A ⧸ ofList rs)
          have hAss_fin : Ass.Finite := associatedPrimes.finite A (A ⧸ ofList rs)
          have hsub : (univ.filter fun x : Ω =>
              IsWeaklyRegular A rs ∧
              ¬ IsSMulRegular (A ⧸ ofList rs) (poly k n N x)) ⊆
              hAss_fin.toFinset.biUnion fun p =>
                univ.filter fun x : Ω => poly k n N x ∈ p := by
            intro x hx
            rw [mem_filter] at hx
            have hmem : poly k n N x ∈
                ({ f : A | IsSMulRegular (A ⧸ ofList rs) f }ᶜ : Set A) := hx.2.2
            rw [← biUnion_associatedPrimes_eq_compl_regular A (A ⧸ ofList rs)] at hmem
            simp only [Set.mem_iUnion] at hmem
            obtain ⟨p, hp, hxp⟩ := hmem
            exact mem_biUnion.mpr ⟨p, hAss_fin.mem_toFinset.mpr hp,
              mem_filter.mpr ⟨mem_univ _, hxp⟩⟩
          have hcard1 : (univ.filter fun x : Ω =>
              IsWeaklyRegular A rs ∧
              ¬ IsSMulRegular (A ⧸ ofList rs) (poly k n N x)).card ≤
              ∑ p ∈ hAss_fin.toFinset, (univ.filter fun x : Ω => poly k n N x ∈ p).card :=
            le_trans (card_le_card hsub) card_biUnion_le
          have hAss_card : Ass.ncard ≤ N ^ (2 ^ (i : ℕ) - 1) := by
            have hdeg_rs : ∀ s ∈ rs, s.totalDegree ≤ N := by
              intro s hs
              rw [List.mem_ofFn] at hs
              obtain ⟨j, rfl⟩ := hs
              exact poly_totalDegree_le k n N _
            have h1 := ncard_le_poly n N hN rs hwr hdeg_rs
            simpa [rs, prefRest] using h1
          calc
            card k ^ N * (univ.filter fun x : Ω =>
                IsWeaklyRegular A rs ∧
                ¬ IsSMulRegular (A ⧸ ofList rs) (poly k n N x)).card
              ≤ card k ^ N *
                  ∑ p ∈ hAss_fin.toFinset, (univ.filter fun x : Ω => poly k n N x ∈ p).card :=
                Nat.mul_le_mul_left _ hcard1
            _ = ∑ p ∈ hAss_fin.toFinset,
                  card k ^ N * (univ.filter fun x : Ω => poly k n N x ∈ p).card :=
                mul_sum _ _ _
            _ ≤ ∑ _p ∈ hAss_fin.toFinset, card Ω := by
                refine sum_le_sum fun p hp => ?_
                have hp' : p ∈ Ass := hAss_fin.mem_toFinset.mp hp
                have hp_prime : p.IsPrime := hp'.isPrime
                have hnm : ¬ p.IsMaximal := by
                  intro hmax
                  have hht1 : p.height = (i.1 : ℕ∞) := by
                    have := (height_eq n hwr hp').1
                    simpa [rs, prefRest] using this
                  have hht2 : p.height = (n : ℕ∞) := maximal_height_eq k n p
                  rw [hht1] at hht2
                  have := Nat.cast_injective hht2
                  omega
                exact prime_avoidance k n N p hnm
            _ = hAss_fin.toFinset.card * card Ω := by simp
            _ = Ass.ncard * card Ω := by rw [← ncard_coe_finset, hAss_fin.coe_toFinset]
            _ ≤ N ^ (2 ^ (i : ℕ) - 1) * card Ω := Nat.mul_le_mul_right _ hAss_card
        · have hemp : (univ.filter fun x : Ω =>
              IsWeaklyRegular A (prefRest r) ∧
              ¬ IsSMulRegular (A ⧸ ofList (prefRest r)) (poly k n N x)) = ∅ := by
            ext x; simp [hwr]
          rw [hemp]
          simp
      calc
        ∑ r : Rest, card k ^ N * (univ.filter fun x : Ω =>
            IsWeaklyRegular A (prefRest r) ∧
            ¬ IsSMulRegular (A ⧸ ofList (prefRest r)) (poly k n N x)).card
          ≤ ∑ _r : Rest, N ^ (2 ^ (i : ℕ) - 1) * card Ω :=
            sum_le_sum fun r _ => hfiber_le r
        _ = card Rest * (N ^ (2 ^ (i : ℕ) - 1) * card Ω) := by simp
        _ = N ^ (2 ^ (i : ℕ) - 1) * (card Ω * card Rest) := by ring
        _ = N ^ (2 ^ (i : ℕ) - 1) * card (Fin n → Ω) := by
            rw [← Fintype.card_prod, ← Fintype.card_congr e]
    calc
      card k ^ N * (univ.filter fun c : Fin n → Ω => ¬ IsRegSeq k n N c).card
        ≤ card k ^ N * (univ.biUnion Bad).card :=
          Nat.mul_le_mul_left _ (card_le_card hcover)
      _ ≤ card k ^ N * ∑ i : Fin n, (Bad i).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i : Fin n, card k ^ N * (Bad i).card := mul_sum _ _ _
      _ ≤ ∑ i : Fin n, N ^ (2 ^ (i : ℕ) - 1) * card (Fin n → Ω) :=
          sum_le_sum fun i _ => hbad_bound i
      _ = (∑ i : Fin n, N ^ (2 ^ (i : ℕ) - 1)) * card (Fin n → Ω) :=
          (Finset.sum_mul _ _ _).symm

  have main_proof :
      ∀ (k : Type) [Field k] [Fintype k] (n : ℕ),
        Tendsto (fun N : ℕ => P k n N) atTop (nhds 1) := by
    intro k _ _ n
    have hq_gt : (1 : ℝ) < (card k : ℝ) := by
      exact_mod_cast Fintype.one_lt_card
    have hq_pos : (0 : ℝ) < (card k : ℝ) := lt_trans zero_lt_one hq_gt
    let err : ℕ → ℝ := fun N =>
      ∑ i : Fin n, ((N : ℝ) ^ (2 ^ (i : ℕ) - 1) / (card k : ℝ) ^ N)
    have herr_tendsto : Tendsto err atTop (nhds 0) := by
      have hsum : Tendsto err atTop (nhds (∑ _i : Fin n, (0 : ℝ))) :=
        tendsto_finsetSum univ fun i _ =>
          tendsto_pow_const_div_const_pow_of_one_lt (2 ^ (i : ℕ) - 1) hq_gt
      simpa using hsum
    have hlow_tendsto : Tendsto (fun N => 1 - err N) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub herr_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      let T := Fin n → Mon n N → k
      have hTpos : (0 : ℝ) < (card T : ℝ) := by
        have : Nonempty T := ⟨fun _ _ => 0⟩
        exact_mod_cast card_pos
      have hsplit : (univ.filter fun c : T => IsRegSeq k n N c).card +
          (univ.filter fun c : T => ¬ IsRegSeq k n N c).card = card T := by
        simpa using Finset.card_filter_add_card_filter_not (s := (univ : Finset T))
          (p := fun c : T => IsRegSeq k n N c)
      have hbound_nat := not_isRegSeq k n N hN
      have hbound_real : (card k : ℝ) ^ N *
          ((univ.filter fun c : T => ¬ IsRegSeq k n N c).card : ℝ) ≤
          (∑ i : Fin n, (N : ℝ) ^ (2 ^ (i : ℕ) - 1)) * (card T : ℝ) := by
        exact_mod_cast hbound_nat
      have hqpow_pos : (0 : ℝ) < (card k : ℝ) ^ N := pow_pos hq_pos N
      have herr_eq : err N = (∑ i : Fin n, (N : ℝ) ^ (2 ^ (i : ℕ) - 1)) / (card k : ℝ) ^ N := by
        dsimp [err]
        rw [Finset.sum_div]
      have h1sub : 1 - P k n N =
          ((univ.filter fun c : T => ¬ IsRegSeq k n N c).card : ℝ) / (card T : ℝ) := by
        unfold P
        have hsplitR : ((univ.filter fun c : T => IsRegSeq k n N c).card : ℝ) +
            ((univ.filter fun c : T => ¬ IsRegSeq k n N c).card : ℝ) = (card T : ℝ) := by
          exact_mod_cast hsplit
        dsimp only [T] at hsplitR hTpos ⊢
        field_simp [ne_of_gt hTpos]
        linarith
      have hle : 1 - P k n N ≤ err N := by
        rw [h1sub, herr_eq, div_le_div_iff₀ hTpos hqpow_pos]
        linarith
      linarith
    · refine Filter.Eventually.of_forall fun N => ?_
      unfold P
      let T := Fin n → Mon n N → k
      have hTpos : (0 : ℝ) < (card T : ℝ) := by
        have : Nonempty T := ⟨fun _ _ => 0⟩
        exact_mod_cast card_pos
      rw [div_le_one hTpos]
      exact_mod_cast Finset.card_filter_le (univ : Finset T) _

  exact main_proof
