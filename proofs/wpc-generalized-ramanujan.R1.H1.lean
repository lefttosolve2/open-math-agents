import OMAReductions.R_wpc_generalized_ramanujan_R1

-- Step wpc-generalized-ramanujan.R1.H1: hypothesis H1 of reduction wpc-generalized-ramanujan.R1
-- Credit: @walterreade

namespace RamanujanH1

open NumberField IsDedekindDomain MeasureTheory Filter Set
open scoped Topology Pointwise BigOperators
open OMA.S_wpc_generalized_ramanujan OMA.R_wpc_generalized_ramanujan_R1

noncomputable section

section LocalCompactness

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma exists_uniformizer :
    ∃ u : v.adicCompletion K, Valued.v u = WithZero.exp (-1 : ℤ) :=
  v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))

lemma uniformizer_ne_zero {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) : u ≠ 0 := by
  intro h
  rw [h, map_zero] at hu
  exact WithZero.exp_ne_zero hu.symm

lemma val_le_one_iff_lt_exp_one (x : v.adicCompletion K) :
    Valued.v x ≤ 1 ↔ Valued.v x < WithZero.exp (1 : ℤ) := by
  rcases eq_or_ne (Valued.v x) 0 with hx | hx
  · simp [hx, WithZero.pos_iff_ne_zero, WithZero.exp_ne_zero]
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← hm]
    have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (0 : ℤ) := rfl
    rw [h1]
    change WithZero.exp (Multiplicative.toAdd m) ≤ WithZero.exp (0 : ℤ) ↔
      WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (1 : ℤ)
    rw [WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega

lemma val_lt_one_iff_le_exp_neg_one (x : v.adicCompletion K) :
    Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne (Valued.v x) 0 with hx | hx
  · simp [hx]
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← hm]
    have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (0 : ℤ) := rfl
    rw [h1]
    change WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) ↔
      WithZero.exp (Multiplicative.toAdd m) ≤ WithZero.exp (-1 : ℤ)
    rw [WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

lemma val_eq_exp_of_ne_zero {x : v.adicCompletion K} (hx : x ≠ 0) :
    ∃ m : ℤ, Valued.v x = WithZero.exp m := by
  have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv
  exact ⟨Multiplicative.toAdd m, hm.symm⟩

/-- Every nonzero element of `v.adicCompletion K` equals `w * u^k` with `Valued.v w = 1`. -/
lemma eq_unit_mul_zpow_uniformizer {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {x : v.adicCompletion K} (hx : x ≠ 0) :
    ∃ (w : v.adicCompletion K) (k : ℤ), Valued.v w = 1 ∧ x = w * u ^ k := by
  obtain ⟨m, hm⟩ := val_eq_exp_of_ne_zero v hx
  have hu0 := uniformizer_ne_zero v hu
  refine ⟨x * u ^ m, -m, ?_, ?_⟩
  · rw [map_mul, map_zpow₀, hm, hu, ← WithZero.exp_zsmul]
    simp
  · rw [mul_assoc, ← zpow_add₀ hu0, add_neg_cancel, zpow_zero, mul_one]

/-- Embedding `𝓞 K →+* v.adicCompletion K`. -/
def intToLocal : 𝓞 K →+* v.adicCompletion K :=
  (FinitePlace.embedding v).comp (algebraMap (𝓞 K) K)

lemma val_intToLocal_le_one (a : 𝓞 K) : Valued.v (intToLocal v a) ≤ 1 := by
  change Valued.v ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) ≤ 1
  rw [HeightOneSpectrum.adicCompletion.valued_coe]
  exact v.valuation_le_one a

lemma val_intToLocal_lt_one_iff (a : 𝓞 K) :
    Valued.v (intToLocal v a) < 1 ↔ a ∈ v.asIdeal := by
  change Valued.v ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) < 1 ↔ a ∈ v.asIdeal
  rw [HeightOneSpectrum.adicCompletion.valued_coe]
  exact v.valuation_lt_one_iff_mem a

/-- Every element of `K` with `v.valuation K x ≤ 1` is congruent mod `v` to some `a : 𝓞 K`. -/
lemma exists_int_approx_of_val_le_one {x : K} (hx : v.valuation K x ≤ 1) :
    ∃ a : 𝓞 K, v.valuation K (x - algebraMap (𝓞 K) K a) < 1 := by
  classical
  obtain ⟨⟨b, c⟩, hxc⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hfrac : ∃ b c : 𝓞 K, c ∉ v.asIdeal ∧ x * algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K b := by
    have hxc' : x * algebraMap (𝓞 K) K (c : 𝓞 K) = algebraMap (𝓞 K) K b := by
      simpa [mul_comm] using hxc
    have hc_ne : (c : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero c.2
    let I : Ideal (𝓞 K) :=
      { carrier := {d : 𝓞 K | ∃ a : 𝓞 K, x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K a}
        add_mem' := by
          rintro d₁ d₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
          exact ⟨a₁ + a₂, by rw [map_add, mul_add, h₁, h₂, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro r d ⟨a, ha⟩
          refine ⟨r * a, ?_⟩
          change x * algebraMap (𝓞 K) K (r * d) = algebraMap (𝓞 K) K (r * a)
          rw [map_mul, map_mul, ← mul_assoc, mul_comm x, mul_assoc, ha] }
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hmem : (c : 𝓞 K) ∈ I := ⟨b, hxc'⟩
      rw [hbot] at hmem
      exact hc_ne hmem
    by_contra hno
    push Not at hno
    have hle : I ≤ v.asIdeal := by
      intro d hd
      by_contra hdv
      obtain ⟨a, ha⟩ := hd
      exact hno a d hdv ha
    obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ_ne_I : J ≠ I := by
      intro heq
      rw [heq] at hIJ
      have h1 : (1 : Ideal (𝓞 K)) * I = v.asIdeal * I := by simpa using hIJ
      have htop : v.asIdeal = 1 := mul_right_cancel₀ hI_ne h1.symm
      exact v.isPrime.ne_top (by simpa [Ideal.one_eq_top] using htop)
    have hIJ_le : I ≤ J := by
      rw [hIJ]
      exact Ideal.mul_le_right
    have hJI_le : J ≤ I := by
      intro d hd
      have hmem_all : ∀ w : HeightOneSpectrum (𝓞 K),
          w.valuation K (x * algebraMap (𝓞 K) K d) ≤ 1 := by
        intro w
        by_cases hw : w = v
        · subst w
          rw [map_mul]
          calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K d)
              ≤ 1 * 1 := mul_le_mul' hx (v.valuation_le_one d)
            _ = 1 := one_mul 1
        · have hnot : ¬ (v.asIdeal ≤ w.asIdeal) := fun hsub =>
            hw (HeightOneSpectrum.ext ((v.isMaximal.eq_of_le w.isPrime.ne_top hsub).symm))
          rw [SetLike.not_le_iff_exists] at hnot
          obtain ⟨t, htv, htw⟩ := hnot
          have htd : t * d ∈ I := by
            rw [hIJ]
            exact Ideal.mul_mem_mul htv hd
          obtain ⟨a, ha⟩ := htd
          have hwt : w.valuation K (algebraMap (𝓞 K) K t) = 1 :=
            le_antisymm (w.valuation_le_one t) (not_lt.mp (by rwa [w.valuation_lt_one_iff_mem]))
          have hprod : w.valuation K (x * algebraMap (𝓞 K) K d) *
              w.valuation K (algebraMap (𝓞 K) K t) ≤ 1 := by
            rw [← map_mul, mul_assoc, ← map_mul, mul_comm d t, ha]
            exact w.valuation_le_one a
          rwa [hwt, mul_one] at hprod
      have hy := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) (K := K)
        (x * algebraMap (𝓞 K) K d) hmem_all
      obtain ⟨a, ha⟩ := hy
      exact ⟨a, ha.symm⟩
    exact hJ_ne_I (le_antisymm hJI_le hIJ_le)
  obtain ⟨b, c, hcv, hxc'⟩ := hfrac
  have hmax : (v.asIdeal).IsMaximal := v.isMaximal
  have hsup : v.asIdeal ⊔ Ideal.span {c} = ⊤ := by
    by_contra hne
    have hle : Ideal.span {c} ≤ v.asIdeal := by
      have heq := hmax.eq_of_le hne le_sup_left
      exact heq ▸ le_sup_right
    exact hcv (hle (Ideal.subset_span rfl))
  have h1mem : (1 : 𝓞 K) ∈ v.asIdeal ⊔ Ideal.span {c} := by rw [hsup]; trivial
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨m, hm, s, hs, hms⟩ := h1mem
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨c', rfl⟩ := hs
  refine ⟨b * c', ?_⟩
  have hc_val : v.valuation K (algebraMap (𝓞 K) K c) = 1 :=
    le_antisymm (v.valuation_le_one c) (not_lt.mp (by rwa [v.valuation_lt_one_iff_mem]))
  have hdiff : (x - algebraMap (𝓞 K) K (b * c')) * algebraMap (𝓞 K) K c =
      algebraMap (𝓞 K) K (b * m) := by
    rw [sub_mul, hxc', map_mul, map_mul]
    have hms' : algebraMap (𝓞 K) K m + algebraMap (𝓞 K) K c * algebraMap (𝓞 K) K c' = 1 := by
      have := congrArg (algebraMap (𝓞 K) K) hms
      simpa [map_add, map_mul] using this
    linear_combination -algebraMap (𝓞 K) K b * hms'
  have hlt : v.valuation K ((x - algebraMap (𝓞 K) K (b * c')) * algebraMap (𝓞 K) K c) < 1 := by
    rw [hdiff, v.valuation_lt_one_iff_mem]
    exact Ideal.mul_mem_left _ b hm
  rwa [map_mul, hc_val, mul_one] at hlt

lemma isOpen_val_lt_one : IsOpen {z : v.adicCompletion K | Valued.v z < 1} := by
  obtain ⟨u, hu⟩ := exists_uniformizer v
  have h1 : {z : v.adicCompletion K | Valued.v z < 1} =
      (fun z : v.adicCompletion K => u⁻¹ * z) ⁻¹'
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hu,
      val_lt_one_iff_le_exp_neg_one]
    constructor
    · intro hz
      calc (WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z
          ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := by gcongr
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    · intro hz
      have hmul := mul_le_mul_right hz (WithZero.exp (-1 : ℤ))
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul] at hmul
      exact hmul
  rw [h1]
  exact (Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
    (continuous_const.mul continuous_id)

lemma isClosed_val_lt_one : IsClosed {z : v.adicCompletion K | Valued.v z < 1} := by
  obtain ⟨u, hu⟩ := exists_uniformizer v
  have h1 : {z : v.adicCompletion K | Valued.v z < 1} =
      (fun z : v.adicCompletion K => u⁻¹ * z) ⁻¹'
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hu,
      val_lt_one_iff_le_exp_neg_one]
    constructor
    · intro hz
      calc (WithZero.exp (-1 : ℤ))⁻¹ * Valued.v z
          ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := by gcongr
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    · intro hz
      have hmul := mul_le_mul_right hz (WithZero.exp (-1 : ℤ))
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul] at hmul
      exact hmul
  rw [h1]
  exact (Valued.isClosed_valuationSubring (v.adicCompletion K)).preimage
    (continuous_const.mul continuous_id)

/-- Every element of `v.adicCompletionIntegers K` is congruent mod `v` to some `intToLocal v a`. -/
lemma exists_int_approx_local {x : v.adicCompletion K} (hx : Valued.v x ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (x - intToLocal v a) < 1 := by
  have hopen : IsOpen {y : v.adicCompletion K | Valued.v (x - y) < 1} :=
    (isOpen_val_lt_one v).preimage (continuous_const.sub continuous_id)
  have hne : ({y : v.adicCompletion K | Valued.v (x - y) < 1}).Nonempty :=
    ⟨x, by simp⟩
  have hdense : DenseRange (fun k : K => (k : v.adicCompletion K)) := by
    intro y
    have hd : y.toCompletion ∈ closure (Set.range (UniformSpace.Completion.coe' (α := WithVal (v.valuation K)))) :=
      UniformSpace.Completion.denseRange_coe y.toCompletion
    have hcont := HeightOneSpectrum.adicCompletion.continuous_ofCompletion (K := K) (v := v)
    have himg := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hd)
    have hsub : HeightOneSpectrum.adicCompletion.ofCompletion ''
        Set.range (UniformSpace.Completion.coe' (α := WithVal (v.valuation K))) ⊆
        Set.range (fun k : K => (k : v.adicCompletion K)) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨(WithVal.equiv (v.valuation K)) k, rfl⟩
    exact closure_mono hsub himg
  obtain ⟨k, hk⟩ := hdense.exists_mem_open hopen hne
  have hkx : Valued.v (x - (k : v.adicCompletion K)) < 1 := hk
  have hk_le : v.valuation K k ≤ 1 := by
    rw [← HeightOneSpectrum.adicCompletion.valued_coe]
    have heq : (k : v.adicCompletion K) = x - (x - (k : v.adicCompletion K)) := by ring
    rw [heq]
    exact le_trans (Valued.v.map_sub _ _) (max_le hx hkx.le)
  obtain ⟨a, ha⟩ := exists_int_approx_of_val_le_one v hk_le
  refine ⟨a, ?_⟩
  have heq : x - intToLocal v a = (x - (k : v.adicCompletion K)) +
      ((k : v.adicCompletion K) - intToLocal v a) := by ring
  rw [heq]
  have ha' : Valued.v ((k : v.adicCompletion K) - intToLocal v a) < 1 := by
    have hsub : (k : v.adicCompletion K) - intToLocal v a =
        FinitePlace.embedding v (k - algebraMap (𝓞 K) K a) := by
      rw [map_sub]; rfl
    rw [hsub, FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe]
    exact ha
  exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hkx ha')

/-- Finite set of residue representatives in `v.adicCompletion K` of size `Ideal.absNorm v.asIdeal`. -/
lemma exists_residue_reps :
    ∃ S₁ : Finset (v.adicCompletion K),
      S₁.card = Ideal.absNorm v.asIdeal ∧
      (∀ s ∈ S₁, Valued.v s ≤ 1) ∧
      (∀ x : v.adicCompletion K, Valued.v x ≤ 1 → ∃ s ∈ S₁, Valued.v (x - s) < 1) ∧
      (∀ s ∈ S₁, ∀ t ∈ S₁, Valued.v (s - t) < 1 → s = t) := by
  classical
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff v.asIdeal).mp (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot))
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_eq_index, AddSubgroup.index_eq_card]
    rfl
  let lift : (𝓞 K ⧸ v.asIdeal) → 𝓞 K := fun q => Quotient.out q
  let f : (𝓞 K ⧸ v.asIdeal) → v.adicCompletion K := fun q => intToLocal v (lift q)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    have hdiff : Valued.v (intToLocal v (lift q₁ - lift q₂)) < 1 := by
      rw [map_sub]
      change Valued.v (f q₁ - f q₂) < 1
      rw [hq, sub_self, map_zero]
      exact zero_lt_one
    have hmem : lift q₁ - lift q₂ ∈ v.asIdeal := (val_intToLocal_lt_one_iff v _).mp hdiff
    have heq : (Ideal.Quotient.mk v.asIdeal) (lift q₁) = (Ideal.Quotient.mk v.asIdeal) (lift q₂) :=
      Ideal.Quotient.eq.mpr hmem
    simpa [lift] using heq
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard]
  · intro s hs
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
    exact val_intToLocal_le_one v _
  · intro x hx
    obtain ⟨a, ha⟩ := exists_int_approx_local v hx
    let q := Ideal.Quotient.mk v.asIdeal a
    refine ⟨f q, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hmem : a - lift q ∈ v.asIdeal :=
      Ideal.Quotient.eq.mp (by simp [q, lift])
    have h2 : Valued.v (intToLocal v a - f q) < 1 := by
      rw [← map_sub]
      exact (val_intToLocal_lt_one_iff v _).mpr hmem
    have heq : x - f q = (x - intToLocal v a) + (intToLocal v a - f q) := by ring
    rw [heq]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha h2)
  · intro s hs t ht hlt
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp ht
    rw [← map_sub] at hlt
    have hmem : lift q₁ - lift q₂ ∈ v.asIdeal := (val_intToLocal_lt_one_iff v _).mp hlt
    have heq : (Ideal.Quotient.mk v.asIdeal) (lift q₁) = (Ideal.Quotient.mk v.asIdeal) (lift q₂) :=
      Ideal.Quotient.eq.mpr hmem
    have hq : q₁ = q₂ := by simpa [lift] using heq
    rw [hq]

/-- Finite set of representatives of `𝒪_v / u^k 𝒪_v` of size `q^k`. -/
lemma exists_mod_pow_reps {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    ∃ Sk : Finset (v.adicCompletion K),
      Sk.card = (Ideal.absNorm v.asIdeal) ^ k ∧
      (∀ s ∈ Sk, Valued.v s ≤ 1) ∧
      (∀ x : v.adicCompletion K, Valued.v x ≤ 1 →
        ∃ s ∈ Sk, Valued.v (x - s) ≤ WithZero.exp (-(k : ℤ))) ∧
      (∀ s ∈ Sk, ∀ t ∈ Sk, Valued.v (s - t) ≤ WithZero.exp (-(k : ℤ)) → s = t) := by
  classical
  obtain ⟨S₁, hS₁_card, hS₁_le, hS₁_cov, hS₁_sep⟩ := exists_residue_reps v
  have hu0 := uniformizer_ne_zero v hu
  have hpow (m : ℕ) : Valued.v (u ^ m) = WithZero.exp (-(m : ℤ)) := by
    rw [map_pow, hu, ← WithZero.exp_nsmul]
    simp
  induction k with
  | zero =>
    refine ⟨{0}, by simp, by simp, ?_, ?_⟩
    · intro x hx
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simpa using hx
    · intro s hs t ht _
      rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]
  | succ k ih =>
    obtain ⟨Sk, hSk_card, hSk_le, hSk_cov, hSk_sep⟩ := ih
    let pair : v.adicCompletion K × v.adicCompletion K → v.adicCompletion K :=
      fun p => p.1 + p.2 * u ^ k
    have hpair_inj : Set.InjOn pair (↑(Sk ×ˢ S₁)) := by
      rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
      have hdiff : s₁ - s₂ = (r₂ - r₁) * u ^ k := by
        dsimp [pair] at heq
        linear_combination heq
      have hle : Valued.v (s₁ - s₂) ≤ WithZero.exp (-(k : ℤ)) := by
        rw [hdiff, map_mul, hpow]
        have hr : Valued.v (r₂ - r₁) ≤ 1 :=
          le_trans (Valued.v.map_sub _ _) (max_le (hS₁_le r₂ h₂.2) (hS₁_le r₁ h₁.2))
        simpa using mul_le_mul_right hr (WithZero.exp (-(k : ℤ)))
      have hs : s₁ = s₂ := hSk_sep s₁ h₁.1 s₂ h₂.1 hle
      subst hs
      have h0 : (r₂ - r₁) * u ^ k = 0 := by rw [← hdiff, sub_self]
      have hr0 : r₂ - r₁ = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero k hu0)
      exact Prod.ext rfl (sub_eq_zero.mp hr0).symm
    refine ⟨(Sk ×ˢ S₁).image pair, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hpair_inj, Finset.card_product, hSk_card, hS₁_card, pow_succ]
    · intro s hs
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_product] at hab
      dsimp [pair]
      refine le_trans (Valued.v.map_add _ _) (max_le (hSk_le a hab.1) ?_)
      rw [map_mul, hpow]
      have h1 : WithZero.exp (-(k : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
        change WithZero.exp (-(k : ℤ)) ≤ WithZero.exp (0 : ℤ)
        exact WithZero.exp_le_exp.mpr (by omega)
      exact le_trans (mul_le_mul' (hS₁_le b hab.2) h1) (by simp)
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := hSk_cov x hx
      let y := (x - a) * (u ^ k)⁻¹
      have hy : Valued.v y ≤ 1 := by
        dsimp [y]
        rw [map_mul, map_inv₀, hpow]
        calc Valued.v (x - a) * (WithZero.exp (-(k : ℤ)))⁻¹
            ≤ WithZero.exp (-(k : ℤ)) * (WithZero.exp (-(k : ℤ)))⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
      obtain ⟨b, hb, hyb⟩ := hS₁_cov y hy
      refine ⟨pair (a, b), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, hb⟩), ?_⟩
      have heq : x - pair (a, b) = (y - b) * u ^ k := by
        dsimp [pair, y]
        field_simp [pow_ne_zero k hu0]
        ring
      rw [heq, map_mul, hpow]
      have hyb' : Valued.v (y - b) ≤ WithZero.exp (-1 : ℤ) :=
        (val_lt_one_iff_le_exp_neg_one v _).mp hyb
      calc Valued.v (y - b) * WithZero.exp (-(k : ℤ))
          ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-(k : ℤ)) := by gcongr
        _ = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; push_cast; ring
    · intro s hs t ht hlt
      obtain ⟨⟨a₁, b₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨⟨a₂, b₂⟩, h₂, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_product] at h₁ h₂
      have hle_k : WithZero.exp (-((k + 1 : ℕ) : ℤ)) ≤ WithZero.exp (-(k : ℤ)) :=
        WithZero.exp_le_exp.mpr (by omega)
      have hdiff_a : Valued.v (a₁ - a₂) ≤ WithZero.exp (-(k : ℤ)) := by
        have heq : a₁ - a₂ = (pair (a₁, b₁) - pair (a₂, b₂)) - (b₁ - b₂) * u ^ k := by
          dsimp [pair]; ring
        rw [heq]
        refine le_trans (Valued.v.map_sub _ _) (max_le (hlt.trans hle_k) ?_)
        rw [map_mul, hpow]
        have hb : Valued.v (b₁ - b₂) ≤ 1 :=
          le_trans (Valued.v.map_sub _ _) (max_le (hS₁_le b₁ h₁.2) (hS₁_le b₂ h₂.2))
        simpa using mul_le_mul_right hb (WithZero.exp (-(k : ℤ)))
      have ha : a₁ = a₂ := hSk_sep a₁ h₁.1 a₂ h₂.1 hdiff_a
      subst ha
      have hdiff_b : Valued.v (b₁ - b₂) < 1 := by
        rw [val_lt_one_iff_le_exp_neg_one]
        have heq : pair (a₁, b₁) - pair (a₁, b₂) = (b₁ - b₂) * u ^ k := by dsimp [pair]; ring
        rw [heq, map_mul, hpow] at hlt
        have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-(k : ℤ)) :=
          WithZero.pos_iff_ne_zero.mpr WithZero.exp_ne_zero
        have hmul : Valued.v (b₁ - b₂) * WithZero.exp (-(k : ℤ)) ≤
            WithZero.exp (-1 : ℤ) * WithZero.exp (-(k : ℤ)) := by
          refine hlt.trans_eq ?_
          rw [← WithZero.exp_add]; congr 1; push_cast; ring
        exact le_of_mul_le_mul_right hmul hpos
      have hb : b₁ = b₂ := hS₁_sep b₁ h₁.2 b₂ h₂.2 hdiff_b
      rw [hb]

/-- The local ring of integers `{x : v.adicCompletion K | Valued.v x ≤ 1}` is compact. -/
lemma isCompact_adicCompletionIntegers :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  classical
  have hclosed : IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isClosed_valuationSubring (v.adicCompletion K)
  have hcomp : IsComplete (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    hclosed.isComplete
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hcomp⟩
  rw [totallyBounded_iff_subset]
  intro d hd
  rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).mem_iff] at hd
  obtain ⟨γ, -, hγ⟩ := hd
  obtain ⟨u, hu⟩ := exists_uniformizer v
  let g : WithZero (Multiplicative ℤ) :=
    MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hg_ne : g ≠ 0 := by
    dsimp [g]
    intro h0
    have h1 : γ.1 = 0 := by
      apply (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := MonoidWithZeroHom.ofClass (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))))).injective
      simp [h0]
    exact Units.ne_zero γ h1
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hg_ne
  let mZ : ℤ := Multiplicative.toAdd m
  let k : ℕ := (-mZ + 1).toNat
  have hk_lt : WithZero.exp (-(k : ℤ)) < g := by
    rw [← hm]
    change WithZero.exp (-(k : ℤ)) < WithZero.exp mZ
    rw [WithZero.exp_lt_exp]
    omega
  obtain ⟨Sk, -, hSk_le, hSk_cov, -⟩ := exists_mod_pow_reps v hu k
  refine ⟨(Sk : Set (v.adicCompletion K)), ?_, Sk.finite_toSet, ?_⟩
  · intro s hs
    exact hSk_le s hs
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := hSk_cov x hx
    refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
    apply hγ
    show Valued.v.restrict (s - x) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hsx : Valued.v (s - x) ≤ WithZero.exp (-(k : ℤ)) := by
      rw [← Valued.v.map_neg, neg_sub]
      exact hxs
    exact lt_of_le_of_lt hsx hk_lt

/-- `v.adicCompletion K` is locally compact for every finite place `v` of a number field `K`. -/
lemma locallyCompactSpace_adicCompletion : LocallyCompactSpace (v.adicCompletion K) := by
  have hcomp : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_adicCompletionIntegers v
  have hopen : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring (v.adicCompletion K)
  have h0 : (0 : v.adicCompletion K) ∈ interior (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    rw [hopen.interior_eq]
    exact (v.adicCompletionIntegers K).zero_mem
  let K₀ : TopologicalSpace.PositiveCompacts (v.adicCompletion K) :=
    ⟨⟨(v.adicCompletionIntegers K : Set (v.adicCompletion K)), hcomp⟩, ⟨0, h0⟩⟩
  exact K₀.locallyCompactSpace_of_addGroup

/-- Integral matrices `M_n(𝒪_v)` inside `M_n(K_v)`. -/
def matInt (n : ℕ) : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {M | ∀ i j, Valued.v (M i j) ≤ 1}

lemma isOpen_matInt (n : ℕ) : IsOpen (matInt v n) := by
  have heq : matInt v n = ⋂ i : Fin n, ⋂ j : Fin n,
      (fun M : Matrix (Fin n) (Fin n) (v.adicCompletion K) => M i j) ⁻¹'
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext M; simp [matInt, HeightOneSpectrum.mem_adicCompletionIntegers]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact (Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
    ((continuous_apply j).comp (continuous_apply i))

lemma isCompact_matInt (n : ℕ) : IsCompact (matInt v n) := by
  have heq : matInt v n = Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n =>
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext M
    constructor
    · intro h i _ j _
      exact h i j
    · intro h i j
      exact h i (Set.mem_univ i) j (Set.mem_univ j)
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_adicCompletionIntegers v

lemma continuous_matrix_det (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) (v.adicCompletion K) => M.det) := by
  have heq : (fun M : Matrix (Fin n) (Fin n) (v.adicCompletion K) => M.det) =
      fun M => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) * ∏ i : Fin n, M (σ i) i := by
    ext M
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp (continuous_apply (σ i)))

lemma isOpen_val_eq_one : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := by
  have heq : {x : v.adicCompletion K | Valued.v x = 1} =
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∩
        ({x : v.adicCompletion K | Valued.v x < 1})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      HeightOneSpectrum.mem_adicCompletionIntegers, Set.mem_compl_iff]
    exact ⟨fun h => ⟨h.le, not_lt.mpr h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 (not_lt.mp h2)⟩
  rw [heq]
  exact (Valued.isOpen_valuationSubring (v.adicCompletion K)).inter
    (isClosed_val_lt_one v).isOpen_compl

lemma isClosed_val_eq_one : IsClosed {x : v.adicCompletion K | Valued.v x = 1} := by
  have heq : {x : v.adicCompletion K | Valued.v x = 1} =
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ∩
        ({x : v.adicCompletion K | Valued.v x < 1})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      HeightOneSpectrum.mem_adicCompletionIntegers, Set.mem_compl_iff]
    exact ⟨fun h => ⟨h.le, not_lt.mpr h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 (not_lt.mp h2)⟩
  rw [heq]
  exact (Valued.isClosed_valuationSubring (v.adicCompletion K)).inter
    (isOpen_val_lt_one v).isClosed_compl

lemma isOpen_finiteMaxCompact (n : ℕ) : IsOpen (finiteMaxCompact (K := K) (n := n) v) :=
  (isOpen_matInt v n).inter ((isOpen_val_eq_one v).preimage (continuous_matrix_det v n))

lemma isClosed_finiteMaxCompact (n : ℕ) : IsClosed (finiteMaxCompact (K := K) (n := n) v) :=
  (isCompact_matInt v n).isClosed.inter
    ((isClosed_val_eq_one v).preimage (continuous_matrix_det v n))

lemma isCompact_finiteMaxCompact (n : ℕ) : IsCompact (finiteMaxCompact (K := K) (n := n) v) :=
  (isCompact_matInt v n).of_isClosed_subset (isClosed_finiteMaxCompact v n) (fun _ h => h.1)

lemma one_mem_finiteMaxCompact (n : ℕ) : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) ∈
    finiteMaxCompact (K := K) (n := n) v := by
  refine ⟨fun i j => ?_, by simp⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Existence of an additive Haar measure on `M_n(K_v)` with `0 < μ(Kmax) < ⊤`. -/
lemma exists_addHaar_matrix (n : ℕ) :
    let _ : MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := borel _
    ∃ μ : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)),
      μ.IsAddHaarMeasure ∧
      0 < μ (finiteMaxCompact v) ∧ μ (finiteMaxCompact v) < ⊤ := by
  let _ : LocallyCompactSpace (v.adicCompletion K) := locallyCompactSpace_adicCompletion v
  let _ : MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := borel _
  have _ : BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
    ⟨⟨matInt v n, isCompact_matInt v n⟩,
      ⟨0, by rw [(isOpen_matInt v n).interior_eq]; intro i j; simp⟩⟩
  let μ : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := Measure.addHaarMeasure K₀
  have _ : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure K₀
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · exact (isOpen_finiteMaxCompact v n).measure_pos μ ⟨1, one_mem_finiteMaxCompact v n⟩
  · exact (isCompact_finiteMaxCompact v n).measure_lt_top

end LocalCompactness

section MatrixAndSNF

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma val_zpow_uniformizer {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (e : ℤ) :
    Valued.v (u ^ e) = WithZero.exp (-e) := by
  rw [map_zpow₀, hu, ← WithZero.exp_zsmul]
  simp

lemma matInt_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ matInt v n) (hB : B ∈ matInt v n) : A * B ∈ matInt v n := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valued.v.map_sum_le fun k _ => ?_
  rw [map_mul]
  exact le_trans (mul_le_mul' (hA i k) (hB k j)) (by simp)

lemma finiteMaxCompact_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ finiteMaxCompact v) (hB : B ∈ finiteMaxCompact v) :
    A * B ∈ finiteMaxCompact v :=
  ⟨matInt_mul v hA.1 hB.1, by rw [Matrix.det_mul, map_mul, hA.2, hB.2, mul_one]⟩

lemma finiteMaxCompact_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ finiteMaxCompact v) : A.det ≠ 0 := by
  intro h
  have h1 := hA.2
  rw [h, map_zero] at h1
  exact zero_ne_one h1

lemma finiteMaxCompact_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ finiteMaxCompact v) : A⁻¹ ∈ finiteMaxCompact v := by
  refine ⟨fun i j => valuation_inverse_entries Valued.v A hA.1 hA.2 i j, ?_⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀, hA.2, inv_one]

lemma permMatrix_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix (v.adicCompletion K) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

lemma permMatrix_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (i j : Fin n) :
    (σ.permMatrix (v.adicCompletion K) * A) i j = A (σ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · rw [permMatrix_entry, if_pos rfl, one_mul]
  · intro k _ hk
    rw [permMatrix_entry, if_neg (Ne.symm hk), zero_mul]
  · simp

lemma mul_permMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (A * σ.permMatrix (v.adicCompletion K)) i j = A i (σ⁻¹ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
  · rw [permMatrix_entry, if_pos (by simp), mul_one]
  · intro k _ hk
    have hne : σ k ≠ j := fun h => hk (by rw [← h]; exact (Equiv.symm_apply_apply σ k).symm)
    rw [permMatrix_entry, if_neg hne, mul_zero]
  · simp

lemma permMatrix_mem_finiteMaxCompact {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix (v.adicCompletion K) ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [permMatrix_entry]
    split_ifs <;> simp
  · rw [Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma diagonal_unit_mem_finiteMaxCompact {n : ℕ} (d : Fin n → v.adicCompletion K)
    (hd : ∀ i, Valued.v (d i) = 1) :
    Matrix.diagonal d ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases h : i = j
    · subst h; simp [hd]
    · simp [h]
  · rw [Matrix.det_diagonal, map_prod]
    exact Finset.prod_eq_one fun i _ => hd i

/-- Lower-triangular matrix with `1`s on the diagonal and entries `c i` in column `0`. -/
def clearColZeroMat {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K) :=
  fun i j => if i = j then 1 else if j = 0 then c i else 0

lemma clearColZeroMat_mem_finiteMaxCompact {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K)
    (hc : ∀ i, Valued.v (c i) ≤ 1) :
    clearColZeroMat v c ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · dsimp [clearColZeroMat]
    split_ifs
    · simp
    · exact hc i
    · simp
  · have htri : (clearColZeroMat v c).IsLowerTriangular := by
      intro i j hij
      dsimp [clearColZeroMat]
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := by
        intro h0
        rw [h0] at hij
        exact Nat.not_lt_zero i.1 hij
      simp [hne, hj0]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    have hdiag : ∀ i : Fin (m + 1), clearColZeroMat v c i i = 1 := fun i => by
      simp [clearColZeroMat]
    simp [hdiag]

/-- Upper-triangular matrix with `1`s on the diagonal and entries `c j` in row `0`. -/
def clearRowZeroMat {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K) :=
  fun i j => if i = j then 1 else if i = 0 then c j else 0

lemma clearRowZeroMat_mem_finiteMaxCompact {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K)
    (hc : ∀ j, Valued.v (c j) ≤ 1) :
    clearRowZeroMat v c ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · dsimp [clearRowZeroMat]
    split_ifs
    · simp
    · exact hc j
    · simp
  · have htri : (clearRowZeroMat v c).IsUpperTriangular := by
      intro i j hij
      dsimp [clearRowZeroMat]
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := by
        intro h0
        rw [h0] at hij
        exact Nat.not_lt_zero j.1 hij
      simp [hne, hi0]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin (m + 1), clearRowZeroMat v c i i = 1 := fun i => by
      simp [clearRowZeroMat]
    simp [hdiag]

/-- Block diagonal embedding `1 ⊕ A` of an `m × m` matrix into `(m + 1) × (m + 1)`. -/
def liftBlockMat {m : ℕ} (A : Matrix (Fin m) (Fin m) (v.adicCompletion K)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K) :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => A i j))

lemma liftBlockMat_det {m : ℕ} (A : Matrix (Fin m) (Fin m) (v.adicCompletion K)) :
    (liftBlockMat v A).det = A.det := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_succ, liftBlockMat, Matrix.submatrix]
  rfl

lemma liftBlockMat_mem_finiteMaxCompact {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (v.adicCompletion K)} (hA : A ∈ finiteMaxCompact v) :
    liftBlockMat v A ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [liftBlockMat]
      | succ j => simp [liftBlockMat]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [liftBlockMat]
      | succ j => exact hA.1 i j
  · rw [liftBlockMat_det]
    exact hA.2

/-- Smith Normal Form over `𝒪_v`: every `M ∈ GL_m(K_v)` factors as
`k₁ * diag(u^{a_0}, ..., u^{a_{m-1}}) * k₂` with `k₁, k₂ ∈ GL_m(𝒪_v)` and `Antitone a`. -/
lemma exists_smith_normal_form {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) :
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) (v.adicCompletion K)), M.det ≠ 0 →
      ∃ k₁ ∈ finiteMaxCompact v, ∃ k₂ ∈ finiteMaxCompact v, ∃ a : Fin m → ℤ,
        Antitone a ∧ M = k₁ * Matrix.diagonal (fun i => u ^ (a i)) * k₂ := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  intro m
  induction m with
  | zero =>
    intro M _
    refine ⟨1, one_mem_finiteMaxCompact v 0, 1, one_mem_finiteMaxCompact v 0, Fin.elim0,
      fun i => i.elim0, ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    intro M hMdet
    -- Find entry of maximum valuation
    have huniv : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) (fun p => Valued.v (M p.1 p.2)) huniv
    have hM0 : M i₀ j₀ ≠ 0 := by
      intro h0
      apply hMdet
      have hMall : M = 0 := by
        ext i j
        have hle : Valued.v (M i j) ≤ 0 := by
          have h1 := hmax (i, j) (Finset.mem_univ _)
          simpa [h0] using h1
        exact (Valuation.zero_iff Valued.v).mp (le_antisymm hle zero_le)
      rw [hMall, Matrix.det_zero]
    -- Swap (i₀, j₀) to (0, 0)
    let P₁ := (Equiv.swap (0 : Fin (m + 1)) i₀).permMatrix (v.adicCompletion K)
    let P₂ := (Equiv.swap (0 : Fin (m + 1)) j₀).permMatrix (v.adicCompletion K)
    have hP₁ : P₁ ∈ finiteMaxCompact v := permMatrix_mem_finiteMaxCompact v _
    have hP₂ : P₂ ∈ finiteMaxCompact v := permMatrix_mem_finiteMaxCompact v _
    let M₁ := P₁ * M * P₂
    have hM₁_entry : ∀ i j, M₁ i j = M (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) := by
      intro i j
      dsimp [M₁, P₁, P₂]
      rw [mul_permMatrix_apply, permMatrix_mul_apply]
      rfl
    have hM₁_00 : M₁ 0 0 = M i₀ j₀ := by simp [hM₁_entry]
    have hM₁_max : ∀ i j, Valued.v (M₁ i j) ≤ Valued.v (M₁ 0 0) := fun i j => by
      rw [hM₁_entry, hM₁_00]
      exact hmax (Equiv.swap 0 i₀ i, Equiv.swap 0 j₀ j) (Finset.mem_univ _)
    -- Normalize M₁ 0 0 to u^e
    obtain ⟨w, e, hw, hwe⟩ := eq_unit_mul_zpow_uniformizer v hu (hM₁_00.symm ▸ hM0)
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
    let D := Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then w⁻¹ else 1)
    have hD : D ∈ finiteMaxCompact v := diagonal_unit_mem_finiteMaxCompact v _ fun i => by
      split_ifs <;> simp [hw]
    let M₂ := D * M₁
    have hM₂_entry : ∀ i j, M₂ i j = (if i = 0 then w⁻¹ else 1) * M₁ i j := fun i j => by
      simp [M₂, D, Matrix.diagonal_mul]
    have hM₂_00 : M₂ 0 0 = u ^ e := by
      rw [hM₂_entry, if_pos rfl, hwe, inv_mul_cancel_left₀ hw0]
    have hM₂_max : ∀ i j, Valued.v (M₂ i j) ≤ Valued.v (u ^ e) := fun i j => by
      rw [hM₂_entry, map_mul]
      have hif : Valued.v (if i = 0 then w⁻¹ else 1) = 1 := by split_ifs <;> simp [hw]
      rw [hif, one_mul, ← hM₂_00, hM₂_entry, if_pos rfl, map_mul, map_inv₀, hw, inv_one, one_mul]
      exact hM₁_max i j
    -- Clear column 0 and row 0
    let cL : Fin (m + 1) → v.adicCompletion K := fun i => -(M₂ i 0 * (u ^ e)⁻¹)
    let cR : Fin (m + 1) → v.adicCompletion K := fun j => -((u ^ e)⁻¹ * M₂ 0 j)
    have hue0 : u ^ e ≠ 0 := zpow_ne_zero e hu0
    have hvue0 : Valued.v (u ^ e) ≠ 0 := (Valuation.ne_zero_iff _).mpr hue0
    have hcL : ∀ i, Valued.v (cL i) ≤ 1 := fun i => by
      dsimp [cL]
      rw [Valuation.map_neg, map_mul, map_inv₀]
      calc Valued.v (M₂ i 0) * (Valued.v (u ^ e))⁻¹
          ≤ Valued.v (u ^ e) * (Valued.v (u ^ e))⁻¹ := by gcongr; exact hM₂_max i 0
        _ = 1 := mul_inv_cancel₀ hvue0
    have hcR : ∀ j, Valued.v (cR j) ≤ 1 := fun j => by
      dsimp [cR]
      rw [Valuation.map_neg, map_mul, map_inv₀]
      calc (Valued.v (u ^ e))⁻¹ * Valued.v (M₂ 0 j)
          ≤ (Valued.v (u ^ e))⁻¹ * Valued.v (u ^ e) := by gcongr; exact hM₂_max 0 j
        _ = 1 := inv_mul_cancel₀ hvue0
    let L := clearColZeroMat v cL
    let R := clearRowZeroMat v cR
    have hL : L ∈ finiteMaxCompact v := clearColZeroMat_mem_finiteMaxCompact v cL hcL
    have hR : R ∈ finiteMaxCompact v := clearRowZeroMat_mem_finiteMaxCompact v cR hcR
    let M₃ := L * M₂ * R
    have hLM₂ : ∀ i j, (L * M₂) i j = if i = 0 then M₂ 0 j else M₂ i j + cL i * M₂ 0 j := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl, Finset.sum_eq_single 0]
        · simp [L, clearColZeroMat]
        · intro k _ hk
          simp [L, clearColZeroMat, hk, hk.symm]
        · intro h0; exact (h0 (Finset.mem_univ 0)).elim
      · rw [if_neg hi]
        have hsum : ∑ k : Fin (m + 1), L i k * M₂ k j =
            L i 0 * M₂ 0 j + L i i * M₂ i j := by
          rw [← Finset.sum_subset (s₁ := {0, i}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (Ne.symm hi)]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [L, clearColZeroMat, Ne.symm hk.2, hk.1]
        rw [hsum]
        simp [L, clearColZeroMat, hi, add_comm]
    have hLM₂_col0 : ∀ i : Fin m, (L * M₂) i.succ 0 = 0 := fun i => by
      rw [hLM₂, if_neg (Fin.succ_ne_zero i)]
      simp [cL, hM₂_00, hue0]
    have hM₃_entry : ∀ i j, M₃ i j =
        if j = 0 then (L * M₂) i 0 else (L * M₂) i j + (L * M₂) i 0 * cR j := by
      intro i j
      dsimp [M₃]
      rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl, Finset.sum_eq_single 0]
        · simp [R, clearRowZeroMat]
        · intro k _ hk
          simp [R, clearRowZeroMat, hk]
        · simp
      · rw [if_neg hj]
        have hsum : ∑ k : Fin (m + 1), (L * M₂) i k * R k j =
            (L * M₂) i 0 * R 0 j + (L * M₂) i j * R j j := by
          rw [← Finset.sum_subset (s₁ := {0, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (Ne.symm hj)]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [R, clearRowZeroMat, hk.2, hk.1]
        rw [hsum]
        simp [R, clearRowZeroMat, Ne.symm hj, add_comm]
    have hM₃_00 : M₃ 0 0 = u ^ e := by
      rw [hM₃_entry, if_pos rfl, hLM₂, if_pos rfl, hM₂_00]
    have hM₃_col0 : ∀ i : Fin m, M₃ i.succ 0 = 0 := fun i => by
      rw [hM₃_entry, if_pos rfl, hLM₂_col0]
    have hM₃_row0 : ∀ j : Fin m, M₃ 0 j.succ = 0 := fun j => by
      rw [hM₃_entry, if_neg (Fin.succ_ne_zero j), hLM₂, if_pos rfl, hLM₂, if_pos rfl]
      simp [cR, hM₂_00, hue0]
    have hM₃_max : ∀ i j, Valued.v (M₃ i j) ≤ Valued.v (u ^ e) := by
      have hLM₂_max : ∀ i j, Valued.v ((L * M₂) i j) ≤ Valued.v (u ^ e) := fun i j => by
        rw [hLM₂]
        split_ifs
        · exact hM₂_max 0 j
        · refine le_trans (Valued.v.map_add _ _) (max_le (hM₂_max i j) ?_)
          rw [map_mul]
          exact le_trans (mul_le_mul' (hcL i) (hM₂_max 0 j)) (by simp)
      intro i j
      rw [hM₃_entry]
      split_ifs
      · exact hLM₂_max i 0
      · refine le_trans (Valued.v.map_add _ _) (max_le (hLM₂_max i j) ?_)
        rw [map_mul]
        exact le_trans (mul_le_mul' (hLM₂_max i 0) (hcR j)) (by simp)
    -- Extract lower-right m × m block N
    let N : Matrix (Fin m) (Fin m) (v.adicCompletion K) := fun i j => M₃ i.succ j.succ
    have hM₃_det : M₃.det = u ^ e * N.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin m, (-1 : v.adicCompletion K) ^ (i.succ : ℕ) * M₃ i.succ 0 *
          (M₃.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hM₃_col0 i, mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM₃_00]
      rfl
    have hM₃_det_ne : M₃.det ≠ 0 := by
      dsimp [M₃, M₂, M₁]
      simp only [Matrix.det_mul]
      exact mul_ne_zero
        (mul_ne_zero (finiteMaxCompact_det_ne_zero v hL)
          (mul_ne_zero (finiteMaxCompact_det_ne_zero v hD)
            (mul_ne_zero (mul_ne_zero (finiteMaxCompact_det_ne_zero v hP₁) hMdet)
              (finiteMaxCompact_det_ne_zero v hP₂))))
        (finiteMaxCompact_det_ne_zero v hR)
    have hNdet : N.det ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hM₃_det; exact hM₃_det_ne hM₃_det
    obtain ⟨k₁', hk₁', k₂', hk₂', b, hb_anti, hN⟩ := ih N hNdet
    -- Show e ≤ b i for all i
    have he_le : ∀ i : Fin m, e ≤ b i := by
      intro i
      have hdiag_eq : Matrix.diagonal (fun j => u ^ (b j)) = k₁'⁻¹ * N * k₂'⁻¹ := by
        have hk₁_inv : IsUnit k₁'.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁')
        have hk₂_inv : IsUnit k₂'.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂')
        rw [hN, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₂_inv,
          Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hk₁_inv, Matrix.one_mul]
      have hv_entry : Valued.v (u ^ (b i)) ≤ Valued.v (u ^ e) := by
        have hbi : u ^ (b i) = (k₁'⁻¹ * N * k₂'⁻¹) i i := by
          rw [← hdiag_eq]; simp
        rw [hbi, Matrix.mul_apply]
        refine Valued.v.map_sum_le fun l _ => ?_
        rw [map_mul, Matrix.mul_apply]
        have h1 : Valued.v (∑ r : Fin m, k₁'⁻¹ i r * N r l) ≤ Valued.v (u ^ e) := by
          refine Valued.v.map_sum_le fun r _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul' ((finiteMaxCompact_inv v hk₁').1 i r)
            (hM₃_max r.succ l.succ)) (by simp)
        exact le_trans (mul_le_mul' h1 ((finiteMaxCompact_inv v hk₂').1 l i)) (by simp)
      rw [val_zpow_uniformizer v hu, val_zpow_uniformizer v hu, WithZero.exp_le_exp] at hv_entry
      omega
    -- Assemble M₃ = liftBlockMat k₁' * diag(u^e, u^{b 0}, ..., u^{b (m-1)}) * liftBlockMat k₂'
    let d₀ : Fin (m + 1) → ℤ := Fin.cases e b
    have hM₃_fac : M₃ = liftBlockMat v k₁' * Matrix.diagonal (fun i => u ^ (d₀ i)) *
        liftBlockMat v k₂' := by
      have hmid : ∀ i j,
          (liftBlockMat v k₁' * Matrix.diagonal (fun r => u ^ (d₀ r))) i j =
            Fin.cases (Fin.cases (u ^ e) (fun _ => 0))
              (fun i' => Fin.cases 0 (fun j' => k₁' i' j' * u ^ (b j'))) i j := by
        intro i j
        rw [Matrix.mul_diagonal]
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp [liftBlockMat, d₀]
          | succ j => simp [liftBlockMat, d₀]
        | succ i =>
          cases j using Fin.cases with
          | zero => simp [liftBlockMat, d₀]
          | succ j => simp [liftBlockMat, d₀]
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [hmid]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp [Fin.sum_univ_succ, liftBlockMat, hM₃_00]
        | succ j =>
          simp [Fin.sum_univ_succ, liftBlockMat, hM₃_row0]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp [Fin.sum_univ_succ, liftBlockMat, hM₃_col0]
        | succ j =>
          have hsub : ∑ x : Fin (m + 1),
              (Fin.cases (0 : v.adicCompletion K) (fun j' => k₁' i j' * u ^ b j') x) *
                liftBlockMat v k₂' x j.succ =
              (k₁' * Matrix.diagonal (fun r => u ^ (b r)) * k₂') i j := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, liftBlockMat]
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_diagonal]
          simp only [Fin.cases_succ]
          rw [hsub, ← hN]
    -- Cycle index 0 to Fin.last m so exponents are Antitone
    let σ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)
    let a : Fin (m + 1) → ℤ := fun i => d₀ (σ i)
    have ha_anti : Antitone a := by
      intro i j hij
      dsimp [a, σ]
      cases j using Fin.lastCases with
      | last =>
        rw [finRotate_last]
        change e ≤ d₀ (finRotate (m + 1) i)
        cases hσi : finRotate (m + 1) i using Fin.cases with
        | zero => exact le_rfl
        | succ r => exact he_le r
      | cast j' =>
        have hcast : ∀ r : Fin m, finRotate (m + 1) r.castSucc = r.succ := fun r => by
          ext
          simp [finRotate_apply]
        have hi_lt : i.1 < m := lt_of_le_of_lt hij j'.2
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq, hcast i', hcast j']
        exact hb_anti (show i' ≤ j' from hij)
    let Q := σ.permMatrix (v.adicCompletion K)
    have hQ : Q ∈ finiteMaxCompact v := permMatrix_mem_finiteMaxCompact v σ
    have hQ_diag : Matrix.diagonal (fun i => u ^ (d₀ i)) =
        Q⁻¹ * Matrix.diagonal (fun i => u ^ (a i)) * Q := by
      have hQinv : Q⁻¹ = σ⁻¹.permMatrix (v.adicCompletion K) := by
        apply Matrix.inv_eq_right_inv
        rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      rw [hQinv]
      ext i j
      dsimp [Q]
      rw [mul_permMatrix_apply, permMatrix_mul_apply]
      by_cases h : i = j
      · subst h
        simp [a]
      · simp [h]
    -- Solve for M from M₃ = (L * D * P₁) * M * (P₂ * R)
    let U₁ := L * D * P₁
    let U₂ := P₂ * R
    have hU₁ : U₁ ∈ finiteMaxCompact v :=
      finiteMaxCompact_mul v (finiteMaxCompact_mul v hL hD) hP₁
    have hU₂ : U₂ ∈ finiteMaxCompact v := finiteMaxCompact_mul v hP₂ hR
    have hM_eq : M = U₁⁻¹ * M₃ * U₂⁻¹ := by
      have h1 : IsUnit U₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hU₁)
      have h2 : IsUnit U₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hU₂)
      have hM₃_eq : M₃ = U₁ * M * U₂ := by
        dsimp [M₃, M₂, M₁, U₁, U₂]
        simp only [Matrix.mul_assoc]
      calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (U₁⁻¹ * U₁) * M * (U₂ * U₂⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2]
        _ = U₁⁻¹ * (U₁ * M * U₂) * U₂⁻¹ := by simp only [Matrix.mul_assoc]
        _ = U₁⁻¹ * M₃ * U₂⁻¹ := by rw [hM₃_eq]
    let K₁ := U₁⁻¹ * liftBlockMat v k₁' * Q⁻¹
    let K₂ := Q * liftBlockMat v k₂' * U₂⁻¹
    have hK₁ : K₁ ∈ finiteMaxCompact v :=
      finiteMaxCompact_mul v
        (finiteMaxCompact_mul v (finiteMaxCompact_inv v hU₁) (liftBlockMat_mem_finiteMaxCompact v hk₁'))
        (finiteMaxCompact_inv v hQ)
    have hK₂ : K₂ ∈ finiteMaxCompact v :=
      finiteMaxCompact_mul v
        (finiteMaxCompact_mul v hQ (liftBlockMat_mem_finiteMaxCompact v hk₂'))
        (finiteMaxCompact_inv v hU₂)
    refine ⟨K₁, hK₁, K₂, hK₂, a, ha_anti, ?_⟩
    rw [hM_eq, hM₃_fac, hQ_diag]
    dsimp [K₁, K₂]
    simp only [Matrix.mul_assoc]

/-- Cauchy-Binet formula for `r × r` submatrices of a product `A * B`. -/
lemma det_submatrix_mul {n r : ℕ} (A B : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (I J : Fin r → Fin n) :
    ((A * B).submatrix I J).det =
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).attach,
        (A.submatrix I (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2)).det *
        (B.submatrix (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) J).det := by
  classical
  -- Expand det ((A * B).submatrix I J) by multilinearity in rows
  have hrow : (A * B).submatrix I J =
      fun a => ∑ k : Fin n, A (I a) k • (fun b => B k (J b)) := by
    ext a b
    simp [Matrix.submatrix, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
  have hml : ((A * B).submatrix I J).det =
      ∑ f : Fin r → Fin n, (∏ a : Fin r, A (I a) (f a)) * (B.submatrix f J).det := by
    change Matrix.detRowAlternating.toMultilinearMap ((A * B).submatrix I J) = _
    rw [hrow, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl
  rw [hml]
  -- Drop non-injective f since B.submatrix f J has duplicate rows
  have hnoninj : ∀ f : Fin r → Fin n, ¬ Function.Injective f →
      (∏ a : Fin r, A (I a) (f a)) * (B.submatrix f J).det = 0 := by
    intro f hni
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨a₁, a₂, hfa, hne⟩ := hni
    have hdet0 : (B.submatrix f J).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext b; simp [Matrix.submatrix, hfa])
    rw [hdet0, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective)
    (fun f _ hne => by by_contra h; exact hne (hnoninj f h))]
  -- Partition injective functions `f : Fin r → Fin n` by their image `S` of card `r`:
  -- each `f` with image `S` is uniquely `fun a => e_S (σ a)` for `σ : Equiv.Perm (Fin r)`.
  let eOf (S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r}) :
      Fin r ↪o Fin n :=
    S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  let mkFun (S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r})
      (σ : Equiv.Perm (Fin r)) : Fin r → Fin n :=
    fun a => eOf S (σ a)
  let block (S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r}) :
      Finset (Fin r → Fin n) :=
    (Finset.univ : Finset (Equiv.Perm (Fin r))).image (mkFun S)
  have hpart : (Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop)) =
      ((Finset.univ : Finset (Fin n)).powersetCard r).attach.biUnion block := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_attach,
      true_and, block, Finset.mem_image]
    constructor
    · intro hf
      let S : Finset (Fin n) := Finset.univ.image f
      have hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
      let Ssub : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r} := ⟨S, hS⟩
      have hmem : ∀ a : Fin r, ∃ b : Fin r, eOf Ssub b = f a := fun a => by
        have hfa : f a ∈ (S : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ a))
        rw [← Finset.range_orderEmbOfFin S (Finset.mem_powersetCard.mp hS).2] at hfa
        exact hfa
      choose σ hσ using hmem
      have hσ_inj : Function.Injective σ := by
        intro a₁ a₂ h12
        apply hf
        rw [← hσ a₁, ← hσ a₂, h12]
      refine ⟨Ssub, Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), ?_⟩
      funext a
      exact hσ a
    · rintro ⟨S, σ, rfl⟩
      exact (eOf S).injective.comp σ.injective
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin n)).powersetCard r).attach : Set _) block := by
    intro S₁ _ S₂ _ hne
    change Disjoint (block S₁) (block S₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨σ₁, -, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨σ₂, -, h12⟩ := Finset.mem_image.mp hf₂
    apply hne
    apply Subtype.ext
    have himg : ∀ (S : {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r})
        (σ : Equiv.Perm (Fin r)), Finset.univ.image (mkFun S σ) = S.1 := fun S σ => by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mkFun]
      constructor
      · rintro ⟨a, rfl⟩
        exact Finset.orderEmbOfFin_mem S.1 _ (σ a)
      · intro hx
        have hx' : x ∈ (S.1 : Set (Fin n)) := Finset.mem_coe.mpr hx
        rw [← Finset.range_orderEmbOfFin S.1 (Finset.mem_powersetCard.mp S.2).2] at hx'
        obtain ⟨b, hb⟩ := hx'
        exact ⟨σ⁻¹ b, by simpa using hb⟩
    rw [← himg S₁ σ₁, ← himg S₂ σ₂, h12]
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hinj_blk : Function.Injective (mkFun S) := by
    intro σ₁ σ₂ h12
    exact Equiv.ext fun a => (eOf S).injective (congrFun h12 a)
  dsimp only [block]
  rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hinj_blk h)]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (∏ a : Fin r, A (I a) (mkFun S σ a)) * (B.submatrix (mkFun S σ) J).det =
        (((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) * ∏ a : Fin r, A (I a) (eOf S (σ a))) *
          (B.submatrix (eOf S) J).det := fun σ => by
    have hperm : (B.submatrix (mkFun S σ) J).det =
        ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) * (B.submatrix (eOf S) J).det := by
      have hsub : B.submatrix (mkFun S σ) J = (B.submatrix (eOf S) J).submatrix σ id := rfl
      rw [hsub, Matrix.det_permute]
    rw [hperm]
    dsimp [mkFun]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply, eOf]

lemma val_minor_mul_le {n r : ℕ} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    {γ₁ γ₂ : WithZero (Multiplicative ℤ)}
    (hA : ∀ I J : Fin r → Fin n, Valued.v ((A.submatrix I J).det) ≤ γ₁)
    (hB : ∀ I J : Fin r → Fin n, Valued.v ((B.submatrix I J).det) ≤ γ₂)
    (I J : Fin r → Fin n) :
    Valued.v (((A * B).submatrix I J).det) ≤ γ₁ * γ₂ := by
  rw [det_submatrix_mul]
  refine Valued.v.map_sum_le fun S _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hA I _) (hB _ J)

lemma val_minor_le_one_of_matInt {n r : ℕ} {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ matInt v n) (I J : Fin r → Fin n) :
    Valued.v ((A.submatrix I J).det) ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valued.v.map_sum_le fun σ _ => ?_
  have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, hsign, one_mul, map_prod]
  exact Finset.prod_le_one' fun i _ => hA (I (σ i)) (J i)

/-- Minor valuation bound for a diagonal matrix `diag(u^{a_0}, ..., u^{a_{n-1}})` with `Antitone a`:
every `r × r` minor has valuation `≤ exp(-(a_{n-r} + ... + a_{n-1}))`, and equality is attained. -/
lemma val_minor_diag_le {n r : ℕ} (hr : r ≤ n) {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (a : Fin n → ℤ) (ha : Antitone a)
    (I J : Fin r → Fin n) :
    Valued.v (((Matrix.diagonal (fun i => u ^ (a i))).submatrix I J).det) ≤
      WithZero.exp (-(∑ k : Fin r, a ⟨n - r + k.1, by omega⟩)) := by
  classical
  let D := Matrix.diagonal (fun i => u ^ (a i))
  by_cases hinj : Function.Injective J
  swap
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨k₁, k₂, hJk, hne⟩ := hinj
    have hdet0 : (D.submatrix I J).det = 0 := by
      rw [← Matrix.det_transpose]
      exact Matrix.det_zero_of_row_eq hne (by ext b; simp [Matrix.transpose_apply, Matrix.submatrix, hJk])
    rw [hdet0, map_zero]
    exact zero_le
  rw [Matrix.det_apply]
  refine Valued.v.map_sum_le fun σ _ => ?_
  have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, hsign, one_mul, map_prod, Matrix.submatrix_apply]
  change ∏ x : Fin r, Valued.v (D (I (σ x)) (J x)) ≤ _
  by_cases hall : ∀ k : Fin r, I (σ k) = J k
  · have hprod : ∏ k : Fin r, Valued.v (D (I (σ k)) (J k)) =
        WithZero.exp (-(∑ k : Fin r, a (J k))) := by
      have hterm : ∀ k : Fin r, Valued.v (D (I (σ k)) (J k)) = WithZero.exp (-a (J k)) := fun k => by
        rw [hall k]
        simp [D, val_zpow_uniformizer v hu]
      simp_rw [hterm]
      have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → ℤ),
          ∏ k ∈ s, WithZero.exp (f k) = WithZero.exp (∑ k ∈ s, f k) := fun s f => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
      rw [hsum, Finset.sum_neg_distrib]
    rw [hprod, WithZero.exp_le_exp]
    have hcard : (Finset.univ.image J).card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e := (Finset.univ.image J).orderEmbOfFin hcard
    have hsum_eq : ∑ k : Fin r, a (J k) = ∑ k : Fin r, a (e k) := by
      rw [← Finset.sum_image (f := a) (fun x _ y _ h => hinj h)]
      symm
      rw [← Finset.sum_image (f := a) (fun x _ y _ h => e.injective h)]
      congr 1
      ext x
      simp [e, Finset.mem_image]
    rw [hsum_eq]
    have hle_sum : ∑ k : Fin r, a ⟨n - r + k.1, by omega⟩ ≤ ∑ k : Fin r, a (e k) := by
      refine Finset.sum_le_sum fun k _ => ha ?_
      change (e k).1 ≤ n - r + k.1
      have hgap : ∀ j : Fin r, (e j).1 + (r - 1 - j.1) ≤ n - 1 := by
        intro j
        have hstep : ∀ d : ℕ, (hd : j.1 + d < r) → (e j).1 + d ≤ (e ⟨j.1 + d, hd⟩).1 := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have h1 := ihd (by omega)
            have h2 : (e ⟨j.1 + d, by omega⟩).1 < (e ⟨j.1 + (d + 1), hd⟩).1 :=
              e.strictMono (by show j.1 + d < j.1 + (d + 1); omega)
            omega
        have hlast := hstep (r - 1 - j.1) (by omega)
        have hlt : (e ⟨j.1 + (r - 1 - j.1), by omega⟩).1 < n := (e _).2
        omega
      have hk := hgap k
      omega
    omega
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have h0 : D (I (σ k)) (J k) = 0 := Matrix.diagonal_apply_ne _ hk
    have hprod0 : ∏ j : Fin r, Valued.v (D (I (σ j)) (J j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0, map_zero])
    rw [hprod0]
    exact zero_le

lemma val_minor_diag_attained {n r : ℕ} (hr : r ≤ n) {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (a : Fin n → ℤ) :
    let idx : Fin r → Fin n := fun k => ⟨n - r + k.1, by omega⟩
    Valued.v (((Matrix.diagonal (fun i => u ^ (a i))).submatrix idx idx).det) =
      WithZero.exp (-(∑ k : Fin r, a (idx k))) := by
  intro idx
  have hsub : (Matrix.diagonal (fun i => u ^ (a i))).submatrix idx idx =
      Matrix.diagonal (fun k : Fin r => u ^ (a (idx k))) := by
    ext j k
    by_cases h : j = k
    · subst h; simp [Matrix.submatrix, Matrix.diagonal_apply]
    · have hne : idx j ≠ idx k := fun he => h (Fin.ext (by
        have := congrArg Fin.val he; dsimp [idx] at this; omega))
      simp [Matrix.submatrix, Matrix.diagonal_apply, h, hne]
  rw [hsub, Matrix.det_diagonal, map_prod]
  have hterm : ∀ k : Fin r, Valued.v (u ^ (a (idx k))) = WithZero.exp (-a (idx k)) := fun k =>
    val_zpow_uniformizer v hu (a (idx k))
  simp_rw [hterm]
  have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → ℤ),
      ∏ k ∈ s, WithZero.exp (f k) = WithZero.exp (∑ k ∈ s, f k) := fun s f => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
  rw [hsum, Finset.sum_neg_distrib]

/-- Uniqueness of Smith Normal Form exponents. -/
lemma snf_unique {n : ℕ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {a b : Fin n → ℤ} (ha : Antitone a) (hb : Antitone b)
    {k₁ k₂ k₁' k₂' : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hk₁' : k₁' ∈ finiteMaxCompact v) (hk₂' : k₂' ∈ finiteMaxCompact v)
    (heq : k₁ * Matrix.diagonal (fun i => u ^ (a i)) * k₂ =
      k₁' * Matrix.diagonal (fun i => u ^ (b i)) * k₂') :
    a = b := by
  let Da := Matrix.diagonal (fun i => u ^ (a i))
  let Db := Matrix.diagonal (fun i => u ^ (b i))
  have hsum_le : ∀ (x y : Fin n → ℤ), Antitone x → Antitone y →
      (∃ u₁ ∈ finiteMaxCompact v, ∃ u₂ ∈ finiteMaxCompact v,
        Matrix.diagonal (fun i => u ^ (x i)) = u₁ * Matrix.diagonal (fun i => u ^ (y i)) * u₂) →
      ∀ r : ℕ, (hr : r ≤ n) →
        ∑ k : Fin r, y ⟨n - r + k.1, by omega⟩ ≤ ∑ k : Fin r, x ⟨n - r + k.1, by omega⟩ := by
    rintro x y _ hy ⟨u₁, hu₁, u₂, hu₂, hxy⟩ r hr
    let idx : Fin r → Fin n := fun k => ⟨n - r + k.1, by omega⟩
    have h1 := val_minor_diag_attained v hr hu x
    have h2 : Valued.v (((u₁ * Matrix.diagonal (fun i => u ^ (y i)) * u₂).submatrix idx idx).det) ≤
        WithZero.exp (-(∑ k : Fin r, y (idx k))) := by
      have hleft : ∀ I J : Fin r → Fin n,
          Valued.v (((u₁ * Matrix.diagonal (fun i => u ^ (y i))).submatrix I J).det) ≤
            1 * WithZero.exp (-(∑ k : Fin r, y (idx k))) := fun I J =>
        val_minor_mul_le v (val_minor_le_one_of_matInt v hu₁.1) (val_minor_diag_le v hr hu y hy) I J
      have hright := val_minor_mul_le v hleft (val_minor_le_one_of_matInt v hu₂.1) idx idx
      simpa using hright
    rw [← hxy] at h2
    rw [h1, WithZero.exp_le_exp] at h2
    exact neg_le_neg_iff.mp h2
  have hab : Da = (k₁⁻¹ * k₁') * Db * (k₂' * k₂⁻¹) := by
    have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
    have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
    calc Da = 1 * Da * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (k₁⁻¹ * k₁) * Da * (k₂ * k₂⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2]
      _ = k₁⁻¹ * (k₁ * Da * k₂) * k₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = k₁⁻¹ * (k₁' * Db * k₂') * k₂⁻¹ := by rw [heq]
      _ = (k₁⁻¹ * k₁') * Db * (k₂' * k₂⁻¹) := by simp only [Matrix.mul_assoc]
  have hba : Db = (k₁'⁻¹ * k₁) * Da * (k₂ * k₂'⁻¹) := by
    have h1 : IsUnit k₁'.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁')
    have h2 : IsUnit k₂'.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂')
    calc Db = 1 * Db * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (k₁'⁻¹ * k₁') * Db * (k₂' * k₂'⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2]
      _ = k₁'⁻¹ * (k₁' * Db * k₂') * k₂'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = k₁'⁻¹ * (k₁ * Da * k₂) * k₂'⁻¹ := by rw [heq]
      _ = (k₁'⁻¹ * k₁) * Da * (k₂ * k₂'⁻¹) := by simp only [Matrix.mul_assoc]
  have hsum_eq : ∀ r : ℕ, (hr : r ≤ n) →
      ∑ k : Fin r, a ⟨n - r + k.1, by omega⟩ = ∑ k : Fin r, b ⟨n - r + k.1, by omega⟩ := fun r hr =>
    le_antisymm
      (hsum_le b a hb ha ⟨k₁'⁻¹ * k₁, finiteMaxCompact_mul v (finiteMaxCompact_inv v hk₁') hk₁,
        k₂ * k₂'⁻¹, finiteMaxCompact_mul v hk₂ (finiteMaxCompact_inv v hk₂'), hba⟩ r hr)
      (hsum_le a b ha hb ⟨k₁⁻¹ * k₁', finiteMaxCompact_mul v (finiteMaxCompact_inv v hk₁) hk₁',
        k₂' * k₂⁻¹, finiteMaxCompact_mul v hk₂' (finiteMaxCompact_inv v hk₂), hab⟩ r hr)
  ext i
  have h1 := hsum_eq (n - i.1) (by omega)
  have h2 := hsum_eq (n - i.1 - 1) (by omega)
  have hsplit : ∀ f : Fin n → ℤ,
      ∑ k : Fin (n - i.1), f ⟨n - (n - i.1) + k.1, by omega⟩ =
        f i + ∑ k : Fin (n - i.1 - 1), f ⟨n - (n - i.1 - 1) + k.1, by omega⟩ := fun f => by
    have hlen : n - i.1 = (n - i.1 - 1) + 1 := by omega
    let e : Fin ((n - i.1 - 1) + 1) ≃ Fin (n - i.1) := finCongr hlen.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    congr 1
    · congr 1; ext; dsimp [e]; omega
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; ext; dsimp [e]; omega
  rw [hsplit a, hsplit b, h2] at h1
  omega

/-- Left multiplication by an invertible matrix `r` on `M_n(K_v)` as a continuous additive equiv. -/
def leftMulAddEquiv {n : ℕ} (r : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hr : r.det ≠ 0) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) ≃ₜ+ Matrix (Fin n) (Fin n) (v.adicCompletion K) where
  toFun X := r * X
  invFun X := r⁻¹ * X
  left_inv X := by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), Matrix.one_mul]
  right_inv X := by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr), Matrix.one_mul]
  map_add' X Y := Matrix.mul_add r X Y
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => by
    simp_rw [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply k))
  continuous_invFun := continuous_pi fun i => continuous_pi fun j => by
    simp_rw [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_apply j).comp (continuous_apply k))

lemma isAddHaarMeasure_map_addEquiv {n : ℕ}
    [MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    [BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    (μ : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    [μ.IsAddHaarMeasure]
    (φ : Matrix (Fin n) (Fin n) (v.adicCompletion K) ≃ₜ+
      Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    (Measure.map φ μ).IsAddHaarMeasure := by
  have hmeas : Measurable φ := φ.continuous.measurable
  have _ : (Measure.map φ μ).IsAddLeftInvariant := ⟨fun y => by
    rw [Measure.map_map (continuous_const_add y).measurable hmeas]
    have hcomp : ((y + ·) ∘ φ) = φ ∘ (φ.symm y + ·) := by
      ext X; simp [map_add]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_add (φ.symm y)).measurable,
      MeasureTheory.map_add_left_eq_self]⟩
  have _ : (Measure.map φ μ).IsOpenPosMeasure := ⟨fun U hU hne => by
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact ((hU.preimage φ.continuous).measure_pos μ
      (let ⟨x, hx⟩ := hne; ⟨φ.symm x, by show φ (φ.symm x) ∈ U; rw [φ.apply_symm_apply]; exact hx⟩)).ne'⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.map φ μ) := ⟨fun K hK => by
    rw [Measure.map_apply hmeas hK.isClosed.measurableSet]
    have hpre : φ ⁻¹' K = φ.symm '' K := by
      ext x; constructor
      · intro hx; exact ⟨φ x, hx, φ.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; show φ (φ.symm y) ∈ K; rw [φ.apply_symm_apply]; exact hy
    rw [hpre]
    exact (hK.image φ.symm.continuous).measure_lt_top⟩
  exact ⟨⟩

/-- Left multiplication by any `r ∈ finiteSlab v` preserves the Haar measure of `finiteMaxCompact v`. -/
lemma mu_leftMul_finiteMaxCompact {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    [BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    (μ : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    [μ.IsAddHaarMeasure]
    {r : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hr : r ∈ finiteSlab v) :
    μ ((r * ·) '' finiteMaxCompact v) = μ (finiteMaxCompact v) := by
  let _ : LocallyCompactSpace (v.adicCompletion K) := locallyCompactSpace_adicCompletion v
  have hr_det : r.det ≠ 0 := by
    intro h0; have h1 := hr; rw [finiteSlab, Set.mem_ofPred_eq, h0, map_zero] at h1
    exact zero_ne_one h1
  let sf (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hA : A.det ≠ 0) : NNReal :=
    have _ := isAddHaarMeasure_map_addEquiv v μ (leftMulAddEquiv v A hA)
    Measure.addHaarScalarFactor (Measure.map (leftMulAddEquiv v A hA) μ) μ
  have hsf_clopen : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hA : A.det ≠ 0)
      (S : Set (Matrix (Fin n) (Fin n) (v.adicCompletion K))),
      IsOpen S → IsCompact S →
      (μ (leftMulAddEquiv v A hA ⁻¹' S)).toReal = (sf A hA : ℝ) * (μ S).toReal := by
    intro A hA S hSo hSc
    have _ := isAddHaarMeasure_map_addEquiv v μ (leftMulAddEquiv v A hA)
    have hclopen : IsClopen S := ⟨hSc.isClosed, hSo⟩
    have hf_cont : Continuous (S.indicator (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℝ)) :=
      continuous_const.indicator (by rw [hclopen.frontier_eq]; exact fun _ hx => hx.elim)
    have hf_supp : HasCompactSupport (S.indicator (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact hSc (fun x hx => by
        simpa [Function.mem_support] using hx)
    have hint := Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport
      (Measure.map (leftMulAddEquiv v A hA) μ) μ hf_cont hf_supp
    rw [integral_indicator_one hSo.measurableSet, integral_indicator_one hSo.measurableSet] at hint
    simp only [Measure.real, Measure.smul_apply] at hint
    have hmeas : Measurable (leftMulAddEquiv v A hA) := (leftMulAddEquiv v A hA).continuous.measurable
    rw [Measure.map_apply hmeas hSo.measurableSet,
      ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at hint
    exact hint
  have hsf_congr : ∀ {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
      (hA : A.det ≠ 0) (hB : B.det ≠ 0), A = B → sf A hA = sf B hB := by
    rintro A _ hA hB rfl; rfl
  have hpos_matInt : 0 < (μ (matInt v n)).toReal :=
    ENNReal.toReal_pos
      ((isOpen_matInt v n).measure_pos μ ⟨0, fun _ _ => by simp⟩).ne'
      (isCompact_matInt v n).measure_lt_top.ne
  have hsf_mul : ∀ (A B : Matrix (Fin n) (Fin n) (v.adicCompletion K))
      (hA : A.det ≠ 0) (hB : B.det ≠ 0),
      sf (A * B) (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB) = sf A hA * sf B hB := by
    intro A B hA hB
    have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
    let S := matInt v n
    let S' := leftMulAddEquiv v A hA ⁻¹' S
    have hS'o : IsOpen S' := (isOpen_matInt v n).preimage (leftMulAddEquiv v A hA).continuous
    have hS'c : IsCompact S' := by
      have heq : S' = (leftMulAddEquiv v A hA).symm '' S := by
        ext X; constructor
        · intro hX; exact ⟨A * X, hX, (leftMulAddEquiv v A hA).symm_apply_apply X⟩
        · rintro ⟨Y, hY, rfl⟩
          show leftMulAddEquiv v A hA ((leftMulAddEquiv v A hA).symm Y) ∈ S
          rw [(leftMulAddEquiv v A hA).apply_symm_apply]; exact hY
      rw [heq]
      exact (isCompact_matInt v n).image (leftMulAddEquiv v A hA).symm.continuous
    have hpre : leftMulAddEquiv v (A * B) hAB ⁻¹' S = leftMulAddEquiv v B hB ⁻¹' S' := by
      ext X
      change (A * B) * X ∈ S ↔ A * (B * X) ∈ S
      rw [Matrix.mul_assoc]
    have h1 := hsf_clopen (A * B) hAB S (isOpen_matInt v n) (isCompact_matInt v n)
    have h2 := hsf_clopen B hB S' hS'o hS'c
    have h3 := hsf_clopen A hA S (isOpen_matInt v n) (isCompact_matInt v n)
    rw [hpre, h2, h3] at h1
    have hR : (sf (A * B) hAB : ℝ) = (sf A hA : ℝ) * (sf B hB : ℝ) := by nlinarith
    exact NNReal.coe_injective (by simpa [NNReal.coe_mul] using hR)
  have hsf_one : sf 1 (by simp) = 1 := by
    have h1 := hsf_clopen 1 (by simp) (matInt v n) (isOpen_matInt v n) (isCompact_matInt v n)
    have hpre : leftMulAddEquiv v (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (by simp) ⁻¹'
        matInt v n = matInt v n := by
      ext X; simp [leftMulAddEquiv]
    rw [hpre] at h1
    have hR : (sf 1 (by simp) : ℝ) = 1 := by nlinarith
    exact NNReal.coe_injective hR
  have hsf_inv : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hA : A.det ≠ 0),
      sf A⁻¹ (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA) =
        (sf A hA)⁻¹ := by
    intro A hA
    have hAi : (A⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA
    have hprod := hsf_mul A A⁻¹ hA hAi
    have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
    have h1 : sf (A * A⁻¹) (by rw [Matrix.det_mul]; exact mul_ne_zero hA hAi) = 1 := by
      convert hsf_one using 2
    rw [h1] at hprod
    exact eq_inv_of_mul_eq_one_right hprod.symm
  have hsf_Kmax : ∀ (k : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hk : k ∈ finiteMaxCompact v),
      sf k (finiteMaxCompact_det_ne_zero v hk) = 1 := by
    intro k hk
    have hk_det := finiteMaxCompact_det_ne_zero v hk
    have hpre : leftMulAddEquiv v k hk_det ⁻¹' matInt v n = matInt v n := by
      ext X
      change k * X ∈ matInt v n ↔ X ∈ matInt v n
      constructor
      · intro hX
        have heq : X = k⁻¹ * (k * X) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk_det),
            Matrix.one_mul]
        rw [heq]
        exact matInt_mul v (finiteMaxCompact_inv v hk).1 hX
      · intro hX
        exact matInt_mul v hk.1 hX
    have heq := hsf_clopen k hk_det (matInt v n) (isOpen_matInt v n) (isCompact_matInt v n)
    rw [hpre] at heq
    have hsfR : (sf k hk_det : ℝ) = 1 := by nlinarith
    exact NNReal.coe_injective hsfR
  -- Apply SNF to r ∈ finiteSlab v
  obtain ⟨u, hu⟩ := exists_uniformizer v
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨k₁, hk₁, k₂, hk₂, a, -, hr_eq⟩ := exists_smith_normal_form v hu n r hr_det
  have hsum_a : ∑ i : Fin n, a i = 0 := by
    have hdet : Valued.v r.det = WithZero.exp (-(∑ i : Fin n, a i)) := by
      rw [hr_eq, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
        Matrix.det_diagonal, map_prod]
      have hterm : ∀ i : Fin n, Valued.v (u ^ (a i)) = WithZero.exp (-a i) := fun i => by
        simp [map_zpow₀, hu, ← WithZero.exp_zsmul]
      simp_rw [hterm]
      have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
          ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
      rw [hsum, Finset.sum_neg_distrib]
    have h1 : Valued.v r.det = WithZero.exp (0 : ℤ) := hr
    rw [hdet] at h1
    have h0 := WithZero.exp_injective h1
    omega
  -- Compute sf of diagonal matrix diag(u^{a i}) = sf(D₀)^(∑ a i) = 1
  let i0 : Fin n := ⟨0, by omega⟩
  let D0 : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.diagonal (fun j => if j = i0 then u else 1)
  have hD0_det : D0.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simpa using hu0
    · intro j _ hj; simp [hj]
    · simp
  have hsf_diag_single : ∀ (i : Fin n) (e : ℤ),
      sf (Matrix.diagonal (fun j => if j = i then u ^ e else 1))
        (by rw [Matrix.det_diagonal, Finset.prod_eq_single i]
            · simp [zpow_ne_zero e hu0]
            · intro j _ hj; simp [hj]
            · simp) = (sf D0 hD0_det) ^ e := by
    intro i e
    -- First show sf(diag_i(u)) = sf(D0) by permutation conjugation
    let Di : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
      Matrix.diagonal (fun j => if j = i then u else 1)
    have hDi_det : Di.det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single i]
      · simpa using hu0
      · intro j _ hj; simp [hj]
      · simp
    have hsf_Di : sf Di hDi_det = sf D0 hD0_det := by
      let P := (Equiv.swap i0 i).permMatrix (v.adicCompletion K)
      have hP : P ∈ finiteMaxCompact v := permMatrix_mem_finiteMaxCompact v _
      have hP_det := finiteMaxCompact_det_ne_zero v hP
      have hconj : Di = P * D0 * P⁻¹ := by
        have hPinv : P⁻¹ = P := by
          apply Matrix.inv_eq_right_inv
          rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
        rw [hPinv]
        ext a b
        dsimp [Di, D0, P]
        rw [mul_permMatrix_apply, permMatrix_mul_apply]
        have hsw : (Equiv.swap i0 i)⁻¹ b = Equiv.swap i0 i b := rfl
        rw [hsw]
        by_cases hab : a = b
        · subst hab
          by_cases ha : a = i
          · subst ha; simp
          · have hne : Equiv.swap i0 i a ≠ i0 := by
              intro h; exact ha (by simpa using congrArg (Equiv.swap i0 i) h)
            simp [ha, hne]
        · have hne : Equiv.swap i0 i a ≠ Equiv.swap i0 i b := fun h => hab ((Equiv.swap i0 i).injective h)
          simp [hab, hne]
      have h1 := hsf_mul (P * D0) P⁻¹ (by rw [Matrix.det_mul]; exact mul_ne_zero hP_det hD0_det)
        (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hP_det)
      rw [hsf_mul P D0 hP_det hD0_det, hsf_inv P hP_det, hsf_Kmax P hP] at h1
      simpa [hconj] using h1
    have hpow_nat : ∀ k : ℕ,
        sf (Matrix.diagonal (fun j => if j = i then u ^ k else 1))
          (by rw [Matrix.det_diagonal, Finset.prod_eq_single i]
              · simp [pow_ne_zero k hu0]
              · intro j _ hj; simp [hj]
              · simp) = (sf Di hDi_det) ^ k := by
      intro k
      induction k with
      | zero =>
        have h1 : Matrix.diagonal (fun j : Fin n => if j = i then u ^ 0 else 1) = 1 := by
          ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
        simpa [h1] using hsf_one
      | succ k ihk =>
        have hmul : Matrix.diagonal (fun j : Fin n => if j = i then u ^ (k + 1) else 1) =
            Matrix.diagonal (fun j : Fin n => if j = i then u ^ k else 1) * Di := by
          ext a b
          rw [Matrix.diagonal_mul_diagonal]
          by_cases h : a = b
          · subst h; by_cases ha : a = i <;> simp [ha, pow_succ]
          · simp [h]
        have hk_det : (Matrix.diagonal (fun j : Fin n => if j = i then u ^ k else 1)).det ≠ 0 := by
          rw [Matrix.det_diagonal, Finset.prod_eq_single i]
          · simp [pow_ne_zero k hu0]
          · intro j _ hj; simp [hj]
          · simp
        have hstep := hsf_mul _ Di hk_det hDi_det
        rw [ihk, ← pow_succ] at hstep
        simpa [hmul] using hstep
    cases e with
    | ofNat k =>
      rw [← hsf_Di]
      simpa using hpow_nat k
    | negSucc k =>
      have hinv_eq : (Matrix.diagonal (fun j : Fin n => if j = i then u ^ (k + 1) else 1))⁻¹ =
          Matrix.diagonal (fun j => if j = i then u ^ Int.negSucc k else 1) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases h : a = b
        · subst h
          by_cases ha : a = i
          · subst ha; simp [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero (k + 1) hu0)]
          · simp [ha]
        · simp [h]
      have hk_det : (Matrix.diagonal (fun j : Fin n => if j = i then u ^ (k + 1) else 1)).det ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_eq_single i]
        · simp [pow_ne_zero (k + 1) hu0]
        · intro j _ hj; simp [hj]
        · simp
      have hi := hsf_inv _ hk_det
      rw [hpow_nat (k + 1), hsf_Di] at hi
      have hi' : sf (Matrix.diagonal (fun j => if j = i then u ^ Int.negSucc k else 1))
          (by rw [Matrix.det_diagonal, Finset.prod_eq_single i]
              · simp [hu0]
              · intro j _ hj; simp [hj]
              · simp) = (sf D0 hD0_det ^ (k + 1))⁻¹ :=
        (hsf_congr _ _ hinv_eq.symm).trans hi
      simpa [zpow_negSucc] using hi'
  have hsf_diag_all : ∀ s : Finset (Fin n),
      sf (Matrix.diagonal (fun j => if j ∈ s then u ^ (a j) else 1))
        (by rw [Matrix.det_diagonal]
            exact Finset.prod_ne_zero_iff.mpr fun j _ => by
              split_ifs; exact zpow_ne_zero _ hu0; exact one_ne_zero) =
        (sf D0 hD0_det) ^ (∑ j ∈ s, a j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : Matrix.diagonal (fun j : Fin n => if j ∈ (∅ : Finset (Fin n)) then u ^ (a j) else 1) = 1 := by
        ext x y; by_cases h : x = y <;> simp [Matrix.one_apply, h]
      simpa [h1] using hsf_one
    | insert x s hx ihs =>
      have hmul : Matrix.diagonal (fun j : Fin n => if j ∈ insert x s then u ^ (a j) else 1) =
          Matrix.diagonal (fun j : Fin n => if j = x then u ^ (a x) else 1) *
            Matrix.diagonal (fun j : Fin n => if j ∈ s then u ^ (a j) else 1) := by
        ext p q
        rw [Matrix.diagonal_mul_diagonal]
        by_cases hpq : p = q
        · subst hpq
          by_cases hpx : p = x
          · subst hpx; simp [hx]
          · simp [hpx]
        · simp [hpq]
      have hx_det : (Matrix.diagonal (fun j : Fin n => if j = x then u ^ (a x) else 1)).det ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_eq_single x]
        · simp [zpow_ne_zero _ hu0]
        · intro j _ hj; simp [hj]
        · simp
      have hs_det : (Matrix.diagonal (fun j : Fin n => if j ∈ s then u ^ (a j) else 1)).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun j _ => by
          split_ifs; exact zpow_ne_zero _ hu0; exact one_ne_zero
      have hsf_pos : sf D0 hD0_det ≠ 0 := by
        have _ := isAddHaarMeasure_map_addEquiv v μ (leftMulAddEquiv v D0 hD0_det)
        exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ μ).ne'
      have hstep := hsf_mul _ _ hx_det hs_det
      rw [hsf_diag_single x (a x), ihs, ← zpow_add₀ hsf_pos, ← Finset.sum_insert hx] at hstep
      exact (hsf_congr _ _ hmul).trans hstep
  have hD_det : (Matrix.diagonal (fun i : Fin n => u ^ (a i))).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hu0
  have hsf_D : sf (Matrix.diagonal (fun i => u ^ (a i))) hD_det = 1 := by
    have h := hsf_diag_all Finset.univ
    rw [hsum_a, zpow_zero] at h
    simpa using h
  have hsf_r : sf r hr_det = 1 := by
    have hk₁_det := finiteMaxCompact_det_ne_zero v hk₁
    have hk₂_det := finiteMaxCompact_det_ne_zero v hk₂
    have h1 := hsf_mul (k₁ * Matrix.diagonal (fun i => u ^ (a i))) k₂
      (by rw [Matrix.det_mul]; exact mul_ne_zero hk₁_det hD_det) hk₂_det
    rw [hsf_mul k₁ _ hk₁_det hD_det, hsf_Kmax k₁ hk₁, hsf_D, hsf_Kmax k₂ hk₂, one_mul, one_mul] at h1
    simpa [hr_eq] using h1
  have hri_det : (r⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hr_det
  have hsf_ri : sf r⁻¹ hri_det = 1 := by rw [hsf_inv r hr_det, hsf_r, inv_one]
  have hpre : leftMulAddEquiv v r⁻¹ hri_det ⁻¹' finiteMaxCompact v =
      (r * ·) '' finiteMaxCompact v := by
    ext X
    change r⁻¹ * X ∈ finiteMaxCompact v ↔ X ∈ (r * ·) '' finiteMaxCompact v
    constructor
    · intro hX
      refine ⟨r⁻¹ * X, hX, ?_⟩
      dsimp only
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr_det), Matrix.one_mul]
    · rintro ⟨Y, hY, rfl⟩
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr_det), Matrix.one_mul]
      exact hY
  have htoReal := hsf_clopen r⁻¹ hri_det (finiteMaxCompact v)
    (isOpen_finiteMaxCompact v n) (isCompact_finiteMaxCompact v n)
  rw [hpre, hsf_ri, NNReal.coe_one, one_mul] at htoReal
  have hfin1 : μ ((r * ·) '' finiteMaxCompact v) ≠ ⊤ := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) (v.adicCompletion K) => r * X) :=
      (leftMulAddEquiv v r hr_det).continuous
    exact ((isCompact_finiteMaxCompact v n).image hcont).measure_lt_top.ne
  have hfin2 : μ (finiteMaxCompact v) ≠ ⊤ := (isCompact_finiteMaxCompact v n).measure_lt_top.ne
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp htoReal

end MatrixAndSNF

section HermiteNormalForm

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- Canonical choice of representatives of `𝒪_v / u^k 𝒪_v` of cardinality `q^k`, with `S 0 = {0}`. -/
def modPowReps {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    Finset (v.adicCompletion K) :=
  (exists_mod_pow_reps v hu k).choose

lemma modPowReps_card {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    (modPowReps v hu k).card = (Ideal.absNorm v.asIdeal) ^ k :=
  (exists_mod_pow_reps v hu k).choose_spec.1

lemma modPowReps_le_one {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {k : ℕ} {s : v.adicCompletion K} (hs : s ∈ modPowReps v hu k) :
    Valued.v s ≤ 1 :=
  (exists_mod_pow_reps v hu k).choose_spec.2.1 s hs

lemma modPowReps_cover {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (k : ℕ) {x : v.adicCompletion K} (hx : Valued.v x ≤ 1) :
    ∃ s ∈ modPowReps v hu k, Valued.v (x - s) ≤ WithZero.exp (-(k : ℤ)) :=
  (exists_mod_pow_reps v hu k).choose_spec.2.2.1 x hx

lemma modPowReps_unique {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {k : ℕ} {s t : v.adicCompletion K}
    (hs : s ∈ modPowReps v hu k) (ht : t ∈ modPowReps v hu k)
    (hle : Valued.v (s - t) ≤ WithZero.exp (-(k : ℤ))) : s = t :=
  (exists_mod_pow_reps v hu k).choose_spec.2.2.2 s hs t ht hle

/-- Diagonal exponent tuples `e : Fin n → ℕ` summing to `N`. -/
def hnfExponents (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)).filter (fun e => ∑ i, e i = N)

lemma hnfExponents_card_le (n N : ℕ) : (hnfExponents n N).card ≤ (N + 1) ^ n := by
  calc (hnfExponents n N).card
      ≤ (Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)).card := Finset.card_filter_le _ _
    _ = ∏ _ : Fin n, (Finset.range (N + 1)).card := Fintype.card_piFinset _
    _ = (N + 1) ^ n := by simp

/-- Upper-triangular HNF matrices with fixed diagonal exponents `e`. -/
def hnfFiber {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (e : Fin n → ℕ) :
    Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (Fintype.piFinset fun i : Fin n =>
    Fintype.piFinset fun j : Fin n =>
      if i < j then modPowReps v hu (e i)
      else if i = j then {u ^ (e i)}
      else {0}).map Matrix.of.toEmbedding

lemma mem_hnfFiber_iff {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} {e : Fin n → ℕ} {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} :
    B ∈ hnfFiber v hu e ↔
      (∀ i : Fin n, B i i = u ^ (e i)) ∧
      (∀ i j : Fin n, j < i → B i j = 0) ∧
      (∀ i j : Fin n, i < j → B i j ∈ modPowReps v hu (e i)) := by
  simp only [hnfFiber, Finset.mem_map, Equiv.toEmbedding_apply, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => ?_, fun i j hji => ?_, fun i j hij => ?_⟩
    · have hi := hf i i
      simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton] at hi
      exact hi
    · have hij := hf i j
      have h1 : ¬ (i < j) := not_lt.mpr hji.le
      have h2 : i ≠ j := ne_of_gt hji
      simp only [h1, h2, ↓reduceIte, Finset.mem_singleton] at hij
      exact hij
    · have hij' := hf i j
      simp only [hij, ↓reduceIte] at hij'
      exact hij'
  · rintro ⟨hdiag, hlow, hup⟩
    refine ⟨Matrix.of.symm B, fun i j => ?_, Equiv.apply_symm_apply _ B⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceIte]; exact hup i j hij
    · simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton]; exact hdiag i
    · have h1 : ¬ (i < j) := not_lt.mpr hji.le
      have h2 : i ≠ j := ne_of_gt hji
      simp only [h1, h2, ↓reduceIte, Finset.mem_singleton]; exact hlow i j hji

lemma hnfFiber_card_le {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n N : ℕ} {e : Fin n → ℕ} (he : ∑ i, e i = N) :
    (hnfFiber v hu e).card ≤ (Ideal.absNorm v.asIdeal) ^ ((n - 1) * N) := by
  let q := Ideal.absNorm v.asIdeal
  have hq_pos : 1 ≤ q :=
    Nat.one_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  have hcard : (hnfFiber v hu e).card =
      ∏ i : Fin n, ∏ j : Fin n, if i < j then q ^ (e i) else 1 := by
    simp only [hnfFiber, Finset.card_map, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact modPowReps_card v hu (e i)
    · simp
    · simp
  rw [hcard]
  have hrow : ∀ i : Fin n,
      (∏ j : Fin n, if i < j then q ^ (e i) else 1) ≤ q ^ ((n - 1) * e i) := fun i => by
    have hcnt : (Finset.univ.filter fun j : Fin n => i < j).card ≤ n - 1 := by
      have hsub : (Finset.univ.filter fun j : Fin n => i < j) ⊆ Finset.univ.erase i := fun j hj => by
        rw [Finset.mem_filter] at hj
        exact Finset.mem_erase.mpr ⟨ne_of_gt hj.2, Finset.mem_univ j⟩
      calc (Finset.univ.filter fun j : Fin n => i < j).card
          ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    have hprod_eq : (∏ j : Fin n, if i < j then q ^ (e i) else 1) =
        (q ^ (e i)) ^ (Finset.univ.filter fun j : Fin n => i < j).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [hprod_eq, ← pow_mul, mul_comm (e i)]
    exact Nat.pow_le_pow_right hq_pos (Nat.mul_le_mul_right (e i) hcnt)
  calc ∏ i : Fin n, ∏ j : Fin n, (if i < j then q ^ (e i) else 1)
      ≤ ∏ i : Fin n, q ^ ((n - 1) * e i) := Finset.prod_le_prod' fun i _ => hrow i
    _ = q ^ (∑ i : Fin n, (n - 1) * e i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = q ^ ((n - 1) * N) := by rw [← Finset.mul_sum, he]

open Classical in
/-- The finite set `U_N` of all Hermite Normal Form matrices of determinant valuation `exp(-N)`. -/
def hnfSet {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (n N : ℕ) :
    Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (hnfExponents n N).biUnion (hnfFiber v hu)

lemma hnfSet_card_le {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (n N : ℕ) :
    (hnfSet v hu n N).card ≤ (N + 1) ^ n * (Ideal.absNorm v.asIdeal) ^ ((n - 1) * N) := by
  classical
  calc (hnfSet v hu n N).card
      ≤ ∑ e ∈ hnfExponents n N, (hnfFiber v hu e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ hnfExponents n N, (Ideal.absNorm v.asIdeal) ^ ((n - 1) * N) :=
        Finset.sum_le_sum fun e he => hnfFiber_card_le v hu (Finset.mem_filter.mp he).2
    _ = (hnfExponents n N).card * (Ideal.absNorm v.asIdeal) ^ ((n - 1) * N) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (N + 1) ^ n * (Ideal.absNorm v.asIdeal) ^ ((n - 1) * N) :=
        Nat.mul_le_mul_right _ (hnfExponents_card_le n N)

lemma hnfSet_mem_matInt_and_det {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n N : ℕ}
    {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hB : B ∈ hnfSet v hu n N) :
    B ∈ matInt v n ∧ Valued.v B.det = WithZero.exp (-(N : ℤ)) := by
  classical
  obtain ⟨e, he, hBf⟩ := Finset.mem_biUnion.mp hB
  have hsum_e : ∑ i : Fin n, e i = N := (Finset.mem_filter.mp he).2
  obtain ⟨hdiag, hlow, hup⟩ := (mem_hnfFiber_iff v hu).mp hBf
  constructor
  · intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact modPowReps_le_one v hu (hup i j hij)
    · rw [hdiag i, ← zpow_natCast, val_zpow_uniformizer v hu]
      change WithZero.exp (-(e i : ℤ)) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by omega)
    · rw [hlow i j hji, map_zero]; exact zero_le
  · have htri : B.IsUpperTriangular := fun i j hji => hlow i j hji
    rw [Matrix.det_of_isUpperTriangular htri, map_prod]
    have hterm : ∀ i : Fin n, Valued.v (B i i) = WithZero.exp (-(e i : ℤ)) := fun i => by
      rw [hdiag i, ← zpow_natCast, val_zpow_uniformizer v hu]
    simp_rw [hterm]
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
        ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
    rw [hsum, Finset.sum_neg_distrib, ← Nat.cast_sum, hsum_e]

lemma hnfSet_det_ne_zero {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n N : ℕ}
    {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hB : B ∈ hnfSet v hu n N) :
    B.det ≠ 0 := by
  intro h0
  have hd := (hnfSet_mem_matInt_and_det v hu hB).2
  rw [h0, map_zero] at hd
  exact WithZero.exp_ne_zero hd.symm

/-- HNF uniqueness: two elements of `hnfSet` in the same right `Kmax`-coset are equal. -/
lemma hnfSet_unique {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n N : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hB₁ : B₁ ∈ hnfSet v hu n N) (hB₂ : B₂ ∈ hnfSet v hu n N)
    {k : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk : k ∈ finiteMaxCompact v)
    (heq : B₁ * k = B₂) : B₁ = B₂ := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨e₁, -, hB₁f⟩ := Finset.mem_biUnion.mp hB₁
  obtain ⟨e₂, -, hB₂f⟩ := Finset.mem_biUnion.mp hB₂
  obtain ⟨hd₁, hl₁, hu₁⟩ := (mem_hnfFiber_iff v hu).mp hB₁f
  obtain ⟨hd₂, hl₂, hu₂⟩ := (mem_hnfFiber_iff v hu).mp hB₂f
  -- Step 1: k is upper-triangular (k i j = 0 for j < i), by strong downward induction on i
  have hk_low : ∀ (t : ℕ) (i j : Fin n), n - 1 - i.1 = t → j < i → k i j = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t iht =>
      intro i j hi hji
      have hmul : (B₁ * k) i j = B₂ i j := congrFun (congrFun heq i) j
      rw [hl₂ i j hji, Matrix.mul_apply, Finset.sum_eq_single i] at hmul
      · rw [hd₁ i] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hu0)
      · intro l _ hli
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [hl₁ i l hlt, zero_mul]
        · have hl_lt : n - 1 - l.1 < t := by omega
          have hl0 : k l j = 0 := iht (n - 1 - l.1) hl_lt l j rfl (lt_trans hji hgt)
          rw [hl0, mul_zero]
      · simp
  have hk_tri : k.IsUpperTriangular := fun i j hji => hk_low (n - 1 - i.1) i j rfl hji
  -- Step 2: diagonal entries of k have valuation 1, hence e₁ = e₂ and k i i = 1
  have hk_diag_val : ∀ i : Fin n, Valued.v (k i i) = 1 := by
    have hprod1 : ∏ i : Fin n, Valued.v (k i i) = 1 := by
      have hdet := hk.2
      rw [Matrix.det_of_isUpperTriangular hk_tri, map_prod] at hdet
      exact hdet
    intro i
    apply le_antisymm (hk.1 i i)
    by_contra hlt
    rw [not_le] at hlt
    have hprod_lt : ∏ j : Fin n, Valued.v (k j j) < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, Valued.v (k j j) ≤ 1 :=
        Finset.prod_le_one' fun j _ => hk.1 j j
      have hmul : Valued.v (k i i) * ∏ j ∈ Finset.univ.erase i, Valued.v (k j j) ≤
          Valued.v (k i i) * 1 := by gcongr
      exact lt_of_le_of_lt hmul (by simpa using hlt)
    exact (ne_of_lt hprod_lt) hprod1
  have he_eq : ∀ i : Fin n, e₁ i = e₂ i ∧ k i i = 1 := by
    intro i
    have hmul : (B₁ * k) i i = B₂ i i := congrFun (congrFun heq i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
    · rw [hd₁ i, hd₂ i] at hmul
      have hval := congrArg Valued.v hmul
      rw [map_mul, hk_diag_val i, mul_one, map_pow, map_pow, hu, ← WithZero.exp_nsmul,
        ← WithZero.exp_nsmul] at hval
      have he' : e₁ i = e₂ i := by
        have h' := WithZero.exp_injective hval
        simp only [nsmul_eq_mul, mul_neg, mul_one] at h'
        omega
      rw [he'] at hmul
      have hkii : k i i = 1 := mul_left_cancel₀ (pow_ne_zero (e₂ i) hu0) (by simpa using hmul)
      exact ⟨he', hkii⟩
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [hl₁ i l hlt, zero_mul]
      · rw [hk_tri hgt, mul_zero]
    · simp
  -- Step 3: off-diagonal entries by induction on d = j - i
  have hoff : ∀ (d : ℕ) (i j : Fin n), i < j → j.1 - i.1 = d → B₁ i j = B₂ i j ∧ k i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro i j hij hdiff
      have hmul : (B₁ * k) i j = B₂ i j := congrFun (congrFun heq i) j
      rw [Matrix.mul_apply] at hmul
      have hsum : ∑ l : Fin n, B₁ i l * k l j = B₁ i i * k i j + B₁ i j * k j j := by
        rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (ne_of_lt hij)]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          rcases lt_or_gt_of_ne hl.1 with hlt | hgt
          · rw [hl₁ i l hlt, zero_mul]
          · rcases lt_or_gt_of_ne hl.2 with hlj | hjl
            · have hk0 := (ihd (j.1 - l.1) (by omega) l j hlj rfl).2
              rw [hk0, mul_zero]
            · rw [hk_tri hjl, mul_zero]
      rw [hsum, hd₁ i, (he_eq j).2, mul_one] at hmul
      have hdiff_eq : B₂ i j - B₁ i j = u ^ (e₁ i) * k i j := by linear_combination -hmul
      have hval_le : Valued.v (B₂ i j - B₁ i j) ≤ WithZero.exp (-(e₁ i : ℤ)) := by
        rw [hdiff_eq, map_mul, map_pow, hu, ← WithZero.exp_nsmul]
        simpa using mul_le_mul_left (hk.1 i j) (WithZero.exp (-(e₁ i : ℤ)))
      have hB₂_mem : B₂ i j ∈ modPowReps v hu (e₁ i) := by
        rw [(he_eq i).1]; exact hu₂ i j hij
      have hBij : B₂ i j = B₁ i j :=
        modPowReps_unique v hu hB₂_mem (hu₁ i j hij) hval_le
      have hkij : k i j = 0 := by
        rw [hBij, sub_self] at hdiff_eq
        exact (mul_eq_zero.mp hdiff_eq.symm).resolve_left (pow_ne_zero _ hu0)
      exact ⟨hBij.symm, hkij⟩
  refine Matrix.ext fun i j => ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hoff (j.1 - i.1) i j hij rfl).1
  · rw [hd₁ i, hd₂ i, (he_eq i).1]
  · rw [hl₁ i j hji, hl₂ i j hji]

/-- Lower-triangular column-clearing matrix in `Kmax` for the last column `Fin.last m`. -/
def clearLastRowMat {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K) :=
  fun i j => if i = j then 1 else if i = Fin.last m then c j else 0

lemma clearLastRowMat_mem_finiteMaxCompact {m : ℕ} (c : Fin (m + 1) → v.adicCompletion K)
    (hc : ∀ j, Valued.v (c j) ≤ 1) :
    clearLastRowMat v c ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · dsimp [clearLastRowMat]
    split_ifs
    · simp
    · exact hc j
    · simp
  · have htri : (clearLastRowMat v c).IsLowerTriangular := by
      intro i j hij
      dsimp [clearLastRowMat]
      have hne : i ≠ j := ne_of_lt hij
      have hnotlast : i ≠ Fin.last m := by
        intro hl; rw [hl] at hij; exact not_lt_of_ge (Fin.le_last j) hij
      simp [hne, hnotlast]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    have hdiag : ∀ i : Fin (m + 1), clearLastRowMat v c i i = 1 := fun i => by
      simp [clearLastRowMat]
    simp [hdiag]

/-- Upper-triangular elementary matrix `1 + c * E_{i, j}` (`i < j`, `Valued.v c ≤ 1`) in `Kmax`. -/
def upperElemMat {n : ℕ} (i₀ j₀ : Fin n) (c : v.adicCompletion K) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  fun i j => if i = j then 1 else if i = i₀ ∧ j = j₀ then c else 0

lemma upperElemMat_mem_finiteMaxCompact {n : ℕ} {i₀ j₀ : Fin n} (hij : i₀ < j₀)
    {c : v.adicCompletion K} (hc : Valued.v c ≤ 1) :
    upperElemMat v i₀ j₀ c ∈ finiteMaxCompact v := by
  refine ⟨fun i j => ?_, ?_⟩
  · dsimp [upperElemMat]
    split_ifs
    · simp
    · exact hc
    · simp
  · have htri : (upperElemMat v i₀ j₀ c).IsUpperTriangular := by
      intro i j hji
      dsimp [upperElemMat]
      have hne : i ≠ j := ne_of_gt hji
      have hnot : ¬ (i = i₀ ∧ j = j₀) := by
        rintro ⟨rfl, rfl⟩; exact not_lt.mpr hij.le hji
      simp [hne, hnot]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin n, upperElemMat v i₀ j₀ c i i = 1 := fun i => by
      simp [upperElemMat]
    simp [hdiag]

/-- Block diagonal embedding `A ⊕ 1` of an `m × m` matrix into `(m + 1) × (m + 1)`. -/
def liftBlockLastMat {m : ℕ} (A : Matrix (Fin m) (Fin m) (v.adicCompletion K)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K) :=
  Fin.lastCases (Fin.lastCases 1 (fun _ => 0)) (fun i => Fin.lastCases 0 (fun j => A i j))

lemma liftBlockLastMat_mem_finiteMaxCompact {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (v.adicCompletion K)} (hA : A ∈ finiteMaxCompact v) :
    liftBlockLastMat v A ∈ finiteMaxCompact v := by
  -- Conjugate liftBlockMat v A by finRotate (m + 1)
  let σ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1)
  have hconj : liftBlockLastMat v A =
      σ.permMatrix (v.adicCompletion K) * liftBlockMat v A *
        (σ⁻¹).permMatrix (v.adicCompletion K) := by
    have hcast : ∀ r : Fin m, finRotate (m + 1) r.castSucc = r.succ := fun r => by
      ext; simp [finRotate_apply]
    ext i j
    rw [mul_permMatrix_apply, permMatrix_mul_apply]
    have hinv : (σ⁻¹)⁻¹ j = σ j := inv_inv σ ▸ rfl
    rw [hinv]
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp [liftBlockLastMat, liftBlockMat, σ]
      | cast j' => simp [liftBlockLastMat, liftBlockMat, σ, hcast j']
    | cast i' =>
      cases j using Fin.lastCases with
      | last => simp [liftBlockLastMat, liftBlockMat, σ, hcast i']
      | cast j' => simp [liftBlockLastMat, liftBlockMat, σ, hcast i', hcast j']
  rw [hconj]
  exact finiteMaxCompact_mul v
    (finiteMaxCompact_mul v (permMatrix_mem_finiteMaxCompact v σ)
      (liftBlockMat_mem_finiteMaxCompact v hA))
    (permMatrix_mem_finiteMaxCompact v σ⁻¹)

/-- HNF existence: every integral matrix `M` with `v(det M) = exp(-N)` has `M * k ∈ hnfSet v hu n N`
for some `k ∈ finiteMaxCompact v`. -/
lemma exists_hnf_rep {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) :
    ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin m) (v.adicCompletion K)),
      M ∈ matInt v m → Valued.v M.det = WithZero.exp (-(N : ℤ)) →
      ∃ B ∈ hnfSet v hu m N, ∃ k ∈ finiteMaxCompact v, M * k = B := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  intro m
  induction m with
  | zero =>
    intro N M _ hdet
    have hN0 : N = 0 := by
      have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (-(N : ℤ)) := by
        simpa [Matrix.det_fin_zero] using hdet
      change WithZero.exp (0 : ℤ) = WithZero.exp (-(N : ℤ)) at h1
      have h' := WithZero.exp_injective h1
      omega
    subst hN0
    refine ⟨1, ?_, 1, one_mem_finiteMaxCompact v 0, by ext i; exact i.elim0⟩
    refine Finset.mem_biUnion.mpr ⟨Fin.elim0, ?_, ?_⟩
    · simp only [hnfExponents, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      exact ⟨fun i => i.elim0, by simp⟩
    · rw [mem_hnfFiber_iff]
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro N M hMint hMdet
    have hMdet0 : M.det ≠ 0 := by
      intro h0; rw [h0, map_zero] at hMdet; exact WithZero.exp_ne_zero hMdet.symm
    -- Pick column j₀ maximizing Valued.v (M (Fin.last m) j)
    have huniv : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
      (fun j => Valued.v (M (Fin.last m) j)) huniv
    have hlast_ne : M (Fin.last m) j₀ ≠ 0 := by
      intro h0
      apply hMdet0
      have hrow0 : M (Fin.last m) = 0 := by
        ext j
        have hle : Valued.v (M (Fin.last m) j) ≤ 0 := by
          simpa [h0] using hmax j (Finset.mem_univ j)
        exact (Valuation.zero_iff Valued.v).mp (le_antisymm hle zero_le)
      exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) (fun j => congrFun hrow0 j)
    -- Swap column j₀ with Fin.last m
    let P := (Equiv.swap j₀ (Fin.last m)).permMatrix (v.adicCompletion K)
    have hP : P ∈ finiteMaxCompact v := permMatrix_mem_finiteMaxCompact v _
    let M₁ := M * P
    have hM₁_int : M₁ ∈ matInt v (m + 1) := matInt_mul v hMint hP.1
    have hM₁_entry : ∀ i j, M₁ i j = M i (Equiv.swap j₀ (Fin.last m) j) := fun i j => by
      dsimp [M₁, P]; rw [mul_permMatrix_apply]; rfl
    have hM₁_last : M₁ (Fin.last m) (Fin.last m) = M (Fin.last m) j₀ := by
      simp [hM₁_entry]
    have hM₁_max : ∀ j, Valued.v (M₁ (Fin.last m) j) ≤ Valued.v (M₁ (Fin.last m) (Fin.last m)) :=
      fun j => by rw [hM₁_entry, hM₁_last]; exact hmax _ (Finset.mem_univ _)
    -- Normalize M₁ (last, last) to u ^ eLast (with eLast : ℕ)
    obtain ⟨w, eZ, hw, hwe⟩ := eq_unit_mul_zpow_uniformizer v hu (hM₁_last.symm ▸ hlast_ne)
    have heZ_nonneg : 0 ≤ eZ := by
      have hle1 : Valued.v (M₁ (Fin.last m) (Fin.last m)) ≤ 1 := hM₁_int _ _
      rw [hwe, map_mul, hw, one_mul, val_zpow_uniformizer v hu] at hle1
      change WithZero.exp (-eZ) ≤ WithZero.exp (0 : ℤ) at hle1
      rw [WithZero.exp_le_exp] at hle1
      omega
    let eLast : ℕ := eZ.toNat
    have heLast_eq : (eLast : ℤ) = eZ := Int.toNat_of_nonneg heZ_nonneg
    have hwe' : M₁ (Fin.last m) (Fin.last m) = w * u ^ eLast := by
      rw [hwe, ← zpow_natCast, heLast_eq]
    have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
    let D := Matrix.diagonal (fun j : Fin (m + 1) => if j = Fin.last m then w⁻¹ else 1)
    have hD : D ∈ finiteMaxCompact v := diagonal_unit_mem_finiteMaxCompact v _ fun j => by
      split_ifs <;> simp [hw]
    let M₂ := M₁ * D
    have hM₂_int : M₂ ∈ matInt v (m + 1) := matInt_mul v hM₁_int hD.1
    have hM₂_entry : ∀ i j, M₂ i j = M₁ i j * (if j = Fin.last m then w⁻¹ else 1) := fun i j => by
      simp [M₂, D, Matrix.mul_diagonal]
    have hM₂_last : M₂ (Fin.last m) (Fin.last m) = u ^ eLast := by
      rw [hM₂_entry, if_pos rfl, hwe', mul_comm w, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
    have hM₂_max : ∀ j, Valued.v (M₂ (Fin.last m) j) ≤ Valued.v (u ^ eLast) := fun j => by
      rw [hM₂_entry, map_mul]
      have hif : Valued.v (if j = Fin.last m then w⁻¹ else 1) = 1 := by split_ifs <;> simp [hw]
      rw [hif, mul_one]
      have hv_eq : Valued.v (M₁ (Fin.last m) (Fin.last m)) = Valued.v (u ^ eLast) := by
        rw [hwe', map_mul, hw, one_mul]
      rw [← hv_eq]
      exact hM₁_max j
    -- Clear bottom row left of Fin.last m via clearLastRowMat
    let c : Fin (m + 1) → v.adicCompletion K := fun j => -(M₂ (Fin.last m) j * (u ^ eLast)⁻¹)
    have hue0 : u ^ eLast ≠ 0 := pow_ne_zero eLast hu0
    have hvue0 : Valued.v (u ^ eLast) ≠ 0 := (Valuation.ne_zero_iff _).mpr hue0
    have hc : ∀ j, Valued.v (c j) ≤ 1 := fun j => by
      dsimp [c]
      rw [Valuation.map_neg, map_mul, map_inv₀]
      calc Valued.v (M₂ (Fin.last m) j) * (Valued.v (u ^ eLast))⁻¹
          ≤ Valued.v (u ^ eLast) * (Valued.v (u ^ eLast))⁻¹ := by gcongr; exact hM₂_max j
        _ = 1 := mul_inv_cancel₀ hvue0
    let L := clearLastRowMat v c
    have hL : L ∈ finiteMaxCompact v := clearLastRowMat_mem_finiteMaxCompact v c hc
    let M₃ := M₂ * L
    have hM₃_int : M₃ ∈ matInt v (m + 1) := matInt_mul v hM₂_int hL.1
    have hM₃_entry : ∀ i j, M₃ i j =
        if j = Fin.last m then M₂ i (Fin.last m) else M₂ i j + M₂ i (Fin.last m) * c j := by
      intro i j
      dsimp [M₃]
      rw [Matrix.mul_apply]
      by_cases hj : j = Fin.last m
      · subst hj
        rw [if_pos rfl, Finset.sum_eq_single (Fin.last m)]
        · simp [L, clearLastRowMat]
        · intro k _ hk
          simp [L, clearLastRowMat, hk]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · rw [if_neg hj]
        have hsum : ∑ k : Fin (m + 1), M₂ i k * L k j =
            M₂ i j * L j j + M₂ i (Fin.last m) * L (Fin.last m) j := by
          rw [← Finset.sum_subset (s₁ := {j, Fin.last m}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hj]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [L, clearLastRowMat, hk.1, hk.2]
        rw [hsum]
        simp [L, clearLastRowMat, Ne.symm hj]
    have hM₃_last : M₃ (Fin.last m) (Fin.last m) = u ^ eLast := by
      rw [hM₃_entry, if_pos rfl, hM₂_last]
    have hM₃_row : ∀ j : Fin m, M₃ (Fin.last m) j.castSucc = 0 := fun j => by
      rw [hM₃_entry, if_neg (Fin.castSucc_ne_last j), hM₂_last]
      dsimp [c]
      field_simp [hue0]
      ring
    -- Top-left m × m block A
    let A : Matrix (Fin m) (Fin m) (v.adicCompletion K) := fun i j => M₃ i.castSucc j.castSucc
    have hA_int : A ∈ matInt v m := fun i j => hM₃_int i.castSucc j.castSucc
    -- Compute Valued.v M₃.det = Valued.v A.det * Valued.v (u ^ eLast)
    have hM₃_det_eq : M₃.det = A.det * u ^ eLast := by
      rw [Matrix.det_succ_row M₃ (Fin.last m)]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hsub : M₃.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = A := by
          ext i j; simp [Matrix.submatrix, A, Fin.succAbove_last]
        rw [hsub, hM₃_last, show (Fin.last m : ℕ) + (Fin.last m : ℕ) = 2 * m by simp; omega,
          pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]
      · intro j _ hj
        cases j using Fin.lastCases with
        | last => exact (hj rfl).elim
        | cast j' => rw [hM₃_row j', mul_zero, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hM₃_val : Valued.v M₃.det = WithZero.exp (-(N : ℤ)) := by
      dsimp [M₃, M₂, M₁]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, map_mul,
        hMdet, hP.2, hD.2, hL.2, mul_one, mul_one, mul_one]
      try rw [WithZero.exp_neg]
    have hA_val_eq : Valued.v A.det * WithZero.exp (-(eLast : ℤ)) = WithZero.exp (-(N : ℤ)) := by
      have he : Valued.v (u ^ eLast) = WithZero.exp (-(eLast : ℤ)) := by
        rw [← zpow_natCast, val_zpow_uniformizer v hu]
      rw [← hM₃_val, hM₃_det_eq, map_mul, he]
    have heLast_le : eLast ≤ N := by
      have hAle : Valued.v A.det ≤ 1 := by
        rw [Matrix.det_apply]
        refine Valued.v.map_sum_le fun σ _ => ?_
        have hsign : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        simp only [Units.smul_def, zsmul_eq_mul, map_mul, hsign, one_mul, map_prod]
        exact Finset.prod_le_one' fun i _ => hA_int (σ i) i
      have hle : WithZero.exp (-(N : ℤ)) ≤ WithZero.exp (-(eLast : ℤ)) := by
        rw [← hA_val_eq]
        simpa using mul_le_mul_right hAle (WithZero.exp (-(eLast : ℤ)))
      rw [WithZero.exp_le_exp] at hle
      omega
    have hA_det : Valued.v A.det = WithZero.exp (-((N - eLast : ℕ) : ℤ)) := by
      have hmul : Valued.v A.det * WithZero.exp (-(eLast : ℤ)) =
          WithZero.exp (-((N - eLast : ℕ) : ℤ)) * WithZero.exp (-(eLast : ℤ)) := by
        rw [hA_val_eq, ← WithZero.exp_add]
        congr 1; omega
      exact mul_right_cancel₀ WithZero.exp_ne_zero hmul
    obtain ⟨B₀, hB₀, k₀, hk₀, hAk₀⟩ := ih (N - eLast) A hA_int hA_det
    obtain ⟨e₀, he₀, hB₀f⟩ := Finset.mem_biUnion.mp hB₀
    have hsum_e₀ : ∑ i : Fin m, e₀ i = N - eLast := (Finset.mem_filter.mp he₀).2
    obtain ⟨hd₀, hl₀, hu₀⟩ := (mem_hnfFiber_iff v hu).mp hB₀f
    -- Apply k₀ ⊕ 1 on the right to M₃
    let M₄ := M₃ * liftBlockLastMat v k₀
    have hK₄ : liftBlockLastMat v k₀ ∈ finiteMaxCompact v := liftBlockLastMat_mem_finiteMaxCompact v hk₀
    have hM₄_int : M₄ ∈ matInt v (m + 1) := matInt_mul v hM₃_int hK₄.1
    have hM₄_tl : ∀ i j : Fin m, M₄ i.castSucc j.castSucc = B₀ i j := fun i j => by
      dsimp [M₄]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [liftBlockLastMat, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
      exact congrFun (congrFun hAk₀ i) j
    have hM₄_bl : ∀ j : Fin m, M₄ (Fin.last m) j.castSucc = 0 := fun j => by
      dsimp [M₄]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [liftBlockLastMat, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun l _ => by rw [hM₃_row l, zero_mul]
    have hM₄_br : M₄ (Fin.last m) (Fin.last m) = u ^ eLast := by
      dsimp [M₄]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [liftBlockLastMat, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero,
        Finset.sum_const_zero, zero_add, hM₃_last]
    -- Reduce the last column entries M₄ i.castSucc (Fin.last m) from row m-1 down to 0
    have hreduce : ∀ t : ℕ, t ≤ m →
        ∃ (C : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K))
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion K)),
          U ∈ finiteMaxCompact v ∧ M₄ * U = C ∧ C ∈ matInt v (m + 1) ∧
          (∀ i j : Fin m, C i.castSucc j.castSucc = B₀ i j) ∧
          (∀ j : Fin m, C (Fin.last m) j.castSucc = 0) ∧
          C (Fin.last m) (Fin.last m) = u ^ eLast ∧
          (∀ i : Fin m, m - t ≤ i.1 → C i.castSucc (Fin.last m) ∈ modPowReps v hu (e₀ i)) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨M₄, 1, one_mem_finiteMaxCompact v _, Matrix.mul_one M₄, hM₄_int,
          hM₄_tl, hM₄_bl, hM₄_br, fun i hi => by omega⟩
      | succ t iht =>
        intro ht
        obtain ⟨C, U, hU, hMU, hCint, hCtl, hCbl, hCbr, hCred⟩ := iht (by omega)
        let i₀ : Fin m := ⟨m - 1 - t, by omega⟩
        obtain ⟨s, hs, hxs⟩ := modPowReps_cover v hu (e₀ i₀) (hCint i₀.castSucc (Fin.last m))
        let coeff : v.adicCompletion K := (s - C i₀.castSucc (Fin.last m)) * (u ^ (e₀ i₀))⁻¹
        have hcoeff_val : Valued.v coeff ≤ 1 := by
          dsimp [coeff]
          rw [map_mul, map_inv₀, map_pow, hu, ← WithZero.exp_nsmul]
          have h1 : Valued.v (s - C i₀.castSucc (Fin.last m)) ≤ WithZero.exp (-(e₀ i₀ : ℤ)) := by
            rw [← Valued.v.map_neg, neg_sub]; exact hxs
          have h2 : (e₀ i₀ • (-1 : ℤ)) = -(e₀ i₀ : ℤ) := by simp
          rw [h2]
          calc Valued.v (s - C i₀.castSucc (Fin.last m)) * (WithZero.exp (-(e₀ i₀ : ℤ)))⁻¹
              ≤ WithZero.exp (-(e₀ i₀ : ℤ)) * (WithZero.exp (-(e₀ i₀ : ℤ)))⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
        let E := upperElemMat v i₀.castSucc (Fin.last m) coeff
        have hE : E ∈ finiteMaxCompact v :=
          upperElemMat_mem_finiteMaxCompact v (Fin.castSucc_lt_last i₀) hcoeff_val
        have hCE : ∀ r j, (C * E) r j =
            if j = Fin.last m then C r (Fin.last m) + C r i₀.castSucc * coeff else C r j := by
          intro r j
          rw [Matrix.mul_apply]
          by_cases hj : j = Fin.last m
          · subst hj
            rw [if_pos rfl]
            have hsum : ∑ l : Fin (m + 1), C r l * E l (Fin.last m) =
                C r i₀.castSucc * E i₀.castSucc (Fin.last m) +
                C r (Fin.last m) * E (Fin.last m) (Fin.last m) := by
              rw [← Finset.sum_subset (s₁ := {i₀.castSucc, Fin.last m}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair (Fin.castSucc_ne_last i₀)]
              · intro l _ hl
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                simp [E, upperElemMat, hl.1, hl.2]
            rw [hsum]
            simp [E, upperElemMat, Fin.castSucc_ne_last i₀, add_comm]
          · rw [if_neg hj, Finset.sum_eq_single j]
            · simp [E, upperElemMat]
            · intro l _ hlj
              simp [E, upperElemMat, hlj, hj]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
        refine ⟨C * E, U * E, finiteMaxCompact_mul v hU hE,
          by rw [← Matrix.mul_assoc, hMU], matInt_mul v hCint hE.1, ?_, ?_, ?_, ?_⟩
        · intro i j
          rw [hCE, if_neg (Fin.castSucc_ne_last j), hCtl i j]
        · intro j
          rw [hCE, if_neg (Fin.castSucc_ne_last j), hCbl j]
        · rw [hCE, if_pos rfl, hCbl i₀, zero_mul, add_zero, hCbr]
        · intro i hi
          rw [hCE, if_pos rfl]
          by_cases heqi : i = i₀
          · subst heqi
            rw [hCtl i₀ i₀, hd₀ i₀]
            have hcalc : C i₀.castSucc (Fin.last m) + u ^ e₀ i₀ * coeff = s := by
              dsimp [coeff]
              rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one]
              ring
            rw [hcalc]
            exact hs
          · have hi₀_val : i₀.1 = m - 1 - t := rfl
            have hgt : i₀ < i := by
              change i₀.1 < i.1
              have hne : i.1 ≠ i₀.1 := fun h => heqi (Fin.ext h)
              omega
            rw [hCtl i i₀, hl₀ i i₀ hgt, zero_mul, add_zero]
            exact hCred i (by have : i₀.1 < i.1 := hgt; omega)
    obtain ⟨B, U, hU, hMU, -, hBtl, hBbl, hBbr, hBred⟩ := hreduce m le_rfl
    let e : Fin (m + 1) → ℕ := Fin.lastCases eLast e₀
    have hsum_e : ∑ i : Fin (m + 1), e i = N := by
      rw [Fin.sum_univ_castSucc]
      simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc, hsum_e₀]
      omega
    have hB_mem : B ∈ hnfSet v hu (m + 1) N := by
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum_e⟩, ?_⟩
      · rw [Finset.mem_range]
        have hle : e i ≤ ∑ j : Fin (m + 1), e j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · rw [mem_hnfFiber_iff]
        refine ⟨fun i => ?_, fun i j hji => ?_, fun i j hij => ?_⟩
        · cases i using Fin.lastCases with
          | last => simpa [e] using hBbr
          | cast i' => simpa [e, hBtl i' i'] using hd₀ i'
        · cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact (lt_irrefl _ hji).elim
            | cast j' => exact hBbl j'
          | cast i' =>
            cases j using Fin.lastCases with
            | last => exact (not_lt_of_ge (Fin.le_last _) hji).elim
            | cast j' => rw [hBtl i' j']; exact hl₀ i' j' hji
        · cases i using Fin.lastCases with
          | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
          | cast i' =>
            cases j using Fin.lastCases with
            | last =>
              simpa [e] using hBred i' (by omega)
            | cast j' =>
              simpa [e, hBtl i' j'] using hu₀ i' j' hij
    refine ⟨B, hB_mem, P * D * L * liftBlockLastMat v k₀ * U,
      finiteMaxCompact_mul v (finiteMaxCompact_mul v (finiteMaxCompact_mul v (finiteMaxCompact_mul v hP hD) hL) hK₄) hU,
      ?_⟩
    have hM₄_eq : M₄ = M * (P * D * L * liftBlockLastMat v k₀) := by
      dsimp [M₄, M₃, M₂, M₁]
      simp only [Matrix.mul_assoc]
    rw [← hMU, hM₄_eq]
    simp only [Matrix.mul_assoc]

end HermiteNormalForm

section SphericalHecke

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

private def adeleFst : Adeles K →+* InfiniteAdeleRing K where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def adeleEv (w : HeightOneSpectrum (𝓞 K)) : Adeles K →+* w.adicCompletion K where
  toFun a := a.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma finitePlaceMatrix_fst {n : ℕ} (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (i j : Fin n) :
    (finitePlaceMatrix v A i j).1 = (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j := by
  change adeleFst (((1 : Matrix (Fin n) (Fin n) (Adeles K)) +
    (A - 1).map (finiteSingle v)) i j) = _
  rw [Matrix.add_apply, map_add, Matrix.map_apply]
  have h0 : adeleFst (finiteSingle v ((A - 1) i j)) = 0 := rfl
  rw [h0, add_zero]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma finitePlaceMatrix_snd_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (i j : Fin n) :
    (finitePlaceMatrix v A i j).2 v = A i j := by
  classical
  change adeleEv v (((1 : Matrix (Fin n) (Fin n) (Adeles K)) +
    (A - 1).map (finiteSingle v)) i j) = A i j
  rw [Matrix.add_apply, map_add, Matrix.map_apply, Matrix.sub_apply]
  have h1 : adeleEv v (finiteSingle v (A i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j)) =
      A i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j :=
    RestrictedProduct.single_eq_same (fun w => w.adicCompletionIntegers K) v _
  rw [h1]
  by_cases h : i = j
  · subst h
    have h1' : adeleEv v ((1 : Matrix (Fin n) (Fin n) (Adeles K)) i i) = 1 := by simp
    rw [h1', Matrix.one_apply_eq]; ring
  · have h0' : adeleEv v ((1 : Matrix (Fin n) (Fin n) (Adeles K)) i j) = 0 := by simp [h]
    rw [h0', Matrix.one_apply_ne h]; ring

lemma finitePlaceMatrix_snd_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) (i j : Fin n) :
    (finitePlaceMatrix v A i j).2 w = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i j := by
  classical
  change adeleEv w (((1 : Matrix (Fin n) (Fin n) (Adeles K)) +
    (A - 1).map (finiteSingle v)) i j) = _
  rw [Matrix.add_apply, map_add, Matrix.map_apply]
  have h0 : adeleEv w (finiteSingle v ((A - 1) i j)) = 0 := by
    dsimp [adeleEv, finiteSingle]
    exact RestrictedProduct.single_eq_of_ne (fun w => w.adicCompletionIntegers K) _ hw
  rw [h0, add_zero]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma adeles_ext {a b : Adeles K} (h1 : a.1 = b.1)
    (h2 : ∀ w : HeightOneSpectrum (𝓞 K), a.2 w = b.2 w) : a = b :=
  Prod.ext h1 (DFunLike.ext _ _ h2)

lemma finitePlaceMatrix_one {n : ℕ} :
    finitePlaceMatrix (K := K) (n := n) v 1 = 1 := by
  refine Matrix.ext fun i j => adeles_ext ?_ fun w => ?_
  · rw [finitePlaceMatrix_fst]
    by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
  · by_cases hw : w = v
    · subst hw
      rw [finitePlaceMatrix_snd_eq]
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
    · rw [finitePlaceMatrix_snd_ne v 1 hw]
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl

lemma finitePlaceMatrix_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    finitePlaceMatrix v (A * B) = finitePlaceMatrix v A * finitePlaceMatrix v B := by
  refine Matrix.ext fun i j => adeles_ext ?_ fun w => ?_
  · rw [finitePlaceMatrix_fst, Matrix.mul_apply]
    change _ = adeleFst (∑ k : Fin n, finitePlaceMatrix v A i k * finitePlaceMatrix v B k j)
    rw [map_sum]
    have hterm : ∀ k : Fin n, adeleFst (finitePlaceMatrix v A i k * finitePlaceMatrix v B k j) =
        (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i k *
        (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) k j := fun k => by
      rw [map_mul]
      exact congrArg₂ (· * ·) (finitePlaceMatrix_fst v A i k) (finitePlaceMatrix_fst v B k j)
    simp_rw [hterm]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  · rw [Matrix.mul_apply]
    change _ = adeleEv w (∑ k : Fin n, finitePlaceMatrix v A i k * finitePlaceMatrix v B k j)
    rw [map_sum]
    rcases eq_or_ne w v with rfl | hw
    · rw [finitePlaceMatrix_snd_eq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      exact congrArg₂ (· * ·) (finitePlaceMatrix_snd_eq w A i k).symm (finitePlaceMatrix_snd_eq w B k j).symm
    · rw [finitePlaceMatrix_snd_ne v _ hw]
      have hterm : ∀ k : Fin n, adeleEv w (finitePlaceMatrix v A i k * finitePlaceMatrix v B k j) =
          (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i k *
          (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) k j := fun k => by
        rw [map_mul]
        exact congrArg₂ (· * ·) (finitePlaceMatrix_snd_ne v A hw i k) (finitePlaceMatrix_snd_ne v B hw k j)
      simp_rw [hterm]
      rw [← Matrix.mul_apply, Matrix.one_mul]

lemma isUnit_finitePlaceMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    IsUnit (finitePlaceMatrix v A) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  refine ⟨⟨finitePlaceMatrix v A, finitePlaceMatrix v A⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← finitePlaceMatrix_mul, Matrix.mul_nonsing_inv A hunit, finitePlaceMatrix_one]
  · rw [← finitePlaceMatrix_mul, Matrix.nonsing_inv_mul A hunit, finitePlaceMatrix_one]

lemma toGL_finitePlaceMatrix_val {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    (toGL (finitePlaceMatrix v A) : Matrix (Fin n) (Fin n) (Adeles K)) = finitePlaceMatrix v A := by
  simp [toGL, isUnit_finitePlaceMatrix v hA]

lemma toGL_finitePlaceMatrix_one {n : ℕ} :
    toGL (finitePlaceMatrix (K := K) (n := n) v 1) = 1 := by
  apply Units.ext
  rw [toGL_finitePlaceMatrix_val v (by simp), finitePlaceMatrix_one]
  rfl

lemma toGL_finitePlaceMatrix_mul {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    toGL (finitePlaceMatrix v (A * B)) =
      toGL (finitePlaceMatrix v A) * toGL (finitePlaceMatrix v B) := by
  apply Units.ext
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  rw [Units.val_mul, toGL_finitePlaceMatrix_val v hAB, toGL_finitePlaceMatrix_val v hA,
    toGL_finitePlaceMatrix_val v hB, finitePlaceMatrix_mul]

lemma toGL_finitePlaceMatrix_inv {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    (toGL (finitePlaceMatrix v A))⁻¹ = toGL (finitePlaceMatrix v A⁻¹) := by
  have hAi : (A⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA
  apply inv_eq_of_mul_eq_one_right
  rw [← toGL_finitePlaceMatrix_mul v hA hAi, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    toGL_finitePlaceMatrix_one]

lemma localMatrix_toGL_finitePlaceMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    localMatrix v (toGL (finitePlaceMatrix v A)) = A := by
  refine Matrix.ext fun i j => ?_
  change ((toGL (finitePlaceMatrix v A) : Matrix (Fin n) (Fin n) (Adeles K)) i j).2 v = A i j
  rw [toGL_finitePlaceMatrix_val v hA, finitePlaceMatrix_snd_eq]

lemma isSupportedAt_toGL_finitePlaceMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    IsSupportedAt v (toGL (finitePlaceMatrix v A)) := by
  constructor
  · intro i j
    rw [toGL_finitePlaceMatrix_val v hA, finitePlaceMatrix_fst]
  · intro w hw
    refine Matrix.ext fun i j => ?_
    change ((toGL (finitePlaceMatrix v A) : Matrix (Fin n) (Fin n) (Adeles K)) i j).2 w = _
    rw [toGL_finitePlaceMatrix_val v hA, finitePlaceMatrix_snd_ne v A hw]

lemma gla_eq_of_isSupportedAt {n : ℕ} {g h : GLA K n}
    (hg : IsSupportedAt v g) (hh : IsSupportedAt v h)
    (hloc : localMatrix v g = localMatrix v h) : g = h := by
  apply Units.ext
  refine Matrix.ext fun i j => adeles_ext (hg.1 i j |>.trans (hh.1 i j).symm) fun w => ?_
  by_cases hw : w = v
  · subst hw
    exact congrFun (congrFun hloc i) j
  · have hgw := congrFun (congrFun (hg.2 w hw) i) j
    have hhw := congrFun (congrFun (hh.2 w hw) i) j
    exact hgw.trans hhw.symm

lemma isInMaximalCompactAt_toGL_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    IsInMaximalCompactAt v (toGL (finitePlaceMatrix v A)) ↔ A ∈ finiteMaxCompact v := by
  have hAi : (A⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA
  constructor
  · rintro ⟨-, h1, h2⟩
    have hA1 : ∀ i j, Valued.v (A i j) ≤ 1 := fun i j => by
      have hi := h1 i j
      rw [localMatrix_toGL_finitePlaceMatrix v hA] at hi
      exact hi
    have hA2 : ∀ i j, Valued.v (A⁻¹ i j) ≤ 1 := fun i j => by
      have hi := h2 i j
      rw [toGL_finitePlaceMatrix_inv v hA, localMatrix_toGL_finitePlaceMatrix v hAi] at hi
      exact hi
    have hdet_le : Valued.v A.det ≤ 1 := by
      rw [Matrix.det_apply]
      refine Valued.v.map_sum_le fun σ _ => ?_
      have hs : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [Units.smul_def, zsmul_eq_mul, map_mul, hs, one_mul, map_prod]
      exact Finset.prod_le_one' fun i _ => hA1 (σ i) i
    have hdetinv_le : Valued.v (A⁻¹).det ≤ 1 := by
      rw [Matrix.det_apply]
      refine Valued.v.map_sum_le fun σ _ => ?_
      have hs : Valued.v ((Equiv.Perm.sign σ : ℤ) : v.adicCompletion K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp only [Units.smul_def, zsmul_eq_mul, map_mul, hs, one_mul, map_prod]
      exact Finset.prod_le_one' fun i _ => hA2 (σ i) i
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀] at hdetinv_le
    have hdet_ge : 1 ≤ Valued.v A.det := by
      have hv0 : Valued.v A.det ≠ 0 := (Valuation.ne_zero_iff _).mpr hA
      have hmul := mul_le_mul_right hdetinv_le (Valued.v A.det)
      rw [mul_one, mul_inv_cancel₀ hv0] at hmul
      exact hmul
    exact ⟨hA1, le_antisymm hdet_le hdet_ge⟩
  · intro hK
    refine ⟨isSupportedAt_toGL_finitePlaceMatrix v hA, ?_, ?_⟩
    · intro i j
      rw [localMatrix_toGL_finitePlaceMatrix v hA]
      exact hK.1 i j
    · intro i j
      rw [toGL_finitePlaceMatrix_inv v hA, localMatrix_toGL_finitePlaceMatrix v hAi]
      exact (finiteMaxCompact_inv v hK).1 i j

open Classical in
/-- Right `Kmax`-coset representatives for the `k`-th fundamental Hecke double coset `T_{v, k}`. -/
def heckeReps {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (n k : ℕ) : Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (hnfSet v hu n k).filter (fun B => ∀ i j, Valued.v (B⁻¹ i j) ≤ WithZero.exp (1 : ℤ))

open Classical in
lemma isHeckeCosetReps_heckeReps {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) (n k : ℕ) :
    IsHeckeCosetReps v k
      ((heckeReps v hu n k).image (fun B => toGL (finitePlaceMatrix v B))) := by
  classical
  constructor
  · intro r hr
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hBhnf, hBinv⟩ := Finset.mem_filter.mp hB
    have hBdet := hnfSet_det_ne_zero v hu hBhnf
    have hBmd := hnfSet_mem_matInt_and_det v hu hBhnf
    have hBi : (B⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hBdet
    refine ⟨isSupportedAt_toGL_finitePlaceMatrix v hBdet, ?_, ?_, ?_⟩
    · intro i j; rw [localMatrix_toGL_finitePlaceMatrix v hBdet]; exact hBmd.1 i j
    · intro i j
      rw [toGL_finitePlaceMatrix_inv v hBdet, localMatrix_toGL_finitePlaceMatrix v hBi]
      exact hBinv i j
    · rw [localMatrix_toGL_finitePlaceMatrix v hBdet]; exact hBmd.2
  · intro h ⟨hsupp, hint, hinv, hdet⟩
    let M := localMatrix v h
    have hMdet : M.det ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdet; exact WithZero.exp_ne_zero hdet.symm
    have hh_eq : h = toGL (finitePlaceMatrix v M) :=
      gla_eq_of_isSupportedAt v hsupp (isSupportedAt_toGL_finitePlaceMatrix v hMdet)
        (localMatrix_toGL_finitePlaceMatrix v hMdet).symm
    obtain ⟨B, hBhnf, k₀, hk₀, hMk⟩ := exists_hnf_rep v hu n k M hint hdet
    have hBdet := hnfSet_det_ne_zero v hu hBhnf
    have hB_in_hecke : B ∈ heckeReps v hu n k := by
      refine Finset.mem_filter.mpr ⟨hBhnf, fun i j => ?_⟩
      -- B⁻¹ = k₀⁻¹ * M⁻¹
      have hBinv_eq : B⁻¹ = k₀⁻¹ * M⁻¹ := by
        have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
        have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
        apply Matrix.inv_eq_right_inv
        rw [← hMk, Matrix.mul_assoc, ← Matrix.mul_assoc k₀, Matrix.mul_nonsing_inv _ hk₀u,
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hMu]
      have hMinv : ∀ a b, Valued.v (M⁻¹ a b) ≤ WithZero.exp (1 : ℤ) := fun a b => by
        have hi := hinv a b
        have hMi : (M⁻¹).det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hMdet
        rw [hh_eq, toGL_finitePlaceMatrix_inv v hMdet, localMatrix_toGL_finitePlaceMatrix v hMi] at hi
        exact hi
      rw [hBinv_eq, Matrix.mul_apply]
      refine Valued.v.map_sum_le fun l _ => ?_
      rw [map_mul]
      exact le_trans (mul_le_mul' ((finiteMaxCompact_inv v hk₀).1 i l) (hMinv l j)) (by simp)
    have hBm : B⁻¹ * M = k₀⁻¹ := by
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
      have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
      calc B⁻¹ * M = B⁻¹ * (M * k₀) * k₀⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc M, Matrix.mul_nonsing_inv _ hk₀u, Matrix.mul_one]
        _ = B⁻¹ * B * k₀⁻¹ := by rw [hMk]
        _ = k₀⁻¹ := by rw [Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
    have hBi : (B⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hBdet
    refine ⟨toGL (finitePlaceMatrix v B), ⟨Finset.mem_image_of_mem _ hB_in_hecke, ?_⟩, ?_⟩
    · rw [hh_eq, toGL_finitePlaceMatrix_inv v hBdet, ← toGL_finitePlaceMatrix_mul v hBi hMdet, hBm,
        isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v (finiteMaxCompact_inv v hk₀))]
      exact finiteMaxCompact_inv v hk₀
    · rintro r' ⟨hr'_mem, hr'_comp⟩
      obtain ⟨B', hB'mem, rfl⟩ := Finset.mem_image.mp hr'_mem
      have hB'hnf : B' ∈ hnfSet v hu n k := (Finset.mem_filter.mp hB'mem).1
      have hB'det := hnfSet_det_ne_zero v hu hB'hnf
      have hB'i : (B'⁻¹).det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hB'det
      rw [hh_eq, toGL_finitePlaceMatrix_inv v hB'det, ← toGL_finitePlaceMatrix_mul v hB'i hMdet,
        isInMaximalCompactAt_toGL_iff v (by rw [Matrix.det_mul]; exact mul_ne_zero hB'i hMdet)] at hr'_comp
      have hB'k : B' * ((B'⁻¹ * M) * k₀) = B := by
        have hB'u : IsUnit B'.det := isUnit_iff_ne_zero.mpr hB'det
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB'u, Matrix.one_mul, hMk]
      have hB'eq : B' = B := hnfSet_unique v hu hB'hnf hBhnf
        (finiteMaxCompact_mul v hr'_comp hk₀) hB'k
      rw [hB'eq]

lemma sum_heckeReps_eigen {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {φ : GLA K n → ℂ} {c : ℕ → ℂ} (heigen : IsSphericalHeckeEigenformAt φ v c)
    {k : ℕ} (hk : k ≤ n) (g : GLA K n) :
    ∑ B ∈ heckeReps v hu n k, φ (g * toGL (finitePlaceMatrix v B)) = c k * φ g := by
  classical
  have hinj : Set.InjOn (fun B : Matrix (Fin n) (Fin n) (v.adicCompletion K) =>
      toGL (finitePlaceMatrix v B)) (heckeReps v hu n k : Set _) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB₁).1
    have h2 := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB₂).1
    have hloc := congrArg (localMatrix v) heq
    rwa [localMatrix_toGL_finitePlaceMatrix v h1, localMatrix_toGL_finitePlaceMatrix v h2] at hloc
  rw [← Finset.sum_image (f := fun r => φ (g * r)) hinj]
  exact heigen.2 k hk _ (isHeckeCosetReps_heckeReps v hu n k) g

open Classical in
/-- Recursive multiplicity of `C` in the iterated product of fundamental Hecke operators `ks`. -/
def heckeMult {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} :
    List ℕ → Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℕ
  | [], C => if C ∈ finiteMaxCompact v then 1 else 0
  | k :: ks, C => ∑ B ∈ heckeReps v hu n k, heckeMult hu ks (B⁻¹ * C)

lemma heckeMult_right_Kmax {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (ks : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    {k₀ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk₀ : k₀ ∈ finiteMaxCompact v) :
    heckeMult v hu ks (C * k₀) = heckeMult v hu ks C := by
  induction ks generalizing C with
  | nil =>
    simp only [heckeMult]
    have hiff : C * k₀ ∈ finiteMaxCompact v ↔ C ∈ finiteMaxCompact v := by
      constructor
      · intro h
        have hku : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
        have heq : C = (C * k₀) * k₀⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hku, Matrix.mul_one]
        rw [heq]
        exact finiteMaxCompact_mul v h (finiteMaxCompact_inv v hk₀)
      · intro h; exact finiteMaxCompact_mul v h hk₀
    by_cases hC : C ∈ finiteMaxCompact v
    · rw [if_pos (hiff.mpr hC), if_pos hC]
    · rw [if_neg (mt hiff.mp hC), if_neg hC]
  | cons k ks ih =>
    simp only [heckeMult]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Matrix.mul_assoc]
    exact ih (B⁻¹ * C)

lemma heckeMult_left_Kmax {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (ks : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    {k₀ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk₀ : k₀ ∈ finiteMaxCompact v) :
    heckeMult v hu ks (k₀ * C) = heckeMult v hu ks C := by
  classical
  induction ks generalizing C k₀ with
  | nil =>
    simp only [heckeMult]
    have hiff : k₀ * C ∈ finiteMaxCompact v ↔ C ∈ finiteMaxCompact v := by
      constructor
      · intro h
        have hku : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
        have heq : C = k₀⁻¹ * (k₀ * C) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hku, Matrix.one_mul]
        rw [heq]
        exact finiteMaxCompact_mul v (finiteMaxCompact_inv v hk₀) h
      · intro h; exact finiteMaxCompact_mul v hk₀ h
    by_cases hC : C ∈ finiteMaxCompact v
    · rw [if_pos (hiff.mpr hC), if_pos hC]
    · rw [if_neg (mt hiff.mp hC), if_neg hC]
  | cons k ks ih =>
    simp only [heckeMult]
    -- Left multiplication by k₀⁻¹ permutes heckeReps v hu n k up to right Kmax
    have hrep : ∀ B ∈ heckeReps v hu n k,
        ∃ B' ∈ heckeReps v hu n k, ∃ u' ∈ finiteMaxCompact v, k₀⁻¹ * B = B' * u' := by
      intro B hB
      obtain ⟨hBhnf, hBinv⟩ := Finset.mem_filter.mp hB
      have hBmd := hnfSet_mem_matInt_and_det v hu hBhnf
      have hk₀i := finiteMaxCompact_inv v hk₀
      have hMint : k₀⁻¹ * B ∈ matInt v n := matInt_mul v hk₀i.1 hBmd.1
      have hMdet : Valued.v (k₀⁻¹ * B).det = WithZero.exp (-(k : ℤ)) := by
        rw [Matrix.det_mul, map_mul, hk₀i.2, hBmd.2, one_mul]
      obtain ⟨B', hB'hnf, w, hw, hMw⟩ := exists_hnf_rep v hu n k (k₀⁻¹ * B) hMint hMdet
      have hB'in : B' ∈ heckeReps v hu n k := by
        refine Finset.mem_filter.mpr ⟨hB'hnf, fun i j => ?_⟩
        have hB'inv : B'⁻¹ = w⁻¹ * B⁻¹ * k₀ := by
          have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
          have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hBhnf)
          have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
          have hk₀iu : IsUnit (k₀⁻¹).det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀i)
          apply Matrix.inv_eq_right_inv
          rw [← hMw]
          calc (k₀⁻¹ * B * w) * (w⁻¹ * B⁻¹ * k₀)
              = k₀⁻¹ * B * (w * w⁻¹) * B⁻¹ * k₀ := by simp only [Matrix.mul_assoc]
            _ = k₀⁻¹ * (B * B⁻¹) * k₀ := by
                rw [Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = k₀⁻¹ * k₀ := by rw [Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one]
            _ = 1 := Matrix.nonsing_inv_mul _ hk₀u
        rw [hB'inv, Matrix.mul_apply]
        refine Valued.v.map_sum_le fun l _ => ?_
        rw [map_mul, Matrix.mul_apply]
        have h1 : Valued.v (∑ r : Fin n, w⁻¹ i r * B⁻¹ r l) ≤ WithZero.exp (1 : ℤ) := by
          refine Valued.v.map_sum_le fun r _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul' ((finiteMaxCompact_inv v hw).1 i r) (hBinv r l)) (by simp)
        exact le_trans (mul_le_mul' h1 (hk₀.1 l j)) (by simp)
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      refine ⟨B', hB'in, w⁻¹, finiteMaxCompact_inv v hw, ?_⟩
      rw [← hMw, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]
    choose f hf_mem u' hu'_mem hfu' using fun B (hB : B ∈ heckeReps v hu n k) => hrep B hB
    refine Finset.sum_bij (fun B hB => f B hB) (fun B hB => hf_mem B hB) ?_ ?_ ?_
    · intro B₁ hB₁ B₂ hB₂ hfeq
      have heq1 := hfu' B₁ hB₁
      have heq2 := hfu' B₂ hB₂
      rw [hfeq] at heq1
      have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
      let v₁ := u' B₁ hB₁
      let v₂ := u' B₂ hB₂
      have hv₁ : v₁ ∈ finiteMaxCompact v := hu'_mem B₁ hB₁
      have hv₂ : v₂ ∈ finiteMaxCompact v := hu'_mem B₂ hB₂
      have hu1 := finiteMaxCompact_det_ne_zero v hv₁
      have hB12 : B₁ * (v₁⁻¹ * v₂) = B₂ := by
        have h1 : B₁ = k₀ * (f B₂ hB₂ * v₁) := by
          rw [← heq1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₀u, Matrix.one_mul]
        have h2 : B₂ = k₀ * (f B₂ hB₂ * v₂) := by
          rw [← heq2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₀u, Matrix.one_mul]
        calc B₁ * (v₁⁻¹ * v₂)
            = k₀ * (f B₂ hB₂ * v₁) * (v₁⁻¹ * v₂) := by rw [h1]
          _ = k₀ * (f B₂ hB₂ * (v₁ * v₁⁻¹) * v₂) := by simp only [Matrix.mul_assoc]
          _ = k₀ * (f B₂ hB₂ * v₂) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu1), Matrix.mul_one]
          _ = B₂ := h2.symm
      exact hnfSet_unique v hu (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1
        (finiteMaxCompact_mul v (finiteMaxCompact_inv v hv₁) hv₂) hB12
    · intro B' hB'
      -- Preimage is the HNF rep of k₀ * B'
      obtain ⟨hB'hnf, hB'inv⟩ := Finset.mem_filter.mp hB'
      have hB'md := hnfSet_mem_matInt_and_det v hu hB'hnf
      obtain ⟨B, hBhnf, w, hw, hMw⟩ := exists_hnf_rep v hu n k (k₀ * B')
        (matInt_mul v hk₀.1 hB'md.1) (by rw [Matrix.det_mul, map_mul, hk₀.2, hB'md.2, one_mul])
      have hBin : B ∈ heckeReps v hu n k := by
        refine Finset.mem_filter.mpr ⟨hBhnf, fun i j => ?_⟩
        have hBinv : B⁻¹ = w⁻¹ * B'⁻¹ * k₀⁻¹ := by
          have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
          have hB'u : IsUnit B'.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hB'hnf)
          have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
          apply Matrix.inv_eq_right_inv
          rw [← hMw]
          calc (k₀ * B' * w) * (w⁻¹ * B'⁻¹ * k₀⁻¹)
              = k₀ * B' * (w * w⁻¹) * B'⁻¹ * k₀⁻¹ := by simp only [Matrix.mul_assoc]
            _ = k₀ * (B' * B'⁻¹) * k₀⁻¹ := by
                rw [Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = k₀ * k₀⁻¹ := by rw [Matrix.mul_nonsing_inv _ hB'u, Matrix.mul_one]
            _ = 1 := Matrix.mul_nonsing_inv _ hk₀u
        rw [hBinv, Matrix.mul_apply]
        refine Valued.v.map_sum_le fun l _ => ?_
        rw [map_mul, Matrix.mul_apply]
        have h1 : Valued.v (∑ r : Fin n, w⁻¹ i r * B'⁻¹ r l) ≤ WithZero.exp (1 : ℤ) := by
          refine Valued.v.map_sum_le fun r _ => ?_
          rw [map_mul]
          exact le_trans (mul_le_mul' ((finiteMaxCompact_inv v hw).1 i r) (hB'inv r l)) (by simp)
        exact le_trans (mul_le_mul' h1 ((finiteMaxCompact_inv v hk₀).1 l j)) (by simp)
      refine ⟨B, hBin, ?_⟩
      have heq := hfu' B hBin
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
      have hrel : f B hBin * (u' B hBin * w⁻¹) = B' := by
        rw [← Matrix.mul_assoc, ← heq, ← hMw]
        calc k₀⁻¹ * (k₀ * B' * w) * w⁻¹
            = (k₀⁻¹ * k₀) * B' * (w * w⁻¹) := by simp only [Matrix.mul_assoc]
          _ = B' := by rw [Matrix.nonsing_inv_mul _ hk₀u, Matrix.mul_nonsing_inv _ hwu,
              Matrix.one_mul, Matrix.mul_one]
      exact hnfSet_unique v hu (Finset.mem_filter.mp (hf_mem B hBin)).1 hB'hnf
        (finiteMaxCompact_mul v (hu'_mem B hBin) (finiteMaxCompact_inv v hw)) hrel
    · intro B hB
      have heq := hfu' B hB
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
      have hfdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp (hf_mem B hB)).1
      have hu'det := finiteMaxCompact_det_ne_zero v (hu'_mem B hB)
      have hk₀det := finiteMaxCompact_det_ne_zero v hk₀
      have hinv_eq : B⁻¹ * k₀ = (u' B hB)⁻¹ * (f B hB)⁻¹ := by
        have h1 : B = k₀ * (f B hB * u' B hB) := by
          rw [← heq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk₀det),
            Matrix.one_mul]
        have hmul : (B⁻¹ * k₀) * (f B hB * u' B hB) = 1 := by
          rw [Matrix.mul_assoc, ← h1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBdet)]
        have hmul2 : ((u' B hB)⁻¹ * (f B hB)⁻¹) * (f B hB * u' B hB) = 1 := by
          calc ((u' B hB)⁻¹ * (f B hB)⁻¹) * (f B hB * u' B hB)
              = (u' B hB)⁻¹ * ((f B hB)⁻¹ * f B hB) * u' B hB := by simp only [Matrix.mul_assoc]
            _ = (u' B hB)⁻¹ * u' B hB := by
                rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfdet), Matrix.mul_one]
            _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu'det)
        have hfu_det : IsUnit (f B hB * u' B hB).det :=
          isUnit_iff_ne_zero.mpr (by rw [Matrix.det_mul]; exact mul_ne_zero hfdet hu'det)
        calc B⁻¹ * k₀ = (B⁻¹ * k₀) * ((f B hB * u' B hB) * (f B hB * u' B hB)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hfu_det, Matrix.mul_one]
          _ = ((B⁻¹ * k₀) * (f B hB * u' B hB)) * (f B hB * u' B hB)⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = (((u' B hB)⁻¹ * (f B hB)⁻¹) * (f B hB * u' B hB)) * (f B hB * u' B hB)⁻¹ := by
              rw [hmul, hmul2]
          _ = (u' B hB)⁻¹ * (f B hB)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hfu_det, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hinv_eq, Matrix.mul_assoc]
      exact ih ((f B hB)⁻¹ * C) (finiteMaxCompact_inv v (hu'_mem B hB))

lemma heckeMult_eq_zero_of_not_int_or_det {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (ks : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    heckeMult v hu ks C ≠ 0 →
      C ∈ matInt v n ∧ Valued.v C.det = WithZero.exp (-(ks.sum : ℤ)) := by
  induction ks generalizing C with
  | nil =>
    intro hne
    simp only [heckeMult, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
    exact ⟨hne.1, by simpa using hne.2⟩
  | cons k ks ih =>
    intro hne
    simp only [heckeMult] at hne
    obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hInt, hDet⟩ := ih (B⁻¹ * C) hBne
    have hBhnf := (Finset.mem_filter.mp hB).1
    have hBmd := hnfSet_mem_matInt_and_det v hu hBhnf
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hBhnf)
    have hCeq : C = B * (B⁻¹ * C) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul]
    rw [hCeq]
    refine ⟨matInt_mul v hBmd.1 hInt, ?_⟩
    rw [Matrix.det_mul, map_mul, hBmd.2, hDet, ← WithZero.exp_add]
    congr 1; simp; omega

/-- Fundamental exponent vector `(1,...,1,0,...,0)` with `k` ones. -/
def fundExp (n k : ℕ) : Fin n → ℤ := fun i => if i.1 < k then 1 else 0

lemma fundExp_antitone (n k : ℕ) : Antitone (fundExp n k) := by
  intro i j hij
  dsimp [fundExp]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · exact le_rfl

lemma heckeReps_snf {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ}
    {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hB : B ∈ heckeReps v hu n k) :
    ∃ k₁ ∈ finiteMaxCompact v, ∃ k₂ ∈ finiteMaxCompact v,
      B = k₁ * Matrix.diagonal (fun i => u ^ fundExp n k i) * k₂ := by
  obtain ⟨hBhnf, hBinv⟩ := Finset.mem_filter.mp hB
  have hBmd := hnfSet_mem_matInt_and_det v hu hBhnf
  have hBdet := hnfSet_det_ne_zero v hu hBhnf
  obtain ⟨k₁, hk₁, k₂, hk₂, b, hb_anti, hB_snf⟩ := exists_smith_normal_form v hu n B hBdet
  -- Show b = fundExp n k
  have hb_nonneg : ∀ i : Fin n, 0 ≤ b i := by
    intro i
    have hD : Matrix.diagonal (fun j => u ^ (b j)) = k₁⁻¹ * B * k₂⁻¹ := by
      have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
      have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
      calc Matrix.diagonal (fun j => u ^ (b j))
          = (k₁⁻¹ * k₁) * Matrix.diagonal (fun j => u ^ (b j)) * (k₂ * k₂⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul, Matrix.mul_one]
        _ = k₁⁻¹ * (k₁ * Matrix.diagonal (fun j => u ^ (b j)) * k₂) * k₂⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = k₁⁻¹ * B * k₂⁻¹ := by rw [hB_snf]
    have hv : Valued.v (u ^ (b i)) ≤ 1 := by
      have hmem := matInt_mul v (matInt_mul v (finiteMaxCompact_inv v hk₁).1 hBmd.1)
        (finiteMaxCompact_inv v hk₂).1
      rw [← hD] at hmem
      simpa using hmem i i
    rw [val_zpow_uniformizer v hu] at hv
    change WithZero.exp (-b i) ≤ WithZero.exp (0 : ℤ) at hv
    rw [WithZero.exp_le_exp] at hv
    omega
  have hb_le_one : ∀ i : Fin n, b i ≤ 1 := by
    intro i
    have hDi : Matrix.diagonal (fun j => u ^ (-b j)) = k₂ * B⁻¹ * k₁ := by
      have hu0 := uniformizer_ne_zero v hu
      have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
      have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
      have hBinv_eq : B⁻¹ = k₂⁻¹ * Matrix.diagonal (fun j => u ^ (-b j)) * k₁⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [hB_snf]
        have hdd : Matrix.diagonal (fun j : Fin n => u ^ (b j)) *
            Matrix.diagonal (fun j : Fin n => u ^ (-b j)) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext p q; by_cases hpq : p = q
          · subst hpq
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← zpow_add₀ hu0, add_neg_cancel, zpow_zero]
          · simp [hpq]
        calc k₁ * Matrix.diagonal (fun j => u ^ b j) * k₂ *
              (k₂⁻¹ * Matrix.diagonal (fun j => u ^ (-b j)) * k₁⁻¹)
            = k₁ * Matrix.diagonal (fun j => u ^ b j) * (k₂ * k₂⁻¹) *
              Matrix.diagonal (fun j => u ^ (-b j)) * k₁⁻¹ := by simp only [Matrix.mul_assoc]
          _ = k₁ * (Matrix.diagonal (fun j => u ^ b j) *
              Matrix.diagonal (fun j => u ^ (-b j))) * k₁⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = k₁ * k₁⁻¹ := by rw [hdd, Matrix.mul_one]
          _ = 1 := Matrix.mul_nonsing_inv _ h1
      rw [hBinv_eq]
      calc Matrix.diagonal (fun j => u ^ (-b j))
          = (k₂ * k₂⁻¹) * Matrix.diagonal (fun j => u ^ (-b j)) * (k₁⁻¹ * k₁) := by
              rw [Matrix.mul_nonsing_inv _ h2, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul, Matrix.mul_one]
        _ = k₂ * (k₂⁻¹ * Matrix.diagonal (fun j => u ^ (-b j)) * k₁⁻¹) * k₁ := by
              simp only [Matrix.mul_assoc]
    have hv : Valued.v (u ^ (-b i)) ≤ WithZero.exp (1 : ℤ) := by
      have hent : u ^ (-b i) = (k₂ * B⁻¹ * k₁) i i := by rw [← hDi]; simp
      rw [hent, Matrix.mul_apply]
      refine Valued.v.map_sum_le fun l _ => ?_
      rw [map_mul, Matrix.mul_apply]
      have h1 : Valued.v (∑ j : Fin n, k₂ i j * B⁻¹ j l) ≤ WithZero.exp (1 : ℤ) := by
        refine Valued.v.map_sum_le fun j _ => ?_
        rw [map_mul]
        exact le_trans (mul_le_mul' (hk₂.1 i j) (hBinv j l)) (by simp)
      exact le_trans (mul_le_mul' h1 (hk₁.1 l i)) (by simp)
    rw [val_zpow_uniformizer v hu, neg_neg, WithZero.exp_le_exp] at hv
    exact hv
  have hb_sum : ∑ i : Fin n, b i = (k : ℤ) := by
    have hdet : Valued.v B.det = WithZero.exp (-(∑ i : Fin n, b i)) := by
      rw [hB_snf, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
        Matrix.det_diagonal, map_prod]
      have hterm : ∀ i : Fin n, Valued.v (u ^ (b i)) = WithZero.exp (-b i) := fun i =>
        val_zpow_uniformizer v hu (b i)
      simp_rw [hterm]
      have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
          ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
      rw [hsum, Finset.sum_neg_distrib]
    rw [hBmd.2] at hdet
    have h' := WithZero.exp_injective hdet
    omega
  have hb_eq : b = fundExp n k := by
    have hcount : (Finset.univ.filter fun i : Fin n => b i = 1).card = k := by
      have hsum' : ∑ i : Fin n, b i = ((Finset.univ.filter fun i : Fin n => b i = 1).card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => b i = 1)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ b i = 1), b i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne : b i ≠ 1 := (Finset.mem_filter.mp hi).2
            have hge := hb_nonneg i
            have hle := hb_le_one i
            omega
        rw [h0, add_zero]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => b i = 1), b i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => b i = 1), (1 : ℤ) :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      omega
    ext i
    dsimp [fundExp]
    split_ifs with hi
    · by_contra hne
      have hbi0 : b i = 0 := by have := hb_nonneg i; have := hb_le_one i; omega
      have hsub : (Finset.univ.filter fun j : Fin n => b j = 1) ⊆
          (Finset.univ.filter fun j : Fin n => j.1 < i.1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hge
        have hle : b j ≤ b i := hb_anti (show i ≤ j from not_lt.mp hge)
        omega
      have hle_card : k ≤ i.1 := by
        rw [← hcount]
        calc (Finset.univ.filter fun j : Fin n => b j = 1).card
            ≤ (Finset.univ.filter fun j : Fin n => j.1 < i.1).card := Finset.card_le_card hsub
          _ ≤ i.1 := by
              have hcard_lt : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = i.1 := by
                have hbij : (Finset.univ.filter fun j : Fin n => j.1 < i.1) =
                    (Finset.range i.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.2⟩) := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach]
                  constructor
                  · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
                  · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
                rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
                  Finset.card_attach, Finset.card_range]
              omega
      omega
    · by_contra hne
      have hbi1 : b i = 1 := by have := hb_nonneg i; have := hb_le_one i; omega
      have hsub : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) ⊆
          (Finset.univ.filter fun j : Fin n => b j = 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        have hge : b i ≤ b j := hb_anti (show j ≤ i from hj.2)
        have hle := hb_le_one j
        omega
      have hle_card : i.1 + 1 ≤ k := by
        rw [← hcount]
        have hcard_le : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).card = i.1 + 1 := by
          have hbij : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) =
              (Finset.range (i.1 + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; have := i.2; omega⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩; dsimp; have := Finset.mem_range.mp hx; omega
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        rw [← hcard_le]
        exact Finset.card_le_card hsub
      omega
  exact ⟨k₁, hk₁, k₂, hk₂, hb_eq ▸ hB_snf⟩

lemma val_minor_heckeReps_le {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k r : ℕ} (_hk : k ≤ n) (hr : r ≤ n)
    {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hB : B ∈ heckeReps v hu n k)
    (I J : Fin r → Fin n) :
    Valued.v ((B.submatrix I J).det) ≤
      WithZero.exp (-(∑ j : Fin r, fundExp n k ⟨n - r + j.1, by omega⟩)) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hB_snf⟩ := heckeReps_snf v hu hB
  rw [hB_snf]
  have hleft : ∀ I' J' : Fin r → Fin n,
      Valued.v (((k₁ * Matrix.diagonal (fun i => u ^ (fundExp n k i))).submatrix I' J').det) ≤
        1 * WithZero.exp (-(∑ j : Fin r, fundExp n k ⟨n - r + j.1, by omega⟩)) := fun I' J' =>
    val_minor_mul_le v (val_minor_le_one_of_matInt v hk₁.1)
      (val_minor_diag_le v hr hu (fundExp n k) (fundExp_antitone n k)) I' J'
  simpa using val_minor_mul_le v hleft (val_minor_le_one_of_matInt v hk₂.1) I J

lemma heckeMult_minor_bound {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n r : ℕ} (hr : r ≤ n) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k ≤ n)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (hne : heckeMult v hu ks C ≠ 0) (I J : Fin r → Fin n) :
    Valued.v ((C.submatrix I J).det) ≤
      WithZero.exp (-((ks.map fun k => ∑ j : Fin r, fundExp n k ⟨n - r + j.1, by omega⟩).sum)) := by
  induction ks generalizing C I J with
  | nil =>
    simp only [heckeMult, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
    simp only [List.map_nil, List.sum_nil, neg_zero]
    exact val_minor_le_one_of_matInt v hne.1 I J
  | cons k ks ih =>
    simp only [heckeMult] at hne
    obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hBhnf := (Finset.mem_filter.mp hB).1
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hBhnf)
    have hCeq : C = B * (B⁻¹ * C) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul]
    rw [hCeq]
    have h1 := val_minor_heckeReps_le v hu (hks k (by simp)) hr hB
    have h2 := ih (fun x hx => hks x (by simp [hx])) (B⁻¹ * C) hBne
    have hmul := val_minor_mul_le v h1 h2 I J
    refine hmul.trans_eq ?_
    rw [← WithZero.exp_add]
    congr 1
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Iterated action of fundamental Hecke operators indexed by `ks`. -/
def iterHecke {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    (φ : GLA K n → ℂ) : List ℕ → GLA K n → ℂ
  | [], g => φ g
  | k :: ks, g => ∑ B ∈ heckeReps v hu n k, iterHecke hu φ ks (g * toGL (finitePlaceMatrix v B))

lemma iterHecke_eigen {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {φ : GLA K n → ℂ} {c : ℕ → ℂ} (heigen : IsSphericalHeckeEigenformAt φ v c)
    (ks : List ℕ) (hks : ∀ k ∈ ks, k ≤ n) (g : GLA K n) :
    iterHecke v hu φ ks g = (ks.map c).prod * φ g := by
  induction ks generalizing g with
  | nil => simp [iterHecke]
  | cons k ks ih =>
    simp only [iterHecke, List.map_cons, List.prod_cons]
    have hterm : ∀ B ∈ heckeReps v hu n k,
        iterHecke v hu φ ks (g * toGL (finitePlaceMatrix v B)) =
          (ks.map c).prod * φ (g * toGL (finitePlaceMatrix v B)) := fun B _ =>
      ih (fun x hx => hks x (by simp [hx])) _
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_heckeReps_eigen v hu heigen (hks k (by simp)) g]
    ring

lemma iterHecke_eq_sum_hnf {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {φ : GLA K n → ℂ}
    (hK : ∀ g (k : Matrix (Fin n) (Fin n) (v.adicCompletion K)),
      k ∈ finiteMaxCompact v → φ (g * toGL (finitePlaceMatrix v k)) = φ g)
    (ks : List ℕ) (g : GLA K n) :
    iterHecke v hu φ ks g =
      ∑ C ∈ hnfSet v hu n ks.sum, (heckeMult v hu ks C : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
  classical
  induction ks generalizing g with
  | nil =>
    have h1_int : (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)) ∈ matInt v n :=
      (one_mem_finiteMaxCompact v n).1
    have h1_det : Valued.v (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)).det =
        WithZero.exp (-(0 : ℕ) : ℤ) := by simp
    obtain ⟨B₀, hB₀, k₀, hk₀, h1k₀⟩ := exists_hnf_rep v hu n 0 1 h1_int h1_det
    have hB₀K : B₀ ∈ finiteMaxCompact v := by
      have : B₀ = k₀ := by simpa using h1k₀.symm
      rwa [this]
    have hsing : hnfSet v hu n 0 = {B₀} := by
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hC
        have hCmd := hnfSet_mem_matInt_and_det v hu hC
        have hCK : C ∈ finiteMaxCompact v := ⟨hCmd.1, by simpa using hCmd.2⟩
        have hB₀u : IsUnit B₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hB₀K)
        have heq : B₀ * (B₀⁻¹ * C) = C := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₀u, Matrix.one_mul]
        exact (hnfSet_unique v hu hB₀ hC (finiteMaxCompact_mul v (finiteMaxCompact_inv v hB₀K) hCK) heq).symm
      · rintro rfl; exact hB₀
    simp only [iterHecke, List.sum_nil, hsing, Finset.sum_singleton, heckeMult, if_pos hB₀K,
      Nat.cast_one, one_mul, hK g B₀ hB₀K]
  | cons k ks ih =>
    simp only [iterHecke, List.sum_cons]
    have h1 : ∀ B ∈ heckeReps v hu n k,
        iterHecke v hu φ ks (g * toGL (finitePlaceMatrix v B)) =
          ∑ A ∈ hnfSet v hu n ks.sum,
            (heckeMult v hu ks A : ℂ) * φ (g * toGL (finitePlaceMatrix v (B * A))) := by
      intro B hB
      rw [ih]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
      have hAdet := hnfSet_det_ne_zero v hu hA
      rw [toGL_finitePlaceMatrix_mul v hBdet hAdet, mul_assoc]
    rw [Finset.sum_congr rfl h1]
    -- Reindex the double sum over (B, A) by C = hnfRep(B * A) ∈ hnfSet (k + ks.sum)
    have hrep : ∀ B ∈ heckeReps v hu n k, ∀ A ∈ hnfSet v hu n ks.sum,
        ∃ C ∈ hnfSet v hu n (k + ks.sum), ∃ w ∈ finiteMaxCompact v, (B * A) * w = C := by
      intro B hB A hA
      have hBmd := hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1
      have hAmd := hnfSet_mem_matInt_and_det v hu hA
      have hdet : Valued.v (B * A).det = WithZero.exp (-((k + ks.sum : ℕ) : ℤ)) := by
        rw [Matrix.det_mul, map_mul, hBmd.2, hAmd.2, ← WithZero.exp_add]
        congr 1; push_cast; ring
      exact exists_hnf_rep v hu n (k + ks.sum) (B * A) (matInt_mul v hBmd.1 hAmd.1) hdet
    -- For each B ∈ heckeReps k and A ∈ hnfSet ks.sum, pick its unique C ∈ hnfSet (k + ks.sum)
    let pickC (B : Matrix (Fin n) (Fin n) (v.adicCompletion K))
        (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
      if h : B ∈ heckeReps v hu n k ∧ A ∈ hnfSet v hu n ks.sum then
        (hrep B h.1 A h.2).choose
      else 1
    have hpick_spec : ∀ B ∈ heckeReps v hu n k, ∀ A ∈ hnfSet v hu n ks.sum,
        pickC B A ∈ hnfSet v hu n (k + ks.sum) ∧
        ∃ w ∈ finiteMaxCompact v, (B * A) * w = pickC B A := fun B hB A hA => by
      dsimp [pickC]
      rw [dif_pos ⟨hB, hA⟩]
      exact (hrep B hB A hA).choose_spec
    have hphi_eq : ∀ B ∈ heckeReps v hu n k, ∀ A ∈ hnfSet v hu n ks.sum,
        φ (g * toGL (finitePlaceMatrix v (B * A))) =
          φ (g * toGL (finitePlaceMatrix v (pickC B A))) := by
      intro B hB A hA
      obtain ⟨hC, w, hw, hBAw⟩ := hpick_spec B hB A hA
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
      have hAdet := hnfSet_det_ne_zero v hu hA
      have hBAdet : (B * A).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hBdet hAdet
      have hwdet := finiteMaxCompact_det_ne_zero v hw
      rw [← hBAw, toGL_finitePlaceMatrix_mul v hBAdet hwdet, ← mul_assoc, hK _ w hw]
    -- Rewrite each term using pickC and fiber over C ∈ hnfSet (k + ks.sum)
    have hstep1 : ∑ B ∈ heckeReps v hu n k, ∑ A ∈ hnfSet v hu n ks.sum,
          (heckeMult v hu ks A : ℂ) * φ (g * toGL (finitePlaceMatrix v (B * A))) =
        ∑ B ∈ heckeReps v hu n k, ∑ C ∈ hnfSet v hu n (k + ks.sum),
          (heckeMult v hu ks (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBhnf := (Finset.mem_filter.mp hB).1
      have hBdet := hnfSet_det_ne_zero v hu hBhnf
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
      -- Map A ↦ pickC B A is injective on hnfSet ks.sum!
      have hinj : Set.InjOn (pickC B) (hnfSet v hu n ks.sum) := by
        intro A₁ hA₁ A₂ hA₂ heq
        obtain ⟨-, w₁, hw₁, h1⟩ := hpick_spec B hB A₁ hA₁
        obtain ⟨-, w₂, hw₂, h2⟩ := hpick_spec B hB A₂ hA₂
        rw [heq] at h1
        have hBA : B * A₁ * w₁ = B * A₂ * w₂ := h1.trans h2.symm
        have hw₂u : IsUnit w₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw₂)
        have hA12 : A₁ * (w₁ * w₂⁻¹) = A₂ := by
          have h3 : B * (A₁ * w₁) = B * (A₂ * w₂) := by simpa [Matrix.mul_assoc] using hBA
          have h4 : A₁ * w₁ = A₂ * w₂ := by
            have := congrArg (B⁻¹ * ·) h3
            simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu] using this
          calc A₁ * (w₁ * w₂⁻¹) = (A₁ * w₁) * w₂⁻¹ := by rw [Matrix.mul_assoc]
            _ = (A₂ * w₂) * w₂⁻¹ := by rw [h4]
            _ = A₂ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw₂u, Matrix.mul_one]
        exact hnfSet_unique v hu hA₁ hA₂ (finiteMaxCompact_mul v hw₁ (finiteMaxCompact_inv v hw₂)) hA12
      -- Compare sum over A with sum over C via Finset.sum_nbij / sum_image
      calc ∑ A ∈ hnfSet v hu n ks.sum,
            (heckeMult v hu ks A : ℂ) * φ (g * toGL (finitePlaceMatrix v (B * A)))
          = ∑ A ∈ hnfSet v hu n ks.sum,
            (heckeMult v hu ks (B⁻¹ * pickC B A) : ℂ) * φ (g * toGL (finitePlaceMatrix v (pickC B A))) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              rw [hphi_eq B hB A hA]
              obtain ⟨-, w, hw, hBAw⟩ := hpick_spec B hB A hA
              have hinv : B⁻¹ * pickC B A = A * w := by
                rw [← hBAw, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹,
                  Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
              rw [hinv, heckeMult_right_Kmax v hu ks A hw]
        _ = ∑ C ∈ (hnfSet v hu n ks.sum).image (pickC B),
            (heckeMult v hu ks (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
              rw [Finset.sum_image hinj]
        _ = ∑ C ∈ hnfSet v hu n (k + ks.sum),
            (heckeMult v hu ks (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
              refine Finset.sum_subset ?_ ?_
              · intro C hC
                obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
                exact (hpick_spec B hB A hA).1
              · intro C hChnf hCnot
                -- If heckeMult ks (B⁻¹ * C) ≠ 0 then B⁻¹ * C ∈ matInt and det = exp(-ks.sum),
                -- so its HNF rep A satisfies pickC B A = C, contradiction!
                suffices h0 : heckeMult v hu ks (B⁻¹ * C) = 0 by simp [h0]
                by_contra hne
                obtain ⟨hBCint, hBCdet⟩ := heckeMult_eq_zero_of_not_int_or_det v hu ks (B⁻¹ * C) hne
                obtain ⟨A, hAhnf, w, hw, hBCw⟩ := exists_hnf_rep v hu n ks.sum (B⁻¹ * C) hBCint hBCdet
                obtain ⟨hC', w', hw', hBAw'⟩ := hpick_spec B hB A hAhnf
                have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
                have hBA_eq : B * A = C * w := by
                  rw [← hBCw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
                    Matrix.one_mul]
                have hCw : C * (w * w') = pickC B A := by
                  rw [← Matrix.mul_assoc, ← hBA_eq, hBAw']
                have hCeq : C = pickC B A :=
                  hnfSet_unique v hu hChnf hC' (finiteMaxCompact_mul v hw hw') hCw
                exact hCnot (Finset.mem_image.mpr ⟨A, hAhnf, hCeq.symm⟩)
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_mul]
    simp only [heckeMult, Nat.cast_sum]

lemma heckeMult_pos_of_diag_list {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (ks : List ℕ) (hks : ∀ k ∈ ks, k ≤ n) :
    0 < heckeMult v hu ks
      (Matrix.diagonal fun i : Fin n => u ^ ((ks.map fun k => fundExp n k i).sum)) := by
  induction ks with
  | nil =>
    have h1 : Matrix.diagonal (fun _ : Fin n => u ^ (0 : ℤ)) = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp only [List.map_nil, List.sum_nil]
    rw [h1]
    simp only [heckeMult, if_pos (one_mem_finiteMaxCompact v n)]
    exact Nat.one_pos
  | cons k ks ih =>
    simp only [heckeMult]
    have hk : k ≤ n := hks k (by simp)
    -- Exhibit B ∈ heckeReps k with diag(u^(fundExp k)) * w = B
    let Dk : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
      Matrix.diagonal (fun i => u ^ (fundExp n k i))
    have hDk_int : Dk ∈ matInt v n := fun i j => by
      by_cases hij : i = j
      · subst hij
        simp only [Dk, Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu, fundExp]
        split_ifs
        · change WithZero.exp (-1 : ℤ) ≤ WithZero.exp (0 : ℤ); exact WithZero.exp_le_exp.mpr (by omega)
        · simp
      · simp [Dk, hij]
    have hDk_det : Valued.v Dk.det = WithZero.exp (-(k : ℤ)) := by
      rw [Matrix.det_diagonal, map_prod]
      have hterm : ∀ i : Fin n, Valued.v (u ^ (fundExp n k i)) = WithZero.exp (-fundExp n k i) :=
        fun i => val_zpow_uniformizer v hu _
      simp_rw [hterm]
      have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
          ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
      rw [hsum, Finset.sum_neg_distrib]
      congr 1; congr 1
      have hcnt : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
        have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k) =
            (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
          constructor
          · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      simp [fundExp, hcnt]
    obtain ⟨B, hBhnf, w, hw, hDkw⟩ := exists_hnf_rep v hu n k Dk hDk_int hDk_det
    have hu0 := uniformizer_ne_zero v hu
    have hB_in : B ∈ heckeReps v hu n k := by
      refine Finset.mem_filter.mpr ⟨hBhnf, fun i j => ?_⟩
      have hDk_inv : Dk⁻¹ = Matrix.diagonal (fun r => u ^ (-fundExp n k r)) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.diagonal_mul_diagonal]
        ext p q; by_cases hpq : p = q
        · subst hpq
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [← zpow_add₀ hu0, add_neg_cancel, zpow_zero]
        · simp [hpq]
      have hBinv : B⁻¹ = w⁻¹ * Dk⁻¹ := by
        have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
        have hDku : IsUnit Dk.det := isUnit_iff_ne_zero.mpr (by
          intro h0; rw [h0, map_zero] at hDk_det; exact WithZero.exp_ne_zero hDk_det.symm)
        apply Matrix.inv_eq_right_inv
        rw [← hDkw, Matrix.mul_assoc, ← Matrix.mul_assoc w, Matrix.mul_nonsing_inv _ hwu,
          Matrix.one_mul, Matrix.mul_nonsing_inv _ hDku]
      rw [hBinv, hDk_inv, Matrix.mul_diagonal, map_mul, val_zpow_uniformizer v hu, neg_neg]
      have hf1 : WithZero.exp (fundExp n k j) ≤ WithZero.exp (1 : ℤ) := by
        rw [WithZero.exp_le_exp]; dsimp [fundExp]; split_ifs <;> omega
      exact le_trans (mul_le_mul' ((finiteMaxCompact_inv v hw).1 i j) hf1) (by simp)
    have hterm_pos : 0 < heckeMult v hu ks
        (B⁻¹ * Matrix.diagonal fun i : Fin n => u ^ ((List.map (fun k => fundExp n k i) (k :: ks)).sum)) := by
      have hD_split : Matrix.diagonal (fun i : Fin n => u ^ ((List.map (fun k => fundExp n k i) (k :: ks)).sum)) =
          Dk * Matrix.diagonal (fun i : Fin n => u ^ ((ks.map fun k => fundExp n k i).sum)) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext p q; by_cases hpq : p = q
        · subst hpq; simp [List.map_cons, List.sum_cons, zpow_add₀ hu0]
        · simp [hpq]
      have hDku : IsUnit Dk.det := isUnit_iff_ne_zero.mpr (by
        intro h0; rw [h0, map_zero] at hDk_det; exact WithZero.exp_ne_zero hDk_det.symm)
      have hBinvDk : B⁻¹ * Dk = w⁻¹ := by
        have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hBhnf)
        have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
        calc B⁻¹ * Dk = B⁻¹ * (Dk * w) * w⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc Dk, Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]
          _ = B⁻¹ * B * w⁻¹ := by rw [hDkw]
          _ = w⁻¹ := by rw [Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
      rw [hD_split, ← Matrix.mul_assoc, hBinvDk,
        heckeMult_left_Kmax v hu ks _ (finiteMaxCompact_inv v hw)]
      exact ih (fun x hx => hks x (by simp [hx]))
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun X => heckeMult v hu ks
        (X⁻¹ * Matrix.diagonal fun i : Fin n => u ^ ((List.map (fun k => fundExp n k i) (k :: ks)).sum)))
        (fun _ _ => Nat.zero_le _) hB_in)

open Classical in
/-- Double coset representatives in `hnfSet` for antitone nonneg exponents `a : Fin n → ℕ`. -/
def dcReps {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    (a : Fin n → ℕ) : Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (hnfSet v hu n (∑ i, a i)).filter (fun B =>
    ∃ k₁ ∈ finiteMaxCompact v, ∃ k₂ ∈ finiteMaxCompact v,
      B = k₁ * Matrix.diagonal (fun i => u ^ (a i : ℤ)) * k₂)

lemma dcReps_nonempty {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    (a : Fin n → ℕ) : (dcReps v hu a).Nonempty := by
  classical
  let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) := Matrix.diagonal (fun i => u ^ (a i : ℤ))
  have hDint : D ∈ matInt v n := fun i j => by
    by_cases h : i = j
    · subst h; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
      change WithZero.exp (-(a i : ℤ)) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by omega)
    · simp [D, h]
  have hDdet : Valued.v D.det = WithZero.exp (-((∑ i : Fin n, a i : ℕ) : ℤ)) := by
    rw [Matrix.det_diagonal, map_prod]
    have hterm : ∀ i : Fin n, Valued.v (u ^ (a i : ℤ)) = WithZero.exp (-(a i : ℤ)) := fun i =>
      val_zpow_uniformizer v hu _
    simp_rw [hterm]
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
        ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
    rw [hsum, Finset.sum_neg_distrib, Nat.cast_sum]
  obtain ⟨B, hBhnf, w, hw, hDw⟩ := exists_hnf_rep v hu n (∑ i, a i) D hDint hDdet
  refine ⟨B, Finset.mem_filter.mpr ⟨hBhnf, 1, one_mem_finiteMaxCompact v n, w, hw, ?_⟩⟩
  rw [Matrix.one_mul, hDw]

/-- Every nonneg double-coset Hecke operator acts on a spherical eigenform `φ` by a scalar. -/
lemma exists_dc_eigenvalue_nat {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {φ : GLA K n → ℂ} {c : ℕ → ℂ} (heigen : IsSphericalHeckeEigenformAt φ v c) :
    ∀ a : Fin n → ℕ, Antitone a →
      ∃ lam : ℂ, ∀ g : GLA K n,
        ∑ B ∈ dcReps v hu a, φ (g * toGL (finitePlaceMatrix v B)) = lam * φ g := by
  classical
  have hK : ∀ g (k : Matrix (Fin n) (Fin n) (v.adicCompletion K)),
      k ∈ finiteMaxCompact v → φ (g * toGL (finitePlaceMatrix v k)) = φ g := fun g k hk =>
    heigen.1 g _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk)).mpr hk)
  let weight (a : Fin n → ℕ) : ℕ := ∑ i : Fin n, (n - i.1) * a i
  suffices hstrong : ∀ W : ℕ, ∀ a : Fin n → ℕ, Antitone a → weight a = W →
      ∃ lam : ℂ, ∀ g : GLA K n,
        ∑ B ∈ dcReps v hu a, φ (g * toGL (finitePlaceMatrix v B)) = lam * φ g by
    intro a ha
    exact hstrong (weight a) a ha rfl
  intro W
  induction W using Nat.strong_induction_on with
  | h W ihW =>
    intro a ha hW
    -- Build the list ks with multiplicity d_k = a_k - a_{k+1} of (k + 1)
    let mult (k : Fin n) : ℕ := if h : k.1 + 1 < n then a k - a ⟨k.1 + 1, h⟩ else a k
    let ks : List ℕ := (List.finRange n).flatMap fun k => List.replicate (mult k) (k.1 + 1)
    have hks_le : ∀ k ∈ ks, k ≤ n := by
      intro k hk
      rw [List.mem_flatMap] at hk
      obtain ⟨j, -, hj⟩ := hk
      rw [List.mem_replicate] at hj
      omega
    -- Verify that for each i : Fin n, (ks.map (fun k => fundExp n k i)).sum = (a i : ℤ)
    have hks_exp : ∀ i : Fin n, (ks.map fun k => fundExp n k i).sum = (a i : ℤ) := by
      intro i
      have hfm : (ks.map fun k => fundExp n k i).sum =
          ∑ k : Fin n, (mult k : ℤ) * fundExp n (k.1 + 1) i := by
        dsimp [ks]
        rw [List.map_flatMap]
        have hsum_fm : ∀ (l : List (Fin n)) (g : Fin n → List ℤ),
            (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
          intro l g
          induction l with
          | nil => simp
          | cons x l ihl => simp [List.flatMap_cons, List.sum_append, ihl]
        rw [hsum_fm]
        have hsum_finRange : ∀ f : Fin n → ℤ, ((List.finRange n).map f).sum = ∑ k : Fin n, f k := fun f => by
          rw [← Fin.sum_univ_def]
        rw [← hsum_finRange]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        simp [List.map_replicate, List.sum_replicate]
      rw [hfm]
      -- fundExp n (k.1 + 1) i = 1 iff i ≤ k
      have hsum_ge : ∑ k : Fin n, (mult k : ℤ) * fundExp n (k.1 + 1) i =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), (mult k : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => i ≤ k)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ i ≤ k),
            (mult k : ℤ) * fundExp n (k.1 + 1) i = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hlt : k.1 < i.1 := not_le.mp (Finset.mem_filter.mp hk).2
            have hf0 : fundExp n (k.1 + 1) i = 0 := if_neg (by omega)
            rw [hf0, mul_zero]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : i.1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        have hf1 : fundExp n (k.1 + 1) i = 1 := if_pos (by omega)
        rw [hf1, mul_one]
      rw [hsum_ge]
      -- Telescoping sum ∑_{k ≥ i} (a k - a (k + 1)) = a i
      have htel : ∀ t : ℕ, ∀ j : Fin n, n - 1 - j.1 = t →
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), (mult k : ℤ) = (a j : ℤ) := by
        intro t
        induction t with
        | zero =>
          intro j hj
          have hsing : Finset.univ.filter (fun k : Fin n => j ≤ k) = {j} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by omega), fun h => h ▸ le_rfl⟩
          rw [hsing, Finset.sum_singleton]
          dsimp [mult]
          rw [dif_neg (by omega)]
        | succ t iht =>
          intro j hj
          let j' : Fin n := ⟨j.1 + 1, by omega⟩
          have hsplit : Finset.univ.filter (fun k : Fin n => j ≤ k) =
              insert j (Finset.univ.filter (fun k : Fin n => j' ≤ k)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hk
              by_cases heq : k = j
              · exact Or.inl heq
              · right; change j.1 + 1 ≤ k.1
                have hne : k.1 ≠ j.1 := fun h => heq (Fin.ext h)
                have hle : j.1 ≤ k.1 := hk
                omega
            · rintro (rfl | hk)
              · exact le_rfl
              · exact le_trans (show j ≤ j' from Nat.le_succ j.1) hk
          have hjnot : j ∉ Finset.univ.filter (fun k : Fin n => j' ≤ k) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ¬ (j.1 + 1 ≤ j.1); omega
          rw [hsplit, Finset.sum_insert hjnot, iht j' (by dsimp [j']; omega)]
          dsimp [mult]
          rw [dif_pos (by omega : j.1 + 1 < n)]
          have hge : a j' ≤ a j := ha (show j ≤ j' from Nat.le_succ j.1)
          have hsub : ((a j - a j' : ℕ) : ℤ) = (a j : ℤ) - (a j' : ℤ) := Nat.cast_sub hge
          dsimp [j'] at hsub ⊢
          omega
      exact htel (n - 1 - i.1) i rfl
    have hks_sum : ks.sum = ∑ i : Fin n, a i := by
      have h1 : (ks.sum : ℤ) = ∑ i : Fin n, (ks.map fun k => fundExp n k i).sum := by
        clear hks_exp
        have hgen : ∀ l : List ℕ, (∀ k ∈ l, k ≤ n) →
            (l.sum : ℤ) = ∑ i : Fin n, (l.map fun k => fundExp n k i).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons k l ihl =>
            intro hl
            simp only [List.sum_cons, Nat.cast_add, List.map_cons, Finset.sum_add_distrib]
            rw [ihl (fun x hx => hl x (by simp [hx]))]
            congr 1
            have hk : k ≤ n := hl k (by simp)
            have hcnt : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
              have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k) =
                  (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
                constructor
                · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
                · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
              rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            simp [fundExp, hcnt]
        exact hgen ks hks_le
      simp_rw [hks_exp] at h1
      rw [← Nat.cast_sum] at h1
      exact Int.ofNat.inj h1
    -- Partition hnfSet (∑ a i) into double cosets dcReps b over antitone b : Fin n → ℕ with ∑ b i = ∑ a i
    let N := ∑ i : Fin n, a i
    let parts : Finset (Fin n → ℕ) :=
      (hnfExponents n N).filter Antitone
    have hhnf_part : hnfSet v hu n N = parts.biUnion (dcReps v hu) := by
      ext C
      simp only [Finset.mem_biUnion, parts, Finset.mem_filter, dcReps]
      constructor
      · intro hC
        have hCmd := hnfSet_mem_matInt_and_det v hu hC
        have hCdet := hnfSet_det_ne_zero v hu hC
        obtain ⟨k₁, hk₁, k₂, hk₂, bZ, hbZ_anti, hC_snf⟩ := exists_smith_normal_form v hu n C hCdet
        have hbZ_nonneg : ∀ i : Fin n, 0 ≤ bZ i := by
          intro i
          have hD : Matrix.diagonal (fun j => u ^ (bZ j)) = k₁⁻¹ * C * k₂⁻¹ := by
            have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
            have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
            calc Matrix.diagonal (fun j => u ^ (bZ j))
                = (k₁⁻¹ * k₁) * Matrix.diagonal (fun j => u ^ (bZ j)) * (k₂ * k₂⁻¹) := by
                    rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul, Matrix.mul_one]
              _ = k₁⁻¹ * (k₁ * Matrix.diagonal (fun j => u ^ (bZ j)) * k₂) * k₂⁻¹ := by simp only [Matrix.mul_assoc]
              _ = k₁⁻¹ * C * k₂⁻¹ := by rw [hC_snf]
          have hv : Valued.v (u ^ (bZ i)) ≤ 1 := by
            have hmem := matInt_mul v (matInt_mul v (finiteMaxCompact_inv v hk₁).1 hCmd.1)
              (finiteMaxCompact_inv v hk₂).1
            rw [← hD] at hmem; simpa using hmem i i
          rw [val_zpow_uniformizer v hu] at hv
          change WithZero.exp (-bZ i) ≤ WithZero.exp (0 : ℤ) at hv
          rw [WithZero.exp_le_exp] at hv; omega
        let b : Fin n → ℕ := fun i => (bZ i).toNat
        have hb_eq : ∀ i, (b i : ℤ) = bZ i := fun i => Int.toNat_of_nonneg (hbZ_nonneg i)
        have hb_anti : Antitone b := fun i j hij => by
          have := hbZ_anti hij; have := hb_eq i; have := hb_eq j; omega
        have hb_sum : ∑ i : Fin n, b i = N := by
          have hdet : Valued.v C.det = WithZero.exp (-(∑ i : Fin n, (b i : ℤ))) := by
            rw [hC_snf, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
              Matrix.det_diagonal, map_prod]
            have hterm : ∀ i : Fin n, Valued.v (u ^ (bZ i)) = WithZero.exp (-(b i : ℤ)) := fun i => by
              rw [← hb_eq i, val_zpow_uniformizer v hu]
            simp_rw [hterm]
            have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ),
                ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := fun s f => by
              induction s using Finset.induction_on with
              | empty => rfl
              | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
            rw [hsum, Finset.sum_neg_distrib]
          rw [hCmd.2] at hdet
          have h' := WithZero.exp_injective hdet
          rw [← Nat.cast_sum] at h'
          omega
        refine ⟨b, ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hb_sum⟩, hb_anti⟩, ?_, ?_⟩
        · rw [Finset.mem_range]
          have hle : b i ≤ ∑ j, b j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · rwa [hb_sum]
        · exact ⟨k₁, hk₁, k₂, hk₂, by simpa [hb_eq] using hC_snf⟩
      · rintro ⟨b, ⟨hbexp, -⟩, hChnf, -⟩
        have hbsum : ∑ i, b i = N := (Finset.mem_filter.mp hbexp).2
        rwa [hbsum] at hChnf
    have hdisj : Set.PairwiseDisjoint (parts : Set (Fin n → ℕ)) (dcReps v hu) := by
      intro b₁ hb₁ b₂ hb₂ hne
      change Disjoint (dcReps v hu b₁) (dcReps v hu b₂)
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      obtain ⟨-, k₁, hk₁, k₂, hk₂, h1⟩ := Finset.mem_filter.mp hC₁
      obtain ⟨-, k₁', hk₁', k₂', hk₂', h2⟩ := Finset.mem_filter.mp hC₂
      have hb₁a : Antitone (fun i => (b₁ i : ℤ)) := fun i j hij => Int.ofNat_le.mpr ((Finset.mem_filter.mp hb₁).2 hij)
      have hb₂a : Antitone (fun i => (b₂ i : ℤ)) := fun i j hij => Int.ofNat_le.mpr ((Finset.mem_filter.mp hb₂).2 hij)
      have heqZ := snf_unique v hu hb₁a hb₂a hk₁ hk₂ hk₁' hk₂' (h1.symm.trans h2)
      exact hne (funext fun i => Int.ofNat.inj (congrFun heqZ i))
    -- On each dcReps b, heckeMult ks C is constant and equals m_b := heckeMult ks (diag u^b)
    let mOf (b : Fin n → ℕ) : ℕ := heckeMult v hu ks (Matrix.diagonal fun i => u ^ (b i : ℤ))
    have hconst : ∀ b ∈ parts, ∀ C ∈ dcReps v hu b, heckeMult v hu ks C = mOf b := by
      intro b _ C hC
      obtain ⟨-, k₁, hk₁, k₂, hk₂, rfl⟩ := Finset.mem_filter.mp hC
      rw [heckeMult_right_Kmax v hu ks _ hk₂, heckeMult_left_Kmax v hu ks _ hk₁]
    -- Positivity of mOf a
    have hma_pos : 0 < mOf a := by
      have h1 := heckeMult_pos_of_diag_list v hu ks hks_le
      simpa [mOf, hks_exp] using h1
    -- Dominance: for any b ∈ parts with mOf b ≠ 0 and b ≠ a, weight b < W
    have hdom : ∀ b ∈ parts, mOf b ≠ 0 → b ≠ a → weight b < W := by
      intro b hb hmb hne
      have hb_sum : ∑ i, b i = N := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hb_anti : Antitone b := (Finset.mem_filter.mp hb).2
      -- Tail sums: for every r ≤ n, ∑_{k < r} a (n - r + k) ≤ ∑_{k < r} b (n - r + k)
      have htail : ∀ r : ℕ, (hr : r ≤ n) →
          ∑ j : Fin r, a ⟨n - r + j.1, by omega⟩ ≤ ∑ j : Fin r, b ⟨n - r + j.1, by omega⟩ := by
        intro r hr
        let idx : Fin r → Fin n := fun j => ⟨n - r + j.1, by omega⟩
        have h1 : Valued.v (((Matrix.diagonal (fun i => u ^ (b i : ℤ))).submatrix idx idx).det) =
            WithZero.exp (-(∑ j : Fin r, (b (idx j) : ℤ))) :=
          val_minor_diag_attained v hr hu (fun i => (b i : ℤ))
        have h2 := heckeMult_minor_bound v hu hr ks hks_le
          (Matrix.diagonal fun i => u ^ (b i : ℤ)) hmb idx idx
        rw [h1, WithZero.exp_le_exp] at h2
        have hlist_sum : (ks.map fun k => ∑ j : Fin r, fundExp n k (idx j)).sum =
            ∑ j : Fin r, (a (idx j) : ℤ) := by
          have hswap : ∀ (l : List ℕ) (f : ℕ → Fin r → ℤ),
              (l.map fun k => ∑ j : Fin r, f k j).sum = ∑ j : Fin r, (l.map fun k => f k j).sum := by
            intro l f
            induction l with
            | nil => simp
            | cons x l ihl => simp [ihl, Finset.sum_add_distrib]
          rw [hswap]
          refine Finset.sum_congr rfl fun j _ => hks_exp (idx j)
        change -(∑ j : Fin r, (b (idx j) : ℤ)) ≤ -((ks.map fun k => ∑ j : Fin r, fundExp n k (idx j)).sum) at h2
        rw [hlist_sum] at h2
        have h2' : ∑ j : Fin r, (a (idx j) : ℤ) ≤ ∑ j : Fin r, (b (idx j) : ℤ) := neg_le_neg_iff.mp h2
        rw [← Nat.cast_sum, ← Nat.cast_sum] at h2'
        exact Int.ofNat_le.mp h2'
      -- Prefix sums: for every s ≤ n, ∑_{i < s} b i ≤ ∑_{i < s} a i
      have hpref : ∀ s : ℕ, (hs : s ≤ n) →
          ∑ j : Fin s, b ⟨j.1, by omega⟩ ≤ ∑ j : Fin s, a ⟨j.1, by omega⟩ := by
        intro s hs
        have hsplit : ∀ f : Fin n → ℕ,
            ∑ i : Fin n, f i = (∑ j : Fin s, f ⟨j.1, by omega⟩) +
              (∑ j : Fin (n - s), f ⟨n - (n - s) + j.1, by omega⟩) := fun f => by
          have hlen : n = s + (n - s) := by omega
          let e : Fin (s + (n - s)) ≃ Fin n := finCongr hlen.symm
          rw [← Equiv.sum_comp e, Fin.sum_univ_add]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext rfl))
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by dsimp [e]; omega)))
        have ht := htail (n - s) (by omega)
        have haN : ∑ i : Fin n, a i = N := rfl
        rw [hsplit a] at haN
        rw [hsplit b] at hb_sum
        omega
      -- Express weight f = ∑_{s = 1}^n ∑_{j < s} f j
      have hwt_eq : ∀ f : Fin n → ℕ,
          weight f = ∑ s : Fin n, ∑ j : Fin (s.1 + 1), f ⟨j.1, by omega⟩ := fun f => by
        dsimp [weight]
        have hinner : ∀ s : Fin n,
            ∑ j : Fin (s.1 + 1), f ⟨j.1, by omega⟩ =
              ∑ i : Fin n, if i.1 ≤ s.1 then f i else 0 := fun s => by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => (⟨j.1, by omega⟩ : Fin n)) (fun j _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun j₁ _ j₂ _ h => by simpa [Fin.ext_iff] using h)
            (fun i hi => ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hbij : (Finset.univ.filter fun s : Fin n => i.1 ≤ s.1) =
            (Finset.range (n - i.1)).attach.image (fun x => (⟨i.1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
          constructor
          · intro hs; refine ⟨⟨s.1 - i.1, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨⟨x, _⟩, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_attach, Finset.card_range]
      rw [← hW, hwt_eq b, hwt_eq a]
      refine Finset.sum_lt_sum (fun s _ => hpref (s.1 + 1) (by omega)) ?_
      -- Since b ≠ a, there is some s : Fin n with strictly smaller prefix sum
      by_contra hno
      push Not at hno
      have hall_eq : ∀ s : Fin n,
          ∑ j : Fin (s.1 + 1), b ⟨j.1, by omega⟩ = ∑ j : Fin (s.1 + 1), a ⟨j.1, by omega⟩ := fun s =>
        le_antisymm (hpref (s.1 + 1) (by omega)) (hno s (Finset.mem_univ s))
      apply hne
      ext i
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · have h0 := hall_eq i
        have hsing : ∀ f : Fin n → ℕ, ∑ j : Fin (i.1 + 1), f ⟨j.1, by omega⟩ = f i := fun f => by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · exact congrArg f (Fin.ext hi0.symm)
          · intro j _ hj; exfalso; apply hj; ext; dsimp; omega
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rwa [hsing b, hsing a] at h0
      · let i' : Fin n := ⟨i.1 - 1, by omega⟩
        have h1 := hall_eq i
        have h2 := hall_eq i'
        have hsplit_p : ∀ f : Fin n → ℕ,
            ∑ j : Fin (i.1 + 1), f ⟨j.1, by omega⟩ =
              (∑ j : Fin (i'.1 + 1), f ⟨j.1, by omega⟩) + f i := fun f => by
          have hlen : i.1 + 1 = (i'.1 + 1) + 1 := by dsimp [i']; omega
          let e : Fin ((i'.1 + 1) + 1) ≃ Fin (i.1 + 1) := finCongr hlen.symm
          rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext rfl))
            (congrArg f (Fin.ext (by dsimp [e, i']; omega)))
        rw [hsplit_p b, hsplit_p a, h2] at h1
        omega
    -- By IH, every b ∈ parts.erase a with mOf b ≠ 0 has an eigenvalue lamOf b
    have hex_other : ∀ b ∈ parts.erase a, mOf b ≠ 0 →
        ∃ lam : ℂ, ∀ g : GLA K n,
          ∑ B ∈ dcReps v hu b, φ (g * toGL (finitePlaceMatrix v B)) = lam * φ g := fun b hb hmb => by
      have hb_parts := Finset.mem_of_mem_erase hb
      have hb_ne := Finset.ne_of_mem_erase hb
      exact ihW (weight b) (hdom b hb_parts hmb hb_ne) b (Finset.mem_filter.mp hb_parts).2 rfl
    let lamOf (b : Fin n → ℕ) : ℂ :=
      if h : b ∈ parts.erase a ∧ mOf b ≠ 0 then (hex_other b h.1 h.2).choose else 0
    have hlam_spec : ∀ b ∈ parts.erase a, mOf b ≠ 0 → ∀ g : GLA K n,
        ∑ B ∈ dcReps v hu b, φ (g * toGL (finitePlaceMatrix v B)) = lamOf b * φ g := by
      intro b hb hmb g
      dsimp [lamOf]; rw [dif_pos ⟨hb, hmb⟩]
      exact (hex_other b hb hmb).choose_spec g
    have ha_mem : a ∈ parts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩, ha⟩
      rw [Finset.mem_range]
      have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    -- Solve for the eigenvalue of dcReps a!
    let lam : ℂ := ((ks.map c).prod - ∑ b ∈ parts.erase a, (mOf b : ℂ) * lamOf b) / (mOf a : ℂ)
    refine ⟨lam, fun g => ?_⟩
    have hiter := (iterHecke_eigen v hu heigen ks hks_le g).symm.trans
      (iterHecke_eq_sum_hnf v hu hK ks g)
    rw [hks_sum, hhnf_part, Finset.sum_biUnion hdisj] at hiter
    have hblock : ∀ b ∈ parts,
        ∑ C ∈ dcReps v hu b, (heckeMult v hu ks C : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) =
          (mOf b : ℂ) * ∑ C ∈ dcReps v hu b, φ (g * toGL (finitePlaceMatrix v C)) := fun b hb => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => by rw [hconst b hb C hC]
    rw [Finset.sum_congr rfl hblock, ← Finset.add_sum_erase _ _ ha_mem] at hiter
    have hrest : ∑ b ∈ parts.erase a, (mOf b : ℂ) * ∑ C ∈ dcReps v hu b, φ (g * toGL (finitePlaceMatrix v C)) =
        (∑ b ∈ parts.erase a, (mOf b : ℂ) * lamOf b) * φ g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hmb : mOf b = 0
      · simp [hmb]
      · rw [hlam_spec b hb hmb g]; ring
    rw [hrest] at hiter
    have hma_ne : (mOf a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hma_pos.ne'
    dsimp [lam]
    field_simp [hma_ne]
    linear_combination -hiter

end SphericalHecke

section SphericalFunction

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma isSupportedAt_one {n : ℕ} : IsSupportedAt (K := K) (n := n) v 1 :=
  ((OMA.R_wpc_generalized_ramanujan_R1.coset_zero (K := K) (n := n) v).1 1
    (Finset.mem_singleton_self 1)).1

lemma localMatrix_mul {n : ℕ} (w : HeightOneSpectrum (𝓞 K)) (g₁ g₂ : GLA K n) :
    localMatrix w (g₁ * g₂) = localMatrix w g₁ * localMatrix w g₂ := by
  refine Matrix.ext fun i j => ?_
  change adeleEv w (((g₁ : Matrix (Fin n) (Fin n) (Adeles K)) *
    (g₂ : Matrix (Fin n) (Fin n) (Adeles K))) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rfl

lemma isSupportedAt_mul {n : ℕ} {g₁ g₂ : GLA K n}
    (h₁ : IsSupportedAt v g₁) (h₂ : IsSupportedAt v g₂) :
    IsSupportedAt v (g₁ * g₂) := by
  refine ⟨fun i j => ?_, fun w hw => ?_⟩
  · change adeleFst (((g₁ : Matrix (Fin n) (Fin n) (Adeles K)) *
      (g₂ : Matrix (Fin n) (Fin n) (Adeles K))) i j) = _
    rw [Matrix.mul_apply, map_sum]
    have hterm : ∀ k : Fin n, adeleFst ((g₁ : Matrix _ _ _) i k * (g₂ : Matrix _ _ _) k j) =
        (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i k *
        (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) k j := fun k => by
      rw [map_mul]
      exact congrArg₂ (· * ·) (h₁.1 i k) (h₂.1 k j)
    simp_rw [hterm]
    rw [← Matrix.mul_apply, Matrix.one_mul]
  · rw [localMatrix_mul, h₁.2 w hw, h₂.2 w hw, Matrix.one_mul]

lemma isSupportedAt_zpow_scalar {n : ℕ} {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (s : ℤ) :
    IsSupportedAt v ((Matrix.GeneralLinearGroup.scalar (Fin n) z) ^ s) ∧
      localMatrix v ((Matrix.GeneralLinearGroup.scalar (Fin n) z) ^ s) =
        Matrix.scalar (Fin n) (u ^ s) := by
  let sGL : GLA K n := Matrix.GeneralLinearGroup.scalar (Fin n) z
  have hinv_eq : sGL⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹ :=
    (map_inv (Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom) z).symm
  have hnat : ∀ (g : GLA K n) (a : v.adicCompletion K),
      IsSupportedAt v g → localMatrix v g = Matrix.scalar (Fin n) a →
      ∀ m : ℕ, IsSupportedAt v (g ^ m) ∧ localMatrix v (g ^ m) = Matrix.scalar (Fin n) (a ^ m) := by
    intro g a hg hgloc m
    induction m with
    | zero =>
      refine ⟨by simpa using isSupportedAt_one v, ?_⟩
      simp only [pow_zero, map_one]
      ext i j
      by_cases h : i = j <;> simp [localMatrix, Matrix.one_apply, h] <;> rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      refine ⟨isSupportedAt_mul v ih.1 hg, ?_⟩
      rw [localMatrix_mul, ih.2, hgloc, ← map_mul]
  cases s with
  | ofNat m =>
    simpa [zpow_natCast] using hnat sGL u hsupp hloc m
  | negSucc m =>
    have h1 := hnat sGL⁻¹ u⁻¹ (hinv_eq ▸ hsupp_inv) (hinv_eq ▸ hloc_inv) (m + 1)
    simpa [zpow_negSucc, inv_pow] using h1

lemma toGL_smul_zpow_uniformizer {n : ℕ} {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (s : ℤ) {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    toGL (finitePlaceMatrix v (u ^ s • A)) =
      (Matrix.GeneralLinearGroup.scalar (Fin n) z) ^ s * toGL (finitePlaceMatrix v A) := by
  have hu0 := uniformizer_ne_zero v hu
  have hus_det : (u ^ s • A).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (zpow_ne_zero s hu0)) hA
  have hsp := isSupportedAt_zpow_scalar v hsupp hloc hsupp_inv hloc_inv s
  refine gla_eq_of_isSupportedAt v (isSupportedAt_toGL_finitePlaceMatrix v hus_det)
    (isSupportedAt_mul v hsp.1 (isSupportedAt_toGL_finitePlaceMatrix v hA)) ?_
  rw [localMatrix_toGL_finitePlaceMatrix v hus_det, localMatrix_mul, hsp.2,
    localMatrix_toGL_finitePlaceMatrix v hA, Matrix.scalar_apply]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.diagonal_mul]
  simp [smul_eq_mul]

lemma phi_mul_smul_zpow_uniformizer {n : ℕ} {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (s : ℤ) (g : GLA K n) {A : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hA : A.det ≠ 0) :
    φ (g * toGL (finitePlaceMatrix v (u ^ s • A))) =
      (ω z) ^ s * φ (g * toGL (finitePlaceMatrix v A)) := by
  let sGL : GLA K n := Matrix.GeneralLinearGroup.scalar (Fin n) z
  have hunit := hcusp.2.2.2.2.1
  have hchar := hcusp.2.2.2.2.2.1
  have hω0 : ω z ≠ 0 := by
    intro h0; have h1 := hunit z; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hchar_zpow : ∀ t : ℤ, ∀ h : GLA K n, φ (sGL ^ t * h) = (ω z) ^ t * φ h := by
    have hnat : ∀ m : ℕ, ∀ h : GLA K n, φ (sGL ^ m * h) = (ω z) ^ m * φ h := by
      intro m
      induction m with
      | zero => intro h; simp
      | succ m ih =>
        intro h
        rw [pow_succ', mul_assoc]
        have h1 : φ (sGL * (sGL ^ m * h)) = ω z * φ (sGL ^ m * h) := hchar z (sGL ^ m * h)
        rw [h1, ih, pow_succ', mul_assoc]
    have hneg1 : ∀ h : GLA K n, φ (sGL⁻¹ * h) = (ω z)⁻¹ * φ h := by
      intro h
      have h1 : φ (sGL * (sGL⁻¹ * h)) = ω z * φ (sGL⁻¹ * h) := hchar z (sGL⁻¹ * h)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
      rw [h1, inv_mul_cancel_left₀ hω0]
    have hneg : ∀ m : ℕ, ∀ h : GLA K n, φ (sGL⁻¹ ^ m * h) = (ω z)⁻¹ ^ m * φ h := by
      intro m
      induction m with
      | zero => intro h; simp
      | succ m ih =>
        intro h
        rw [pow_succ', mul_assoc, hneg1, ih, pow_succ', mul_assoc]
    intro t h
    cases t with
    | ofNat m => simpa [zpow_natCast] using hnat m h
    | negSucc m => simpa [zpow_negSucc, inv_pow] using hneg (m + 1) h
  rw [toGL_smul_zpow_uniformizer v hu hsupp hloc hsupp_inv hloc_inv s hA]
  have hcomm : g * sGL ^ s = sGL ^ s * g :=
    (Commute.zpow_left (show Commute sGL g from Matrix.GeneralLinearGroup.scalar_commute z g) s).symm
  rw [← mul_assoc, hcomm, mul_assoc]
  exact hchar_zpow s (g * toGL (finitePlaceMatrix v A))

/-- Smith Normal Form over `K_v` for any invertible matrix `M ∈ GL_n(K_v)`. -/
lemma exists_snf_int {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hM : M.det ≠ 0) :
    ∃ a : Fin n → ℤ, Antitone a ∧
      ∃ k₁ ∈ finiteMaxCompact v, ∃ k₂ ∈ finiteMaxCompact v,
        M = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂ := by
  obtain ⟨k₁, hk₁, k₂, hk₂, a, ha, hsnf⟩ := exists_smith_normal_form v hu n M hM
  exact ⟨a, ha, k₁, hk₁, k₂, hk₂, hsnf⟩

/-- Uniqueness of integer Smith Normal Form exponents. -/
lemma snf_int_unique {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {a b : Fin n → ℤ} (ha : Antitone a) (hb : Antitone b)
    {k₁ k₂ k₁' k₂' : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hk₁' : k₁' ∈ finiteMaxCompact v) (hk₂' : k₂' ∈ finiteMaxCompact v)
    (heq : k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂ =
      k₁' * Matrix.diagonal (fun i => u ^ b i) * k₂') :
    a = b :=
  snf_unique v hu ha hb hk₁ hk₂ hk₁' hk₂' heq

/-- Two complete irredundant right-`Kmax` coset representative finsets of the same union of
right cosets have equal cardinality and equal Hecke sums on any right-`Kmax`-invariant `φ`. -/
lemma sum_eq_of_coset_reps {n : ℕ}
    {S₁ S₂ : Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K))}
    (hdet₁ : ∀ B ∈ S₁, B.det ≠ 0) (_hdet₂ : ∀ B ∈ S₂, B.det ≠ 0)
    (hu₁ : ∀ B₁ ∈ S₁, ∀ B₂ ∈ S₁, ∀ k ∈ finiteMaxCompact v, B₁ * k = B₂ → B₁ = B₂)
    (hu₂ : ∀ B₁ ∈ S₂, ∀ B₂ ∈ S₂, ∀ k ∈ finiteMaxCompact v, B₁ * k = B₂ → B₁ = B₂)
    (h12 : ∀ B₁ ∈ S₁, ∃ B₂ ∈ S₂, ∃ w ∈ finiteMaxCompact v, B₁ * w = B₂)
    (h21 : ∀ B₂ ∈ S₂, ∃ B₁ ∈ S₁, ∃ w ∈ finiteMaxCompact v, B₂ * w = B₁) :
    S₁.card = S₂.card ∧
      ∀ (φ : GLA K n → ℂ),
        (∀ g, ∀ k ∈ finiteMaxCompact v, φ (g * toGL (finitePlaceMatrix v k)) = φ g) →
        ∀ g : GLA K n,
          ∑ B ∈ S₁, φ (g * toGL (finitePlaceMatrix v B)) =
            ∑ B ∈ S₂, φ (g * toGL (finitePlaceMatrix v B)) := by
  classical
  choose f hf_mem w hw_mem hfw using fun B (hB : B ∈ S₁) => h12 B hB
  have hinj : ∀ B₁ (hB₁ : B₁ ∈ S₁) B₂ (hB₂ : B₂ ∈ S₁), f B₁ hB₁ = f B₂ hB₂ → B₁ = B₂ := by
    intro B₁ hB₁ B₂ hB₂ hfeq
    have h1 := hfw B₁ hB₁
    have h2 := hfw B₂ hB₂
    rw [hfeq] at h1
    have hw2u : IsUnit (w B₂ hB₂).det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v (hw_mem B₂ hB₂))
    have hB12 : B₁ * (w B₁ hB₁ * (w B₂ hB₂)⁻¹) = B₂ := by
      rw [← Matrix.mul_assoc, h1, ← h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw2u, Matrix.mul_one]
    exact hu₁ B₁ hB₁ B₂ hB₂ _ (finiteMaxCompact_mul v (hw_mem B₁ hB₁) (finiteMaxCompact_inv v (hw_mem B₂ hB₂))) hB12
  have hsurj : ∀ B₂ ∈ S₂, ∃ B₁, ∃ hB₁ : B₁ ∈ S₁, f B₁ hB₁ = B₂ := by
    intro B₂ hB₂
    obtain ⟨B₁, hB₁, v₁, hv₁, hB2v⟩ := h21 B₂ hB₂
    refine ⟨B₁, hB₁, ?_⟩
    have hv₁u : IsUnit v₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hv₁)
    have hmul : B₂ * (v₁ * w B₁ hB₁) = f B₁ hB₁ := by
      rw [← Matrix.mul_assoc, hB2v, hfw B₁ hB₁]
    exact (hu₂ B₂ hB₂ (f B₁ hB₁) (hf_mem B₁ hB₁) _ (finiteMaxCompact_mul v hv₁ (hw_mem B₁ hB₁)) hmul).symm
  refine ⟨Finset.card_bij (fun B hB => f B hB) (fun B hB => hf_mem B hB) hinj hsurj, ?_⟩
  intro φ hK g
  refine Finset.sum_bij (fun B hB => f B hB) (fun B hB => hf_mem B hB) hinj hsurj fun B hB => ?_
  have hBdet := hdet₁ B hB
  have hwdet := finiteMaxCompact_det_ne_zero v (hw_mem B hB)
  rw [← hfw B hB, toGL_finitePlaceMatrix_mul v hBdet hwdet, ← mul_assoc,
    hK _ _ (hw_mem B hB)]

/-- Shift of an integer exponent tuple `a : Fin n → ℤ` (for `1 ≤ n`): its last entry. -/
def snfShift {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℤ) : ℤ := a ⟨n - 1, by omega⟩

/-- Nonnegative shifted exponent tuple `(a i - a_{n-1}).toNat`. -/
def snfShiftedNat {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℤ) : Fin n → ℕ :=
  fun i => (a i - snfShift hn a).toNat

lemma snfShiftedNat_antitone {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : Antitone a) :
    Antitone (snfShiftedNat hn a) := fun i j hij => by
  have := ha hij
  dsimp [snfShiftedNat]
  omega

lemma snfShiftedNat_add {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : Antitone a) (i : Fin n) :
    (snfShiftedNat hn a i : ℤ) + snfShift hn a = a i := by
  have hle : snfShift hn a ≤ a i := ha (show i ≤ ⟨n - 1, by omega⟩ by change i.1 ≤ n - 1; omega)
  dsimp [snfShiftedNat]
  omega

open Classical in
/-- Right-`Kmax` coset representatives for an integer double coset `Kmax * diag(u^a) * Kmax`. -/
def dcRepsZ {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℤ) :
    Finset (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  (dcReps v hu (snfShiftedNat hn a)).image (fun B => u ^ snfShift hn a • B)

lemma dcRepsZ_nonempty {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℤ) : (dcRepsZ v hu hn a).Nonempty := by
  classical
  exact (dcReps_nonempty v hu (snfShiftedNat hn a)).image _

lemma dcRepsZ_mem_dc {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : Antitone a)
    {R : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hR : R ∈ dcRepsZ v hu hn a) :
    ∃ k₁ ∈ finiteMaxCompact v, ∃ k₂ ∈ finiteMaxCompact v,
      R = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂ := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨-, k₁, hk₁, k₂, hk₂, hB_eq⟩ := Finset.mem_filter.mp hB
  refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
  rw [hB_eq, ← smul_mul_assoc, ← mul_smul_comm]
  congr 1; congr 1
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [← zpow_add₀ hu0, add_comm, snfShiftedNat_add hn ha i]
  · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

lemma dcRepsZ_det_ne_zero {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : Antitone a)
    {R : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hR : R ∈ dcRepsZ v hu hn a) :
    R.det ≠ 0 := by
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := dcRepsZ_mem_dc v hu hn ha hR
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (finiteMaxCompact_det_ne_zero v hk₁)
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hu0))
    (finiteMaxCompact_det_ne_zero v hk₂)

lemma dcRepsZ_unique {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    {R₁ R₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (h₁ : R₁ ∈ dcRepsZ v hu hn a) (h₂ : R₂ ∈ dcRepsZ v hu hn a)
    {k : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk : k ∈ finiteMaxCompact v)
    (heq : R₁ * k = R₂) : R₁ = R₂ := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h₂
  have hB12 : B₁ * k = B₂ := by
    have hsc := congrArg (fun X => u ^ (-snfShift hn a) • X) heq
    rw [smul_mul_assoc, smul_smul, smul_smul, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero,
      one_smul, one_smul] at hsc
    exact hsc
  have hBeq := hnfSet_unique v hu (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hk hB12
  rw [hBeq]

lemma exists_dcRepsZ_rep {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : Antitone a)
    {M k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hM : M = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂) :
    ∃ R ∈ dcRepsZ v hu hn a, ∃ w ∈ finiteMaxCompact v, M * w = R := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  let s := snfShift hn a
  let a' := snfShiftedNat hn a
  let M' : Matrix (Fin n) (Fin n) (v.adicCompletion K) := u ^ (-s) • M
  have hM'_snf : M' = k₁ * Matrix.diagonal (fun i => u ^ (a' i : ℤ)) * k₂ := by
    dsimp [M']
    rw [hM, ← smul_mul_assoc, ← mul_smul_comm]
    congr 1; congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← zpow_add₀ hu0]
      congr 1
      have := snfShiftedNat_add hn ha i; dsimp [s, a'] at *; omega
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  have hDint : Matrix.diagonal (fun i : Fin n => u ^ (a' i : ℤ)) ∈ matInt v n := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
      change WithZero.exp (-(a' i : ℤ)) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by omega)
    · simp [hij]
  have hM'int : M' ∈ matInt v n := by
    rw [hM'_snf]
    exact matInt_mul v (matInt_mul v hk₁.1 hDint) hk₂.1
  have hM'det : Valued.v M'.det = WithZero.exp (-((∑ i : Fin n, a' i : ℕ) : ℤ)) := by
    rw [hM'_snf, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
      Matrix.det_diagonal, map_prod]
    have hterm : ∀ i : Fin n, Valued.v (u ^ (a' i : ℤ)) = WithZero.exp (-(a' i : ℤ)) := fun i =>
      val_zpow_uniformizer v hu _
    simp_rw [hterm]
    have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
        ∏ i ∈ t, WithZero.exp (f i) = WithZero.exp (∑ i ∈ t, f i) := fun t f => by
      induction t using Finset.induction_on with
      | empty => rfl
      | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
    rw [hsum, Finset.sum_neg_distrib, Nat.cast_sum]
  obtain ⟨B, hBhnf, w, hw, hM'w⟩ := exists_hnf_rep v hu n (∑ i, a' i) M' hM'int hM'det
  have hBdc : B ∈ dcReps v hu a' := by
    refine Finset.mem_filter.mpr ⟨hBhnf, k₁, hk₁, k₂ * w, finiteMaxCompact_mul v hk₂ hw, ?_⟩
    rw [← hM'w, hM'_snf, Matrix.mul_assoc]
  refine ⟨u ^ s • B, Finset.mem_image_of_mem _ hBdc, w, hw, ?_⟩
  rw [← hM'w]
  dsimp [M']
  rw [Matrix.smul_mul, smul_smul, ← zpow_add₀ hu0, add_neg_cancel, zpow_zero, one_smul]

/-- Every integer double-coset Hecke operator acts on a spherical cusp eigenform `φ` by a scalar. -/
lemma exists_dc_eigenvalue_int {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (a : Fin n → ℤ) (ha : Antitone a) :
    ∃ lam : ℂ, ∀ g : GLA K n,
      ∑ R ∈ dcRepsZ v hu hn a, φ (g * toGL (finitePlaceMatrix v R)) = lam * φ g := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨lam₀, hlam₀⟩ := exists_dc_eigenvalue_nat v hu heigen (snfShiftedNat hn a)
    (snfShiftedNat_antitone hn ha)
  refine ⟨(ω z) ^ (snfShift hn a) * lam₀, fun g => ?_⟩
  have hinj : Set.InjOn (fun B : Matrix (Fin n) (Fin n) (v.adicCompletion K) => u ^ snfShift hn a • B)
      (dcReps v hu (snfShiftedNat hn a) : Set _) := by
    intro B₁ _ B₂ _ heq
    have hsc := congrArg (fun X => u ^ (-snfShift hn a) • X) heq
    dsimp only at hsc
    rwa [smul_smul, smul_smul, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, one_smul, one_smul] at hsc
  dsimp [dcRepsZ]
  rw [Finset.sum_image (f := fun R => φ (g * toGL (finitePlaceMatrix v R))) hinj]
  have hterm : ∀ B ∈ dcReps v hu (snfShiftedNat hn a),
      φ (g * toGL (finitePlaceMatrix v (u ^ snfShift hn a • B))) =
        (ω z) ^ (snfShift hn a) * φ (g * toGL (finitePlaceMatrix v B)) := fun B hB =>
    phi_mul_smul_zpow_uniformizer v hcusp hu hsupp hloc hsupp_inv hloc_inv _ g
      (hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hlam₀ g, mul_assoc]

open Classical in
/-- Eigenvalue of the integer double-coset Hecke operator `dcRepsZ a` normalized at `g₀`. -/
noncomputable def dcEigenval {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (hn : 1 ≤ n)
    (φ : GLA K n → ℂ) (g₀ : GLA K n) (a : Fin n → ℤ) : ℂ :=
  (∑ R ∈ dcRepsZ v hu hn a, φ (g₀ * toGL (finitePlaceMatrix v R))) / φ g₀

open Classical in
/-- The spherical function `Ω(M)` associated to a spherical cusp eigenform `φ`. -/
noncomputable def sphericalFn {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (hn : 1 ≤ n)
    (φ : GLA K n → ℂ) (g₀ : GLA K n)
    (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : ℂ :=
  if hM : M.det ≠ 0 then
    let a := (exists_snf_int v hu hM).choose
    dcEigenval v hu hn φ g₀ a / ((dcRepsZ v hu hn a).card : ℂ)
  else 0

lemma dcEigenval_spec {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    {a : Fin n → ℤ} (ha : Antitone a) (g : GLA K n) :
    ∑ R ∈ dcRepsZ v hu hn a, φ (g * toGL (finitePlaceMatrix v R)) =
      dcEigenval v hu hn φ g₀ a * φ g := by
  obtain ⟨lam, hlam⟩ := exists_dc_eigenvalue_int v hn hcusp heigen hu hsupp hloc hsupp_inv hloc_inv a ha
  have hlam_eq : lam = dcEigenval v hu hn φ g₀ a := by
    dsimp [dcEigenval]
    rw [hlam g₀, mul_div_cancel_right₀ _ hg₀]
  rw [← hlam_eq, hlam g]

lemma sphericalFn_eq_of_snf {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (hn : 1 ≤ n)
    (φ : GLA K n → ℂ) (g₀ : GLA K n)
    {M k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} {a : Fin n → ℤ}
    (ha : Antitone a) (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hM : M = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂) :
    sphericalFn v hu hn φ g₀ M =
      dcEigenval v hu hn φ g₀ a / ((dcRepsZ v hu hn a).card : ℂ) := by
  have hu0 := uniformizer_ne_zero v hu
  have hMdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (finiteMaxCompact_det_ne_zero v hk₁)
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hu0))
      (finiteMaxCompact_det_ne_zero v hk₂)
  dsimp [sphericalFn]
  rw [dif_pos hMdet]
  obtain ⟨ha', k₁', hk₁', k₂', hk₂', hM'⟩ := (exists_snf_int v hu hMdet).choose_spec
  have heq_a : (exists_snf_int v hu hMdet).choose = a :=
    snf_int_unique v hu ha' ha hk₁' hk₂' hk₁ hk₂ (hM'.symm.trans hM)
  rw [heq_a]

lemma sphericalFn_mul_Kmax {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (hn : 1 ≤ n)
    (φ : GLA K n → ℂ) (g₀ : GLA K n)
    {M k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hM : M.det ≠ 0) (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v) :
    sphericalFn v hu hn φ g₀ (k₁ * M * k₂) = sphericalFn v hu hn φ g₀ M := by
  obtain ⟨a, ha, u₁, hu₁, u₂, hu₂, hsnf⟩ := exists_snf_int v hu hM
  have h1 := sphericalFn_eq_of_snf v hu hn φ g₀ ha hu₁ hu₂ hsnf
  have h2 := sphericalFn_eq_of_snf v hu hn φ g₀ (M := k₁ * M * k₂) ha
    (finiteMaxCompact_mul v hk₁ hu₁) (finiteMaxCompact_mul v hu₂ hk₂) (by
      rw [hsnf]; simp only [Matrix.mul_assoc])
  rw [h1, h2]

lemma sphericalFn_smul_zpow_norm {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n}
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (s : ℤ) {M : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hM : M.det ≠ 0) :
    ‖sphericalFn v hu hn φ g₀ (u ^ s • M)‖ = ‖sphericalFn v hu hn φ g₀ M‖ := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  have hK : ∀ g, ∀ k ∈ finiteMaxCompact v, φ (g * toGL (finitePlaceMatrix v k)) = φ g := fun g k hk =>
    heigen.1 g _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk)).mpr hk)
  obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, hsnf⟩ := exists_snf_int v hu hM
  let a' : Fin n → ℤ := fun i => a i + s
  have ha' : Antitone a' := fun i j hij => by have := ha hij; dsimp [a']; omega
  have hsnf' : u ^ s • M = k₁ * Matrix.diagonal (fun i => u ^ a' i) * k₂ := by
    rw [hsnf, ← smul_mul_assoc, ← mul_smul_comm]
    congr 1; congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← zpow_add₀ hu0]; congr 1; dsimp [a']; ring
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  rw [sphericalFn_eq_of_snf v hu hn φ g₀ ha hk₁ hk₂ hsnf,
    sphericalFn_eq_of_snf v hu hn φ g₀ ha' hk₁ hk₂ hsnf']
  -- Compare dcRepsZ a' with (dcRepsZ a).image (u ^ s • ·)
  let S₁ := (dcRepsZ v hu hn a).image (fun R => u ^ s • R)
  let S₂ := dcRepsZ v hu hn a'
  have hinj_smul : Set.InjOn (fun R : Matrix (Fin n) (Fin n) (v.adicCompletion K) => u ^ s • R)
      (dcRepsZ v hu hn a : Set _) := by
    intro R₁ _ R₂ _ heq
    have hsc := congrArg (fun X => u ^ (-s) • X) heq
    dsimp only at hsc
    rwa [smul_smul, smul_smul, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, one_smul, one_smul] at hsc
  have hS1_dc : ∀ X ∈ S₁, ∃ u₁ ∈ finiteMaxCompact v, ∃ u₂ ∈ finiteMaxCompact v,
      X = u₁ * Matrix.diagonal (fun i => u ^ a' i) * u₂ := by
    intro X hX
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨u₁, hu₁, u₂, hu₂, hR_eq⟩ := dcRepsZ_mem_dc v hu hn ha hR
    refine ⟨u₁, hu₁, u₂, hu₂, ?_⟩
    rw [hR_eq, ← smul_mul_assoc, ← mul_smul_comm]
    congr 1; congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← zpow_add₀ hu0]; congr 1; dsimp [a']; ring
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  have hcomp := sum_eq_of_coset_reps v (S₁ := S₁) (S₂ := S₂)
    (fun X hX => by
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hX
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero n (zpow_ne_zero s hu0)) (dcRepsZ_det_ne_zero v hu hn ha hR))
    (fun X hX => dcRepsZ_det_ne_zero v hu hn ha' hX)
    (fun X₁ hX₁ X₂ hX₂ k hk heq => by
      obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hX₁
      obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hX₂
      have hR12 : R₁ * k = R₂ := by
        have hsc := congrArg (fun X => u ^ (-s) • X) heq
        rw [smul_mul_assoc, smul_smul, smul_smul, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero,
          one_smul, one_smul] at hsc
        exact hsc
      rw [dcRepsZ_unique v hu hn hR₁ hR₂ hk hR12])
    (fun X₁ hX₁ X₂ hX₂ k hk heq => dcRepsZ_unique v hu hn hX₁ hX₂ hk heq)
    (fun X hX => by
      obtain ⟨u₁, hu₁, u₂, hu₂, hXeq⟩ := hS1_dc X hX
      exact exists_dcRepsZ_rep v hu hn ha' hu₁ hu₂ hXeq)
    (fun X hX => by
      obtain ⟨u₁, hu₁, u₂, hu₂, hXeq⟩ := dcRepsZ_mem_dc v hu hn ha' hX
      have hX' : u ^ (-s) • X = u₁ * Matrix.diagonal (fun i => u ^ a i) * u₂ := by
        rw [hXeq, ← smul_mul_assoc, ← mul_smul_comm]
        congr 1; congr 1
        refine Matrix.ext fun i j => ?_
        by_cases hij : i = j
        · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
          rw [← zpow_add₀ hu0]; congr 1; dsimp [a']; ring
        · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
      obtain ⟨R, hR, w, hw, hRw⟩ := exists_dcRepsZ_rep v hu hn ha hu₁ hu₂ hX'
      refine ⟨u ^ s • R, Finset.mem_image_of_mem _ hR, w, hw, ?_⟩
      rw [← hRw, ← smul_mul_assoc, smul_smul, ← zpow_add₀ hu0, add_neg_cancel, zpow_zero, one_smul])
  have hcard : (dcRepsZ v hu hn a').card = (dcRepsZ v hu hn a).card := by
    rw [← hcomp.1]
    exact Finset.card_image_of_injOn hinj_smul
  have hsum : ∑ R ∈ dcRepsZ v hu hn a', φ (g₀ * toGL (finitePlaceMatrix v R)) =
      (ω z) ^ s * ∑ R ∈ dcRepsZ v hu hn a, φ (g₀ * toGL (finitePlaceMatrix v R)) := by
    rw [← hcomp.2 φ hK g₀]
    dsimp [S₁]
    rw [Finset.sum_image (f := fun R => φ (g₀ * toGL (finitePlaceMatrix v R))) hinj_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    exact phi_mul_smul_zpow_uniformizer v hcusp hu hsupp hloc hsupp_inv hloc_inv s g₀
      (dcRepsZ_det_ne_zero v hu hn ha hR)
  have heig : dcEigenval v hu hn φ g₀ a' = (ω z) ^ s * dcEigenval v hu hn φ g₀ a := by
    dsimp [dcEigenval]; rw [hsum, mul_div_assoc]
  rw [heig, hcard, mul_div_assoc, norm_mul, norm_zpow, hcusp.2.2.2.2.1 z, one_zpow, one_mul]

/-- Summing `φ (g * C)` over `C ∈ dcReps a` equals `(∑ C ∈ dcReps a, sphericalFn C) * φ g`. -/
lemma sum_dcReps_eq_sum_sphericalFn {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    {a : Fin n → ℕ} (ha : Antitone a) (g : GLA K n) :
    ∑ C ∈ dcReps v hu a, φ (g * toGL (finitePlaceMatrix v C)) =
      (∑ C ∈ dcReps v hu a, sphericalFn v hu hn φ g₀ C) * φ g := by
  classical
  have hK : ∀ h, ∀ k ∈ finiteMaxCompact v, φ (h * toGL (finitePlaceMatrix v k)) = φ h := fun h k hk =>
    heigen.1 h _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk)).mpr hk)
  let aZ : Fin n → ℤ := fun i => (a i : ℤ)
  have haZ : Antitone aZ := fun i j hij => Int.ofNat_le.mpr (ha hij)
  have hcomp := sum_eq_of_coset_reps v (S₁ := dcReps v hu a) (S₂ := dcRepsZ v hu hn aZ)
    (fun C hC => hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hC).1)
    (fun R hR => dcRepsZ_det_ne_zero v hu hn haZ hR)
    (fun C₁ hC₁ C₂ hC₂ k hk heq =>
      hnfSet_unique v hu (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hk heq)
    (fun R₁ hR₁ R₂ hR₂ k hk heq => dcRepsZ_unique v hu hn hR₁ hR₂ hk heq)
    (fun C hC => by
      obtain ⟨-, k₁, hk₁, k₂, hk₂, hCeq⟩ := Finset.mem_filter.mp hC
      exact exists_dcRepsZ_rep v hu hn haZ hk₁ hk₂ hCeq)
    (fun R hR => by
      obtain ⟨k₁, hk₁, k₂, hk₂, hReq⟩ := dcRepsZ_mem_dc v hu hn haZ hR
      have hDint : Matrix.diagonal (fun i : Fin n => u ^ (a i : ℤ)) ∈ matInt v n := fun i j => by
        by_cases hij : i = j
        · subst hij; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
          change WithZero.exp (-(a i : ℤ)) ≤ WithZero.exp (0 : ℤ)
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [Matrix.diagonal_apply_ne _ hij]; simp
      have hRint : R ∈ matInt v n := by
        rw [hReq]; exact matInt_mul v (matInt_mul v hk₁.1 hDint) hk₂.1
      have hRdet : Valued.v R.det = WithZero.exp (-((∑ i : Fin n, a i : ℕ) : ℤ)) := by
        rw [hReq, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
          Matrix.det_diagonal, map_prod]
        have hterm : ∀ i : Fin n, Valued.v (u ^ aZ i) = WithZero.exp (-(a i : ℤ)) := fun i =>
          val_zpow_uniformizer v hu (a i : ℤ)
        simp_rw [hterm]
        have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
            ∏ i ∈ t, WithZero.exp (f i) = WithZero.exp (∑ i ∈ t, f i) := fun t f => by
          induction t using Finset.induction_on with
          | empty => rfl
          | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
        rw [hsum, Finset.sum_neg_distrib, Nat.cast_sum]
      obtain ⟨C, hChnf, w, hw, hRw⟩ := exists_hnf_rep v hu n (∑ i, a i) R hRint hRdet
      refine ⟨C, Finset.mem_filter.mpr ⟨hChnf, k₁, hk₁, k₂ * w, finiteMaxCompact_mul v hk₂ hw, ?_⟩, w, hw, hRw⟩
      rw [← hRw, hReq, Matrix.mul_assoc])
  rw [hcomp.2 φ hK g,
    dcEigenval_spec v hn hcusp heigen hg₀ hu hsupp hloc hsupp_inv hloc_inv haZ g]
  have hconst : ∀ C ∈ dcReps v hu a,
      sphericalFn v hu hn φ g₀ C = dcEigenval v hu hn φ g₀ aZ / ((dcRepsZ v hu hn aZ).card : ℂ) := by
    intro C hC
    obtain ⟨-, k₁, hk₁, k₂, hk₂, hCeq⟩ := Finset.mem_filter.mp hC
    exact sphericalFn_eq_of_snf v hu hn φ g₀ haZ hk₁ hk₂ hCeq
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcomp.1]
  have hcard_ne : ((dcRepsZ v hu hn aZ).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (dcRepsZ_nonempty v hu hn aZ).card_pos.ne'
  rw [mul_div_cancel₀ _ hcard_ne]

private def sphericalFiber {n : ℕ}
    (M R : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {k | k ∈ finiteMaxCompact v ∧ R⁻¹ * (k * M) ∈ finiteMaxCompact v}

private lemma isOpen_sphericalFiber {n : ℕ}
    (M R : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    IsOpen (sphericalFiber v M R) :=
  (isOpen_finiteMaxCompact v n).inter
    ((isOpen_finiteMaxCompact v n).preimage
      ((continuous_const_mul R⁻¹).comp (continuous_mul_const M)))

private lemma sphericalFiber_disjoint {n : ℕ} (hn : 1 ≤ n)
    {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {a : Fin n → ℤ} (ha : Antitone a)
    (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    (dcRepsZ v hu hn a : Set _).PairwiseDisjoint (sphericalFiber v M) := by
  intro R₁ hR₁ R₂ hR₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro k hk₁P hk₂P
  apply hne
  have hR₁u : IsUnit R₁.det := isUnit_iff_ne_zero.mpr (dcRepsZ_det_ne_zero v hu hn ha hR₁)
  have hR₂u : IsUnit R₂.det := isUnit_iff_ne_zero.mpr (dcRepsZ_det_ne_zero v hu hn ha hR₂)
  let w₁ := R₁⁻¹ * (k * M)
  let w₂ := R₂⁻¹ * (k * M)
  have hw₁ : w₁ ∈ finiteMaxCompact v := hk₁P.2
  have hw₂ : w₂ ∈ finiteMaxCompact v := hk₂P.2
  have h1 : R₁ * w₁ = k * M := by
    dsimp [w₁]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR₁u, Matrix.one_mul]
  have h2 : R₂ * w₂ = k * M := by
    dsimp [w₂]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR₂u, Matrix.one_mul]
  have hw₂u : IsUnit w₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw₂)
  have hR12 : R₁ * (w₁ * w₂⁻¹) = R₂ := by
    rw [← Matrix.mul_assoc, h1, ← h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw₂u, Matrix.mul_one]
  exact dcRepsZ_unique v hu hn hR₁ hR₂ (finiteMaxCompact_mul v hw₁ (finiteMaxCompact_inv v hw₂)) hR12

private lemma sphericalFiber_cover {n : ℕ} (hn : 1 ≤ n)
    {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {M k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} {a : Fin n → ℤ}
    (ha : Antitone a) (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hMsnf : M = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂) :
    (⋃ R ∈ dcRepsZ v hu hn a, sphericalFiber v M R) = finiteMaxCompact v := by
  ext k
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨R, -, hkP⟩; exact hkP.1
  · intro hk
    have hkM : k * M = (k * k₁) * Matrix.diagonal (fun i => u ^ a i) * k₂ := by
      rw [hMsnf]; simp only [Matrix.mul_assoc]
    obtain ⟨R, hR, w, hw, hkMw⟩ := exists_dcRepsZ_rep v hu hn ha
      (finiteMaxCompact_mul v hk hk₁) hk₂ hkM
    refine ⟨R, hR, hk, ?_⟩
    have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr (dcRepsZ_det_ne_zero v hu hn ha hR)
    have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
    have heq : R⁻¹ * (k * M) = w⁻¹ := by
      calc R⁻¹ * (k * M) = R⁻¹ * ((k * M) * w) * w⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc (k * M), Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]
        _ = R⁻¹ * R * w⁻¹ := by rw [hkMw]
        _ = w⁻¹ := by rw [Matrix.nonsing_inv_mul _ hRu, Matrix.one_mul]
    rw [heq]
    exact finiteMaxCompact_inv v hw

private lemma sphericalFiber_preimage {n : ℕ}
    {D a₁ b₁ a₂ b₂ R₁ R₂ M : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hD : D.det ≠ 0)
    (ha₁ : a₁ ∈ finiteMaxCompact v) (hb₁ : b₁ ∈ finiteMaxCompact v)
    (ha₂ : a₂ ∈ finiteMaxCompact v) (hb₂ : b₂ ∈ finiteMaxCompact v)
    (hR₁eq : R₁ = a₁ * D * b₁) (hR₂eq : R₂ = a₂ * D * b₂) :
    (fun k => (a₂ * a₁⁻¹) * k) ⁻¹' (sphericalFiber v M R₂) = sphericalFiber v M R₁ := by
  let g_t := a₂ * a₁⁻¹
  have hg_t : g_t ∈ finiteMaxCompact v := finiteMaxCompact_mul v ha₂ (finiteMaxCompact_inv v ha₁)
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have ha₁u : IsUnit a₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v ha₁)
  have ha₂u : IsUnit a₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v ha₂)
  have hb₁u : IsUnit b₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hb₁)
  have hb₂u : IsUnit b₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hb₂)
  have hR₁inv : R₁⁻¹ = b₁⁻¹ * D⁻¹ * a₁⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hR₁eq]
    calc a₁ * D * b₁ * (b₁⁻¹ * D⁻¹ * a₁⁻¹)
        = a₁ * D * (b₁ * b₁⁻¹) * D⁻¹ * a₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = a₁ * (D * D⁻¹) * a₁⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hb₁u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = a₁ * a₁⁻¹ := by rw [Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ ha₁u
  have hR₂inv : R₂⁻¹ = b₂⁻¹ * D⁻¹ * a₂⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hR₂eq]
    calc a₂ * D * b₂ * (b₂⁻¹ * D⁻¹ * a₂⁻¹)
        = a₂ * D * (b₂ * b₂⁻¹) * D⁻¹ * a₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = a₂ * (D * D⁻¹) * a₂⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hb₂u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = a₂ * a₂⁻¹ := by rw [Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ ha₂u
  have hconj : R₂⁻¹ * g_t = (b₂⁻¹ * b₁) * R₁⁻¹ := by
    dsimp [g_t]
    rw [hR₁inv, hR₂inv]
    calc b₂⁻¹ * D⁻¹ * a₂⁻¹ * (a₂ * a₁⁻¹)
        = b₂⁻¹ * D⁻¹ * (a₂⁻¹ * a₂) * a₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = b₂⁻¹ * (1 * D⁻¹) * a₁⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ha₂u, Matrix.mul_one, Matrix.one_mul]
      _ = b₂⁻¹ * ((b₁ * b₁⁻¹) * D⁻¹) * a₁⁻¹ := by rw [Matrix.mul_nonsing_inv _ hb₁u]
      _ = b₂⁻¹ * b₁ * (b₁⁻¹ * D⁻¹ * a₁⁻¹) := by simp only [Matrix.mul_assoc]
  have hbb : b₂⁻¹ * b₁ ∈ finiteMaxCompact v :=
    finiteMaxCompact_mul v (finiteMaxCompact_inv v hb₂) hb₁
  have hg_tu : IsUnit g_t.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hg_t)
  have hbbu : IsUnit (b₂⁻¹ * b₁).det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hbb)
  ext k
  simp only [Set.mem_preimage, sphericalFiber, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk1, hk2⟩
    refine ⟨?_, ?_⟩
    · have heq : k = g_t⁻¹ * (g_t * k) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg_tu, Matrix.one_mul]
      rw [heq]; exact finiteMaxCompact_mul v (finiteMaxCompact_inv v hg_t) hk1
    · have hrew : R₂⁻¹ * (g_t * k * M) = (b₂⁻¹ * b₁) * (R₁⁻¹ * (k * M)) := by
        rw [Matrix.mul_assoc g_t, ← Matrix.mul_assoc R₂⁻¹, hconj, Matrix.mul_assoc]
      rw [hrew] at hk2
      have heq : R₁⁻¹ * (k * M) = (b₂⁻¹ * b₁)⁻¹ * ((b₂⁻¹ * b₁) * (R₁⁻¹ * (k * M))) := by
        rw [← Matrix.mul_assoc (b₂⁻¹ * b₁)⁻¹, Matrix.nonsing_inv_mul _ hbbu, Matrix.one_mul]
      rw [heq]; exact finiteMaxCompact_mul v (finiteMaxCompact_inv v hbb) hk2
  · rintro ⟨hk1, hk2⟩
    refine ⟨finiteMaxCompact_mul v hg_t hk1, ?_⟩
    have hrew : R₂⁻¹ * (g_t * k * M) = (b₂⁻¹ * b₁) * (R₁⁻¹ * (k * M)) := by
      rw [Matrix.mul_assoc g_t, ← Matrix.mul_assoc R₂⁻¹, hconj, Matrix.mul_assoc]
    rw [hrew]
    exact finiteMaxCompact_mul v hbb hk2

private lemma sphericalFiber_meas_val {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    [BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (ν : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    [IsProbabilityMeasure ν] (hcompl : ν (finiteMaxCompact v)ᶜ = 0)
    (hinv : ∀ k ∈ finiteMaxCompact v, ν.map (k * ·) = ν)
    {M k₁ k₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} {a : Fin n → ℤ}
    (ha : Antitone a) (hk₁ : k₁ ∈ finiteMaxCompact v) (hk₂ : k₂ ∈ finiteMaxCompact v)
    (hMsnf : M = k₁ * Matrix.diagonal (fun i => u ^ a i) * k₂)
    {R : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hR : R ∈ dcRepsZ v hu hn a) :
    ν.real (sphericalFiber v M R) = ((dcRepsZ v hu hn a).card : ℝ)⁻¹ := by
  have hu0 := uniformizer_ne_zero v hu
  have hDdet : (Matrix.diagonal (fun i : Fin n => u ^ a i)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hu0
  have hP_meas : ∀ R', MeasurableSet (sphericalFiber v M R') :=
    fun R' => (isOpen_sphericalFiber v M R').measurableSet
  have hP_eq : ∀ R' ∈ dcRepsZ v hu hn a,
      ν (sphericalFiber v M R') = ν (sphericalFiber v M R) := by
    intro R' hR'
    obtain ⟨a₁, ha₁, b₁, hb₁, hR₁eq⟩ := dcRepsZ_mem_dc v hu hn ha hR'
    obtain ⟨a₂, ha₂, b₂, hb₂, hR₂eq⟩ := dcRepsZ_mem_dc v hu hn ha hR
    have hg_t : a₂ * a₁⁻¹ ∈ finiteMaxCompact v :=
      finiteMaxCompact_mul v ha₂ (finiteMaxCompact_inv v ha₁)
    have hpre := sphericalFiber_preimage v (M := M) hDdet ha₁ hb₁ ha₂ hb₂ hR₁eq hR₂eq
    have hmap : (ν.map ((a₂ * a₁⁻¹) * ·)) (sphericalFiber v M R) = ν (sphericalFiber v M R) := by
      rw [hinv _ hg_t]
    rw [Measure.map_apply (continuous_const_mul (a₂ * a₁⁻¹)).measurable (hP_meas R), hpre] at hmap
    exact hmap
  have hνK : ν (finiteMaxCompact v) = 1 := by
    have huniv : ν Set.univ = 1 := measure_univ
    have hadd := measure_add_measure_compl (μ := ν) (isOpen_finiteMaxCompact v n).measurableSet
    rw [hcompl, add_zero, huniv] at hadd
    exact hadd
  have hsum : ∑ R' ∈ dcRepsZ v hu hn a, ν (sphericalFiber v M R') = 1 := by
    rw [← measure_biUnion_finset (sphericalFiber_disjoint v hn hu ha M) (fun R' _ => hP_meas R'),
      sphericalFiber_cover v hn hu ha hk₁ hk₂ hMsnf, hνK]
  have hconst : ∑ R' ∈ dcRepsZ v hu hn a, ν (sphericalFiber v M R') =
      ((dcRepsZ v hu hn a).card : ENNReal) * ν (sphericalFiber v M R) := by
    rw [Finset.sum_congr rfl hP_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
  change (ν (sphericalFiber v M R)).toReal = ((dcRepsZ v hu hn a).card : ℝ)⁻¹
  exact eq_inv_of_mul_eq_one_right hreal

/-- Exact mean-value integral identity for `sphericalFn` with respect to EVERY left-`Kmax`-invariant
Borel probability measure `ν` concentrated on `Kmax`. -/
lemma spherical_integral_eq {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    [BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K))]
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    (ν : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    [IsProbabilityMeasure ν] (hcompl : ν (finiteMaxCompact v)ᶜ = 0)
    (hinv : ∀ k ∈ finiteMaxCompact v, ν.map (k * ·) = ν)
    {M : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hM : M.det ≠ 0) (x : GLA K n) :
    ∫ k, φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)) ∂ν =
      sphericalFn v hu hn φ g₀ M * φ x := by
  have hK : ∀ h, ∀ k ∈ finiteMaxCompact v, φ (h * toGL (finitePlaceMatrix v k)) = φ h := fun h k hk =>
    heigen.1 h _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk)).mpr hk)
  obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, hMsnf⟩ := exists_snf_int v hu hM
  let Rset := dcRepsZ v hu hn a
  have hP_meas : ∀ R, MeasurableSet (sphericalFiber v M R) :=
    fun R => (isOpen_sphericalFiber v M R).measurableSet
  have hP_disj := sphericalFiber_disjoint v hn hu ha M
  have hP_cover := sphericalFiber_cover v hn hu ha hk₁ hk₂ hMsnf
  have hP_meas_val : ∀ R ∈ Rset, ν.real (sphericalFiber v M R) = (Rset.card : ℝ)⁻¹ :=
    fun R hR => sphericalFiber_meas_val v hn hu ν hcompl hinv ha hk₁ hk₂ hMsnf hR
  have hae_K : ∀ᵐ k ∂ν, k ∈ finiteMaxCompact v := by
    rw [ae_iff]; exact hcompl
  have hrestrict : ν.restrict (finiteMaxCompact v) = ν :=
    Measure.restrict_eq_self_of_ae_mem hae_K
  have hint_const : ∀ R ∈ Rset,
      Set.EqOn (fun k => φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)))
        (fun _ => φ (x * toGL (finitePlaceMatrix v R))) (sphericalFiber v M R) := by
    intro R hR k hkP
    have hkd := finiteMaxCompact_det_ne_zero v hkP.1
    have hRd := dcRepsZ_det_ne_zero v hu hn ha hR
    have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hRd
    let w := R⁻¹ * (k * M)
    have hw : w ∈ finiteMaxCompact v := hkP.2
    have hwd := finiteMaxCompact_det_ne_zero v hw
    have hkM_eq : k * M = R * w := by
      dsimp [w]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRu, Matrix.one_mul]
    dsimp only
    rw [mul_assoc x, ← toGL_finitePlaceMatrix_mul v hkd hM, hkM_eq,
      toGL_finitePlaceMatrix_mul v hRd hwd, ← mul_assoc, hK _ _ hw]
  have hint_on : ∀ R ∈ Rset,
      IntegrableOn (fun k => φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)))
        (sphericalFiber v M R) ν := by
    intro R hR
    have hconst_int : IntegrableOn (fun _ => φ (x * toGL (finitePlaceMatrix v R)))
        (sphericalFiber v M R) ν :=
      integrableOn_const (measure_ne_top ν (sphericalFiber v M R))
    exact hconst_int.congr_fun (fun k hk => (hint_const R hR hk).symm) (hP_meas R)
  have h1 : ∫ k, φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)) ∂ν =
      ∫ k in finiteMaxCompact v,
        φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)) ∂ν := by
    rw [hrestrict]
  rw [h1, ← hP_cover, integral_biUnion_finset Rset (fun R _ => hP_meas R) hP_disj hint_on]
  calc ∑ R ∈ Rset, ∫ k in sphericalFiber v M R,
          φ (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)) ∂ν
      = ∑ R ∈ Rset, ∫ _ in sphericalFiber v M R, φ (x * toGL (finitePlaceMatrix v R)) ∂ν :=
        Finset.sum_congr rfl fun R hR => setIntegral_congr_fun (hP_meas R) (hint_const R hR)
    _ = ∑ R ∈ Rset, ν.real (sphericalFiber v M R) • φ (x * toGL (finitePlaceMatrix v R)) :=
        Finset.sum_congr rfl fun R _ => setIntegral_const _
    _ = ((Rset.card : ℂ)⁻¹) * ∑ R ∈ Rset, φ (x * toGL (finitePlaceMatrix v R)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [hP_meas_val R hR, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    _ = ((Rset.card : ℂ)⁻¹) * (dcEigenval v hu hn φ g₀ a * φ x) := by
        rw [dcEigenval_spec v hn hcusp heigen hg₀ hu hsupp hloc hsupp_inv hloc_inv ha x]
    _ = sphericalFn v hu hn φ g₀ M * φ x := by
        rw [sphericalFn_eq_of_snf v hu hn φ g₀ ha hk₁ hk₂ hMsnf]
        ring

/-- Temperedness `IsTemperedAt` implies uniform `L^{2+ε}` summability of `sphericalFn` over
`hnfSet v hu n (n * m)` for every `ε > 0`. -/
lemma sum_rpow_sphericalFn_le {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (htemp : IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      ∑ C ∈ hnfSet v hu n (n * m), ‖sphericalFn v hu hn φ g₀ C‖ ^ (2 + ε) ≤ B := by
  let _ : MeasurableSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := borel _
  have _ : BorelSpace (Matrix (Fin n) (Fin n) (v.adicCompletion K)) := ⟨rfl⟩
  obtain ⟨μ, hμ, hμ_pos, hμ_lt_top⟩ := exists_addHaar_matrix v n
  have hlin : LinearIndependent ℂ (fun _ : Fin 1 => φ) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrFun ha g₀
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have ha0 : a 0 = 0 := (mul_eq_zero.mp h0).resolve_right hg₀
    fin_cases i; exact ha0
  have hK : ∀ g, ∀ k ∈ finiteMaxCompact v, φ (g * toGL (finitePlaceMatrix v k)) = φ g := fun g k hk =>
    heigen.1 g _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk)).mpr hk)
  have hρ : ∀ k ∈ finiteMaxCompact v, ∀ (j : Fin 1) (x : GLA K n),
      (fun _ : Fin 1 => φ) j (x * toGL (finitePlaceMatrix v k)) =
        ∑ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * (fun _ : Fin 1 => φ) i x := by
    intro k hk j x
    fin_cases j
    change φ (x * toGL (finitePlaceMatrix v k)) =
      ∑ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i 0 * φ x
    rw [hK x k hk, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
  let Φ : Matrix (Fin n) (Fin n) (v.adicCompletion K) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun M => Matrix.of ![![sphericalFn v hu hn φ g₀ M]]
  have hΦ : ∀ ν : Measure (Matrix (Fin n) (Fin n) (v.adicCompletion K)),
      IsProbabilityMeasure ν → ν (finiteMaxCompact v)ᶜ = 0 →
      (∀ k ∈ finiteMaxCompact v, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ (j : Fin 1) (x : GLA K n),
        ∫ k, starRingEnd ℂ (1 : Matrix (Fin 1) (Fin 1) ℂ).trace *
          (fun _ : Fin 1 => φ) j (x * toGL (finitePlaceMatrix v k) * toGL (finitePlaceMatrix v M)) ∂ν =
          ∑ i : Fin 1, Φ M i j * (fun _ : Fin 1 => φ) i x := by
    intro ν hprob hcompl hinv M hM j x
    fin_cases j
    have htr : (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1 := by simp [Matrix.trace]
    simp only [htr, map_one, one_mul, Fin.sum_univ_one, Φ, Matrix.of_apply, Matrix.cons_val_zero]
    exact spherical_integral_eq v hn hcusp heigen hg₀ hu hsupp hloc hsupp_inv hloc_inv
      ν hcompl hinv hM x
  have hInt : IntegrableOn (fun M => ‖(Φ M).trace‖ ^ (2 + ε)) (finiteSlab v) μ :=
    htemp 1 (fun _ => φ) (fun _ => hcusp) hlin (fun _ => 1) hρ Φ hΦ μ hμ ε hε
  have hInt' : IntegrableOn (fun M => ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε)) (finiteSlab v) μ := by
    have heq : (fun M => ‖(Φ M).trace‖ ^ (2 + ε)) =
        (fun M => ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε)) := by
      ext M; simp [Φ, Matrix.trace]
    rwa [heq] at hInt
  have hμ_real_pos : 0 < μ.real (finiteMaxCompact v) :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
  refine ⟨(∫ M in finiteSlab v, ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε) ∂μ) /
      μ.real (finiteMaxCompact v), ?_, fun m => ?_⟩
  · exact div_nonneg (setIntegral_nonneg (isOpen_val_eq_one v |>.preimage (continuous_matrix_det v n)).measurableSet
      fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hμ_real_pos.le
  · have hu0 := uniformizer_ne_zero v hu
    let rOf (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion K) := u ^ (-(m : ℤ)) • C
    let S (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
        Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
      (rOf C * ·) '' finiteMaxCompact v
    have hrOf_slab : ∀ C ∈ hnfSet v hu n (n * m), rOf C ∈ finiteSlab v := by
      intro C hC
      have hCmd := hnfSet_mem_matInt_and_det v hu hC
      change Valued.v (u ^ (-(m : ℤ)) • C).det = 1
      rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow, val_zpow_uniformizer v hu,
        neg_neg, hCmd.2, ← WithZero.exp_nsmul, ← WithZero.exp_add]
      have h0 : n • (m : ℤ) + -((n * m : ℕ) : ℤ) = 0 := by simp
      rw [h0]; rfl
    have hrOf_det : ∀ C ∈ hnfSet v hu n (n * m), (rOf C).det ≠ 0 := by
      intro C hC h0
      have hs := hrOf_slab C hC
      change Valued.v (rOf C).det = 1 at hs
      rw [h0, map_zero] at hs
      exact zero_ne_one hs
    have hS_sub : ∀ C ∈ hnfSet v hu n (n * m), S C ⊆ finiteSlab v := by
      intro C hC M hM
      obtain ⟨k, hk, rfl⟩ := hM
      change Valued.v (rOf C * k).det = 1
      rw [Matrix.det_mul, map_mul, hrOf_slab C hC, hk.2, one_mul]
    have hS_open : ∀ C ∈ hnfSet v hu n (n * m), IsOpen (S C) := by
      intro C hC
      have hru : IsUnit (rOf C).det := isUnit_iff_ne_zero.mpr (hrOf_det C hC)
      have heq : S C = (fun X => (rOf C)⁻¹ * X) ⁻¹' finiteMaxCompact v := by
        ext X
        simp only [S, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hru, Matrix.one_mul]; exact hk
        · intro hX
          refine ⟨(rOf C)⁻¹ * X, hX, ?_⟩
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hru, Matrix.one_mul]
      rw [heq]
      exact (isOpen_finiteMaxCompact v n).preimage (continuous_const_mul (rOf C)⁻¹)
    have hS_meas : ∀ C ∈ hnfSet v hu n (n * m), MeasurableSet (S C) :=
      fun C hC => (hS_open C hC).measurableSet
    have hS_disj : (hnfSet v hu n (n * m) : Set _).PairwiseDisjoint S := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro M ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
      apply hne
      have hsc := congrArg (fun X => u ^ (m : ℤ) • X) heq
      dsimp only [rOf] at hsc
      rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, ← zpow_add₀ hu0,
        add_neg_cancel, zpow_zero, one_smul, one_smul] at hsc
      have hk₁u : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
      have hC12 : C₂ * (k₂ * k₁⁻¹) = C₁ := by
        rw [← Matrix.mul_assoc, hsc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₁u, Matrix.mul_one]
      exact (hnfSet_unique v hu hC₂ hC₁
        (finiteMaxCompact_mul v hk₂ (finiteMaxCompact_inv v hk₁)) hC12).symm
    have hS_eqOn : ∀ C ∈ hnfSet v hu n (n * m),
        Set.EqOn (fun M => ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε))
          (fun _ => ‖sphericalFn v hu hn φ g₀ C‖ ^ (2 + ε)) (S C) := by
      intro C hC M hM
      obtain ⟨k, hk, rfl⟩ := hM
      dsimp only
      have h1 := sphericalFn_mul_Kmax v hu hn φ g₀ (hrOf_det C hC)
        (one_mem_finiteMaxCompact v n) hk
      rw [Matrix.one_mul] at h1
      rw [h1, sphericalFn_smul_zpow_norm v hn hcusp heigen hu hsupp hloc hsupp_inv hloc_inv
        (-(m : ℤ)) (hnfSet_det_ne_zero v hu hC)]
    have hS_meas_eq : ∀ C ∈ hnfSet v hu n (n * m), μ.real (S C) = μ.real (finiteMaxCompact v) := by
      intro C hC
      change (μ (S C)).toReal = (μ (finiteMaxCompact v)).toReal
      rw [mu_leftMul_finiteMaxCompact v hn μ (hrOf_slab C hC)]
    have hsum_eq : μ.real (finiteMaxCompact v) *
        ∑ C ∈ hnfSet v hu n (n * m), ‖sphericalFn v hu hn φ g₀ C‖ ^ (2 + ε) =
        ∫ M in ⋃ C ∈ hnfSet v hu n (n * m), S C,
          ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε) ∂μ := by
      rw [integral_biUnion_finset (hnfSet v hu n (n * m)) hS_meas hS_disj
        (fun C hC => hInt'.mono_set (hS_sub C hC)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [setIntegral_congr_fun (hS_meas C hC) (hS_eqOn C hC), setIntegral_const, smul_eq_mul,
        hS_meas_eq C hC]
    have hle : ∫ M in ⋃ C ∈ hnfSet v hu n (n * m), S C,
        ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε) ∂μ ≤
        ∫ M in finiteSlab v, ‖sphericalFn v hu hn φ g₀ M‖ ^ (2 + ε) ∂μ :=
      setIntegral_mono_set hInt' (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall (Set.iUnion₂_subset hS_sub))
    rw [le_div_iff₀ hμ_real_pos, mul_comm, hsum_eq]
    exact hle

end SphericalFunction

section TamagawaIdentity

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- Helper wrapping `Valued.v x ≤ 1` into `v.adicCompletionIntegers K`. -/
def mkInt {x : v.adicCompletion K} (hx : Valued.v x ≤ 1) : v.adicCompletionIntegers K :=
  ⟨x, by simpa [HeightOneSpectrum.mem_adicCompletionIntegers] using hx⟩

/-- Helper extracting `Valued.v x ≤ 1` from `x : v.adicCompletionIntegers K`. -/
lemma val_le_one_of_int (x : v.adicCompletionIntegers K) :
    Valued.v (x : v.adicCompletion K) ≤ 1 := by
  have h : (x : v.adicCompletion K) ∈ v.adicCompletionIntegers K := x.2
  rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at h

/-- Maximal ideal `{x | Valued.v x < 1}` of the local ring of integers `v.adicCompletionIntegers K`. -/
def localMaxIdeal : Ideal (v.adicCompletionIntegers K) where
  carrier := {x | Valued.v (x : v.adicCompletion K) < 1}
  add_mem' {a b} ha hb := by
    change Valued.v ((a + b : v.adicCompletionIntegers K) : v.adicCompletion K) < 1
    rw [Subring.coe_add]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by change Valued.v ((0 : v.adicCompletionIntegers K) : v.adicCompletion K) < 1; simp
  smul_mem' c {x} hx := by
    change Valued.v ((c * x : v.adicCompletionIntegers K) : v.adicCompletion K) < 1
    rw [Subring.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (val_le_one_of_int v c) zero_le) (by simpa using hx)

lemma mem_localMaxIdeal_iff (x : v.adicCompletionIntegers K) :
    x ∈ localMaxIdeal v ↔ Valued.v (x : v.adicCompletion K) < 1 := Iff.rfl

lemma localMaxIdeal_isMaximal : (localMaxIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J x _ hxI hxJ => ?_⟩
  · intro h1
    rw [mem_localMaxIdeal_iff] at h1
    simp at h1
  · rw [mem_localMaxIdeal_iff] at hxI
    have hge : (1 : WithZero (Multiplicative ℤ)) ≤ Valued.v (x : v.adicCompletion K) :=
      not_lt.mp hxI
    have heq : Valued.v (x : v.adicCompletion K) = 1 := le_antisymm (val_le_one_of_int v x) hge
    have hx0 : (x : v.adicCompletion K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at heq; exact zero_ne_one heq
    have hinv_le : Valued.v ((x : v.adicCompletion K)⁻¹) ≤ 1 := by
      rw [map_inv₀, heq, inv_one]
    let y : v.adicCompletionIntegers K := mkInt v hinv_le
    have hyx : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← hyx]
    exact J.mul_mem_left y hxJ

/-- The residue field `𝒪_v ⧸ 𝔪_v` of the local ring `v.adicCompletionIntegers K`. -/
abbrev ResField := v.adicCompletionIntegers K ⧸ localMaxIdeal v

/-- Residue quotient homomorphism `𝒪_v →+* ResField v`. -/
def resHom : v.adicCompletionIntegers K →+* ResField v :=
  Ideal.Quotient.mk (localMaxIdeal v)

lemma resHom_eq_zero_iff (x : v.adicCompletionIntegers K) :
    resHom v x = 0 ↔ Valued.v (x : v.adicCompletion K) < 1 :=
  (Ideal.Quotient.eq_zero_iff_mem (I := localMaxIdeal v)).trans (mem_localMaxIdeal_iff v x)

/-- `ResField v` is finite of cardinality `Ideal.absNorm v.asIdeal`. -/
lemma exists_fintype_resField :
    ∃ inst : Fintype (ResField v), @Fintype.card (ResField v) inst = Ideal.absNorm v.asIdeal := by
  classical
  obtain ⟨S₁, hcard, hle, hcov, huniq⟩ := exists_residue_reps v
  let f : {s // s ∈ S₁} → ResField v := fun s => Ideal.Quotient.mk (localMaxIdeal v) (mkInt v (hle s.1 s.2))
  have hbij : Function.Bijective f := by
    constructor
    · intro s₁ s₂ heq
      have hmem : mkInt v (hle s₁.1 s₁.2) - mkInt v (hle s₂.1 s₂.2) ∈ localMaxIdeal v :=
        Ideal.Quotient.eq.mp heq
      have hlt : Valued.v (s₁.1 - s₂.1) < 1 := by
        have h := (mem_localMaxIdeal_iff v _).mp hmem
        simpa [AddSubgroupClass.coe_sub, mkInt] using h
      exact Subtype.ext (huniq s₁.1 s₁.2 s₂.1 s₂.2 hlt)
    · intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨s, hs, hxs⟩ := hcov x.1 (val_le_one_of_int v x)
      refine ⟨⟨s, hs⟩, ?_⟩
      change Ideal.Quotient.mk (localMaxIdeal v) (mkInt v (hle s hs)) =
        Ideal.Quotient.mk (localMaxIdeal v) x
      rw [Ideal.Quotient.eq, mem_localMaxIdeal_iff, AddSubgroupClass.coe_sub]
      change Valued.v (s - x.1) < 1
      have hneg : s - x.1 = -(x.1 - s) := by ring
      rw [hneg, Valuation.map_neg]
      exact hxs
  let e : {s // s ∈ S₁} ≃ ResField v := Equiv.ofBijective f hbij
  let inst : Fintype (ResField v) := Fintype.ofEquiv {s // s ∈ S₁} e
  refine ⟨inst, ?_⟩
  rw [@Fintype.card_congr _ _ inst _ e.symm, Fintype.card_coe, hcard]

local instance instIsMaximalLocalMaxIdeal : (localMaxIdeal v).IsMaximal :=
  localMaxIdeal_isMaximal v

local instance instFieldResField : Field (ResField v) :=
  Ideal.Quotient.field (localMaxIdeal v)

lemma two_le_absNorm : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨inst, hcard⟩ := exists_fintype_resField v
  let _ : Fintype (ResField v) := inst
  rw [← hcard]
  exact Fintype.one_lt_card

/-- View an integral matrix `M ∈ matInt v n` as a matrix over `𝒪_v`. -/
def matToInt {n : ℕ} (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hM : M ∈ matInt v n) :
    Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) :=
  Matrix.of fun i j => mkInt v (hM i j)

/-- Reduction mod `𝔪_v` of an integral matrix `M ∈ matInt v n`. -/
def matRed {n : ℕ} (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hM : M ∈ matInt v n) :
    Matrix (Fin n) (Fin n) (ResField v) :=
  (matToInt v M hM).map (resHom v)

/-- Column space of `matRed v M hM` inside `(Fin n → ResField v)`. -/
def colSpan {n : ℕ} (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hM : M ∈ matInt v n) :
    Submodule (ResField v) (Fin n → ResField v) :=
  LinearMap.range (Matrix.mulVecLin (matRed v M hM))

lemma matRed_one (n : ℕ) :
    matRed v (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K))
      (one_mem_finiteMaxCompact v n).1 = 1 := by
  ext i j
  simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    have h1 : mkInt v ((one_mem_finiteMaxCompact v n).1 i i) = 1 := Subtype.ext (Matrix.one_apply_eq i)
    rw [h1, map_one, Matrix.one_apply_eq]
  · have h0 : mkInt v ((one_mem_finiteMaxCompact v n).1 i j) = 0 := Subtype.ext (Matrix.one_apply_ne h)
    rw [h0, map_zero, Matrix.one_apply_ne h]

lemma matRed_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hA : A ∈ matInt v n) (hB : B ∈ matInt v n) :
    matRed v (A * B) (matInt_mul v hA hB) = matRed v A hA * matRed v B hB := by
  refine Matrix.ext fun i j => ?_
  change resHom v (mkInt v (matInt_mul v hA hB i j)) =
    ∑ k : Fin n, resHom v (mkInt v (hA i k)) * resHom v (mkInt v (hB k j))
  have hsum : mkInt v (matInt_mul v hA hB i j) =
      ∑ k : Fin n, mkInt v (hA i k) * mkInt v (hB k j) := by
    apply Subtype.ext
    simp [mkInt, Matrix.mul_apply]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun k _ => map_mul _ _ _

lemma matRed_det {n : ℕ} {M : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hM : M ∈ matInt v n) :
    (matRed v M hM).det = resHom v (matToInt v M hM).det :=
  (RingHom.map_det (resHom v) (matToInt v M hM)).symm

lemma matToInt_det_coe {n : ℕ} {M : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hM : M ∈ matInt v n) :
    ((matToInt v M hM).det : v.adicCompletion K) = M.det := by
  let coeHom : v.adicCompletionIntegers K →+* v.adicCompletion K := (v.adicCompletionIntegers K).subtype
  have h := RingHom.map_det coeHom (matToInt v M hM)
  have hmap : coeHom.mapMatrix (matToInt v M hM) = M := by
    refine Matrix.ext fun i j => rfl
  rw [hmap] at h
  exact h

lemma colSpan_mul_Kmax_right {n : ℕ} {M k : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hM : M ∈ matInt v n) (hk : k ∈ finiteMaxCompact v) :
    colSpan v (M * k) (matInt_mul v hM hk.1) = colSpan v M hM := by
  have hki := finiteMaxCompact_inv v hk
  have hku : IsUnit k.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk)
  have hmul : matRed v k hk.1 * matRed v k⁻¹ hki.1 = 1 := by
    rw [← matRed_mul v hk.1 hki.1]
    have h1 : k * k⁻¹ = 1 := Matrix.mul_nonsing_inv k hku
    convert matRed_one v n using 1
    ext i j
    simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
    congr 1; exact Subtype.ext (congrFun (congrFun h1 i) j)
  have hsurj : Function.Surjective (Matrix.mulVecLin (matRed v k hk.1)) := by
    intro y
    refine ⟨Matrix.mulVecLin (matRed v k⁻¹ hki.1) y, ?_⟩
    change (Matrix.mulVecLin (matRed v k hk.1) ∘ₗ Matrix.mulVecLin (matRed v k⁻¹ hki.1)) y = y
    rw [← Matrix.mulVecLin_mul, hmul, Matrix.mulVecLin_one]; rfl
  dsimp [colSpan]
  rw [matRed_mul v hM hk.1, Matrix.mulVecLin_mul, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

lemma colSpan_mul_Kmax_left {n : ℕ} {k M : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk : k ∈ finiteMaxCompact v) (hM : M ∈ matInt v n) :
    colSpan v (k * M) (matInt_mul v hk.1 hM) =
      Submodule.map (Matrix.mulVecLin (matRed v k hk.1)) (colSpan v M hM) := by
  dsimp [colSpan]
  rw [matRed_mul v hk.1 hM, Matrix.mulVecLin_mul, LinearMap.range_comp]

lemma matRed_mulVecLin_equiv_of_Kmax {n : ℕ} {k : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk : k ∈ finiteMaxCompact v) :
    Function.Bijective (Matrix.mulVecLin (matRed v k hk.1)) := by
  have hki := finiteMaxCompact_inv v hk
  have hku : IsUnit k.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk)
  have hlr : matRed v k hk.1 * matRed v k⁻¹ hki.1 = 1 := by
    rw [← matRed_mul v hk.1 hki.1]
    have h1 : k * k⁻¹ = 1 := Matrix.mul_nonsing_inv k hku
    convert matRed_one v n using 1
    ext i j
    simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
    congr 1; exact Subtype.ext (congrFun (congrFun h1 i) j)
  have hrl : matRed v k⁻¹ hki.1 * matRed v k hk.1 = 1 := by
    rw [← matRed_mul v hki.1 hk.1]
    have h1 : k⁻¹ * k = 1 := Matrix.nonsing_inv_mul k hku
    convert matRed_one v n using 1
    ext i j
    simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
    congr 1; exact Subtype.ext (congrFun (congrFun h1 i) j)
  constructor
  · intro x y hxy
    have h1 := congrArg (Matrix.mulVecLin (matRed v k⁻¹ hki.1)) hxy
    change (Matrix.mulVecLin (matRed v k⁻¹ hki.1) ∘ₗ Matrix.mulVecLin (matRed v k hk.1)) x =
      (Matrix.mulVecLin (matRed v k⁻¹ hki.1) ∘ₗ Matrix.mulVecLin (matRed v k hk.1)) y at h1
    rw [← Matrix.mulVecLin_mul, hrl, Matrix.mulVecLin_one] at h1
    exact h1
  · intro y
    refine ⟨Matrix.mulVecLin (matRed v k⁻¹ hki.1) y, ?_⟩
    change (Matrix.mulVecLin (matRed v k hk.1) ∘ₗ Matrix.mulVecLin (matRed v k⁻¹ hki.1)) y = y
    rw [← Matrix.mulVecLin_mul, hlr, Matrix.mulVecLin_one]; rfl

lemma finrank_colSpan_mul_Kmax_left {n : ℕ} {k M : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hk : k ∈ finiteMaxCompact v) (hM : M ∈ matInt v n) :
    Module.finrank (ResField v) (colSpan v (k * M) (matInt_mul v hk.1 hM)) =
      Module.finrank (ResField v) (colSpan v M hM) := by
  rw [colSpan_mul_Kmax_left v hk hM]
  exact ((Submodule.equivMapOfInjective (Matrix.mulVecLin (matRed v k hk.1))
    (matRed_mulVecLin_equiv_of_Kmax v hk).1 (colSpan v M hM)).finrank_eq).symm

/-- Column space characterization and finrank of a nonnegative diagonal matrix `diag(u ^ a i)`. -/
lemma colSpan_diag_of_nonneg {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {a : Fin n → ℤ} (ha : ∀ i, 0 ≤ a i) :
    let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) := Matrix.diagonal (fun i => u ^ a i)
    have hD : D ∈ matInt v n := fun i j => by
      by_cases hij : i = j
      · subst hij; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
        change WithZero.exp (-a i) ≤ WithZero.exp (0 : ℤ)
        exact WithZero.exp_le_exp.mpr (by have := ha i; omega)
      · dsimp [D]; rw [Matrix.diagonal_apply_ne _ hij]; simp
    (∀ x : Fin n → ResField v, x ∈ colSpan v D hD ↔ ∀ i : Fin n, a i ≠ 0 → x i = 0) ∧
    Module.finrank (ResField v) (colSpan v D hD) = (Finset.univ.filter fun i : Fin n => a i = 0).card := by
  intro D hD
  have hred : matRed v D hD = Matrix.diagonal (fun i : Fin n => if a i = 0 then (1 : ResField v) else 0) := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change resHom v (mkInt v (hD i i)) =
        Matrix.diagonal (fun i : Fin n => if a i = 0 then (1 : ResField v) else 0) i i
      rw [Matrix.diagonal_apply_eq]
      split_ifs with ha0
      · have h1 : mkInt v (hD i i) = 1 := Subtype.ext (by dsimp [mkInt, D]; simp [ha0])
        rw [h1, map_one]
      · rw [resHom_eq_zero_iff]
        change Valued.v (D i i) < 1
        dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
        change WithZero.exp (-a i) < WithZero.exp (0 : ℤ)
        rw [WithZero.exp_lt_exp]
        have := ha i; omega
    · change resHom v (mkInt v (hD i j)) =
        Matrix.diagonal (fun i : Fin n => if a i = 0 then (1 : ResField v) else 0) i j
      rw [Matrix.diagonal_apply_ne _ hij]
      have h0 : mkInt v (hD i j) = 0 := Subtype.ext (by dsimp [mkInt, D]; exact Matrix.diagonal_apply_ne _ hij)
      rw [h0, map_zero]
  have hmem : ∀ x : Fin n → ResField v, x ∈ colSpan v D hD ↔ ∀ i : Fin n, a i ≠ 0 → x i = 0 := by
    intro x
    simp only [colSpan, LinearMap.mem_range, Matrix.mulVecLin_apply, hred]
    constructor
    · rintro ⟨y, rfl⟩ i hi
      simp [Matrix.mulVec_diagonal, hi]
    · intro hx
      refine ⟨x, ?_⟩
      ext i
      simp only [Matrix.mulVec_diagonal]
      by_cases hi : a i = 0
      · simp [hi]
      · simp [hi, hx i hi]
  refine ⟨hmem, ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => a i = 0
  let emb : (S → ResField v) →ₗ[ResField v] (Fin n → ResField v) :=
    { toFun := fun y i => if h : i ∈ S then y ⟨i, h⟩ else 0
      map_add' := fun y₁ y₂ => by ext i; by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun c y => by ext i; by_cases h : i ∈ S <;> simp [h] }
  have hinj : Function.Injective emb := by
    intro y₁ y₂ h
    ext ⟨i, hi⟩
    have hi' := congrFun h i
    simpa [emb, hi] using hi'
  have hrange : LinearMap.range emb = colSpan v D hD := by
    ext x
    rw [hmem, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩ i hi
      have hni : i ∉ S := by simp [S, hi]
      simp [emb, hni]
    · intro hx
      refine ⟨fun j => x j.1, ?_⟩
      ext i
      by_cases hi : i ∈ S
      · simp [emb, hi]
      · have hne : a i ≠ 0 := by simpa [S] using hi
        simp [emb, hi, hx i hne]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- For `B ∈ heckeReps v hu n k` and `C ∈ matInt v n`, `B⁻¹ * C ∈ matInt v n` iff
`colSpan v C ≤ colSpan v B`. -/
lemma heckeReps_dvd_iff_colSpan_le {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ}
    {B C : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hB : B ∈ heckeReps v hu n k) (hC : C ∈ matInt v n) :
    B⁻¹ * C ∈ matInt v n ↔
      colSpan v C hC ≤ colSpan v B (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1 := by
  have hBint := (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1
  have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  constructor
  · intro hA
    have hCeq : C = B * (B⁻¹ * C) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul]
    have hred_eq : matRed v C hC = matRed v B hBint * matRed v (B⁻¹ * C) hA := by
      rw [← matRed_mul v hBint hA]
      ext i j
      simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
      congr 1; exact Subtype.ext (congrFun (congrFun hCeq i) j)
    dsimp [colSpan]
    rw [hred_eq, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · intro hle
    obtain ⟨k₁, hk₁, k₂, hk₂, hBsnf⟩ := heckeReps_snf v hu hB
    let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
      Matrix.diagonal (fun i => u ^ fundExp n k i)
    have hfa : ∀ i : Fin n, 0 ≤ fundExp n k i := fun i => by
      dsimp [fundExp]; split_ifs <;> omega
    have hDint : D ∈ matInt v n := fun i j => by
      by_cases hij : i = j
      · subst hij; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
        change WithZero.exp (-fundExp n k i) ≤ WithZero.exp (0 : ℤ)
        exact WithZero.exp_le_exp.mpr (by have := hfa i; omega)
      · dsimp [D]; rw [Matrix.diagonal_apply_ne _ hij]; simp
    have hk₁i := finiteMaxCompact_inv v hk₁
    have hk₂i := finiteMaxCompact_inv v hk₂
    have hk₁u : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
    have hk₂u : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
    have hu0 := uniformizer_ne_zero v hu
    have hDinv : D⁻¹ = Matrix.diagonal (fun i => u ^ (-fundExp n k i)) := by
      apply Matrix.inv_eq_right_inv
      dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← zpow_add₀ hu0, add_neg_cancel, zpow_zero]
      · simp [hij]
    have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr (by
      dsimp [D]; rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ hu0)
    have hBinv_eq : B⁻¹ = k₂⁻¹ * D⁻¹ * k₁⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [hBsnf]
      calc k₁ * D * k₂ * (k₂⁻¹ * D⁻¹ * k₁⁻¹)
          = k₁ * D * (k₂ * k₂⁻¹) * D⁻¹ * k₁⁻¹ := by simp only [Matrix.mul_assoc]
        _ = k₁ * (D * D⁻¹) * k₁⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hk₂u, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = k₁ * k₁⁻¹ := by rw [Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hk₁u
    let C' := k₁⁻¹ * C
    have hC'int : C' ∈ matInt v n := matInt_mul v hk₁i.1 hC
    have hcol_le : colSpan v C' hC'int ≤ colSpan v D hDint := by
      have h1 : colSpan v C' hC'int =
          Submodule.map (Matrix.mulVecLin (matRed v k₁⁻¹ hk₁i.1)) (colSpan v C hC) :=
        colSpan_mul_Kmax_left v hk₁i hC
      have h2 : Submodule.map (Matrix.mulVecLin (matRed v k₁⁻¹ hk₁i.1)) (colSpan v B hBint) =
          colSpan v D hDint := by
        rw [← colSpan_mul_Kmax_left v hk₁i hBint]
        have hkeq : k₁⁻¹ * B = D * k₂ := by
          rw [hBsnf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hk₁u,
            Matrix.one_mul]
        have hcol_eq : colSpan v (k₁⁻¹ * B) (matInt_mul v hk₁i.1 hBint) =
            colSpan v (D * k₂) (matInt_mul v hDint hk₂.1) := by
          dsimp [colSpan]; congr 1; congr 1
          ext i j
          simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
          congr 1; exact Subtype.ext (congrFun (congrFun hkeq i) j)
        rw [hcol_eq, colSpan_mul_Kmax_right v hDint hk₂]
      rw [h1, ← h2]
      exact Submodule.map_mono hle
    have hDinvC' : D⁻¹ * C' ∈ matInt v n := by
      intro i j
      rw [hDinv, Matrix.diagonal_mul, map_mul, val_zpow_uniformizer v hu, neg_neg]
      by_cases hi : i.1 < k
      · have hfi : fundExp n k i = 1 := if_pos hi
        rw [hfi]
        -- Column j of matRed C' is in colSpan C' ≤ colSpan D, so its i-th entry is 0
        have hcol_mem : (fun r => matRed v C' hC'int r j) ∈ colSpan v D hDint := by
          apply hcol_le
          refine ⟨Pi.single j 1, ?_⟩
          ext r
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hzero : matRed v C' hC'int i j = 0 :=
          (colSpan_diag_of_nonneg v hu hfa).1 _ |>.mp hcol_mem i (by rw [hfi]; omega)
        have hlt : Valued.v (C' i j) < 1 := (resHom_eq_zero_iff v (mkInt v (hC'int i j))).mp hzero
        have hle' : Valued.v (C' i j) ≤ WithZero.exp (-1 : ℤ) :=
          (val_lt_one_iff_le_exp_neg_one v _).mp hlt
        calc WithZero.exp (1 : ℤ) * Valued.v (C' i j)
            ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := by gcongr
          _ = 1 := by rw [← WithZero.exp_add]; simp
      · have hfi : fundExp n k i = 0 := if_neg hi
        rw [hfi, WithZero.exp_zero, one_mul]
        exact hC'int i j
    have heq : B⁻¹ * C = k₂⁻¹ * (D⁻¹ * C') := by
      rw [hBinv_eq]; dsimp [C']; simp only [Matrix.mul_assoc]
    rw [heq]
    exact matInt_mul v hk₂i.1 hDinvC'

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

lemma finrank_colSpan_heckeReps {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hB : B ∈ heckeReps v hu n k) :
    Module.finrank (ResField v)
      (colSpan v B (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1) + k = n := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hBsnf⟩ := heckeReps_snf v hu hB
  have hBint := (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1
  let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.diagonal (fun i => u ^ fundExp n k i)
  have hfa : ∀ i : Fin n, 0 ≤ fundExp n k i := fun i => by dsimp [fundExp]; split_ifs <;> omega
  have hDint : D ∈ matInt v n := fun i j => by
    by_cases hij : i = j
    · subst hij; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
      change WithZero.exp (-fundExp n k i) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by have := hfa i; omega)
    · dsimp [D]; rw [Matrix.diagonal_apply_ne _ hij]; simp
  have hBeq : B = k₁ * (D * k₂) := by rw [hBsnf, Matrix.mul_assoc]
  have hcol_eq : colSpan v B hBint =
      colSpan v (k₁ * (D * k₂)) (matInt_mul v hk₁.1 (matInt_mul v hDint hk₂.1)) := by
    dsimp [colSpan]; congr 1; congr 1
    ext i j
    simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
    congr 1; exact Subtype.ext (congrFun (congrFun hBeq i) j)
  rw [hcol_eq, finrank_colSpan_mul_Kmax_left v hk₁ (matInt_mul v hDint hk₂.1),
    colSpan_mul_Kmax_right v hDint hk₂, (colSpan_diag_of_nonneg v hu hfa).2]
  have hfilt : (Finset.univ.filter fun i : Fin n => fundExp n k i = 0) =
      (Finset.univ.filter fun i : Fin n => ¬ i.1 < k) := by
    ext i
    by_cases hi : i.1 < k <;> simp [fundExp]
  rw [hfilt]
  have hpart := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i : Fin n => i.1 < k)
  have hlt : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k) =
        (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  rw [hlt, Finset.card_univ, Fintype.card_fin] at hpart
  omega

lemma heckeReps_colSpan_inj {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) (v.adicCompletion K)}
    (hB₁ : B₁ ∈ heckeReps v hu n k) (hB₂ : B₂ ∈ heckeReps v hu n k)
    (heq : colSpan v B₁ (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB₁).1).1 =
      colSpan v B₂ (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB₂).1).1) :
    B₁ = B₂ := by
  have h1md := hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB₁).1
  have h2md := hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB₂).1
  have hB₁u : IsUnit B₁.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB₁).1)
  have hint : B₁⁻¹ * B₂ ∈ matInt v n :=
    (heckeReps_dvd_iff_colSpan_le v hu hB₁ h2md.1).mpr heq.ge
  have hdet : Valued.v (B₁⁻¹ * B₂).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_mul, map_inv₀,
      h1md.2, h2md.2, inv_mul_cancel₀ WithZero.exp_ne_zero]
  have hK : B₁⁻¹ * B₂ ∈ finiteMaxCompact v := ⟨hint, hdet⟩
  have hmul : B₁ * (B₁⁻¹ * B₂) = B₂ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₁u, Matrix.one_mul]
  exact hnfSet_unique v hu (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hK hmul

lemma heckeReps_colSpan_surj {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ} (hk : k ≤ n)
    (V : Submodule (ResField v) (Fin n → ResField v))
    (hV : Module.finrank (ResField v) V + k = n) :
    ∃ B, ∃ hB : B ∈ heckeReps v hu n k,
      colSpan v B (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1 = V := by
  classical
  have hu0 := uniformizer_ne_zero v hu
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hW : Module.finrank (ResField v) W = k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hVW.sup_eq_top, hVW.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun] at hsum
    omega
  let bW := Module.finBasis (ResField v) W
  let bV := Module.finBasis (ResField v) V
  let cols : Fin n → (Fin n → ResField v) := fun j =>
    if hj : j.1 < k then (bW ⟨j.1, by omega⟩ : Fin n → ResField v)
    else (bV ⟨j.1 - k, by omega⟩ : Fin n → ResField v)
  let Mbar : Matrix (Fin n) (Fin n) (ResField v) := Matrix.of fun i j => cols j i
  have hMbar_det : Mbar.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hMx⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mbar)).mpr h0
    have hsum_eq : ∑ j : Fin n, x j • cols j = 0 := by
      ext i
      have hi := congrFun hMx i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Mbar, Matrix.of_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hi using 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    let sW := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), x j • cols j
    let sV := ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < k), x j • cols j
    have hsW_mem : sW ∈ W := Submodule.sum_mem W fun j hj => by
      have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
      dsimp [cols]; rw [dif_pos hjk]; exact Submodule.smul_mem W _ (bW _).2
    have hsV_mem : sV ∈ V := Submodule.sum_mem V fun j hj => by
      have hjk : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
      dsimp [cols]; rw [dif_neg hjk]; exact Submodule.smul_mem V _ (bV _).2
    have hadd0 : sW + sV = 0 := by
      dsimp [sW, sV]
      rw [Finset.sum_filter_add_sum_filter_not, hsum_eq]
    have hsW0 : sW = 0 := by
      have hsW_in_V : sW ∈ V := by
        have : sW = -sV := eq_neg_of_add_eq_zero_left hadd0
        rw [this]; exact V.neg_mem hsV_mem
      have hinf : sW ∈ V ⊓ W := ⟨hsW_in_V, hsW_mem⟩
      rw [hVW.inf_eq_bot] at hinf; exact hinf
    have hsV0 : sV = 0 := by
      rw [hsW0, zero_add] at hadd0; exact hadd0
    apply hx0
    ext j
    by_cases hjk : j.1 < k
    · let cW : Fin (Module.finrank (ResField v) W) → ResField v :=
        fun r => x ⟨r.1, by omega⟩
      have hlinW : ∑ r : Fin (Module.finrank (ResField v) W), cW r • bW r = 0 := by
        apply Subtype.ext
        simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [← hsW0]
        refine Finset.sum_bij (fun r _ => (⟨r.1, by omega⟩ : Fin n))
          (fun r _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun r₁ _ r₂ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun m hm => ⟨⟨m.1, by have := (Finset.mem_filter.mp hm).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun r _ => by dsimp [cW, cols]; rw [dif_pos (by omega)])
      have hc0 := Fintype.linearIndependent_iff.mp bW.linearIndependent cW hlinW ⟨j.1, by omega⟩
      simpa [cW] using hc0
    · let cV : Fin (Module.finrank (ResField v) V) → ResField v :=
        fun r => x ⟨r.1 + k, by omega⟩
      have hlinV : ∑ r : Fin (Module.finrank (ResField v) V), cV r • bV r = 0 := by
        apply Subtype.ext
        simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [← hsV0]
        refine Finset.sum_bij (fun r _ => (⟨r.1 + k, by omega⟩ : Fin n))
          (fun r _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun m hm => ⟨⟨m.1 - k, by have := (Finset.mem_filter.mp hm).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hm).2; dsimp; omega)⟩)
          (fun r _ => by
            dsimp [cV, cols]; rw [dif_neg (by omega)]
            congr 1
            exact congrArg (fun idx => (bV idx : Fin n → ResField v))
              (Fin.ext (by change r.1 = r.1 + k - k; omega)))
      have hc0 := Fintype.linearIndependent_iff.mp bV.linearIndependent cV hlinV ⟨j.1 - k, by omega⟩
      have hj_eq : (⟨j.1 - k + k, by omega⟩ : Fin n) = j := Fin.ext (Nat.sub_add_cancel (not_lt.mp hjk))
      simpa [cV, hj_eq] using hc0
  -- Lift Mbar to K₁ ∈ finiteMaxCompact v
  let K₁ : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.of fun i j => ((Quotient.out (Mbar i j) : v.adicCompletionIntegers K) : v.adicCompletion K)
  have hK₁int : K₁ ∈ matInt v n := fun i j => val_le_one_of_int v (Quotient.out (Mbar i j))
  have hK₁red : matRed v K₁ hK₁int = Mbar := by
    refine Matrix.ext fun i j => ?_
    change resHom v (mkInt v (hK₁int i j)) = Mbar i j
    have hq : mkInt v (hK₁int i j) = Quotient.out (Mbar i j) := Subtype.ext rfl
    rw [hq]
    exact Quotient.out_eq (Mbar i j)
  have hK₁det : Valued.v K₁.det = 1 := by
    have hle1 : Valued.v K₁.det ≤ 1 := by
      rw [← matToInt_det_coe v hK₁int]
      exact val_le_one_of_int v (matToInt v K₁ hK₁int).det
    have hnotlt : ¬ Valued.v K₁.det < 1 := by
      intro hlt
      have h0 : resHom v (matToInt v K₁ hK₁int).det = 0 := by
        rw [resHom_eq_zero_iff, matToInt_det_coe v hK₁int]; exact hlt
      rw [← matRed_det v hK₁int, hK₁red] at h0
      exact hMbar_det h0
    exact le_antisymm hle1 (not_lt.mp hnotlt)
  have hK₁ : K₁ ∈ finiteMaxCompact v := ⟨hK₁int, hK₁det⟩
  -- Form M = K₁ * D_k and take its HNF rep B ∈ heckeReps v hu n k
  let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
    Matrix.diagonal (fun i => u ^ fundExp n k i)
  have hfa : ∀ i : Fin n, 0 ≤ fundExp n k i := fun i => by dsimp [fundExp]; split_ifs <;> omega
  have hDint : D ∈ matInt v n := fun i j => by
    by_cases hij : i = j
    · subst hij; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
      change WithZero.exp (-fundExp n k i) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by have := hfa i; omega)
    · dsimp [D]; rw [Matrix.diagonal_apply_ne _ hij]; simp
  have hDdet : Valued.v D.det = WithZero.exp (-(k : ℤ)) := by
    dsimp [D]; rw [Matrix.det_diagonal, map_prod]
    have hterm : ∀ i : Fin n, Valued.v (u ^ fundExp n k i) = WithZero.exp (-fundExp n k i) :=
      fun i => val_zpow_uniformizer v hu _
    simp_rw [hterm]
    have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
        ∏ i ∈ t, WithZero.exp (f i) = WithZero.exp (∑ i ∈ t, f i) := fun t f => by
      induction t using Finset.induction_on with
      | empty => rfl
      | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
    rw [hsum, Finset.sum_neg_distrib]
    congr 1; congr 1
    have hcnt : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
      have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k) =
          (Finset.range k).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
        constructor
        · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    simp [fundExp, hcnt]
  let M := K₁ * D
  have hMint : M ∈ matInt v n := matInt_mul v hK₁.1 hDint
  have hMdet : Valued.v M.det = WithZero.exp (-(k : ℤ)) := by
    rw [Matrix.det_mul, map_mul, hK₁.2, hDdet, one_mul]
  obtain ⟨B, hBhnf, w, hw, hMw⟩ := exists_hnf_rep v hu n k M hMint hMdet
  have hB : B ∈ heckeReps v hu n k := by
    refine Finset.mem_filter.mpr ⟨hBhnf, fun i j => ?_⟩
    have hDinv : D⁻¹ = Matrix.diagonal (fun r => u ^ (-fundExp n k r)) := by
      apply Matrix.inv_eq_right_inv
      dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun p q => ?_
      by_cases hpq : p = q
      · subst hpq; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← zpow_add₀ hu0, add_neg_cancel, zpow_zero]
      · simp [hpq]
    have hBinv : B⁻¹ = w⁻¹ * D⁻¹ * K₁⁻¹ := by
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      have hK₁u : IsUnit K₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hK₁)
      have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr (by
        intro h0; rw [h0, map_zero] at hDdet; exact WithZero.exp_ne_zero hDdet.symm)
      apply Matrix.inv_eq_right_inv
      rw [← hMw]; dsimp [M]
      calc K₁ * D * w * (w⁻¹ * D⁻¹ * K₁⁻¹)
          = K₁ * D * (w * w⁻¹) * D⁻¹ * K₁⁻¹ := by simp only [Matrix.mul_assoc]
        _ = K₁ * (D * D⁻¹) * K₁⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = K₁ * K₁⁻¹ := by rw [Matrix.mul_nonsing_inv _ hDu, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv _ hK₁u
    rw [hBinv, Matrix.mul_apply]
    refine Valued.v.map_sum_le fun l _ => ?_
    rw [map_mul, hDinv, Matrix.mul_diagonal, map_mul, val_zpow_uniformizer v hu, neg_neg]
    have hf1 : WithZero.exp (fundExp n k l) ≤ WithZero.exp (1 : ℤ) := by
      rw [WithZero.exp_le_exp]; dsimp [fundExp]; split_ifs <;> omega
    have h1 : Valued.v (w⁻¹ i l) * WithZero.exp (fundExp n k l) ≤ WithZero.exp (1 : ℤ) :=
      le_trans (mul_le_mul' ((finiteMaxCompact_inv v hw).1 i l) hf1) (by simp)
    exact le_trans (mul_le_mul' h1 ((finiteMaxCompact_inv v hK₁).1 l j)) (by simp)
  refine ⟨B, hB, ?_⟩
  have hBint := (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1).1
  have hcol_B : colSpan v B hBint =
      Submodule.map (Matrix.mulVecLin Mbar) (colSpan v D hDint) := by
    have h1 : colSpan v B hBint = colSpan v (M * w) (matInt_mul v hMint hw.1) := by
      dsimp [colSpan]; congr 1; congr 1
      ext i j
      simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
      congr 1; exact Subtype.ext (congrFun (congrFun hMw.symm i) j)
    rw [h1, colSpan_mul_Kmax_right v hMint hw, colSpan_mul_Kmax_left v hK₁ hDint, hK₁red]
  rw [hcol_B]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : ∀ i : Fin n, i.1 < k → x i = 0 := fun i hi =>
      (colSpan_diag_of_nonneg v hu hfa).1 x |>.mp hx i (by simp [fundExp, hi])
    have hmul : Matrix.mulVecLin Mbar x = ∑ j : Fin n, x j • cols j := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Mbar, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul]
    refine Submodule.sum_mem V fun j _ => ?_
    by_cases hjk : j.1 < k
    · rw [hx0 j hjk, zero_smul]; exact V.zero_mem
    · dsimp [cols]; rw [dif_neg hjk]; exact Submodule.smul_mem V _ (bV _).2
  · have hfr := finrank_colSpan_heckeReps v hu hk hB
    rw [hcol_B] at hfr
    omega

/-- The `q`-binomial coefficient `binom(d, k)_q` defined by the `q`-Pascal recurrence. -/
def qBinom (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, k + 1 => q ^ (k + 1) * qBinom q d (k + 1) + qBinom q d k

lemma qBinom_eq_zero_of_lt (q : ℕ) : ∀ {d k : ℕ}, d < k → qBinom q d k = 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ d ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom, ih (show d < k + 1 by omega), ih (show d < k by omega), mul_zero, add_zero]

/-- One-step telescoping proof of the alternating `q`-binomial sum identity for `1 ≤ d`. -/
lemma qBinom_alt_sum (q : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 1),
      (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * (qBinom q d k : ℂ) = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Finset.sum_range_succ']
    have h0 : (-1 : ℂ) ^ 0 * (q : ℂ) ^ (0 * (0 - 1) / 2) * (qBinom q (d + 1) 0 : ℂ) = 1 := by
      simp [qBinom]
    rw [h0]
    have hsplit : ∑ k ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * k / 2) * (qBinom q (d + 1) (k + 1) : ℂ) =
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * (k + 2) / 2) * (qBinom q d (k + 1) : ℂ)) +
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * k / 2) * (qBinom q d k : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      have hexp : (k + 1) * k / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have h1 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [← hexp, pow_add]
      ring
    have hsimp_k : ∀ k : ℕ, (k + 1) - 1 = k := fun _ => Nat.add_sub_cancel _ 1
    simp_rw [hsimp_k]
    rw [hsplit]
    -- The first sum plus 1 equals ∑_{j=0}^d (-1)^j q^{j(j+1)/2} qBinom q d j
    have hfirst : (∑ k ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * (k + 2) / 2) * (qBinom q d (k + 1) : ℂ)) + 1 =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k + 1) / 2) * (qBinom q d k : ℂ) := by
      have hlast : (-1 : ℂ) ^ (d + 1) * (q : ℂ) ^ ((d + 1) * (d + 2) / 2) *
          (qBinom q d (d + 1) : ℂ) = 0 := by
        rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self d)]; simp
      rw [Finset.sum_range_succ, hlast, add_zero]
      rw [Finset.sum_range_succ']
      have h0' : (-1 : ℂ) ^ 0 * (q : ℂ) ^ (0 * (0 + 1) / 2) * (qBinom q d 0 : ℂ) = 1 := by
        cases d <;> simp [qBinom]
      rw [h0']
    have hsecond : ∑ k ∈ Finset.range (d + 1),
        (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * k / 2) * (qBinom q d k : ℂ) =
        -(∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k + 1) / 2) * (qBinom q d k : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (k + 1) k, pow_succ]
      ring
    rw [add_right_comm, hfirst, hsecond, add_neg_cancel]

local instance instFintypeSubmodule (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] [Fintype V] : Fintype (Submodule 𝔽 V) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun U : Submodule 𝔽 V => (U : Set V)) SetLike.coe_injective)

open Classical in
/-- Counting subspaces of codimension `k` in `𝔽^d` via the hyperplane `q`-Pascal recurrence. -/
lemma card_submodules_fin (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] :
    ∀ (d k : ℕ),
      (Finset.univ.filter fun U : Submodule 𝔽 (Fin d → 𝔽) =>
        Module.finrank 𝔽 U + k = d).card = qBinom (Fintype.card 𝔽) d k := by
  classical
  intro d
  induction d with
  | zero =>
    intro k
    cases k with
    | zero =>
      have hsing : (Finset.univ.filter fun U : Submodule 𝔽 (Fin 0 → 𝔽) =>
          Module.finrank 𝔽 U + 0 = 0) = {⊥} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, add_zero]
        constructor
        · intro _; ext x; simp only [Submodule.mem_bot]
          exact ⟨fun _ => Subsingleton.elim x 0, fun h => h ▸ U.zero_mem⟩
        · rintro rfl; simp
      rw [hsing, Finset.card_singleton]; rfl
    | succ k =>
      have hemp : (Finset.univ.filter fun U : Submodule 𝔽 (Fin 0 → 𝔽) =>
          Module.finrank 𝔽 U + (k + 1) = 0) = ∅ := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.card_empty]; rfl
  | succ d ih =>
    intro k
    cases k with
    | zero =>
      have hsing : (Finset.univ.filter fun U : Submodule 𝔽 (Fin (d + 1) → 𝔽) =>
          Module.finrank 𝔽 U + 0 = d + 1) = {⊤} := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, add_zero]
        constructor
        · intro hfr
          exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top, Module.finrank_fin_fun]; exact hfr)
        · rintro rfl; rw [finrank_top, Module.finrank_fin_fun]
      rw [hsing, Finset.card_singleton]; rfl
    | succ k =>
      let tailEmb : (Fin d → 𝔽) →ₗ[𝔽] (Fin (d + 1) → 𝔽) :=
        { toFun := fun v => Fin.cons 0 v
          map_add' := fun v w => by ext i; cases i using Fin.cases <;> simp
          map_smul' := fun c v => by ext i; cases i using Fin.cases <;> simp }
      have htail_inj : Function.Injective tailEmb := by
        intro v w h
        ext i
        have := congrFun h i.succ
        simpa [tailEmb] using this
      let H : Submodule 𝔽 (Fin (d + 1) → 𝔽) := LinearMap.range tailEmb
      have hH_mem : ∀ x : Fin (d + 1) → 𝔽, x ∈ H ↔ x 0 = 0 := by
        intro x
        constructor
        · rintro ⟨v, rfl⟩; simp [tailEmb]
        · intro hx0
          refine ⟨Fin.tail x, ?_⟩
          ext i
          cases i using Fin.cases with
          | zero => simp [tailEmb, hx0]
          | succ j => simp [tailEmb, Fin.tail]
      let allU := Finset.univ.filter fun U : Submodule 𝔽 (Fin (d + 1) → 𝔽) =>
        Module.finrank 𝔽 U + (k + 1) = d + 1
      let inH := allU.filter fun U => U ≤ H
      let notInH := allU.filter fun U => ¬ U ≤ H
      have hcard_split : allU.card = notInH.card + inH.card := by
        have h1 := card_filter_add_not allU (fun U => U ≤ H)
        change inH.card + notInH.card = allU.card at h1
        omega
      -- Count inH = qBinom q d k via U₀ ↦ U₀.map tailEmb
      have hinH_card : inH.card = qBinom (Fintype.card 𝔽) d k := by
        rw [← ih k]
        refine Finset.card_bij (fun U _ => U.comap tailEmb) (fun U hU => ?_) (fun U₁ hU₁ U₂ hU₂ heq => ?_)
          (fun U₀ hU₀ => ?_)
        · obtain ⟨hUall, hUH⟩ := Finset.mem_filter.mp hU
          have hfrU : Module.finrank 𝔽 U + (k + 1) = d + 1 := (Finset.mem_filter.mp hUall).2
          have hmap_comap : (U.comap tailEmb).map tailEmb = U := by
            ext x
            simp only [Submodule.mem_map, Submodule.mem_comap]
            constructor
            · rintro ⟨v, hv, rfl⟩; exact hv
            · intro hx
              obtain ⟨v, rfl⟩ := hUH hx
              exact ⟨v, hx, rfl⟩
          have hfr_eq : Module.finrank 𝔽 (U.comap tailEmb) = Module.finrank 𝔽 U := by
            have := (Submodule.equivMapOfInjective tailEmb htail_inj (U.comap tailEmb)).finrank_eq
            rwa [hmap_comap] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · obtain ⟨_, hU₁H⟩ := Finset.mem_filter.mp hU₁
          obtain ⟨_, hU₂H⟩ := Finset.mem_filter.mp hU₂
          ext x
          constructor
          · intro hx
            obtain ⟨v, rfl⟩ := hU₁H hx
            have hv : v ∈ U₁.comap tailEmb := hx
            rw [heq] at hv; exact hv
          · intro hx
            obtain ⟨v, rfl⟩ := hU₂H hx
            have hv : v ∈ U₂.comap tailEmb := hx
            rw [← heq] at hv; exact hv
        · have hfrU₀ : Module.finrank 𝔽 U₀ + k = d := (Finset.mem_filter.mp hU₀).2
          refine ⟨U₀.map tailEmb, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hfr_eq := (Submodule.equivMapOfInjective tailEmb htail_inj U₀).finrank_eq
              omega
            · rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
          · ext v
            simp only [Submodule.mem_comap, Submodule.mem_map]
            exact ⟨fun ⟨w, hw, h⟩ => htail_inj h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
      -- Count notInH = q^(k+1) * qBinom q d (k+1) by fibering over U₀ = U.comap tailEmb
      let baseSet := Finset.univ.filter fun U₀ : Submodule 𝔽 (Fin d → 𝔽) =>
        Module.finrank 𝔽 U₀ + (k + 1) = d
      have hmaps : ∀ U ∈ notInH, U.comap tailEmb ∈ baseSet := by
        intro U hU
        obtain ⟨hUall, hnotH⟩ := Finset.mem_filter.mp hU
        have hfrU : Module.finrank 𝔽 U + (k + 1) = d + 1 := (Finset.mem_filter.mp hUall).2
        let coord0 : U →ₗ[𝔽] 𝔽 :=
          { toFun := fun x => x.1 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hsurj : Function.Surjective coord0 := by
          have hex : ∃ x ∈ U, x 0 ≠ 0 := by
            by_contra hno; push Not at hno
            exact hnotH (fun x hx => (hH_mem x).mpr (hno x hx))
          obtain ⟨x, hxU, hx0⟩ := hex
          intro c
          refine ⟨⟨(c * (x 0)⁻¹) • x, U.smul_mem _ hxU⟩, ?_⟩
          change (c * (x 0)⁻¹) * x 0 = c
          rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
        have hker_eq : Module.finrank 𝔽 (LinearMap.ker coord0) = Module.finrank 𝔽 (U.comap tailEmb) := by
          let e : U.comap tailEmb →ₗ[𝔽] LinearMap.ker coord0 :=
            { toFun := fun v => ⟨⟨tailEmb v.1, v.2⟩, by change tailEmb v.1 0 = 0; simp [tailEmb]⟩
              map_add' := fun v₁ v₂ => by ext i; simp [map_add]
              map_smul' := fun c v₁ => by ext i; simp [map_smul] }
          have he_bij : Function.Bijective e := by
            constructor
            · intro v₁ v₂ h
              apply Subtype.ext
              exact htail_inj (congrArg (fun z : LinearMap.ker coord0 => z.1.1) h)
            · rintro ⟨⟨x, hxU⟩, hx0⟩
              obtain ⟨v, hv⟩ := (hH_mem x).mpr hx0
              refine ⟨⟨v, by rwa [Submodule.mem_comap, hv]⟩, ?_⟩
              ext i; exact congrFun hv i
          exact (LinearEquiv.ofBijective e he_bij).finrank_eq.symm
        have hrn := LinearMap.finrank_range_add_finrank_ker coord0
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hker_eq] at hrn
        simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hfiber_card : ∀ U₀ ∈ baseSet,
          (notInH.filter fun U => U.comap tailEmb = U₀).card = (Fintype.card 𝔽) ^ (k + 1) := by
        intro U₀ hU₀
        have hfrU₀ : Module.finrank 𝔽 U₀ + (k + 1) = d := (Finset.mem_filter.mp hU₀).2
        have hqcard : Fintype.card ((Fin d → 𝔽) ⧸ U₀) = (Fintype.card 𝔽) ^ (k + 1) := by
          rw [Module.card_eq_pow_finrank (K := 𝔽) (V := (Fin d → 𝔽) ⧸ U₀)]
          congr 1
          have hq := Submodule.finrank_quotient_add_finrank U₀
          rw [Module.finrank_fin_fun] at hq
          omega
        rw [← hqcard, ← Finset.card_univ]
        let mkU (c : (Fin d → 𝔽) ⧸ U₀) : Submodule 𝔽 (Fin (d + 1) → 𝔽) :=
          (𝔽 ∙ Fin.cons 1 (Quotient.out c)) ⊔ U₀.map tailEmb
        have hmkU_in : ∀ c : (Fin d → 𝔽) ⧸ U₀,
            mkU c ∈ notInH.filter (fun U => U.comap tailEmb = U₀) := by
          intro c
          let v := Quotient.out c
          have hcomap : (mkU c).comap tailEmb = U₀ := by
            ext x
            simp only [Submodule.mem_comap, mkU, Submodule.mem_sup, Submodule.mem_span_singleton,
              Submodule.mem_map]
            constructor
            · rintro ⟨_, ⟨a, rfl⟩, _, ⟨y, hy, rfl⟩, hsum⟩
              have h0 := congrFun hsum 0
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_one,
                tailEmb, LinearMap.coe_mk, AddHom.coe_mk, add_zero] at h0
              subst h0
              have heq : tailEmb y = tailEmb x := by simpa using hsum
              exact htail_inj heq ▸ hy
            · intro hx
              exact ⟨0, ⟨0, by simp⟩, tailEmb x, ⟨x, hx, rfl⟩, by simp⟩
          have hfr_mkU : Module.finrank 𝔽 (mkU c) = Module.finrank 𝔽 U₀ + 1 := by
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq
              (𝔽 ∙ Fin.cons (1 : 𝔽) v) (U₀.map tailEmb)
            have hinf : (𝔽 ∙ Fin.cons (1 : 𝔽) v) ⊓ U₀.map tailEmb = ⊥ := by
              rw [Submodule.eq_bot_iff]
              rintro x ⟨hx1, hx2⟩
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
              obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hx2
              have h0 := congrFun hy 0
              simp only [tailEmb, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Pi.smul_apply,
                smul_eq_mul, mul_one] at h0
              rw [← h0, zero_smul]
            have hne0 : (Fin.cons (1 : 𝔽) v : Fin (d + 1) → 𝔽) ≠ 0 := by
              intro h0; have := congrFun h0 0; simp at this
            have h1 : Module.finrank 𝔽 (𝔽 ∙ (Fin.cons (1 : 𝔽) v : Fin (d + 1) → 𝔽)) = 1 :=
              finrank_span_singleton hne0
            have h2 : Module.finrank 𝔽 (U₀.map tailEmb) = Module.finrank 𝔽 U₀ :=
              (Submodule.equivMapOfInjective tailEmb htail_inj U₀).finrank_eq.symm
            rw [hinf, finrank_bot, add_zero, h1, h2] at hsup
            have hmkU_eq : mkU c = (𝔽 ∙ (Fin.cons (1 : 𝔽) v : Fin (d + 1) → 𝔽)) ⊔ U₀.map tailEmb := rfl
            rw [hmkU_eq]; omega
          have hnotH : ¬ mkU c ≤ H := by
            intro hle
            have hmem : Fin.cons (1 : 𝔽) v ∈ H := hle (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            have h0 := (hH_mem _).mp hmem
            simp at h0
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hnotH⟩, hcomap⟩
        refine (Finset.card_bij (fun c _ => mkU c) (fun c _ => hmkU_in c) ?_ ?_).symm
        · intro c₁ _ c₂ _ heq
          have h1 : Fin.cons (1 : 𝔽) (Quotient.out c₁) ∈ mkU c₂ := by
            rw [← heq]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
          have h2 : Fin.cons (1 : 𝔽) (Quotient.out c₂) ∈ mkU c₂ :=
            Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
          have hdiff : Fin.cons (1 : 𝔽) (Quotient.out c₁) - Fin.cons (1 : 𝔽) (Quotient.out c₂) ∈ mkU c₂ :=
            (mkU c₂).sub_mem h1 h2
          have htail_eq : Fin.cons (1 : 𝔽) (Quotient.out c₁) - Fin.cons (1 : 𝔽) (Quotient.out c₂) =
              tailEmb (Quotient.out c₁ - Quotient.out c₂) := by
            ext i; cases i using Fin.cases <;> simp [tailEmb]
          rw [htail_eq] at hdiff
          have hcom : (mkU c₂).comap tailEmb = U₀ := (Finset.mem_filter.mp (hmkU_in c₂)).2
          let z : Fin d → 𝔽 := Quotient.out c₁ - Quotient.out c₂
          have hmem : z ∈ U₀ := hcom ▸ (show z ∈ (mkU c₂).comap tailEmb from hdiff)
          have hqeq : U₀.mkQ (Quotient.out c₁) = U₀.mkQ (Quotient.out c₂) :=
            (Submodule.Quotient.eq U₀).mpr hmem
          simpa using hqeq
        · intro U hU
          obtain ⟨hUnotH, hUcomap⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUall, hnotH⟩ := Finset.mem_filter.mp hUnotH
          have hfrU : Module.finrank 𝔽 U + (k + 1) = d + 1 := (Finset.mem_filter.mp hUall).2
          have hex : ∃ x ∈ U, x 0 ≠ 0 := by
            by_contra hno; push Not at hno
            exact hnotH (fun x hx => (hH_mem x).mpr (hno x hx))
          obtain ⟨x, hxU, hx0⟩ := hex
          let w := (x 0)⁻¹ • x
          have hwU : w ∈ U := U.smul_mem _ hxU
          have hw0 : w 0 = 1 := inv_mul_cancel₀ hx0
          let c : (Fin d → 𝔽) ⧸ U₀ := U₀.mkQ (Fin.tail w)
          refine ⟨c, Finset.mem_univ c, ?_⟩
          have hdiff_U₀ : Quotient.out c - Fin.tail w ∈ U₀ := by
            rw [← Submodule.Quotient.eq U₀]; simp [c]
          have hout_mem : Fin.cons (1 : 𝔽) (Quotient.out c) ∈ U := by
            have heq : Fin.cons (1 : 𝔽) (Quotient.out c) = w + tailEmb (Quotient.out c - Fin.tail w) := by
              ext i
              cases i using Fin.cases with
              | zero => simp [tailEmb, hw0]
              | succ j => simp [tailEmb, Fin.tail]
            rw [heq]
            refine U.add_mem hwU ?_
            let z : Fin d → 𝔽 := Quotient.out c - Fin.tail w
            have hz : z ∈ U.comap tailEmb := hUcomap.symm ▸ (show z ∈ U₀ from hdiff_U₀)
            exact hz
          have hle : mkU c ≤ U := by
            refine sup_le ?_ ?_
            · rw [Submodule.span_singleton_le_iff_mem]; exact hout_mem
            · rintro _ ⟨y, hy, rfl⟩
              have hy' : y ∈ U.comap tailEmb := hUcomap.symm ▸ hy
              exact hy'
          have hfr_mkU : Module.finrank 𝔽 (mkU c) + (k + 1) = d + 1 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hmkU_in c)).1).1).2
          exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hnotInH_card : notInH.card = (Fintype.card 𝔽) ^ (k + 1) * qBinom (Fintype.card 𝔽) d (k + 1) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber_card,
          Finset.sum_const, smul_eq_mul, mul_comm, ih (k + 1)]
      change allU.card = _
      rw [hcard_split, hnotInH_card, hinH_card]
      rfl

open Classical in
/-- Number of subspaces `V ≤ 𝔽^n` of codimension `k` containing `W` equals `qBinom q (n - finrank W) k`. -/
lemma card_submodules_ge (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] {n : ℕ}
    (W : Submodule 𝔽 (Fin n → 𝔽)) (k : ℕ) :
    (Finset.univ.filter fun V : Submodule 𝔽 (Fin n → 𝔽) =>
      Module.finrank 𝔽 V + k = n ∧ W ≤ V).card =
      qBinom (Fintype.card 𝔽) (n - Module.finrank 𝔽 W) k := by
  classical
  let d := n - Module.finrank 𝔽 W
  have hW_le : Module.finrank 𝔽 W ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  have hq_fr : Module.finrank 𝔽 ((Fin n → 𝔽) ⧸ W) = d := by
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hq
    omega
  let e : ((Fin n → 𝔽) ⧸ W) ≃ₗ[𝔽] (Fin d → 𝔽) :=
    (Module.finBasis 𝔽 ((Fin n → 𝔽) ⧸ W)).equivFun.trans
      (LinearEquiv.funCongrLeft 𝔽 𝔽 (finCongr hq_fr.symm))
  have hfr_map : ∀ (V : Submodule 𝔽 (Fin n → 𝔽)), W ≤ V →
      Module.finrank 𝔽 (Submodule.map (e.toLinearMap ∘ₗ W.mkQ) V) + Module.finrank 𝔽 W =
        Module.finrank 𝔽 V := by
    intro V hWV
    have hf1 : Module.finrank 𝔽 (Submodule.map e.toLinearMap (Submodule.map W.mkQ V)) =
        Module.finrank 𝔽 (Submodule.map W.mkQ V) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective (Submodule.map W.mkQ V)).finrank_eq.symm
    rw [Submodule.map_comp, hf1]
    let g : V →ₗ[𝔽] ((Fin n → 𝔽) ⧸ W) := W.mkQ.comp V.subtype
    have hgrange : LinearMap.range g = Submodule.map W.mkQ V := by
      ext y; simp [g]
    have hgker : Module.finrank 𝔽 (LinearMap.ker g) = Module.finrank 𝔽 W := by
      let iso : W →ₗ[𝔽] LinearMap.ker g :=
        { toFun := fun w => ⟨⟨w.1, hWV w.2⟩, by change W.mkQ w.1 = 0; exact (Submodule.Quotient.mk_eq_zero W).mpr w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hiso_bij : Function.Bijective iso := by
        constructor
        · intro w₁ w₂ h; exact Subtype.ext (congrArg (fun z : LinearMap.ker g => z.1.1) h)
        · rintro ⟨⟨x, hxV⟩, hxker⟩
          have hxW : x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hxker
          exact ⟨⟨x, hxW⟩, rfl⟩
      exact (LinearEquiv.ofBijective iso hiso_bij).finrank_eq.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rwa [hgrange, hgker] at hrn
  rw [← card_submodules_fin 𝔽 d k]
  refine Finset.card_bij (fun V _ => Submodule.map (e.toLinearMap ∘ₗ W.mkQ) V)
    (fun V hV => ?_) (fun V₁ hV₁ V₂ hV₂ heq => ?_) (fun U hU => ?_)
  · obtain ⟨hfrV, hWV⟩ := (Finset.mem_filter.mp hV).2
    have hfm := hfr_map V hWV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · obtain ⟨_, hWV₁⟩ := (Finset.mem_filter.mp hV₁).2
    obtain ⟨_, hWV₂⟩ := (Finset.mem_filter.mp hV₂).2
    have hmap_eq : Submodule.map W.mkQ V₁ = Submodule.map W.mkQ V₂ := by
      rw [Submodule.map_comp, Submodule.map_comp] at heq
      ext y
      have hy : e y ∈ Submodule.map e.toLinearMap (Submodule.map W.mkQ V₁) ↔
          e y ∈ Submodule.map e.toLinearMap (Submodule.map W.mkQ V₂) := by rw [heq]
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right] at hy
      exact hy
    ext x
    constructor
    · intro hx
      have hmk : W.mkQ x ∈ Submodule.map W.mkQ V₂ := hmap_eq ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hyV₂, hxy⟩ := Submodule.mem_map.mp hmk
      have hdiff : y - x ∈ W := (Submodule.Quotient.eq W).mp hxy
      have : x = y - (y - x) := by abel
      rw [this]; exact V₂.sub_mem hyV₂ (hWV₂ hdiff)
    · intro hx
      have hmk : W.mkQ x ∈ Submodule.map W.mkQ V₁ := hmap_eq.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hyV₁, hxy⟩ := Submodule.mem_map.mp hmk
      have hdiff : y - x ∈ W := (Submodule.Quotient.eq W).mp hxy
      have : x = y - (y - x) := by abel
      rw [this]; exact V₁.sub_mem hyV₁ (hWV₁ hdiff)
  · have hfrU : Module.finrank 𝔽 U + k = d := (Finset.mem_filter.mp hU).2
    let V : Submodule 𝔽 (Fin n → 𝔽) := Submodule.comap (e.toLinearMap ∘ₗ W.mkQ) U
    have hWV : W ≤ V := fun x hx => by
      change e (W.mkQ x) ∈ U
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx, map_zero]
      exact U.zero_mem
    have hmapV : Submodule.map (e.toLinearMap ∘ₗ W.mkQ) V = U := by
      ext y
      simp only [Submodule.mem_map, V, Submodule.mem_comap]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm y)
        refine ⟨x, ?_, ?_⟩
        · change e (W.mkQ x) ∈ U
          have : W.mkQ x = e.symm y := hx
          rw [this, e.apply_symm_apply]; exact hy
        · change e (W.mkQ x) = y
          have : W.mkQ x = e.symm y := hx
          rw [this, e.apply_symm_apply]
    refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hWV⟩, hmapV⟩
    have hfm := hfr_map V hWV
    rw [hmapV] at hfm
    omega

open Classical in
/-- Number of `B ∈ heckeReps v hu n k` dividing `C ∈ matInt v n` equals `qBinom q (codim C) k`. -/
lemma card_heckeReps_dvd_eq_qBinom {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n k : ℕ} (hk : k ≤ n)
    {C : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hC : C ∈ matInt v n) :
    ((heckeReps v hu n k).filter fun B => B⁻¹ * C ∈ matInt v n).card =
      qBinom (Ideal.absNorm v.asIdeal) (n - Module.finrank (ResField v) (colSpan v C hC)) k := by
  classical
  obtain ⟨instF, hcardF⟩ := exists_fintype_resField v
  let _ : Fintype (ResField v) := instF
  rw [← hcardF, ← card_submodules_ge (ResField v) (colSpan v C hC) k]
  refine Finset.card_bij
    (fun B hB => colSpan v B (hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).1)
    (fun B hB => ?_) (fun B₁ hB₁ B₂ hB₂ heq => ?_) (fun V hV => ?_)
  · obtain ⟨hBrep, hBdvd⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      finrank_colSpan_heckeReps v hu hk hBrep,
      (heckeReps_dvd_iff_colSpan_le v hu hBrep hC).mp hBdvd⟩
  · exact heckeReps_colSpan_inj v hu (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 heq
  · obtain ⟨hfrV, hCV⟩ := (Finset.mem_filter.mp hV).2
    obtain ⟨B, hBrep, hBcol⟩ := heckeReps_colSpan_surj v hu hk V hfrV
    refine ⟨B, Finset.mem_filter.mpr ⟨hBrep,
      (heckeReps_dvd_iff_colSpan_le v hu hBrep hC).mpr (hBcol.symm ▸ hCV)⟩, hBcol⟩

/-- For `C ∈ hnfSet v hu n N` with `1 ≤ N`, the codimension `d = n - finrank (colSpan C)` satisfies
`1 ≤ d ≤ min n N`. -/
lemma codim_colSpan_hnfSet {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n N : ℕ} (hN : 1 ≤ N)
    {C : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hC : C ∈ hnfSet v hu n N) :
    let d := n - Module.finrank (ResField v) (colSpan v C (hnfSet_mem_matInt_and_det v hu hC).1)
    1 ≤ d ∧ d ≤ min n N := by
  intro d
  have hCmd := hnfSet_mem_matInt_and_det v hu hC
  have hCdet := hnfSet_det_ne_zero v hu hC
  obtain ⟨k₁, hk₁, k₂, hk₂, a, -, hCsnf⟩ := exists_smith_normal_form v hu n C hCdet
  have ha_nonneg : ∀ i : Fin n, 0 ≤ a i := by
    intro i
    have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
    have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
    have hD : Matrix.diagonal (fun j => u ^ a j) = k₁⁻¹ * C * k₂⁻¹ := by
      rw [hCsnf]
      calc Matrix.diagonal (fun j => u ^ a j)
          = (k₁⁻¹ * k₁) * Matrix.diagonal (fun j => u ^ a j) * (k₂ * k₂⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul, Matrix.mul_one]
        _ = k₁⁻¹ * (k₁ * Matrix.diagonal (fun j => u ^ a j) * k₂) * k₂⁻¹ := by
              simp only [Matrix.mul_assoc]
    have hv : Valued.v (u ^ a i) ≤ 1 := by
      have hmem := matInt_mul v (matInt_mul v (finiteMaxCompact_inv v hk₁).1 hCmd.1)
        (finiteMaxCompact_inv v hk₂).1
      rw [← hD] at hmem
      simpa using hmem i i
    rw [val_zpow_uniformizer v hu] at hv
    change WithZero.exp (-a i) ≤ WithZero.exp (0 : ℤ) at hv
    rw [WithZero.exp_le_exp] at hv; omega
  have ha_sum : ∑ i : Fin n, a i = (N : ℤ) := by
    have hdet : Valued.v C.det = WithZero.exp (-(∑ i : Fin n, a i)) := by
      rw [hCsnf, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
        Matrix.det_diagonal, map_prod]
      have hterm : ∀ i : Fin n, Valued.v (u ^ a i) = WithZero.exp (-a i) :=
        fun i => val_zpow_uniformizer v hu _
      simp_rw [hterm]
      have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
          ∏ i ∈ t, WithZero.exp (f i) = WithZero.exp (∑ i ∈ t, f i) := fun t f => by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
      rw [hsum, Finset.sum_neg_distrib]
    rw [hCmd.2] at hdet
    have h' := WithZero.exp_injective hdet
    omega
  let D : Matrix (Fin n) (Fin n) (v.adicCompletion K) := Matrix.diagonal (fun i => u ^ a i)
  have hDint : D ∈ matInt v n := fun i j => by
    by_cases hij : i = j
    · subst hij; dsimp [D]; rw [Matrix.diagonal_apply_eq, val_zpow_uniformizer v hu]
      change WithZero.exp (-a i) ≤ WithZero.exp (0 : ℤ)
      exact WithZero.exp_le_exp.mpr (by have := ha_nonneg i; omega)
    · dsimp [D]; rw [Matrix.diagonal_apply_ne _ hij]; simp
  have hCeq : C = k₁ * (D * k₂) := by rw [hCsnf, Matrix.mul_assoc]
  have hcol_eq : colSpan v C hCmd.1 =
      colSpan v (k₁ * (D * k₂)) (matInt_mul v hk₁.1 (matInt_mul v hDint hk₂.1)) := by
    dsimp [colSpan]; congr 1; congr 1
    ext i j
    simp only [matRed, matToInt, Matrix.map_apply, Matrix.of_apply]
    congr 1; exact Subtype.ext (congrFun (congrFun hCeq i) j)
  have hfr : Module.finrank (ResField v) (colSpan v C hCmd.1) =
      (Finset.univ.filter fun i : Fin n => a i = 0).card := by
    rw [hcol_eq, finrank_colSpan_mul_Kmax_left v hk₁ (matInt_mul v hDint hk₂.1),
      colSpan_mul_Kmax_right v hDint hk₂]
    exact (colSpan_diag_of_nonneg v hu ha_nonneg).2
  have hpart := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i : Fin n => a i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hd_eq : d = (Finset.univ.filter fun i : Fin n => ¬ a i = 0).card := by
    dsimp [d]; rw [hfr]; omega
  rw [hd_eq]
  refine ⟨?_, le_min (by omega) ?_⟩
  · by_contra h0
    have hemp : (Finset.univ.filter fun i : Fin n => ¬ a i = 0) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hall0 : ∀ i : Fin n, a i = 0 := fun i => by
      by_contra hne
      have : i ∈ Finset.univ.filter (fun i : Fin n => ¬ a i = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    have hsum0 : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    omega
  · have hle : ((Finset.univ.filter fun i : Fin n => ¬ a i = 0).card : ℤ) ≤ ∑ i : Fin n, a i := by
      calc ((Finset.univ.filter fun i : Fin n => ¬ a i = 0).card : ℤ)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ a i = 0), (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ a i = 0), a i :=
            Finset.sum_le_sum fun i hi => by
              have hne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
              have := ha_nonneg i; omega
        _ ≤ ∑ i : Fin n, a i :=
            Finset.sum_le_univ_sum_of_nonneg ha_nonneg
    omega

open Classical in
/-- Codimension of the mod-`u` column space of an integral matrix (0 if not integral). -/
noncomputable def matCodim {n : ℕ} (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : ℕ :=
  if hC : C ∈ matInt v n then n - Module.finrank (ResField v) (colSpan v C hC) else 0

lemma matCodim_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hC : C ∈ matInt v n) :
    matCodim v C = n - Module.finrank (ResField v) (colSpan v C hC) :=
  dif_pos hC

/-- The `N`-th HNF Hecke operator `(H_N φ)(g) = ∑_{C ∈ U_N} φ(g * C)`. -/
noncomputable def hnfOp {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (n N : ℕ) (φ : GLA K n → ℂ) (g : GLA K n) : ℂ :=
  ∑ C ∈ hnfSet v hu n N, φ (g * toGL (finitePlaceMatrix v C))

/-- Tamagawa's identity: for `N ≥ 1`,
`∑_{k=0}^{min n N} (-1)^k q^{k(k-1)/2} (T_{v, k} ∘ H_{N - k}) φ g = 0`. -/
lemma tamagawa_identity {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n N : ℕ} (hN : 1 ≤ N)
    {φ : GLA K n → ℂ} {c : ℕ → ℂ} (heigen : IsSphericalHeckeEigenformAt φ v c)
    (g : GLA K n) :
    ∑ k ∈ Finset.range (min n N + 1),
      (-1 : ℂ) ^ k * ((Ideal.absNorm v.asIdeal : ℂ)) ^ (k * (k - 1) / 2) *
        (∑ B ∈ heckeReps v hu n k, ∑ A ∈ hnfSet v hu n (N - k),
          φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) = 0 := by
  classical
  have hK : ∀ h, ∀ k₀ ∈ finiteMaxCompact v, φ (h * toGL (finitePlaceMatrix v k₀)) = φ h := fun h k₀ hk₀ =>
    heigen.1 h _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk₀)).mpr hk₀)
  -- For each k ≤ min n N, expand the double sum over C ∈ hnfSet N
  have hexpand : ∀ k ∈ Finset.range (min n N + 1),
      (∑ B ∈ heckeReps v hu n k, ∑ A ∈ hnfSet v hu n (N - k),
        φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) =
      ∑ C ∈ hnfSet v hu n N,
        (qBinom (Ideal.absNorm v.asIdeal) (matCodim v C) k : ℂ) *
        φ (g * toGL (finitePlaceMatrix v C)) := by
    intro k hk
    have hk_le : k ≤ min n N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := le_trans hk_le (min_le_left n N)
    have hkN : k ≤ N := le_trans hk_le (min_le_right n N)
    -- Map (B, A) to the unique C ∈ hnfSet N in its right Kmax coset
    have hrep : ∀ p ∈ (heckeReps v hu n k) ×ˢ (hnfSet v hu n (N - k)),
        ∃ C ∈ hnfSet v hu n N, ∃ w ∈ finiteMaxCompact v, (p.1 * p.2) * w = C := by
      rintro ⟨B, A⟩ hp
      obtain ⟨hB, hA⟩ := Finset.mem_product.mp hp
      have hBmd := hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hB).1
      have hAmd := hnfSet_mem_matInt_and_det v hu hA
      have hdet : Valued.v (B * A).det = WithZero.exp (-(N : ℤ)) := by
        rw [Matrix.det_mul, map_mul, hBmd.2, hAmd.2, ← WithZero.exp_add]
        congr 1; omega
      exact exists_hnf_rep v hu n N (B * A) (matInt_mul v hBmd.1 hAmd.1) hdet
    choose fC hfC_mem wBA hwBA_mem hBAw using fun p hp => hrep p hp
    have hprod_sum : (∑ B ∈ heckeReps v hu n k, ∑ A ∈ hnfSet v hu n (N - k),
        φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) =
        ∑ p ∈ ((heckeReps v hu n k) ×ˢ (hnfSet v hu n (N - k))).attach,
          φ (g * toGL (finitePlaceMatrix v (fC p.1 p.2))) := by
      rw [← Finset.sum_product', ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun ⟨⟨B, A⟩, hp⟩ _ => ?_
      obtain ⟨hB, hA⟩ := Finset.mem_product.mp hp
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
      have hAdet := hnfSet_det_ne_zero v hu hA
      have hwdet := finiteMaxCompact_det_ne_zero v (hwBA_mem (B, A) hp)
      rw [mul_assoc g, ← toGL_finitePlaceMatrix_mul v hBdet hAdet, ← hBAw (B, A) hp,
        toGL_finitePlaceMatrix_mul v (by rw [Matrix.det_mul]; exact mul_ne_zero hBdet hAdet) hwdet,
        ← mul_assoc, hK _ _ (hwBA_mem (B, A) hp)]
    rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun p => fC p.1 p.2)
      (fun p _ => hfC_mem p.1 p.2)]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hconst : ∑ p ∈ (((heckeReps v hu n k) ×ˢ (hnfSet v hu n (N - k))).attach).filter
        (fun p => fC p.1 p.2 = C), φ (g * toGL (finitePlaceMatrix v (fC p.1 p.2))) =
        (((((heckeReps v hu n k) ×ˢ (hnfSet v hu n (N - k))).attach).filter
          (fun p => fC p.1 p.2 = C)).card : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, matCodim_eq v (hnfSet_mem_matInt_and_det v hu hC).1]
    congr 1; congr 1
    -- Bijection between fiber over C and {B ∈ heckeReps k | B⁻¹ * C ∈ matInt}
    rw [← card_heckeReps_dvd_eq_qBinom v hu hkn (hnfSet_mem_matInt_and_det v hu hC).1]
    refine Finset.card_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun B hB => ?_)
    · obtain ⟨_, hfeq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB, hA⟩ := Finset.mem_product.mp p.2
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB).1
      have hBu : IsUnit p.1.1.det := isUnit_iff_ne_zero.mpr hBdet
      have hAmd := hnfSet_mem_matInt_and_det v hu hA
      have hBinvC : p.1.1⁻¹ * C = p.1.2 * wBA p.1 p.2 := by
        rw [← hfeq, ← hBAw p.1 p.2, Matrix.mul_assoc, ← Matrix.mul_assoc p.1.1⁻¹,
          Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
      refine Finset.mem_filter.mpr ⟨hB, ?_⟩
      rw [hBinvC]
      exact matInt_mul v hAmd.1 (hwBA_mem p.1 p.2).1
    · obtain ⟨_, hfeq1⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hfeq2⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hB₁, hA₁⟩ := Finset.mem_product.mp p₁.2
      obtain ⟨hB₂, hA₂⟩ := Finset.mem_product.mp p₂.2
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hB₁).1
      have hBu : IsUnit p₁.1.1.det := isUnit_iff_ne_zero.mpr hBdet
      have h1 : p₁.1.1 * p₁.1.2 * wBA p₁.1 p₁.2 = C := (hBAw p₁.1 p₁.2).trans hfeq1
      have h2 : p₁.1.1 * p₂.1.2 * wBA p₂.1 p₂.2 = C := by
        rw [heq]; exact (hBAw p₂.1 p₂.2).trans hfeq2
      have hw₂u : IsUnit (wBA p₂.1 p₂.2).det :=
        isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v (hwBA_mem p₂.1 p₂.2))
      have hA12 : p₁.1.2 * (wBA p₁.1 p₁.2 * (wBA p₂.1 p₂.2)⁻¹) = p₂.1.2 := by
        have hmul : p₁.1.1 * (p₁.1.2 * wBA p₁.1 p₁.2) = p₁.1.1 * (p₂.1.2 * wBA p₂.1 p₂.2) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2]
        have hcancel := congrArg (fun X => p₁.1.1⁻¹ * X) hmul
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul] at hcancel
        rw [← Matrix.mul_assoc, hcancel, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw₂u, Matrix.mul_one]
      have hAeq : p₁.1.2 = p₂.1.2 := hnfSet_unique v hu hA₁ hA₂
        (finiteMaxCompact_mul v (hwBA_mem p₁.1 p₁.2) (finiteMaxCompact_inv v (hwBA_mem p₂.1 p₂.2))) hA12
      exact Subtype.ext (Prod.ext heq hAeq)
    · obtain ⟨hBrep, hBdvd⟩ := Finset.mem_filter.mp hB
      have hBmd := hnfSet_mem_matInt_and_det v hu (Finset.mem_filter.mp hBrep).1
      have hCmd := hnfSet_mem_matInt_and_det v hu hC
      have hBdet := hnfSet_det_ne_zero v hu (Finset.mem_filter.mp hBrep).1
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
      have hdet : Valued.v (B⁻¹ * C).det = WithZero.exp (-((N - k : ℕ) : ℤ)) := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_mul, map_inv₀,
          hBmd.2, hCmd.2, ← WithZero.exp_neg, ← WithZero.exp_add]
        congr 1; omega
      obtain ⟨A, hAhnf, w, hw, hBw⟩ := exists_hnf_rep v hu n (N - k) (B⁻¹ * C) hBdvd hdet
      have hp : (B, A) ∈ (heckeReps v hu n k) ×ˢ (hnfSet v hu n (N - k)) :=
        Finset.mem_product.mpr ⟨hBrep, hAhnf⟩
      refine ⟨⟨(B, A), hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      have hBA_C : (B * A) * w⁻¹ = C := by
        rw [← hBw, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hBu,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]
      have hC_fC : C * (w * wBA (B, A) hp) = fC (B, A) hp := by
        rw [← hBA_C, Matrix.mul_assoc, ← Matrix.mul_assoc w⁻¹, Matrix.nonsing_inv_mul _ hwu,
          Matrix.one_mul, hBAw (B, A) hp]
      exact (hnfSet_unique v hu hC (hfC_mem (B, A) hp)
        (finiteMaxCompact_mul v hw (hwBA_mem (B, A) hp)) hC_fC).symm
  -- Substitute expansion, swap sums, and apply qBinom_alt_sum to each C ∈ hnfSet N
  have h1 : ∀ k ∈ Finset.range (min n N + 1),
      (-1 : ℂ) ^ k * (Ideal.absNorm v.asIdeal : ℂ) ^ (k * (k - 1) / 2) *
        (∑ B ∈ heckeReps v hu n k, ∑ A ∈ hnfSet v hu n (N - k),
          φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) =
      ∑ C ∈ hnfSet v hu n N,
        ((-1 : ℂ) ^ k * (Ideal.absNorm v.asIdeal : ℂ) ^ (k * (k - 1) / 2) *
          (qBinom (Ideal.absNorm v.asIdeal) (matCodim v C) k : ℂ)) *
        φ (g * toGL (finitePlaceMatrix v C)) := by
    intro k hk
    rw [hexpand k hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun C hC => ?_
  rw [← Finset.sum_mul]
  have hd_eq : matCodim v C = n - Module.finrank (ResField v) (colSpan v C (hnfSet_mem_matInt_and_det v hu hC).1) :=
    matCodim_eq v (hnfSet_mem_matInt_and_det v hu hC).1
  obtain ⟨hd1, hd_le⟩ := codim_colSpan_hnfSet v hu hN hC
  rw [← hd_eq] at hd1 hd_le
  have hzero : ∑ k ∈ Finset.range (min n N + 1),
      (-1 : ℂ) ^ k * (Ideal.absNorm v.asIdeal : ℂ) ^ (k * (k - 1) / 2) *
        (qBinom (Ideal.absNorm v.asIdeal) (matCodim v C) k : ℂ) = 0 := by
    have hsub : Finset.range (matCodim v C + 1) ⊆ Finset.range (min n N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hd_le)
    rw [← Finset.sum_subset hsub]
    · exact qBinom_alt_sum (Ideal.absNorm v.asIdeal) hd1
    · intro k _ hk_not
      have hdk : matCodim v C < k := by
        rw [Finset.mem_range] at hk_not; omega
      rw [qBinom_eq_zero_of_lt _ hdk]; simp
  rw [hzero, zero_mul]

/-- Recursive sequence of HNF operator eigenvalues determined by the Tamagawa recurrence. -/
noncomputable def tamagawaSeq (n q : ℕ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | N + 1 =>
    -∑ k ∈ Finset.range (min n (N + 1)),
      (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ ((k + 1) * k / 2) *
        c (k + 1) * tamagawaSeq n q c (N - k)

/-- Every HNF operator `H_N` acts on `φ` by a scalar `lam N` satisfying the Tamagawa recurrence. -/
lemma exists_hnfOp_eigenvalue {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ}
    {φ : GLA K n → ℂ} {c : ℕ → ℂ} (heigen : IsSphericalHeckeEigenformAt φ v c)
    (hc0 : c 0 = 1) :
    ∃ lam : ℕ → ℂ, lam 0 = 1 ∧
      (∀ N g, hnfOp v hu n N φ g = lam N * φ g) ∧
      (∀ N, 1 ≤ N →
        ∑ k ∈ Finset.range (min n N + 1),
          (-1 : ℂ) ^ k * (Ideal.absNorm v.asIdeal : ℂ) ^ (k * (k - 1) / 2) *
            c k * lam (N - k) = 0) := by
  classical
  have hK : ∀ h, ∀ k₀ ∈ finiteMaxCompact v, φ (h * toGL (finitePlaceMatrix v k₀)) = φ h := fun h k₀ hk₀ =>
    heigen.1 h _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk₀)).mpr hk₀)
  -- At N = 0, hnfSet v hu n 0 and heckeReps v hu n 0 are both singletons inside Kmax
  have h0_hnf : ∃ B₀ ∈ finiteMaxCompact v, hnfSet v hu n 0 = {B₀} := by
    obtain ⟨B₀, hB₀, w, hw, h1w⟩ := exists_hnf_rep v hu n 0 1 (one_mem_finiteMaxCompact v n).1 (by simp)
    rw [Matrix.one_mul] at h1w
    refine ⟨B₀, h1w ▸ hw, ?_⟩
    ext C
    simp only [Finset.mem_singleton]
    constructor
    · intro hC
      have hCmd := hnfSet_mem_matInt_and_det v hu hC
      have hCK : C ∈ finiteMaxCompact v := ⟨hCmd.1, by simpa using hCmd.2⟩
      have hB₀K : B₀ ∈ finiteMaxCompact v := h1w ▸ hw
      have hB₀u : IsUnit B₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hB₀K)
      have hmul : B₀ * (B₀⁻¹ * C) = C := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₀u, Matrix.one_mul]
      exact (hnfSet_unique v hu hB₀ hC
        (finiteMaxCompact_mul v (finiteMaxCompact_inv v hB₀K) hCK) hmul).symm
    · rintro rfl; exact hB₀
  obtain ⟨B₀, hB₀K, hhnf0⟩ := h0_hnf
  have hhecke0 : heckeReps v hu n 0 = {B₀} := by
    ext C
    simp only [heckeReps, hhnf0, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, fun i j => le_trans ((finiteMaxCompact_inv v hB₀K).1 i j) ?_⟩
      change WithZero.exp (0 : ℤ) ≤ WithZero.exp (1 : ℤ)
      exact WithZero.exp_le_exp.mpr (by omega)
  let lam := tamagawaSeq n (Ideal.absNorm v.asIdeal) c
  have hlam0 : lam 0 = 1 := by simp [lam, tamagawaSeq]
  have hlam_succ_eq : ∀ N : ℕ, lam (N + 1) =
      -∑ k ∈ Finset.range (min n (N + 1)),
        (-1 : ℂ) ^ (k + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ ((k + 1) * k / 2) *
          c (k + 1) * lam (N - k) := fun N => by simp [lam, tamagawaSeq]
  have hrec : ∀ N, 1 ≤ N →
      ∑ k ∈ Finset.range (min n N + 1),
        (-1 : ℂ) ^ k * (Ideal.absNorm v.asIdeal : ℂ) ^ (k * (k - 1) / 2) *
          c k * lam (N - k) = 0 := by
    intro N hN
    cases N with
    | zero => omega
    | succ N =>
      rw [Finset.sum_range_succ']
      have h0term : (-1 : ℂ) ^ 0 * (Ideal.absNorm v.asIdeal : ℂ) ^ (0 * (0 - 1) / 2) *
          c 0 * lam (N + 1 - 0) = lam (N + 1) := by simp [hc0]
      rw [h0term, hlam_succ_eq N]
      have hsub : ∀ k : ℕ, N + 1 - (k + 1) = N - k := fun k => Nat.succ_sub_succ N k
      have hk1 : ∀ k : ℕ, k + 1 - 1 = k := fun k => Nat.add_sub_cancel k 1
      simp_rw [hsub, hk1]
      exact add_neg_cancel _
  have heig : ∀ N g, hnfOp v hu n N φ g = lam N * φ g := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro g
      cases N with
      | zero =>
        simp only [hnfOp, hhnf0, Finset.sum_singleton, hlam0, one_mul]
        exact hK g B₀ hB₀K
      | succ N =>
        have htam := tamagawa_identity v hu (Nat.succ_pos N) heigen g
        rw [Finset.sum_range_succ'] at htam
        have hk0 : (-1 : ℂ) ^ 0 * (Ideal.absNorm v.asIdeal : ℂ) ^ (0 * (0 - 1) / 2) *
            (∑ B ∈ heckeReps v hu n 0, ∑ A ∈ hnfSet v hu n (N + 1 - 0),
              φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) =
            hnfOp v hu n (N + 1) φ g := by
          simp only [pow_zero, Nat.zero_mul, Nat.zero_div, one_mul, Nat.sub_zero, hhecke0,
            Finset.sum_singleton, hnfOp]
          have hB₀det := finiteMaxCompact_det_ne_zero v hB₀K
          have hB₀u : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hB₀det
          have hB₀i := finiteMaxCompact_inv v hB₀K
          have hinj_mul : Set.InjOn (fun A : Matrix (Fin n) (Fin n) (v.adicCompletion K) => B₀ * A)
              (hnfSet v hu n (N + 1) : Set _) := by
            intro A₁ _ A₂ _ heq
            have h1 := congrArg (fun X => B₀⁻¹ * X) heq
            dsimp only at h1
            rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB₀u,
              Matrix.one_mul, Matrix.one_mul] at h1
          have hrew : ∑ A ∈ hnfSet v hu n (N + 1),
              φ (g * toGL (finitePlaceMatrix v B₀) * toGL (finitePlaceMatrix v A)) =
              ∑ X ∈ (hnfSet v hu n (N + 1)).image (fun A => B₀ * A),
                φ (g * toGL (finitePlaceMatrix v X)) := by
            rw [Finset.sum_image (f := fun X => φ (g * toGL (finitePlaceMatrix v X))) hinj_mul]
            refine Finset.sum_congr rfl fun A hA => ?_
            rw [mul_assoc g, ← toGL_finitePlaceMatrix_mul v hB₀det (hnfSet_det_ne_zero v hu hA)]
          rw [hrew]
          have hcomp := sum_eq_of_coset_reps v
            (S₁ := (hnfSet v hu n (N + 1)).image (fun A => B₀ * A))
            (S₂ := hnfSet v hu n (N + 1))
            (fun X hX => by
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              rw [Matrix.det_mul]; exact mul_ne_zero hB₀det (hnfSet_det_ne_zero v hu hA))
            (fun A hA => hnfSet_det_ne_zero v hu hA)
            (fun X₁ hX₁ X₂ hX₂ k hk heq => by
              obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hX₁
              obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hX₂
              have hA12 : A₁ * k = A₂ := by
                have h1 := congrArg (fun X => B₀⁻¹ * X) heq
                rwa [Matrix.mul_assoc, ← Matrix.mul_assoc B₀⁻¹, ← Matrix.mul_assoc B₀⁻¹,
                  Matrix.nonsing_inv_mul _ hB₀u, Matrix.one_mul, Matrix.one_mul] at h1
              rw [hnfSet_unique v hu hA₁ hA₂ hk hA12])
            (fun A₁ hA₁ A₂ hA₂ k hk heq => hnfSet_unique v hu hA₁ hA₂ hk heq)
            (fun X hX => by
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
              have hAmd := hnfSet_mem_matInt_and_det v hu hA
              exact exists_hnf_rep v hu n (N + 1) (B₀ * A) (matInt_mul v hB₀K.1 hAmd.1)
                (by rw [Matrix.det_mul, map_mul, hB₀K.2, hAmd.2, one_mul]))
            (fun C hC => by
              have hCmd := hnfSet_mem_matInt_and_det v hu hC
              obtain ⟨A, hA, w, hw, hAw⟩ := exists_hnf_rep v hu n (N + 1) (B₀⁻¹ * C)
                (matInt_mul v hB₀i.1 hCmd.1)
                (by rw [Matrix.det_mul, map_mul, hB₀i.2, hCmd.2, one_mul])
              refine ⟨B₀ * A, Finset.mem_image_of_mem _ hA, w, hw, ?_⟩
              rw [← hAw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₀u,
                Matrix.one_mul])
          exact hcomp.2 φ hK g
        rw [hk0] at htam
        have htail : ∑ k ∈ Finset.range (min n (N + 1)),
            (-1 : ℂ) ^ (k + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ ((k + 1) * (k + 1 - 1) / 2) *
              (∑ B ∈ heckeReps v hu n (k + 1), ∑ A ∈ hnfSet v hu n (N + 1 - (k + 1)),
                φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))) =
            (∑ k ∈ Finset.range (min n (N + 1)),
              (-1 : ℂ) ^ (k + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ ((k + 1) * k / 2) *
                c (k + 1) * lam (N - k)) * φ g := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k < min n (N + 1) := Finset.mem_range.mp hk
          have hk1_n : k + 1 ≤ n := by omega
          have hsub : N + 1 - (k + 1) = N - k := Nat.succ_sub_succ N k
          have hk1_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          rw [hsub, hk1_sub]
          have hinner : ∀ B ∈ heckeReps v hu n (k + 1),
              ∑ A ∈ hnfSet v hu n (N - k),
                φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A)) =
              lam (N - k) * φ (g * toGL (finitePlaceMatrix v B)) := fun B _ =>
            ih (N - k) (by omega) (g * toGL (finitePlaceMatrix v B))
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
            sum_heckeReps_eigen v hu heigen hk1_n g]
          ring
        rw [htail] at htam
        rw [hlam_succ_eq N]
        linear_combination htam
  exact ⟨lam, hlam0, heig, hrec⟩

end TamagawaIdentity

section SatakeBound

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open Classical in
/-- Recursive multiplicity of `C` in an iterated product of HNF Hecke operators `Ms`. -/
def hnfMult {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} :
    List ℕ → Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℕ
  | [], C => if C ∈ finiteMaxCompact v then 1 else 0
  | M :: Ms, C => ∑ B ∈ hnfSet v hu n M, hnfMult hu Ms (B⁻¹ * C)

lemma hnfMult_right_Kmax {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (Ms : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    {k₀ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk₀ : k₀ ∈ finiteMaxCompact v) :
    hnfMult v hu Ms (C * k₀) = hnfMult v hu Ms C := by
  induction Ms generalizing C with
  | nil =>
    simp only [hnfMult]
    have hiff : C * k₀ ∈ finiteMaxCompact v ↔ C ∈ finiteMaxCompact v := by
      constructor
      · intro h
        have hku : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
        have heq : C = (C * k₀) * k₀⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hku, Matrix.mul_one]
        rw [heq]; exact finiteMaxCompact_mul v h (finiteMaxCompact_inv v hk₀)
      · intro h; exact finiteMaxCompact_mul v h hk₀
    by_cases hC : C ∈ finiteMaxCompact v
    · rw [if_pos (hiff.mpr hC), if_pos hC]
    · rw [if_neg (mt hiff.mp hC), if_neg hC]
  | cons M Ms ih =>
    simp only [hnfMult]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Matrix.mul_assoc]
    exact ih (B⁻¹ * C)

lemma hnfMult_left_Kmax {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (Ms : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    {k₀ : Matrix (Fin n) (Fin n) (v.adicCompletion K)} (hk₀ : k₀ ∈ finiteMaxCompact v) :
    hnfMult v hu Ms (k₀ * C) = hnfMult v hu Ms C := by
  classical
  induction Ms generalizing C k₀ with
  | nil =>
    simp only [hnfMult]
    have hiff : k₀ * C ∈ finiteMaxCompact v ↔ C ∈ finiteMaxCompact v := by
      constructor
      · intro h
        have hku : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
        have heq : C = k₀⁻¹ * (k₀ * C) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hku, Matrix.one_mul]
        rw [heq]; exact finiteMaxCompact_mul v (finiteMaxCompact_inv v hk₀) h
      · intro h; exact finiteMaxCompact_mul v hk₀ h
    by_cases hC : C ∈ finiteMaxCompact v
    · rw [if_pos (hiff.mpr hC), if_pos hC]
    · rw [if_neg (mt hiff.mp hC), if_neg hC]
  | cons M Ms ih =>
    simp only [hnfMult]
    have hk₀i := finiteMaxCompact_inv v hk₀
    have hk₀u : IsUnit k₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₀)
    have hrep : ∀ B ∈ hnfSet v hu n M,
        ∃ B' ∈ hnfSet v hu n M, ∃ u' ∈ finiteMaxCompact v, k₀⁻¹ * B = B' * u' := by
      intro B hB
      have hBmd := hnfSet_mem_matInt_and_det v hu hB
      obtain ⟨B', hB'hnf, w, hw, hMw⟩ := exists_hnf_rep v hu n M (k₀⁻¹ * B)
        (matInt_mul v hk₀i.1 hBmd.1) (by rw [Matrix.det_mul, map_mul, hk₀i.2, hBmd.2, one_mul])
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      refine ⟨B', hB'hnf, w⁻¹, finiteMaxCompact_inv v hw, ?_⟩
      rw [← hMw, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hwu, Matrix.mul_one]
    choose f hf_mem u' hu'_mem hfu' using fun B (hB : B ∈ hnfSet v hu n M) => hrep B hB
    refine Finset.sum_bij (fun B hB => f B hB) (fun B hB => hf_mem B hB) ?_ ?_ ?_
    · intro B₁ hB₁ B₂ hB₂ hfeq
      have heq1 := hfu' B₁ hB₁
      have heq2 := hfu' B₂ hB₂
      rw [hfeq] at heq1
      let v₁ := u' B₁ hB₁
      let v₂ := u' B₂ hB₂
      have hv₁ : v₁ ∈ finiteMaxCompact v := hu'_mem B₁ hB₁
      have hv₂ : v₂ ∈ finiteMaxCompact v := hu'_mem B₂ hB₂
      have hu1 := finiteMaxCompact_det_ne_zero v hv₁
      have h1 : B₁ = k₀ * (f B₂ hB₂ * v₁) := by
        rw [← heq1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₀u, Matrix.one_mul]
      have h2 : B₂ = k₀ * (f B₂ hB₂ * v₂) := by
        rw [← heq2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hk₀u, Matrix.one_mul]
      have hB12 : B₁ * (v₁⁻¹ * v₂) = B₂ := by
        calc B₁ * (v₁⁻¹ * v₂) = k₀ * (f B₂ hB₂ * v₁) * (v₁⁻¹ * v₂) := by rw [h1]
          _ = k₀ * (f B₂ hB₂ * (v₁ * v₁⁻¹) * v₂) := by simp only [Matrix.mul_assoc]
          _ = k₀ * (f B₂ hB₂ * v₂) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu1), Matrix.mul_one]
          _ = B₂ := h2.symm
      exact hnfSet_unique v hu hB₁ hB₂ (finiteMaxCompact_mul v (finiteMaxCompact_inv v hv₁) hv₂) hB12
    · intro B' hB'
      have hB'md := hnfSet_mem_matInt_and_det v hu hB'
      obtain ⟨B, hBhnf, w, hw, hMw⟩ := exists_hnf_rep v hu n M (k₀ * B')
        (matInt_mul v hk₀.1 hB'md.1) (by rw [Matrix.det_mul, map_mul, hk₀.2, hB'md.2, one_mul])
      refine ⟨B, hBhnf, ?_⟩
      have hfu := hfu' B hBhnf
      have hwu : IsUnit w.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw)
      have h1 : k₀⁻¹ * B = B' * w := by
        rw [← hMw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hk₀u,
          Matrix.one_mul]
      have h2 : f B hBhnf * (u' B hBhnf * w⁻¹) = B' := by
        rw [← Matrix.mul_assoc, ← hfu, h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hwu,
          Matrix.mul_one]
      exact hnfSet_unique v hu (hf_mem B hBhnf) hB'
        (finiteMaxCompact_mul v (hu'_mem B hBhnf) (finiteMaxCompact_inv v hw)) h2
    · intro B hB
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hB)
      have hB'u : IsUnit (f B hB).det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu (hf_mem B hB))
      have hu'u : IsUnit (u' B hB).det :=
        isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v (hu'_mem B hB))
      have hrel : B⁻¹ * (k₀ * C) = (u' B hB)⁻¹ * ((f B hB)⁻¹ * C) := by
        have h1' : (k₀⁻¹ * B) * ((u' B hB)⁻¹ * (f B hB)⁻¹) = 1 := by
          rw [hfu' B hB, Matrix.mul_assoc, ← Matrix.mul_assoc (u' B hB),
            Matrix.mul_nonsing_inv _ hu'u, Matrix.one_mul, Matrix.mul_nonsing_inv _ hB'u]
        have hinv_eq : B⁻¹ * k₀ = (u' B hB)⁻¹ * (f B hB)⁻¹ := by
          calc B⁻¹ * k₀ = (B⁻¹ * k₀) * ((k₀⁻¹ * B) * ((u' B hB)⁻¹ * (f B hB)⁻¹)) := by
                rw [h1', Matrix.mul_one]
            _ = B⁻¹ * (k₀ * k₀⁻¹) * B * ((u' B hB)⁻¹ * (f B hB)⁻¹) := by
                simp only [Matrix.mul_assoc]
            _ = (B⁻¹ * B) * ((u' B hB)⁻¹ * (f B hB)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hk₀u, Matrix.mul_one]
            _ = (u' B hB)⁻¹ * (f B hB)⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
        rw [← Matrix.mul_assoc, hinv_eq, Matrix.mul_assoc]
      rw [hrel]
      exact ih ((f B hB)⁻¹ * C) (finiteMaxCompact_inv v (hu'_mem B hB))

lemma hnfMult_eq_zero_of_not_int_or_det {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (Ms : List ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (h : ¬ (C ∈ matInt v n ∧ Valued.v C.det = WithZero.exp (-(Ms.sum : ℤ)))) :
    hnfMult v hu Ms C = 0 := by
  induction Ms generalizing C with
  | nil =>
    simp only [hnfMult]
    rw [if_neg]
    intro hK
    apply h
    exact ⟨hK.1, by simpa using hK.2⟩
  | cons M Ms ih =>
    simp only [hnfMult]
    refine Finset.sum_eq_zero fun B hB => ih (B⁻¹ * C) ?_
    rintro ⟨hint, hdet⟩
    apply h
    have hBmd := hnfSet_mem_matInt_and_det v hu hB
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hB)
    have hCeq : C = B * (B⁻¹ * C) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul]
    refine ⟨hCeq ▸ matInt_mul v hBmd.1 hint, ?_⟩
    rw [hCeq, Matrix.det_mul, map_mul, hBmd.2, hdet, ← WithZero.exp_add]
    congr 1; simp; omega

lemma hnfMult_singleton_le_one {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (N : ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    hnfMult v hu [N] C ≤ 1 := by
  classical
  simp only [hnfMult, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ => ?_
  obtain ⟨hB₁hnf, hw₁⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨hB₂hnf, hw₂⟩ := Finset.mem_filter.mp hB₂
  have hB₁u : IsUnit B₁.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hB₁hnf)
  have hB₂u : IsUnit B₂.det := isUnit_iff_ne_zero.mpr (hnfSet_det_ne_zero v hu hB₂hnf)
  have hw₂u : IsUnit (B₂⁻¹ * C).det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hw₂)
  have h1 : B₁ * (B₁⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₁u, Matrix.one_mul]
  have h2 : B₂ * (B₂⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₂u, Matrix.one_mul]
  have hB12 : B₁ * ((B₁⁻¹ * C) * (B₂⁻¹ * C)⁻¹) = B₂ := by
    calc B₁ * ((B₁⁻¹ * C) * (B₂⁻¹ * C)⁻¹)
        = (B₁ * (B₁⁻¹ * C)) * (B₂⁻¹ * C)⁻¹ := by rw [← Matrix.mul_assoc]
      _ = (B₂ * (B₂⁻¹ * C)) * (B₂⁻¹ * C)⁻¹ := by rw [h1, h2]
      _ = B₂ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw₂u, Matrix.mul_one]
  exact hnfSet_unique v hu hB₁hnf hB₂hnf (finiteMaxCompact_mul v hw₁ (finiteMaxCompact_inv v hw₂)) hB12

lemma hnfMult_replicate_append_le {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ)) {n : ℕ} (t N₀ N : ℕ)
    (C : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
    hnfMult v hu (List.replicate t N₀ ++ [N]) C ≤ (hnfSet v hu n N₀).card ^ t := by
  induction t generalizing C with
  | zero =>
    simpa using hnfMult_singleton_le_one v hu N C
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, hnfMult]
    calc ∑ B ∈ hnfSet v hu n N₀, hnfMult v hu (List.replicate t N₀ ++ [N]) (B⁻¹ * C)
        ≤ ∑ _B ∈ hnfSet v hu n N₀, (hnfSet v hu n N₀).card ^ t :=
          Finset.sum_le_sum fun B _ => ih (B⁻¹ * C)
      _ = (hnfSet v hu n N₀).card ^ (t + 1) := by
          rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Iterated composition of HNF Hecke operators `H_{M_1} ∘ ⋯ ∘ H_{M_r}`. -/
noncomputable def iterHnf {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} : List ℕ → (GLA K n → ℂ) → GLA K n → ℂ
  | [], φ, g => φ g
  | M :: Ms, φ, g => ∑ B ∈ hnfSet v hu n M, iterHnf hu Ms φ (g * toGL (finitePlaceMatrix v B))

lemma iterHnf_eigen {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} {φ : GLA K n → ℂ} {lam : ℕ → ℂ}
    (hlam : ∀ M g, hnfOp v hu n M φ g = lam M * φ g)
    (Ms : List ℕ) (g : GLA K n) :
    iterHnf v hu Ms φ g = (Ms.map lam).prod * φ g := by
  induction Ms generalizing g with
  | nil => simp [iterHnf]
  | cons M Ms ih =>
    simp only [iterHnf, List.map_cons, List.prod_cons]
    have hinner : ∀ B ∈ hnfSet v hu n M,
        iterHnf v hu Ms φ (g * toGL (finitePlaceMatrix v B)) =
          (Ms.map lam).prod * φ (g * toGL (finitePlaceMatrix v B)) := fun B _ => ih _
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    change (Ms.map lam).prod * hnfOp v hu n M φ g = _
    rw [hlam M g]
    ring

lemma iterHnf_eq_sum_hnf {u : v.adicCompletion K} (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    {n : ℕ} {φ : GLA K n → ℂ}
    (hK : ∀ g, ∀ k ∈ finiteMaxCompact v, φ (g * toGL (finitePlaceMatrix v k)) = φ g)
    (Ms : List ℕ) (g : GLA K n) :
    iterHnf v hu Ms φ g =
      ∑ C ∈ hnfSet v hu n Ms.sum, (hnfMult v hu Ms C : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
  classical
  induction Ms generalizing g with
  | nil =>
    simp only [iterHnf, List.sum_nil]
    obtain ⟨B₀, hB₀hnf, w, hw, h1w⟩ := exists_hnf_rep v hu n 0 1 (one_mem_finiteMaxCompact v n).1 (by simp)
    rw [Matrix.one_mul] at h1w
    have hB₀K : B₀ ∈ finiteMaxCompact v := h1w ▸ hw
    have hsing : hnfSet v hu n 0 = {B₀} := by
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hC
        have hCmd := hnfSet_mem_matInt_and_det v hu hC
        have hCK : C ∈ finiteMaxCompact v := ⟨hCmd.1, by simpa using hCmd.2⟩
        have hB₀u : IsUnit B₀.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hB₀K)
        have hmul : B₀ * (B₀⁻¹ * C) = C := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB₀u, Matrix.one_mul]
        exact (hnfSet_unique v hu hB₀hnf hC
          (finiteMaxCompact_mul v (finiteMaxCompact_inv v hB₀K) hCK) hmul).symm
      · rintro rfl; exact hB₀hnf
    rw [hsing, Finset.sum_singleton]
    simp only [hnfMult, if_pos hB₀K, Nat.cast_one, one_mul]
    exact (hK g B₀ hB₀K).symm
  | cons M Ms ih =>
    simp only [iterHnf, List.sum_cons]
    have hstep : ∀ B ∈ hnfSet v hu n M,
        iterHnf v hu Ms φ (g * toGL (finitePlaceMatrix v B)) =
          ∑ A ∈ hnfSet v hu n Ms.sum,
            (hnfMult v hu Ms A : ℂ) * φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A)) :=
      fun B _ => ih _
    rw [Finset.sum_congr rfl hstep]
    have hrep : ∀ B ∈ hnfSet v hu n M, ∀ A ∈ hnfSet v hu n Ms.sum,
        ∃ C ∈ hnfSet v hu n (M + Ms.sum), ∃ w ∈ finiteMaxCompact v, (B * A) * w = C := by
      intro B hB A hA
      have hBmd := hnfSet_mem_matInt_and_det v hu hB
      have hAmd := hnfSet_mem_matInt_and_det v hu hA
      exact exists_hnf_rep v hu n (M + Ms.sum) (B * A) (matInt_mul v hBmd.1 hAmd.1)
        (by rw [Matrix.det_mul, map_mul, hBmd.2, hAmd.2, ← WithZero.exp_add]; congr 1; omega)
    have hinner : ∀ B ∈ hnfSet v hu n M,
        ∑ A ∈ hnfSet v hu n Ms.sum,
          (hnfMult v hu Ms A : ℂ) * φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A)) =
        ∑ C ∈ hnfSet v hu n (M + Ms.sum),
          (hnfMult v hu Ms (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
      intro B hB
      have hBdet := hnfSet_det_ne_zero v hu hB
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
      have hBmd := hnfSet_mem_matInt_and_det v hu hB
      choose f hf_mem w hw_mem hBAw using fun A (hA : A ∈ hnfSet v hu n Ms.sum) => hrep B hB A hA
      have hinj : ∀ A₁ (hA₁ : A₁ ∈ hnfSet v hu n Ms.sum) A₂ (hA₂ : A₂ ∈ hnfSet v hu n Ms.sum),
          f A₁ hA₁ = f A₂ hA₂ → A₁ = A₂ := by
        intro A₁ hA₁ A₂ hA₂ hfeq
        have h1 := hBAw A₁ hA₁
        have h2 := hBAw A₂ hA₂
        rw [hfeq] at h1
        have hw₂u : IsUnit (w A₂ hA₂).det :=
          isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v (hw_mem A₂ hA₂))
        have hBAeq : B * (A₁ * w A₁ hA₁) = B * (A₂ * w A₂ hA₂) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2]
        have hcancel := congrArg (fun X => B⁻¹ * X) hBAeq
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul] at hcancel
        have hA12 : A₁ * (w A₁ hA₁ * (w A₂ hA₂)⁻¹) = A₂ := by
          rw [← Matrix.mul_assoc, hcancel, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hw₂u, Matrix.mul_one]
        exact hnfSet_unique v hu hA₁ hA₂
          (finiteMaxCompact_mul v (hw_mem A₁ hA₁) (finiteMaxCompact_inv v (hw_mem A₂ hA₂))) hA12
      have hBA_phi : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) (hA : A ∈ hnfSet v hu n Ms.sum),
          φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A)) =
            φ (g * toGL (finitePlaceMatrix v (f A hA))) := by
        intro A hA
        have hAdet := hnfSet_det_ne_zero v hu hA
        have hwdet := finiteMaxCompact_det_ne_zero v (hw_mem A hA)
        rw [mul_assoc g, ← toGL_finitePlaceMatrix_mul v hBdet hAdet, ← hBAw A hA,
          toGL_finitePlaceMatrix_mul v (by rw [Matrix.det_mul]; exact mul_ne_zero hBdet hAdet) hwdet,
          ← mul_assoc, hK _ _ (hw_mem A hA)]
      let pickC (A : Matrix (Fin n) (Fin n) (v.adicCompletion K)) :
          Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
        if hA : A ∈ hnfSet v hu n Ms.sum then f A hA else 0
      have hinj' : Set.InjOn pickC (hnfSet v hu n Ms.sum : Set _) := by
        intro A₁ hA₁ A₂ hA₂ heq
        have h1 : A₁ ∈ hnfSet v hu n Ms.sum := hA₁
        have h2 : A₂ ∈ hnfSet v hu n Ms.sum := hA₂
        dsimp [pickC] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        exact hinj A₁ h1 A₂ h2 heq
      calc ∑ A ∈ hnfSet v hu n Ms.sum,
            (hnfMult v hu Ms A : ℂ) * φ (g * toGL (finitePlaceMatrix v B) * toGL (finitePlaceMatrix v A))
          = ∑ A ∈ hnfSet v hu n Ms.sum,
            (hnfMult v hu Ms (B⁻¹ * pickC A) : ℂ) * φ (g * toGL (finitePlaceMatrix v (pickC A))) := by
              refine Finset.sum_congr rfl fun A hA => ?_
              have hp : pickC A = f A hA := dif_pos hA
              rw [hp, hBA_phi A hA]
              have hinv : B⁻¹ * f A hA = A * w A hA := by
                rw [← hBAw A hA, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹,
                  Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
              rw [hinv, hnfMult_right_Kmax v hu Ms A (hw_mem A hA)]
        _ = ∑ C ∈ (hnfSet v hu n Ms.sum).image pickC,
            (hnfMult v hu Ms (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
              rw [Finset.sum_image (f := fun C =>
                (hnfMult v hu Ms (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C))) hinj']
        _ = ∑ C ∈ hnfSet v hu n (M + Ms.sum),
            (hnfMult v hu Ms (B⁻¹ * C) : ℂ) * φ (g * toGL (finitePlaceMatrix v C)) := by
              refine Finset.sum_subset ?_ ?_
              · intro C hC
                obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
                have hp : pickC A = f A hA := dif_pos hA
                rw [hp]; exact hf_mem A hA
              · intro C hChnf hCnot
                suffices h0 : hnfMult v hu Ms (B⁻¹ * C) = 0 by simp [h0]
                by_contra hne
                have hcond : B⁻¹ * C ∈ matInt v n ∧
                    Valued.v (B⁻¹ * C).det = WithZero.exp (-(Ms.sum : ℤ)) := by
                  by_contra hnc
                  exact hne (hnfMult_eq_zero_of_not_int_or_det v hu Ms (B⁻¹ * C) hnc)
                obtain ⟨A, hAhnf, w₀, hw₀, hBCw⟩ := exists_hnf_rep v hu n Ms.sum (B⁻¹ * C) hcond.1 hcond.2
                have hBA_eq : B * A = C * w₀ := by
                  rw [← hBCw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
                    Matrix.one_mul]
                have hCw : C * (w₀ * w A hAhnf) = f A hAhnf := by
                  rw [← Matrix.mul_assoc, ← hBA_eq, hBAw A hAhnf]
                have hCeq : C = f A hAhnf :=
                  hnfSet_unique v hu hChnf (hf_mem A hAhnf)
                    (finiteMaxCompact_mul v hw₀ (hw_mem A hAhnf)) hCw
                exact hCnot (Finset.mem_image.mpr ⟨A, hAhnf, (dif_pos hAhnf).trans hCeq.symm⟩)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    rfl

/-- Linking `lam N₀ ^ (n - 1) * lam N` to the sum of `‖sphericalFn C‖` over `hnfSet v hu n (n * m)`. -/
lemma norm_lam_mul_le_sum_sphericalFn {n : ℕ} (hn : 1 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    {lam : ℕ → ℂ} (hlam : ∀ M g, hnfOp v hu n M φ g = lam M * φ g)
    {N₀ N m : ℕ} (hm : (n - 1) * N₀ + N = n * m) :
    ‖lam N₀‖ ^ (n - 1) * ‖lam N‖ ≤
      ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) *
        ∑ C ∈ hnfSet v hu n (n * m), ‖sphericalFn v hu hn φ g₀ C‖ := by
  classical
  have hK : ∀ h, ∀ k₀ ∈ finiteMaxCompact v, φ (h * toGL (finitePlaceMatrix v k₀)) = φ h := fun h k₀ hk₀ =>
    heigen.1 h _ ((isInMaximalCompactAt_toGL_iff v (finiteMaxCompact_det_ne_zero v hk₀)).mpr hk₀)
  let Ms : List ℕ := List.replicate (n - 1) N₀ ++ [N]
  have hMs_sum : Ms.sum = n * m := by
    simp only [Ms, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil,
      add_zero, hm]
  have hMs_prod : (Ms.map lam).prod = lam N₀ ^ (n - 1) * lam N := by
    simp [Ms]
  have hiter := (iterHnf_eigen v hu hlam Ms g₀).symm.trans (iterHnf_eq_sum_hnf v hu hK Ms g₀)
  rw [hMs_prod, hMs_sum] at hiter
  -- Partition hnfSet (n * m) into double cosets dcReps a
  let parts : Finset (Fin n → ℕ) := (hnfExponents n (n * m)).filter Antitone
  have hhnf_part : hnfSet v hu n (n * m) = parts.biUnion (dcReps v hu) := by
    ext C
    simp only [Finset.mem_biUnion]
    constructor
    · intro hC
      have hCmd := hnfSet_mem_matInt_and_det v hu hC
      have hCdet := hnfSet_det_ne_zero v hu hC
      obtain ⟨k₁, hk₁, k₂, hk₂, b, hb_anti, hCsnf⟩ := exists_smith_normal_form v hu n C hCdet
      have hb_nonneg : ∀ i : Fin n, 0 ≤ b i := by
        intro i
        have h1 : IsUnit k₁.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₁)
        have h2 : IsUnit k₂.det := isUnit_iff_ne_zero.mpr (finiteMaxCompact_det_ne_zero v hk₂)
        have hD : Matrix.diagonal (fun j => u ^ b j) = k₁⁻¹ * C * k₂⁻¹ := by
          rw [hCsnf]
          calc Matrix.diagonal (fun j => u ^ b j)
              = (k₁⁻¹ * k₁) * Matrix.diagonal (fun j => u ^ b j) * (k₂ * k₂⁻¹) := by
                  rw [Matrix.nonsing_inv_mul _ h1, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul, Matrix.mul_one]
            _ = k₁⁻¹ * (k₁ * Matrix.diagonal (fun j => u ^ b j) * k₂) * k₂⁻¹ := by
                  simp only [Matrix.mul_assoc]
        have hv : Valued.v (u ^ b i) ≤ 1 := by
          have hmem := matInt_mul v (matInt_mul v (finiteMaxCompact_inv v hk₁).1 hCmd.1)
            (finiteMaxCompact_inv v hk₂).1
          rw [← hD] at hmem; simpa using hmem i i
        rw [val_zpow_uniformizer v hu] at hv
        change WithZero.exp (-b i) ≤ WithZero.exp (0 : ℤ) at hv
        rw [WithZero.exp_le_exp] at hv; omega
      let a : Fin n → ℕ := fun i => (b i).toNat
      have ha_cast : ∀ i : Fin n, (a i : ℤ) = b i := fun i => Int.toNat_of_nonneg (hb_nonneg i)
      have ha_anti : Antitone a := fun i j hij => by
        have := hb_anti hij; have := ha_cast i; have := ha_cast j; omega
      have ha_sum : ∑ i : Fin n, a i = n * m := by
        have hdet : Valued.v C.det = WithZero.exp (-(∑ i : Fin n, b i)) := by
          rw [hCsnf, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hk₁.2, hk₂.2, one_mul, mul_one,
            Matrix.det_diagonal, map_prod]
          have hterm : ∀ i : Fin n, Valued.v (u ^ b i) = WithZero.exp (-b i) :=
            fun i => val_zpow_uniformizer v hu _
          simp_rw [hterm]
          have hsum : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
              ∏ i ∈ t, WithZero.exp (f i) = WithZero.exp (∑ i ∈ t, f i) := fun t f => by
            induction t using Finset.induction_on with
            | empty => rfl
            | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, WithZero.exp_add]
          rw [hsum, Finset.sum_neg_distrib]
        rw [hCmd.2] at hdet
        have h' := WithZero.exp_injective hdet
        have hcast : ((∑ i : Fin n, a i : ℕ) : ℤ) = ∑ i : Fin n, b i := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => ha_cast i
        omega
      refine ⟨a, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ha_sum⟩, ha_anti⟩
        rw [Finset.mem_range]
        have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · refine Finset.mem_filter.mpr ⟨ha_sum.symm ▸ hC, k₁, hk₁, k₂, hk₂, ?_⟩
        have hdiag : (Matrix.diagonal fun i : Fin n => u ^ (a i : ℤ)) =
            Matrix.diagonal fun i : Fin n => u ^ b i := by
          refine Matrix.ext fun i j => ?_
          by_cases hij : i = j
          · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ha_cast i]
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hdiag]; exact hCsnf
    · rintro ⟨a, ha, hCdc⟩
      have ha_sum : ∑ i : Fin n, a i = n * m := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hChnf := (Finset.mem_filter.mp hCdc).1
      rwa [ha_sum] at hChnf
  have hdisj : (parts : Set (Fin n → ℕ)).PairwiseDisjoint (dcReps v hu) := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hCa hCb
    apply hne
    obtain ⟨-, k₁, hk₁, k₂, hk₂, hCa_eq⟩ := Finset.mem_filter.mp hCa
    obtain ⟨-, k₁', hk₁', k₂', hk₂', hCb_eq⟩ := Finset.mem_filter.mp hCb
    have ha_anti : Antitone a := (Finset.mem_filter.mp ha).2
    have hb_anti : Antitone b := (Finset.mem_filter.mp hb).2
    have heqZ := snf_unique v hu (fun i j hij => Int.ofNat_le.mpr (ha_anti hij))
      (fun i j hij => Int.ofNat_le.mpr (hb_anti hij)) hk₁ hk₂ hk₁' hk₂' (hCa_eq.symm.trans hCb_eq)
    ext i; exact Int.ofNat.inj (congrFun heqZ i)
  -- Replace φ (g₀ * C) by sphericalFn C * φ g₀ on each double coset dcReps a
  have hblock : ∀ a ∈ parts,
      ∑ C ∈ dcReps v hu a, (hnfMult v hu Ms C : ℂ) * φ (g₀ * toGL (finitePlaceMatrix v C)) =
        (∑ C ∈ dcReps v hu a, (hnfMult v hu Ms C : ℂ) * sphericalFn v hu hn φ g₀ C) * φ g₀ := by
    intro a ha
    let mA := hnfMult v hu Ms (Matrix.diagonal fun i => u ^ (a i : ℤ))
    have hconst : ∀ C ∈ dcReps v hu a, hnfMult v hu Ms C = mA := by
      intro C hC
      obtain ⟨-, k₁, hk₁, k₂, hk₂, rfl⟩ := Finset.mem_filter.mp hC
      rw [hnfMult_right_Kmax v hu Ms _ hk₂, hnfMult_left_Kmax v hu Ms _ hk₁]
    have h1 : ∑ C ∈ dcReps v hu a, (hnfMult v hu Ms C : ℂ) * φ (g₀ * toGL (finitePlaceMatrix v C)) =
        (mA : ℂ) * ∑ C ∈ dcReps v hu a, φ (g₀ * toGL (finitePlaceMatrix v C)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C hC => by rw [hconst C hC]
    have h2 : ∑ C ∈ dcReps v hu a, (hnfMult v hu Ms C : ℂ) * sphericalFn v hu hn φ g₀ C =
        (mA : ℂ) * ∑ C ∈ dcReps v hu a, sphericalFn v hu hn φ g₀ C := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C hC => by rw [hconst C hC]
    rw [h1, h2, sum_dcReps_eq_sum_sphericalFn v hn hcusp heigen hg₀ hu hsupp hloc hsupp_inv hloc_inv
      (Finset.mem_filter.mp ha).2 g₀, mul_assoc]
  rw [hhnf_part, Finset.sum_biUnion hdisj] at hiter
  rw [Finset.sum_congr rfl hblock, ← Finset.sum_mul, ← Finset.sum_biUnion hdisj, ← hhnf_part] at hiter
  have hlameq : lam N₀ ^ (n - 1) * lam N =
      ∑ C ∈ hnfSet v hu n (n * m), (hnfMult v hu Ms C : ℂ) * sphericalFn v hu hn φ g₀ C :=
    mul_right_cancel₀ hg₀ hiter
  have hnorm := congrArg norm hlameq
  rw [norm_mul, norm_pow] at hnorm
  rw [hnorm]
  calc ‖∑ C ∈ hnfSet v hu n (n * m), (hnfMult v hu Ms C : ℂ) * sphericalFn v hu hn φ g₀ C‖
      ≤ ∑ C ∈ hnfSet v hu n (n * m), ‖(hnfMult v hu Ms C : ℂ) * sphericalFn v hu hn φ g₀ C‖ :=
        norm_sum_le _ _
    _ = ∑ C ∈ hnfSet v hu n (n * m), (hnfMult v hu Ms C : ℝ) * ‖sphericalFn v hu hn φ g₀ C‖ := by
        refine Finset.sum_congr rfl fun C _ => by rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ C ∈ hnfSet v hu n (n * m),
          ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) * ‖sphericalFn v hu hn φ g₀ C‖ := by
        refine Finset.sum_le_sum fun C _ => ?_
        have hle_nat := hnfMult_replicate_append_le v hu (n - 1) N₀ N C
        have hle_real : (hnfMult v hu Ms C : ℝ) ≤ ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) := by
          exact_mod_cast hle_nat
        exact mul_le_mul_of_nonneg_right hle_real (norm_nonneg _)
    _ = ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) *
          ∑ C ∈ hnfSet v hu n (n * m), ‖sphericalFn v hu hn φ g₀ C‖ := by
        rw [Finset.mul_sum]

/-- Jensen / Hölder inequality on a finset for exponent `2 + ε`. -/
lemma sum_norm_le_rpow_card {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) {B ε : ℝ} (hB0 : 0 ≤ B) (hε : 0 < ε)
    (hB : ∑ x ∈ S, (f x) ^ (2 + ε) ≤ B) :
    ∑ x ∈ S, f x ≤ B ^ ((2 + ε)⁻¹) * (S.card : ℝ) ^ ((1 + ε) / (2 + ε)) := by
  by_cases hS : S.Nonempty
  · have hMpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hp : (1 : ℝ) ≤ 2 + ε := by linarith
    have hp_pos : (0 : ℝ) < 2 + ε := by linarith
    have hconv := convexOn_rpow hp
    have hw_nonneg : ∀ x ∈ S, (0 : ℝ) ≤ (S.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hMpos.le
    have hw_sum : ∑ _x ∈ S, (S.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hMpos.ne']
    have hjen := hconv.map_sum_le hw_nonneg hw_sum (fun x hx => Set.mem_Ici.mpr (hf x hx))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    have havg : ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x) ^ (2 + ε) ≤ (S.card : ℝ)⁻¹ * B :=
      le_trans hjen (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hMpos.le))
    have havg_nonneg : 0 ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x :=
      mul_nonneg (inv_nonneg.mpr hMpos.le) (Finset.sum_nonneg hf)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg havg_nonneg _) havg (inv_nonneg.mpr hp_pos.le)
    rw [Real.rpow_rpow_inv havg_nonneg hp_pos.ne', Real.mul_rpow (inv_nonneg.mpr hMpos.le) hB0] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow hMpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hmul
    have hcard_exp : (S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ (2 + ε)⁻¹ =
        (S.card : ℝ) ^ ((1 + ε) / (2 + ε)) := by
      have hne0 : (1 : ℝ) + -(2 + ε)⁻¹ ≠ 0 := by
        have hlt1 : (2 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      rw [Real.inv_rpow hMpos.le, ← Real.rpow_neg hMpos.le, ← Real.rpow_one_add' hMpos.le hne0]
      congr 1; field_simp; ring
    calc ∑ x ∈ S, f x ≤ (S.card : ℝ) * (((S.card : ℝ)⁻¹) ^ (2 + ε)⁻¹ * B ^ (2 + ε)⁻¹) := hmul
      _ = B ^ (2 + ε)⁻¹ * ((S.card : ℝ) * ((S.card : ℝ)⁻¹) ^ (2 + ε)⁻¹) := by ring
      _ = B ^ (2 + ε)⁻¹ * (S.card : ℝ) ^ ((1 + ε) / (2 + ε)) := by rw [hcard_exp]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Polynomial growth of normalized HNF eigenvalues `h N = lam N / (√q)^{N(n-1)}`:
for every `r > 1`, `‖h N‖ ≤ C * r ^ N` for all `N`. -/
lemma exists_h_growth_bound {n : ℕ} (hn2 : 2 ≤ n)
    {ω : (Adeles K)ˣ → ℂ} {φ : GLA K n → ℂ} {c : ℕ → ℂ}
    (htemp : IsTemperedAt (n := n) (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω)
    (hcusp : IsUnitaryCuspForm φ ω) (heigen : IsSphericalHeckeEigenformAt φ v c)
    {g₀ : GLA K n} (hg₀ : φ g₀ ≠ 0)
    {z : (Adeles K)ˣ} {u : v.adicCompletion K}
    (hu : Valued.v u = WithZero.exp (-1 : ℤ))
    (hsupp : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z))
    (hloc : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z) = Matrix.scalar (Fin n) u)
    (hsupp_inv : IsSupportedAt v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹))
    (hloc_inv : localMatrix v (Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹) = Matrix.scalar (Fin n) u⁻¹)
    {lam : ℕ → ℂ} (hlam : ∀ M g, hnfOp v hu n M φ g = lam M * φ g)
    {r : ℝ} (hr : 1 < r) :
    let q := Ideal.absNorm v.asIdeal
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖lam N / (Real.sqrt q : ℂ) ^ (N * (n - 1))‖ ≤ C * r ^ N := by
  classical
  intro q
  have hn1 : 1 ≤ n := by omega
  have hq2 : 2 ≤ q := two_le_absNorm v
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hres_bound : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ N : ℕ, N % n = j.1 →
      ‖lam N / (Real.sqrt q : ℂ) ^ (N * (n - 1))‖ ≤ Cj * r ^ N := by
    intro j
    by_cases hex : ∃ N₀ : ℕ, N₀ % n = j.1 ∧ lam N₀ ≠ 0
    · obtain ⟨N₀, hN₀mod, hN₀ne⟩ := hex
      let α : ℝ := (1 + r) / 2
      have hα_gt1 : 1 < α := by dsimp [α]; linarith
      have hα_lt_r : α < r := by dsimp [α]; linarith
      have hα_pos : 0 < α := by linarith
      have hlogα_pos : 0 < Real.log α := Real.log_pos hα_gt1
      let ε : ℝ := Real.log α / (((n - 1 : ℕ) : ℝ) * Real.log (q : ℝ))
      have hε_pos : 0 < ε := div_pos hlogα_pos (mul_pos hnm1_pos hlogq_pos)
      -- Choose temperedness bound B for this ε
      obtain ⟨B, hB0, hB⟩ := sum_rpow_sphericalFn_le v hn1 htemp hcusp heigen hg₀ hu
        hsupp hloc hsupp_inv hloc_inv hε_pos
      have hq_exp_le : (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (ε / (2 * (2 + ε)))) ≤ α := by
        rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_log hα_pos]
        apply Real.exp_le_exp.mpr
        have hfrac : ε / (2 * (2 + ε)) ≤ ε := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        calc Real.log (q : ℝ) * (((n - 1 : ℕ) : ℝ) * (ε / (2 * (2 + ε))))
            ≤ Real.log (q : ℝ) * (((n - 1 : ℕ) : ℝ) * ε) := by
              gcongr
          _ = Real.log α := by
              dsimp [ε]
              field_simp [hlogq_pos.ne', hnm1_pos.ne']
      -- Bound polynomial factor (N + (n-1)*N₀ + 1)^n by C_poly * (r / α)^N
      let ρ : ℝ := r / α
      have hρ_gt1 : 1 < ρ := (one_lt_div hα_pos).mpr hα_lt_r
      have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      let t : ℝ := Real.log ρ / (n : ℝ)
      have ht_pos : 0 < t := div_pos hlogρ_pos hn_pos
      have hpoly : ∀ N : ℕ, (((n - 1) * N₀ + N + 1 : ℕ) : ℝ) ^ n ≤
          (t⁻¹ ^ n * Real.exp (Real.log ρ * (((n - 1) * N₀ + 1 : ℕ) : ℝ))) * ρ ^ N := by
        intro N
        have hexp1 : t * (((n - 1) * N₀ + N + 1 : ℕ) : ℝ) ≤
            Real.exp (t * (((n - 1) * N₀ + N + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (t * (((n - 1) * N₀ + N + 1 : ℕ) : ℝ))]
        have hbase : (((n - 1) * N₀ + N + 1 : ℕ) : ℝ) ≤
            t⁻¹ * Real.exp (t * (((n - 1) * N₀ + N + 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr ht_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at this
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase n
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have htn : (n : ℝ) * (t * (((n - 1) * N₀ + N + 1 : ℕ) : ℝ)) =
            Real.log ρ * (((n - 1) * N₀ + 1 : ℕ) : ℝ) + (N : ℝ) * Real.log ρ := by
          dsimp [t]
          have hcast : (((n - 1) * N₀ + N + 1 : ℕ) : ℝ) =
              (((n - 1) * N₀ + 1 : ℕ) : ℝ) + (N : ℝ) := by push_cast; ring
          rw [hcast]
          field_simp [hn_pos.ne']
        have hexpN : Real.exp ((N : ℝ) * Real.log ρ) = ρ ^ N := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
        rw [htn, Real.exp_add, hexpN] at hpow
        linarith
      -- Assemble constant Cj
      have hN₀norm_pos : 0 < ‖lam N₀‖ ^ (n - 1) := pow_pos (norm_pos_iff.mpr hN₀ne) (n - 1)
      let C_base : ℝ := ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) *
        B ^ (2 + ε)⁻¹ *
        (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (((n - 1) * N₀ : ℕ) : ℝ) * ((1 + ε) / (2 + ε))) *
        (t⁻¹ ^ n * Real.exp (Real.log ρ * (((n - 1) * N₀ + 1 : ℕ) : ℝ)))
      have hC_base_nn : 0 ≤ C_base := by positivity
      refine ⟨C_base, hC_base_nn, fun N hNmod => ?_⟩
      -- Show n divides (n - 1) * N₀ + N
      have hdvd : n ∣ (n - 1) * N₀ + N := by
        have hmod : ((n - 1) * N₀ + N) % n = 0 := by
          have h1 : (n - 1) * N₀ + N + N₀ = n * N₀ + N := by
            have : (n - 1) * N₀ + N₀ = n * N₀ := by
              calc (n - 1) * N₀ + N₀ = (n - 1 + 1) * N₀ := by ring
                _ = n * N₀ := by rw [Nat.sub_add_cancel hn1]
            omega
          rw [Nat.add_mod, Nat.mul_mod, hN₀mod, hNmod]
          have hsub : (n - 1) % n * j.1 + j.1 = ((n - 1) % n + 1) * j.1 := by ring
          have hnm1_mod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hnm1_mod]
          have : (n - 1) * j.1 % n + j.1 = (n - 1) * j.1 % n + j.1 % n := by
            rw [Nat.mod_eq_of_lt j.2]
          have h2 : ((n - 1) * j.1 + j.1) % n = 0 := by
            have : (n - 1) * j.1 + j.1 = n * j.1 := by
              calc (n - 1) * j.1 + j.1 = (n - 1 + 1) * j.1 := by ring
                _ = n * j.1 := by rw [Nat.sub_add_cancel hn1]
            rw [this, Nat.mul_mod_right]
          rw [← Nat.add_mod_mod]
          simpa [Nat.mod_eq_of_lt j.2] using h2
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨m, hm_eq⟩ := hdvd
      have hm : (n - 1) * N₀ + N = n * m := hm_eq
      have hlam_bd := norm_lam_mul_le_sum_sphericalFn v hn1 hcusp heigen hg₀ hu
        hsupp hloc hsupp_inv hloc_inv hlam hm
      have hjen := sum_norm_le_rpow_card (hnfSet v hu n (n * m))
        (fun C => ‖sphericalFn v hu hn1 φ g₀ C‖) (fun _ _ => norm_nonneg _) hB0 hε_pos (hB m)
      have hcard_le_nat := hnfSet_card_le v hu n (n * m)
      have hcard_le : ((hnfSet v hu n (n * m)).card : ℝ) ≤
          ((n * m + 1 : ℕ) : ℝ) ^ n * (q : ℝ) ^ ((n - 1) * (n * m)) := by
        exact_mod_cast hcard_le_nat
      have hp_pos : 0 < (1 + ε) / (2 + ε) := div_pos (by linarith) (by linarith)
      have hp_le1 : (1 + ε) / (2 + ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcard_rpow : ((hnfSet v hu n (n * m)).card : ℝ) ^ ((1 + ε) / (2 + ε)) ≤
          ((n * m + 1 : ℕ) : ℝ) ^ n *
            (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))) := by
        calc ((hnfSet v hu n (n * m)).card : ℝ) ^ ((1 + ε) / (2 + ε))
            ≤ (((n * m + 1 : ℕ) : ℝ) ^ n * (q : ℝ) ^ ((n - 1) * (n * m))) ^ ((1 + ε) / (2 + ε)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hp_pos.le
          _ = (((n * m + 1 : ℕ) : ℝ) ^ n) ^ ((1 + ε) / (2 + ε)) *
              ((q : ℝ) ^ ((n - 1) * (n * m))) ^ ((1 + ε) / (2 + ε)) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ ((n * m + 1 : ℕ) : ℝ) ^ n *
              ((q : ℝ) ^ ((n - 1) * (n * m))) ^ ((1 + ε) / (2 + ε)) := by
              have h1 : (1 : ℝ) ≤ ((n * m + 1 : ℕ) : ℝ) ^ n := by
                exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n * m + 1))
              have h2 := Real.rpow_le_rpow_of_exponent_le h1 hp_le1
              rw [Real.rpow_one] at h2
              exact mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((n * m + 1 : ℕ) : ℝ) ^ n *
              (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))) := by
              congr 1
              rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_pos.le]
              congr 1; push_cast; ring
      have hlam_N_le : ‖lam N‖ ≤
          ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) *
            B ^ (2 + ε)⁻¹ * ((n * m + 1 : ℕ) : ℝ) ^ n *
            (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))) := by
        have hstep1 : ‖lam N₀‖ ^ (n - 1) * ‖lam N‖ ≤
            ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) *
              (B ^ (2 + ε)⁻¹ * (((n * m + 1 : ℕ) : ℝ) ^ n *
                (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))))) :=
          le_trans hlam_bd (mul_le_mul_of_nonneg_left
            (le_trans hjen (mul_le_mul_of_nonneg_left hcard_rpow (Real.rpow_nonneg hB0 _))) (by positivity))
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hN₀norm_pos,
          mul_comm ‖lam N‖]
        linarith
      -- Divide by ‖(Real.sqrt q : ℂ) ^ (N * (n - 1))‖ = q ^ ((n - 1) * N / 2)
      have hdenom_eq : ‖(Real.sqrt q : ℂ) ^ (N * (n - 1))‖ =
          (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2) := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1; push_cast; ring
      have hdenom_pos : 0 < (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2) :=
        Real.rpow_pos_of_pos hq_pos _
      rw [norm_div, hdenom_eq]
      have hq_ratio : (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))) /
          (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2) =
          (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (((n - 1) * N₀ : ℕ) : ℝ) * ((1 + ε) / (2 + ε))) *
            ((q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (ε / (2 * (2 + ε))))) ^ N := by
        rw [← Real.rpow_sub hq_pos, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos]
        congr 1
        have hnm_cast : ((n * m : ℕ) : ℝ) = (((n - 1) * N₀ : ℕ) : ℝ) + (N : ℝ) := by
          rw [← hm]; push_cast; ring
        rw [hnm_cast]
        field_simp [show (2 : ℝ) + ε ≠ 0 by linarith]
        ring
      have hq_N_le : ((q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (ε / (2 * (2 + ε))))) ^ N ≤ α ^ N :=
        pow_le_pow_left₀ (by positivity) hq_exp_le N
      have hpoly_N : ((n * m + 1 : ℕ) : ℝ) ^ n ≤
          (t⁻¹ ^ n * Real.exp (Real.log ρ * (((n - 1) * N₀ + 1 : ℕ) : ℝ))) * ρ ^ N := by
        rw [← hm]; exact hpoly N
      have hαρ : α ^ N * ρ ^ N = r ^ N := by
        rw [← mul_pow]; dsimp [ρ]; rw [mul_div_cancel₀ _ hα_pos.ne']
      calc ‖lam N‖ / (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2)
          ≤ (((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) *
              B ^ (2 + ε)⁻¹ * ((n * m + 1 : ℕ) : ℝ) ^ n *
              (q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε)))) /
              (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2) :=
            div_le_div_of_nonneg_right hlam_N_le hdenom_pos.le
        _ = ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) * B ^ (2 + ε)⁻¹ *
              ((n * m + 1 : ℕ) : ℝ) ^ n *
              ((q : ℝ) ^ ((((n - 1 : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) * ((1 + ε) / (2 + ε))) /
                (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (N : ℝ) / 2)) := by ring
        _ = ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) * B ^ (2 + ε)⁻¹ *
              (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (((n - 1) * N₀ : ℕ) : ℝ) * ((1 + ε) / (2 + ε))) *
              (((q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (ε / (2 * (2 + ε))))) ^ N *
                ((n * m + 1 : ℕ) : ℝ) ^ n) := by rw [hq_ratio]; ring
        _ ≤ ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) * B ^ (2 + ε)⁻¹ *
              (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (((n - 1) * N₀ : ℕ) : ℝ) * ((1 + ε) / (2 + ε))) *
              (α ^ N * ((t⁻¹ ^ n * Real.exp (Real.log ρ * (((n - 1) * N₀ + 1 : ℕ) : ℝ))) * ρ ^ N)) := by
            have h1 : 0 ≤ ((hnfSet v hu n N₀).card : ℝ) ^ (n - 1) / ‖lam N₀‖ ^ (n - 1) * B ^ (2 + ε)⁻¹ *
                (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (((n - 1) * N₀ : ℕ) : ℝ) * ((1 + ε) / (2 + ε))) := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul hq_N_le hpoly_N (by positivity) (by positivity)) h1
        _ = C_base * (α ^ N * ρ ^ N) := by dsimp [C_base]; ring
        _ = C_base * r ^ N := by rw [hαρ]
    · push Not at hex
      refine ⟨0, le_rfl, fun N hNmod => ?_⟩
      simp [hex N hNmod]
  choose Cj hCj_nn hCj_bd using hres_bound
  refine ⟨∑ j : Fin n, Cj j, Finset.sum_nonneg fun j _ => hCj_nn j, fun N => ?_⟩
  let j : Fin n := ⟨N % n, Nat.mod_lt N (by omega)⟩
  have hle : Cj j ≤ ∑ i : Fin n, Cj i :=
    Finset.single_le_sum (fun i _ => hCj_nn i) (Finset.mem_univ j)
  exact le_trans (hCj_bd j N rfl) (mul_le_mul_of_nonneg_right hle (by positivity))

end SatakeBound

end

end RamanujanH1

open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan RamanujanH1

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R1.H1 := by
  intro K _ _ n hn2 ω v htemp φ hcusp c heigen z hz
  have hn1 : 1 ≤ n := by omega
  obtain ⟨g₀, hg₀⟩ := hcusp.1
  obtain ⟨z_u, u, hu, hsupp, hloc, hsupp_inv, hloc_inv⟩ :=
    OMA.R_wpc_generalized_ramanujan_R1.supported_uniformizer_scalar (K := K) n v
  -- Show c 0 = 1 from coset_zero
  have hc0 : c 0 = 1 := by
    have h0 := heigen.2 0 (Nat.zero_le n) {1} (OMA.R_wpc_generalized_ramanujan_R1.coset_zero v) g₀
    simp only [Finset.sum_singleton, mul_one] at h0
    exact mul_right_cancel₀ hg₀ (h0.symm.trans (one_mul _).symm)
  obtain ⟨lam, hlam0, hlam_op, hlam_rec⟩ := exists_hnfOp_eigenvalue v hu heigen hc0
  let q := Ideal.absNorm v.asIdeal
  have hq2 : 2 ≤ q := two_le_absNorm v
  have hsq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
  have hsqC_ne : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast hsq_pos.ne'
  have hsqC_sq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  let h : ℕ → ℂ := fun N => lam N / (Real.sqrt q : ℂ) ^ (N * (n - 1))
  let a : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * c k / (Real.sqrt q : ℂ) ^ (k * (n - k))
  have hh0 : h 0 = 1 := by simp [h, hlam0]
  have ha0 : a 0 = 1 := by simp [a, hc0]
  -- Normalized Tamagawa recurrence for h
  have hh_rec : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range (min n N + 1), a k * h (N - k) = 0 := by
    intro N hN
    have h1 := hlam_rec N hN
    have hdiv : (∑ k ∈ Finset.range (min n N + 1),
        (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * c k * lam (N - k)) /
        (Real.sqrt q : ℂ) ^ (N * (n - 1)) = 0 := by
      rw [h1, zero_div]
    rw [Finset.sum_div] at hdiv
    rw [← hdiv]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ min n N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := le_trans hk_le (min_le_left n N)
    have hkN : k ≤ N := le_trans hk_le (min_le_right n N)
    have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      have hdvd : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
          rw [hsub]; exact ⟨(2 * m + 1) * m, by ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hq_pow : (q : ℂ) ^ (k * (k - 1) / 2) = (Real.sqrt q : ℂ) ^ (k * (k - 1)) := by
      rw [← hsqC_sq, ← pow_mul, heven]
    have hexp : k * (k - 1) + (N - k) * (n - 1) + k * (n - k) = N * (n - 1) := by
      have h1' : k * (k - 1) + k * (n - k) = k * (n - 1) := by
        cases k with
        | zero => simp
        | succ k' =>
          have : k' + 1 - 1 + (n - (k' + 1)) = n - 1 := by omega
          calc (k' + 1) * (k' + 1 - 1) + (k' + 1) * (n - (k' + 1))
              = (k' + 1) * (k' + 1 - 1 + (n - (k' + 1))) := by ring
            _ = (k' + 1) * (n - 1) := by rw [this]
      have h2' : k * (n - 1) + (N - k) * (n - 1) = N * (n - 1) := by
        rw [← add_mul, Nat.add_sub_of_le hkN]
      omega
    dsimp [a, h]
    rw [hq_pow, ← hexp, pow_add, pow_add]
    have hp1 : (Real.sqrt q : ℂ) ^ (k * (k - 1)) ≠ 0 := pow_ne_zero _ hsqC_ne
    have hp2 : (Real.sqrt q : ℂ) ^ ((N - k) * (n - 1)) ≠ 0 := pow_ne_zero _ hsqC_ne
    have hp3 : (Real.sqrt q : ℂ) ^ (k * (n - k)) ≠ 0 := pow_ne_zero _ hsqC_ne
    field_simp [hp1, hp2, hp3]
  -- Proof by contradiction: if ‖z‖ > 1, multiplying the Satake polynomial by ∑ h_N z^{-N} gives 0 = 1
  by_contra hgt
  have hz_gt1 : 1 < ‖z‖ := not_le.mp hgt
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_gt1; linarith
  let r : ℝ := (1 + ‖z‖) / 2
  have hr_gt1 : 1 < r := by dsimp [r]; linarith
  have hr_lt_z : r < ‖z‖ := by dsimp [r]; linarith
  obtain ⟨C, hC0, hC_bd⟩ := exists_h_growth_bound v hn2 htemp hcusp heigen hg₀ hu
    hsupp hloc hsupp_inv hloc_inv hlam_op hr_gt1
  have hsumm_h : Summable (fun N : ℕ => h N * z⁻¹ ^ N) := by
    have hgeom : Summable (fun N : ℕ => C * (r / ‖z‖) ^ N) :=
      (summable_geometric_of_lt_one (div_nonneg (by linarith) (norm_nonneg z))
        ((div_lt_one (by linarith)).mpr hr_lt_z)).mul_left C
    refine Summable.of_norm_bounded hgeom fun N => ?_
    rw [norm_mul, norm_pow, norm_inv, div_pow, ← mul_div_assoc]
    have hdiv : ‖h N‖ * ‖z‖⁻¹ ^ N = ‖h N‖ / ‖z‖ ^ N := by rw [inv_pow, div_eq_mul_inv]
    rw [hdiv]
    exact div_le_div_of_nonneg_right (hC_bd N) (pow_nonneg (norm_nonneg z) N)
  -- Express 0 = z⁻¹ ^ n * satakePolynomialEval n q c z = ∑ k ∈ range (n+1), a k * z⁻¹ ^ k
  have hpoly0 : ∑ k ∈ Finset.range (n + 1), a k * z⁻¹ ^ k = 0 := by
    have h1 : z⁻¹ ^ n * satakePolynomialEval n q c z = 0 := by rw [hz, mul_zero]
    rw [← h1, satakePolynomialEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [a]
    have hpow : z⁻¹ ^ n * z ^ (n - k) = z⁻¹ ^ k := by
      have hsplit : z⁻¹ ^ n = z⁻¹ ^ k * z⁻¹ ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [hsplit, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz_ne, one_pow, mul_one]
    calc a k * z⁻¹ ^ k = a k * (z⁻¹ ^ n * z ^ (n - k)) := by rw [hpow]
      _ = z⁻¹ ^ n * (a k * z ^ (n - k)) := by ring
  -- Multiply by S = ∑' m, h m * z⁻¹ ^ m and interchange finite and infinite sums
  let f : ℕ → ℕ → ℂ := fun k N => if k ≤ N then a k * h (N - k) * z⁻¹ ^ N else 0
  have hsumm_f : ∀ k : ℕ, Summable (f k) := by
    intro k
    have hshift : Summable (fun m : ℕ => f k (m + k)) := by
      have heq : (fun m : ℕ => f k (m + k)) = fun m => (a k * z⁻¹ ^ k) * (h m * z⁻¹ ^ m) := by
        ext m
        dsimp [f]
        rw [if_pos (Nat.le_add_left k m), Nat.add_sub_cancel, pow_add]
        ring
      rw [heq]
      exact hsumm_h.mul_left (a k * z⁻¹ ^ k)
    exact (summable_nat_add_iff k).mp hshift
  have htsum_f : ∀ k : ℕ, (∑' N : ℕ, f k N) = (a k * z⁻¹ ^ k) * ∑' m : ℕ, h m * z⁻¹ ^ m := by
    intro k
    have hsplit := (hsumm_f k).sum_add_tsum_nat_add k
    have hhead : ∑ N ∈ Finset.range k, f k N = 0 :=
      Finset.sum_eq_zero fun N hN => by
        dsimp [f]; rw [if_neg (not_le.mpr (Finset.mem_range.mp hN))]
    rw [hhead, zero_add] at hsplit
    rw [← hsplit]
    have heq : (fun m : ℕ => f k (m + k)) = fun m => (a k * z⁻¹ ^ k) * (h m * z⁻¹ ^ m) := by
      ext m
      dsimp [f]
      rw [if_pos (Nat.le_add_left k m), Nat.add_sub_cancel, pow_add]
      ring
    rw [heq, hsumm_h.tsum_mul_left]
  have hzero_eq_one : (0 : ℂ) = 1 := by
    calc (0 : ℂ) = (∑ k ∈ Finset.range (n + 1), a k * z⁻¹ ^ k) * ∑' m : ℕ, h m * z⁻¹ ^ m := by
          rw [hpoly0, zero_mul]
      _ = ∑ k ∈ Finset.range (n + 1), (a k * z⁻¹ ^ k) * ∑' m : ℕ, h m * z⁻¹ ^ m :=
          Finset.sum_mul _ _ _
      _ = ∑ k ∈ Finset.range (n + 1), ∑' N : ℕ, f k N :=
          Finset.sum_congr rfl fun k _ => (htsum_f k).symm
      _ = ∑' N : ℕ, ∑ k ∈ Finset.range (n + 1), f k N :=
          (Summable.tsum_finsetSum fun k _ => hsumm_f k).symm
      _ = ∑' N : ℕ, (if N = 0 then (1 : ℂ) else 0) := by
          refine tsum_congr fun N => ?_
          cases N with
          | zero =>
            rw [if_pos rfl, Finset.sum_eq_single 0]
            · simp [f, ha0, hh0]
            · intro k _ hk0
              dsimp [f]; rw [if_neg (by omega)]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
          | succ N =>
            rw [if_neg (Nat.succ_ne_zero N)]
            have hsub : Finset.range (min n (N + 1) + 1) ⊆ Finset.range (n + 1) :=
              Finset.range_mono (Nat.succ_le_succ (min_le_left n (N + 1)))
            rw [← Finset.sum_subset hsub]
            · have hterm : ∀ k ∈ Finset.range (min n (N + 1) + 1),
                  f k (N + 1) = (a k * h (N + 1 - k)) * z⁻¹ ^ (N + 1) := fun k hk => by
                have hk_le : k ≤ N + 1 :=
                  le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (min_le_right n (N + 1))
                dsimp [f]; rw [if_pos hk_le]
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hh_rec (N + 1) (Nat.succ_pos N),
                zero_mul]
            · intro k hk hk_not
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hk_gt : N + 1 < k := by
                rw [Finset.mem_range] at hk_not; omega
              dsimp [f]; rw [if_neg (by omega)]
      _ = 1 := tsum_ite_eq 0 (fun _ => (1 : ℂ))
  exact zero_ne_one hzero_eq_one

