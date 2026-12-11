import OMAStatements.S_mo_151756
import Mathlib

-- Problem: mo-151756
-- Upstream: https://mathoverflow.net/questions/151756
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_151756

open OMA.S_mo_151756

private theorem floor_optimal (x : ℝ) (n : ℤ) :
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 ∧
    ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 < (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2) ∧
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  let a := x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)
  let b := x - (1 / 2 : ℝ) - (n : ℝ)
  change a ^ 2 ≤ b ^ 2 ∧ ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ → a ^ 2 < b ^ 2) ∧
    a ^ 2 ≤ 1 / 4
  have hb : (0 : ℝ) ≤ (1 / 2 - a) * (1 / 2 + a) :=
    mul_nonneg (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  refine ⟨?_, ?_, by nlinarith only [hb]⟩
  · rcases lt_trichotomy n ⌊x⌋ with h | rfl | h
    · have hgap : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
      have hprod : 0 ≤ (b - a) * (b + a) :=
        mul_nonneg (by dsimp [a, b]; linarith) (by dsimp [a, b]; linarith)
      nlinarith only [hprod]
    · exact le_rfl
    · have hgap : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
      have hprod : 0 ≤ (a - b) * (-b - a) :=
        mul_nonneg (by dsimp [a, b]; linarith) (by dsimp [a, b]; linarith)
      nlinarith only [hprod]
  · intro hx hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hgap : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
      have hprod : 0 < (b - a) * (b + a) :=
        mul_pos (by dsimp [a, b]; linarith) (by dsimp [a, b]; linarith)
      nlinarith only [hprod]
    · have hgap : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
      have hprod : 0 < (a - b) * (-b - a) :=
        mul_pos (by dsimp [a, b]; linarith) (by dsimp [a, b]; linarith)
      nlinarith only [hprod]

private theorem base_le {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (i : ℕ) :
    2 ≤ lam i :=
  h.2.1.trans (h.1.monotone (Nat.zero_le i))

private theorem factor_le {lam : ℕ → ℝ} (h : IsBeurlingSystem lam)
    {e : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ e.support) :
    lam i ^ e i ≤ beurlingVal lam e := by
  classical
  calc
    lam i ^ e i = ∏ j ∈ ({i} : Finset ℕ), lam j ^ e j := by simp
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hi)
      (fun j _ => pow_nonneg (by linarith [base_le h j]) _)
      (fun j _ _ => one_le_pow₀ (by linarith [base_le h j]))

private theorem base_le_val {lam : ℕ → ℝ} (h : IsBeurlingSystem lam)
    {e : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ e.support) :
    lam i ≤ beurlingVal lam e := by
  have hpos : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  calc
    lam i = lam i ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ lam i ^ e i := pow_le_pow_right₀ (by linarith [base_le h i]) hpos
    _ ≤ _ := factor_le h hi

private theorem finite_count {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (x : ℝ) :
    {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.Finite := by
  classical
  obtain ⟨N, hN⟩ := h.2.2 x
  let f : ℕ → ℕ := fun i => if i < N then ⌊x⌋₊ else 0
  have hf : (Function.support f).Finite := by
    refine (Set.finite_Iio N).subset ?_
    intro i hi
    by_contra hn
    exact hi (if_neg hn)
  let bound := Finsupp.ofSupportFinite f hf
  refine (Set.finite_Icc (0 : ℕ →₀ ℕ) bound).subset ?_
  intro e he
  refine ⟨bot_le, ?_⟩
  intro i
  change e i ≤ f i
  by_cases hi : i ∈ e.support
  · have hiN : i < N := by
      by_contra hn
      have := h.1.monotone (show N ≤ i by omega)
      have := (base_le_val h hi).trans he
      linarith
    have hexp : (e i : ℝ) ≤ x := calc
      (e i : ℝ) ≤ (2 : ℝ) ^ e i := by exact_mod_cast (e i).lt_two_pow_self.le
      _ ≤ lam i ^ e i := pow_le_pow_left₀ (by norm_num) (base_le h i) _
      _ ≤ x := (factor_le h hi).trans he
    simpa [f, hiN] using Nat.le_floor hexp
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem nth_inj : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private theorem prime_system : IsBeurlingSystem primeSeq := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    unfold primeSeq
    exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
  · norm_num [primeSeq, Nat.nth_prime_zero_eq_two]
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hnat : n ≤ Nat.nth Nat.Prime n :=
      Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    exact ⟨n, hn.trans_le (by unfold primeSeq; exact_mod_cast hnat)⟩

private noncomputable def primeExponents :
    (ℕ →₀ ℕ) ≃ {f : ℕ →₀ ℕ // ∀ p ∈ f.support, Nat.Prime p} :=
  Equiv.ofBijective
    (fun e => ⟨e.mapDomain (Nat.nth Nat.Prime), fun p hp => by
      classical
      rw [Finsupp.mapDomain_support_of_injective nth_inj] at hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩)
    ⟨fun _ _ h => Finsupp.mapDomain_injective nth_inj (congrArg Subtype.val h),
     fun ⟨f, hf⟩ => by
      have hm : f ∈ Set.range (Finsupp.mapDomain (Nat.nth Nat.Prime)) := by
        apply (Finsupp.mem_range_mapDomain_iff _ nth_inj f).2
        intro p hp
        by_contra hne
        have hprime := hf p (Finsupp.mem_support_iff.mpr hne)
        exact hp ⟨Nat.count Nat.Prime p, Nat.nth_count hprime⟩
      obtain ⟨e, he⟩ := hm
      exact ⟨e, Subtype.ext he⟩⟩

private noncomputable def primeValue : (ℕ →₀ ℕ) ≃ ℕ+ :=
  primeExponents.trans Nat.factorizationEquiv.symm

private theorem prime_val_eq (e : ℕ →₀ ℕ) :
    beurlingVal primeSeq e = ((primeValue e : ℕ) : ℝ) := by
  change e.prod (fun k m => (Nat.nth Nat.Prime k : ℝ) ^ m) =
    ((e.mapDomain (Nat.nth Nat.Prime)).prod (fun p m => p ^ m) : ℕ)
  rw [Finsupp.prod_mapDomain_index_inj nth_inj]
  simp [Finsupp.prod]

private theorem prime_count (x : ℝ) (hx : 1 ≤ x) :
    beurlingCount primeSeq x = ⌊x⌋₊ := by
  let v : (ℕ →₀ ℕ) → ℕ := fun e => primeValue e
  have hv : Function.Injective v := fun _ _ h => primeValue.injective (Subtype.ext h)
  let S := {e : ℕ →₀ ℕ | beurlingVal primeSeq e ≤ x}
  have himg : v '' S = Set.Icc 1 ⌊x⌋₊ := by
    ext n
    constructor
    · rintro ⟨e, he, rfl⟩
      change beurlingVal primeSeq e ≤ x at he
      rw [prime_val_eq] at he
      exact ⟨(primeValue e).2, Nat.le_floor he⟩
    · intro hn
      obtain ⟨e, he⟩ := primeValue.surjective ⟨n, hn.1⟩
      have hvn : v e = n := congrArg Subtype.val he
      refine ⟨e, ?_, hvn⟩
      change beurlingVal primeSeq e ≤ x
      rw [prime_val_eq]
      exact (Nat.le_floor_iff (by linarith)).mp (hvn.trans_le hn.2)
  change S.ncard = _
  rw [← Set.ncard_image_of_injective S hv, himg, Set.ncard_Icc_nat]
  omega

private theorem count_lt_of_first_difference {a b : ℕ → ℝ}
    (ha : IsBeurlingSystem a) (hb : IsBeurlingSystem b)
    {k : ℕ} (hprev : ∀ i < k, a i = b i) {x : ℝ} (hax : a k ≤ x) (hbx : x < b k) :
    beurlingCount b x < beurlingCount a x := by
  apply Set.ncard_lt_ncard _ (finite_count ha x)
  have hsub : {e : ℕ →₀ ℕ | beurlingVal b e ≤ x} ⊆ {e : ℕ →₀ ℕ | beurlingVal a e ≤ x} := by
    intro e he
    change beurlingVal b e ≤ x at he
    change beurlingVal a e ≤ x
    have hval : beurlingVal a e = beurlingVal b e := by
      unfold beurlingVal Finsupp.prod
      apply Finset.prod_congr rfl
      intro i hi
      have hik : i < k := by
        by_contra hn
        exact (hbx.trans_le (hb.1.monotone (le_of_not_gt hn))).not_ge
          ((base_le_val hb hi).trans he)
      simp only [hprev i hik]
    exact hval.trans_le he
  refine (Set.ssubset_iff_of_subset hsub).2 ⟨Finsupp.single k 1, ?_, ?_⟩
  · simpa [beurlingVal, Finsupp.prod_single_index] using hax
  · simpa [beurlingVal, Finsupp.prod_single_index] using hbx.not_ge

private theorem count_difference {a b : ℕ → ℝ}
    (ha : IsBeurlingSystem a) (hb : IsBeurlingSystem b) (hne : a ≠ b) :
    ∃ l r : ℝ, 2 ≤ l ∧ l < r ∧ ∀ x ∈ Set.Ico l r, beurlingCount a x ≠ beurlingCount b x := by
  classical
  have hex : ∃ k, a k ≠ b k := by
    by_contra h
    exact hne (funext fun k => not_ne_iff.mp (fun hk => h ⟨k, hk⟩))
  let k := Nat.find hex
  have hk : a k ≠ b k := Nat.find_spec hex
  have hprev : ∀ i < k, a i = b i := fun i hi => not_ne_iff.mp (Nat.find_min hex hi)
  rcases lt_or_gt_of_ne hk with hab | hba
  · exact ⟨a k, b k, base_le ha k, hab, fun x hx =>
      (count_lt_of_first_difference ha hb hprev hx.1 hx.2).ne.symm⟩
  · exact ⟨b k, a k, base_le hb k, hba, fun x hx =>
      (count_lt_of_first_difference hb ha (fun i hi => (hprev i hi).symm) hx.1 hx.2).ne⟩

private theorem count_unique {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) :
    (∀ x : ℝ, 1 ≤ x → beurlingCount lam x = ⌊x⌋₊) ↔ lam = primeSeq := by
  constructor
  · intro hc
    by_contra hne
    obtain ⟨l, r, hl, hr, hdiff⟩ := count_difference h prime_system hne
    have hl' : 1 ≤ l := by linarith
    exact hdiff l ⟨le_rfl, hr⟩ ((hc l hl').trans (prime_count l hl').symm)
  · rintro rfl
    exact prime_count

open MeasureTheory

private theorem measurable_count {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) :
    Measurable (beurlingCount lam) := by
  apply Monotone.measurable
  intro x y hxy
  exact Set.ncard_le_ncard (fun _ he => le_trans he hxy) (finite_count h y)

private noncomputable def density (lam : ℕ → ℝ) (σ x : ℝ) : ENNReal :=
  ENNReal.ofReal ((beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1))

private theorem measurable_density {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) (σ : ℝ) :
    Measurable (density lam σ) := by
  have hc : Measurable (fun x => (beurlingCount lam x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_count h)
  have hf : Measurable (beurlingFrac lam) := (measurable_id.sub measurable_const).sub hc
  unfold density
  fun_prop

private theorem prime_frac {x : ℝ} (hx : 1 ≤ x) :
    beurlingFrac primeSeq x = x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ) := by
  rw [beurlingFrac, prime_count x hx, natCast_floor_eq_intCast_floor (by linarith)]

private theorem density_le (lam : ℕ → ℝ) (σ : ℝ) {x : ℝ} (hx : 1 < x) :
    density primeSeq σ x ≤ density lam σ x := by
  have h := (floor_optimal x (beurlingCount lam x : ℤ)).1
  unfold density
  rw [prime_frac hx.le]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
  simpa [beurlingFrac] using h

private theorem density_lt {lam : ℕ → ℝ} (σ : ℝ) {x : ℝ} (hx : 1 < x)
    (hx' : (⌊x⌋ : ℝ) < x) (hc : beurlingCount lam x ≠ beurlingCount primeSeq x) :
    density primeSeq σ x < density lam σ x := by
  have hne : (beurlingCount lam x : ℤ) ≠ ⌊x⌋ := by
    rw [prime_count x hx.le] at hc
    rw [← Int.natCast_floor_eq_floor (show 0 ≤ x by linarith)]
    exact_mod_cast hc
  have h := (floor_optimal x (beurlingCount lam x : ℤ)).2.1 hx' hne
  have hden : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : (beurlingFrac primeSeq x) ^ 2 / x ^ (2 * σ + 1) <
      (beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1) := by
    rw [prime_frac hx.le]
    apply div_lt_div_of_pos_right _ hden
    simpa [beurlingFrac] using h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (sq_nonneg _) hden.le)).2 hlt

private theorem j2_finite (σ : ℝ) (hσ : 0 < σ) :
    j2Criterion primeSeq σ < ⊤ := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(2 * σ + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] (fun x : ℝ => x ^ (-(2 * σ + 1))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      Real.rpow_nonneg (show 0 ≤ x from zero_le_one.trans (le_of_lt (Set.mem_Ioi.mp hx))) _
  refine (lintegral_mono_ae ?_).trans_lt ((hasFiniteIntegral_iff_ofReal hn).mp hint.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 1 < x := hx
  have hpos : 0 < x := by linarith
  have hden : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos hpos _
  have hsq : (beurlingFrac primeSeq x) ^ 2 ≤ 1 := by
    rw [prime_frac hx'.le]
    exact (floor_optimal x 0).2.2.trans (by norm_num)
  rw [Real.rpow_neg hpos.le, ← one_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsq hden.le)

private theorem j2_positive (σ : ℝ) : 0 < j2Criterion primeSeq σ := by
  change 0 < ∫⁻ x in Set.Ioi (1 : ℝ), density primeSeq σ x
  apply (setLIntegral_pos_iff (measurable_density prime_system σ)).2
  refine (Measure.measure_Ioo_pos volume |>.2 (show (1 : ℝ) < 5 / 4 by norm_num)).trans_le ?_
  apply measure_mono
  intro x hx
  have hlo : 1 < x := hx.1
  have hhi : x < 5 / 4 := hx.2
  have hfloor : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff' (by decide : (1 : ℕ) ≠ 0)).2
    ⟨by simpa using hlo.le, by norm_num; linarith⟩
  have hfrac : beurlingFrac primeSeq x ≠ 0 := by
    rw [beurlingFrac, prime_count x hlo.le, hfloor]
    norm_num
    linarith
  refine ⟨?_, hlo⟩
  apply ne_of_gt
  exact ENNReal.ofReal_pos.mpr
    (div_pos (sq_pos_of_ne_zero hfrac) (Real.rpow_pos_of_pos (by linarith) _))

private theorem j2_mono (lam : ℕ → ℝ) (σ : ℝ) :
    j2Criterion primeSeq σ ≤ j2Criterion lam σ :=
  lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => density_le lam σ hx)

private theorem j2_unique {lam : ℕ → ℝ} (h : IsBeurlingSystem lam) {σ : ℝ} (hσ : 0 < σ) :
    j2Criterion lam σ = j2Criterion primeSeq σ ↔ lam = primeSeq := by
  constructor
  · intro heq
    by_contra hne
    obtain ⟨l, r, hl, hr, hdiff⟩ := count_difference h prime_system hne
    let μ := volume.restrict (Set.Ioi (1 : ℝ))
    have hdom : Set.Ioo l r ⊆ Set.Ioi 1 := fun x hx => by
      have : l < x := hx.1
      show 1 < x
      linarith
    have hvol : μ (Set.Ioo l r) ≠ 0 := by
      dsimp [μ]
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hdom]
      exact ((Measure.measure_Ioo_pos volume).2 hr).ne'
    have hnonint : ∀ᵐ x ∂μ, (⌊x⌋ : ℝ) < x := by
      rw [ae_iff]
      refine measure_mono_null (t := Set.range (fun n : ℤ => (n : ℝ))) ?_
        ((Set.countable_range _).measure_zero μ)
      intro x hx
      exact ⟨⌊x⌋, (Int.floor_le x).antisymm (le_of_not_gt hx)⟩
    have hlt : j2Criterion primeSeq σ < j2Criterion lam σ := by
      change (∫⁻ x, density primeSeq σ x ∂μ) < ∫⁻ x, density lam σ x ∂μ
      refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
        (measurable_density h σ).aemeasurable (j2_finite σ hσ).ne
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => density_le lam σ hx) hvol ?_
      filter_upwards [hnonint] with x hx' hx
      exact density_lt σ (hdom hx) hx' (hdiff x ⟨hx.1.le, hx.2⟩)
    exact hlt.ne heq.symm
  · rintro rfl
    rfl

end OMA.Aux_mo_151756

theorem OMA.solution : type_of% @OMA.S_mo_151756.main := by
  open OMA.Aux_mo_151756 in
  exact ⟨fun x _ n => floor_optimal x n,
    ⟨prime_system, fun _ h => finite_count h, prime_count, fun _ h => count_unique h⟩,
    fun σ hσ => ⟨j2_positive σ, j2_finite σ hσ, fun lam _ => j2_mono lam σ,
      fun _ h => j2_unique h hσ⟩⟩
