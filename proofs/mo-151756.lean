import OMAStatements.S_mo_151756

/-
Crux. For every lam : ℕ → ℝ, if IsBeurlingSystem lam and
for every x : ℝ with 1 ≤ x, beurlingCount lam x = Nat.floor x,
then lam = primeSeq.
-/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Set MeasureTheory
open OMA.S_mo_151756

private theorem generator_lower {lam : ℕ → ℝ} (hl : IsBeurlingSystem lam) (i : ℕ) :
    2 ≤ lam i :=
  hl.2.1.trans (hl.1.monotone (Nat.zero_le i))

private theorem coordinate_pow_le {lam : ℕ → ℝ} (hl : IsBeurlingSystem lam)
    {e : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ e.support) :
    lam i ^ e i ≤ beurlingVal lam e := by
  unfold beurlingVal Finsupp.prod
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun j => lam j ^ e j) (Finset.singleton_subset_iff.mpr hi)
    (fun j _ => pow_nonneg (by linarith [generator_lower hl j]) _)
    (fun j _ _ => one_le_pow₀ (by linarith [generator_lower hl j]))
  simpa using h

private theorem generator_le_value {lam : ℕ → ℝ} (hl : IsBeurlingSystem lam)
    {e : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ e.support) :
    lam i ≤ beurlingVal lam e := by
  refine le_trans ?_ (coordinate_pow_le hl hi)
  have hp : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  simpa using (pow_le_pow_right₀ (by linarith [generator_lower hl i] : 1 ≤ lam i) hp)

private theorem sublevel_finite {lam : ℕ → ℝ} (hl : IsBeurlingSystem lam) (x : ℝ) :
    {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := hl.2.2 x
  have hsupport (e : ℕ →₀ ℕ) (he : beurlingVal lam e ≤ x) {i : ℕ}
      (hi : i ∈ e.support) : i < N := by
    by_contra! h
    exact (not_lt_of_ge ((hl.1.monotone h).trans ((generator_le_value hl hi).trans he))) hN
  have hcoeff (e : ℕ →₀ ℕ) (he : beurlingVal lam e ≤ x) (i : ℕ) :
      e i < Nat.floor x + 1 := by
    by_cases hi : i ∈ e.support
    · have hnat : (e i : ℝ) ≤ (2 : ℝ) ^ e i := by
        exact_mod_cast (Nat.lt_two_pow_self (n := e i)).le
      have hpow : (2 : ℝ) ^ e i ≤ lam i ^ e i :=
        pow_le_pow_left₀ (by norm_num) (generator_lower hl i) _
      exact Nat.lt_succ_of_le (Nat.le_floor (hnat.trans (hpow.trans ((coordinate_pow_le hl hi).trans he))))
    · simp [Finsupp.notMem_support_iff.mp hi]
  let encode (e : {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}) (i : Fin N) :
      Fin (Nat.floor x + 1) := ⟨e.val i, hcoeff e.val e.property i⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective encode ?_)
  intro a b hab
  apply Subtype.ext
  ext i
  by_cases hi : i < N
  · exact congrArg Fin.val (congrFun hab (⟨i, hi⟩ : Fin N))
  · have ha : i ∉ a.val.support := fun h => hi (hsupport a.val a.property h)
    have hb : i ∉ b.val.support := fun h => hi (hsupport b.val b.property h)
    simp [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp hb]

private theorem val_single (lam : ℕ → ℝ) (i : ℕ) :
    beurlingVal lam (Finsupp.single i 1) = lam i := by
  simp [beurlingVal, Finsupp.prod_single_index]

private theorem count_lt_at_mismatch {a b : ℕ → ℝ} (ha : IsBeurlingSystem a)
    (hb : IsBeurlingSystem b) {k : ℕ} (hprev : ∀ i < k, a i = b i)
    {x : ℝ} (hax : a k ≤ x) (hxb : x < b k) :
    beurlingCount b x < beurlingCount a x := by
  unfold beurlingCount
  apply Set.ncard_lt_ncard _ (sublevel_finite ha _)
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro e he
    change beurlingVal b e ≤ x at he
    change beurlingVal a e ≤ x
    have heq : beurlingVal a e = beurlingVal b e := by
      apply Finsupp.prod_congr
      intro i hi
      have hik : i < k := by
        by_contra! h
        exact (not_lt_of_ge ((hb.1.monotone h).trans ((generator_le_value hb hi).trans he))) hxb
      rw [hprev i hik]
    rwa [heq]
  · intro heq
    have hm : Finsupp.single k 1 ∈ {e : ℕ →₀ ℕ | beurlingVal a e ≤ x} := by
      simpa [val_single] using hax
    rw [← heq] at hm
    exact hxb.not_ge (by simpa [val_single] using hm)

private theorem eq_of_counts {a b : ℕ → ℝ} (ha : IsBeurlingSystem a)
    (hb : IsBeurlingSystem b) (hcount : ∀ u v : ℝ, 1 ≤ u → u < v →
      ∃ x ∈ Ioo u v, beurlingCount a x = beurlingCount b x) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_trichotomy (a k) (b k) with h | h | h
    · obtain ⟨x, hx, heq⟩ := hcount (a k) (b k) (by linarith [generator_lower ha k]) h
      exact False.elim ((count_lt_at_mismatch ha hb ih hx.1.le hx.2).ne heq.symm)
    · exact h
    · obtain ⟨x, hx, heq⟩ := hcount (b k) (a k) (by linarith [generator_lower hb k]) h
      exact False.elim
        ((count_lt_at_mismatch hb ha (fun i hi => (ih i hi).symm) hx.1.le hx.2).ne heq)

private theorem nth_prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem nth_prime_prime (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem prime_system : IsBeurlingSystem primeSeq := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold primeSeq
    exact_mod_cast nth_prime_mono hij
  · norm_num [primeSeq, Nat.nth_prime_zero_eq_two]
  · intro B
    obtain ⟨i, hi⟩ := exists_nat_gt B
    refine ⟨i, hi.trans_le ?_⟩
    have h := nth_prime_mono.add_le_nat i 0
    simp only [Nat.add_zero] at h
    unfold primeSeq
    exact_mod_cast ((Nat.le_add_right i (Nat.nth Nat.Prime 0)).trans h)

private noncomputable def primeProduct (e : ℕ →₀ ℕ) : ℕ :=
  e.prod fun i m => Nat.nth Nat.Prime i ^ m

private theorem prime_val (e : ℕ →₀ ℕ) :
    beurlingVal primeSeq e = (primeProduct e : ℝ) := by
  simp [beurlingVal, primeSeq, primeProduct, Nat.cast_finsuppProd]

private theorem primeProduct_ne_zero (e : ℕ →₀ ℕ) : primeProduct e ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (nth_prime_prime i).ne_zero

private theorem primeProduct_injective : Function.Injective primeProduct := by
  have hf (e : ℕ →₀ ℕ) :
      (primeProduct e).factorization = Finsupp.mapDomain (Nat.nth Nat.Prime) e := by
    unfold primeProduct
    rw [← Finsupp.prod_mapDomain_index_inj nth_prime_mono.injective]
    apply Nat.prod_pow_factorization_eq_self
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact nth_prime_prime i
  intro a b hab
  apply Finsupp.mapDomain_injective nth_prime_mono.injective
  rw [← hf a, ← hf b, hab]

private theorem primeProduct_surjective_pos {n : ℕ} (hn : n ≠ 0) :
    ∃ e, primeProduct e = n := by
  have hs : ↑n.factorization.support ⊆ Set.range (Nat.nth Nat.Prime) := by
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  let e := Finsupp.comapDomain (Nat.nth Nat.Prime) n.factorization
    nth_prime_mono.injective.injOn
  refine ⟨e, ?_⟩
  unfold primeProduct
  rw [← Finsupp.prod_mapDomain_index_inj nth_prime_mono.injective]
  have he : Finsupp.mapDomain (Nat.nth Nat.Prime) e = n.factorization :=
    Finsupp.mapDomain_comapDomain _ nth_prime_mono.injective _ hs
  rw [he, Nat.prod_factorization_pow_eq_self hn]

private theorem prime_count (x : ℝ) (hx : 1 ≤ x) :
    beurlingCount primeSeq x = Nat.floor x := by
  unfold beurlingCount
  calc
    _ = (↑(Finset.Ioc 0 (Nat.floor x)) : Set ℕ).ncard := by
      refine Set.ncard_congr (fun e _ => primeProduct e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_Ioc]
        change beurlingVal primeSeq e ≤ x at he
        rw [prime_val] at he
        exact ⟨Nat.pos_of_ne_zero (primeProduct_ne_zero e), Nat.le_floor he⟩
      · intro a b _ _ hab
        exact primeProduct_injective hab
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hn
        obtain ⟨e, he⟩ := primeProduct_surjective_pos (Nat.ne_of_gt hn.1)
        refine ⟨e, ?_, he⟩
        change beurlingVal primeSeq e ≤ x
        rw [prime_val, he]
        exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
    _ = Nat.floor x := by rw [Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]

private theorem floor_squares (x : ℝ) (n : ℤ) :
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 ∧
    ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 < (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2) ∧
    (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  set a := x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)
  let d : ℝ := (n : ℝ) - (⌊x⌋ : ℝ)
  have hr : x - 1 / 2 - (n : ℝ) = a - d := by dsimp [a, d]; ring
  rw [hr]
  have hleft : -(1 / 2 : ℝ) ≤ a := by linarith [Int.floor_le x]
  have hright : a < 1 / 2 := by linarith [Int.lt_floor_add_one x]
  have hbound : a ^ 2 ≤ 1 / 4 := by
    have h := mul_nonneg (show 0 ≤ a + 1 / 2 by linarith)
      (show 0 ≤ 1 / 2 - a by linarith)
    nlinarith only [h]
  refine ⟨?_, ?_, hbound⟩
  · rcases lt_trichotomy n ⌊x⌋ with hn | rfl | hn
    · have hd : d ≤ -1 := by
        have hh : ((n + 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
        push_cast at hh
        dsimp [d]
        linarith
      have hm := mul_nonneg (show 0 ≤ -d by linarith) (show 0 ≤ 2 * a - d by linarith)
      nlinarith only [hm]
    · simp [d]
    · have hd : 1 ≤ d := by
        have hh : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
        push_cast at hh
        dsimp [d]
        linarith
      have hm := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ d - 2 * a by linarith)
      nlinarith only [hm]
  · intro hx hn
    have hleft' : -(1 / 2 : ℝ) < a := by dsimp [a]; linarith
    rcases lt_or_gt_of_ne hn with h | h
    · have hd : d ≤ -1 := by
        have hh : ((n + 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
        push_cast at hh
        dsimp [d]
        linarith
      have hm := mul_pos (show 0 < -d by linarith) (show 0 < 2 * a - d by linarith)
      nlinarith only [hm]
    · have hd : 1 ≤ d := by
        have hh : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
        push_cast at hh
        dsimp [d]
        linarith
      have hm := mul_pos (show 0 < d by linarith) (show 0 < d - 2 * a by linarith)
      nlinarith only [hm]

private noncomputable def integrand (lam : ℕ → ℝ) (σ x : ℝ) : ENNReal :=
  ENNReal.ofReal ((beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1))

private theorem integrand_measurable {lam : ℕ → ℝ} (hl : IsBeurlingSystem lam) (σ : ℝ) :
    Measurable (integrand lam σ) := by
  have hc : Monotone (beurlingCount lam) := by
    intro x y hxy
    exact Set.ncard_le_ncard (fun e he => (show beurlingVal lam e ≤ x from he).trans hxy)
      (sublevel_finite hl y)
  have hcast : Measurable (fun x : ℝ => (beurlingCount lam x : ℝ)) :=
    (Nat.mono_cast.comp hc).measurable
  have hf : Measurable (beurlingFrac lam) := (measurable_id.sub measurable_const).sub hcast
  exact ((hf.pow_const (2 : ℕ)).div (measurable_id.pow_const (2 * σ + 1))).ennreal_ofReal

private theorem prime_frac_eq {x : ℝ} (hx : 1 ≤ x) :
    beurlingFrac primeSeq x = x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ) := by
  rw [beurlingFrac, prime_count x hx, ← Int.natCast_floor_eq_floor (zero_le_one.trans hx)]
  push_cast
  rfl

private theorem integrand_compare (lam : ℕ → ℝ) (σ : ℝ) {x : ℝ} (hx : 1 < x) :
    integrand primeSeq σ x ≤ integrand lam σ x ∧
    ((⌊x⌋ : ℝ) < x → beurlingCount lam x ≠ beurlingCount primeSeq x →
      integrand primeSeq σ x < integrand lam σ x) := by
  have hp : 0 < x ^ (2 * σ + 1) := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hs := floor_squares x (beurlingCount lam x : ℤ)
  push_cast at hs
  unfold integrand
  rw [prime_frac_eq hx.le]
  unfold beurlingFrac
  refine ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs.1 hp.le), ?_⟩
  intro hfloor hn
  have hne : (beurlingCount lam x : ℤ) ≠ ⌊x⌋ := by
    rw [← Int.natCast_floor_eq_floor (zero_le_one.trans hx.le)]
    exact_mod_cast (prime_count x hx.le ▸ hn)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (sq_nonneg _) hp.le)).mpr
  exact div_lt_div_of_pos_right (hs.2.1 hfloor hne) hp

private theorem exists_in_Ioo_of_ae {P : ℝ → Prop} {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hP : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), P x) :
    ∃ x ∈ Ioo a b, P x := by
  have hs : Ioo a b ⊆ Ioi (1 : ℝ) := fun _ hx => ha.trans_lt hx.1
  refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_
    (hP.filter_mono (ae_mono Measure.restrict_le_self))
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)

private theorem prime_j_pos (σ : ℝ) : 0 < j2Criterion primeSeq σ := by
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hzero' : (∫⁻ x in Ioi (1 : ℝ), integrand primeSeq σ x) = 0 := hzero
  have heq := (lintegral_eq_zero_iff' (integrand_measurable prime_system σ).aemeasurable).mp hzero'
  obtain ⟨x, hx, hxzero⟩ := exists_in_Ioo_of_ae (a := 1) (b := 5 / 4) le_rfl (by norm_num) heq
  have hfloor : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by
    have hlo := hx.1
    have hhi := hx.2
    constructor <;> push_cast <;> linarith)
  have hneg : beurlingFrac primeSeq x < 0 := by
    rw [prime_frac_eq hx.1.le, hfloor]
    norm_num
    linarith [hx.2]
  have hpos : 0 < integrand primeSeq σ x :=
    ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_ne_zero hneg.ne) (Real.rpow_pos_of_pos (zero_lt_one.trans hx.1) _))
  exact hpos.ne' hxzero

private theorem prime_j_finite {σ : ℝ} (hσ : 0 < σ) : j2Criterion primeSeq σ < ⊤ := by
  have hp : -(2 * σ + 1) < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hp (zero_lt_one : (0 : ℝ) < 1)).hasFiniteIntegral
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ x ^ (-(2 * σ + 1)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
    exact Real.rpow_nonneg (zero_le_one.trans hx.le) _
  have hint := (hasFiniteIntegral_iff_ofReal hnonneg).mp hi
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  change integrand primeSeq σ x ≤ ENNReal.ofReal (x ^ (-(2 * σ + 1)))
  rw [integrand, prime_frac_eq hx.le, Real.rpow_neg hx0, ← one_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((floor_squares x ⌊x⌋).2.2.trans (by norm_num)) (Real.rpow_nonneg hx0 _))

private theorem integrand_ae_le (lam : ℕ → ℝ) (σ : ℝ) :
    integrand primeSeq σ ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] integrand lam σ := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
  exact (integrand_compare lam σ hx).1

private theorem eq_of_j_eq {σ : ℝ} {lam : ℕ → ℝ} (hσ : 0 < σ)
    (hl : IsBeurlingSystem lam) (heq : j2Criterion lam σ = j2Criterion primeSeq σ) :
    lam = primeSeq := by
  have hle : (∫⁻ x in Ioi (1 : ℝ), integrand lam σ x) ≤
      (∫⁻ x in Ioi (1 : ℝ), integrand primeSeq σ x) := heq.le
  have hae := ae_eq_of_ae_le_of_lintegral_le (integrand_ae_le lam σ)
    (prime_j_finite hσ).ne (integrand_measurable hl σ).aemeasurable hle
  apply eq_of_counts hl prime_system
  intro u v hu huv
  let w := min v ((⌊u⌋ : ℝ) + 1)
  have huw : u < w := lt_min huv (Int.lt_floor_add_one u)
  obtain ⟨x, hx, hxeq⟩ := exists_in_Ioo_of_ae hu huw hae
  have hfl : ⌊x⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr
    ⟨(Int.floor_le u).trans hx.1.le, hx.2.trans_le (min_le_right _ _)⟩
  have hfx : (⌊x⌋ : ℝ) < x := hfl ▸ (Int.floor_le u).trans_lt hx.1
  refine ⟨x, ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, ?_⟩
  by_contra hne
  exact ((integrand_compare lam σ (hu.trans_lt hx.1)).2 hfx hne).ne hxeq

theorem OMA.solution : type_of% @OMA.S_mo_151756.main := by
  refine ⟨fun x _ n => floor_squares x n, ⟨prime_system, fun _ h => sublevel_finite h,
    prime_count, ?_⟩, ?_⟩
  · intro lam hlam
    refine ⟨?_, fun h => h.symm ▸ prime_count⟩
    intro h
    apply eq_of_counts hlam prime_system
    intro u v hu huv
    obtain ⟨x, hux, hxv⟩ := exists_between huv
    exact ⟨x, ⟨hux, hxv⟩, (h x (hu.trans hux.le)).trans (prime_count x (hu.trans hux.le)).symm⟩
  · intro σ hσ
    refine ⟨prime_j_pos σ, prime_j_finite hσ, ?_, ?_⟩
    · intro lam _
      exact lintegral_mono_ae (integrand_ae_le lam σ)
    · intro lam hl
      exact ⟨eq_of_j_eq hσ hl, fun h => by rw [h]⟩

