import OMAStatements.S_mo_467201
import Mathlib

namespace OMA.X_mo_467201

open MeasureTheory Set Filter Topology Finset

noncomputable def period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := Real.two_pi_pos

noncomputable def wave (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)

noncomputable def coefficient (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..period, wave m t * f t

lemma wave_continuous (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

lemma wave_add (m : ℤ) (x y : ℝ) : wave m (x + y) = wave m x * wave m y := by
  unfold wave
  rw [Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

lemma wave_period_value (m : ℤ) : wave m period = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-m, ?_⟩
  unfold period
  push_cast
  ring

lemma wave_periodic (m : ℤ) : Function.Periodic (wave m) period := fun t => by
  rw [wave_add, wave_period_value, mul_one]

@[simp]
lemma wave_zero_frequency (t : ℝ) : wave 0 t = 1 := by simp [wave]

lemma wave_reflect (m : ℤ) (t : ℝ) : wave m (-t) = wave (-m) t := by
  simp [wave]

lemma wave_dilate (n : ℕ) (m : ℤ) (t : ℝ) : wave ((n : ℤ) * m) t = wave m (n * t) := by
  unfold wave
  push_cast
  congr 1
  ring

lemma coefficient_zero (f : ℝ → ℂ) : coefficient f 0 = ∫ t in (0 : ℝ)..period, f t := by
  simp [coefficient]

lemma coefficient_reflect (f : ℝ → ℂ) (hf : Function.Periodic f period) (m : ℤ) :
    coefficient (fun t => f (-t)) m = coefficient f (-m) := by
  let F (t : ℝ) := wave (-m) t * f t
  have hper : Function.Periodic F period := (wave_periodic (-m)).mul hf
  have hcomp : (fun t => wave m t * f (-t)) = fun t => F (-t) := by
    funext t
    dsimp [F]
    rw [wave_reflect, neg_neg]
  unfold coefficient
  rw [hcomp, intervalIntegral.integral_comp_neg]
  simpa using hper.intervalIntegral_add_eq (-period) 0

lemma coefficient_mul_dilate (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f period) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    coefficient (fun t => f (n * t)) ((n : ℤ) * m) = coefficient f m := by
  let F (t : ℝ) := wave m t * f t
  have hper : Function.Periodic F period := (wave_periodic m).mul hp
  have hc : Continuous F := (wave_continuous m).mul hf
  have hcomp : (fun t => wave ((n : ℤ) * m) t * f (n * t)) = fun t => F (n * t) := by
    funext t
    rw [wave_dilate]
  unfold coefficient
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hcomp, intervalIntegral.integral_comp_mul_left F hn', mul_zero]
  have he := hper.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun a b => hc.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at he
  rw [he]
  have hmul (x : ℂ) : (n : ℂ) * x = (n : ℝ) • x := by simp [Complex.real_smul]
  rw [hmul, ← mul_smul, inv_mul_cancel₀ hn', one_smul]

lemma wave_shift_ne_one (n : ℕ) (hn : 0 < n) (m : ℤ) (h : ¬ (n : ℤ) ∣ m) :
    wave m (period / n) ≠ 1 := by
  intro hw
  unfold wave at hw
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hw
  have hi := congrArg Complex.im hj
  simp only [Complex.mul_I_im, Complex.mul_re, Complex.neg_re, Complex.intCast_re,
    Complex.ofReal_re, Complex.neg_im, Complex.intCast_im, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero] at hi
  have he : -(m : ℝ) * (period / n) = (j : ℝ) * period := by
    simpa [period, Complex.mul_re] using hi
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hreal : (m : ℝ) = (n : ℝ) * -(j : ℝ) := by
    apply (mul_right_cancel₀ period_pos.ne')
    field_simp [hn'] at he
    nlinarith
  apply h
  exact ⟨-j, by exact_mod_cast hreal⟩

lemma coefficient_nonmultiple (f : ℝ → ℂ) (hf : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (m : ℤ) (h : ¬ (n : ℤ) ∣ m) :
    coefficient (fun t => f (n * t)) m = 0 := by
  let a : ℝ := period / n
  let F (t : ℝ) := wave m t * f (n * t)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : Function.Periodic F period := (wave_periodic m).mul (fun t => by
    rw [mul_add]
    simpa only [nsmul_eq_mul] using hf.nsmul n ((n : ℝ) * t))
  have heq (t : ℝ) : F (t + a) = wave m a * F t := by
    have he : (n : ℝ) * a = period := by unfold a; field_simp
    unfold F
    rw [wave_add, mul_add, he, hf]
    ring
  have hshift : (∫ t in (0 : ℝ)..period, F (t + a)) = ∫ t in (0 : ℝ)..period, F t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using hp.intervalIntegral_add_eq a 0
  simp_rw [heq, intervalIntegral.integral_const_mul] at hshift
  change (∫ t in (0 : ℝ)..period, F t) = 0
  have hne := wave_shift_ne_one n hn m h
  by_contra hzero
  exact hne (mul_right_cancel₀ hzero (hshift.trans (one_mul _).symm))

lemma coefficient_divisible (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (m : ℤ) :
    coefficient (fun t => f (n * t)) m =
      if (n : ℤ) ∣ m then coefficient f (m / n) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [coefficient_mul_dilate f hf hp hn, Int.mul_ediv_cancel_left _ hn']
  · exact coefficient_nonmultiple f hp hn m h

lemma standard_coefficient (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn period_pos f m = (1 / period) • coefficient f m := by
  rw [fourierCoeffOn_eq_integral, sub_zero, coefficient]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [fourier_coe_apply, smul_eq_mul]
  congr 1
  unfold wave period
  rw [Complex.ofReal_mul]
  push_cast
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

lemma coefficient_smul (c : ℂ) (f : ℝ → ℂ) (m : ℤ) :
    coefficient (fun t => c * f t) m = c * coefficient f m := by
  unfold coefficient
  simp_rw [mul_left_comm (wave m _), intervalIntegral.integral_const_mul]

lemma coefficient_linear_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i)) (m : ℤ) :
    coefficient (fun t => ∑ i ∈ S, a i * F i t) m = ∑ i ∈ S, a i * coefficient (F i) m := by
  unfold coefficient
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (wave m _), intervalIntegral.integral_const_mul]
  · intro i hi
    exact ((wave_continuous m).mul (continuous_const.mul (hF i hi))).intervalIntegrable _ _

lemma positive_frequency {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    (hzero : coefficient f 0 = 0) (ε : ℂ) (hs : ∀ t, f (-t) = ε * f t)
    (hne : ∃ t ∈ Icc 0 period, f t ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ coefficient f d ≠ 0 := by
  by_contra! h
  have hz (m : ℤ) : coefficient f m = 0 := by
    cases m with
    | ofNat m =>
      cases m with
      | zero => exact hzero
      | succ m => exact h (m + 1) (Nat.succ_pos _)
    | negSucc m =>
      change coefficient f (-((m + 1 : ℕ) : ℤ)) = 0
      rw [← coefficient_reflect f hp, show (fun t => f (-t)) = (fun t => ε * f t) from funext hs,
        coefficient_smul, h (m + 1) (Nat.succ_pos _), mul_zero]
  have hi : MemLp f 2 ((volume : Measure ℝ).restrict (Ioc 0 period)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hf).isBounded.exists_norm_le
    apply MemLp.of_bound hf.aestronglyMeasurable (max C 0)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := period))] with t ht
    exact (hC (f t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  have hparse := tsum_sq_fourierCoeffOn period_pos hi
  simp_rw [standard_coefficient, hz, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    tsum_zero, sub_zero, smul_eq_mul] at hparse
  have hpositive : 0 < ∫ t in (0 : ℝ)..period, ‖f t‖ ^ 2 := by
    apply intervalIntegral.integral_pos period_pos (hf.norm.pow 2).continuousOn (fun t _ => sq_nonneg _)
    obtain ⟨t, ht, hft⟩ := hne
    exact ⟨t, ht, sq_pos_of_pos (norm_pos_iff.mpr hft)⟩
  have hcontr := mul_pos (inv_pos.mpr period_pos) hpositive
  exact hcontr.ne' hparse.symm

lemma positive_relation {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    (hzero : coefficient f 0 = 0) (hpos : ∃ d : ℕ, 0 < d ∧ coefficient f d ≠ 0)
    (S : Finset ℕ) (a : ℕ → ℂ) (hR : ∀ t : ℝ, ∑ n ∈ S, a n * f (n * t) = 0) :
    (0 ∈ S → a 0 * f 0 = 0) ∧ ∀ n ∈ S, 0 < n → a n = 0 := by
  classical
  have hC (m : ℤ) : ∑ n ∈ S, a n * coefficient (fun t => f (n * t)) m = 0 := by
    have hs := coefficient_linear_sum S a (fun n t => f ((n : ℝ) * t))
      (fun n _ => hf.comp (continuous_const.mul continuous_id)) m
    rw [show (fun t : ℝ => ∑ n ∈ S, a n * f (n * t)) = fun _ => 0 from funext hR] at hs
    simpa [coefficient] using hs.symm
  have h0 (h0S : 0 ∈ S) : a 0 * f 0 = 0 := by
    have h := hC 0
    have he (n : ℕ) (hn : n ≠ 0) : coefficient (fun t => f (n * t)) 0 = 0 := by
      simpa only [mul_zero, hzero] using coefficient_mul_dilate f hf hp (Nat.pos_of_ne_zero hn) 0
    rw [sum_eq_single 0 (fun n _ hn => by rw [he n hn, mul_zero]) (by simp [h0S])] at h
    have hconst : coefficient (fun _ => f 0) 0 = (period : ℂ) * f 0 := by
      rw [coefficient_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    simp only [Nat.cast_zero, zero_mul] at h
    rw [hconst, mul_left_comm] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast period_pos.ne')
  refine ⟨h0, ?_⟩
  intro q hq hqpos
  by_contra hqa
  let V := S.filter (fun n => 0 < n ∧ a n ≠ 0)
  have hV : V.Nonempty := ⟨q, mem_filter.mpr ⟨hq, hqpos, hqa⟩⟩
  let n := V.min' hV
  have hnmem : n ∈ V := Finset.min'_mem _ _
  obtain ⟨hnS, hnpos, hna⟩ := mem_filter.mp hnmem
  let d := Nat.find hpos
  obtain ⟨hdpos, hda⟩ := Nat.find_spec hpos
  have h := hC (n * d : ℕ)
  have hothers (i : ℕ) (hi : i ∈ S) (hin : i ≠ n) :
      a i * coefficient (fun t => f (i * t)) (n * d : ℕ) = 0 := by
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.cast_zero, zero_mul]
      rw [← coefficient_smul]
      have he : (fun t : ℝ => a 0 * f 0) = fun _ => (0 : ℂ) := by simp [h0 hi]
      rw [he]
      simp [coefficient]
    · by_cases hia : a i = 0
      · rw [hia, zero_mul]
      have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      have hni : n < i := lt_of_le_of_ne (Finset.min'_le V i (mem_filter.mpr ⟨hi, hipos, hia⟩)) hin.symm
      by_cases hdvd : i ∣ n * d
      · obtain ⟨e, he⟩ := hdvd
        have hepos : 0 < e := by
          by_contra! he0
          have hezero : e = 0 := by omega
          have hmul := Nat.mul_pos hnpos hdpos
          rw [he, hezero, Nat.mul_zero] at hmul
          exact (Nat.lt_irrefl 0) hmul
        have hed : e < d := by
          by_contra! hde
          have hle := Nat.mul_le_mul_left i hde
          have hlt := Nat.mul_lt_mul_of_pos_right hni hdpos
          rw [← he] at hle
          exact (hlt.not_ge hle)
        have heCoeff : coefficient f e = 0 := by
          by_contra hne
          exact (Nat.find_min' hpos ⟨hepos, hne⟩).not_gt hed
        rw [he, Nat.cast_mul, coefficient_mul_dilate f hf hp hipos e, heCoeff, mul_zero]
      · have hdvd' : ¬ (i : ℤ) ∣ ((n * d : ℕ) : ℤ) := by exact_mod_cast hdvd
        rw [coefficient_nonmultiple f hp hipos _ hdvd', mul_zero]
  rw [sum_eq_single n hothers (by simp [hnS]), Nat.cast_mul, coefficient_mul_dilate f hf hp hnpos] at h
  exact (mul_ne_zero hna hda) h

noncomputable def foldWeight (ε : ℂ) (a : ℤ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then a 0 else a (n : ℤ) + ε * a (-(n : ℤ))

lemma sum_fold (S : Finset ℤ) (a : ℤ → ℂ) (ha : ∀ i ∉ S, a i = 0) (f : ℝ → ℂ)
    (ε : ℂ) (hf : ∀ t, f (-t) = ε * f t) (t : ℝ) :
    ∑ i ∈ S, a i * f (i * t) =
      ∑ n ∈ (S.image Int.natAbs), foldWeight ε a n * f (n * t) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Int.natAbs) (t := S.image Int.natAbs)
    (fun i hi => mem_image_of_mem _ hi) (fun i => a i * f (i * t))]
  apply sum_congr rfl
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    have he : (S.filter (fun i => i.natAbs = 0)) = S.filter (fun i => i = 0) := by
      ext i
      simp [Int.natAbs_eq_zero]
    rw [he, sum_filter]
    simp only [sum_ite_eq', foldWeight, if_true, Int.cast_zero, Nat.cast_zero, zero_mul]
    split_ifs with h
    · rfl
    · simp [ha 0 h]
  · have hpair (i : ℤ) : i.natAbs = n ↔ i = (n : ℤ) ∨ i = -(n : ℤ) := by
      constructor
      · intro h
        rcases Int.natAbs_eq i with h' | h'
        · left
          simpa [h] using h'
        · right
          simpa [h] using h'
      · rintro (rfl | rfl) <;> simp
    let P : Finset ℤ := {(n : ℤ), -(n : ℤ)}
    have hsub : S.filter (fun i => i.natAbs = n) ⊆ P := by
      intro i hi
      simpa [P] using (hpair i).mp (mem_filter.mp hi).2
    have he : (∑ i ∈ S.filter (fun i => i.natAbs = n), a i * f (i * t)) =
        ∑ i ∈ P, a i * f (i * t) := by
      apply sum_subset hsub
      intro i hi hnot
      have hi' : i.natAbs = n := (hpair i).mpr (by simpa [P] using hi)
      have hnot' : i ∉ S := fun hs => hnot (mem_filter.mpr ⟨hs, hi'⟩)
      rw [ha i hnot', zero_mul]
    rw [he]
    have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
    simp only [P, sum_insert (notMem_singleton.mpr hne), sum_singleton, foldWeight, if_neg hn0,
      Int.cast_natCast, Int.cast_neg, neg_mul, hf]
    ring

lemma reflection_periodic {f : ℝ → ℂ} (hp : Function.Periodic f period) :
    Function.Periodic (fun t => f (-t)) period := by
  intro t
  change f (-(t + period)) = f (-t)
  simp only [neg_add]
  exact hp.neg (-t)

lemma parity_parts (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f period)
    (hn : ∀ t, f t ≠ 0) (hi : Set.InjOn f (Ico 0 period)) (hm : coefficient f 0 = 0) :
    LinearIndependent ℂ (fun n : ℤ => fun t : ℝ => f (n * t)) := by
  classical
  let g (t : ℝ) := f t + f (-t)
  let h (t : ℝ) := f t - f (-t)
  have hneg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
  have hgp : Function.Periodic g period := hp.add (reflection_periodic hp)
  have hhp : Function.Periodic h period := hp.sub (reflection_periodic hp)
  have hgc : Continuous g := hf.add hneg
  have hhc : Continuous h := hf.sub hneg
  have hge (t : ℝ) : g (-t) = (1 : ℂ) * g t := by simp [g, add_comm]
  have hho (t : ℝ) : h (-t) = (-1 : ℂ) * h t := by simp [h, neg_sub]
  have hreflect : coefficient (fun t => f (-t)) 0 = 0 := by rw [coefficient_reflect f hp, neg_zero, hm]
  have hg0 : coefficient g 0 = 0 := by
    rw [coefficient_zero, show (fun t => g t) = (fun t => f t + f (-t)) from rfl,
      intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hneg.intervalIntegrable _ _),
      ← coefficient_zero f, ← coefficient_zero (fun t => f (-t)), hm, hreflect, add_zero]
  have hh0 : coefficient h 0 = 0 := by
    rw [coefficient_zero, show (fun t => h t) = (fun t => f t - f (-t)) from rfl,
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hneg.intervalIntegrable _ _),
      ← coefficient_zero f, ← coefficient_zero (fun t => f (-t)), hm, hreflect, sub_zero]
  have hg_ne : g 0 ≠ 0 := by
    simp only [g, neg_zero, ← two_mul]
    exact mul_ne_zero (by norm_num) (hn 0)
  have hgn : ∃ t ∈ Icc 0 period, g t ≠ 0 := ⟨0, ⟨le_rfl, period_pos.le⟩, hg_ne⟩
  have hhn : ∃ t ∈ Icc 0 period, h t ≠ 0 := by
    let u := period / 4
    have hu : u ∈ Ico 0 period := ⟨by dsimp [u]; linarith [period_pos], by dsimp [u]; linarith [period_pos]⟩
    have hv : -u + period ∈ Ico 0 period := by
      constructor <;> dsimp [u] <;> linarith [period_pos]
    refine ⟨u, Ico_subset_Icc_self hu, ?_⟩
    intro hzero
    have hEq : f u = f (-u + period) := (sub_eq_zero.mp hzero).trans (hp (-u)).symm
    have hh := hi hu hv hEq
    dsimp [u] at hh
    linarith [period_pos]
  have hgf := positive_frequency hgc hgp hg0 1 hge hgn
  have hhf := positive_frequency hhc hhp hh0 (-1) hho hhn
  apply linearIndependent_iff''.mpr
  intro S a ha hrel i
  let P := S.image Int.natAbs
  have hpoint (t : ℝ) : ∑ j ∈ S, a j * f (j * t) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel t
  have hG (t : ℝ) : ∑ n ∈ P, foldWeight 1 a n * g (n * t) = 0 := by
    rw [← sum_fold S a ha g 1 hge]
    simp only [g, mul_add, Finset.sum_add_distrib, ← mul_neg, hpoint, add_zero]
  have hH (t : ℝ) : ∑ n ∈ P, foldWeight (-1) a n * h (n * t) = 0 := by
    rw [← sum_fold S a ha h (-1) hho]
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← mul_neg, hpoint, sub_zero]
  obtain ⟨hG₀, hGpos⟩ := positive_relation hgc hgp hg0 hgf P _ hG
  obtain ⟨_, hHpos⟩ := positive_relation hhc hhp hh0 hhf P _ hH
  by_cases hiS : i ∈ S
  · have hip : i.natAbs ∈ P := mem_image_of_mem _ hiS
    by_cases hi₀ : i = 0
    · subst i
      have hp₀ : 0 ∈ P := by simpa using hip
      have he := hG₀ hp₀
      simp only [foldWeight, if_true] at he
      exact (mul_eq_zero.mp he).resolve_right hg_ne
    · have hi_pos : 0 < i.natAbs := Nat.pos_of_ne_zero (by simpa using hi₀)
      have h₁ := hGpos i.natAbs hip hi_pos
      have h₂ := hHpos i.natAbs hip hi_pos
      simp only [foldWeight, if_neg hi_pos.ne', one_mul, neg_mul] at h₁ h₂
      rcases Int.natAbs_eq i with he | he
      · rw [he]
        linear_combination (h₁ + h₂) / 2
      · rw [he]
        linear_combination (h₁ - h₂) / 2
  · exact ha i hiS

end OMA.X_mo_467201

theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  intro f hf hp hn hi hm
  exact OMA.X_mo_467201.parity_parts f hf hp hn hi (by rwa [OMA.X_mo_467201.coefficient_zero])
