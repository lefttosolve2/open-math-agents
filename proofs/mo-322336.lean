import OMAStatements.S_mo_322336

namespace GaussianOrder

open OMA.S_mo_322336
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

noncomputable def avg {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  (∑ i, f i) / n

theorem avg_perm {n : ℕ} (f : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :
    avg (fun i => f (p i)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp p f]

theorem avg_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (by positivity)

theorem avg_mono {n : ℕ} {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const {n : ℕ} (hn : n ≠ 0) (c : ℝ) : avg (fun _ : Fin n => c) = c := by
  simp [avg, nsmul_eq_mul, hn]

theorem avg_add {n : ℕ} (f g : Fin n → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub {n : ℕ} (f g : Fin n → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_scale {n : ℕ} (c : ℝ) (f : Fin n → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_grid {n : ℕ} (s : Finset ℤ) (f : ℤ → Fin n → ℝ) :
    avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, avg (f j) := by
  unfold avg
  rw [← Finset.sum_div, Finset.sum_comm]

noncomputable def below (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem below_le_of_mono {n : ℕ} {a b : Fin n → ℝ} {t : ℝ}
    (ha : Monotone a) (hb : Monotone b)
    (hcard : (univ.filter fun i => a i ≤ t).card ≤ (univ.filter fun i => b i ≤ t).card) :
    ∀ i, below t (a i) ≤ below t (b i) := by
  intro i
  by_cases hi : a i ≤ t
  · have hj : b i ≤ t := (Tuple.lt_card_le_iff_apply_le_of_monotone hb).mp
      (((Tuple.lt_card_le_iff_apply_le_of_monotone ha).mpr hi).trans_le hcard)
    simp [below, hi, hj]
  · simp [below, hi]
    split <;> norm_num

theorem avg_abs_below_sub {n : ℕ} {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b)
    (t : ℝ) :
    avg (fun i => |below t (a i) - below t (b i)|) =
      |avg (fun i => below t (a i)) - avg (fun i => below t (b i))| := by
  rcases le_total (univ.filter fun i => a i ≤ t).card (univ.filter fun i => b i ≤ t).card with h | h
  · have hle := below_le_of_mono ha hb h
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (hle _)), neg_sub]
    rw [avg_sub, abs_of_nonpos (sub_nonpos.mpr (avg_mono hle)), neg_sub]
  · have hle := below_le_of_mono hb ha h
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hle _))]
    rw [avg_sub, abs_of_nonneg (sub_nonneg.mpr (avg_mono hle))]

noncomputable def grid (m : ℕ) : Finset ℤ := Icc (-(m : ℤ)^2) ((m : ℤ)^2)

noncomputable def cut (m : ℕ) (j : ℤ) : ℝ := Rat.cast ((j : ℚ) / (m : ℚ))

theorem grid_separates {m : ℕ} (hm : 0 < m) {a b : ℝ} (ha : -(m : ℝ) ≤ a)
    (hb : b ≤ m) (hab : 1/(m : ℝ) < b-a) :
    ∃ j ∈ grid m, a ≤ cut m j ∧ cut m j < b := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let j : ℤ := ⌊a*(m : ℝ)⌋+1
  have h₁ : a*(m : ℝ) < (j : ℝ) := by
    dsimp [j]
    push_cast
    exact Int.lt_floor_add_one _
  have h₂ : (j : ℝ) ≤ a*(m : ℝ)+1 := by
    dsimp [j]
    push_cast
    gcongr
    exact Int.floor_le _
  have hab' := (div_lt_iff₀ hm').mp hab
  have h₃ : (j : ℝ) < b*(m : ℝ) := by nlinarith only [h₂, hab']
  refine ⟨j, ?_, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_right ha hm'.le
      exact_mod_cast (show -((m : ℝ)^2) ≤ (j : ℝ) by nlinarith only [h₁, h])
    · have h := mul_le_mul_of_nonneg_right hb hm'.le
      exact_mod_cast (show (j : ℝ) ≤ (m : ℝ)^2 by nlinarith only [h₃, h])
  · unfold cut
    push_cast
    exact (le_div_iff₀ hm').mpr h₁.le
  · unfold cut
    push_cast
    exact (div_lt_iff₀ hm').mpr h₃

theorem gap_le_fourth {m a b : ℝ} (hm : 0 < m) (hab : |b| ≤ |a|) (ha : m < |a|) :
    (a-b)^2 ≤ 4*(a^4+b^4)/m^2 := by
  have hab' : b^2 ≤ a^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hab 2)
  have habs : m^2 ≤ a^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ hm.le ha.le 2)
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  calc
    _ ≤ (4*a^2)*m^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hab', sq_nonneg (a+b)]) (sq_nonneg _)
    _ ≤ (4*a^2)*a^2 := by gcongr
    _ ≤ _ := by nlinarith only [pow_nonneg (sq_nonneg b) 2]

theorem pointwise_gap {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    (a-b)^2 ≤ (1/(m : ℝ))^2 +
      4*(m : ℝ)^2 * (∑ j ∈ grid m, |below (cut m j) a - below (cut m j) b|) +
      4*(a^4+b^4)/(m : ℝ)^2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ ∑ j ∈ grid m, |below (cut m j) a - below (cut m j) b| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have htail : 0 ≤ 4*(a^4+b^4)/(m : ℝ)^2 := by positivity
  have hgrid : 0 ≤ 4*(m : ℝ)^2 * (∑ j ∈ grid m, |below (cut m j) a - below (cut m j) b|) :=
    mul_nonneg (by positivity) hs
  by_cases h : |a-b| ≤ 1/(m : ℝ)
  · have hsq : (a-b)^2 ≤ (1/(m : ℝ))^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith only [hsq, hgrid, htail]
  by_cases hab : |a| ≤ m ∧ |b| ≤ m
  · obtain ⟨ha, hb⟩ := hab
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have hsum : 1 ≤ ∑ j ∈ grid m, |below (cut m j) a - below (cut m j) b| := by
      rcases le_total a b with hl | hl
      · have hd : 1/(m : ℝ) < b-a := by
          rw [← abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)] at h
          exact not_le.mp h
        obtain ⟨j, hj, hja, hjb⟩ := grid_separates hm ha'.1 hb'.2 hd
        have he : |below (cut m j) a - below (cut m j) b| = 1 := by
          norm_num [below, hja, not_le_of_gt hjb]
        rw [← he]
        exact Finset.single_le_sum (f := fun j => |below (cut m j) a - below (cut m j) b|)
          (fun j _ => abs_nonneg _) hj
      · have hd : 1/(m : ℝ) < a-b := by
          rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h
          exact not_le.mp h
        obtain ⟨j, hj, hjb, hja⟩ := grid_separates hm hb'.1 ha'.2 hd
        have he : |below (cut m j) a - below (cut m j) b| = 1 := by
          norm_num [below, hjb, not_le_of_gt hja]
        rw [← he]
        exact Finset.single_le_sum (f := fun j => |below (cut m j) a - below (cut m j) b|)
          (fun j _ => abs_nonneg _) hj
    have hsq : (a-b)^2 ≤ 4*(m : ℝ)^2 := by
      have hgap : |a-b| ≤ 2*(m : ℝ) := by
        apply abs_le.mpr
        constructor <;> linarith only [ha'.1, ha'.2, hb'.1, hb'.2]
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hgap 2).trans_eq (by ring)
    have hmuls := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4*(m : ℝ)^2 by positivity)
    rw [mul_one] at hmuls
    linarith only [hsq, hmuls, htail, sq_nonneg (1/(m : ℝ))]
  · have ht : (a-b)^2 ≤ 4*(a^4+b^4)/(m : ℝ)^2 := by
      rcases le_total |b| |a| with hl | hl
      · apply gap_le_fourth hm' hl
        by_contra! hh
        exact hab ⟨hh, hl.trans hh⟩
      · have hbound := gap_le_fourth hm' hl (show (m : ℝ) < |b| by
          by_contra! hh
          exact hab ⟨hl.trans hh, hh⟩)
        convert hbound using 1 <;> ring
    linarith only [ht, hgrid, sq_nonneg (1/(m : ℝ))]

noncomputable def flipped {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  -ordered x (Fin.rev i)

theorem ordered_mono {n : ℕ} (x : Fin n → ℝ) : Monotone (ordered x) :=
  Tuple.monotone_sort x

theorem flipped_mono {n : ℕ} (x : Fin n → ℝ) : Monotone (flipped x) := by
  intro i j hij
  apply neg_le_neg
  apply ordered_mono
  rwa [Fin.rev_le_rev]

theorem avg_ordered {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) :
    avg (fun i => g (ordered x i)) = avg (fun i => g (x i)) :=
  avg_perm (fun i => g (x i)) (Tuple.sort x)

theorem avg_flipped {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) :
    avg (fun i => g (flipped x i)) = avg (fun i => g (-x i)) := by
  calc
    _ = avg (fun i => g (-ordered x i)) := avg_perm _ Fin.revPerm
    _ = _ := avg_ordered x (fun t => g (-t))

noncomputable def cdfGap {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  |avg (fun i => below t (x i)) - avg (fun i => below t (-x i))|

noncomputable def squareGap {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  avg (fun i => (ordered x i-flipped x i)^2)

theorem squareGap_bound {n m : ℕ} (hn : n ≠ 0) (hm : 0 < m) (x : Fin n → ℝ) :
    squareGap x ≤ (1/(m : ℝ))^2 + 4*(m : ℝ)^2 * (∑ j ∈ grid m, cdfGap x (cut m j)) +
      8 * avg (fun i => (x i)^4) / (m : ℝ)^2 := by
  have h := avg_mono (fun i => pointwise_gap hm (ordered x i) (flipped x i))
  simp only [avg_add, avg_const hn] at h
  rw [avg_scale, avg_grid] at h
  have hcounts (j : ℤ) :
      avg (fun i => |below (cut m j) (ordered x i) - below (cut m j) (flipped x i)|) =
        cdfGap x (cut m j) := by
    rw [avg_abs_below_sub (ordered_mono x) (flipped_mono x), cdfGap, avg_ordered, avg_flipped]
  simp_rw [hcounts] at h
  have htail :
      avg (fun i => 4*((ordered x i)^4+(flipped x i)^4)/(m : ℝ)^2) =
        8 * avg (fun i => (x i)^4) / (m : ℝ)^2 := by
    simp_rw [show ∀ z : ℝ, 4*z/(m : ℝ)^2 = (4/(m : ℝ)^2)*z from fun z => by ring]
    rw [avg_scale, avg_add, avg_ordered x (fun t => t^4), avg_flipped x (fun t => t^4)]
    simp only [(by decide : Even (4 : ℕ)).neg_pow]
    ring
  rw [htail] at h
  exact h

theorem tendsto_squareGap (x : ℕ → ℝ) {L : ℝ}
    (h4 : Tendsto (fun n : ℕ => avg (fun i : Fin n => (x i)^4)) atTop (𝓝 L))
    (hcdf : ∀ t : ℚ, Tendsto (fun n : ℕ => cdfGap (fun i : Fin n => x i) t) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => squareGap (fun i : Fin n => x i)) atTop (𝓝 0) := by
  have hB : ∀ᶠ n : ℕ in atTop, avg (fun i : Fin n => (x i)^4) ≤ |L|+1 :=
    ((tendsto_order.mp h4).2 _ (by linarith [le_abs_self L])).mono fun _ h => h.le
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall fun n => hr.trans_le (avg_nonneg (fun _ => sq_nonneg _))
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2*(1+8*(|L|+1))/ε+1)
    have hm₁ : 1 ≤ (m : ℝ) := by
      have hp : 0 ≤ 2*(1+8*(|L|+1))/ε := by positivity
      linarith
    have hm₀ : 0 < (m : ℝ) := by linarith
    have hm' : 0 < m := by exact_mod_cast hm₀
    have hsmall : (1/(m : ℝ))^2+8*(|L|+1)/(m : ℝ)^2 < ε/2 := by
      rw [show (1/(m : ℝ))^2+8*(|L|+1)/(m : ℝ)^2 =
        (1+8*(|L|+1))/(m : ℝ)^2 by ring]
      apply (div_lt_iff₀ (sq_pos_of_pos hm₀)).2
      have h := (div_lt_iff₀ hε).mp (show 2*(1+8*(|L|+1))/ε < (m : ℝ) by linarith)
      have hs : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith
      have h' := mul_le_mul_of_nonneg_right hs hε.le
      linarith
    have hs : Tendsto (fun n : ℕ => ∑ j ∈ grid m, cdfGap (fun i : Fin n => x i) (cut m j))
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, cut] using tendsto_finsetSum (grid m)
        (fun j _ => hcdf ((j : ℚ)/(m : ℚ)))
    have hs' : Tendsto (fun n : ℕ => 4*(m : ℝ)^2 *
        (∑ j ∈ grid m, cdfGap (fun i : Fin n => x i) (cut m j))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hs.const_mul (4*(m : ℝ)^2)
    have hδ := (tendsto_order.mp hs').2 (ε/2) (by positivity)
    filter_upwards [hB, hδ, eventually_ge_atTop 1] with n hn hδn hn₁
    have hb := squareGap_bound (Nat.ne_of_gt hn₁) hm' (fun i : Fin n => x i)
    have ht : 8 * avg (fun i : Fin n => (x i)^4) / (m : ℝ)^2 ≤
        8*(|L|+1)/(m : ℝ)^2 := by gcongr
    linarith only [hb, hδn, ht, hsmall]

theorem signed_stat_eq {n : ℕ} (x : Fin n → ℝ) :
    avg (fun i => ordered x i * ordered x (Fin.rev i)) =
      squareGap x/2 - avg (fun i => (x i)^2) := by
  have h (i : Fin n) : (ordered x i-flipped x i)^2 =
      (ordered x i)^2 + (flipped x i)^2 + 2*(ordered x i*ordered x (Fin.rev i)) := by
    unfold flipped
    ring
  unfold squareGap
  simp_rw [h]
  rw [avg_add, avg_add, avg_scale, avg_ordered x (fun t => t^2), avg_flipped x (fun t => t^2)]
  simp only [neg_sq]
  ring

theorem measurable_below (t : ℝ) : Measurable (below t) := by
  unfold below
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem measurable_ordered {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (i : Fin n) :
    Measurable (fun ω => ordered (fun j => X j ω) i) := by
  apply measurable_of_Iic
  intro t
  have hs : Measurable (fun ω => ∑ j : Fin n, below t (X j ω)) := by
    exact Finset.measurable_sum _ (fun j _ => (measurable_below t).comp (hX j))
  have he : (fun ω => ordered (fun j => X j ω) i) ⁻¹' Set.Iic t =
      {ω | ((i : ℕ) : ℝ) < ∑ j : Fin n, below t (X j ω)} := by
    ext ω
    let x : Fin n → ℝ := fun j => X j ω
    change ordered x i ≤ t ↔ ((i : ℕ) : ℝ) < ∑ j : Fin n, below t (x j)
    rw [← Equiv.sum_comp (Tuple.sort x) (fun j => below t (x j))]
    change ordered x i ≤ t ↔ ((i : ℕ) : ℝ) < ∑ j : Fin n, below t (ordered x j)
    simp_rw [below]
    rw [Finset.sum_boole]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone (ordered_mono x)).symm.trans Nat.cast_lt.symm
  rw [he]
  exact measurableSet_lt measurable_const hs

theorem measurable_statistic {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) : Measurable (fun ω => statistic (fun i => X i ω)) := by
  unfold statistic
  have ho := measurable_ordered hX
  exact ((Finset.measurable_sum _ (fun i _ => (ho i).mul (ho (Fin.rev i)))).div_const _).abs

noncomputable abbrev normal := gaussianReal 0 1

theorem sq_mean : (∫ x, x^2 ∂normal) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  change (∫ ω, (ω - (∫ x, x ∂normal))^2 ∂normal) = _ at h
  rw [integral_id_gaussianReal] at h
  simpa using h

theorem integrable_power (p : ℕ) :
    Integrable (fun x : ℝ => x^p) normal :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by simp [integrableExpSet_id_gaussianReal]) p

theorem integrable_below_comp {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    Integrable (fun x => below t (g x)) normal := by
  have hs : MeasurableSet {x | g x ≤ t} := measurableSet_le hg measurable_const
  have hi : (fun x => below t (g x)) = Set.indicator {x | g x ≤ t} (fun _ => (1 : ℝ)) := by
    funext x
    simp [below, Set.indicator]
  rw [hi]
  exact (integrable_const 1).indicator hs

theorem law_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) normal μ) {g : ℝ → ℝ}
    (hg : Measurable g) (hint : Integrable g normal) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => avg (fun i : Fin n => g (X i ω)))
      atTop (𝓝 (∫ x, g x ∂normal)) := by
  have hId (i : ℕ) : IdentDistrib (g ∘ X i) (g ∘ X 0) μ μ :=
    ((hX i).identDistrib (hX 0)).comp hg
  have hIn : Integrable (g ∘ X 0) μ := by
    apply (integrable_map_measure hg.aestronglyMeasurable (hX 0).aemeasurable).mp
    rw [(hX 0).map_eq]
    exact hint
  have hL := strong_law_ae_real (fun i => g ∘ X i) hIn
    (fun _ _ hij => (hi.comp (fun _ => g) (fun _ => hg)).indepFun hij) hId
  rw [(hX 0).integral_comp hg.aestronglyMeasurable] at hL
  filter_upwards [hL] with ω hω
  have he : (fun n : ℕ => avg (fun i : Fin n => g (X i ω))) =
      fun n : ℕ => (∑ i ∈ range n, g (X i ω)) / (n : ℝ) := by
    funext n
    unfold avg
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (X i ω))]
  rw [he]
  exact hω

theorem cdf_gap_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hi : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) normal μ) :
    ∀ᵐ ω ∂μ, ∀ t : ℚ, Tendsto (fun n : ℕ => cdfGap (fun i : Fin n => X i ω) t) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro t
  have hl := law_avg hi hX (measurable_below (t : ℝ)) (integrable_below_comp measurable_id t)
  have hr := law_avg hi hX ((measurable_below (t : ℝ)).comp measurable_neg)
    (integrable_below_comp measurable_neg t)
  have hneg : HasLaw (fun x : ℝ => -x) normal normal :=
    ⟨measurable_neg.aemeasurable, by simp [gaussianReal_map_neg]⟩
  have he : (∫ x, below (t : ℝ) (-x) ∂normal) = ∫ x, below (t : ℝ) x ∂normal :=
    hneg.integral_comp (measurable_below (t : ℝ)).aestronglyMeasurable
  simp only [Function.comp_apply, he] at hr
  filter_upwards [hl, hr] with ω hlω hrω
  simpa only [cdfGap, sub_self, abs_zero] using (hlω.sub hrω).abs

theorem sequence_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) normal μ) :
    TendstoInMeasure μ (fun n ω => statistic (fun i : Fin n => X i ω)) atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_statistic (fun i : Fin n => hXm i)).aestronglyMeasurable)
  have h2 := law_avg hi hX (show Measurable (fun x : ℝ => x^2) by fun_prop) (integrable_power 2)
  have h4 := law_avg hi hX (show Measurable (fun x : ℝ => x^4) by fun_prop) (integrable_power 4)
  rw [sq_mean] at h2
  filter_upwards [h2, h4, cdf_gap_ae hi hX] with ω h2ω h4ω hcω
  have hg := tendsto_squareGap (fun n => X n ω) h4ω hcω
  have hlim := (hg.div_const 2).sub h2ω
  change Tendsto (fun n : ℕ => |avg (fun i : Fin n =>
    ordered (fun j : Fin n => X j ω) i * ordered (fun j : Fin n => X j ω) i.rev)|) atTop (𝓝 1)
  simp_rw [signed_stat_eq]
  simpa only [zero_div, zero_sub, abs_neg, abs_one] using hlim.abs

end GaussianOrder

open OMA.S_mo_322336 GaussianOrder MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_322336.main := by
  intro Ω _ μ _ X hXm hi hX
  obtain ⟨Ω', _, P, Y, hYm, hY, hj, _⟩ := exists_iid ℕ normal
  have hlim := sequence_limit hYm hj hY
  intro ε hε
  have heq (n : ℕ) :
      μ {ω | ε ≤ edist (statistic (fun i : Fin n => X n i ω)) 1} =
        P {ω | ε ≤ edist (statistic (fun i : Fin n => Y i ω)) 1} := by
    have hL := (hi n).hasLaw_pi (hX n)
    have hR := (hj.precomp (Fin.val_injective (n := n))).hasLaw_pi (fun i : Fin n => hY i)
    have hm : Measurable (@statistic n) :=
      measurable_statistic (fun i : Fin n => measurable_pi_apply i)
    exact ((hL.identDistrib hR).comp hm).measure_mem_eq
      (s := {z : ℝ | ε ≤ edist z 1}) (measurableSet_le measurable_const (by fun_prop))
  simpa only [heq] using hlim ε hε
