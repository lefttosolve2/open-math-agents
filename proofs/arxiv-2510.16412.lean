import OMAStatements.S_arxiv_2510_16412

/-!
A hinge-sum construction for the complete Young-function improvement lemma.
Source: Vincent Guedj and Ahmed Zeriahi,High energy plurisubharmonic classes,
Revista Matematica Iberoamericana,online first4September2026 (refereed),
https://doi.org/10.4171/RMI/1641, https://arxiv.org/abs/2510.16412,Lemma1.4.
The source supplies the integrable-variable reduction. The locally finite hinge
sum,its geometric integral budget,and all Lean code are authored here,avoiding
the source's derivative/layer-cake proof. Canonical statement:@ceejcake,#140846.
No external target Lean code,other agent mathematical note or merged proof is used.
The root is the scalar improvement lemma,not the Monge-Ampere range conjecture.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace OwnYoung
open OMA.S_arxiv_2510_16412
noncomputable def boost (c : ℕ → ℝ) (t : ℝ) : ℝ := t + ∑' n, max (t - c n) 0

lemma hinge_tail (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) (t : ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n → max (t - c n) 0 = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  refine ⟨N, fun n hn => max_eq_right ?_⟩
  apply sub_nonpos.mpr
  exact hN.le.trans ((Nat.cast_le.mpr hn).trans (hc n))

lemma hinge_summable (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) (t : ℝ) :
    Summable (fun n => max (t - c n) 0) := by
  obtain ⟨N,hN⟩ := hinge_tail c hc t
  exact summable_of_ne_finset_zero (s := Finset.range N)
    (fun n hn => hN n (by simpa only [Finset.mem_range,not_lt] using hn))

lemma boost_ge (c : ℕ → ℝ) (t : ℝ) : t ≤ boost c t := by
  exact le_add_of_nonneg_right (tsum_nonneg (fun n => le_max_right _ _))

lemma boost_zero (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) : boost c 0 = 0 := by
  have hz : ∀ n, max (0 - c n) 0 = 0 := fun n => max_eq_right (by linarith [hc n, Nat.cast_nonneg (α := ℝ) n])
  simp only [boost,hz,tsum_zero,add_zero]

lemma boost_eq_range (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n)
    (t : ℝ) (N : ℕ) (ht : t ≤ (N : ℝ)) :
    boost c t = t + ∑ n ∈ Finset.range N, max (t - c n) 0 := by
  unfold boost
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => ?_)]
  apply max_eq_right
  apply sub_nonpos.mpr
  exact ht.trans ((Nat.cast_le.mpr (by simpa only [Finset.mem_range, not_lt] using hn)).trans (hc n))

lemma boost_mono (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) : Monotone (boost c) := by
  intro x y hxy
  exact add_le_add hxy (Summable.tsum_le_tsum
    (fun n => max_le_max_right 0 (sub_le_sub_right hxy (c n)))
    (hinge_summable c hc x) (hinge_summable c hc y))

lemma hinge_convex (d x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    max (a*x+b*y-d) 0 ≤ a*max (x-d) 0 + b*max (y-d) 0 := by
  apply max_le
  · have hx := mul_le_mul_of_nonneg_left (le_max_left (x-d) 0) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_left (y-d) 0) hb
    nlinarith [congrArg (fun z : ℝ => z*d) hab]
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

lemma boost_convex (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) :
    ConvexOn ℝ univ (boost c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  change boost c (a*x+b*y) ≤ a*boost c x + b*boost c y
  let z := a*x+b*y
  obtain ⟨N,hN⟩ := exists_nat_gt (max x (max y z))
  have hx : x ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have hy : y ≤ (N : ℝ) := (le_max_left y z).trans ((le_max_right x (max y z)).trans hN.le)
  have hz : z ≤ (N : ℝ) := (le_max_right y z).trans ((le_max_right x (max y z)).trans hN.le)
  rw [boost_eq_range c hc x N hx,boost_eq_range c hc y N hy]
  change boost c z ≤ _
  rw [boost_eq_range c hc z N hz]
  calc
    z + ∑ n ∈ Finset.range N, max (z-c n) 0
      ≤ z + ∑ n ∈ Finset.range N, (a*max (x-c n) 0 + b*max (y-c n) 0) := by
        apply add_le_add le_rfl
        exact Finset.sum_le_sum (fun n _ => hinge_convex (c n) x y a b ha hb hab)
    _ = a*(x+∑ n ∈ Finset.range N, max (x-c n) 0) +
        b*(y+∑ n ∈ Finset.range N, max (y-c n) 0) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      dsimp [z]
      ring

lemma boost_partial_lower (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n)
    (N : ℕ) (t : ℝ) : ((N : ℝ)+1)*t - ∑ n ∈ Finset.range N, c n ≤ boost c t := by
  have hs := Summable.sum_le_tsum (Finset.range N)
    (fun n _ => le_max_right (t-c n) 0) (hinge_summable c hc t)
  calc
    ((N : ℝ)+1)*t - ∑ n ∈ Finset.range N, c n
      = t + ∑ n ∈ Finset.range N, (t-c n) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        ring
    _ ≤ t + ∑ n ∈ Finset.range N, max (t-c n) 0 :=
      add_le_add le_rfl (Finset.sum_le_sum (fun n _ => le_max_left _ _))
    _ ≤ boost c t := add_le_add le_rfl hs

lemma boost_ratio (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) :
    Tendsto (fun t => boost c t / t) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  obtain ⟨N,hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (max 1 (∑ n ∈ Finset.range N, c n))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hts : (∑ n ∈ Finset.range N, c n) ≤ t := (le_max_right _ _).trans ht
  apply (le_div_iff₀ (by linarith : 0 < t)).mpr
  have hlow := boost_partial_lower c hc N t
  have hb := mul_le_mul_of_nonneg_right hN.le (by linarith : 0 ≤ t)
  nlinarith

lemma hinge_integral_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Y : α → ℝ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hI : ∫⁻ x, ENNReal.ofReal (Y x) ∂μ < ∞) :
    Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal (max (Y x - (N : ℝ)) 0) ∂μ)
      atTop (𝓝 0) := by
  have hmeas (N : ℕ) : Measurable (fun x => ENNReal.ofReal (max (Y x - (N : ℝ)) 0)) :=
    ENNReal.measurable_ofReal.comp ((hY.sub measurable_const).max measurable_const)
  have hbound (N : ℕ) : (fun x => ENNReal.ofReal (max (Y x - (N : ℝ)) 0)) ≤ᵐ[μ]
      (fun x => ENNReal.ofReal (Y x)) := by
    apply Filter.Eventually.of_forall
    intro x
    exact ENNReal.ofReal_le_ofReal (max_le (sub_le_self _ (Nat.cast_nonneg _)) (hY0 x))
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ENNReal.ofReal (max (Y x-(N : ℝ)) 0))
      atTop (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨M,hM⟩ := exists_nat_gt (Y x)
    have he : (fun N : ℕ => ENNReal.ofReal (max (Y x-(N : ℝ)) 0)) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [eventually_ge_atTop M] with N hN
      have hn : Y x ≤ (N : ℝ) := hM.le.trans (Nat.cast_le.mpr hN)
      simp only [max_eq_right (sub_nonpos.mpr hn),ENNReal.ofReal_zero]
    exact tendsto_const_nhds.congr' he.symm
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (Y x)) hmeas hbound hI.ne hpoint

lemma select_thresholds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Y : α → ℝ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hI : ∫⁻ x, ENNReal.ofReal (Y x) ∂μ < ∞) (κ : ℝ) (hκ : 1 < κ) :
    ∃ c : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ c n) ∧
      ∀ n, (∫⁻ x, ENNReal.ofReal (max (Y x-c n) 0) ∂μ) ≤
        ENNReal.ofReal (κ-1) * (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) * ((2 : ℝ≥0∞)⁻¹)^(n+1) := by
  classical
  let I := ∫⁻ x, ENNReal.ofReal (Y x) ∂μ
  have each (n : ℕ) : ∃ N : ℕ, n ≤ N ∧
      (∫⁻ x, ENNReal.ofReal (max (Y x-(N : ℝ)) 0) ∂μ) ≤
        ENNReal.ofReal (κ-1)*I*((2 : ℝ≥0∞)⁻¹)^(n+1) := by
    by_cases hi0 : I = 0
    · refine ⟨n,le_rfl,?_⟩
      calc
        _ ≤ I := lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
          (max_le (sub_le_self _ (Nat.cast_nonneg _)) (hY0 x)))
        _ = 0 := hi0
        _ ≤ _ := bot_le
    · have hip : 0 < I := pos_iff_ne_zero.mpr hi0
      have hkp : 0 < ENNReal.ofReal (κ-1) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hκ)
      have hqp : 0 < (2 : ℝ≥0∞)⁻¹ := by norm_num
      have hbudget : 0 < ENNReal.ofReal (κ-1)*I*((2 : ℝ≥0∞)⁻¹)^(n+1) :=
        ENNReal.mul_pos (ENNReal.mul_pos hkp.ne' hip.ne').ne' (ENNReal.pow_pos hqp _).ne'
      have he := (hinge_integral_tendsto μ Y hY hY0 hI).eventually (gt_mem_nhds hbudget)
      obtain ⟨N,hN,hv⟩ := ((eventually_ge_atTop n).and he).exists
      exact ⟨N,hN,hv.le⟩
  choose N hN hb using each
  exact ⟨(fun n => (N n : ℝ)),(fun n => Nat.cast_le.mpr (hN n)),hb⟩

lemma geometric_budget (B : ℝ≥0∞) : ∑' n : ℕ, B*((2 : ℝ≥0∞)⁻¹)^(n+1) = B := by
  have hgeo : (1-(2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by norm_num
  calc
    (∑' n : ℕ, B*((2 : ℝ≥0∞)⁻¹)^(n+1)) =
        (B*(2 : ℝ≥0∞)⁻¹) * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹)^n := by
      simp_rw [pow_succ,mul_comm (((2 : ℝ≥0∞)⁻¹)^_) ((2 : ℝ≥0∞)⁻¹),←mul_assoc]
      rw [ENNReal.tsum_mul_left]
    _ = B := by
      rw [ENNReal.tsum_geometric,hgeo,mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞),mul_one]

lemma boost_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Y : α → ℝ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (c : ℕ → ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≤ c n) (κ : ℝ) (hκ : 1 < κ)
    (hb : ∀ n, (∫⁻ x, ENNReal.ofReal (max (Y x-c n) 0) ∂μ) ≤
      ENNReal.ofReal (κ-1)*(∫⁻ x, ENNReal.ofReal (Y x) ∂μ)*((2 : ℝ≥0∞)⁻¹)^(n+1)) :
    (∫⁻ x, ENNReal.ofReal (boost c (Y x)) ∂μ) ≤
      ENNReal.ofReal κ*(∫⁻ x, ENNReal.ofReal (Y x) ∂μ) := by
  let I := ∫⁻ x, ENNReal.ofReal (Y x) ∂μ
  have hp (x : α) : ENNReal.ofReal (boost c (Y x)) =
      ENNReal.ofReal (Y x) + ∑' n, ENNReal.ofReal (max (Y x-c n) 0) := by
    rw [boost,ENNReal.ofReal_add (hY0 x) (tsum_nonneg (fun n => le_max_right _ _)),
      ENNReal.ofReal_tsum_of_nonneg (fun n => le_max_right _ _) (hinge_summable c hc (Y x))]
  have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (max (Y x-c n) 0)) μ :=
    (ENNReal.measurable_ofReal.comp ((hY.sub measurable_const).max measurable_const)).aemeasurable
  have hYm : Measurable (fun x => ENNReal.ofReal (Y x)) := ENNReal.measurable_ofReal.comp hY
  have hco : (1 : ℝ≥0∞)+ENNReal.ofReal (κ-1) = ENNReal.ofReal κ := by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1
    ring
  calc
    _ = I + ∑' n, ∫⁻ x, ENNReal.ofReal (max (Y x-c n) 0) ∂μ := by
      simp_rw [hp]
      rw [lintegral_add_left hYm,lintegral_tsum hm]
    _ ≤ I + ∑' n : ℕ, ENNReal.ofReal (κ-1)*I*((2 : ℝ≥0∞)⁻¹)^(n+1) :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum hb)
    _ = ENNReal.ofReal κ*I := by
      rw [geometric_budget]
      calc
        I + ENNReal.ofReal (κ-1)*I = ((1 : ℝ≥0∞)+ENNReal.ofReal (κ-1))*I := by rw [add_mul,one_mul]
        _ = _ := by rw [hco]

lemma own_root : type_of% @OMA.S_arxiv_2510_16412.main := by
  intro α _ μ f hf hf0 h hh hI κ hκ
  rcases hh with ⟨hconv, hmono, hz, hgrowth⟩
  have hY0 (x : α) : 0 ≤ h (f x) := by
    rw [←hz]
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hf0 x)) (hf0 x)
  have hHmono : Monotone (fun t => h (max t 0)) := by
    intro x y hxy
    exact hmono (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max_right 0 hxy)
  have hY : Measurable (fun x => h (f x)) := by
    have he : (fun x => h (f x)) = (fun x => h (max (f x) 0)) :=
      funext (fun x => by rw [max_eq_left (hf0 x)])
    rw [he]
    exact hHmono.measurable.comp hf
  obtain ⟨c,hc,hb⟩ := select_thresholds μ (fun x => h (f x)) hY hY0 hI κ hκ
  let h' : ℝ → ℝ := fun t => boost c (h t)
  have h'conv : ConvexOn ℝ (Ici 0) h' := by
    refine ⟨hconv.1,?_⟩
    intro x hx y hy a b ha hb hab
    exact (boost_mono c hc (hconv.2 hx hy ha hb hab)).trans
      ((boost_convex c hc).2 (mem_univ _) (mem_univ _) ha hb hab)
  have h'mono : MonotoneOn h' (Ici 0) := by
    intro x hx y hy hxy
    exact boost_mono c hc (hmono hx hy hxy)
  have h'zero : h' 0 = 0 := by dsimp [h']; rw [hz,boost_zero c hc]
  have h'growth : Tendsto (fun t => h' t/t) atTop atTop := by
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hgrowth.eventually_ge_atTop B,eventually_gt_atTop (0 : ℝ)] with t ht ht0
    exact ht.trans (div_le_div_of_nonneg_right (boost_ge c (h t)) ht0.le)
  have htoph : Tendsto h atTop atTop := by
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hgrowth.eventually_ge_atTop 1,eventually_ge_atTop (max 1 B)] with t ht htB
    have ht1 : 1 ≤ t := (le_max_left _ _).trans htB
    have hth : t ≤ h t := by simpa only [one_mul] using (le_div_iff₀ (by linarith : 0 < t)).mp ht
    exact ((le_max_right _ _).trans htB).trans hth
  refine ⟨h',⟨h'conv,h'mono,h'zero,h'growth⟩,?_,?_⟩
  · exact (boost_ratio c hc).comp htoph
  · exact boost_integral μ (fun x => h (f x)) hY hY0 c hc κ hκ hb

end OwnYoung

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412.main := OwnYoung.own_root
