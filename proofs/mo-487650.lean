import OMAStatements.S_mo_487650

open Filter Set MeasureTheory Finset
open scoped Topology Interval

namespace OMASparse

lemma uniform_window (F : ℕ → ℝ → ℂ) (hf : ∀ n, Continuous (F n))
    {u v : ℝ} (huv : u < v) (hz : ∀ x ∈ Set.Ioo u v, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    ∃ l r K : ℝ, l < r ∧ Set.Icc l r ⊆ Set.Ioo u v ∧
      ∀ n x, x ∈ Set.Icc l r → ‖F n x‖ ≤ K := by
  let U := Set.Ioo u v
  have ho : IsOpen U := isOpen_Ioo
  let : BaireSpace U := ho.baireSpace
  let : Nonempty U := (Set.nonempty_Ioo.mpr huv).to_subtype
  let E (m : ℕ) : Set U := ⋂ n : ℕ, {x | ‖F n x‖ ≤ (m : ℝ)}
  have hclosed (m : ℕ) : IsClosed (E m) := by
    refine isClosed_iInter fun n => isClosed_le ?_ continuous_const
    exact ((hf n).comp continuous_subtype_val).norm
  have hcov : ⋃ m, E m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have h := (hz x.val x.property).norm
    rw [norm_zero] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_const (by norm_num : (0 : ℝ) < 1))
    let M := 1 + ∑ n ∈ Finset.range N, ‖F n x‖
    obtain ⟨m, hm⟩ := exists_nat_ge M
    refine mem_iUnion.mpr ⟨m, mem_iInter.mpr fun n => ?_⟩
    change ‖F n ↑x‖ ≤ ↑m
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun i _ => norm_nonneg (F i x)) (Finset.mem_range.mpr hn)).trans
        (by dsimp [M] at hm; linarith)
    · exact (hN n (by omega)).trans (by have := Finset.sum_nonneg (s := Finset.range N) (fun i _ => norm_nonneg (F i x)); dsimp [M] at hm; linarith)
  obtain ⟨m, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.mp (isOpen_interior (s := E m))
  have hxW : x.val ∈ W := by rw [← hWe] at hx; exact hx
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (hW.inter ho) x.val ⟨hxW, x.property⟩
  have hb (y : ℝ) (hy : y ∈ Set.Icc (x.val-e/2) (x.val+e/2)) : y ∈ Metric.ball x.val e := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨x.val-e/2, x.val+e/2, m, by linarith, fun y hy => (hball (hb y hy)).2, ?_⟩
  intro n y hy
  let z : U := ⟨y, (hball (hb y hy)).2⟩
  have hz' : z ∈ interior (E m) := by
    rw [← hWe]
    exact (hball (hb y hy)).1
  exact mem_iInter.mp (interior_subset hz') n

noncomputable def wave (a x : ℝ) : ℂ := Complex.exp (Complex.I * Complex.ofReal (a*x))
@[simp] lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
@[simp] lemma norm_wave (a x : ℝ) : ‖wave a x‖ = 1 := by simp [wave, Complex.norm_exp, Complex.mul_re]
lemma wave_add (a x y : ℝ) : wave a (x+y) = wave a x * wave a y := by
  simp [wave, mul_add, Complex.exp_add]
lemma wave_sub_freq (a b x : ℝ) : wave (a-b) x = wave a x * wave (-b) x := by
  simp [wave, sub_eq_add_neg, add_mul, Complex.exp_add, mul_add]
lemma wave_cont (a : ℝ) : Continuous (wave a) := by unfold wave; fun_prop

variable {ι : Type*}

noncomputable def fs (s : ℕ → Finset ι) (b : ι → ℝ) (c : ι → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ s n, c j * wave (b j) x

lemma fs_cont (s : ℕ → Finset ι) (b : ι → ℝ) (c : ι → ℂ) (n : ℕ) :
    Continuous (fs s b c n) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_cont _)

def Good (s : ℕ → Finset ι) (b : ι → ℝ) (c : ι → ℂ) (l r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ x ∈ Set.Icc l r, (∀ n, ‖fs s b c n x‖ ≤ K) ∧
    Tendsto (fun n => fs s b c n x) atTop (𝓝 0)

lemma good_shift {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r d a : ℝ}
    (hg : Good s b c l r) (hd : 0 ≤ d) :
    Good s b (fun i => c i * (wave (b i) d - wave a d)) l (r-d) := by
  obtain ⟨K,hK⟩ := hg
  have he (n : ℕ) (x : ℝ) : fs s b (fun i => c i * (wave (b i) d - wave a d)) n x =
      fs s b c n (x+d) - wave a d * fs s b c n x := by
    simp only [fs, Finset.mul_sum, ← Finset.sum_sub_distrib, wave_add]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨2*K, fun x hx => ?_⟩
  have h1 := hK x ⟨hx.1, by linarith [hx.2]⟩
  have h2 := hK (x+d) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [he]
  constructor
  · intro n
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_wave, one_mul]
    linarith [h1.1 n, h2.1 n]
  · simpa using h2.2.sub (tendsto_const_nhds.mul h1.2 : Tendsto (fun n => wave a d * fs s b c n x) atTop (𝓝 (wave a d * 0)))

noncomputable def box (d a : ℝ) : ℂ := (∫ t in (0:ℝ)..d, wave a t) / (d:ℂ)

lemma box_zero {d : ℝ} (hd : d ≠ 0) : box d 0 = 1 := by
  simp [box, intervalIntegral.integral_const, Complex.real_smul, hd]

lemma box_bound {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) : ‖box d a‖ ≤ 2 / (d * |a|) := by
  have h : (Complex.I * (a:ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
  have he : (∫ t in (0:ℝ)..d, wave a t) = (wave a d - 1) / (Complex.I * (a:ℂ)) := by
    simpa [wave, mul_assoc] using (integral_exp_mul_complex (a := 0) (b := d) h)
  simp only [box, he, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]
  rw [div_div, mul_comm |a| d]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [← one_add_one_eq_two] using norm_sub_le (wave a d) (1:ℂ)

lemma good_box {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r d : ℝ}
    (hg : Good s b c l r) (hd : 0 < d) :
    Good s b (fun i => c i * box d (b i)) l (r-d) := by
  obtain ⟨K,hK⟩ := hg
  refine ⟨K, fun x hx => ?_⟩
  have hb : ∀ t ∈ Ι (0:ℝ) d, x+t ∈ Set.Icc l r := by
    intro t ht
    rw [uIoc_of_le hd.le] at ht
    exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  have he (n : ℕ) : fs s b (fun i => c i * box d (b i)) n x =
      (∫ t in (0:ℝ)..d, fs s b c n (x+t)) / (d:ℂ) := by
    simp only [fs, wave_add]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [← mul_assoc, intervalIntegral.integral_const_mul, box]
      ring
    · exact fun i _ => (continuous_const.mul (continuous_const.mul (wave_cont _))).intervalIntegrable _ _
  simp only [he]
  constructor
  · intro n
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_le_iff₀ hd]
    simpa [abs_of_pos hd] using intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => (hK _ (hb t ht)).1 n)
  · have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (f := fun _ : ℝ => (0:ℂ)) (fun _ => K)
      (Eventually.of_forall fun n => ((fs_cont s b c n).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t ht => (hK _ (hb t ht)).1 n)
      intervalIntegrable_const (ae_of_all _ fun t ht => (hK _ (hb t ht)).2)
    simpa using (H.div_const (d:ℂ))

noncomputable def kill (d a t : ℝ) : ℂ := (wave t d - wave a d) / (1 - wave a d)
@[simp] lemma kill_self (d a : ℝ) : kill d a a = 0 := by simp [kill]

lemma kill_den {d a : ℝ} (hd : 0 < d) (h : d * |a| ≤ 1) :
    d * |a| / 2 ≤ ‖1 - wave a d‖ := by
  rw [norm_sub_rev, wave, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [norm_mul, Real.norm_eq_abs]
  have ha : |a*d/2| = d * |a| / 2 := by rw [abs_div, abs_mul, abs_of_pos hd]; norm_num; ring
  have hp : |a*d/2| ≤ Real.pi / 2 := by rw [ha]; linarith [Real.pi_gt_three]
  have hb := Real.mul_abs_le_abs_sin hp
  have hc : (1/2 : ℝ) ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hh := mul_le_mul_of_nonneg_right hc (abs_nonneg (a*d/2))
  rw [ha] at hh hb
  linarith

lemma kill_zero {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) (h : d * |a| ≤ 1) : kill d a 0 = 1 := by
  have hn : 1 - wave a d ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < d * |a| / 2).trans_le (kill_den hd h))
  simp [kill, hn]

lemma kill_bound {d a : ℝ} (hd : 0 < d) (ha : a ≠ 0) (h : d * |a| ≤ 1) (t : ℝ) :
    ‖kill d a t‖ ≤ 4 / (d * |a|) := by
  rw [kill, norm_div]
  have hj : 0 < d * |a| / 2 := by positivity
  calc
    _ ≤ 2 / (d * |a| / 2) := by
      apply div_le_div₀ (by norm_num) _ hj (kill_den hd h)
      simpa [← one_add_one_eq_two] using norm_sub_le (wave t d) (wave a d)
    _ = _ := by ring

lemma good_mul_const {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r : ℝ}
    (hg : Good s b c l r) (z : ℂ) : Good s b (fun i => c i * z) l r := by
  obtain ⟨K,hK⟩ := hg
  have he (n : ℕ) (x : ℝ) : fs s b (fun i => c i * z) n x = fs s b c n x * z := by
    simp only [fs, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨K*‖z‖, fun x hx => ?_⟩
  simp only [he, norm_mul]
  exact ⟨fun n => mul_le_mul_of_nonneg_right ((hK x hx).1 n) (norm_nonneg _),
    by simpa using (hK x hx).2.mul_const z⟩

lemma good_kills {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r d : ℝ}
    (hg : Good s b c l r) (hd : 0 ≤ d) (u : Finset ι) :
    Good s b (fun i => c i * ∏ k ∈ u, kill d (b k) (b i)) l (r-(u.card:ℝ)*d) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hg
  | insert a u ha ih =>
    have hh := good_mul_const (good_shift (a := b a) ih hd) ((1 - wave (b a) d)⁻¹)
    have he : (fun i => c i * ∏ k ∈ insert a u, kill d (b k) (b i)) =
        (fun i => (c i * ∏ k ∈ u, kill d (b k) (b i)) *
          (wave (b i) d - wave (b a) d) * (1 - wave (b a) d)⁻¹) := by
      funext i
      simp only [Finset.prod_insert ha, kill, div_eq_mul_inv]
      ring
    have hr : r-((insert a u).card:ℝ)*d = r-(u.card:ℝ)*d-d := by
      simp only [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, hr]
    exact hh

lemma good_boxes {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r d : ℝ}
    (hg : Good s b c l r) (hd : 0 < d) (m : ℕ) :
    Good s b (fun i => c i * (box d (b i))^m) l (r-(m:ℝ)*d) := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    have hh := good_box ih hd
    have he : (fun i => c i * (box d (b i))^(m+1)) =
        (fun i => (c i * (box d (b i))^m) * box d (b i)) := by
      funext i
      rw [pow_succ, mul_assoc]
    have hr : r-((m+1:ℕ):ℝ)*d = r-(m:ℝ)*d-d := by
      push_cast
      ring
    rw [he, hr]
    exact hh

def Thin (p : ι → Prop) (b : ι → ℝ) (α : ℝ) : Prop :=
  ∀ (s : Finset ι) (r : ℝ), 0 ≤ r → (∀ i ∈ s, p i ∧ |b i| ≤ r) → (s.card : ℝ) ≤ α*r

lemma product_bound (p : ι → Prop) (b : ι → ℝ) {α : ℝ} (h : Thin p b α)
    {D : ℝ} (hD : 0 ≤ D) (s : Finset ι) (hs : ∀ i ∈ s, p i ∧ 0 < |b i|) :
    (∏ i ∈ s, D / |b i|) ≤ Real.exp (D*α) := by
  classical
  have H (s : Finset ι) (hs : ∀ i ∈ s, p i ∧ 0 < |b i|) :
      (∏ i ∈ s, D / |b i|) ≤ (D*α)^s.card / (s.card.factorial : ℝ) := by
    induction hk : s.card using Nat.strong_induction_on generalizing s with
    | h k ih =>
      by_cases he : s.Nonempty
      · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => |b i|) he
        have hcard := h s |b i| (abs_nonneg _) (fun j hj => ⟨(hs j hj).1, hmax j hj⟩)
        have hsmall : (s.erase i).card < k := hk ▸ card_erase_lt_of_mem hi
        have hk' : (s.erase i).card + 1 = s.card := card_erase_add_one hi
        have hstep : D / |b i| ≤ D*α / (s.card : ℝ) := by
          rw [div_le_div_iff₀ (hs i hi).2 (by exact_mod_cast he.card_pos)]
          nlinarith [mul_le_mul_of_nonneg_left hcard hD]
        rw [← hk]
        conv_lhs => rw [← insert_erase hi, prod_insert (notMem_erase i s)]
        calc
          _ ≤ (D*α / (s.card : ℝ)) * ((D*α)^((s.erase i).card) / ((s.erase i).card.factorial : ℝ)) := by
            apply mul_le_mul hstep (ih _ hsmall _ (fun j hj => hs j (mem_of_mem_erase hj)) rfl)
            · exact Finset.prod_nonneg fun j hj => div_nonneg hD (abs_nonneg _)
            · exact (div_nonneg hD (abs_nonneg _)).trans hstep
          _ = _ := by rw [← hk', pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      · rw [← hk]
        simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hα := h ∅ 1 zero_le_one (by simp)
  simp at hα
  exact (H s hs).trans (Real.pow_div_factorial_le_exp _ (mul_nonneg hD hα) _)

lemma sum_bound (p : ι → Prop) (b : ι → ℝ) {α : ℝ} (h : Thin p b α) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s : Finset ι, (∀ i ∈ s, p i ∧ 0 < |b i|) →
      (∑ i ∈ s, |b i|⁻¹ ^ 2) ≤ L := by
  classical
  have H (s : Finset ι) (hs : ∀ i ∈ s, p i ∧ 0 < |b i|) :
      (∑ i ∈ s, |b i|⁻¹ ^ 2) ≤ α^2 * ∑ j ∈ Finset.range s.card, ((j : ℝ)+1)⁻¹^2 := by
    induction hk : s.card using Nat.strong_induction_on generalizing s with
    | h k ih =>
      by_cases he : s.Nonempty
      · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => |b i|) he
        have hcard := h s |b i| (abs_nonneg _) (fun j hj => ⟨(hs j hj).1, hmax j hj⟩)
        have hsmall : (s.erase i).card < k := hk ▸ card_erase_lt_of_mem hi
        have hk' : (s.erase i).card + 1 = s.card := card_erase_add_one hi
        have hstep : |b i|⁻¹ ≤ α * (s.card : ℝ)⁻¹ := by
          rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (hs i hi).2 (by exact_mod_cast he.card_pos), one_mul]
          exact hcard
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hstep 2
        rw [mul_pow, ← hk', Nat.cast_add, Nat.cast_one] at h2
        have hind := ih _ hsmall _ (fun j hj => hs j (mem_of_mem_erase hj)) rfl
        rw [← hk]
        conv_lhs => rw [← insert_erase hi, sum_insert (notMem_erase i s)]
        rw [← hk', sum_range_succ, mul_add]
        linarith
      · rw [← hk]
        simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hp : Summable (fun j : ℕ => ((j : ℝ)+1)⁻¹^2) := by
    have ht : Summable (fun j : ℕ => ((j : ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_succ, inv_pow] using (summable_nat_add_iff 1).2 ht
  refine ⟨α^2 * ∑' j : ℕ, ((j : ℝ)+1)⁻¹^2, mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => sq_nonneg _)), ?_⟩
  intro s hs
  exact (H s hs).trans (mul_le_mul_of_nonneg_left (hp.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (sq_nonneg _))

lemma decay (C : ℝ) : Tendsto (fun n : ℕ => (C * (n+1))^2 *
    (Real.exp (1/4 : ℝ) / 2)^(n+1)) atTop (𝓝 0) := by
  have hlt : Real.exp (1/2 : ℝ) / 2 < 1 := by
    have h := Real.exp_nat_mul (1/2 : ℝ) 2
    norm_num at h
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_pos (1/2 : ℝ)
    by_contra! hh
    nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ Real.exp (1/2 : ℝ) / 2) hlt).comp
    (tendsto_add_atTop_nat 1)
  have ht' : Tendsto (fun n : ℕ => (32*C^2)* (Real.exp (1/2 : ℝ)/2)^(n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ht.const_mul (32*C^2)
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) ht'
  have h := Real.pow_div_factorial_le_exp ((n+1:ℕ)/4 : ℝ) (by positivity) 2
  norm_num [Nat.factorial] at h
  have h' : ((n:ℝ)+1)^2 ≤ 32 * Real.exp (((n:ℝ)+1)/4) := by nlinarith
  have he : Real.exp (((n:ℝ)+1)/4) = Real.exp (1/4 : ℝ)^(n+1) := by
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]; ring_nf
  have H : (Real.exp (1/4 : ℝ) / 2) * Real.exp (1/4 : ℝ) = Real.exp (1/2 : ℝ) / 2 := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  rw [← H, mul_pow, mul_pow]
  rw [he] at h'
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (sq_nonneg C))
      (show 0 ≤ (Real.exp (1/4 : ℝ) / 2) ^ (n+1) by positivity)]

set_option maxHeartbeats 800000 in
lemma isolate {s : ℕ → Finset ι} {b : ι → ℝ} {c : ι → ℂ} {l r C K : ℝ} (p : ι → Prop) (j : ι)
    (hg : Good s b c l r) (hC : 0 < C) (hw : 13/C ≤ r-l)
    (hj : b j = 0) (hb : ∀ i, p i → b i ≠ 0) (hsj : ∀ᶠ n in atTop, j ∈ s n)
    (hc : ∀ i, ‖c i‖ ≤ K) (hK : 0 ≤ K) (hsupp : ∀ i, i ≠ j → ¬ p i → c i = 0)
    (hfin : ∀ R : ℝ, ∃ u : Finset ι, ∀ i, |b i| ≤ R → i ∈ u)
    (hthin : Thin p b (1/(16*C))) : c j = 0 := by
  classical
  obtain ⟨L,hL,hL'⟩ := sum_bound p b hthin
  have hmain (n : ℕ) : ‖c j‖ ≤ K * L * ((C*(n+1))^2 * (Real.exp (1/4 : ℝ) / 2)^(n+1)) := by
    let R : ℝ := C * ((n:ℝ)+1)
    let d : ℝ := 1/R
    have hR : 0 < R := by dsimp [R]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨U,hU⟩ := hfin R
    let u := U.filter (fun i => p i ∧ |b i| ≤ R)
    have hu (i : ι) (hi : i ∈ u) : p i ∧ |b i| ≤ R := (mem_filter.mp hi).2
    have hu' (i : ι) (hi : i ∈ u) : p i ∧ 0 < |b i| := ⟨(hu i hi).1, abs_pos.mpr (hb i (hu i hi).1)⟩
    have hsmall (i : ι) (hi : i ∈ u) : d * |b i| ≤ 1 := by
      dsimp [d]
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hR, one_mul]
      exact (hu i hi).2
    have halg : (4*R)*(1/(16*C)) = ((n:ℝ)+1)/4 := by dsimp [R]; field_simp; ring
    have hcard : (u.card:ℝ) ≤ (n:ℝ)+1 := by
      have hh := hthin u R hR.le hu
      have hh' : (1/(16*C))*R = ((n:ℝ)+1)/16 := by dsimp [R]; field_simp
      rw [hh'] at hh
      linarith
    let f (i : ι) := (c i * ∏ k ∈ u, kill d (b k) (b i)) * box (4*d) (b i)^(n+3)
    obtain ⟨M,hM⟩ : Good s b f l (r-(u.card:ℝ)*d - ((n+3:ℕ):ℝ)*(4*d)) :=
      good_boxes (good_kills hg hd.le u) (by positivity) (n+3)
    have hwid : l ≤ r-(u.card:ℝ)*d - ((n+3:ℕ):ℝ)*(4*d) := by
      have hh : (u.card:ℝ)*d + ((n+3:ℕ):ℝ)*(4*d) ≤ 13/C := by
        dsimp [d]
        have hh1 : (u.card:ℝ) + ((n+3:ℕ):ℝ)*4 ≤ 13 * ((n:ℝ)+1) := by
          push_cast; linarith
        calc
          _ = ((u.card:ℝ) + ((n+3:ℕ):ℝ)*4) / R := by ring
          _ ≤ (13*((n:ℝ)+1))/R := div_le_div_of_nonneg_right hh1 hR.le
          _ = _ := by dsimp [R]; field_simp
      linarith
    have hlim := (hM l ⟨le_rfl, hwid⟩).2
    have hval : f j = c j := by
      simp only [f, hj, box_zero (show 4*d ≠ 0 by positivity), one_pow, mul_one]
      rw [Finset.prod_eq_one (fun i hi => kill_zero hd (hb i (hu i hi).1) (hsmall i hi)), mul_one]
    have hkill (i : ι) (hi : p i) (hi' : |b i| ≤ R) : f i = 0 := by
      have hm : i ∈ u := mem_filter.mpr ⟨hU i hi', hi, hi'⟩
      have hz : (∏ k ∈ u, kill d (b k) (b i)) = 0 := Finset.prod_eq_zero hm (kill_self d (b i))
      simp [f, hz]
    have hpb (i : ι) : ‖∏ k ∈ u, kill d (b k) (b i)‖ ≤ Real.exp (((n:ℝ)+1)/4) := by
      rw [← halg, norm_prod]
      refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k hk => ?_)).trans
        (product_bound p b hthin (show 0 ≤ 4*R by positivity) u hu')
      have hdiv : 4 / (d * |b k|) = (4*R) / |b k| := by
        dsimp [d]; field_simp [hR.ne', (hu' k hk).2.ne']
      exact (kill_bound hd (hb k (hu k hk).1) (hsmall k hk) (b i)).trans_eq hdiv
    let ρ := Real.exp (1/4 : ℝ)/2
    have hfb (i : ι) (hi : p i) (hfar : R < |b i|) :
        ‖f i‖ ≤ K * (R^2 * ρ^(n+1)) * |b i|⁻¹^2 := by
      have he : 2 / (4*d*|b i|) = (1/2) * (R/|b i|) := by
        dsimp [d]; field_simp [hR.ne', (hR.trans hfar).ne']; ring
      have hx : 0 ≤ R/|b i| := by positivity
      have hy : R/|b i| ≤ 1 := (div_le_one (hR.trans hfar)).2 hfar.le
      have hpow : ‖box (4*d) (b i)‖^(n+3) ≤ (1/2:ℝ)^(n+1) * (R / |b i|)^2 := by
        have H := box_bound (show 0 < 4*d by positivity) (hb i hi)
        rw [he] at H
        refine (pow_le_pow_left₀ (norm_nonneg _) H _).trans ?_
        rw [show n+3 = (n+1)+2 by omega, pow_add]
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (by linarith : (1/2)*(R/|b i|) ≤ 1/2) _
        · exact pow_le_pow_left₀ (by positivity) (by linarith : (1/2)*(R/|b i|) ≤ R/|b i|) _
        · positivity
        · positivity
      have hex : Real.exp (((n:ℝ)+1)/4) = Real.exp (1/4 : ℝ)^(n+1) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      calc
        ‖f i‖ ≤ K * Real.exp (((n:ℝ)+1)/4) * ((1/2:ℝ)^(n+1) * (R/|b i|)^2) := by
          simp only [f, norm_mul, norm_pow]
          exact mul_le_mul (mul_le_mul (hc i) (hpb i) (norm_nonneg _) hK) hpow
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg hK (Real.exp_pos _).le)
        _ = _ := by
          dsimp only [ρ]
          rw [hex]
          simp only [div_eq_mul_inv, mul_pow, one_mul]
          ring
    have hsum : ∀ᶠ m in atTop, ‖fs s b f m l - c j‖ ≤ K * L * (R^2 * ρ^(n+1)) := by
      filter_upwards [hsj] with m hm
      let v := (s m).filter (fun i => p i ∧ R < |b i|)
      have hv (i : ι) (hi : i ∈ v) : p i ∧ R < |b i| := (mem_filter.mp hi).2
      have hjv : j ∉ v := by intro h; exact hb j (hv j h).1 hj
      have hsplit : fs s b f m l = c j + ∑ i ∈ v, f i * wave (b i) l := by
        rw [fs, ← Finset.sum_erase_add _ _ hm, add_comm, hval, hj, wave_zero, mul_one]
        congr 1
        symm
        refine Finset.sum_subset (fun i hi => mem_erase.mpr ⟨fun h : i = j => hjv (h ▸ hi), (mem_filter.mp hi).1⟩) ?_
        intro i hi hiv
        have hij := (mem_erase.mp hi).1
        by_cases hip : p i
        · have hle : |b i| ≤ R := by
            by_contra! hn
            exact hiv (mem_filter.mpr ⟨(mem_erase.mp hi).2, hip, hn⟩)
          simp [hkill i hip hle]
        · simp [f, hsupp i hij hip]
      rw [hsplit, add_sub_cancel_left]
      calc
        _ ≤ ∑ i ∈ v, ‖f i * wave (b i) l‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ v, K * (R^2 * ρ^(n+1)) * |b i|⁻¹^2 := by
          apply Finset.sum_le_sum
          intro i hi
          simpa using hfb i (hv i hi).1 (hv i hi).2
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          have H := mul_le_mul_of_nonneg_left (hL' v (fun i hi => ⟨(hv i hi).1, hR.trans (hv i hi).2⟩))
              (show 0 ≤ K * (R^2 * ρ^(n+1)) by positivity)
          simpa only [mul_right_comm] using H
    simpa [R, ρ] using le_of_tendsto (hlim.sub_const (c j)).norm hsum
  have hlim := (decay C).const_mul (K*L)
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hlim)
    (Eventually.of_forall hmain)) (norm_nonneg _))

noncomputable def cutEmb {A : Set ℝ} {r : ℝ} (h : (A ∩ Set.Icc (-r) r).Finite) :
    (↥h.toFinset) ↪ A :=
  ⟨fun a => ⟨a.val, ((Set.Finite.mem_toFinset h).mp a.property).1⟩,
    fun _ _ e => Subtype.ext (congrArg (fun z : A => z.val) e)⟩

noncomputable def cut {A : Set ℝ} (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite) (r : ℝ) : Finset A :=
  (hfin r).toFinset.attach.map (cutEmb (hfin r))

lemma mem_cut {A : Set ℝ} (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite) (r : ℝ) (i : A) :
    i ∈ cut hfin r ↔ |i.val| ≤ r := by
  simp only [cut, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨a,ha⟩
    have h := ((Set.Finite.mem_toFinset (hfin r)).mp a.property).2
    rw [← ha]
    exact abs_le.mpr h
  · intro hi
    have h : i.val ∈ (hfin r).toFinset := (Set.Finite.mem_toFinset _).mpr ⟨i.property, abs_le.mp hi⟩
    exact ⟨⟨i.val,h⟩,rfl⟩

lemma cut_sum {A : Set ℝ} (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite) (c : A → ℂ)
    (j : A) (r x : ℝ) :
    (∑ i ∈ cut hfin r, c i * wave (i.val-j.val) x) =
      OMA.S_mo_487650.symmetricSum c r x (hfin r) * wave (-j.val) x := by
  rw [cut, Finset.sum_map, OMA.S_mo_487650.symmetricSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change c (cutEmb (hfin r) i) * wave (i.val-j.val) x =
    (c (cutEmb (hfin r) i) * wave i.val x) * wave (-j.val) x
  rw [wave_sub_freq, mul_assoc]

lemma thin_main {A : Set ℝ} (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite)
    (hd : limsup (fun r : ℝ => (↑(((A ∩ Set.Icc (-r) r).ncard : ℝ) / (2*r)) : EReal)) atTop = 0)
    (j : A) {α : ℝ} (hα : 0 < α) :
    ∃ T : ℝ, 0 < T ∧ Thin (fun i : A => T ≤ |i.val-j.val|) (fun i : A => i.val-j.val) α := by
  have hlim : ∀ᶠ r : ℝ in atTop, (↑(((A ∩ Set.Icc (-r) r).ncard : ℝ) / (2*r)) : EReal) < ((α/4:ℝ):EReal) := by
    apply eventually_lt_of_limsup_lt
    · rw [hd, EReal.coe_pos]; positivity
    · exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  let T := max 1 (max N |j.val|)
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨T, by linarith, fun s r hr hs => ?_⟩
  by_cases hem : s.Nonempty
  · obtain ⟨i,hi⟩ := hem
    have hrT : T ≤ r := (hs i hi).1.trans (hs i hi).2
    have hj : |j.val| ≤ r := (le_max_right N _).trans ((le_max_right 1 _).trans hrT)
    have hNr : N ≤ r := (le_max_left _ _).trans ((le_max_right 1 _).trans hrT)
    let R := r + |j.val|
    have hrR : r ≤ R := by dsimp [R]; linarith [abs_nonneg j.val]
    have hR : 0 < R := by linarith
    have hRR : R ≤ 2*r := by dsimp [R]; linarith
    have hcnt := EReal.coe_lt_coe_iff.mp (hN R (hNr.trans hrR))
    have hnum := (div_lt_iff₀ (show 0 < 2*R by positivity)).mp hcnt
    have hc : s.card ≤ (A ∩ Set.Icc (-R) R).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (hfin R)]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro i hi
      apply (Set.Finite.mem_toFinset (hfin R)).mpr
      refine ⟨i.property, abs_le.mp ?_⟩
      calc
        |i.val| = |i.val-j.val+j.val| := by ring_nf
        _ ≤ |i.val-j.val| + |j.val| := abs_add_le _ _
        _ ≤ R := add_le_add (hs i hi).2 le_rfl
    have hc' : (s.card : ℝ) ≤ _ := Nat.cast_le.mpr hc
    nlinarith [mul_le_mul_of_nonneg_left hRR hα.le]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem, mul_nonneg hα.le hr]

lemma local_fin {A : Set ℝ} (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite) (j : A)
    (R : ℝ) : ∃ u : Finset A, ∀ i : A, |i.val-j.val| ≤ R → i ∈ u := by
  refine ⟨cut hfin (R+|j.val|), fun i hi => (mem_cut ..).2 ?_⟩
  calc
    |i.val| = |i.val-j.val+j.val| := by ring_nf
    _ ≤ |i.val-j.val| + |j.val| := abs_add_le _ _
    _ ≤ _ := add_le_add hi le_rfl

end OMASparse

open OMASparse

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_487650.main := by
  classical
  intro A hfin hd c hc hw j
  obtain ⟨I,hI,hnt,hz⟩ := hw
  obtain ⟨a,ha,z,hz',haz⟩ := hnt.exists_lt
  let s (n : ℕ) := cut hfin n
  let b (i : A) := i.val-j.val
  have hbj : b j = 0 := sub_self _
  have hb (i : A) (hi : i ≠ j) : b i ≠ 0 := fun h => hi (Subtype.ext (sub_eq_zero.mp h))
  have hF : ∀ x ∈ Set.Ioo a z, Tendsto (fun n => fs s b c n x) atTop (𝓝 0) := by
    intro x hx
    have h := (hz x (hI.out ha hz' ⟨hx.1.le,hx.2.le⟩)).comp tendsto_natCast_atTop_atTop
    have he (n : ℕ) : fs s b c n x = OMA.S_mo_487650.symmetricSum c n x (hfin n) * wave (-j.val) x :=
      cut_sum hfin c j n x
    simpa only [he, zero_mul, Function.comp_apply] using h.mul_const (wave (-j.val) x)
  obtain ⟨l,r,M,hlr,hsub,hM⟩ := uniform_window (fs s b c) (fs_cont s b c) haz hF
  have hg : Good s b c l r := ⟨M, fun x hx => ⟨fun n => hM n x hx, hF x (hsub hx)⟩⟩
  let C := 32/(r-l)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T,hT,hthin⟩ := thin_main hfin hd j (show 0 < 1/(16*C) by positivity)
  let p (i : A) := T ≤ |b i|
  obtain ⟨U,hU⟩ := local_fin hfin j T
  let u := U.filter (fun i => i ≠ j ∧ |b i| < T)
  have hu (i : A) (hi : i ∈ u) : i ≠ j ∧ |b i| < T := (mem_filter.mp hi).2
  let d := min (1/T) ((r-l)/(4*((u.card:ℝ)+1)))
  have hd' : 0 < d := by dsimp [d]; exact lt_min (by positivity) (by positivity)
  have hwidth : (u.card:ℝ)*d ≤ (r-l)/4 := by
    have hh : d ≤ (r-l)/(4*((u.card:ℝ)+1)) := min_le_right _ _
    have hn : 0 ≤ (u.card:ℝ) := Nat.cast_nonneg _
    have h1 := (le_div_iff₀ (show 0 < 4*((u.card:ℝ)+1) by positivity)).mp hh
    nlinarith
  have hsmall (i : A) (hi : i ∈ u) : d * |b i| ≤ 1 := by
    have hh : d ≤ 1/T := min_le_left _ _
    have h1 := (le_div_iff₀ hT).mp hh
    exact (mul_le_mul_of_nonneg_left (hu i hi).2.le hd'.le).trans h1
  let f (i : A) := c i * ∏ k ∈ u, kill d (b k) (b i)
  have hf : Good s b f l (r-(u.card:ℝ)*d) := good_kills hg hd'.le u
  have hfval : f j = c j := by
    simp only [f, hbj]
    rw [Finset.prod_eq_one (fun i hi => kill_zero hd' (hb i (hu i hi).1) (hsmall i hi)), mul_one]
  have hfsupp (i : A) (hij : i ≠ j) (hpi : ¬ p i) : f i = 0 := by
    have hi : |b i| < T := lt_of_not_ge hpi
    have hiu : i ∈ u := mem_filter.mpr ⟨hU i hi.le,hij,hi⟩
    have h0 : (∏ k ∈ u, kill d (b k) (b i)) = 0 := Finset.prod_eq_zero hiu (kill_self d (b i))
    simp [f,h0]
  let K := 1 + ∑' i : A, ‖c i‖ ^ (2 : ℕ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc' (i : A) : ‖c i‖ ≤ K := by
    have h := hc.le_tsum i (fun k _ => sq_nonneg _)
    dsimp [K]
    nlinarith [sq_nonneg (‖c i‖-1/2)]
  let K' := K * ∏ k ∈ u, 4/(d*|b k|)
  have hK' : 0 ≤ K' := mul_nonneg hK (Finset.prod_nonneg fun _ _ => by positivity)
  have hfbd (i : A) : ‖f i‖ ≤ K' := by
    simp only [f,norm_mul,norm_prod]
    exact mul_le_mul (hc' i) (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun k hk => kill_bound hd' (hb k (hu k hk).1) (hsmall k hk) _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hK
  have hsj : ∀ᶠ n in atTop, j ∈ s n := by
    obtain ⟨N,hN⟩ := exists_nat_ge |j.val|
    exact eventually_atTop.mpr ⟨N, fun n hn => (mem_cut ..).2 (hN.trans (Nat.cast_le.mpr hn))⟩
  have hwindow : 13/C ≤ (r-(u.card:ℝ)*d)-l := by
    have h1 : 13/C = (13/32)*(r-l) := by dsimp [C]; field_simp
    rw [h1]; linarith
  have hbp (i : A) (hi : p i) : b i ≠ 0 := by
    intro h; have hp : T ≤ |b i| := hi; rw [h, abs_zero] at hp; linarith
  have hzero := isolate p j hf hC hwindow hbj hbp hsj hfbd hK' hfsupp (local_fin hfin j) hthin
  rwa [hfval] at hzero