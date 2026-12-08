import OMAStatements.S_mo_172499

open Set MeasureTheory intervalIntegral

namespace OMA.S_mo_172499

lemma budget_zero_mem : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
lemma budget_one_mem : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩

lemma budget_int {g : ℝ → ℝ → ℝ} (hg : Allocation g) {a b y : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (hy : y ∈ unitInterval) :
    IntervalIntegrable (fun t => g t y) volume a b := by
  exact ((hg.2.2 y hy).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma budget_int_swap {g : ℝ → ℝ → ℝ} (hg : Allocation g) {a b x : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (hx : x ∈ unitInterval) :
    IntervalIntegrable (fun t => g x t) volume a b := by
  have hs := uIcc_subset_Icc ha hb
  apply AntitoneOn.intervalIntegrable
  intro s hs' t ht' hst
  change g x t ≤ g x s
  rw [hg.2.1 x hx s (hs hs'), hg.2.1 x hx t (hs ht')]
  exact neg_le_neg (hg.2.2 x hx (hs hs') (hs ht') hst)

abbrev BudgetEq (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
    (x-y) * g x y = (∫ t in 0..x, g t y) - (∫ t in 0..y, g x t) +
      payment g x 0 + payment g y 0

lemma budget_pair {g : ℝ → ℝ → ℝ} (hg : Allocation g) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    payment g x y + payment g y x - payment g x 0 - payment g y 0 =
      (x-y) * g x y - ((∫ t in 0..x, g t y) - (∫ t in 0..y, g x t) +
        payment g x 0 + payment g y 0) := by
  have hi : (∫ t in 0..y, g t x) = -(∫ t in 0..y, g x t) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr_Ioo_of_le hy.1
    intro t ht
    exact hg.2.1 t ⟨ht.1.le, ht.2.le.trans hy.2⟩ x hx
  unfold payment
  rw [hi, hg.2.1 y hy x hx]
  ring

lemma budget_iff {g : ℝ → ℝ → ℝ} (hg : Allocation g) : Balanced g ↔ BudgetEq g := by
  have hp (y : ℝ) : payment g 0 y = 0 := by simp [payment]
  constructor
  · rintro ⟨a,b,h⟩ x hx y hy
    have hxy := h x hx y hy
    have hx0 := h x hx 0 budget_zero_mem
    have h0y := h 0 budget_zero_mem y hy
    have h00 := h 0 budget_zero_mem 0 budget_zero_mem
    simp only [hp] at hx0 h0y h00
    linarith only [budget_pair hg hx hy, hxy, hx0, h0y, h00]
  · intro h
    refine ⟨fun y => -payment g y 0, fun x => -payment g x 0, ?_⟩
    intro x hx y hy
    linarith only [budget_pair hg hx hy, h x hx y hy]

abbrev budgetResidual (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  g x y - g x 0 - g 1 y + g 1 0

lemma budget_residual_left {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (∫ t in x..1, budgetResidual g t y) =
      (∫ t in 0..1, g t y) - (∫ t in 0..x, g t y) -
      ((∫ t in 0..1, g t 0) - (∫ t in 0..x, g t 0)) - (1-x) * (g 1 y - g 1 0) := by
  have h1 := budget_int hg hx budget_one_mem hy
  have h0 := budget_int hg hx budget_one_mem budget_zero_mem
  have ha := integral_add_adjacent_intervals (budget_int hg budget_zero_mem hx hy) h1
  have hb := integral_add_adjacent_intervals (budget_int hg budget_zero_mem hx budget_zero_mem) h0
  calc
    _ = ∫ t in x..1, (g t y - g t 0) - (g 1 y - g 1 0) := by
      apply integral_congr
      intro t _
      dsimp [budgetResidual]
      ring
    _ = _ := by
      rw [integral_sub (h1.sub h0) intervalIntegrable_const, integral_sub h1 h0,
        intervalIntegral.integral_const, smul_eq_mul]
      linarith only [ha,hb]

lemma budget_residual_right {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (∫ t in 0..y, budgetResidual g x t) =
      (∫ t in 0..y, g x t) - (∫ t in 0..y, g 1 t) - y * (g x 0 - g 1 0) := by
  have hx' := budget_int_swap hg budget_zero_mem hy hx
  have h1 := budget_int_swap hg budget_zero_mem hy budget_one_mem
  calc
    _ = ∫ t in 0..y, (g x t - g 1 t) - (g x 0 - g 1 0) := by
      apply integral_congr
      intro t _
      dsimp [budgetResidual]
      ring
    _ = _ := by
      rw [integral_sub (hx'.sub h1) intervalIntegrable_const, integral_sub hx' h1,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]

lemma budget_residual_eq {g : ℝ → ℝ → ℝ} (hg : Allocation g) (he : BudgetEq g)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (x-y) * budgetResidual g x y =
      -(∫ t in x..1, budgetResidual g t y) - (∫ t in 0..y, budgetResidual g x t) := by
  have eq1 := he x hx y hy
  have eq2 := he x hx 0 budget_zero_mem
  have eq3 := he 1 budget_one_mem y hy
  have eq4 := he 1 budget_one_mem 0 budget_zero_mem
  simp only [sub_zero, one_mul, integral_same] at eq2 eq4
  rw [budget_residual_left hg hx hy, budget_residual_right hg hx hy]
  dsimp [budgetResidual]
  linear_combination eq1 - eq2 - eq3 + eq4

lemma budget_exp_est {f : ℝ → ℝ} {a b W c d : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hw : 0 ≤ W) (hc : c ≠ 0)
    (hb : ∀ t ∈ Icc a b, |f t| ≤ W * Real.exp (c*t+d)) :
    |∫ t in a..b, f t| ≤ W / |c| * Real.exp (max (c*a+d) (c*b+d)) := by
  have hcont : Continuous (fun t => W * Real.exp (c*t+d)) := by fun_prop
  have hcalc : (∫ t in a..b, W * Real.exp (c*t+d)) =
      W / c * (Real.exp (c*b+d) - Real.exp (c*a+d)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_comp_mul_add Real.exp hc d, integral_exp, smul_eq_mul]
    rw [div_eq_mul_inv, mul_assoc]
  calc
    _ ≤ ∫ t in a..b, |f t| := abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, W * Real.exp (c*t+d) :=
      integral_mono_on hab hi.abs (hcont.intervalIntegrable _ _) hb
    _ ≤ _ := by
      rw [hcalc]
      rcases lt_or_gt_of_ne hc with h | h
      · have harg : c*b+d ≤ c*a+d := add_le_add (mul_le_mul_of_nonpos_left hab h.le) le_rfl
        rw [abs_of_neg h, max_eq_left harg]
        have he : W / c * (Real.exp (c*b+d) - Real.exp (c*a+d)) =
            W / (-c) * (Real.exp (c*a+d) - Real.exp (c*b+d)) := by
          rw [div_neg]
          ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
          (div_nonneg hw (neg_nonneg.mpr h.le))
      · have harg : c*a+d ≤ c*b+d := add_le_add (mul_le_mul_of_nonneg_left hab h.le) le_rfl
        rw [abs_of_pos h, max_eq_right harg]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hw h.le)

lemma budget_volterra (h : ℝ → ℝ → ℝ) (C : ℝ)
    (hC : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |h x y| ≤ C)
    (hint₁ : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, IntervalIntegrable (fun t => h t y) volume x 1)
    (hint₂ : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, IntervalIntegrable (h x) volume 0 y)
    (he : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval,
      (x-y) * h x y = -(∫ t in x..1, h t y) - ∫ t in 0..y, h x t)
    {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) (hvu : v < u) : h u v = 0 := by
  let δ := u-v
  have hd : 0 < δ := sub_pos.mpr hvu
  let k : ℝ := 4 / δ
  have hk : 0 < k := div_pos (by norm_num) hd
  let e (x y : ℝ) := Real.exp (k*(1-x+y))
  let R : Set ℝ := {z | ∃ x ∈ unitInterval, ∃ y ∈ unitInterval, δ ≤ x-y ∧ z = |h x y| / e x y}
  let W := sSup R
  have hr {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hdxy : δ ≤ x-y) :
      |h x y| / e x y ∈ R := ⟨x,hx,y,hy,hdxy,rfl⟩
  have hne : R.Nonempty := ⟨_, hr hu hv le_rfl⟩
  have hpos (x y : ℝ) : 0 < e x y := Real.exp_pos _
  have hb : BddAbove R := by
    use C
    rintro z ⟨x,hx,y,hy,_,rfl⟩
    have he₁ : 1 ≤ e x y := by
      dsimp [e]
      exact Real.one_le_exp (mul_nonneg hk.le (by linarith only [hx.2,hy.1]))
    exact (div_le_self (abs_nonneg _) he₁).trans (hC x hx y hy)
  have hw : 0 ≤ W := (div_nonneg (abs_nonneg _) (hpos u v).le).trans (le_csSup hb (hr hu hv le_rfl))
  have hbound {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hdxy : δ ≤ x-y) :
      |h x y| ≤ W * e x y := (div_le_iff₀ (hpos x y)).mp (le_csSup hb (hr hx hy hdxy))
  have hW : W ≤ W/2 := by
    apply csSup_le hne
    rintro z ⟨x,hx,y,hy,hdxy,rfl⟩
    have i₁ : |∫ t in x..1, h t y| ≤ W / k * e x y := by
      have hlin (t : ℝ) : -k*t+(k*(1+y)) = k*(1-t+y) := by ring
      have harg : -k*1+k*(1+y) ≤ -k*x+k*(1+y) :=
        add_le_add (mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr hk.le)) le_rfl
      have hi := budget_exp_est hx.2 (hint₁ x hx y hy) hw (neg_ne_zero.mpr hk.ne')
        (d := k*(1+y)) (fun t ht => by
          rw [hlin]
          exact hbound ⟨hx.1.trans ht.1,ht.2⟩ hy (by linarith only [hdxy,ht.1]))
      rwa [abs_neg, abs_of_pos hk, max_eq_left harg, hlin] at hi
    have i₂ : |∫ t in 0..y, h x t| ≤ W / k * e x y := by
      have hlin (t : ℝ) : k*t+k*(1-x) = k*(1-x+t) := by ring
      have harg : k*0+k*(1-x) ≤ k*y+k*(1-x) :=
        add_le_add (mul_le_mul_of_nonneg_left hy.1 hk.le) le_rfl
      have hi := budget_exp_est hy.1 (hint₂ x hx y hy) hw hk.ne'
        (d := k*(1-x)) (fun t ht => by
          rw [hlin]
          exact hbound hx ⟨ht.1,ht.2.trans hy.2⟩ (by linarith only [hdxy,ht.2]))
      rwa [abs_of_pos hk, max_eq_right harg, hlin] at hi
    have habs : (x-y) * |h x y| ≤ W / k * e x y + W / k * e x y := by
      calc
        _ = |(x-y) * h x y| := by rw [abs_mul, abs_of_pos (hd.trans_le hdxy)]
        _ ≤ |∫ t in x..1, h t y| + |∫ t in 0..y, h x t| := by
          rw [he x hx y hy]
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le (-(∫ t in x..1, h t y)) (-(∫ t in 0..y, h x t)))
        _ ≤ _ := add_le_add i₁ i₂
    have hdiv : W / k = W * δ / 4 := by
      dsimp [k]
      rw [div_div_eq_mul_div]
    apply (div_le_iff₀ (hpos x y)).2
    apply le_of_mul_le_mul_left ?_ hd
    calc
      δ * |h x y| ≤ (x-y) * |h x y| := mul_le_mul_of_nonneg_right hdxy (abs_nonneg _)
      _ ≤ _ := habs
      _ = δ * (W/2 * e x y) := by rw [hdiv]; ring
  have hwz : W = 0 := by linarith only [hw,hW]
  have hh := hbound hu hv le_rfl
  rw [hwz, zero_mul, abs_nonpos_iff] at hh
  exact hh

lemma budget_separate {g : ℝ → ℝ → ℝ} (hg : Allocation g) (he : BudgetEq g) :
    ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0 := by
  have hc : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |budgetResidual g x y| ≤ 2 := by
    intro x hx y hy
    have h₁ := abs_le.mp (hg.1 x hx y hy)
    have h₂ := abs_le.mp (hg.1 x hx 0 budget_zero_mem)
    have h₃ := abs_le.mp (hg.1 1 budget_one_mem y hy)
    have h₄ := abs_le.mp (hg.1 1 budget_one_mem 0 budget_zero_mem)
    apply abs_le.mpr
    dsimp [budgetResidual]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]
  have h₁ (x : ℝ) (hx : x ∈ unitInterval) (y : ℝ) (hy : y ∈ unitInterval) :
      IntervalIntegrable (fun t => budgetResidual g t y) volume x 1 :=
    (((budget_int hg hx budget_one_mem hy).sub
      (budget_int hg hx budget_one_mem budget_zero_mem)).sub intervalIntegrable_const).add
      intervalIntegrable_const
  have h₂ (x : ℝ) (hx : x ∈ unitInterval) (y : ℝ) (hy : y ∈ unitInterval) :
      IntervalIntegrable (fun t => budgetResidual g x t) volume 0 y :=
    (((budget_int_swap hg budget_zero_mem hy hx).sub intervalIntegrable_const).sub
      (budget_int_swap hg budget_zero_mem hy budget_one_mem)).add intervalIntegrable_const
  intro x hx y hy hxy
  have h := budget_volterra (budgetResidual g) 2 hc h₁ h₂
    (fun _ hs _ ht => budget_residual_eq hg he hs ht) hx hy hxy
  dsimp [budgetResidual] at h
  linarith only [h]

lemma budget_profile_error {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    (hs : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0)
    {x y : ℝ} (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hyx : y ≤ x) :
    payment g x y + payment g y x - payment g x 0 - payment g y 0 =
      2 * ((∫ t in 0..y, g t 0) - (∫ t in 0..y, (g 1 0 - g 1 t))) := by
  let A (t : ℝ) := g t 0
  let B (t : ℝ) := g 1 0 - g 1 t
  have hB : IntervalIntegrable B volume 0 y :=
    intervalIntegrable_const.sub (budget_int_swap hg budget_zero_mem hy budget_one_mem)
  have hlo : (∫ t in 0..y, g t y) = (∫ t in 0..y, B t) - y * A y := by
    calc
      _ = ∫ t in 0..y, B t - A y := by
        apply integral_congr_Ioo_of_le hy.1
        intro t ht
        change g t y = B t - A y
        have ht' : t ∈ unitInterval := ⟨ht.1.le,ht.2.le.trans hy.2⟩
        rw [hg.2.1 t ht' y hy, hs y hy t ht' ht.2]
        dsimp [A,B]
        ring
      _ = _ := by
        rw [integral_sub hB intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hhi : (∫ t in y..x, g t y) = (∫ t in y..x, A t) - (x-y) * B y := by
    calc
      _ = ∫ t in y..x, A t - B y := by
        apply integral_congr_Ioo_of_le hyx
        intro t ht
        change g t y = A t - B y
        rw [hs t ⟨hy.1.trans ht.1.le,ht.2.le.trans hx.2⟩ y hy ht.1]
        dsimp [A,B]
        ring
      _ = _ := by
        rw [integral_sub (budget_int hg hy hx budget_zero_mem) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
  have hvert : (∫ t in 0..y, g x t) = y * A x - (∫ t in 0..y, B t) := by
    calc
      _ = ∫ t in 0..y, A x - B t := by
        apply integral_congr_Ioo_of_le hy.1
        intro t ht
        change g x t = A x - B t
        rw [hs x hx t ⟨ht.1.le,ht.2.le.trans hy.2⟩ (ht.2.trans_le hyx)]
        dsimp [A,B]
        ring
      _ = _ := by
        rw [integral_sub intervalIntegrable_const hB, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hsplit := integral_add_adjacent_intervals (budget_int hg budget_zero_mem hy hy) (budget_int hg hy hx hy)
  have hsplitA : (∫ t in 0..y, A t) + (∫ t in y..x, A t) = (∫ t in 0..x, A t) :=
    integral_add_adjacent_intervals (budget_int hg budget_zero_mem hy budget_zero_mem)
      (budget_int hg hy hx budget_zero_mem)
  have hmul : (x-y) * g x y = (x-y) * (A x - B y) := by
    rcases hyx.lt_or_eq with h | rfl
    · rw [hs x hx y hy h]
      dsimp [A,B]
      ring
    · simp
  rw [budget_pair hg hx hy, hmul]
  change (x-y) * (A x - B y) - ((∫ t in 0..x, g t y) - (∫ t in 0..y, g x t) +
    (x * A x - ∫ t in 0..x, A t) + (y * A y - ∫ t in 0..y, A t)) =
      2 * ((∫ t in 0..y, A t) - (∫ t in 0..y, B t))
  linear_combination hsplit - hlo - hhi + hvert - hsplitA

lemma budget_profiles {g : ℝ → ℝ → ℝ} (hg : Allocation g)
    (hs : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0) :
    BudgetEq g ↔ ∀ x ∈ unitInterval, (∫ t in 0..x, g t 0) = ∫ t in 0..x, (g 1 0 - g 1 t) := by
  constructor
  · intro he x hx
    linarith only [budget_profile_error hg hs hx hx le_rfl, budget_pair hg hx hx, he x hx x hx]
  · intro hp x hx y hy
    have hh : payment g x y + payment g y x - payment g x 0 - payment g y 0 = 0 := by
      by_cases h : y ≤ x
      · linarith only [budget_profile_error hg hs hx hy h, hp y hy]
      · linarith only [budget_profile_error hg hs hy hx (le_of_lt (lt_of_not_ge h)), hp x hx]
    linarith only [budget_pair hg hx hy, hh]

end OMA.S_mo_172499

open OMA.S_mo_172499 in
theorem OMA.solution : type_of% @OMA.S_mo_172499.main := by
  intro g hg
  rw [budget_iff hg]
  constructor
  · intro he
    have hs := budget_separate hg he
    exact ⟨hs, (budget_profiles hg hs).mp he⟩
  · rintro ⟨hs, hp⟩
    exact (budget_profiles hg hs).mpr hp
