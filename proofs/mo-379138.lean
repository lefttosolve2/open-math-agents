import OMAStatements.S_mo_379138

section

private lemma exists_nat_gt_real (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  induction x using Real.ind_mk with | _ f =>
  obtain ⟨M, -, hM⟩ := f.bounded' 0
  have hle : Real.mk f ≤ (M : ℝ) :=
    Real.mk_le_of_forall_le ⟨0, fun i _ => Rat.cast_le.2 (le_of_lt (abs_lt.1 (hM i)).2)⟩
  have hM_le : (M : ℝ) ≤ (M.num.natAbs : ℕ) := by
    have hq : M ≤ (M.num.natAbs : ℚ) := by
      have h1 : (M.num : ℚ) ≤ (M.num.natAbs : ℚ) := Int.cast_le.mpr Int.le_natAbs
      have hden1 : (1 : ℚ) ≤ M.den := by exact_mod_cast M.pos
      rcases le_total (M.num : ℚ) 0 with hneg | hpos
      · calc
          M = (M.num : ℚ) / (M.den : ℚ) := (Rat.num_div_den M).symm
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
          _ ≤ (M.num.natAbs : ℚ) := by positivity
      · calc
          M = (M.num : ℚ) / (M.den : ℚ) := (Rat.num_div_den M).symm
          _ ≤ (M.num : ℚ) := div_le_self hpos hden1
          _ ≤ (M.num.natAbs : ℚ) := h1
    exact_mod_cast hq
  refine ⟨M.num.natAbs + 1, ?_⟩
  calc
    Real.mk f ≤ (M : ℝ) := hle
    _ ≤ (M.num.natAbs : ℕ) := hM_le
    _ < ((M.num.natAbs + 1 : ℕ) : ℝ) := by push_cast; exact lt_add_one _

private lemma convexOn_Icc_le_max {h : ℝ → ℝ} (hh : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    h x ≤ max (h 0) (h 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hsum : (1 - x) + x = 1 := by ring
  have hpt : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by
    simp [smul_eq_mul]
  have hconv := hh.2 h0 h1 hx1 hx0 hsum
  rw [hpt] at hconv
  simp only [smul_eq_mul] at hconv
  have hm0 : h 0 ≤ max (h 0) (h 1) := le_max_left _ _
  have hm1 : h 1 ≤ max (h 0) (h 1) := le_max_right _ _
  calc
    h x ≤ (1 - x) * h 0 + x * h 1 := hconv
    _ ≤ (1 - x) * max (h 0) (h 1) + x * max (h 0) (h 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hm0 hx1) (mul_le_mul_of_nonneg_left hm1 hx0)
    _ = max (h 0) (h 1) := by ring

private lemma convexOn_Icc_lower_bound {h : ℝ → ℝ} (hh : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    2 * h (1 / 2) - max (h 0) (h 1) ≤ h x := by
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hpt : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (1 - x) = 1 / 2 := by
    simp only [smul_eq_mul]
    ring
  have hconv := hh.2 hx hx' ha ha hsum
  rw [hpt] at hconv
  simp only [smul_eq_mul] at hconv
  have hup := convexOn_Icc_le_max hh hx'
  have hbound : h (1 / 2) ≤ (1 / 2) * h x + (1 / 2) * max (h 0) (h 1) :=
    hconv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hup ha))
  calc
    2 * h (1 / 2) - max (h 0) (h 1)
        ≤ 2 * ((1 / 2) * h x + (1 / 2) * max (h 0) (h 1)) - max (h 0) (h 1) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hbound (by norm_num)) _
    _ = h x := by ring

private lemma gap_ineq {f g : ℝ → ℝ} {ε : ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (hε : 0 < ε)
    (hmax : ∀ z ∈ Set.Icc (0 : ℝ) 1, ε < max (f z) (g z))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hfx : f x < 0) (hgy : g y < 0) :
    (-g y) / f y + (2 * ε * ε) / (max (f 0) (f 1) * (max (f 0) (f 1) - 2 * f (1 / 2))) <
      g x / (-f x) := by
  have hgx : ε < g x := by
    rcases lt_max_iff.mp (hmax x hx) with h | h
    · exact False.elim (lt_irrefl _ (lt_trans hfx (lt_trans hε h)))
    · exact h
  have hfy : ε < f y := by
    rcases lt_max_iff.mp (hmax y hy) with h | h
    · exact h
    · exact False.elim (lt_irrefl _ (lt_trans hgy (lt_trans hε h)))
  set d := f y - f x
  have hd : 0 < d := sub_pos.mpr (lt_trans hfx (lt_trans hε hfy))
  set a := (f y - ε) / d
  set b := (ε - f x) / d
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hfy.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (lt_trans hfx hε).le) hd.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hd.ne']
    dsimp [d]
    ring
  set t := a • x + b • y
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := hf.1 hx hy ha hb hab
  have hft : f t ≤ ε := by
    have h1 := hf.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    have h2 : a * f x + b * f y = ε := by
      dsimp [a, b]
      field_simp [hd.ne']
      dsimp [d]
      ring
    exact h1.trans_eq h2
  have hgt : ε < g t := by
    rcases lt_max_iff.mp (hmax t ht) with h | h
    · exact False.elim (h.not_ge hft)
    · exact h
  have hgt_conv : ε < a * g x + b * g y := by
    have h1 := hg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    exact lt_of_lt_of_le hgt h1
  have hmul : ε * d < (f y - ε) * g x + (ε - f x) * g y := by
    have h3 : (a * g x + b * g y) * d = (f y - ε) * g x + (ε - f x) * g y := by
      dsimp [a, b]
      field_simp [hd.ne']
    rw [← h3]
    exact mul_lt_mul_of_pos_right hgt_conv hd
  have hsum_pos : 2 * ε < f y - f x + g x - g y := by
    have hfg_sum : 2 * ε < f y + g x := by
      calc
        2 * ε = ε + ε := by ring
        _ < f y + g x := add_lt_add hfy hgx
    have hneg_sum : 0 < -f x + -g y := add_pos (neg_pos.mpr hfx) (neg_pos.mpr hgy)
    calc
      2 * ε < (f y + g x) + (-f x + -g y) := lt_add_of_lt_of_pos hfg_sum hneg_sum
      _ = f y - f x + g x - g y := by ring
  have hcross : 2 * ε * ε < f y * g x - f x * g y := by
    have h4 : 2 * ε * ε < ε * (f y - f x + g x - g y) := by
      rw [show 2 * ε * ε = ε * (2 * ε) by ring]
      exact mul_lt_mul_of_pos_left hsum_pos hε
    have h5 : f y * g x - f x * g y - ε * (f y - f x + g x - g y) =
        (f y - ε) * g x + (ε - f x) * g y - ε * d := by
      dsimp [d]
      ring
    have h6 : 0 < f y * g x - f x * g y - ε * (f y - f x + g x - g y) := by
      rw [h5]
      exact sub_pos.mpr hmul
    exact lt_trans h4 (sub_pos.mp h6)
  have hMf_up : f y ≤ max (f 0) (f 1) := convexOn_Icc_le_max hf hy
  have hLf_low : 2 * f (1 / 2) - max (f 0) (f 1) ≤ f x := convexOn_Icc_lower_bound hf hx
  have hfy_pos : 0 < f y := lt_trans hε hfy
  have hnegfx_pos : 0 < -f x := neg_pos.mpr hfx
  have hnegfx_le : -f x ≤ max (f 0) (f 1) - 2 * f (1 / 2) := by
    calc
      -f x ≤ -(2 * f (1 / 2) - max (f 0) (f 1)) := neg_le_neg hLf_low
      _ = max (f 0) (f 1) - 2 * f (1 / 2) := by ring
  have hden_pos : 0 < f y * (-f x) := mul_pos hfy_pos hnegfx_pos
  have hden_le : f y * (-f x) ≤ max (f 0) (f 1) * (max (f 0) (f 1) - 2 * f (1 / 2)) :=
    mul_le_mul hMf_up hnegfx_le hnegfx_pos.le (hfy_pos.le.trans hMf_up)
  have hdiv1 : (2 * ε * ε) / (max (f 0) (f 1) * (max (f 0) (f 1) - 2 * f (1 / 2))) ≤
      (2 * ε * ε) / (f y * (-f x)) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hdiv2 : (2 * ε * ε) / (f y * (-f x)) < (f y * g x - f x * g y) / (f y * (-f x)) :=
    div_lt_div_of_pos_right hcross hden_pos
  have hid : (f y * g x - f x * g y) / (f y * (-f x)) = g x / (-f x) - (-g y) / f y := by
    field_simp [hfy_pos.ne', hfx.ne]
    ring
  have hdiff : (2 * ε * ε) / (max (f 0) (f 1) * (max (f 0) (f 1) - 2 * f (1 / 2))) <
      g x / (-f x) - (-g y) / f y := by
    rw [← hid]
    exact lt_of_le_of_lt hdiv1 hdiv2
  calc
    (-g y) / f y + (2 * ε * ε) / (max (f 0) (f 1) * (max (f 0) (f 1) - 2 * f (1 / 2)))
        < (-g y) / f y + (g x / (-f x) - (-g y) / f y) := add_lt_add_of_le_of_lt le_rfl hdiff
    _ = g x / (-f x) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_379138.main := by
  intro f g ε hf hg hε hmax
  set Mf := max (f 0) (f 1)
  set Nft := max (f 0) (f 1) - 2 * f (1 / 2)
  set Ngt := max (g 0) (g 1) - 2 * g (1 / 2)
  have hratio : ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, g y < 0 → (-g y) / f y < r) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f x < 0 → r < g x / (-f x)) := by
    by_cases hy_ex : ∃ y ∈ Set.Icc (0 : ℝ) 1, g y < 0
    · rcases hy_ex with ⟨y₀, hy₀, hgy₀⟩
      have hLg0 : 2 * g (1 / 2) - max (g 0) (g 1) ≤ g y₀ := convexOn_Icc_lower_bound hg hy₀
      have hNgt_pos : 0 < Ngt := by
        calc
          0 < -g y₀ := neg_pos.mpr hgy₀
          _ ≤ -(2 * g (1 / 2) - max (g 0) (g 1)) := neg_le_neg hLg0
          _ = Ngt := by dsimp [Ngt]; ring
      have hy_ub : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y < 0 → (-g y) / f y ≤ Ngt / ε := by
        intro y hy hgy
        have hfy : ε < f y := by
          rcases lt_max_iff.mp (hmax y hy) with h | h
          · exact h
          · exact False.elim (lt_irrefl _ (lt_trans hgy (lt_trans hε h)))
        have hly : 2 * g (1 / 2) - max (g 0) (g 1) ≤ g y := convexOn_Icc_lower_bound hg hy
        have hng : -g y ≤ Ngt := by
          calc
            -g y ≤ -(2 * g (1 / 2) - max (g 0) (g 1)) := neg_le_neg hly
            _ = Ngt := by dsimp [Ngt]; ring
        exact div_le_div₀ hNgt_pos.le hng hε hfy.le
      by_cases hx_ex : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x < 0
      · rcases hx_ex with ⟨x₀, hx₀, hfx₀⟩
        have hLf0 : 2 * f (1 / 2) - max (f 0) (f 1) ≤ f x₀ := convexOn_Icc_lower_bound hf hx₀
        have hNft_pos : 0 < Nft := by
          calc
            0 < -f x₀ := neg_pos.mpr hfx₀
            _ ≤ -(2 * f (1 / 2) - max (f 0) (f 1)) := neg_le_neg hLf0
            _ = Nft := by dsimp [Nft]; ring
        have hfy₀ : ε < f y₀ := by
          rcases lt_max_iff.mp (hmax y₀ hy₀) with h | h
          · exact h
          · exact False.elim (lt_irrefl _ (lt_trans hgy₀ (lt_trans hε h)))
        have hMf_pos : 0 < Mf :=
          lt_of_lt_of_le (lt_trans hε hfy₀) (convexOn_Icc_le_max hf hy₀)
        set δ := (2 * ε * ε) / (Mf * Nft)
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hstep : 0 < δ / 2 := half_pos hδ
        have hbound_exists : ∃ N : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1, g y < 0 →
            (-g y) / f y ≤ (N : ℝ) * (δ / 2) := by
          obtain ⟨N, hN⟩ := exists_nat_gt_real ((Ngt / ε) / (δ / 2))
          refine ⟨N, fun y hy hgy => ?_⟩
          have h1 := hy_ub y hy hgy
          have h2 : Ngt / ε < (N : ℝ) * (δ / 2) := (div_lt_iff₀ hstep).mp hN
          exact h1.trans h2.le
        classical
        let P : ℕ → Prop := fun k => ∀ y ∈ Set.Icc (0 : ℝ) 1, g y < 0 →
          (-g y) / f y ≤ (k : ℝ) * (δ / 2)
        have hP_ex : ∃ k, P k := hbound_exists
        let k := Nat.find hP_ex
        have hk_spec : P k := Nat.find_spec hP_ex
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          have hP0 : P 0 := hk0 ▸ hk_spec
          have hle0 := hP0 y₀ hy₀ hgy₀
          have hq0 : 0 < (-g y₀) / f y₀ := div_pos (neg_pos.mpr hgy₀) (lt_trans hε hfy₀)
          simp only [Nat.cast_zero, zero_mul] at hle0
          exact hq0.not_ge hle0
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne0
        have hk_prev : ¬ P (k - 1) := Nat.find_min hP_ex (Nat.sub_lt hk_pos zero_lt_one)
        have hex_y1 : ∃ y₁ ∈ Set.Icc (0 : ℝ) 1, g y₁ < 0 ∧ ((k - 1 : ℕ) : ℝ) * (δ / 2) < (-g y₁) / f y₁ := by
          by_contra hnone
          apply hk_prev
          intro y hy hgy
          by_contra hnotle
          apply hnone
          exact ⟨y, hy, hgy, lt_of_not_ge hnotle⟩
        rcases hex_y1 with ⟨y₁, hy₁, hgy₁, hy₁_gt⟩
        refine ⟨(k : ℝ) * (δ / 2) + δ / 4, ?_, ?_, ?_⟩
        · have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 2) := mul_nonneg (Nat.cast_nonneg k) hstep.le
          exact add_pos_of_nonneg_of_pos hk_nn (by positivity)
        · intro y hy hgy
          have hle := hk_spec y hy hgy
          exact lt_add_of_le_of_pos hle (by positivity)
        · intro x hx hfx
          have hgap := gap_ineq hf hg hε hmax hx hy₁ hfx hgy₁
          have hgap' : (-g y₁) / f y₁ + δ < g x / (-f x) := hgap
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk_pos, Nat.cast_one]
          rw [hcast] at hy₁_gt
          have hlow : (k : ℝ) * (δ / 2) + δ / 4 < (-g y₁) / f y₁ + δ := by
            calc
              (k : ℝ) * (δ / 2) + δ / 4
                  < ((k : ℝ) - 1) * (δ / 2) + δ := by
                have hdiff : (((k : ℝ) - 1) * (δ / 2) + δ) - ((k : ℝ) * (δ / 2) + δ / 4) = δ / 4 := by
                  ring
                have hpos4 : 0 < δ / 4 := by positivity
                rw [← hdiff] at hpos4
                exact sub_pos.mp hpos4
              _ < (-g y₁) / f y₁ + δ := add_lt_add_of_lt_of_le hy₁_gt le_rfl
          exact lt_trans hlow hgap'
      · push Not at hx_ex
        refine ⟨Ngt / ε + 1, by positivity, ?_, ?_⟩
        · intro y hy hgy
          exact lt_add_of_le_of_pos (hy_ub y hy hgy) zero_lt_one
        · intro x hx hfx
          exact False.elim ((not_lt_of_ge (hx_ex x hx)) hfx)
    · push Not at hy_ex
      by_cases hx_ex : ∃ x ∈ Set.Icc (0 : ℝ) 1, f x < 0
      · rcases hx_ex with ⟨x₀, hx₀, hfx₀⟩
        have hLf0 : 2 * f (1 / 2) - max (f 0) (f 1) ≤ f x₀ := convexOn_Icc_lower_bound hf hx₀
        have hNft_pos : 0 < Nft := by
          calc
            0 < -f x₀ := neg_pos.mpr hfx₀
            _ ≤ -(2 * f (1 / 2) - max (f 0) (f 1)) := neg_le_neg hLf0
            _ = Nft := by dsimp [Nft]; ring
        refine ⟨ε / (2 * Nft), by positivity, ?_, ?_⟩
        · intro y hy hgy
          exact False.elim ((not_lt_of_ge (hy_ex y hy)) hgy)
        · intro x hx hfx
          have hgx : ε < g x := by
            rcases lt_max_iff.mp (hmax x hx) with h | h
            · exact False.elim (lt_irrefl _ (lt_trans hfx (lt_trans hε h)))
            · exact h
          have hLx : 2 * f (1 / 2) - max (f 0) (f 1) ≤ f x := convexOn_Icc_lower_bound hf hx
          have hnegfx_pos : 0 < -f x := neg_pos.mpr hfx
          have hnegfx_le : -f x ≤ Nft := by
            calc
              -f x ≤ -(2 * f (1 / 2) - max (f 0) (f 1)) := neg_le_neg hLx
              _ = Nft := by dsimp [Nft]; ring
          have h1 : ε / (2 * Nft) < ε / Nft := by
            calc
              ε / (2 * Nft) < ε / (2 * Nft) + ε / (2 * Nft) := lt_add_of_pos_right _ (by positivity)
              _ = ε / Nft := by ring
          have h4 : ε / Nft ≤ ε / (-f x) :=
            div_le_div_of_nonneg_left hε.le hnegfx_pos hnegfx_le
          have h5 : ε / (-f x) < g x / (-f x) :=
            div_lt_div_of_pos_right hgx hnegfx_pos
          exact (h1.trans_le h4).trans h5
      · push Not at hx_ex
        refine ⟨1, zero_lt_one, ?_, ?_⟩
        · intro y hy hgy
          exact False.elim ((not_lt_of_ge (hy_ex y hy)) hgy)
        · intro x hx hfx
          exact False.elim ((not_lt_of_ge (hx_ex x hx)) hfx)
  rcases hratio with ⟨r, hr_pos, hr_low, hr_high⟩
  have h1r : 0 < 1 + r := add_pos zero_lt_one hr_pos
  refine ⟨r / (1 + r), ⟨div_nonneg hr_pos.le h1r.le, (div_le_one h1r).mpr (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩
  intro z hz
  have hcomb : (r / (1 + r)) * f z + (1 - r / (1 + r)) * g z = (r * f z + g z) / (1 + r) := by
    field_simp [h1r.ne']
    ring
  rw [hcomb]
  refine div_pos ?_ h1r
  by_cases hfz : f z < 0
  · have hlt := hr_high z hz hfz
    have hneg : 0 < -f z := neg_pos.mpr hfz
    have hmul : r * (-f z) < g z := (lt_div_iff₀ hneg).mp hlt
    calc
      0 < g z - r * (-f z) := sub_pos.mpr hmul
      _ = r * f z + g z := by ring
  · push Not at hfz
    by_cases hgz : g z < 0
    · have hlt := hr_low z hz hgz
      have hfy : 0 < f z := by
        rcases lt_max_iff.mp (hmax z hz) with h | h
        · exact lt_trans hε h
        · exact False.elim (lt_irrefl _ (lt_trans hgz (lt_trans hε h)))
      have hmul : -g z < r * f z := (div_lt_iff₀ hfy).mp hlt
      calc
        0 < r * f z - (-g z) := sub_pos.mpr hmul
        _ = r * f z + g z := by ring
    · push Not at hgz
      rcases lt_max_iff.mp (hmax z hz) with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos (lt_trans hε h)) hgz
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hr_pos.le hfz) (lt_trans hε h)

end
