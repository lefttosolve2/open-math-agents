import OMAStatements.S_arxiv_2610_30146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30146.main := by
  intro g hg B hB
  rcases hg with ⟨hg_c1, hg_odd, hg_pos⟩
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable (by simp)
  have hg_deriv_cont : Continuous (deriv g) := hg_c1.continuous_deriv (by simp)
  have hg0 : g 0 = 0 := by
    have h := hg_odd 0
    simp at h
    linarith
  have hg_mono : Monotone g :=
    monotone_of_deriv_nonneg hg_diff (fun x => le_of_lt (hg_pos x))
  have h_ne : (Set.Icc (0 : ℝ) B).Nonempty := ⟨0, Set.left_mem_Icc.mpr hB⟩
  obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn h_ne hg_deriv_cont.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn h_ne hg_deriv_cont.continuousOn
  let M : NNReal := ⟨deriv g x_max, le_of_lt (hg_pos x_max)⟩
  let m : ℝ := deriv g x_min
  have hm_pos : 0 < m := hg_pos x_min
  have h_mvt : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, x ≤ y →
      m * (y - x) ≤ g y - g x ∧ g y - g x ≤ (M : ℝ) * (y - x) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hderiv⟩ :=
        exists_deriv_eq_slope g hlt hg_diff.continuous.continuousOn hg_diff.differentiableOn
      have hc_mem : c ∈ Set.Icc 0 B := ⟨by linarith [hx.1, hc.1], by linarith [hy.2, hc.2]⟩
      have hm_c : m ≤ deriv g c := hx_min hc_mem
      have hM_c : deriv g c ≤ (M : ℝ) := hx_max hc_mem
      rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hderiv
      constructor <;> nlinarith
  have hLip_abs : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B,
      |g x - g y| ≤ (M : ℝ) * |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have h := h_mvt x hx y hy hxy
      have hgx_le : g x ≤ g y := hg_mono hxy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgx_le),
          abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h.2
    · have h := h_mvt y hy x hx hyx
      have hgy_le : g y ≤ g x := hg_mono hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hgy_le), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h.2
  have hLip : LipschitzOnWith M g (Set.Icc 0 B) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact hLip_abs x hx y hy
  have hm_le : ∀ t ∈ Set.Icc 0 B, m * t ≤ g t := by
    intro t ht
    have h := (h_mvt 0 (Set.left_mem_Icc.mpr hB) t ht ht.1).1
    linarith [hg0]
  refine ⟨M, m, hm_pos, hLip, hm_le, ?_⟩
  intro V perturbed T r S δ hr hr1 hS hSB hδ hResp hPert hClose s hs n R η hη
  intro ρ a E hLin hR
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr (le_max_left r r⁻¹)
  have ha_pos : 0 < a := hg_pos 0
  have hmap_max : ∀ x y, g (max x y) = max (g x) (g y) := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (hg_mono h)]
    · rw [max_eq_left h, max_eq_left (hg_mono h)]
  have hmap_min : ∀ x y, g (min x y) = min (g x) (g y) := fun x y => by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (hg_mono h)]
    · rw [min_eq_right h, min_eq_right (hg_mono h)]
  have hT_mem : ∀ x ∈ Set.Icc 0 S, T x ∈ Set.Icc 0 S := by
    intro x hx
    obtain ⟨u, huB, hxmax, hTmin⟩ := hPert.2 x hx
    have hpu := hPert.1 u huB
    constructor
    · rw [hTmin]
      exact le_min hpu.1 (sub_nonneg.mpr hpu.2)
    · rw [hTmin]
      calc min (perturbed u) (u - perturbed u)
          ≤ max (perturbed u) (u - perturbed u) := le_trans (min_le_left _ _) (le_max_left _ _)
        _ = x := hxmax.symm
        _ ≤ S := hx.2
  have hTn_mem : ∀ k : ℕ, (T^[k]) s ∈ Set.Icc 0 S := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT_mem _ ih
  have h_one_step : ∀ x ∈ Set.Icc 0 S, |ρ * g (T x) - g x| ≤ (ρ + 1) * (M : ℝ) * δ := by
    intro x hx
    obtain ⟨u, huB, hxmax, hTmin⟩ := hPert.2 x hx
    have hpu := hPert.1 u huB
    have hvu := (hResp u huB).1
    have heq := (hResp u huB).2
    have hpu_B : perturbed u ∈ Set.Icc 0 B := ⟨hpu.1, le_trans hpu.2 huB.2⟩
    have hpu'_B : u - perturbed u ∈ Set.Icc 0 B :=
      ⟨sub_nonneg.mpr hpu.2, by linarith [hpu.1, huB.2]⟩
    have hvu_B : V u ∈ Set.Icc 0 B := ⟨hvu.1, le_trans hvu.2 huB.2⟩
    have hvu'_B : u - V u ∈ Set.Icc 0 B :=
      ⟨sub_nonneg.mpr hvu.2, by linarith [hvu.1, huB.2]⟩
    have hclose_u : |perturbed u - V u| ≤ δ := hClose u huB
    have h1 : |g (perturbed u) - g (V u)| ≤ (M : ℝ) * δ :=
      le_trans (hLip_abs _ hpu_B _ hvu_B) (mul_le_mul_of_nonneg_left hclose_u M.coe_nonneg)
    have h2 : |g (u - perturbed u) - g (u - V u)| ≤ (M : ℝ) * δ := by
      have hdiff : |(u - perturbed u) - (u - V u)| = |perturbed u - V u| := by
        have hsub : (u - perturbed u) - (u - V u) = -(perturbed u - V u) := by ring
        rw [hsub, abs_neg]
      exact le_trans (hLip_abs _ hpu'_B _ hvu'_B)
        (by rw [hdiff]; exact mul_le_mul_of_nonneg_left hclose_u M.coe_nonneg)
    have hgx : g x = max (g (perturbed u)) (g (u - perturbed u)) := by
      rw [hxmax, hmap_max]
    have hgTx : g (T x) = min (g (perturbed u)) (g (u - perturbed u)) := by
      rw [hTmin, hmap_min]
    have hgv_nonneg : 0 ≤ g (V u) := hg0 ▸ hg_mono hvu.1
    have hρ_eq : ρ * min (g (V u)) (g (u - V u)) = max (g (V u)) (g (u - V u)) := by
      have hrinv_mul : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr)
      rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
      · have hle : r ≤ r⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hr]
          nlinarith
        have hρ_val : ρ = r⁻¹ := max_eq_right hle
        have hg_le : g (u - V u) ≤ g (V u) := by nlinarith [heq, hgv_nonneg]
        rw [hρ_val, min_eq_right hg_le, max_eq_left hg_le, ← heq, ← mul_assoc, hrinv_mul, one_mul]
      · have hle : r⁻¹ ≤ r := by
          rw [inv_eq_one_div, div_le_iff₀ hr]
          nlinarith
        have hρ_val : ρ = r := max_eq_left hle
        have hg_le : g (V u) ≤ g (u - V u) := by nlinarith [heq, hgv_nonneg]
        rw [hρ_val, min_eq_left hg_le, max_eq_right hg_le, heq]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have hmax_bd : |max (g (V u)) (g (u - V u)) - max (g (perturbed u)) (g (u - perturbed u))| ≤
        (M : ℝ) * δ := by
      apply abs_le.mpr
      constructor
      · have : max (g (perturbed u)) (g (u - perturbed u)) ≤
            max (g (V u)) (g (u - V u)) + (M : ℝ) * δ :=
          max_le (by linarith [le_max_left (g (V u)) (g (u - V u))])
            (by linarith [le_max_right (g (V u)) (g (u - V u))])
        linarith
      · have : max (g (V u)) (g (u - V u)) ≤
            max (g (perturbed u)) (g (u - perturbed u)) + (M : ℝ) * δ :=
          max_le (by linarith [le_max_left (g (perturbed u)) (g (u - perturbed u))])
            (by linarith [le_max_right (g (perturbed u)) (g (u - perturbed u))])
        linarith
    have hmin_bd : |min (g (perturbed u)) (g (u - perturbed u)) - min (g (V u)) (g (u - V u))| ≤
        (M : ℝ) * δ := by
      apply abs_le.mpr
      constructor
      · have : min (g (V u)) (g (u - V u)) - (M : ℝ) * δ ≤
            min (g (perturbed u)) (g (u - perturbed u)) :=
          le_min (by linarith [min_le_left (g (V u)) (g (u - V u))])
            (by linarith [min_le_right (g (V u)) (g (u - V u))])
        linarith
      · have : min (g (perturbed u)) (g (u - perturbed u)) - (M : ℝ) * δ ≤
            min (g (V u)) (g (u - V u)) :=
          le_min (by linarith [min_le_left (g (perturbed u)) (g (u - perturbed u))])
            (by linarith [min_le_right (g (perturbed u)) (g (u - perturbed u))])
        linarith
    have h_eq : ρ * g (T x) - g x =
        ρ * (min (g (perturbed u)) (g (u - perturbed u)) - min (g (V u)) (g (u - V u))) +
        (max (g (V u)) (g (u - V u)) - max (g (perturbed u)) (g (u - perturbed u))) := by
      rw [hgx, hgTx]
      linarith [hρ_eq]
    rw [h_eq]
    calc |ρ * (min (g (perturbed u)) (g (u - perturbed u)) - min (g (V u)) (g (u - V u))) +
          (max (g (V u)) (g (u - V u)) - max (g (perturbed u)) (g (u - perturbed u)))|
        ≤ |ρ * (min (g (perturbed u)) (g (u - perturbed u)) - min (g (V u)) (g (u - V u)))| +
          |max (g (V u)) (g (u - V u)) - max (g (perturbed u)) (g (u - perturbed u))| :=
            abs_add_le _ _
      _ = ρ * |min (g (perturbed u)) (g (u - perturbed u)) - min (g (V u)) (g (u - V u))| +
          |max (g (V u)) (g (u - V u)) - max (g (perturbed u)) (g (u - perturbed u))| := by
            rw [abs_mul, abs_of_pos hρ_pos]
      _ ≤ ρ * ((M : ℝ) * δ) + (M : ℝ) * δ := by nlinarith [hmin_bd, hmax_bd]
      _ = (ρ + 1) * (M : ℝ) * δ := by ring
  have h_iter : ∀ k : ℕ,
      |ρ ^ k * g ((T^[k]) s) - g s| ≤
        (ρ + 1) * (M : ℝ) * δ * ∑ i ∈ Finset.range k, ρ ^ i := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      have hstep := h_one_step ((T^[k]) s) (hTn_mem k)
      have hsplit : ρ ^ (k + 1) * g (T ((T^[k]) s)) - g s =
          ρ ^ k * (ρ * g (T ((T^[k]) s)) - g ((T^[k]) s)) +
          (ρ ^ k * g ((T^[k]) s) - g s) := by ring
      rw [hsplit]
      calc |ρ ^ k * (ρ * g (T ((T^[k]) s)) - g ((T^[k]) s)) + (ρ ^ k * g ((T^[k]) s) - g s)|
          ≤ |ρ ^ k * (ρ * g (T ((T^[k]) s)) - g ((T^[k]) s))| + |ρ ^ k * g ((T^[k]) s) - g s| :=
            abs_add_le _ _
        _ = ρ ^ k * |ρ * g (T ((T^[k]) s)) - g ((T^[k]) s)| + |ρ ^ k * g ((T^[k]) s) - g s| := by
            rw [abs_mul, abs_of_pos (pow_pos hρ_pos k)]
        _ ≤ ρ ^ k * ((ρ + 1) * (M : ℝ) * δ) +
            (ρ + 1) * (M : ℝ) * δ * ∑ i ∈ Finset.range k, ρ ^ i := by
            have h1 := mul_le_mul_of_nonneg_left hstep (le_of_lt (pow_pos hρ_pos k))
            linarith
        _ = (ρ + 1) * (M : ℝ) * δ * ((∑ i ∈ Finset.range k, ρ ^ i) + ρ ^ k) := by ring
  let sn := (T^[n]) s
  have hsn_mem : sn ∈ Set.Icc 0 S := hTn_mem n
  have hsn_B : sn ∈ Set.Icc 0 B := ⟨hsn_mem.1, le_trans hsn_mem.2 hSB⟩
  have hsn_lower : m * sn ≤ g sn := hm_le sn hsn_B
  have hEn : |ρ ^ n * g sn - g s| ≤ E := h_iter n
  have hρg_le : ρ ^ n * g sn ≤ g s + E := by linarith [(abs_le.mp hEn).2]
  have hρn_pos : 0 < ρ ^ n := pow_pos hρ_pos n
  have hmρn_pos : 0 < m * ρ ^ n := mul_pos hm_pos hρn_pos
  have hmρsn : m * ρ ^ n * sn ≤ g s + E := by
    calc m * ρ ^ n * sn = ρ ^ n * (m * sn) := by ring
      _ ≤ ρ ^ n * g sn := mul_le_mul_of_nonneg_left hsn_lower (le_of_lt hρn_pos)
      _ ≤ g s + E := hρg_le
  have hsn_le_R : sn ≤ R := by
    have h1 : sn ≤ (g s + E) / (m * ρ ^ n) := (le_div_iff₀ hmρn_pos).mpr (by linarith [hmρsn])
    exact le_trans h1 hR
  have hlin_sn : |g sn - a * sn| ≤ η * sn := hLin sn ⟨hsn_mem.1, hsn_le_R⟩
  have hρsn_le : ρ ^ n * sn ≤ (g s + E) / m :=
    (le_div_iff₀ hm_pos).mpr (by linarith [hmρsn])
  have h_scaled : |a * (ρ ^ n * sn - g s / a)| ≤ E + η * ((g s + E) / m) := by
    have ha_mul : a * (g s / a) = g s := by
      rw [div_eq_mul_inv, mul_comm (g s), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul]
    have h_id : a * (ρ ^ n * sn - g s / a) =
        ρ ^ n * (a * sn - g sn) + (ρ ^ n * g sn - g s) := by
      rw [mul_sub, ha_mul]
      ring
    rw [h_id]
    calc |ρ ^ n * (a * sn - g sn) + (ρ ^ n * g sn - g s)|
        ≤ |ρ ^ n * (a * sn - g sn)| + |ρ ^ n * g sn - g s| := abs_add_le _ _
      _ = ρ ^ n * |g sn - a * sn| + |ρ ^ n * g sn - g s| := by
          rw [abs_mul, abs_of_pos hρn_pos, abs_sub_comm]
      _ ≤ ρ ^ n * (η * sn) + E := by
          have h1 := mul_le_mul_of_nonneg_left hlin_sn (le_of_lt hρn_pos)
          linarith [hEn]
      _ = E + η * (ρ ^ n * sn) := by ring
      _ ≤ E + η * ((g s + E) / m) := by
          have h1 := mul_le_mul_of_nonneg_left hρsn_le hη
          linarith
  rw [abs_mul, abs_of_pos ha_pos] at h_scaled
  have h_div : |ρ ^ n * sn - g s / a| ≤ (E + η * ((g s + E) / m)) / a :=
    (le_div_iff₀ ha_pos).mpr (by linarith [h_scaled])
  have h_rhs : (E + η * ((g s + E) / m)) / a = E / a + η * (g s + E) / (a * m) := by
    rw [add_div, ← mul_div_assoc, div_div, mul_comm m a]
  linarith [h_div, h_rhs]
