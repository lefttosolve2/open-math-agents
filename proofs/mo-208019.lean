import OMAStatements.S_mo_208019

namespace OMA.P_mo_208019

open OMA.S_mo_208019 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  have hedge_ge : ∀ (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)), v i ≤ edge v := fun v i =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hedge_exists : ∀ (v : Fin (n + 1) → ℝ), ∃ i : Fin (n + 1), v i = edge v := fun v => by
    have hmem := Finset.max'_mem (Finset.univ.image v) ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hcauchy_bounds : ∀ (v : Fin (n + 1) → ℝ) (z : ℝ), edge v < z →
      1 / (z - edge v) ≤ cauchy v z ∧ cauchy v z ≤ ((n + 1 : ℕ) : ℝ) / (z - edge v) := by
    intro v z hz
    obtain ⟨i₀, hi₀⟩ := hedge_exists v
    have hpos : ∀ i : Fin (n + 1), 0 < z - v i := fun i => by
      have := hedge_ge v i; linarith
    constructor
    · unfold cauchy
      have hterm : 1 / (z - edge v) = 1 / (z - v i₀) := by rw [hi₀]
      rw [hterm]
      exact Finset.single_le_sum (fun i _ => div_nonneg zero_le_one (hpos i).le)
        (Finset.mem_univ i₀)
    · unfold cauchy
      calc (∑ i : Fin (n + 1), 1 / (z - v i))
          ≤ ∑ _i : Fin (n + 1), 1 / (z - edge v) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact one_div_le_one_div_of_le (by linarith) (by linarith [hedge_ge v i])
        _ = ((n + 1 : ℕ) : ℝ) / (z - edge v) := by simp [div_eq_mul_inv]
  constructor
  · -- Part 1: cauchy a z = cauchy b z for z > max (edge a) (edge b) → edge a = edge b
    intro heq
    by_contra hne
    have haux : ∀ (u v : Fin (n + 1) → ℝ), edge u < edge v →
        (∀ z > max (edge u) (edge v), cauchy u z = cauchy v z) → False := by
      intro u v hlt hEq
      have hgap : 0 < edge v - edge u := sub_pos.mpr hlt
      let δ : ℝ := (edge v - edge u) / ((n + 1 : ℕ) + 1 : ℝ)
      have hδ_pos : 0 < δ := by positivity
      let z : ℝ := edge v + δ
      have hz_max : z > max (edge u) (edge v) := by
        rw [gt_iff_lt, max_lt_iff]
        exact ⟨by linarith, by linarith⟩
      have h1 := (hcauchy_bounds v z (by linarith)).1
      have h2 := (hcauchy_bounds u z (by linarith)).2
      rw [hEq z hz_max] at h2
      have h3 : 1 / (z - edge v) ≤ ((n + 1 : ℕ) : ℝ) / (z - edge u) := h1.trans h2
      have hzv : z - edge v = δ := by dsimp only [z]; ring
      have hzu : z - edge u = (edge v - edge u) + δ := by dsimp only [z]; ring
      rw [hzv, hzu, div_le_div_iff₀ hδ_pos (by linarith)] at h3
      have hδ_mul : ((n + 1 : ℕ) + 1 : ℝ) * δ = edge v - edge u := by
        dsimp only [δ]
        have : ((n + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        field_simp [this]
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux a b hlt heq
    · exact haux b a hgt (fun z hz => (heq z (by rwa [max_comm])).symm)
  · intro e he
    constructor
    · -- Part 2: ∃! z, IsLevel a e z
      have hstrict : StrictAntiOn (cauchy a) (Set.Ioi (edge a)) := by
        intro x hx y hy hxy
        unfold cauchy
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        have hxi : 0 < x - a i := by linarith [hedge_ge a i, Set.mem_Ioi.mp hx]
        exact one_div_lt_one_div_of_lt hxi (by linarith)
      let xlo : ℝ := edge a + 1 / (2 * e)
      let xhi : ℝ := edge a + ((n + 2 : ℕ) : ℝ) / e
      have hxlo_gt : edge a < xlo := by
        dsimp only [xlo]
        have : 0 < 1 / (2 * e) := by positivity
        linarith
      have hxlo_lt_xhi : xlo ≤ xhi := by
        dsimp only [xlo, xhi]
        have h1 : (1 : ℝ) / (2 * e) ≤ ((n + 2 : ℕ) : ℝ) / e := by
          rw [div_le_div_iff₀ (by positivity) he]
          have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
          nlinarith
        linarith
      have hcont : ContinuousOn (cauchy a) (Set.Icc xlo xhi) := by
        unfold cauchy
        refine continuousOn_finsetSum _ fun i _ => ?_
        refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
        have := hedge_ge a i
        have := hz.1
        linarith
      have hval_lo : e ≤ cauchy a xlo := by
        have h1 := (hcauchy_bounds a xlo hxlo_gt).1
        have hsub : xlo - edge a = 1 / (2 * e) := by dsimp only [xlo]; ring
        rw [hsub, one_div_one_div] at h1
        linarith
      have hval_hi : cauchy a xhi ≤ e := by
        have h1 := (hcauchy_bounds a xhi (lt_of_lt_of_le hxlo_gt hxlo_lt_xhi)).2
        have hsub : xhi - edge a = ((n + 2 : ℕ) : ℝ) / e := by dsimp only [xhi]; ring
        rw [hsub] at h1
        have hle : ((n + 1 : ℕ) : ℝ) / (((n + 2 : ℕ) : ℝ) / e) ≤ e := by
          rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
          have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n + 1 ≤ n + 2 by omega)
          nlinarith
        exact h1.trans hle
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hxlo_lt_xhi hcont ⟨hval_hi, hval_lo⟩
      refine ⟨z, ⟨lt_of_lt_of_le hxlo_gt hz_mem.1, hz_eq⟩, ?_⟩
      rintro z' ⟨hz'_gt, hz'_eq⟩
      exact hstrict.injOn hz'_gt (lt_of_lt_of_le hxlo_gt hz_mem.1) (hz'_eq.trans hz_eq.symm)
    · -- Part 3: |(y - x) - (edge b - edge a)| ≤ n / e
      rintro x y ⟨hx_gt, hx_eq⟩ ⟨hy_gt, hy_eq⟩
      have hx_b := hcauchy_bounds a x hx_gt
      have hy_b := hcauchy_bounds b y hy_gt
      rw [hx_eq] at hx_b
      rw [hy_eq] at hy_b
      have hdx_lo : 1 / e ≤ x - edge a := by
        rw [div_le_iff₀ he]
        have := (div_le_iff₀ (sub_pos.mpr hx_gt)).mp hx_b.1
        linarith
      have hdx_hi : x - edge a ≤ ((n + 1 : ℕ) : ℝ) / e := by
        rw [le_div_iff₀ he]
        have := (le_div_iff₀ (sub_pos.mpr hx_gt)).mp hx_b.2
        linarith
      have hdy_lo : 1 / e ≤ y - edge b := by
        rw [div_le_iff₀ he]
        have := (div_le_iff₀ (sub_pos.mpr hy_gt)).mp hy_b.1
        linarith
      have hdy_hi : y - edge b ≤ ((n + 1 : ℕ) : ℝ) / e := by
        rw [le_div_iff₀ he]
        have := (le_div_iff₀ (sub_pos.mpr hy_gt)).mp hy_b.2
        linarith
      have hsub_eq : (y - x) - (edge b - edge a) = (y - edge b) - (x - edge a) := by ring
      rw [hsub_eq, abs_le]
      have hdiff : ((n + 1 : ℕ) : ℝ) / e - 1 / e = (n : ℝ) / e := by
        push_cast; ring
      constructor <;> linarith

end OMA.P_mo_208019

theorem OMA.solution : type_of% @OMA.S_mo_208019.main :=
  OMA.P_mo_208019.solution
