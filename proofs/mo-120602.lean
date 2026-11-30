import OMAStatements.S_mo_120602

namespace OMA_mo_120602

open OMA.S_mo_120602 Set Filter Topology

private lemma strength_nonneg (w : ℝ) : 0 ≤ strength w := by
  unfold strength
  have : (1 : ℝ) ≤ Real.exp |w| := Real.one_le_exp (abs_nonneg w)
  linarith

private lemma denom_ge_one {a v z : ℝ} (ha : 0 ≤ a) (hv1 : v ≤ 1) (hz1 : z ≤ 1) :
    1 ≤ 1 + a * (1 - v) * (1 - z) := by
  have : 0 ≤ a * (1 - v) * (1 - z) := mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  linarith

private lemma factor_ge_one {a v z : ℝ} (ha : 0 ≤ a) (hv1 : v ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 ≤ factor a v z := by
  unfold factor
  have hd : 0 < 1 + a * (1 - v) * (1 - z) := lt_of_lt_of_le zero_lt_one (denom_ge_one ha hv1 hz1)
  have hnum : 0 ≤ a * z := mul_nonneg ha hz0
  have : 0 ≤ a * z / (1 + a * (1 - v) * (1 - z)) := div_nonneg hnum (le_of_lt hd)
  linarith

private lemma factor_mono {a v₁ v₂ z₁ z₂ : ℝ} (ha : 0 ≤ a)
    (hv₁ : v₁ ≤ 1) (hv₂ : v₂ ≤ 1) (hv : v₁ ≤ v₂)
    (hz₁0 : 0 ≤ z₁) (hz₁1 : z₁ ≤ 1) (hz₂1 : z₂ ≤ 1) (hz : z₁ ≤ z₂) :
    factor a v₁ z₁ ≤ factor a v₂ z₂ := by
  unfold factor
  have hd₁ : 0 < 1 + a * (1 - v₁) * (1 - z₁) := lt_of_lt_of_le zero_lt_one (denom_ge_one ha hv₁ hz₁1)
  have hd₂' : 0 < 1 + a * (1 - v₂) * (1 - z₂) := lt_of_lt_of_le zero_lt_one (denom_ge_one ha hv₂ hz₂1)
  have hden : 1 + a * (1 - v₂) * (1 - z₂) ≤ 1 + a * (1 - v₁) * (1 - z₁) := by
    have h1 : (1 - v₂) * (1 - z₂) ≤ (1 - v₁) * (1 - z₁) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hnum : a * z₁ ≤ a * z₂ := mul_le_mul_of_nonneg_left hz ha
  have hdiv : a * z₁ / (1 + a * (1 - v₁) * (1 - z₁)) ≤ a * z₂ / (1 + a * (1 - v₂) * (1 - z₂)) := by
    calc a * z₁ / (1 + a * (1 - v₁) * (1 - z₁))
        ≤ a * z₂ / (1 + a * (1 - v₁) * (1 - z₁)) := div_le_div_of_nonneg_right hnum (le_of_lt hd₁)
      _ ≤ a * z₂ / (1 + a * (1 - v₂) * (1 - z₂)) :=
          div_le_div_of_nonneg_left (mul_nonneg ha (le_trans hz₁0 hz)) hd₂' hden
  linarith

private lemma factor_sub_le {a v₁ v₂ z₁ z₂ : ℝ} (ha : 0 ≤ a)
    (hv₁0 : 0 ≤ v₁) (hv₁1 : v₁ ≤ 1) (hv₂1 : v₂ ≤ 1) (hv : v₁ ≤ v₂)
    (hz₁0 : 0 ≤ z₁) (hz₁1 : z₁ ≤ 1) (hz₂1 : z₂ ≤ 1) (hz : z₁ ≤ z₂) :
    factor a v₂ z₂ - factor a v₁ z₁ ≤ a ^ 2 * (v₂ - v₁) + (a + a ^ 2) * (z₂ - z₁) := by
  have hz₂0 : 0 ≤ z₂ := le_trans hz₁0 hz
  have hd₁ : 1 ≤ 1 + a * (1 - v₁) * (1 - z₁) := denom_ge_one ha hv₁1 hz₁1
  have hd₂ : 1 ≤ 1 + a * (1 - v₂) * (1 - z₂) := denom_ge_one ha hv₂1 hz₂1
  have hd₁₂ : 1 ≤ 1 + a * (1 - v₁) * (1 - z₂) := denom_ge_one ha hv₁1 hz₂1
  -- Step 1: `factor a v₂ z₂ - factor a v₁ z₂ ≤ a^2 * (v₂ - v₁)`
  have hstep1 : factor a v₂ z₂ - factor a v₁ z₂ ≤ a ^ 2 * (v₂ - v₁) := by
    unfold factor
    have hD1 : 0 < 1 + a * (1 - v₁) * (1 - z₂) := by linarith
    have hD2 : 0 < 1 + a * (1 - v₂) * (1 - z₂) := by linarith
    have hD1' : 1 + a * (1 - v₁) * (1 - z₂) ≠ 0 := ne_of_gt hD1
    have hD2' : 1 + a * (1 - v₂) * (1 - z₂) ≠ 0 := ne_of_gt hD2
    have heq : (1 + a * z₂ / (1 + a * (1 - v₂) * (1 - z₂))) -
        (1 + a * z₂ / (1 + a * (1 - v₁) * (1 - z₂))) =
        a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) /
          ((1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂))) := by
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ hD2' hD1']
      congr 1; ring
    rw [heq]
    have hprod : 1 ≤ (1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂)) := by nlinarith
    have hnum_le : a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) ≤ a ^ 2 * (v₂ - v₁) := by
      have hzprod : z₂ * (1 - z₂) ≤ 1 := by nlinarith
      have h1 : 0 ≤ a ^ 2 * (v₂ - v₁) := mul_nonneg (sq_nonneg a) (by linarith)
      nlinarith
    calc a ^ 2 * z₂ * (1 - z₂) * (v₂ - v₁) /
          ((1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂)))
        ≤ a ^ 2 * (v₂ - v₁) / ((1 + a * (1 - v₂) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₂))) :=
          div_le_div_of_nonneg_right hnum_le (by linarith)
      _ ≤ a ^ 2 * (v₂ - v₁) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg a) (by linarith)) zero_lt_one hprod
      _ = a ^ 2 * (v₂ - v₁) := div_one _
  -- Step 2: `factor a v₁ z₂ - factor a v₁ z₁ ≤ (a + a^2) * (z₂ - z₁)`
  have hstep2 : factor a v₁ z₂ - factor a v₁ z₁ ≤ (a + a ^ 2) * (z₂ - z₁) := by
    unfold factor
    have hE1 : 0 < 1 + a * (1 - v₁) * (1 - z₁) := by linarith
    have hE2 : 0 < 1 + a * (1 - v₁) * (1 - z₂) := by linarith
    have hE1' : 1 + a * (1 - v₁) * (1 - z₁) ≠ 0 := ne_of_gt hE1
    have hE2' : 1 + a * (1 - v₁) * (1 - z₂) ≠ 0 := ne_of_gt hE2
    have heq : (1 + a * z₂ / (1 + a * (1 - v₁) * (1 - z₂))) -
        (1 + a * z₁ / (1 + a * (1 - v₁) * (1 - z₁))) =
        a * (1 + a * (1 - v₁)) * (z₂ - z₁) /
          ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁))) := by
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ hE2' hE1']
      congr 1; ring
    rw [heq]
    have hprod : 1 ≤ (1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁)) := by nlinarith
    have hnum_le : a * (1 + a * (1 - v₁)) * (z₂ - z₁) ≤ (a + a ^ 2) * (z₂ - z₁) := by
      have h1 : a * (1 + a * (1 - v₁)) ≤ a + a ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    calc a * (1 + a * (1 - v₁)) * (z₂ - z₁) /
          ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁)))
        ≤ (a + a ^ 2) * (z₂ - z₁) /
          ((1 + a * (1 - v₁) * (1 - z₂)) * (1 + a * (1 - v₁) * (1 - z₁))) :=
          div_le_div_of_nonneg_right hnum_le (by linarith)
      _ ≤ (a + a ^ 2) * (z₂ - z₁) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (by nlinarith) (by linarith)) zero_lt_one hprod
      _ = (a + a ^ 2) * (z₂ - z₁) := div_one _
  linarith

private lemma prod_factor_ge_one {n : ℕ} (w : Fin n → Fin n → ℝ) (u : State n) (hu : u ∈ box n)
    (c : Site n) :
    1 ≤ ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
  Finset.one_le_prod fun j _ =>
    factor_ge_one (strength_nonneg _) (hu.2 _) (hu.1 _) (hu.2 _)

private lemma step_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) : step w θ u ∈ box n := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · unfold step
    have hprod : 0 < ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c)
    have hden : 0 < 1 + Real.exp (-bias w θ c) /
        ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
      have : 0 < Real.exp (-bias w θ c) /
          ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
        div_pos (Real.exp_pos _) hprod
      linarith
    exact le_of_lt (inv_pos.mpr hden)
  · unfold step
    have hprod : 0 < ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c)
    have hden : 1 ≤ 1 + Real.exp (-bias w θ c) /
        ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) := by
      have : 0 ≤ Real.exp (-bias w θ c) /
          ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
        div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hprod)
      linarith
    exact inv_le_one_of_one_le₀ hden

private lemma step_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v) :
    step w θ u ≤ step w θ v := by
  intro c
  unfold step
  have hpu : 0 < ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
    lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c)
  have hpv : 0 < ∏ j : Fin n, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j)) :=
    lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w v hv c)
  have hple : (∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) ≤
      ∏ j : Fin n, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j)) := by
    apply Finset.prod_le_prod
    · intro j _
      exact le_trans zero_le_one (factor_ge_one (strength_nonneg _) (hu.2 _) (hu.1 _) (hu.2 _))
    · intro j _
      exact factor_mono (strength_nonneg _) (hu.2 _) (hv.2 _) (huv _)
        (hu.1 _) (hu.2 _) (hv.2 _) (huv _)
  have hdiv : Real.exp (-bias w θ c) /
        (∏ j : Fin n, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j))) ≤
      Real.exp (-bias w θ c) /
        (∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) :=
    div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hpu hple
  have hden_v : 0 < 1 + Real.exp (-bias w θ c) /
      ∏ j : Fin n, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j)) := by
    have : 0 < Real.exp (-bias w θ c) /
        ∏ j : Fin n, factor (strength (w c.1 j)) (v (c.1, !c.2)) (v (neighbor w c j)) :=
      div_pos (Real.exp_pos _) hpv
    linarith
  exact inv_anti₀ hden_v (by linarith)

private lemma continuousOn_step {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ContinuousOn (step w θ) (box n) := by
  rw [continuousOn_pi]
  intro c
  unfold step
  apply ContinuousOn.inv₀
  · refine continuousOn_const.add (continuousOn_const.div ?_ ?_)
    · refine continuousOn_finset_prod _ fun j _ => ?_
      unfold factor
      refine continuousOn_const.add ((continuousOn_const.mul (continuous_apply _).continuousOn).div ?_ ?_)
      · exact continuousOn_const.add
          ((continuousOn_const.mul (continuousOn_const.sub (continuous_apply _).continuousOn)).mul
            (continuousOn_const.sub (continuous_apply _).continuousOn))
      · intro u hu
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (denom_ge_one (strength_nonneg _) (hu.2 _) (hu.2 _)))
    · intro u hu
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c))
  · intro u hu
    have hprod : 0 < ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c)
    have : 0 < Real.exp (-bias w θ c) /
        ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)) :=
      div_pos (Real.exp_pos _) hprod
    linarith

/-- One site-update step in `sweep`. -/
private def siteUpdate {n : ℕ} (F : State n → State n) (v : State n) (i : Fin n) : State n :=
  fun c => if c.1 = i then F v c else v c

private lemma foldl_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (u : State n), u ∈ box n →
      l.foldl (siteUpdate (step w θ)) u ∈ box n
  | [], u, hu => hu
  | i :: l, u, hu => by
    apply foldl_mem_box w θ l
    refine ⟨fun c => ?_, fun c => ?_⟩
    · dsimp [siteUpdate]; split_ifs
      · exact (step_mem_box w θ hu).1 c
      · exact hu.1 c
    · dsimp [siteUpdate]; split_ifs
      · exact (step_mem_box w θ hu).2 c
      · exact hu.2 c

private lemma foldl_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (u v : State n), u ∈ box n → v ∈ box n → u ≤ v →
      l.foldl (siteUpdate (step w θ)) u ≤ l.foldl (siteUpdate (step w θ)) v
  | [], u, v, _, _, huv => huv
  | i :: l, u, v, hu, hv, huv => by
    apply foldl_mono w θ l
    · exact foldl_mem_box w θ [i] u hu
    · exact foldl_mem_box w θ [i] v hv
    · intro c; dsimp [siteUpdate]; split_ifs
      · exact step_mono w θ hu hv huv c
      · exact huv c

private lemma foldl_fixed {n : ℕ} (F : State n → State n) {p : State n} (hp : F p = p) :
    ∀ (l : List (Fin n)), l.foldl (siteUpdate F) p = p
  | [] => rfl
  | i :: l => by
    have h1 : siteUpdate F p i = p := by
      ext c; dsimp [siteUpdate]; split_ifs
      · exact congrFun hp c
      · rfl
    simp only [List.foldl_cons, h1]
    exact foldl_fixed F hp l

private lemma foldl_ge_self_and_step {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (u : State n), u ∈ box n → u ≤ step w θ u →
      u ≤ l.foldl (siteUpdate (step w θ)) u ∧
      (∀ c : Site n, c.1 ∈ l → step w θ u c ≤ l.foldl (siteUpdate (step w θ)) u c)
  | [], u, _, _ => ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | i :: l, u, hu, hule => by
    let u₁ := siteUpdate (step w θ) u i
    have hu₁_box : u₁ ∈ box n := foldl_mem_box w θ [i] u hu
    have hu_le_u₁ : u ≤ u₁ := by
      intro c; dsimp [u₁, siteUpdate]; split_ifs
      · exact hule c
      · exact le_rfl
    have hu₁_le_step : u₁ ≤ step w θ u₁ := by
      intro c; dsimp [u₁, siteUpdate]; split_ifs
      · exact step_mono w θ hu hu₁_box hu_le_u₁ c
      · exact le_trans (hule c) (step_mono w θ hu hu₁_box hu_le_u₁ c)
    obtain ⟨h1, h2⟩ := foldl_ge_self_and_step w θ l u₁ hu₁_box hu₁_le_step
    refine ⟨le_trans hu_le_u₁ h1, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hcl
    · calc step w θ u c = u₁ c := by simp [u₁, siteUpdate]
        _ ≤ l.foldl (siteUpdate (step w θ)) u₁ c := h1 c
    · calc step w θ u c ≤ step w θ u₁ c := step_mono w θ hu hu₁_box hu_le_u₁ c
        _ ≤ l.foldl (siteUpdate (step w θ)) u₁ c := h2 c hcl

private lemma sweep_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) : sweep (step w θ) u ∈ box n :=
  foldl_mem_box w θ (List.finRange n) u hu

private lemma sweep_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u v : State n} (hu : u ∈ box n) (hv : v ∈ box n) (huv : u ≤ v) :
    sweep (step w θ) u ≤ sweep (step w θ) v :=
  foldl_mono w θ (List.finRange n) u v hu hv huv

private lemma sweep_fixed {n : ℕ} (F : State n → State n) {p : State n} (hp : F p = p) :
    sweep F p = p :=
  foldl_fixed F hp (List.finRange n)

private lemma step_le_sweep {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u : State n} (hu : u ∈ box n) (hule : u ≤ step w θ u) :
    step w θ u ≤ sweep (step w θ) u := fun c =>
  (foldl_ge_self_and_step w θ (List.finRange n) u hu hule).2 c (List.mem_finRange c.1)

private lemma iter_mem_box {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    ∀ k : ℕ, (sweep (step w θ))^[k] 0 ∈ box n
  | 0 => ⟨fun _ => le_rfl, fun _ => zero_le_one⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact sweep_mem_box w θ (iter_mem_box w θ k)

private lemma iter_mono {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    Monotone (fun k : ℕ => (sweep (step w θ))^[k] 0) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero =>
    change (0 : State n) ≤ sweep (step w θ) 0
    exact (sweep_mem_box w θ ⟨fun _ => le_rfl, fun _ => zero_le_one⟩).1
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sweep_mono w θ (iter_mem_box w θ k) (iter_mem_box w θ (k + 1)) ih

private lemma iter_le_step {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (k : ℕ) :
    (sweep (step w θ))^[k] 0 ≤ step w θ ((sweep (step w θ))^[k] 0) := by
  induction k with
  | zero => exact (step_mem_box w θ ⟨fun _ => le_rfl, fun _ => zero_le_one⟩).1
  | succ k ih =>
    -- Prove `u_{k+1} ≤ F u_{k+1}` using `u_k ≤ F u_k` and `sweep` preserving `v ≤ F v`.
    -- Actually `foldl_ge_self_and_step` shows each `siteUpdate` preserves `v ≤ F v`!
    have hpres : ∀ (l : List (Fin n)) (v : State n), v ∈ box n → v ≤ step w θ v →
        l.foldl (siteUpdate (step w θ)) v ≤ step w θ (l.foldl (siteUpdate (step w θ)) v) := by
      intro l
      induction l with
      | nil => intro v _ hv; exact hv
      | cons i l ihl =>
        intro v hv hvle
        let v₁ := siteUpdate (step w θ) v i
        have hv₁_box : v₁ ∈ box n := foldl_mem_box w θ [i] v hv
        have hv_le_v₁ : v ≤ v₁ := by
          intro c; dsimp [v₁, siteUpdate]; split_ifs
          · exact hvle c
          · exact le_rfl
        have hv₁_le : v₁ ≤ step w θ v₁ := by
          intro c; dsimp [v₁, siteUpdate]; split_ifs
          · exact step_mono w θ hv hv₁_box hv_le_v₁ c
          · exact le_trans (hvle c) (step_mono w θ hv hv₁_box hv_le_v₁ c)
        exact ihl v₁ hv₁_box hv₁_le
    rw [Function.iterate_succ_apply']
    exact hpres (List.finRange n) ((sweep (step w θ))^[k] 0) (iter_mem_box w θ k) ih

/-- Sigmoid Lipschitz bound: `sigmoid x - sigmoid y ≤ (1 / 4) * (x - y)` for `y ≤ x`. -/
private lemma sigmoid_sub_le {x y : ℝ} (hyx : y ≤ x) :
    Real.sigmoid x - Real.sigmoid y ≤ (1 / 4 : ℝ) * (x - y) := by
  have hdiff : ∀ t ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ Real.sigmoid t :=
    fun t _ => (Real.hasDerivAt_sigmoid t).differentiableAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.sigmoid t‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    rw [(Real.hasDerivAt_sigmoid t).deriv, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ Real.sigmoid t := Real.sigmoid_nonneg t
    have h1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
    constructor <;> nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyx)] at hlip
  exact le_trans (le_abs_self _) hlip

private lemma step_sub_le_rowSlope {n : ℕ} (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    {u p : State n} (hu : u ∈ box n) (hp : p ∈ box n) (hup : u ≤ p)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ c, p c - u c ≤ δ) (c : Site n) :
    step w θ p c - step w θ u c ≤ rowSlope w c.1 * δ := by
  set Pu := ∏ j : Fin n, factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))
  set Pp := ∏ j : Fin n, factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j))
  have hPu_pos : 0 < Pu := lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w u hu c)
  have hPp_pos : 0 < Pp := lt_of_lt_of_le zero_lt_one (prod_factor_ge_one w p hp c)
  have hstep_u : step w θ u c = Real.sigmoid (bias w θ c + Real.log Pu) := by
    unfold step Real.sigmoid
    congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Pu), Real.exp_log hPu_pos, div_eq_mul_inv]
  have hstep_p : step w θ p c = Real.sigmoid (bias w θ c + Real.log Pp) := by
    unfold step Real.sigmoid
    congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Pp), Real.exp_log hPp_pos, div_eq_mul_inv]
  have hlog_le : Real.log Pu ≤ Real.log Pp := by
    apply Real.log_le_log hPu_pos
    apply Finset.prod_le_prod
    · intro j _
      exact le_trans zero_le_one (factor_ge_one (strength_nonneg _) (hu.2 _) (hu.1 _) (hu.2 _))
    · intro j _
      exact factor_mono (strength_nonneg _) (hu.2 _) (hp.2 _) (hup _)
        (hu.1 _) (hu.2 _) (hp.2 _) (hup _)
  rw [hstep_p, hstep_u]
  have hsig := sigmoid_sub_le (show bias w θ c + Real.log Pu ≤ bias w θ c + Real.log Pp by linarith)
  have hlog_diff : Real.log Pp - Real.log Pu =
      ∑ j : Fin n,
        (Real.log (factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j))) -
         Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j)))) := by
    have hPplog : Real.log Pp =
        ∑ j : Fin n, Real.log (factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j))) :=
      Real.log_prod fun j _ =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (factor_ge_one (strength_nonneg _) (hp.2 _) (hp.1 _) (hp.2 _)))
    have hPulog : Real.log Pu =
        ∑ j : Fin n, Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) :=
      Real.log_prod fun j _ =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (factor_ge_one (strength_nonneg _) (hu.2 _) (hu.1 _) (hu.2 _)))
    rw [hPplog, hPulog, Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      Real.log (factor (strength (w c.1 j)) (p (c.1, !c.2)) (p (neighbor w c j))) -
      Real.log (factor (strength (w c.1 j)) (u (c.1, !c.2)) (u (neighbor w c j))) ≤
        (strength (w c.1 j) + 2 * (strength (w c.1 j)) ^ 2) * δ := by
    intro j
    set a := strength (w c.1 j)
    have ha : 0 ≤ a := strength_nonneg _
    set fp := factor a (p (c.1, !c.2)) (p (neighbor w c j))
    set fu := factor a (u (c.1, !c.2)) (u (neighbor w c j))
    have hfu_ge : 1 ≤ fu := factor_ge_one ha (hu.2 _) (hu.1 _) (hu.2 _)
    have hfp_ge : 1 ≤ fp := factor_ge_one ha (hp.2 _) (hp.1 _) (hp.2 _)
    have hfu_le_fp : fu ≤ fp :=
      factor_mono ha (hu.2 _) (hp.2 _) (hup _) (hu.1 _) (hu.2 _) (hp.2 _) (hup _)
    have h1 : Real.log fp - Real.log fu ≤ fp - fu := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have hlog1 : Real.log (fp / fu) ≤ fp / fu - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      have hdiv1 : fp / fu - 1 = (fp - fu) / fu := by field_simp [ne_of_gt (by linarith : 0 < fu)]
      have hdiv2 : (fp - fu) / fu ≤ (fp - fu) / 1 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_one hfu_ge
      linarith
    have h2 : fp - fu ≤ a ^ 2 * (p (c.1, !c.2) - u (c.1, !c.2)) +
        (a + a ^ 2) * (p (neighbor w c j) - u (neighbor w c j)) :=
      factor_sub_le ha (hu.1 (c.1, !c.2)) (hu.2 (c.1, !c.2)) (hp.2 (c.1, !c.2)) (hup (c.1, !c.2))
        (hu.1 (neighbor w c j)) (hu.2 (neighbor w c j)) (hp.2 (neighbor w c j)) (hup (neighbor w c j))
    have h3 : a ^ 2 * (p (c.1, !c.2) - u (c.1, !c.2)) +
        (a + a ^ 2) * (p (neighbor w c j) - u (neighbor w c j)) ≤
        (a + 2 * a ^ 2) * δ := by
      have hdv : p (c.1, !c.2) - u (c.1, !c.2) ≤ δ := hdiff _
      have hdz : p (neighbor w c j) - u (neighbor w c j) ≤ δ := hdiff _
      have hv1 : a ^ 2 * (p (c.1, !c.2) - u (c.1, !c.2)) ≤ a ^ 2 * δ :=
        mul_le_mul_of_nonneg_left hdv (sq_nonneg a)
      have hz1 : (a + a ^ 2) * (p (neighbor w c j) - u (neighbor w c j)) ≤ (a + a ^ 2) * δ :=
        mul_le_mul_of_nonneg_left hdz (by nlinarith)
      linarith
    linarith
  have hsum : Real.log Pp - Real.log Pu ≤
      (∑ j : Fin n, (strength (w c.1 j) + 2 * (strength (w c.1 j)) ^ 2)) * δ := by
    rw [hlog_diff, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hterm j
  unfold rowSlope
  linarith

end OMA_mo_120602

theorem OMA.solution : type_of% @OMA.S_mo_120602.main := by
  intro n w θ
  dsimp only
  set F := OMA.S_mo_120602.step w θ
  set u : ℕ → OMA.S_mo_120602.State n := fun k => (OMA.S_mo_120602.sweep F)^[k] 0
  -- Define `p` as the coordinatewise supremum of the monotone sequence `u k` in `[0, 1]`.
  let p : OMA.S_mo_120602.State n := fun c => ⨆ k : ℕ, u k c
  have hu_box : ∀ k, u k ∈ OMA.S_mo_120602.box n := OMA_mo_120602.iter_mem_box w θ
  have hu_mono : Monotone u := OMA_mo_120602.iter_mono w θ
  have hu_bdd : ∀ c, BddAbove (Set.range fun k => u k c) := fun c =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hu_box k).2 c⟩
  have hu_le_p : ∀ k, u k ≤ p := fun k c => le_ciSup (hu_bdd c) k
  have hp_box : p ∈ OMA.S_mo_120602.box n := by
    refine ⟨fun c => le_trans ((hu_box 0).1 c) (hu_le_p 0 c), fun c => ?_⟩
    exact ciSup_le fun k => (hu_box k).2 c
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds p) := by
    rw [tendsto_pi_nhds]
    intro c
    exact tendsto_atTop_ciSup (fun i j hij => hu_mono hij c) (hu_bdd c)
  have hFu_tendsto : Filter.Tendsto (fun k => F (u k)) Filter.atTop (nhds (F p)) :=
    ((OMA_mo_120602.continuousOn_step w θ).continuousWithinAt hp_box).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Filter.Eventually.of_forall hu_box))
  have hp_fixed : F p = p := by
    ext c
    have h1 : p c ≤ F p c := by
      have hle : ∀ k, u k c ≤ F (u k) c := fun k => OMA_mo_120602.iter_le_step w θ k c
      exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hu_tendsto) c)
        ((tendsto_pi_nhds.mp hFu_tendsto) c) (Filter.Eventually.of_forall hle)
    have h2 : F p c ≤ p c := by
      have hle : ∀ k, F (u k) c ≤ u (k + 1) c := fun k => by
        change OMA.S_mo_120602.step w θ (u k) c ≤ (OMA.S_mo_120602.sweep F)^[k + 1] 0 c
        rw [Function.iterate_succ_apply']
        exact OMA_mo_120602.step_le_sweep w θ (hu_box k) (OMA_mo_120602.iter_le_step w θ k) c
      have hu1_tendsto : Filter.Tendsto (fun k => u (k + 1) c) Filter.atTop (nhds (p c)) :=
        ((tendsto_pi_nhds.mp hu_tendsto) c).comp (Filter.tendsto_add_atTop_nat 1)
      exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hFu_tendsto) c)
        hu1_tendsto (Filter.Eventually.of_forall hle)
    exact le_antisymm h2 h1
  have hp_least : ∀ v ∈ OMA.S_mo_120602.box n, F v = v → p ≤ v := by
    intro v hvbox hFv c
    apply ciSup_le
    intro k
    have hulev : u k ≤ v := by
      induction k with
      | zero => exact hvbox.1
      | succ k ih =>
        change (OMA.S_mo_120602.sweep F)^[k + 1] 0 ≤ v
        rw [Function.iterate_succ_apply', ← OMA_mo_120602.sweep_fixed F hFv]
        exact OMA_mo_120602.sweep_mono w θ (hu_box k) hvbox ih
    exact hulev c
  refine ⟨p, hp_box, hp_fixed, hp_least, hu_le_p, ?_, ?_, ?_⟩
  · -- Existence of a positive accuracy certificate `κ > 0` for any `ε > 0`
    intro ε hε
    let K : Set (OMA.S_mo_120602.State n) :=
      OMA.S_mo_120602.box n ∩ {z | z ≤ F z} ∩
        {z | ∀ q ∈ OMA.S_mo_120602.box n, F q = q → ∃ i, ε ≤ q i - z i}
    have hbox_compact : IsCompact (OMA.S_mo_120602.box n) := by
      have heq : OMA.S_mo_120602.box n = Set.pi Set.univ (fun _ : OMA.S_mo_120602.Site n => Set.Icc (0 : ℝ) 1) := by
        ext z; simp [OMA.S_mo_120602.box, Pi.le_def]
      rw [heq]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hK_compact : IsCompact K := by
      -- `K` is a closed subset of the compact set `box n`
      have h1 : IsClosed (OMA.S_mo_120602.box n ∩ {z | z ≤ F z}) := by
        have heq : OMA.S_mo_120602.box n ∩ {z | z ≤ F z} =
            OMA.S_mo_120602.box n ∩ ⋂ c : OMA.S_mo_120602.Site n,
              (OMA.S_mo_120602.box n ∩ {z | z c ≤ F z c}) := by
          ext z
          constructor
          · rintro ⟨hb, hle⟩
            exact ⟨hb, Set.mem_iInter.mpr fun c => ⟨hb, hle c⟩⟩
          · rintro ⟨hb, hall⟩
            exact ⟨hb, fun c => (Set.mem_iInter.mp hall c).2⟩
        rw [heq]
        refine hbox_compact.isClosed.inter (isClosed_iInter fun c => ?_)
        have hcont_c : ContinuousOn (fun z => F z c - z c) (OMA.S_mo_120602.box n) :=
          ((continuous_apply c).continuousOn.comp (OMA_mo_120602.continuousOn_step w θ)
            (Set.mapsTo_univ _ _)).sub (continuous_apply c).continuousOn
        have hset : OMA.S_mo_120602.box n ∩ {z | z c ≤ F z c} =
            OMA.S_mo_120602.box n ∩ (fun z => F z c - z c) ⁻¹' Set.Ici 0 := by
          ext z; simp [sub_nonneg]
        rw [hset]
        exact hcont_c.preimage_isClosed_of_isClosed hbox_compact.isClosed isClosed_Ici
      have h2 : IsClosed {z : OMA.S_mo_120602.State n |
          ∀ q ∈ OMA.S_mo_120602.box n, F q = q → ∃ i, ε ≤ q i - z i} := by
        have heq : {z : OMA.S_mo_120602.State n |
            ∀ q ∈ OMA.S_mo_120602.box n, F q = q → ∃ i, ε ≤ q i - z i} =
            ⋂ (q : OMA.S_mo_120602.State n) (_ : q ∈ OMA.S_mo_120602.box n ∧ F q = q),
              ⋃ i : OMA.S_mo_120602.Site n, {z | ε ≤ q i - z i} := by
          ext z; simp
        rw [heq]
        refine isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => ?_
        exact isClosed_le continuous_const (continuous_const.sub (continuous_apply i))
      exact hbox_compact.of_isClosed_subset (h1.inter h2) (fun z hz => hz.1.1)
    by_cases hKne : K.Nonempty
    · let g : OMA.S_mo_120602.State n → ℝ := fun z => ∑ i : OMA.S_mo_120602.Site n, (F z i - z i)
      have hg_cont : ContinuousOn g K := by
        refine continuousOn_finset_sum _ fun i _ => ?_
        exact ((continuous_apply i).continuousOn.comp
          ((OMA_mo_120602.continuousOn_step w θ).mono (fun z hz => hz.1.1))
          (Set.mapsTo_univ _ _)).sub (continuous_apply i).continuousOn
      obtain ⟨z0, hz0K, hz0min⟩ := hK_compact.exists_isMinOn hKne hg_cont
      have hpos : 0 < g z0 := by
        have hnn : ∀ i, 0 ≤ F z0 i - z0 i := fun i => sub_nonneg.mpr (hz0K.1.2 i)
        have hge : 0 ≤ g z0 := Finset.sum_nonneg fun i _ => hnn i
        rcases eq_or_lt_of_le hge with hzero | hpos
        · exfalso
          have hall : ∀ i ∈ (Finset.univ : Finset (OMA.S_mo_120602.Site n)), F z0 i - z0 i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hzero.symm
          have hFz0 : F z0 = z0 := funext fun i => sub_eq_zero.mp (hall i (Finset.mem_univ i))
          obtain ⟨i, hi⟩ := hz0K.2 z0 hz0K.1.1 hFz0
          linarith
        · exact hpos
      refine ⟨g z0, hpos, fun z hzbox hzle hfar => hz0min ⟨⟨hzbox, hzle⟩, hfar⟩⟩
    · refine ⟨1, zero_lt_one, fun z hzbox hzle hfar => (hKne ⟨z, ⟨hzbox, hzle⟩, hfar⟩).elim⟩
  · -- Convergence rate from certificate
    intro ε κ hε hκ hcert k hk i
    by_contra hnot
    push_neg at hnot
    have hstep_gain : ∀ m < k, κ ≤ ∑ c : OMA.S_mo_120602.Site n, (u (m + 1) c - u m c) := by
      intro m hm
      have hfar : ∀ q ∈ OMA.S_mo_120602.box n, F q = q → ∃ c, ε ≤ q c - u m c := by
        intro q hqbox hFq
        refine ⟨i, ?_⟩
        have h1 : p i ≤ q i := hp_least q hqbox hFq i
        have h2 : u m i ≤ u k i := hu_mono (le_of_lt hm) i
        linarith
      have hc1 : κ ≤ ∑ c : OMA.S_mo_120602.Site n, (F (u m) c - u m c) :=
        hcert (u m) (hu_box m) (OMA_mo_120602.iter_le_step w θ m) hfar
      have hc2 : ∑ c : OMA.S_mo_120602.Site n, (F (u m) c - u m c) ≤
          ∑ c : OMA.S_mo_120602.Site n, (u (m + 1) c - u m c) := by
        apply Finset.sum_le_sum
        intro c _
        have hle : F (u m) c ≤ u (m + 1) c := by
          change OMA.S_mo_120602.step w θ (u m) c ≤ (OMA.S_mo_120602.sweep F)^[m + 1] 0 c
          rw [Function.iterate_succ_apply']
          exact OMA_mo_120602.step_le_sweep w θ (hu_box m) (OMA_mo_120602.iter_le_step w θ m) c
        linarith
      exact le_trans hc1 hc2
    have hsum_gain : (k : ℝ) * κ ≤ ∑ c : OMA.S_mo_120602.Site n, (u k c - u 0 c) := by
      calc (k : ℝ) * κ
          = ∑ _m ∈ Finset.range k, κ := by simp
        _ ≤ ∑ m ∈ Finset.range k, ∑ c : OMA.S_mo_120602.Site n, (u (m + 1) c - u m c) :=
            Finset.sum_le_sum fun m hm => hstep_gain m (Finset.mem_range.mp hm)
        _ = ∑ c : OMA.S_mo_120602.Site n, ∑ m ∈ Finset.range k, (u (m + 1) c - u m c) :=
            Finset.sum_comm
        _ = ∑ c : OMA.S_mo_120602.Site n, (u k c - u 0 c) := by
            congr 1; ext c; exact Finset.sum_range_sub (fun m => u m c) k
    have hsum_le : ∑ c : OMA.S_mo_120602.Site n, (u k c - u 0 c) ≤ 2 * (n : ℝ) := by
      have h1 : ∑ c : OMA.S_mo_120602.Site n, (u k c - u 0 c) ≤
          ∑ _c : OMA.S_mo_120602.Site n, (1 : ℝ) :=
        Finset.sum_le_sum fun c _ => by
          have h0 : u 0 c = 0 := rfl
          have hk1 : u k c ≤ 1 := (hu_box k).2 c
          linarith
      have hcard : (∑ _c : OMA.S_mo_120602.Site n, (1 : ℝ)) = 2 * (n : ℝ) := by
        simp [OMA.S_mo_120602.Site]; ring
      linarith
    linarith
  · -- Closed-form geometric bound for weak interactions
    intro q hq0 hq1 hslope k
    induction k with
    | zero =>
      intro c
      change p c - u 0 c ≤ q ^ 0
      have h0 : u 0 c = 0 := rfl
      rw [h0, sub_zero, pow_zero]
      exact hp_box.2 c
    | succ k ih =>
      intro c
      have hle : F (u k) c ≤ u (k + 1) c := by
        change OMA.S_mo_120602.step w θ (u k) c ≤ (OMA.S_mo_120602.sweep F)^[k + 1] 0 c
        rw [Function.iterate_succ_apply']
        exact OMA_mo_120602.step_le_sweep w θ (hu_box k) (OMA_mo_120602.iter_le_step w θ k) c
      have hdiff : p c - u (k + 1) c ≤ F p c - F (u k) c := by
        rw [hp_fixed]; linarith
      have hbound := OMA_mo_120602.step_sub_le_rowSlope w θ (hu_box k) hp_box (hu_le_p k)
        (pow_nonneg hq0 k) ih c
      have hmul : OMA.S_mo_120602.rowSlope w c.1 * q ^ k ≤ q * q ^ k :=
        mul_le_mul_of_nonneg_right (hslope c.1) (pow_nonneg hq0 k)
      change p c - u (k + 1) c ≤ q ^ (k + 1)
      rw [pow_succ']
      linarith
