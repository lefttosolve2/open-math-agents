import OMAStatements.S_mo_102369

namespace OMA.S_mo_102369
noncomputable section
open MeasureTheory Filter Topology

private lemma outside {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hx : 1/2 ≤ |x|) : spike t x = 0 := by
  have h : shape.normed volume (x/t) = 0 := by
    by_contra h
    have hm : x/t ∈ Function.support (shape.normed volume) := h
    rw [shape.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos ht] at hm
    change |x| / t < 1/2 at hm
    linarith [(div_lt_iff₀ ht).mp hm]
  simp [spike, h]

private lemma masses (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (∀ x, 1 ≤ density t x) ∧ mass t domain = 5 ∧ mass t reference / mass t domain = 1/2 := by
  have hc : Continuous (spike t) :=
    continuous_const.mul (shape.continuous_normed.comp (continuous_id.div_const _))
  have total : mass t domain = 5 := by
    unfold mass density
    have h₁ : IntegrableOn (spike t) domain := hc.integrableOn_Icc
    have h₂ : IntegrableOn (fun _ : ℝ => (1:ℝ)) domain := by
      exact continuous_const.integrableOn_Icc
    rw [integral_add h₁ h₂]
    have h : (∫ x in domain, spike t x) = ∫ x, spike t x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      apply outside ht ht'
      by_contra! e
      have h := abs_lt.mp e
      exact hx ⟨by linarith, by linarith⟩
    rw [h, setIntegral_const]
    simp only [spike, integral_const_mul, Measure.integral_comp_div, shape.integral_normed,
      smul_eq_mul, abs_of_pos ht, domain, Real.volume_real_Icc]
    field_simp
    norm_num
  refine ⟨fun x => le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr ht).le
    (shape.nonneg_normed _)), total, ?_⟩
  have ref : mass t reference = ∫ _x in reference, (1:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have h := outside ht ht' (x := x) (by linarith [hx.2, neg_le_abs x])
    simp [density, h]
  rw [ref, total, setIntegral_const]
  norm_num [reference, Real.volume_real_Icc, max_def]

private lemma flowFormula (t r : ℝ) (A B : Set ℝ) (hb : MeasurableSet B) :
    flow t r A B = (1-r) * prob t (A ∩ B) + r * prob t A * prob t B := by
  have hc : Continuous (density t) :=
    (continuous_const.mul (shape.continuous_normed.comp
      (continuous_id.div_const t))).add continuous_const
  have hd : IntegrableOn (density t) domain := hc.integrableOn_Icc
  have hi : IntegrableOn (density t) (domain ∩ A) := hd.mono_set Set.inter_subset_left
  have he : (fun x => density t x * transition t r x B) =
      fun x => (1-r)*B.indicator (density t) x + (r*prob t B)*density t x := by
    funext x
    by_cases hx : x ∈ B <;> simp [transition, hx] <;> ring
  unfold flow
  rw [he, integral_add ((hi.indicator hb).const_mul _) (hi.const_mul _),
    integral_const_mul, setIntegral_indicator hb, integral_const_mul, Set.inter_assoc]
  unfold prob mass
  ring

private lemma frozen (t r : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    Frozen t r := by
  obtain ⟨hpos, hmass, hcoin⟩ := masses t ht ht'
  have hp : prob t domain = 1 := by norm_num [prob, hmass]
  have hsub : reference ⊆ domain := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hc : prob t reference = 1/2 := by
    rw [prob, Set.inter_eq_self_of_subset_right hsub]
    exact hcoin
  refine ⟨fun x hx => ?_, fun A B ha hb => ?_, fun B => ?_, fun x u v => ?_⟩
  · simp [transition, hx, hp]
  · rw [flowFormula _ _ _ _ hb, flowFormula _ _ _ _ ha, Set.inter_comm A B]
    ring
  · have hd : Continuous (density t) :=
      (continuous_const.mul (shape.continuous_normed.comp
        (continuous_id.div_const t))).add continuous_const
    have hi : IntegrableOn (density t) domain := hd.integrableOn_Icc
    have hn (x) : 0 ≤ density t x := zero_le_one.trans (hpos x)
    have h₁ : 0 ≤ prob t B := by
      rw [prob, hmass]
      exact div_nonneg (integral_nonneg hn) (by norm_num)
    have h₂ : prob t B ≤ 1 := by
      have hm : mass t (domain ∩ B) ≤ mass t domain :=
        setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
          (Filter.Eventually.of_forall fun _ h => h.1)
      rw [prob, div_le_iff₀ (show 0 < mass t domain by linarith), one_mul]
      exact hm
    refine ⟨h₁, h₂, fun x => ?_, fun h => ?_⟩
    · unfold transition
      apply le_add_of_nonneg_left
      apply mul_nonneg (sub_nonneg.mpr hr')
      by_cases h : x ∈ B <;> simp [h]
    · apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · exact sub_nonneg.mpr (mul_le_one₀ hr' h₁ h₂)
      · exact sub_lt_self _ (mul_pos hr h)
  · by_cases h : x ∈ reference
    · have hm : -3 ≤ x ∧ x ≤ -(1/2) := h
      rw [if_pos hm, transition, Set.indicator_of_mem h, hc]
      ring
    · have hm : ¬ (-3 ≤ x ∧ x ≤ -(1/2)) := h
      rw [if_neg hm, transition, Set.indicator_of_notMem h, hc]
      ring

private lemma moments (r : ℕ → ℝ) (n : ℕ) (A B D : ℝ) :
    expect r n (fun s b => A*s^2+B*(s*spin b)+D) =
      A*varianceTerm r n+B*cross r n+D := by
  induction n generalizing A B D with
  | zero => simp [expect, cross, varianceTerm]
  | succ n ih =>
    rw [expect, varianceTerm, cross]
    convert (ih A ((2*A+B)*(1-r n)) (A+B+D)) using 1
    · congr 1
      funext s b
      cases b <;> simp only [spin, Bool.false_eq_true, ↓reduceIte] <;> ring
    · ring

private lemma monotoneExpect {r : ℕ → ℝ} (hr : Valid r) (n : ℕ)
    (F G : ℝ → Bool → ℝ) (h : ∀ s b, |s| ≤ (n:ℝ) → F s b ≤ G s b) :
    expect r n F ≤ expect r n G := by
  induction n generalizing F G with
  | zero => exact h 0 true (by simp)
  | succ n ih =>
    rw [expect, expect]
    refine ih _ _ (fun s b hs => ?_)
    have plus : |s + 1| ≤ ((n+1:ℕ):ℝ) := by
      simpa using (abs_add_le s 1).trans (add_le_add hs (le_refl |(1:ℝ)|))
    have minus : |s - 1| ≤ ((n+1:ℕ):ℝ) := by
      simpa using (abs_sub s 1).trans (add_le_add hs (le_refl |(1:ℝ)|))
    refine add_le_add (mul_le_mul_of_nonneg_left (h _ _ ?_) (sub_nonneg.mpr (hr n).2))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (h _ _ plus) (h _ _ minus)) (by norm_num)) (hr n).1.le)
    cases b
    · simpa [spin, sub_eq_add_neg] using minus
    · simpa [spin] using plus

private lemma compare (u : ℝ) (hu : |u| ≤ 1) :
    u^2 ≤ (5 / max (1/2) (1+u) - 5)^2 ∧
    (5 / max (1/2) (1+u) - 5)^2 ≤ 100*u^2 := by
  have h := abs_le.mp hu
  rcases le_total (1+u) (1/2) with e|e
  · rw [max_eq_left e]
    constructor <;> nlinarith
  rw [max_eq_right e, show (5/(1+u)-5) = -5*u/(1+u) by
    field_simp [show 0 < 1+u by linarith]; ring, div_pow]
  have hp : 0 < (1+u)^2 := sq_pos_of_pos (by linarith)
  have ha : (1+u)^2 ≤ 25 := by nlinarith
  have hb : 1/4 ≤ (1+u)^2 := by nlinarith
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg u)]
  · linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg u)]

private lemma riskBound (r : ℕ → ℝ) (hr : Valid r) (n : ℕ) (hn : 0 < n) :
    varianceTerm r n / (n:ℝ)^2 ≤ risk r n ∧
    risk r n ≤ 100 * (varianceTerm r n / (n:ℝ)^2) := by
  have h (c : ℝ) : expect r n (fun s _ => c * (s/n)^2) = c * (varianceTerm r n / (n:ℝ)^2) := by
    convert (moments r n (c / (n:ℝ)^2) 0 0) using 1
    · congr 1
      funext s b
      rw [div_pow]
      ring
    · ring
  have ss (s : ℝ) (hs : |s| ≤ (n:ℝ)) : |s/n| ≤ 1 := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  constructor
  · rw [← one_mul (varianceTerm r n / _), ← h]
    apply monotoneExpect hr
    intro s b hs
    simpa only [estimate, one_mul] using (compare _ (ss s hs)).1
  · rw [← h]
    apply monotoneExpect hr
    intro s b hs
    exact (compare _ (ss s hs)).2

private lemma fast (r : ℕ → ℝ) (hr : Valid r) (δ : ℝ) (hd : 0 < δ)
    (n : ℕ) (hn : 0 < n) (hmin : ∀ i < n, δ ≤ r i) : risk r n ≤ 200 / (δ*n) := by
  have bounds (k : ℕ) (hk : k ≤ n) : δ * cross r k ≤ 1 ∧ δ * varianceTerm r k ≤ 2*(k:ℝ) := by
    induction k with
    | zero => simp [cross, varianceTerm]
    | succ k ih =>
      specialize ih (Nat.le_of_succ_le hk)
      have h := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hr k).2)
      rw [cross, varianceTerm, Nat.cast_succ]
      constructor <;> linarith [ih.2, hmin k hk]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (riskBound r hr n hn).2.trans ?_
  field_simp
  linarith [(bounds n le_rfl).2]

private def width (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

/-- Advance to the next level as soon as the new refresh probability
exceeds the square root threshold for this sample count. -/
private def stage (R : ℝ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if R 1 ≤ R (width (stage R n + 1)) * Real.sqrt (((n+1:ℕ):ℝ)+1)
    then stage R n + 1 else stage R n

private lemma schedule (R : ℝ → ℝ) (hr : ∀ t, 0 < t → t ≤ 1 → 0 < R t ∧ R t ≤ 1) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ i, 0 < ε i ∧ ε i ≤ 1) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (risk (fun i => R (ε i))) atTop (𝓝 0) := by
  have h1 := (hr 1 one_pos le_rfl).1
  have hw (m : ℕ) : 0 < width m ∧ width m ≤ 1 := by
    unfold width
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp (m : ℕ) := (hr _ (hw m).1 (hw m).2).1
  have hm : Monotone (stage R) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stage]
    split <;> omega
  have hg : Tendsto (stage R) atTop atTop := by
    apply hm.tendsto_atTop_atTop
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      have htail : Tendsto (fun j : ℕ => R (width (k+1)) * Real.sqrt (j:ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (hp _)
      obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop n).and (htail.eventually
        (eventually_ge_atTop (R 1)))).exists
      have hkj := hn.trans (hm hj)
      refine ⟨j+1, ?_⟩
      rcases hkj.eq_or_lt with heq | hlt
      · have hh : R 1 ≤ R (width (k+1)) * Real.sqrt (((j+1:ℕ):ℝ)+1) :=
          hj'.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by push_cast; linarith)) (hp _).le)
        rw [stage, ← heq, if_pos hh]
      · exact hlt.trans_le (hm (Nat.le_succ j))
  have hbound (i : ℕ) : R 1 ≤ R (width (stage R i)) * Real.sqrt ((i:ℝ)+1) := by
    induction i with
    | zero => simp [width, stage]
    | succ i ih =>
      rw [stage]
      split
      · assumption
      · exact ih.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by push_cast; linarith)) (hp _).le)
  let ε (i : ℕ) := width (stage R i)
  have hv : Valid (fun i => R (ε i)) := fun i => hr _ (hw _).1 (hw _).2
  refine ⟨ε, ?_, fun i => hw _, tendsto_one_div_add_atTop_nhds_zero_nat.comp hg, ?_⟩
  · intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hm hij) _)
  have hu : Tendsto (fun n : ℕ => 200 / (R 1 * Real.sqrt (n:ℝ))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop h1).const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with n
    have h := monotoneExpect hv n (fun _ _ => 0) (fun s _ => (estimate n s - 5)^2)
      (fun _ _ _ => sq_nonneg _)
    have hz := moments (fun i => R (ε i)) n 0 0 0
    simp only [zero_mul, zero_add] at hz
    rw [hz] at h
    exact h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hw' : ∀ i < n, R 1 / Real.sqrt (n:ℝ) ≤ R (ε i) := by
    intro i hi
    rw [div_le_iff₀ hs]
    exact (hbound i).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hi)) (hp _).le)
  have heq : R 1 / Real.sqrt (n:ℝ) * (n:ℝ) = R 1 * Real.sqrt (n:ℝ) := by
    field_simp
    nlinarith [Real.sq_sqrt hn'.le]
  rw [← heq]
  exact fast _ hv _ (div_pos h1 hs) n hn hw'

private lemma slow (r : ℕ → ℝ) (hr : Valid r)
    (hs : ∀ i, r i * (i:ℝ) ≤ 1/2)
    (n : ℕ) (hn : 0 < n) : 1/2 ≤ risk r n := by
  have bounds (k : ℕ) : (k:ℝ)/2 ≤ cross r k ∧ (k:ℝ)^2 / 2 ≤ varianceTerm r k := by
    induction k with
    | zero => simp [cross, varianceTerm]
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hr k).2)
      rw [cross, varianceTerm, Nat.cast_succ]
      constructor <;> linarith [ih.2, hs k]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine le_trans ?_ (riskBound r hr n hn).1
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  linarith [(bounds n).2]

private lemma adversary (ε : ℕ → ℝ) (ha : Antitone ε) (he : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    (ht : Tendsto ε atTop (𝓝 0)) :
    ∃ R : ℝ → ℝ, (∀ t, 0 < t → 0 < R t ∧ R t ≤ 1) ∧
      ∀ n : ℕ, 0 < n → 1/2 ≤ risk (fun i => R (ε i)) n := by
  classical
  have ht' (t : ℝ) (hp : 0 < t) : ∃ n, ε n < t := ((tendsto_order.mp ht).2 t hp).exists
  let R (t : ℝ) := if h : 0 < t then 1 / (2*((Nat.find (ht' t h):ℝ)+1)) else 1
  have hv (t : ℝ) (hp : 0 < t) : 0 < R t ∧ R t ≤ 1 := by
    simp only [R, dif_pos hp]
    have h : 0 ≤ (Nat.find (ht' t hp) : ℝ) := Nat.cast_nonneg _
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith
  refine ⟨R, hv, slow _ (fun i => hv _ (he i).1) ?_⟩
  intro i
  let h := ht' (ε i) (he i).1
  have hlt : i < Nat.find h := lt_of_not_ge (fun e => (Nat.find_spec h).not_ge (ha e))
  have hl : (i:ℝ) < (Nat.find h:ℝ) := by exact_mod_cast hlt
  simp only [R, dif_pos (he i).1]
  field_simp
  linarith

end
end OMA.S_mo_102369

open OMA.S_mo_102369 in
theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  exact ⟨masses, frozen, riskBound, fast, schedule, adversary⟩
