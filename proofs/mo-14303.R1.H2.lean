import OMAReductions.R_mo_14303_R1

-- Credit: @manolosake
-- Phase coordinates from @UlteriorAI's reduction, PR #189149.
open Set MeasureTheory Filter Topology

private noncomputable def posCell (d : ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  u + d^2 / 2 * (-1 : ℝ)^j * (u - j) * (u - j - 1)

private noncomputable def velCell (d : ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  1/d + d * (-1 : ℝ)^j * (u - j - 1/2)

private noncomputable def posPhase (d u : ℝ) := posCell d ⌊u⌋ u
private noncomputable def velPhase (d u : ℝ) := velCell d ⌊u⌋ u

private lemma agree (d : ℝ) (j : ℤ) {u : ℝ} (hu : u ∈ Icc (j : ℝ) (j+1)) :
    posPhase d u = posCell d j u ∧ velPhase d u = velCell d j u := by
  rcases lt_or_eq_of_le hu.2 with h | h
  · simp only [posPhase, velPhase, Int.floor_eq_iff.mpr ⟨hu.1,h⟩, and_self]
  · subst u
    unfold posPhase velPhase posCell velCell
    rw [Int.floor_add_one, Int.floor_intCast, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    push_cast
    constructor <;> ring

private lemma cellContinuous {f : ℝ → ℝ}
    (hf : ∀ j : ℤ, ContinuousOn f (Icc (j : ℝ) (j+1))) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  let j := ⌊u⌋
  have hj : (j : ℝ) ≤ u := Int.floor_le u
  have hu : u < (j : ℝ) + 1 := Int.lt_floor_add_one u
  have hleft := hf (j-1)
  push_cast at hleft
  rw [sub_add_cancel] at hleft
  have h := hleft.union_of_isClosed (hf j) isClosed_Icc isClosed_Icc
  apply h.continuousAt
  refine mem_of_superset (Ioo_mem_nhds (show (j:ℝ) - 1 < u by linarith) hu) ?_
  intro t ht
  rcases le_total t (j:ℝ) with l | l
  · exact Or.inl ⟨ht.1.le, l⟩
  · exact Or.inr ⟨l, ht.2.le⟩

private lemma floor_posPhase (d : ℝ) (hd : 0 < d) (hd' : d < 1) (u : ℝ) :
    ⌊posPhase d u⌋ = ⌊u⌋ := by
  let v := u - ⌊u⌋
  have hv : 0 ≤ v := sub_nonneg.mpr (Int.floor_le u)
  have hv' : v < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hc : |d^2/2 * (-1:ℝ)^⌊u⌋| < 1 := by
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one, abs_of_nonneg (by positivity)]
    nlinarith
  have hbound : |d^2/2 * (-1:ℝ)^⌊u⌋ * v * (v-1)| ≤ v * (1-v) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_neg (sub_neg.mpr hv'), neg_sub]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv hc.le) (by linarith)
  have hb := abs_le.mp hbound
  rw [Int.floor_eq_iff]
  change (⌊u⌋ : ℝ) ≤ u + d^2/2 * (-1:ℝ)^⌊u⌋ * v * (v-1) ∧
    u + d^2/2 * (-1:ℝ)^⌊u⌋ * v * (v-1) < (⌊u⌋ : ℝ) + 1
  have he : u = v + ⌊u⌋ := (sub_add_cancel _ _).symm
  constructor
  · nlinarith [hb.1, sq_nonneg v]
  · nlinarith [hb.2, sq_pos_of_pos (sub_pos.mpr hv')]

/-- Split an interval at successive integer values of an increasing phase. -/
private lemma partitionPhase (u : ℝ → ℝ) (hc : Continuous u)
    (R : ℝ → ℝ → Prop) (a b : ℝ) (hab : a ≤ b)
    (join : ∀ x y z, R x y → R y z → R x z)
    (piece : ∀ x y, a ≤ x → y ≤ b → x ≤ y → ∀ j : ℤ,
      (j : ℝ) ≤ u x → u y ≤ (j : ℝ) + 1 → R x y) : R a b := by
  suffices h : ∀ N : ℕ, ∀ x, a ≤ x → x ≤ b → ⌊u b⌋ ≤ ⌊u x⌋ + (N:ℤ) → R x b by
    exact h (⌊u b⌋ - ⌊u a⌋).toNat a le_rfl hab (by omega)
  intro N
  induction N with
  | zero =>
    intro x hx hxb he
    refine piece x b hx le_rfl hxb ⌊u x⌋ (Int.floor_le _) ?_
    have le : (⌊u b⌋ : ℝ) ≤ ⌊u x⌋ := by exact_mod_cast (show ⌊u b⌋ ≤ ⌊u x⌋ by omega)
    linarith [Int.lt_floor_add_one (u b)]
  | succ N ih =>
    intro x hx hxb he
    by_cases h : u b ≤ (⌊u x⌋ : ℝ) + 1
    · exact piece x b hx le_rfl hxb _ (Int.floor_le _) h
    obtain ⟨y, hy, eq⟩ := intermediate_value_Icc hxb hc.continuousOn
      (show (⌊u x⌋ : ℝ) + 1 ∈ Icc (u x) (u b) from
        ⟨(Int.lt_floor_add_one _).le, (not_le.mp h).le⟩)
    refine join x y b (piece x y hx hy.2 hy.1 _ (Int.floor_le _) eq.le)
      (ih y (hx.trans hy.1) hy.2 ?_)
    rw [eq, Int.floor_add_one, Int.floor_intCast]
    omega

private lemma phase_integrable (X : ℝ → ℝ) (hc : Continuous X) (a b : ℝ) :
    IntervalIntegrable (fun t => (-1:ℝ) ^ (⌊t⌋ + ⌊X t⌋)) volume a b := by
  have hm : Measurable (fun t => (-1:ℝ) ^ (⌊t⌋ + ⌊X t⌋)) :=
    (measurable_of_countable (fun j : ℤ => (-1:ℝ)^j)).comp
      (Int.measurable_floor.add (Int.measurable_floor.comp hc.measurable))
  apply intervalIntegrable_iff.mpr
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (uIoc a b) volume :=
    integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact hi.mono' hm.aestronglyMeasurable (ae_of_all _ (fun t => by simp))

private lemma cellDerivatives (d : ℝ) (hd : 0 < d) (j n : ℤ)
    {u : ℝ → ℝ} {t : ℝ} (hu : HasDerivAt u (1/d) t) :
    HasDerivAt (fun s => (n:ℝ) + posCell d j (u s)) (velCell d j (u t)) t ∧
    HasDerivAt (fun s => velCell d j (u s)) ((-1:ℝ)^j) t := by
  have hx := hu.sub_const (j:ℝ)
  have hp := (hu.add (((hx.const_mul (d^2/2 * (-1:ℝ)^j))).mul (hx.sub_const 1))).const_add (n:ℝ)
  have hv := ((hx.sub_const (1/2)).const_mul (d * (-1:ℝ)^j)).const_add (1/d)
  constructor
  · unfold posCell velCell
    convert hp using 1 <;> first | rfl | (field_simp; ring)
  · unfold velCell
    convert hv using 1 <;> first | rfl | field_simp

private lemma parityShift (n j : ℤ) :
    (-1:ℝ) ^ (n + (n + j)) = (-1:ℝ)^j := by
  rw [show n + (n + j) = 2*n + j by ring, zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    zpow_mul, show (-1:ℝ)^(2:ℤ) = 1 by norm_num, one_zpow, one_mul]

theorem OMA.solution : OMA.R_mo_14303_R1.H2 := by
  dsimp only [OMA.R_mo_14303_R1.H2]
  intro n d θ hd hd'
  let u (t : ℝ) := θ + (t - (n:ℝ))/d
  let X (t : ℝ) := (n:ℝ) + posPhase d (u t)
  let V (t : ℝ) := velPhase d (u t)
  let A (t : ℝ) := (-1:ℝ) ^ (⌊t⌋ + ⌊X t⌋)
  have hc : Continuous u := by unfold u; fun_prop
  have hs : StrictMono u := by
    intro a b hab
    exact add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_right hab _) hd) _
  have hu (t : ℝ) : HasDerivAt u (1/d) t :=
    (((hasDerivAt_id' t).sub_const (n:ℝ)).div_const d).const_add θ
  have hp : Continuous (posPhase d) := by
    apply cellContinuous
    intro j
    have h : Continuous (posCell d j) := by unfold posCell; fun_prop
    exact h.continuousOn.congr (fun _ hx => (agree d j hx).1)
  have hw : Continuous (velPhase d) := by
    apply cellContinuous
    intro j
    have h : Continuous (velCell d j) := by unfold velCell; fun_prop
    exact h.continuousOn.congr (fun _ hx => (agree d j hx).2)
  have hX : Continuous X := continuous_const.add (hp.comp hc)
  have hV : Continuous V := hw.comp hc
  have hA : ∀ a b, IntervalIntegrable A volume a b := phase_integrable X hX
  have un : u n = θ := by simp [u]
  have un' : u ((n:ℝ) + 1) = θ + 1/d := by simp [u]
  refine ⟨X, V, hX, hV, ?_, ?_, ?_, ?_, ?_⟩
  · unfold X
    rw [un]
    rfl
  · unfold X
    rw [un']
    rfl
  · unfold V
    rw [un]
    rfl
  · unfold V
    rw [un']
    rfl
  intro a b ha hb hab
  let R (x y : ℝ) := (∫ t in x..y, V t) = X y - X x ∧
    (∫ t in x..y, A t) = V y - V x
  refine partitionPhase u hc R a b hab ?_ ?_
  · intro x y z hxy hyz
    constructor
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hV.intervalIntegrable x y) (hV.intervalIntegrable y z), hxy.1, hyz.1]
      ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hA x y) (hA y z), hxy.2, hyz.2]
      ring
  intro x y hax hyb hxy j hj hk
  have hx : u x ∈ Icc (j:ℝ) (j+1) := ⟨hj, (hs.monotone hxy).trans hk⟩
  have hy : u y ∈ Icc (j:ℝ) (j+1) := ⟨hj.trans (hs.monotone hxy), hk⟩
  have cell {t : ℝ} (ht : t ∈ Ioo x y) : ⌊u t⌋ = j :=
    Int.floor_eq_iff.mpr ⟨hj.trans (hs ht.1).le, (hs ht.2).trans_le hk⟩
  constructor
  · change (∫ t in x..y, V t) = ((n:ℝ) + posPhase d (u y)) - ((n:ℝ) + posPhase d (u x))
    rw [(agree d j hy).1, (agree d j hx).1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => (n:ℝ) + posCell d j (u t)) hxy ?_ ?_ (hV.intervalIntegrable x y)
    · unfold posCell
      fun_prop
    · intro t ht
      unfold V velPhase
      rw [cell ht]
      exact (cellDerivatives d hd j n (hu t)).1
  · change (∫ t in x..y, A t) = velPhase d (u y) - velPhase d (u x)
    rw [(agree d j hy).2, (agree d j hx).2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => velCell d j (u t)) hxy ?_ ?_ (hA x y)
    · unfold velCell
      fun_prop
    · intro t ht
      have htime : ⌊t⌋ = n := Int.floor_eq_iff.mpr
        ⟨(ha.1.trans hax).trans ht.1.le, ht.2.trans_le (hyb.trans hb.2)⟩
      have hacc : A t = (-1:ℝ)^j := by
        unfold A X
        rw [htime, Int.floor_intCast_add, floor_posPhase d hd hd', cell ht, parityShift]
      rw [hacc]
      exact (cellDerivatives d hd j n (hu t)).2
