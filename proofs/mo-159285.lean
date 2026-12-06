import OMAStatements.S_mo_159285

/-!
# Proof

Separate each input cell by its position relative to the output cell.
The cells to its left contribute a first moment. The remaining cells
contribute a zeroth moment multiplied by time, with one Volterra
correction on the diagonal. The prescribed moments therefore determine
one inhomogeneous Volterra equation per cell.

The n-th iterate is bounded by M(Cx)^n/n! on the unit cell. This proves
convergence, justifies integrating the series term by term, and forces
every solution of the homogeneous Volterra equation to vanish. Solve
for each standard moment vector to obtain the columns of T. Consistency
of the moments is precisely Tv=v. Splitting and reassembling the
original integral gives the stated eigenfunctions. Dominated convergence
gives continuous representatives for integrable modes. At λ=0, two
primitives give the endpoint description directly.
-/

noncomputable section
namespace OMA.S_mo_159285

section
open Set MeasureTheory

noncomputable def triangular (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..x, (x-s) * v s

noncomputable def minCell (i j : ℕ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, min ((i:ℝ)+s) ((j:ℝ)+x) * v s

theorem minCell_lt {i j : ℕ} (h : i < j) (v : ℝ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) : minCell i j v x = firstMoment i v := by
  unfold minCell firstMoment
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  dsimp only
  rw [min_eq_left (by linarith [hs.2] : (i:ℝ)+s ≤ (j:ℝ)+x)]

theorem minCell_gt {i j : ℕ} (h : j < i) (v : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ 1) : minCell i j v x = ((j:ℝ)+x) * zerothMoment v := by
  unfold minCell zerothMoment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  dsimp only
  rw [min_eq_right (by linarith [hs.1] : (j:ℝ)+x ≤ (i:ℝ)+s)]

theorem minCell_self (j : ℕ) {v : ℝ → ℝ} (hv : Continuous v) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    minCell j j v x = ((j:ℝ)+x) * zerothMoment v - triangular v x := by
  let m := fun s : ℝ => min ((j:ℝ)+s) ((j:ℝ)+x) * v s
  have hm : Continuous m := ((continuous_const.add continuous_id).min continuous_const).mul hv
  have hm0 : (∫ s in (0:ℝ)..x, m s) =
      ∫ s in (0:ℝ)..x, ((j:ℝ)+x)*v s - (x-s)*v s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hx.1] at hs
    dsimp [m]
    rw [min_eq_left (by linarith [hs.2] : (j:ℝ)+s ≤ (j:ℝ)+x)]
    ring
  have hm1 : (∫ s in x..1, m s) = ∫ s in x..1, ((j:ℝ)+x)*v s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hx.2] at hs
    dsimp [m]
    rw [min_eq_right (by linarith [hs.1] : (j:ℝ)+x ≤ (j:ℝ)+s)]
  unfold minCell zerothMoment triangular
  change (∫ s in (0:ℝ)..1, m s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable 0 x)
    (hm.intervalIntegrable x 1), hm0, hm1,
    intervalIntegral.integral_sub (f := fun s => ((j:ℝ)+x)*v s) (g := fun s => (x-s)*v s)
      ((continuous_const.mul hv).intervalIntegrable 0 x)
      (((continuous_const.sub continuous_id).mul hv).intervalIntegrable 0 x),
    ← intervalIntegral.integral_const_mul ((j:ℝ)+x) v]
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_const.mul hv : Continuous (fun s => ((j:ℝ)+x)*v s)).intervalIntegrable 0 x)
    ((continuous_const.mul hv : Continuous (fun s => ((j:ℝ)+x)*v s)).intervalIntegrable x 1)
  simp only [Pi.mul_apply] at hsum
  linarith only [hsum]

end

section
open Set MeasureTheory
open scoped BigOperators

variable {N : ℕ}

noncomputable def kernelAction (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (u : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  ∑ i, G i j x * minCell i.val j.val (fun s => F i s * u i s) x

theorem decompose (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (u : Fin N → ℝ → ℝ) (hv : ∀ i, Continuous (fun s => F i s * u i s))
    (j : Fin N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    kernelAction F G u j x =
      forcing G (fun i => firstMoment i.val (fun s => F i s * u i s))
        (fun i => zerothMoment (fun s => F i s * u i s)) j x -
      G j j x * triangular (fun s => F j s * u j s) x := by
  classical
  unfold kernelAction forcing
  have hj : (∑ i : Fin N, if i = j then G i j x * triangular (fun s => F i s * u i s) x else 0) =
      G j j x * triangular (fun s => F j s * u j s) x := by simp
  rw [← hj]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_pos h, if_neg (ne_of_lt h), sub_zero, minCell_lt h _ hx.1]
  · rw [if_neg (lt_irrefl _), if_pos rfl, minCell_self i.val (hv i) hx, mul_sub]
  · rw [if_neg (not_lt_of_gt h), if_neg (ne_of_gt h), sub_zero, minCell_gt h _ hx.2]

end

section
open Set MeasureTheory intervalIntegral TopologicalSpace

theorem volterra_continuous {k : ℝ × ℝ → ℝ} (hk : Continuous k)
    {h : ℝ → ℝ} (hh : Continuous h) : Continuous (volterra k h) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (hk.mul (hh.comp continuous_snd)) continuous_id

theorem iterate_continuous {k : ℝ × ℝ → ℝ} (hk : Continuous k)
    {h : ℝ → ℝ} (hh : Continuous h) (n : ℕ) : Continuous (iterateKernel k h n) := by
  induction n with
  | zero => exact hh
  | succ n ih => exact volterra_continuous hk ih

theorem iterate_bound {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hk : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, ‖k (x,t)‖ ≤ C)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, ‖h x‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖iterateKernel k h n x‖ ≤ M * (C*x)^n/(n.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simpa [iterateKernel] using hh x hx
  | succ n ih =>
    change ‖∫ t in (0:ℝ)..x, k (x,t) * iterateKernel k h n t‖ ≤ _
    calc
      _ ≤ ∫ t in (0:ℝ)..x, (M*C^(n+1)/(n.factorial : ℝ))*t^n := by
        apply intervalIntegral.norm_integral_le_of_norm_le hx.1 _
          ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 x)
        apply ae_of_all
        intro t ht
        have ht' : t ∈ Icc (0:ℝ) x := ⟨ht.1.le,ht.2⟩
        rw [norm_mul]
        calc
          _ ≤ C * (M * (C*t)^n / (n.factorial : ℝ)) :=
            mul_le_mul (hk x hx t ht') (ih ⟨ht.1.le,ht.2.trans hx.2⟩) (norm_nonneg _) hC
          _ = _ := by
            change _ = (M*C^(n+1)/(n.factorial : ℝ))*t^n
            rw [mul_pow, pow_succ]
            ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, mul_pow]
        push_cast
        simp only [zero_pow (Nat.succ_ne_zero n),sub_zero]
        field_simp

theorem uniform_bound {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hk : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, ‖k (x,t)‖ ≤ C)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, ‖h x‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖iterateKernel k h n x‖ ≤ M * (C^n/(n.factorial : ℝ)) := by
  apply (iterate_bound hC hM hk hh n hx).trans
  rw [mul_div_assoc]
  gcongr
  · exact mul_nonneg hC hx.1
  · simpa using mul_le_mul_of_nonneg_left hx.2 hC

end

section
open Set MeasureTheory intervalIntegral TopologicalSpace Filter

theorem bounds_exist {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hk : Continuous k) (hh : Continuous h) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
    (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, ‖k (x,t)‖ ≤ C) ∧
    (∀ x ∈ Icc (0:ℝ) 1, ‖h x‖ ≤ M) := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  exact ⟨max K 0,max B 0,le_max_right _ _,le_max_right _ _,
    fun x hx t ht => (hK (x,t) ⟨hx,ht.1,ht.2.trans hx.2⟩).trans (le_max_left _ _),
    fun x hx => (hB x hx).trans (le_max_left _ _)⟩

theorem ray_continuous {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hk : Continuous k) (hh : Continuous h) :
    ContinuousOn (raySum k h) (Icc (0:ℝ) 1) := by
  obtain ⟨C,M,hC,hM,hkb,hhb⟩ := bounds_exist hk hh
  exact continuousOn_tsum (fun n => (iterate_continuous hk hh n).continuousOn)
    ((Real.summable_pow_div_factorial C).mul_left M) (fun n _ hx => uniform_bound hC hM hkb hhb n hx)

theorem ray_equation {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hk : Continuous k) (hh : Continuous h)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : raySum k h x = h x + volterra k (raySum k h) x := by
  obtain ⟨C,M,hC,hM,hkb,hhb⟩ := bounds_exist hk hh
  let f (n : ℕ) : C(ℝ,ℝ) := ⟨fun t => k (x,t) * iterateKernel k h n t,
    (hk.comp (continuous_const.prodMk continuous_id)).mul (iterate_continuous hk hh n)⟩
  have hs : Summable (fun n : ℕ => iterateKernel k h n x) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial C).mul_left M)
      (fun n => uniform_bound hC hM hkb hhb n hx)
  have summ : Summable fun n : ℕ => ‖(f n).restrict (⟨uIcc 0 x,isCompact_uIcc⟩ : Compacts ℝ)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun n : ℕ => C * (M * (C^n/(n.factorial : ℝ)))) _
      (((Real.summable_pow_div_factorial C).mul_left M).mul_left C)
    intro n
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    have ht : (t : ℝ) ∈ Icc 0 x := by simpa only [uIcc_of_le hx.1] using (show (t : ℝ) ∈ uIcc 0 x from t.property)
    change ‖k (x,t) * iterateKernel k h n t‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hkb x hx t ht) (uniform_bound hC hM hkb hhb n ⟨ht.1,ht.2.trans hx.2⟩)
      (norm_nonneg _) hC
  rw [raySum,hs.tsum_eq_zero_add]
  congr 1
  change (∑' n : ℕ, ∫ t in 0..x, f n t) = _
  rw [intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm summ]
  apply intervalIntegral.integral_congr
  intro t _
  change (∑' n : ℕ, k (x,t) * iterateKernel k h n t) = _
  rw [tsum_mul_left]
  rfl

theorem clip_mem (x : ℝ) : clipUnit x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clipUnit x = x := by
  simp [clipUnit,max_eq_right hx.1,min_eq_right hx.2]

theorem response_continuous {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hk : Continuous k) (hh : Continuous h) :
    Continuous (response k h) :=
  (ray_continuous hk hh).comp_continuous (continuous_const.min (continuous_const.max continuous_id)) clip_mem

theorem response_eq {k : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hk : Continuous k) (hh : Continuous h)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    response k h x = h x + volterra k (response k h) x := by
  rw [response, clip_eq hx, ray_equation hk hh hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  simp only [response, clip_eq (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hx.2⟩)]

end

section
open Set MeasureTheory intervalIntegral Filter

theorem volterra_congr {k : ℝ × ℝ → ℝ} {u v : ℝ → ℝ}
    (he : EqOn u v (Icc (0:ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    volterra k u x = volterra k v x := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  dsimp only
  rw [he (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hx.2⟩)]

theorem zero_fixed {k : ℝ × ℝ → ℝ} {d : ℝ → ℝ} (hk : Continuous k) (hd : Continuous d)
    (he : EqOn d (volterra k d) (Icc (0:ℝ) 1)) :
    ∀ x ∈ Icc (0:ℝ) 1, d x = 0 := by
  obtain ⟨C,M,hC,hM,hkb,hdb⟩ := bounds_exist hk hd
  have hi (n : ℕ) : EqOn (iterateKernel k d n) d (Icc (0:ℝ) 1) := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun x hx => (volterra_congr ih hx).trans (he hx).symm
  intro x hx
  have hb (n : ℕ) : ‖d x‖ ≤ M * (C^n/(n.factorial : ℝ)) := by
    simpa only [hi n hx] using uniform_bound hC hM hkb hdb n hx
  have hm := ((Real.summable_pow_div_factorial C).mul_left M).tendsto_atTop_zero
  have hz : ‖d x‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hm hb
  exact norm_le_zero_iff.mp hz

theorem volterra_sub {k : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} (hk : Continuous k)
    (hu : Continuous u) (hv : Continuous v) (x : ℝ) :
    volterra k (fun t => u t - v t) x = volterra k u x - volterra k v x := by
  let a := fun t => k (x,t)
  have ha : Continuous a := hk.comp (continuous_const.prodMk continuous_id)
  unfold volterra
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (f := fun t => a t*u t) (g := fun t => a t*v t)
    ((ha.mul hu).intervalIntegrable _ _) ((ha.mul hv).intervalIntegrable _ _)

theorem solution_unique {k : ℝ × ℝ → ℝ} {h u : ℝ → ℝ} (hk : Continuous k)
    (hh : Continuous h) (hu : Continuous u)
    (he : ∀ x ∈ Icc (0:ℝ) 1, u x = h x + volterra k u x) :
    EqOn u (response k h) (Icc (0:ℝ) 1) := by
  have hv := response_continuous hk hh
  have hd := zero_fixed hk (hu.sub hv) (d := fun t => u t - response k h t) (by
    intro x hx
    rw [volterra_sub hk hu hv x]
    dsimp only
    linarith only [he x hx,response_eq hk hh hx])
  exact fun x hx => sub_eq_zero.mp (hd x hx)

end

section
open Set MeasureTheory intervalIntegral
open scoped BigOperators

variable {N : ℕ}

noncomputable def weightedIntegral (w u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in 0..x, w s * u s

theorem integrate_combination {E : Type*} [Fintype E] (v : E → ℝ) (q : E → ℝ → ℝ)
    (hq : ∀ e, Continuous (q e)) {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    weightedIntegral w (fun s => ∑ e, v e * q e s) x =
      ∑ e, v e * weightedIntegral w (q e) x := by
  classical
  unfold weightedIntegral
  calc
    _ = ∫ s in 0..x, ∑ e, v e * (w s * q e s) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (f := fun e s => v e * (w s * q e s))
        (fun e _ => (continuous_const.mul (hw.mul (hq e))).intervalIntegrable 0 x)]
      simp only [intervalIntegral.integral_const_mul]

theorem cellKernel_cont {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j)) (l : ℝ) (j : Fin N) :
    Continuous (cellKernel F G l j) :=
  (((hG j j).comp continuous_fst).div_const _).neg.mul
    ((continuous_fst.sub continuous_snd).mul ((hF j).comp continuous_snd))

theorem volterra_cell (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ)
    (l : ℝ) (j : Fin N) (u : ℝ → ℝ) (x : ℝ) :
    volterra (cellKernel F G l j) u x =
      -(G j j x / l) * triangular (fun s => F j s * u s) x := by
  unfold volterra triangular
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [cellKernel]
  ring

theorem columnForcing_cont {G : Fin N → Fin N → ℝ → ℝ}
    (hG : ∀ i j, Continuous (G i j)) (e : MomentIndex N) (j : Fin N) :
    Continuous (columnForcing G e j) := by
  change Continuous (fun x => columnForcing G e j x)
  rcases e with ⟨i,b⟩
  cases b <;> by_cases h : i < j <;> simp [columnForcing,h] <;> fun_prop

theorem forcing_columns (G : Fin N → Fin N → ℝ → ℝ)
    (v : MomentIndex N → ℝ) (j : Fin N) (x : ℝ) :
    (∑ e, v e * columnForcing G e j x) =
      forcing G (fun i => v (i,true)) (fun i => v (i,false)) j x := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : i < j <;> simp [columnForcing,h] <;> ring

theorem column_cont {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    (l : ℝ) (e : MomentIndex N) (j : Fin N) : Continuous (column F G l e j) :=
  response_continuous (cellKernel_cont hF hG l j) ((columnForcing_cont hG e j).div_const l)

theorem reconstruct_cont {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    (l : ℝ) (v : MomentIndex N → ℝ) (j : Fin N) : Continuous (reconstruct F G l v j) := by
  exact continuous_finsetSum _ (fun e _ => continuous_const.mul (column_cont hF hG l e j))

theorem recon_equation {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    (l : ℝ) (v : MomentIndex N → ℝ) (j : Fin N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    reconstruct F G l v j x =
      forcing G (fun i => v (i,true)) (fun i => v (i,false)) j x/l +
        volterra (cellKernel F G l j) (reconstruct F G l v j) x := by
  let k := cellKernel F G l j
  have hc := cellKernel_cont hF hG l j
  have hV : volterra k (reconstruct F G l v j) x =
      ∑ e, v e * volterra k (column F G l e j) x :=
    integrate_combination v (fun e => column F G l e j) (fun e => column_cont hF hG l e j)
      (hc.comp (continuous_const.prodMk continuous_id)) x
  change _ = _ + volterra k _ x
  rw [hV, ← forcing_columns, Finset.sum_div, ← Finset.sum_add_distrib]
  unfold reconstruct
  apply Finset.sum_congr rfl
  intro e _
  have h := response_eq hc ((columnForcing_cont hG e j).div_const l) hx
  change column F G l e j x = columnForcing G e j x / l + volterra k (column F G l e j) x at h
  rw [h]
  ring

end

section
open Set MeasureTheory intervalIntegral Matrix
open scoped BigOperators

variable {N : ℕ}

noncomputable def weight (F : Fin N → ℝ → ℝ) (e : MomentIndex N) (s : ℝ) : ℝ :=
  if e.2 then ((e.1.val:ℝ)+s)*F e.1 s else F e.1 s

theorem moments_weight (F : Fin N → ℝ → ℝ) (u : Fin N → ℝ → ℝ) (e : MomentIndex N) :
    moments F u e = weightedIntegral (weight F e) (u e.1) 1 := by
  rcases e with ⟨j,b⟩
  cases b <;> simp [moments,firstMoment,zerothMoment,weightedIntegral,weight,mul_assoc]

theorem moments_reconstruct {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    (l : ℝ) (v : MomentIndex N → ℝ) :
    moments F (reconstruct F G l v) = (momentMatrix F G l).mulVec v := by
  funext e
  rw [moments_weight]
  have hw : Continuous (weight F e) := by
    rcases e with ⟨i,b⟩
    cases b <;> change Continuous (fun s => weight F _ s) <;> simp [weight] <;> fun_prop
  change weightedIntegral (weight F e) (fun s => ∑ d, v d * column F G l d e.1 s) 1 = _
  rw [integrate_combination _ _ (fun d => column_cont hF hG l d e.1) hw]
  apply Finset.sum_congr rfl
  intro d _
  change _ = moments F (column F G l d) e * v d
  rw [moments_weight,mul_comm]

theorem moments_congr {F u v : Fin N → ℝ → ℝ}
    (h : ∀ j, EqOn (u j) (v j) (Icc (0:ℝ) 1)) : moments F u = moments F v := by
  funext e
  rw [moments_weight,moments_weight]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  dsimp only
  rw [h e.1 ht]

theorem moments_zero (F : Fin N → ℝ → ℝ) : moments F (fun _ _ => 0) = 0 := by
  funext e
  simp [moments_weight,weightedIntegral]

def CellEigen (F : Fin N → ℝ → ℝ) (G : Fin N → Fin N → ℝ → ℝ) (l : ℝ)
    (u : Fin N → ℝ → ℝ) : Prop :=
  (∀ j, Continuous (u j)) ∧ (∃ j, ∃ x ∈ Icc (0:ℝ) 1, u j x ≠ 0) ∧
    ∀ j, ∀ x ∈ Icc (0:ℝ) 1, kernelAction F G u j x = l * u j x

theorem forcing_cont {G : Fin N → Fin N → ℝ → ℝ} (hG : ∀ i j, Continuous (G i j))
    (v : MomentIndex N → ℝ) (j : Fin N) :
    Continuous (fun x => forcing G (fun i => v (i,true)) (fun i => v (i,false)) j x) := by
  simp_rw [← forcing_columns G v j]
  exact continuous_finsetSum _ fun e _ => continuous_const.mul (columnForcing_cont hG e j)

theorem cell_eq_iff {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) {l : ℝ} (hl : l ≠ 0)
    {u : Fin N → ℝ → ℝ} (hu : ∀ i, Continuous (u i)) (j : Fin N)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    kernelAction F G u j x = l * u j x ↔
    u j x = forcing G (fun i => moments F u (i,true)) (fun i => moments F u (i,false)) j x / l +
      volterra (cellKernel F G l j) (u j) x := by
  rw [decompose F G u (fun i => (hF i).mul (hu i)) j hx,volterra_cell]
  simp only [moments, Bool.false_eq_true, if_false, if_true]
  constructor <;> intro h <;> field_simp [hl] at * <;> linarith only [h]

theorem eigendata {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    {l : ℝ} (hl : l ≠ 0) {u : Fin N → ℝ → ℝ} (he : CellEigen F G l u) :
    moments F u ≠ 0 ∧ (momentMatrix F G l).mulVec (moments F u) = moments F u ∧
      ∀ j, EqOn (u j) (reconstruct F G l (moments F u) j) (Icc (0:ℝ) 1) := by
  obtain ⟨hu,hn,heq⟩ := he
  let v := moments F u
  have hr (j : Fin N) : EqOn (u j) (reconstruct F G l v j) (Icc (0:ℝ) 1) := by
    have hk := cellKernel_cont hF hG l j
    have hh := (forcing_cont hG v j).div_const l
    have h₁ := solution_unique hk hh (hu j) (fun x hx => (cell_eq_iff hF hl hu j hx).mp (heq j x hx))
    have h₂ := solution_unique hk hh (reconstruct_cont hF hG l v j)
      (fun x hx => recon_equation hF hG l v j hx)
    exact h₁.trans h₂.symm
  refine ⟨?_,(moments_reconstruct hF hG l v).symm.trans (moments_congr hr).symm,hr⟩
  intro hz
  obtain ⟨j,x,hx,hn⟩ := hn
  have h := hr j hx
  change u j x = reconstruct F G l (moments F u) j x at h
  simp [hz,reconstruct] at h
  exact hn h

theorem from_eigendata {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    {l : ℝ} (hl : l ≠ 0) (v : MomentIndex N → ℝ) (hv : v ≠ 0)
    (he : (momentMatrix F G l).mulVec v = v) : CellEigen F G l (reconstruct F G l v) := by
  have hm := (moments_reconstruct hF hG l v).trans he
  have hu := reconstruct_cont hF hG l v
  refine ⟨hu,?_,?_⟩
  · by_contra! h
    apply hv
    exact hm.symm.trans ((moments_congr (v := fun _ _ => 0) h).trans (moments_zero F))
  · intro j x hx
    apply (cell_eq_iff hF hl hu j hx).mpr
    rw [hm]
    exact recon_equation hF hG l v j hx

theorem characteristic {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i j, Continuous (G i j))
    {l : ℝ} (hl : l ≠ 0) :
    (∃ u, CellEigen F G l u) ↔ (1 - momentMatrix F G l).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    have hv := eigendata hF hG hl hu
    exact ⟨moments F u,hv.1,hv.2.1.symm⟩
  · rintro ⟨v,hv,he⟩
    exact ⟨_,from_eigendata hF hG hl v hv he.symm⟩

end

section
open Set MeasureTheory intervalIntegral
open scoped BigOperators

variable {N : ℕ}

theorem cell_mem (j : Fin N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (j.val:ℝ)+x ∈ Icc (0:ℝ) (N:ℝ) := by
  have hj : (j.val:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  exact ⟨add_nonneg (Nat.cast_nonneg _) hx.1, by linarith [hx.2]⟩

theorem cover_grid {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (N:ℝ)) :
    ∃ j : Fin N, ∃ x ∈ Icc (0:ℝ) 1, (j.val:ℝ)+x = t := by
  by_cases h : t < (N:ℝ)
  · have hi : ⌊t⌋₊ < N := Nat.floor_lt ht.1 |>.mpr h
    refine ⟨⟨_,hi⟩,t-(⌊t⌋₊:ℝ),⟨sub_nonneg.mpr (Nat.floor_le ht.1),?_⟩,?_⟩
    · linarith [Nat.lt_floor_add_one t]
    · dsimp
      ring
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    refine ⟨Fin.last m,1,⟨zero_le_one,le_rfl⟩,?_⟩
    have h' : t = (m.succ:ℝ) := le_antisymm ht.2 (le_of_not_gt h)
    simpa [h'] using (Nat.cast_succ (R := ℝ) m).symm

theorem split_integral (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0:ℝ)..(N:ℝ), f s) = ∑ i : Fin N, ∫ s in (0:ℝ)..1, f ((i.val:ℝ)+s) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i:ℝ))
    (n := N) (μ := volume) (fun k _ => hf.intervalIntegrable (k:ℝ) ((k+1:ℕ):ℝ))
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [intervalIntegral.integral_comp_add_left, Nat.cast_zero, add_zero, Nat.cast_add,
    Nat.cast_one] using h.symm

theorem assemble_continuous {K : ℝ × ℝ → ℝ} (hK : Continuous K) {u : Fin N → ℝ → ℝ}
    (hu : ∀ i, Continuous (u i)) : Continuous (assemble N K u) := by
  apply continuous_finsetSum
  intro i _
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (hK.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)).mul
    ((hu i).comp continuous_snd)

theorem assemble_grid {K : ℝ × ℝ → ℝ} {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hg : OnGrid N K F G) (u : Fin N → ℝ → ℝ) (j : Fin N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    assemble N K u ((j.val:ℝ)+x) = kernelAction F G u j x := by
  apply Finset.sum_congr rfl
  intro i _
  unfold minCell
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  dsimp only
  rw [hg i j s hs x hx]
  ring

theorem assemble_eq_integral {K : ℝ × ℝ → ℝ} (hK : Continuous K) {f : ℝ → ℝ}
    (hf : Continuous f) (t : ℝ) :
    assemble N K (slices N f) t = ∫ s in (0:ℝ)..(N:ℝ), K (s,t) * f s :=
  (split_integral N ((hK.comp (continuous_id.prodMk continuous_const)).mul hf)).symm

theorem assemble_congr {K : ℝ × ℝ → ℝ} {u v : Fin N → ℝ → ℝ}
    (he : ∀ i, EqOn (u i) (v i) (Icc (0:ℝ) 1)) (t : ℝ) :
    assemble N K u t = assemble N K v t := by
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  dsimp only
  rw [he i hs]

theorem slice_eigen {K : ℝ × ℝ → ℝ} {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hN : 0 < N) (hK : Continuous K) (hg : OnGrid N K F G)
    {l : ℝ} {f : ℝ → ℝ} (he : GlobalEigen N K l f) : CellEigen F G l (slices N f) := by
  obtain ⟨hf,⟨t,ht,htnz⟩,h⟩ := he
  obtain ⟨j,x,hx,rfl⟩ := cover_grid hN ht
  refine ⟨fun i => hf.comp (continuous_const.add continuous_id),⟨j,x,hx,htnz⟩,?_⟩
  intro i y hy
  rw [← assemble_grid hg _ i hy,assemble_eq_integral hK hf]
  exact h _ (cell_mem i hy)

theorem glue_eigen {K : ℝ × ℝ → ℝ} {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hN : 0 < N) (hK : Continuous K) (hg : OnGrid N K F G)
    {l : ℝ} (hl : l ≠ 0) {u : Fin N → ℝ → ℝ} (he : CellEigen F G l u) :
    GlobalEigen N K l (fun t => assemble N K u t / l) := by
  obtain ⟨hu,hn,heq⟩ := he
  let f := fun t => assemble N K u t / l
  have hc : Continuous f := (assemble_continuous hK hu).div_const _
  have he' (i : Fin N) : EqOn (slices N f i) (u i) (Icc (0:ℝ) 1) := by
    intro x hx
    change assemble N K u ((i.val:ℝ)+x) / l = u i x
    rw [assemble_grid hg u i hx,heq i x hx]
    field_simp
  change GlobalEigen N K l f
  obtain ⟨i,x,hx,hw⟩ := hn
  refine ⟨hc,⟨_,cell_mem i hx,?_⟩,?_⟩
  · exact fun h => hw ((he' i hx).symm.trans h)
  · intro t ht
    rw [← assemble_eq_integral (N := N) hK hc,assemble_congr he' t]
    dsimp [f]
    field_simp

end

section
open Set MeasureTheory intervalIntegral

variable {N : ℕ}

noncomputable def primitive (v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, v t

theorem primitive_deriv {v : ℝ → ℝ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (primitive v) (v x) x :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt

theorem triangular_repr {v : ℝ → ℝ} (hv : Continuous v) (x : ℝ) :
    triangular v x = x * primitive v x - primitive (fun s => s*v s) x := by
  unfold triangular primitive
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun s => x*v s) (g := fun s => s*v s)
      ((continuous_const.mul hv).intervalIntegrable _ _) ((continuous_id.mul hv).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem triangular_deriv {v : ℝ → ℝ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (triangular v) (primitive v x) x := by
  have he (s : ℝ) := triangular_repr hv s
  rw [funext he]
  have h : HasDerivAt (fun y => y * primitive v y - primitive (fun t => t*v t) y)
      (1 * primitive v x + x * v x - x * v x) x :=
    (((hasDerivAt_id x).mul (primitive_deriv hv x)).sub
      (primitive_deriv (v := fun t => t*v t) (continuous_id.mul hv) x))
  simpa only [one_mul,add_sub_cancel_right] using h

theorem first_endpoint (i : ℕ) {v : ℝ → ℝ} (hv : Continuous v) :
    firstMoment i v = ((i:ℝ)+1) * primitive v 1 - triangular v 1 := by
  rw [triangular_repr hv]
  unfold firstMoment primitive
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (f := fun s => (i:ℝ)*v s) (g := fun s => s*v s)
    ((continuous_const.mul hv).intervalIntegrable _ _) ((continuous_id.mul hv).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

theorem null_iff {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) {u : Fin N → ℝ → ℝ} (hu : ∀ i, Continuous (u i)) :
    (∀ j, ∀ x ∈ Icc (0:ℝ) 1, kernelAction F G u j x = 0) ↔ NullData F G u := by
  let v := fun i s => F i s * u i s
  have hc (i : Fin N) : Continuous (v i) := (hF i).mul (hu i)
  have hd (j : Fin N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
      kernelAction F G u j x =
        forcing G (fun i => ((i.val:ℝ)+1)*primitive (v i) 1-triangular (v i) 1)
          (fun i => primitive (v i) 1) j x - G j j x * triangular (v j) x := by
    rw [decompose F G u hc j hx]
    simp only [v,← first_endpoint _ (hc _)]
    rfl
  constructor
  · intro he
    refine ⟨fun i => triangular (v i),fun i => primitive (v i),?_,?_⟩
    · intro i
      exact ⟨by simp [triangular],by simp [primitive],triangular_deriv (hc i),primitive_deriv (hc i)⟩
    · intro j x hx
      exact sub_eq_zero.mp ((hd j hx).symm.trans (he j x hx))
  · rintro ⟨H,D,hb,he⟩
    have heD (i : Fin N) : D i = primitive (v i) := by
      funext x
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
        (fun t _ => (hb i).2.2.2 t) ((hc i).intervalIntegrable 0 x)
      simpa [primitive,(hb i).2.1,v] using h.symm
    have heH (i : Fin N) : H i = triangular (v i) := by
      funext x
      have hDC : Continuous (D i) := continuous_iff_continuousAt.mpr fun t => ((hb i).2.2.2 t).continuousAt
      have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
        (fun t _ => (hb i).2.2.1 t) (hDC.intervalIntegrable 0 x)
      have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := x)
        (fun t _ => triangular_deriv (hc i) t) (heD i ▸ hDC.intervalIntegrable 0 x)
      rw [heD i,(hb i).1,sub_zero] at h₁
      simpa [triangular] using h₁.symm.trans h₂
    intro j x hx
    rw [hd j hx, sub_eq_zero]
    simpa only [heD,heH] using he j x hx

end

section
open Set MeasureTheory intervalIntegral Filter

theorem regularize (N : ℕ) {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    {l : ℝ} (hl : l ≠ 0) {f : ℝ → ℝ} (hf : IntegrableEigen N K l f) :
    ∃ g, GlobalEigen N K l g ∧ f =ᵐ[volume.restrict (Ioc 0 (N:ℝ))] g := by
  obtain ⟨hi,hn,he⟩ := hf
  let c := fun t : ℝ => min (N:ℝ) (max 0 t)
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hn0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hcm (t : ℝ) : c t ∈ Icc (0:ℝ) N :=
    ⟨le_min hn0 (le_max_left _ _),min_le_left _ _⟩
  have hce {t : ℝ} (ht : t ∈ Icc (0:ℝ) N) : c t = t := by simp [c,max_eq_right ht.1,min_eq_right ht.2]
  let g := fun t => (∫ s in (0:ℝ)..(N:ℝ), K (s,c t)*f s)/l
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := (N:ℝ))).prod
    (isCompact_Icc (a := (0:ℝ)) (b := (N:ℝ)))).exists_bound_of_continuousOn hK.continuousOn
  have hg : Continuous g := by
    apply Continuous.div_const
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun s => B*‖f s‖)
    · intro t
      exact (hK.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul hi.aestronglyMeasurable_restrict_uIoc
    · intro t
      apply ae_of_all
      intro s hs
      rw [uIoc_of_le hn0] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB (s,c t) ⟨⟨hs.1.le,hs.2⟩,hcm t⟩) (norm_nonneg _)
    · exact hi.norm.const_mul B
    · apply ae_of_all
      intro s _
      exact (hK.comp (continuous_const.prodMk hc)).mul continuous_const
  have hm : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) N), t ∈ Icc (0:ℝ) N :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le, ht.2⟩
  have hfg : f =ᵐ[volume.restrict (Ioc (0:ℝ) N)] g := by
    filter_upwards [he,hm] with t ht ht'
    dsimp [g]
    rw [hce ht',ht]
    field_simp
  refine ⟨g,⟨hg,?_,?_⟩,hfg⟩
  · by_contra! h
    exact hn (hfg.trans (hm.mono fun t ht => h t ht))
  · intro t ht
    have h' : (∫ s in (0:ℝ)..(N:ℝ), K (s,t)*g s) = ∫ s in (0:ℝ)..(N:ℝ), K (s,t)*f s := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hn0]
      exact hfg.mono fun s hs => congrArg (fun z => K (s,t)*z) hs.symm
    dsimp [g]
    rw [hce ht]
    exact h'.trans (by field_simp [g])

theorem continuous_mode_integrable {N : ℕ} (hN : 0 < N) {K : ℝ × ℝ → ℝ}
    {l : ℝ} {f : ℝ → ℝ} (hf : GlobalEigen N K l f) : IntegrableEigen N K l f := by
  obtain ⟨hc,⟨t,ht,hn⟩,he⟩ := hf
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨hc.intervalIntegrable _ _,?_,?_⟩
  · intro hz
    have hc' : f =ᵐ[volume.restrict (Icc (0:ℝ) N)] (fun _ => 0) := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hz
    exact hn (Measure.eqOn_Icc_of_ae_eq volume hpos.ne hc' hc.continuousOn continuousOn_const ht)
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => he t ⟨ht.1.le,ht.2⟩

end

section
open Set MeasureTheory intervalIntegral

theorem general_solution {N : ℕ} (hN : 0 < N) {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    {F : Fin N → ℝ → ℝ} {G : Fin N → Fin N → ℝ → ℝ} (hF : ∀ i, Continuous (F i))
    (hG : ∀ i j, Continuous (G i j)) (hg : OnGrid N K F G) : SpectralAnswer N K F G := by
  constructor
  · intro l hl
    refine ⟨?_,?_,?_⟩
    · rw [← characteristic hF hG hl]
      constructor
      · rintro ⟨f,hf⟩
        obtain ⟨g,heg,_⟩ := regularize N hK hl hf
        exact ⟨_,slice_eigen hN hK hg heg⟩
      · rintro ⟨u,hu⟩
        exact ⟨_,continuous_mode_integrable hN (glue_eigen hN hK hg hl hu)⟩
    · intro v hv he
      exact glue_eigen hN hK hg hl (from_eigendata hF hG hl v hv he)
    · intro f hf
      obtain ⟨g,heg,he⟩ := regularize N hK hl hf
      let v := moments F (slices N g)
      obtain ⟨hn,hd,heq⟩ := eigendata hF hG hl (slice_eigen hN hK hg heg)
      refine ⟨v,hn,hd,he.trans ?_⟩
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := (N:ℝ)))] with t ht
      unfold gluedMode
      rw [← assemble_congr heq t,assemble_eq_integral hK heg.1,heg.2.2 t ⟨ht.1.le,ht.2⟩]
      field_simp
  · intro f hf
    have hu (i : Fin N) : Continuous (slices N f i) := hf.comp (continuous_const.add continuous_id)
    rw [← null_iff hF hu]
    constructor
    · intro h j x hx
      rw [← assemble_grid hg _ j hx,assemble_eq_integral hK hf]
      exact h _ (cell_mem j hx)
    · intro h t ht
      obtain ⟨j,x,hx,rfl⟩ := cover_grid hN ht
      rw [← assemble_eq_integral (N := N) hK hf,assemble_grid hg _ j hx,h j x hx]

end

end OMA.S_mo_159285

open OMA.S_mo_159285 MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_159285.main := by
  refine ⟨fun _ hN _ hK _ _ hF hG hg => general_solution hN hK hF hG hg,?_,?_⟩
  · intro K hK a b c d hg
    apply general_solution (by decide) hK _ _ hg
    · intro i
      exact continuous_const.add (continuous_const.mul continuous_id)
    · intro i j
      exact continuous_const.add (continuous_const.mul
        (((continuous_const.add continuous_id).sub continuous_const).sub continuous_const))
  · intro K hK a b c d hb hd hg
    apply general_solution (by decide) hK _ _ hg
    · intro i
      exact continuous_const.mul (Real.continuous_const_rpow (hb i).ne')
    · intro i j
      exact continuous_const.mul ((Real.continuous_const_rpow (hd i j).ne').comp
        (((continuous_const.add continuous_id).sub continuous_const).sub continuous_const))
