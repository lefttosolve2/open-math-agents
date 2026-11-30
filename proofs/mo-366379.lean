import OMAStatements.S_mo_366379

namespace ZetaAux366379

open Set Filter
open scoped Topology BigOperators
open OMA.S_mo_366379

noncomputable def step (a b : ℝ) (n : ℕ) : ℝ := (b - a) * (1 / 2 : ℝ) ^ n

noncomputable def grid (a b : ℝ) (n i : ℕ) : ℝ := a + (i : ℝ) * step a b n

lemma step_nonneg {a b : ℝ} (h : a ≤ b) (n : ℕ) : 0 ≤ step a b n := by
  exact mul_nonneg (sub_nonneg.mpr h) (by positivity)

lemma step_tendsto (a b : ℝ) : Tendsto (step a b) atTop (𝓝 0) := by
  unfold step
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (by norm_num)).const_mul (b - a)

lemma grid_start (a b : ℝ) (n : ℕ) : grid a b n 0 = a := by simp [grid]

lemma grid_end (a b : ℝ) (n : ℕ) : grid a b n (2 ^ n) = b := by
  unfold grid step
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_left_comm, ← mul_pow]
  norm_num

lemma grid_incr (a b : ℝ) (n i : ℕ) : grid a b n (i + 1) - grid a b n i = step a b n := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

lemma grid_mono {a b : ℝ} (h : a ≤ b) (n : ℕ) : Monotone (grid a b n) := by
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (step_nonneg h n)) _

lemma grid_mem {a b : ℝ} (h : a ≤ b) (n i : ℕ) (hi : i ≤ 2 ^ n) :
    grid a b n i ∈ Icc a b := by
  have h₁ := grid_mono h n (Nat.zero_le i)
  have h₂ := grid_mono h n hi
  rw [grid_start] at h₁
  rw [grid_end] at h₂
  exact ⟨h₁, h₂⟩

lemma grid_part {a b : ℝ} (h : a ≤ b) (n : ℕ) :
    IsPartition a b (2 ^ n) (grid a b n) :=
  ⟨grid_start .., grid_end .., fun i _ => grid_mono h n (Nat.le_succ i)⟩

lemma grid_even (a b : ℝ) (n i : ℕ) : grid a b (n + 1) (2 * i) = grid a b n i := by
  simp only [grid, step, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

lemma sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

lemma partitionConvergence {X Y : ℝ → ℝ} {b I : ℝ} (hI : HasYoungIntegral X Y 0 b I)
    (N : ℕ → ℕ) (p : ℕ → ℕ → ℝ) (M : ℕ → ℝ)
    (hp : ∀ n, IsPartition 0 b (N n) (p n))
    (hM : ∀ n i, i < N n → p n (i + 1) - p n i ≤ M n)
    (hM₀ : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun n => youngSum X Y (N n) (p n)) atTop (𝓝 I) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hI ε hε
  filter_upwards [hM₀.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  exact h _ _ (hp n) (fun i hi => (hM n i hi).trans_lt hn)

noncomputable def joinGrids (s t : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ 2 ^ n then grid 0 s n i else grid s t n (i - 2 ^ n)

lemma join_left {s t : ℝ} {n i : ℕ} (hi : i ≤ 2 ^ n) :
    joinGrids s t n i = grid 0 s n i := if_pos hi

lemma join_right (s t : ℝ) (n i : ℕ) :
    joinGrids s t n (2 ^ n + i) = grid s t n i := by
  by_cases hi : i = 0
  · subst i
    rw [add_zero, join_left le_rfl, grid_end, grid_start]
  · rw [joinGrids, if_neg (by omega), Nat.add_sub_cancel_left]

lemma join_convergence {X Y : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hYs : HasYoungIntegral X Y 0 s (Y s)) (hYt : HasYoungIntegral X Y 0 t (Y t)) :
    Tendsto (fun n => youngSum X Y (2 ^ n) (grid s t n)) atTop (𝓝 (Y t - Y s)) := by
  have h₁ := partitionConvergence hYs (fun n => 2 ^ n) (grid 0 s) (step 0 s)
    (grid_part hs) (fun n i _ => (grid_incr 0 s n i).le) (step_tendsto 0 s)
  have h₂ := partitionConvergence hYt (fun n => 2 ^ n + 2 ^ n) (joinGrids s t)
    (fun n => max (step 0 s n) (step s t n))
    (fun n => by
      refine ⟨join_left (Nat.zero_le _)|>.trans (grid_start ..), ?_, ?_⟩
      · rw [join_right, grid_end]
      · intro i hi
        by_cases hil : i < 2 ^ n
        · rw [join_left hil.le, join_left hil]
          exact grid_mono hs n (Nat.le_succ i)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hil)
          rw [Nat.add_assoc, join_right, join_right]
          exact grid_mono hst n (Nat.le_succ j))
    (fun n i _ => by
      by_cases hi : i < 2 ^ n
      · rw [join_left hi, join_left hi.le, grid_incr]
        exact le_max_left _ _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
        rw [Nat.add_assoc, join_right, join_right, grid_incr]
        exact le_max_right _ _)
    (by simpa only [max_self] using (step_tendsto 0 s).max (step_tendsto s t))
  have he (n : ℕ) : youngSum X Y (2 ^ n + 2 ^ n) (joinGrids s t n) =
      youngSum X Y (2 ^ n) (grid 0 s n) + youngSum X Y (2 ^ n) (grid s t n) := by
    unfold youngSum
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [join_left hil.le, join_left hil]
    · apply Finset.sum_congr rfl
      intro i _
      rw [show 2 ^ n + i + 1 = 2 ^ n + (i + 1) by omega, join_right, join_right]
  convert h₂.sub h₁ using 1
  funext n
  rw [he]
  ring

noncomputable def rate (p : ℝ) : ℝ := 2 * (1 / 2 : ℝ) ^ p

lemma rate_nonneg (p : ℝ) : 0 ≤ rate p := by unfold rate; positivity

lemma rate_lt_one {p : ℝ} (hp : 1 < p) : rate p < 1 := by
  have he : rate p = (1 / 2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, rate]
    ring
  rw [he]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

lemma scaled_step {a b : ℝ} (hab : a ≤ b) (p : ℝ) (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * step a b n ^ p = (b - a) ^ p * rate p ^ n := by
  rw [step, rate, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (sub_nonneg.mpr hab) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ) p,
    Real.rpow_mul_natCast (by norm_num), mul_pow]
  ring

lemma grid_refinement {X Y : ℝ → ℝ} {α β C D s t : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |X b - X a| ≤ C * |b - a| ^ β)
    (hY : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |Y b - Y a| ≤ D * |b - a| ^ α)
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) (n : ℕ) :
    dist (youngSum X Y (2 ^ n) (grid s t n)) (youngSum X Y (2 ^ (n + 1)) (grid s t (n + 1))) ≤
      (C * D * (t - s) ^ (α + β)) * rate (α + β) ^ n := by
  rw [dist_comm, Real.dist_eq]
  let ev (i : ℕ) := grid s t n i
  let od (i : ℕ) := grid s t (n + 1) (2 * i + 1)
  have hgap (i : ℕ) : 0 ≤ od i - ev i ∧ od i - ev i ≤ step s t n ∧
      0 ≤ ev (i + 1) - od i ∧ ev (i + 1) - od i ≤ step s t n := by
    have h₁ := grid_incr s t (n + 1) (2 * i)
    have h₂ := grid_incr s t (n + 1) (2 * i + 1)
    rw [grid_even] at h₁
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, grid_even] at h₂
    change od i - ev i = step s t (n + 1) at h₁
    change ev (i + 1) - od i = step s t (n + 1) at h₂
    have hz := step_nonneg hst (n + 1)
    have htotal := grid_incr s t n i
    change ev (i + 1) - ev i = step s t n at htotal
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hin {i : ℕ} (hi : i ≤ 2 ^ n) : ev i ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ha, hb⟩ := grid_mem hst n i hi
    exact ⟨hs.trans ha, hb.trans ht⟩
  have hmid {i : ℕ} (hi : i < 2 ^ n) : od i ∈ Icc (0 : ℝ) 1 := by
    have hp := hgap i
    exact ⟨(hin hi.le).1.trans (sub_nonneg.mp hp.1),
      (sub_nonneg.mp hp.2.2.1).trans (hin (Nat.succ_le_of_lt hi)).2⟩
  have hd : youngSum X Y (2 ^ (n + 1)) (grid s t (n + 1)) -
      youngSum X Y (2 ^ n) (grid s t n) =
      ∑ i ∈ Finset.range (2 ^ n), (Y (od i) - Y (ev i)) * (X (ev (i + 1)) - X (od i)) := by
    unfold youngSum
    rw [pow_succ, mul_comm (2 ^ n) 2, sum_pairs, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, grid_even, grid_even]
    change Y (ev i) * (X (od i) - X (ev i)) + Y (od i) * (X (ev (i + 1)) - X (od i)) -
      Y (ev i) * (X (ev (i + 1)) - X (ev i)) = _
    ring
  rw [hd]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (2 ^ n), C * D * step s t n ^ (α + β) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hleft, hleft', hright, hright'⟩ := hgap i
      have hY' := hY _ (hin hi'.le) _ (hmid hi')
      have hX' := hX _ (hmid hi') _ (hin (Nat.succ_le_of_lt hi'))
      rw [abs_of_nonneg hleft] at hY'
      rw [abs_of_nonneg hright] at hX'
      have hy := hY'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hleft hleft' hα) hD)
      have hx := hX'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hright hright' hβ) hC)
      rw [abs_mul, Real.rpow_add_of_nonneg (step_nonneg hst n) hα hβ]
      calc
        _ ≤ (D * step s t n ^ α) * (C * step s t n ^ β) :=
          mul_le_mul hy hx (abs_nonneg _) (mul_nonneg hD (Real.rpow_nonneg (step_nonneg hst n) _))
        _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show ((2 ^ n : ℕ) : ℝ) * (C * D * step s t n ^ (α + β)) =
          C * D * (((2 ^ n : ℕ) : ℝ) * step s t n ^ (α + β)) by ring,
        scaled_step hst]
      ring

lemma young_remainder {X Y : ℝ → ℝ} {α β C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 1 < α + β)
    (hX : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |X b - X a| ≤ C * |b - a| ^ β)
    (hY : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |Y b - Y a| ≤ D * |b - a| ^ α)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral X Y 0 t (Y t))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    |Y t - Y s - Y s * (X t - X s)| ≤ (C * D / (1 - rate (α + β))) * (t - s) ^ (α + β) := by
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (rate_lt_one hp)
    (grid_refinement hC hD hα hβ hX hY hs.1 ht.2 hst)
    (join_convergence hs.1 hst (hI s hs) (hI t ht))
  rw [dist_comm, Real.dist_eq] at h
  have he : youngSum X Y (2 ^ 0) (grid s t 0) = Y s * (X t - X s) := by
    have h₁ : grid s t 0 1 = t := by simpa using grid_end s t 0
    rw [youngSum, pow_zero, Finset.sum_range_one, grid_start, h₁]
  rw [he] at h
  convert h using 1
  ring

lemma exp_step {X Y : ℝ → ℝ} {M E p s t : ℝ}
    (hX : |X t - X s| < 1) (ht : |X t| ≤ M)
    (hE : 0 ≤ E) (hst : s ≤ t)
    (hrem : |Y t - Y s - Y s * (X t - X s)| ≤ E * (t - s) ^ p) :
    Real.exp (-X t) * |Y t| ≤ Real.exp (-X s) * |Y s| +
      Real.exp M * E * (t - s) ^ p := by
  have h₀ : 0 ≤ 1 + (X t - X s) := by linarith [(abs_lt.mp hX).1]
  have h₁ : 1 + (X t - X s) ≤ Real.exp (X t - X s) := by
    linarith [Real.add_one_le_exp (X t - X s)]
  have h₂ : Real.exp (-X t) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans ht)
  have he : Y t = (1 + (X t - X s)) * Y s + (Y t - Y s - Y s * (X t - X s)) := by ring
  calc
    _ ≤ Real.exp (-X t) * (|(1 + (X t - X s)) * Y s| +
        |Y t - Y s - Y s * (X t - X s)|) :=
      mul_le_mul_of_nonneg_left (by nth_rw 1 [he]; exact abs_add_le _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-X t) * (Real.exp (X t - X s) * |Y s| + E * (t - s) ^ p) := by
      rw [abs_mul, abs_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) hrem) (Real.exp_pos _).le
    _ = Real.exp (-X s) * |Y s| + Real.exp (-X t) * E * (t - s) ^ p := by
      rw [mul_add, ← mul_assoc, ← Real.exp_add, show -X t + (X t - X s) = -X s by ring]
      ring
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hE) (Real.rpow_nonneg (sub_nonneg.mpr hst) _)) _

lemma uniqueSolution {X Y : ℝ → ℝ} {α β : ℝ} (hβ : 0 < β) (hp : 1 < α + β) (hα : 0 ≤ α)
    (hB : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ M)
    (hX : HolderUnit X β) (hY : HolderUnit Y α) (hY₀ : Y 0 = 0)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, HasYoungIntegral X Y 0 t (Y t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, Y t = 0 := by
  obtain ⟨M, hM⟩ := hB
  obtain ⟨C, hC, hX⟩ := hX
  obtain ⟨D, hD, hY⟩ := hY
  let E := C * D / (1 - rate (α + β))
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hC hD) (sub_nonneg.mpr (rate_lt_one hp).le)
  intro t ht
  have hstepX : Tendsto (fun n => C * step 0 t n ^ β) atTop (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hβ.le).tendsto 0).comp (step_tendsto 0 t)
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne', mul_zero] using hh.const_mul C
  have hevent : ∀ᶠ n in atTop, C * step 0 t n ^ β < 1 :=
    hstepX.eventually (gt_mem_nhds (by norm_num))
  let F (s : ℝ) := Real.exp (-X s) * |Y s|
  have hbound : ∀ᶠ n in atTop, F t ≤ (Real.exp M * E * t ^ (α + β)) * rate (α + β) ^ n := by
    filter_upwards [hevent] with n hn
    let q := grid 0 t n
    let B := Real.exp M * E * step 0 t n ^ (α + β)
    have hq (i : ℕ) (hi : i ≤ 2 ^ n) : q i ∈ Icc (0 : ℝ) 1 :=
      let h := grid_mem ht.1 n i hi
      ⟨h.1, h.2.trans ht.2⟩
    have hinc (i : ℕ) (hi : i < 2 ^ n) : F (q (i + 1)) ≤ F (q i) + B := by
      have hi' := Nat.succ_le_of_lt hi
      have hx := hX _ (hq i hi.le) _ (hq (i + 1) hi')
      have hδ : q (i + 1) - q i = step 0 t n := grid_incr 0 t n i
      rw [hδ, abs_of_nonneg (step_nonneg ht.1 n)] at hx
      have hrem := young_remainder hC hD hα hβ.le hp hX hY hI
        (hq i hi.le) (hq (i + 1) hi') (grid_mono ht.1 n (Nat.le_succ i))
      have h := exp_step (hx.trans_lt hn) (hM _ (hq (i + 1) hi')) hE
        (grid_mono ht.1 n (Nat.le_succ i)) hrem
      change F (q (i + 1)) ≤ F (q i) + _ at h
      rwa [hδ] at h
    have hsum (i : ℕ) (hi : i ≤ 2 ^ n) : F (q i) ≤ (i : ℝ) * B := by
      induction i with
      | zero => simp [q, grid_start, F, hY₀]
      | succ i ih =>
        have ha := hinc i (Nat.lt_of_succ_le hi)
        have hb := ih (Nat.le_of_succ_le hi)
        push_cast
        linarith
    have hf := hsum (2 ^ n) le_rfl
    change F (grid 0 t n (2 ^ n)) ≤ _ at hf
    rw [grid_end] at hf
    refine hf.trans_eq ?_
    unfold B
    rw [show ((2 ^ n : ℕ) : ℝ) * (Real.exp M * E * step 0 t n ^ (α + β)) =
        Real.exp M * E * (((2 ^ n : ℕ) : ℝ) * step 0 t n ^ (α + β)) by ring,
      scaled_step ht.1, sub_zero]
    ring
  have hzero : Tendsto (fun n => (Real.exp M * E * t ^ (α + β)) * rate (α + β) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg _) (rate_lt_one hp)).const_mul
        (Real.exp M * E * t ^ (α + β))
  have hz : F t ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero hbound
  have hYabs : |Y t| ≤ 0 := by
    by_contra! hh
    exact (not_lt_of_ge hz) (mul_pos (Real.exp_pos _) hh)
  exact abs_eq_zero.mp (le_antisymm hYabs (abs_nonneg _))

end ZetaAux366379

open Set ZetaAux366379 OMA.S_mo_366379

theorem OMA.solution : type_of% @OMA.S_mo_366379.main := by
  intro X Y α β hβ hβ' hα hB hX hY
  constructor
  · rintro ⟨h₀, hI⟩
    exact uniqueSolution hβ (by linarith) (by linarith) hB hX hY h₀ hI
  · intro hzero
    refine ⟨hzero 0 (by norm_num), ?_⟩
    intro t ht ε hε
    refine ⟨1, zero_lt_one, fun n p hp _ => ?_⟩
    have hmono : Monotone (fun i : ℕ => p (min i n)) :=
      monotone_nat_of_le_succ fun i => by
        by_cases hi : i < n
        · simpa only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hp.2.2 i hi
        · have hni := le_of_not_gt hi
          rw [min_eq_right hni, min_eq_right (hni.trans (Nat.le_succ i))]
    have hsum : youngSum X Y n p = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hin := (Finset.mem_range.mp hi).le
      have ha := hmono (Nat.zero_le i)
      have hb := hmono hin
      simp only [Nat.zero_min, min_self, min_eq_left hin, hp.1, hp.2.1] at ha hb
      rw [hzero _ ⟨ha, hb.trans ht.2⟩, zero_mul]
    simpa only [hsum, hzero t ht, sub_zero, abs_zero] using hε
