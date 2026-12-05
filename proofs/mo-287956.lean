import OMAStatements.S_mo_287956

namespace OMA.S_mo_287956
open Matrix Filter Topology

lemma outer_apply {n : ℕ} (a : Vec n) (i j : Fin n) : outer a i j = a i * a j := by
  simp [outer, vecMulVec_apply]

lemma outer_mulVec {n : ℕ} (v s : Vec n) : outer v *ᵥ s = (v ⬝ᵥ s) • v := by
  ext i
  simp [outer, mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma outer_smul {n : ℕ} (t : ℝ) (v : Vec n) : outer (t • v) = (t*t) • outer v := by
  ext i j; simp [outer_apply]; ring

lemma outer_symm {n : ℕ} (v : Vec n) : (outer v).IsSymm := by
  unfold outer; exact transpose_vecMulVec v v

lemma sym_outer {n : ℕ} (M : Mat n) (hM : M.IsSymm) (s : Vec n) :
    M * outer s * M = outer (M *ᵥ s) := by
  unfold outer
  rw [mul_vecMulVec, vecMulVec_mul]
  congr 1
  conv_lhs => rw [← hM.eq]
  exact vecMul_transpose M s

lemma step_sym {n : ℕ} (a s : Vec n) (M : Mat n) (hM : M.IsSymm) :
    step a s M = -outer a - outer (M *ᵥ s) := by
  unfold step; rw [sym_outer M hM]

lemma step_isSymm {n : ℕ} (a s : Vec n) (M : Mat n) (hM : M.IsSymm) :
    (step a s M).IsSymm := by
  rw [step_sym a s M hM]
  exact ((outer_symm a).neg).sub (outer_symm _)

lemma orbit_isSymm {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) :
    ∀ k, (orbit a s C k).IsSymm
  | 0 => hC
  | k+1 => step_isSymm a s _ (orbit_isSymm a s C hC k)

lemma orbit_succ {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (k : ℕ) :
    orbit a s C (k+1) = -outer a - outer (orbit a s C k *ᵥ s) :=
  step_sym a s _ (orbit_isSymm a s C hC k)

lemma u_succ {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (k : ℕ) :
    orbit a s C (k+1) *ᵥ s = (-(a ⬝ᵥ s)) • a + (state s (orbit a s C k)) • (orbit a s C k *ᵥ s) := by
  rw [orbit_succ a s C hC, sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec, state]
  simp [neg_smul, sub_eq_add_neg]

lemma state_succ {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (k : ℕ) :
    state s (orbit a s C (k+1)) = (a ⬝ᵥ s)^2 + (state s (orbit a s C k))^2 := by
  have h := u_succ a s C hC k
  unfold state at *
  rw [h]
  simp [add_dotProduct, smul_dotProduct]
  ring

lemma state_traj {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) :
    ∀ k, state s (orbit a s C k) = trajectory ((a ⬝ᵥ s)^2) (state s C) k
  | 0 => rfl
  | k+1 => by
    rw [state_succ a s C hC, state_traj a s C hC k]; rfl


section reals
variable {q : ℝ}

lemma sq_facts (hq : 4*q ≤ 1) : 0 ≤ Real.sqrt (1-4*q) ∧ Real.sqrt (1-4*q)^2 = 1-4*q :=
  ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩

lemma hl_sum : high q + low q = 1 := by unfold high low; ring
lemma hl_prod (hq : 4*q ≤ 1) : high q * low q = q := by
  unfold high low; have := (sq_facts hq).2; nlinarith
lemma high_sq (hq : 4*q ≤ 1) : high q ^2 = high q - q := by
  have := hl_prod hq; have := (hl_sum (q := q)); nlinarith
lemma low_sq (hq : 4*q ≤ 1) : low q ^2 = low q - q := by
  have := hl_prod hq; have := (hl_sum (q := q)); nlinarith
lemma low_le_high : low q ≤ high q := by
  unfold high low; have := Real.sqrt_nonneg (1-4*q); linarith
lemma high_ge_half : 1/2 ≤ high q := by
  unfold high; have := Real.sqrt_nonneg (1-4*q); linarith
lemma low_le_half : low q ≤ 1/2 := by
  unfold low; have := Real.sqrt_nonneg (1-4*q); linarith
lemma low_nonneg (h0 : 0 ≤ q) (_hq : 4*q ≤ 1) : 0 ≤ low q := by
  unfold low
  have : Real.sqrt (1-4*q) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  linarith
lemma high_lt_one (h0 : 0 < q) (hq : 4*q ≤ 1) : high q < 1 := by
  unfold high
  have : Real.sqrt (1-4*q) < 1 := by
    have := sq_facts hq; nlinarith
  linarith

lemma fixed_disc {L : ℝ} (h : L = q + L^2) : 4*q ≤ 1 := by
  nlinarith [sq_nonneg (2*L-1)]

lemma fixed_cases {L : ℝ} (h : L = q + L^2) : L = low q ∨ L = high q := by
  have hq := fixed_disc h
  have h1 := hl_prod hq; have h2 := (hl_sum (q := q))
  have : (L - low q) * (L - high q) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma traj_succ (x : ℝ) (k : ℕ) : trajectory q x (k+1) = q + (trajectory q x k)^2 := rfl

lemma traj_eq_high (hq : 4*q ≤ 1) {x : ℝ} (hx : |x| = high q) :
    ∀ k, trajectory q x (k+1) = high q
  | 0 => by
    rw [traj_succ]; simp only [trajectory]
    rw [← sq_abs, hx, high_sq hq]; ring
  | k+1 => by rw [traj_succ, traj_eq_high hq hx k, high_sq hq]; ring

lemma lim_fixed {x L : ℝ} (h : Tendsto (trajectory q x) atTop (𝓝 L)) : L = q + L^2 := by
  have h1 : Tendsto (fun k => trajectory q x (k+1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 h
  have h2 : Tendsto (fun k => trajectory q x (k+1)) atTop (𝓝 (q + L^2)) := by
    simp only [traj_succ]
    exact tendsto_const_nhds.add (h.pow 2)
  exact tendsto_nhds_unique h1 h2

lemma traj_conv_necessary {x L : ℝ} (h : Tendsto (trajectory q x) atTop (𝓝 L)) :
    4*q ≤ 1 ∧ |x| ≤ high q := by
  have hL := lim_fixed h
  have hq := fixed_disc hL
  refine ⟨hq, ?_⟩
  by_contra hx
  push Not at hx
  have hLle : L ≤ high q := by
    rcases fixed_cases hL with h | h
    · rw [h]; exact low_le_high
    · exact h.le
  have hh := high_sq hq
  have hlh : low q ≤ high q := low_le_high
  have hhalf : (1:ℝ)/2 ≤ high q := high_ge_half
  have hs := (hl_sum (q := q))
  have h1 : high q < trajectory q x 1 := by
    rw [traj_succ]; simp only [trajectory]
    rw [← sq_abs]; nlinarith
  have hmono : ∀ k, trajectory q x 1 ≤ trajectory q x (k+1) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      rw [traj_succ (q := q) x (k+1)]
      have hp := hl_prod hq
      nlinarith
  have : trajectory q x 1 ≤ L := by
    apply ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 h)
    exact Eventually.of_forall hmono
  linarith

lemma traj_lim_low (h0 : 0 ≤ q) (hq : 4*q ≤ 1) {x : ℝ} (hx : |x| < high q) :
    Tendsto (trajectory q x) atTop (𝓝 (low q)) := by
  have hh := high_sq hq
  have hl := low_sq hq
  have hlh : low q ≤ high q := low_le_high
  have hl0 := low_nonneg h0 hq
  have hs := (hl_sum (q := q))
  have hp := hl_prod hq
  set y := trajectory q x 1 with hy
  have hy0 : q ≤ y := by
    rw [hy, traj_succ]; nlinarith [sq_nonneg (trajectory q x 0)]
  have hy1 : y < high q := by
    rw [hy, traj_succ]; simp only [trajectory]
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hq0 : 0 ≤ y := le_trans h0 hy0
  suffices H : Tendsto (fun k => trajectory q x (k+1)) atTop (𝓝 (low q)) from
    (tendsto_add_atTop_iff_nat 1).1 H
  rcases le_total y (low q) with hyl | hyl
  · -- increasing, bounded by low
    have hb : ∀ k, 0 ≤ trajectory q x (k+1) ∧ trajectory q x (k+1) ≤ low q := by
      intro k; induction k with
      | zero => exact ⟨hq0, hyl⟩
      | succ k ih =>
        rw [traj_succ (q := q) x (k+1)]
        constructor <;> nlinarith [ih.1, ih.2]
    have hm : Monotone (fun k => trajectory q x (k+1)) := by
      apply monotone_nat_of_le_succ
      intro k
      show trajectory q x (k+1) ≤ trajectory q x (k+1+1)
      rw [traj_succ (q := q) x (k+1)]
      nlinarith [(hb k).1, (hb k).2]
    have hbdd : BddAbove (Set.range (fun k => trajectory q x (k+1))) :=
      ⟨low q, by rintro _ ⟨k, rfl⟩; exact (hb k).2⟩
    have ht := tendsto_atTop_ciSup hm hbdd
    have hL : (⨆ k, trajectory q x (k+1)) ≤ low q := ciSup_le (fun k => (hb k).2)
    have hfix := lim_fixed ((tendsto_add_atTop_iff_nat 1).1 ht)
    rcases fixed_cases hfix with h | h
    · rwa [h] at ht
    · have : low q = high q := le_antisymm hlh (h ▸ hL)
      rwa [h, ← this] at ht
  · have hb : ∀ k, low q ≤ trajectory q x (k+1) ∧ trajectory q x (k+1) ≤ y := by
      intro k; induction k with
      | zero => exact ⟨hyl, le_refl _⟩
      | succ k ih =>
        rw [traj_succ (q := q) x (k+1)]
        constructor <;> nlinarith [ih.1, ih.2]
    have hm : Antitone (fun k => trajectory q x (k+1)) := by
      apply antitone_nat_of_succ_le
      intro k
      show trajectory q x (k+1+1) ≤ trajectory q x (k+1)
      rw [traj_succ (q := q) x (k+1)]
      nlinarith [(hb k).1, (hb k).2]
    have hbdd : BddBelow (Set.range (fun k => trajectory q x (k+1))) :=
      ⟨low q, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
    have ht := tendsto_atTop_ciInf hm hbdd
    have hL : (⨅ k, trajectory q x (k+1)) ≤ y := ciInf_le hbdd 0
    have hfix := lim_fixed ((tendsto_add_atTop_iff_nat 1).1 ht)
    rcases fixed_cases hfix with h | h
    · rwa [h] at ht
    · exfalso; rw [h] at hL; linarith

end reals

lemma lin_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : E) (x : ℕ → ℝ)
    (xs : ℝ) (hx : Tendsto x atTop (𝓝 xs)) (hxs : |xs| < 1) (c : ℕ → E)
    (hc : ∀ k, c (k+1) = β + x k • c k) :
    Tendsto c atTop (𝓝 ((1-xs)⁻¹ • β)) := by
  set L : E := (1-xs)⁻¹ • β with hLdef
  have h1 : (1 - xs) ≠ 0 := by
    have := (abs_lt.1 hxs).2; linarith
  have hL : L = β + xs • L := by
    have : (1 - xs) • L = β := by rw [hLdef, smul_smul, mul_inv_cancel₀ h1, one_smul]
    calc L = (1 - xs) • L + xs • L := by rw [sub_smul, one_smul]; abel
      _ = β + xs • L := by rw [this]
  set r : ℝ := (1 + |xs|)/2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hxr : |xs| < r := by rw [hr]; linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev1 : ∀ᶠ k in atTop, |x k| ≤ r := by
    have : ∀ᶠ k in atTop, x k ∈ Set.Ioo (-r) r :=
      hx.eventually (Ioo_mem_nhds (by linarith [neg_abs_le xs]) (by linarith [le_abs_self xs]))
    filter_upwards [this] with k hk
    exact abs_le.2 ⟨hk.1.le, hk.2.le⟩
  have hev2 : ∀ᶠ k in atTop, |x k - xs| * ‖L‖ ≤ (1 - r) * ε / 2 := by
    have ht : Tendsto (fun k => |x k - xs| * ‖L‖) atTop (𝓝 (|xs - xs| * ‖L‖)) :=
      ((hx.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
    rw [sub_self, abs_zero, zero_mul] at ht
    have hpos : 0 < (1 - r) * ε / 2 := by
      have : 0 < 1 - r := by linarith
      positivity
    exact ht.eventually (ge_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
  have hrec : ∀ k, N ≤ k → ‖c (k+1) - L‖ - ε/2 ≤ r * (‖c k - L‖ - ε/2) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := hN k hk
    have : c (k+1) - L = x k • (c k - L) + (x k - xs) • L := by
      rw [hc k]; conv_lhs => rw [hL]
      rw [smul_sub, sub_smul]; abel
    rw [this]
    have := norm_add_le (x k • (c k - L)) ((x k - xs) • L)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hn := norm_nonneg (c k - L)
    nlinarith [abs_nonneg (x k)]
  have hg : ∀ m, ‖c (N+m) - L‖ - ε/2 ≤ r^m * |‖c N - L‖ - ε/2| := by
    intro m; induction m with
    | zero => simp [le_abs_self]
    | succ m ih =>
      have := hrec (N+m) (by omega)
      rw [← add_assoc]
      calc _ ≤ r * (‖c (N+m) - L‖ - ε/2) := this
        _ ≤ r * (r^m * |‖c N - L‖ - ε/2|) := mul_le_mul_of_nonneg_left ih hr0
        _ = _ := by ring
  have hpow : Tendsto (fun m => r^m * |‖c N - L‖ - ε/2|) atTop (𝓝 (0 * |‖c N - L‖ - ε/2|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul tendsto_const_nhds
  rw [zero_mul] at hpow
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have := hg (k - N)
  have e : N + (k - N) = k := by omega
  rw [e] at this
  have := hM (k - N) (by omega)
  linarith

lemma outer_cont {n : ℕ} : Continuous (fun v : Vec n => outer v) := by
  unfold outer; exact continuous_id.matrix_vecMulVec continuous_id

lemma orbit_tendsto_of_u {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (U : Vec n)
    (h : Tendsto (fun k => orbit a s C k *ᵥ s) atTop (𝓝 U)) :
    Tendsto (orbit a s C) atTop (𝓝 (-outer a - outer U)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [orbit_succ a s C hC]
  exact tendsto_const_nhds.sub ((outer_cont.tendsto U).comp h)

lemma u_tendsto {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (z : ℝ) (hz1 : |z| < 1)
    (hz : Tendsto (trajectory ((a ⬝ᵥ s)^2) (state s C)) atTop (𝓝 z)) :
    Tendsto (fun k => orbit a s C k *ᵥ s) atTop (𝓝 ((1-z)⁻¹ • ((-(a ⬝ᵥ s)) • a))) := by
  apply lin_conv _ (fun k => state s (orbit a s C k)) z _ hz1
  · intro k; exact u_succ a s C hC k
  · simp only [state_traj a s C hC]; exact hz

lemma limit_formula {n : ℕ} (a : Vec n) (b z : ℝ) (hb : b ≠ 0) (hz1 : z ≠ 1)
    (hz : b^2 = z - z^2) :
    -outer a - outer ((1-z)⁻¹ • ((-b) • a)) = (-z/b^2) • outer a := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hb2 : b^2 ≠ 0 := pow_ne_zero 2 hb
  have key : -1 - ((1-z)⁻¹ * (-b)) * ((1-z)⁻¹ * (-b)) = -z / b^2 := by
    field_simp
    linear_combination (-(b^2 + 1 - z)) * hz
  ext i j
  simp only [outer_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← key]; ring

lemma part5 {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (hb : a ⬝ᵥ s ≠ 0)
    (hq : 4*(a ⬝ᵥ s)^2 ≤ 1) (hx : |state s C| ≤ high ((a ⬝ᵥ s)^2)) :
    Tendsto (orbit a s C) atTop (𝓝 ((-(if |state s C| = high ((a ⬝ᵥ s)^2) then
      high ((a ⬝ᵥ s)^2) else low ((a ⬝ᵥ s)^2)) / (a ⬝ᵥ s)^2) • outer a)) := by
  set b := a ⬝ᵥ s
  set q := b^2 with hqdef
  have hq0 : 0 < q := by positivity
  set z := (if |state s C| = high q then high q else low q) with hzdef
  have hzT : Tendsto (trajectory q (state s C)) atTop (𝓝 z) := by
    by_cases hx' : |state s C| = high q
    · rw [hzdef, if_pos hx']
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [traj_eq_high hq hx']
      exact tendsto_const_nhds
    · rw [hzdef, if_neg hx']
      exact traj_lim_low hq0.le hq (lt_of_le_of_ne hx hx')
  have hzc : z = low q ∨ z = high q := by
    rw [hzdef]; split_ifs
    · right; rfl
    · left; rfl
  have hl0 := low_nonneg hq0.le hq
  have hl1 : low q ≤ 1/2 := low_le_half
  have hh1 := high_lt_one hq0 hq
  have hh0 : (1:ℝ)/2 ≤ high q := high_ge_half
  have hz1 : |z| < 1 := by
    rcases hzc with h | h <;> rw [h, abs_lt] <;> constructor <;> linarith
  have hzsq : b^2 = z - z^2 := by
    rcases hzc with h | h <;> rw [h]
    · rw [low_sq hq]; ring
    · rw [high_sq hq]; ring
  have hlim := orbit_tendsto_of_u a s C hC _ (u_tendsto a s C hC z hz1 hzT)
  rw [limit_formula a b z hb (by intro h; rw [h] at hz1; simp at hz1) hzsq] at hlim
  exact hlim

lemma part6 {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (hb : a ⬝ᵥ s = 0)
    (hx : |state s C| < 1) : Tendsto (orbit a s C) atTop (𝓝 (-outer a)) := by
  have hh : high ((a ⬝ᵥ s)^2) = 1 := by rw [hb]; simp [high]
  have hl : low ((a ⬝ᵥ s)^2) = 0 := by rw [hb]; simp [low]
  have hzT := traj_lim_low (q := (a ⬝ᵥ s)^2) (by positivity) (by rw [hb]; norm_num)
    (x := state s C) (by rw [hh]; exact hx)
  rw [hl] at hzT
  have hlim := orbit_tendsto_of_u a s C hC _ (u_tendsto a s C hC 0 (by simp) hzT)
  simpa [hb, outer] using hlim

lemma part7 {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) (hb : a ⬝ᵥ s = 0)
    (hx : |state s C| = 1) (k : ℕ) :
    orbit a s C (k+1) = -outer a - outer (C *ᵥ s) := by
  have hh : high ((a ⬝ᵥ s)^2) = 1 := by rw [hb]; simp [high]
  have hT := traj_eq_high (q := (a ⬝ᵥ s)^2) (by rw [hb]; norm_num) (x := state s C)
    (by rw [hh]; exact hx)
  rw [hh] at hT
  have key : ∀ k, outer (orbit a s C k *ᵥ s) = outer (C *ᵥ s) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [u_succ a s C hC, hb, neg_zero, zero_smul, zero_add, outer_smul, ih,
        state_traj a s C hC]
      have : trajectory ((a ⬝ᵥ s)^2) (state s C) k * trajectory ((a ⬝ᵥ s)^2) (state s C) k = 1 := by
        cases k with
        | zero =>
          show state s C * state s C = 1
          have := sq_abs (state s C); rw [hx] at this; nlinarith
        | succ k => rw [hT k]; norm_num
      rw [this, one_smul]
  rw [orbit_succ a s C hC, key]

lemma state_cont {n : ℕ} (s : Vec n) : Continuous (fun M : Mat n => state s M) := by
  unfold state
  exact ((continuous_id.matrix_mulVec continuous_const).dotProduct continuous_const).neg

lemma part4 {n : ℕ} (a s : Vec n) (C : Mat n) (hC : C.IsSymm) :
    (∃ B : Mat n, Tendsto (orbit a s C) atTop (𝓝 B)) ↔
      4*(a ⬝ᵥ s)^2 ≤ 1 ∧ |state s C| ≤ high ((a ⬝ᵥ s)^2) := by
  constructor
  · rintro ⟨B, hB⟩
    have h := ((state_cont s).tendsto B).comp hB
    have h' : Tendsto (trajectory ((a ⬝ᵥ s)^2) (state s C)) atTop (𝓝 (state s B)) := by
      have e : (fun k => state s (orbit a s C k)) = trajectory ((a ⬝ᵥ s)^2) (state s C) :=
        funext (state_traj a s C hC)
      rw [← e]; exact h
    exact traj_conv_necessary h'
  · rintro ⟨hq, hx⟩
    by_cases hb : a ⬝ᵥ s = 0
    · have hh : high ((a ⬝ᵥ s)^2) = 1 := by rw [hb]; simp [high]
      rw [hh] at hx
      rcases lt_or_eq_of_le hx with hx | hx
      · exact ⟨_, part6 a s C hC hb hx⟩
      · refine ⟨-outer a - outer (C *ᵥ s), ?_⟩
        rw [← tendsto_add_atTop_iff_nat 1]
        simp only [part7 a s C hC hb hx]
        exact tendsto_const_nhds
    · exact ⟨_, part5 a s C hC hb hq hx⟩

lemma solvent_eq {n : ℕ} {a s : Vec n} {C : Mat n} (h : Solvent a s C) :
    C = -outer a - outer (C *ᵥ s) := by
  obtain ⟨hC, h⟩ := h
  rw [sym_outer C hC] at h
  calc C = (outer (C *ᵥ s) + C + outer a) - outer a - outer (C *ᵥ s) := by abel
    _ = _ := by rw [h]; abel

lemma solvent_of {n : ℕ} {a s : Vec n} {C : Mat n} (hC : C.IsSymm)
    (h : C = -outer a - outer (C *ᵥ s)) : Solvent a s C := by
  refine ⟨hC, ?_⟩
  rw [sym_outer C hC]
  have : outer (C *ᵥ s) + C + outer a =
      outer (C *ᵥ s) + (-outer a - outer (C *ᵥ s)) + outer a := by rw [← h]
  rw [this]; abel

lemma u_rel {n : ℕ} {a s : Vec n} {C : Mat n} (h : C = -outer a - outer (C *ᵥ s)) :
    (1 + (C *ᵥ s) ⬝ᵥ s) • (C *ᵥ s) = (-(a ⬝ᵥ s)) • a := by
  set u := C *ᵥ s with hu
  have h2 : u = (-outer a - outer u) *ᵥ s := by rw [← h]
  rw [sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec] at h2
  rw [add_smul, one_smul, neg_smul]
  nth_rewrite 1 [h2]
  abel

lemma isSymm_zero' {n : ℕ} : (0 : Mat n).IsSymm := by
  unfold IsSymm; simp

lemma isSymm_neg_outer {n : ℕ} (a : Vec n) : (-outer a).IsSymm := (outer_symm a).neg

lemma isSymm_smul_outer {n : ℕ} (c : ℝ) (a : Vec n) : (c • outer a).IsSymm := by
  unfold IsSymm; rw [transpose_smul, (outer_symm a).eq]

lemma part1 {n : ℕ} (a s : Vec n) (C : Mat n) :
    (Solvent a s C ∧ C.PosSemidef) ↔ a = 0 ∧ C = 0 := by
  constructor
  · rintro ⟨hS, hP⟩
    have hE := solvent_eq hS
    have hd : ∀ i, a i = 0 ∧ (C *ᵥ s) i = 0 := by
      intro i
      have h := hP.diag_nonneg (i := i)
      rw [hE] at h
      simp only [Matrix.sub_apply, Matrix.neg_apply, outer_apply] at h
      constructor <;> nlinarith [mul_self_nonneg (a i), mul_self_nonneg ((C *ᵥ s) i)]
    refine ⟨funext fun i => (hd i).1, ?_⟩
    rw [hE]; ext i j
    simp [outer_apply, (hd i).1, (hd i).2]
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨isSymm_zero', by simp [outer]⟩, PosSemidef.zero⟩

lemma part2 {n : ℕ} (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s ≠ 0) :
    Solvent a s C ↔ 4*(a ⬝ᵥ s)^2 ≤ 1 ∧
      (C = (-(low ((a ⬝ᵥ s)^2) / (a ⬝ᵥ s)^2)) • outer a ∨
       C = (-(high ((a ⬝ᵥ s)^2) / (a ⬝ᵥ s)^2)) • outer a) := by
  set b := a ⬝ᵥ s with hbdef
  constructor
  · intro hS
    have hE := solvent_eq hS
    have hR := u_rel hE
    set u := C *ᵥ s with hu
    set w := 1 + u ⬝ᵥ s with hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hR
      have : a = 0 := by
        rcases smul_eq_zero.1 hR.symm with h | h
        · exact absurd (neg_eq_zero.1 h) hb
        · exact h
      apply hb; rw [hbdef, this, zero_dotProduct]
    have hu' : u = (1 - (1 - w))⁻¹ • ((-b) • a) := by
      rw [sub_sub_cancel, ← hR, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    have hfix : w = b^2 + w^2 := by
      have : u ⬝ᵥ s = (1 - (1 - w))⁻¹ * (-b) * b := by
        rw [hu', smul_dotProduct, smul_dotProduct, ← hbdef]; simp [smul_eq_mul]; ring
      rw [sub_sub_cancel] at this
      have e : w = 1 + w⁻¹ * (-b) * b := by rw [← this]
      field_simp at e
      linear_combination -e
    have hq := fixed_disc hfix
    refine ⟨hq, ?_⟩
    have hz : b^2 = (1-w) - (1-w)^2 := by linear_combination -hfix
    have hC := limit_formula a b (1 - w) hb (by intro h; apply hw0; linarith) hz
    rw [← hu', ← hE] at hC
    have hs := (hl_sum (q := b^2))
    rcases fixed_cases hfix with h | h
    · right; rw [hC]; congr 1
      rw [h, show (1:ℝ) - low (b^2) = high (b^2) by linarith, neg_div]
    · left; rw [hC]; congr 1
      rw [h, show (1:ℝ) - high (b^2) = low (b^2) by linarith, neg_div]
  · rintro ⟨hq, hC⟩
    have hq0 : 0 < b^2 := by positivity
    obtain ⟨z, hz, hCz⟩ : ∃ z, z^2 = z - b^2 ∧ C = (-(z / b^2)) • outer a := by
      rcases hC with h | h
      · exact ⟨_, low_sq hq, h⟩
      · exact ⟨_, high_sq hq, h⟩
    subst hCz
    refine ⟨isSymm_smul_outer _ a, ?_⟩
    rw [sym_outer _ (isSymm_smul_outer _ a), smul_mulVec, outer_mulVec, ← hbdef, smul_smul,
      outer_smul]
    have key : (-(z / b ^ 2) * b * (-(z / b ^ 2) * b)) + -(z / b ^ 2) + 1 = 0 := by
      field_simp
      linear_combination hz
    calc _ = ((-(z / b ^ 2) * b * (-(z / b ^ 2) * b)) + -(z / b ^ 2) + 1) • outer a := by
          rw [add_smul, add_smul, one_smul]
      _ = 0 := by rw [key, zero_smul]

lemma part3 {n : ℕ} (a s : Vec n) (C : Mat n) (hb : a ⬝ᵥ s = 0) :
    Solvent a s C ↔ C = -outer a ∨ ∃ v : Vec n, v ⬝ᵥ s = -1 ∧ C = -outer a - outer v := by
  constructor
  · intro hS
    have hE := solvent_eq hS
    have hR := u_rel hE
    rw [hb, neg_zero, zero_smul] at hR
    rcases smul_eq_zero.1 hR with h | h
    · right; exact ⟨C *ᵥ s, by linarith, hE⟩
    · left; rw [hE, h]; simp [outer]
  · rintro (h | ⟨v, hv, h⟩)
    · subst h
      refine solvent_of (isSymm_neg_outer a) ?_
      rw [neg_mulVec, outer_mulVec, hb, zero_smul, neg_zero]; simp [outer]
    · subst h
      refine solvent_of ((outer_symm a).neg.sub (outer_symm v)) ?_
      rw [sub_mulVec, neg_mulVec, outer_mulVec, outer_mulVec, hb, hv, zero_smul, neg_zero,
        zero_sub, neg_smul, one_smul, neg_neg]

lemma orbit_zero {n : ℕ} (a s : Vec n) :
    ∀ k, orbit a s 0 k = (-(scalar ((a ⬝ᵥ s)^2) k)) • outer a
  | 0 => by simp [orbit, scalar]
  | k+1 => by
    have hs : (orbit a s 0 k).IsSymm := orbit_isSymm a s 0 isSymm_zero' k
    show step a s (orbit a s 0 k) = _
    rw [step_sym _ _ _ hs, orbit_zero a s k, smul_mulVec, outer_mulVec, smul_smul, outer_smul]
    ext i j; simp [outer_apply, scalar]; ring

lemma scalar_succ (q : ℝ) (k : ℕ) : scalar q (k+1) = 1 + q * (scalar q k)^2 := rfl

lemma scalar_nonneg {q : ℝ} (h0 : 0 ≤ q) : ∀ k, 0 ≤ scalar q k
  | 0 => le_refl _
  | k+1 => by rw [scalar_succ]; positivity

lemma part8_scalar {q : ℝ} (h0 : 0 ≤ q) (hq : 4*q ≤ 1) :
    Tendsto (scalar q) atTop (𝓝 (smallRoot q)) := by
  obtain ⟨hs0, hs2⟩ := sq_facts hq
  set sq := Real.sqrt (1-4*q)
  set r := smallRoot q with hr
  have hr' : r = 2 / (1 + sq) := rfl
  have hpos : 0 < 1 + sq := by linarith
  have hfix : r = 1 + q * r^2 := by
    rw [hr']; field_simp; linear_combination (-(1:ℝ)) * hs2
  have hr0 : 0 < r := by rw [hr']; positivity
  have h2qr : 2 * q * r ≤ 1 := by
    rw [hr']; rw [mul_div_assoc', div_le_one hpos]; nlinarith
  have hb : ∀ k, scalar q k ≤ r := by
    intro k; induction k with
    | zero => exact hr0.le
    | succ k ih =>
      rw [scalar_succ, hfix]
      have := scalar_nonneg h0 k
      have : scalar q k ^ 2 ≤ r^2 := by nlinarith
      nlinarith
  have hm : Monotone (scalar q) := by
    apply monotone_nat_of_le_succ
    intro k; induction k with
    | zero => show (0:ℝ) ≤ 1 + q * 0^2; simp
    | succ k ih =>
      show 1 + q * scalar q k ^ 2 ≤ 1 + q * scalar q (k+1) ^ 2
      have := scalar_nonneg h0 k
      have : scalar q k ^ 2 ≤ scalar q (k+1)^2 := by nlinarith
      nlinarith
  have hbdd : BddAbove (Set.range (scalar q)) := ⟨r, by rintro _ ⟨k, rfl⟩; exact hb k⟩
  have ht := tendsto_atTop_ciSup hm hbdd
  set L := ⨆ k, scalar q k
  have hL : L ≤ r := ciSup_le hb
  have hL0 : 0 ≤ L := le_trans (scalar_nonneg h0 0) (le_ciSup hbdd 0)
  have hLfix : L = 1 + q * L^2 := by
    have h1 : Tendsto (fun k => scalar q (k+1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 ht
    have h2 : Tendsto (fun k => scalar q (k+1)) atTop (𝓝 (1 + q * L^2)) := by
      simp only [scalar_succ]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (ht.pow 2))
    exact tendsto_nhds_unique h1 h2
  have : L = r := by
    by_contra hne
    have hlt : L < r := lt_of_le_of_ne hL hne
    have e : (r - L) * (1 - q * (r + L)) = 0 := by linear_combination hfix - hLfix
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · nlinarith
  rw [this] at ht; exact ht

lemma part9_scalar {q : ℝ} (hq : 1 < 4*q) : Tendsto (scalar q) atTop atTop := by
  have hq0 : 0 < q := by linarith
  set δ := 1 - 1/(4*q) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_one (by linarith)]; exact hq
  have hstep : ∀ k, scalar q k + δ ≤ scalar q (k+1) := by
    intro k
    rw [scalar_succ, hδ]
    have h4 : 0 < 4*q := by linarith
    have : 1/(4*q) * (2*q*scalar q k - 1)^2 ≥ 0 := by positivity
    have e : 1/(4*q) * (2*q*scalar q k - 1)^2 = q * scalar q k ^2 - scalar q k + 1/(4*q) := by
      field_simp; ring
    linarith
  have hlin : ∀ k : ℕ, (k:ℝ) * δ ≤ scalar q k := by
    intro k; induction k with
    | zero => simp [scalar]
    | succ k ih => push_cast; linarith [hstep k]
  exact tendsto_atTop_mono hlin
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ0)

end OMA.S_mo_287956

theorem OMA.solution : type_of% @OMA.S_mo_287956.main := by
  open OMA.S_mo_287956 in
  intro n a s C
  dsimp only
  refine ⟨part1 a s C, fun hb => part2 a s C hb, fun hb => part3 a s C hb,
    fun hC => part4 a s C hC, fun hC hb hq hx => part5 a s C hC hb hq hx,
    fun hC hb hx => part6 a s C hC hb hx, fun hC hb hx k => part7 a s C hC hb hx k, ?_, ?_⟩
  · intro hq
    have e : orbit a s 0 = fun k => (-(scalar ((a ⬝ᵥ s)^2) k)) • outer a :=
      funext (orbit_zero a s)
    rw [e]
    exact ((part8_scalar (by positivity) hq).neg).smul_const _
  · intro hq
    have hb : a ⬝ᵥ s ≠ 0 := by
      intro h; rw [h] at hq; norm_num at hq
    have ha : a ≠ 0 := by
      intro h; apply hb; rw [h, zero_dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    refine ⟨i, ?_⟩
    have e : (fun k => orbit a s 0 k i i) =
        fun k => -(scalar ((a ⬝ᵥ s)^2) k * (a i * a i)) := by
      funext k; rw [orbit_zero a s k]; simp [outer_apply]
    rw [e]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((part9_scalar hq).atTop_mul_const (mul_self_pos.2 hi))
