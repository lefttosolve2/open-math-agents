import OMAStatements.S_mo_366379

-- Problem: mo-366379
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_366379.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO366379

open Set Finset
open OMA.S_mo_366379

theorem part_mem {a b : ℝ} {p : ℕ → ℝ} {n i : ℕ}
    (hp : IsPartition a b n p) (hi : i ≤ n) : p i ∈ Icc a b := by
  obtain ⟨ha, hb, hm⟩ := hp
  have mono : ∀ j k : ℕ, j ≤ k → k ≤ n → p j ≤ p k := by
    intro j k hjk hkn
    induction k with
    | zero =>
      have he : j = 0 := by omega
      subst j
      exact le_rfl
    | succ k ih =>
      by_cases he : j = k+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (hm k (by omega))
  exact ⟨ha ▸ mono 0 i (by omega) hi, hb ▸ mono i n hi le_rfl⟩

theorem zero_integral {X Y : ℝ → ℝ} (hz : ∀ t ∈ Icc (0:ℝ) 1, Y t = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : HasYoungIntegral X Y 0 t (Y t) := by
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro n p hp _
  have hsum : youngSum X Y n p = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hm := part_mem hp (Finset.mem_range.mp hi).le
    rw [hz _ ⟨hm.1, hm.2.trans ht.2⟩, zero_mul]
  simpa [hsum, hz t ht] using hε

noncomputable def grid (s h : ℝ) (i : ℕ) : ℝ := s + i*h

theorem grid_step (s h : ℝ) (i : ℕ) : grid s h (i+1) - grid s h i = h := by
  unfold grid
  push_cast
  ring

theorem grid_part {s t h : ℝ} {n : ℕ} (h0 : 0 ≤ h) (hn : (n:ℝ)*h = t-s) :
    IsPartition s t n (grid s h) := by
  refine ⟨by simp [grid], by dsimp [grid]; linarith, ?_⟩
  intro i _
  linarith [grid_step s h i]

noncomputable def glue (N : ℕ) (q p : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < N then q i else p (i-N)

theorem glue_left {N : ℕ} {q p : ℕ → ℝ} (h : q N = p 0)
    {i : ℕ} (hi : i ≤ N) : glue N q p i = q i := by
  rcases lt_or_eq_of_le hi with hl | rfl
  · simp [glue, hl]
  · simp [glue, h]

theorem glue_right (N : ℕ) (q p : ℕ → ℝ) (i : ℕ) :
    glue N q p (N+i) = p i := by simp [glue]

theorem glue_sum {X Y : ℝ → ℝ} {N n : ℕ} {p q : ℕ → ℝ} (h : q N = p 0) :
    youngSum X Y (N+n) (glue N q p) = youngSum X Y N q + youngSum X Y n p := by
  unfold youngSum
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [glue_left h hil.le, glue_left h (by omega : i+1 ≤ N)]
  · simp only [Nat.add_assoc, glue_right]

theorem integral_sub {X Y : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (hIs : HasYoungIntegral X Y 0 s (Y s)) (hIt : HasYoungIntegral X Y 0 t (Y t)) :
    HasYoungIntegral X Y s t (Y t-Y s) := by
  intro ε hε
  obtain ⟨δt, ht0, htest⟩ := hIt (ε/2) (by positivity)
  obtain ⟨δs, hs0, hsest⟩ := hIs (ε/2) (by positivity)
  let δ := min δt δs
  have hd : 0 < δ := lt_min ht0 hs0
  refine ⟨δ, hd, ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (s/δ)
  let N := m+1
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  have hm' : s/δ < N := by dsimp [N]; push_cast; linarith
  let h := s/N
  have hsmall : h < δ := (div_lt_iff₀ hN).2 (by linarith [(div_lt_iff₀ hd).1 hm'])
  let q := grid 0 h
  have hq : IsPartition 0 s N q :=
    grid_part (div_nonneg hs hN.le) (by dsimp [h]; field_simp; ring)
  have hqm (i : ℕ) : q (i+1)-q i < δ := by rwa [grid_step]
  have hqest := hsest N q hq (fun i _ => (hqm i).trans_le (min_le_right _ _))
  intro n p hp hmesh
  have hj : q N = p 0 := hq.2.1.trans hp.1.symm
  let r := glue N q p
  have hcases (i : ℕ) (hi : i < N+n) :
      r i ≤ r (i+1) ∧ r (i+1)-r i < δ := by
    by_cases hiN : i < N
    · dsimp [r]
      rw [glue_left hj hiN.le, glue_left hj (by omega : i+1 ≤ N)]
      exact ⟨hq.2.2 i hiN, hqm i⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ i)
      dsimp [r]
      rw [Nat.add_assoc N j 1, glue_right, glue_right]
      exact ⟨hp.2.2 j (by omega), hmesh j (by omega)⟩
  have hr : IsPartition 0 t (N+n) r :=
    ⟨(glue_left hj (Nat.zero_le N)).trans hq.1, (glue_right N q p n).trans hp.2.1,
      fun i hi => (hcases i hi).1⟩
  have hrest := htest (N+n) r hr (fun i hi => (hcases i hi).2.trans_le (min_le_left _ _))
  change |youngSum X Y (N+n) (glue N q p) - Y t| < _ at hrest
  rw [glue_sum hj] at hrest
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hrest).1, (abs_lt.mp hqest).2],
    by linarith [(abs_lt.mp hrest).2, (abs_lt.mp hqest).1]⟩


theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

theorem grid_even (s h : ℝ) (i : ℕ) : grid s (h/2) (2*i) = grid s h i := by
  unfold grid
  push_cast
  ring

noncomputable def correction (X Y : ℝ → ℝ) (s h : ℝ) (i : ℕ) : ℝ :=
  (Y (grid s (h/2) (2*i+1)) - Y (grid s (h/2) (2*i))) *
    (X (grid s (h/2) (2*i+1+1)) - X (grid s (h/2) (2*i+1)))

theorem refine_diff (X Y : ℝ → ℝ) (s h : ℝ) (n : ℕ) :
    youngSum X Y (2*n) (grid s (h/2)) - youngSum X Y n (grid s h) =
      ∑ i ∈ range n, correction X Y s h i := by
  unfold youngSum
  rw [sum_pairs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [correction]
  rw [show 2*i+1+1 = 2*(i+1) by omega, grid_even, grid_even]
  ring

noncomputable def width (s t : ℝ) (k : ℕ) : ℝ := (t-s)*(1/2:ℝ)^k

theorem width_count (s t : ℝ) (k : ℕ) : ((2^k:ℕ):ℝ)*width s t k = t-s := by
  unfold width
  push_cast
  rw [← mul_left_comm, ← mul_pow]
  norm_num

theorem width_succ (s t : ℝ) (k : ℕ) : width s t (k+1) = width s t k/2 := by
  simp only [width, pow_succ]
  ring

noncomputable def approxSum (X Y : ℝ → ℝ) (s t : ℝ) (k : ℕ) : ℝ :=
  youngSum X Y (2^k) (grid s (width s t k))

theorem approx_zero (X Y : ℝ → ℝ) (s t : ℝ) :
    approxSum X Y s t 0 = Y s*(X t-X s) := by simp [approxSum, width, youngSum, grid]

theorem correction_bound {X Y : ℝ → ℝ} {α β A B s t h : ℝ} {n : ℕ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hh : 0 ≤ h) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hp : IsPartition s t (2*n) (grid s (h/2)))
    (hA : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |X t-X s| ≤ A*|t-s|^β)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Y t-Y s| ≤ B*|t-s|^α)
    {i : ℕ} (hi : i < n) :
    |correction X Y s h i| ≤ A*B*(h/2)^(α+β) := by
  rcases hh.eq_or_lt with he | hhpos
  · subst h
    simp [correction, grid]
    positivity
  have hm (j : ℕ) (hj : j ≤ 2*n) : grid s (h/2) j ∈ Icc (0:ℝ) 1 := by
    have hj' := part_mem hp hj
    exact ⟨hs.trans hj'.1, hj'.2.trans ht⟩
  have hy := hB _ (hm (2*i) (by omega)) _ (hm (2*i+1) (by omega))
  have hx := hA _ (hm (2*i+1) (by omega)) _ (hm (2*i+1+1) (by omega))
  have hhalf : 0 ≤ h/2 := by positivity
  rw [grid_step, abs_of_nonneg hhalf] at hy hx
  have hprod := mul_le_mul hy hx (abs_nonneg _) ((abs_nonneg _).trans hy)
  rw [correction, abs_mul]
  calc
    _ ≤ _ := hprod
    _ = A*B*(h/2)^(α+β) := by
      rw [Real.rpow_add (by positivity : 0 < h/2)]
      ring

theorem approx_step {X Y : ℝ → ℝ} {α β A B s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) (hθ : 1 < α+β) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |X t-X s| ≤ A*|t-s|^β)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Y t-Y s| ≤ B*|t-s|^α)
    (k : ℕ) :
    |approxSum X Y s t (k+1) - approxSum X Y s t k| ≤
      (A*B*(t-s)^(α+β))*(2*(1/2:ℝ)^(α+β))^k := by
  let h := width s t k
  have hd : 0 ≤ t-s := sub_nonneg.mpr hst
  have hh : 0 ≤ h := by dsimp [h,width]; positivity
  have hcnt : (((2*(2^k):ℕ)):ℝ)*(h/2) = t-s := by
    push_cast
    have he := width_count s t k
    push_cast at he
    dsimp [h]
    linarith
  have hp := grid_part (by positivity : 0 ≤ h/2) hcnt
  unfold approxSum
  rw [width_succ, pow_succ', refine_diff]
  change |∑ i ∈ range (2^k), correction X Y s h i| ≤ _
  calc
    _ ≤ ∑ i ∈ range (2^k), |correction X Y s h i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (2^k), A*B*(h/2)^(α+β) :=
      sum_le_sum (fun _ hi => correction_bound hs ht hh hA0 hB0 hp hA hB (mem_range.mp hi))
    _ ≤ (2:ℝ)^k*(A*B*h^(α+β)) := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        (mul_nonneg hA0 hB0)) (by positivity)
    _ = _ := by
      dsimp [h,width]
      rw [Real.mul_rpow hd (by positivity), ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)),
        mul_comm (k:ℝ) (α+β), Real.rpow_mul_natCast (by norm_num : 0 ≤ (1/2:ℝ)), mul_pow]
      ring

theorem increment_sum_bound {v : ℕ → ℝ} {D q : ℝ} (h : ∀ k, |v (k+1)-v k| ≤ D*q^k)
    (k : ℕ) : |v k-v 0| ≤ D*(∑ j ∈ range k, q^j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      |v (k+1)-v 0| = |(v (k+1)-v k)+(v k-v 0)| := by congr 1; ring
      _ ≤ |v (k+1)-v k| + |v k-v 0| := abs_add_le _ _
      _ ≤ D*q^k + D*(∑ j ∈ range k, q^j) := add_le_add (h k) ih
      _ = _ := by rw [sum_range_succ]; ring

theorem young_remainder {X Y : ℝ → ℝ} {α β : ℝ} (hθ : 1 < α+β)
    (hX : HolderUnit X β) (hY : HolderUnit Y α)
    (hI : ∀ t ∈ Icc (0:ℝ) 1, HasYoungIntegral X Y 0 t (Y t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      |Y t-Y s-Y s*(X t-X s)| ≤ K*(t-s)^(α+β) := by
  obtain ⟨A,hA0,hA⟩ := hX
  obtain ⟨B,hB0,hB⟩ := hY
  let q := 2*(1/2:ℝ)^(α+β)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hsmall := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ))
    (by norm_num : (1/2:ℝ) < 1) hθ
  rw [Real.rpow_one] at hsmall
  have hq : q < 1 := by dsimp [q]; linarith
  have hden : 0 < 1-q := sub_pos.mpr hq
  let K := A*B/(1-q)
  refine ⟨K, div_nonneg (mul_nonneg hA0 hB0) hden.le, ?_⟩
  intro s hs t ht hst
  have hd := sub_nonneg.mpr hst
  let d := (t-s)^(α+β)
  have hd0 : 0 ≤ d := Real.rpow_nonneg hd _
  let v := approxSum X Y s t
  have hv (k : ℕ) : |v k-v 0| ≤ K*d := by
    have he := increment_sum_bound (v := v) (D := A*B*d) (q := q)
      (approx_step hs.1 ht.2 hst hθ hA0 hB0 hA hB) k
    have hg : ∑ j ∈ range k, q^j ≤ 1/(1-q) := by
      rw [le_div_iff₀ hden, geom_sum_mul_neg]
      linarith [pow_nonneg hq0 k]
    calc
      _ ≤ _ := he
      _ ≤ A*B*d*(1/(1-q)) := by gcongr
      _ = K*d := by dsimp [K]; ring
  have hlim := integral_sub hs.1 (hI s hs) (hI t ht)
  by_contra! hbad
  let ε := |Y t-Y s-Y s*(X t-X s)|-K*d
  have hε : 0 < ε := sub_pos.mpr hbad
  obtain ⟨δ,hδ,htest⟩ := hlim ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ) < 1)
  have hh0 : 0 ≤ width s t k := by dsimp [width]; positivity
  have hm : width s t k < δ := by
    calc
      _ ≤ 1*(1/2:ℝ)^k := mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2]) (by positivity)
      _ < δ := by simpa using hk
  have hp := grid_part hh0 (width_count s t k)
  have hclose := htest (2^k) _ hp (by intro i _; rwa [grid_step])
  change |v k - (Y t-Y s)| < ε at hclose
  have hz : v 0 = Y s*(X t-X s) := approx_zero .. 
  have htri : |Y t-Y s-Y s*(X t-X s)| ≤ |v k-(Y t-Y s)| + |v k-v 0| := by
    rw [abs_sub_comm (v k) (Y t-Y s), hz]
    exact abs_sub_le _ _ _
  linarith [hv k, show ε = |Y t-Y s-Y s*(X t-X s)|-K*d from rfl]

end MO366379

namespace MO366379

open Set OMA.S_mo_366379

private theorem small_power_factor {C p ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 ≤ x → x ≤ d → C * x ^ p ≤ ε := by
  have hdiv : 0 < ε / (C + 1) := div_pos he (by linarith)
  refine ⟨(ε / (C + 1)) ^ p⁻¹, Real.rpow_pos_of_pos hdiv _, ?_⟩
  intro x hx hxd
  have hpow := Real.rpow_le_rpow hx hxd hp.le
  rw [Real.rpow_inv_rpow hdiv.le hp.ne'] at hpow
  calc
    C * x ^ p ≤ (C + 1) * (ε / (C + 1)) :=
      mul_le_mul (by linarith) hpow (Real.rpow_nonneg hx _) (by linarith)
    _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]

private theorem short_linear_bound {W : ℝ → ℝ} {A d t : ℝ} (hd : 0 < d)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s ≤ u → u-s ≤ d →
      |W u - W s| ≤ A * (u - s)) : |W t - W 0| ≤ A * t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
  have hnpos : 0 < (n : ℝ) := (div_nonneg ht.1 hd.le).trans_lt hn
  let b := t / (n : ℝ)
  have hb : 0 ≤ b := div_nonneg ht.1 hnpos.le
  have hnd : (n : ℝ) * b = t := by dsimp [b]; field_simp
  have hbd : b ≤ d := by
    apply (div_le_iff₀ hnpos).2
    linarith [(div_lt_iff₀ hd).1 hn]
  have hin (i : ℕ) (hi : i ≤ n) : (i : ℝ) * b ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hb, ?_⟩
    calc
      (i : ℝ) * b ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hb
      _ = t := hnd
      _ ≤ 1 := ht.2
  have steps (i : ℕ) : i ≤ n → |W ((i : ℝ) * b) - W 0| ≤ A * ((i : ℝ) * b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : i ≤ n := by omega
      have hs : ((i + 1 : ℕ) : ℝ) * b - (i : ℝ) * b = b := by push_cast; ring
      have hh := h _ (hin i hi') _ (hin (i+1) hi) (by linarith) (by linarith)
      calc
        |W (((i + 1 : ℕ) : ℝ) * b) - W 0| ≤
            |W (((i + 1 : ℕ) : ℝ) * b) - W ((i : ℝ) * b)| + |W ((i : ℝ) * b) - W 0| :=
          abs_sub_le _ _ _
        _ ≤ A * (((i+1 : ℕ) : ℝ) * b - (i : ℝ) * b) + A * ((i : ℝ) * b) := add_le_add hh (ih hi')
        _ = A * (((i + 1 : ℕ) : ℝ) * b) := by ring
  simpa only [hnd] using steps n le_rfl

private theorem const_of_short_power {W : ℝ → ℝ} {p C d : ℝ} (hp : 1 < p)
    (hC : 0 ≤ C) (hd : 0 < d)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → t-s ≤ d →
      |W t - W s| ≤ C * (t - s)^p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W t = W 0 := by
  by_contra hne
  let ε := |W t - W 0| / 2
  have he : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨b, hb, hfactor⟩ := small_power_factor hC (sub_pos.mpr hp) he
  have hlinear : |W t - W 0| ≤ ε * t := by
    apply short_linear_bound (lt_min hd hb) ht
    intro s hs u hu hsu hus
    rcases eq_or_lt_of_le hsu with rfl | hlt
    · simp
    have hdiff := sub_pos.mpr hlt
    calc
      |W u - W s| ≤ C * (u - s)^p := h s hs u hu hlt.le (hus.trans (min_le_left _ _))
      _ = (C * (u-s)^(p-1)) * (u-s) := by
        rw [mul_assoc, ← Real.rpow_add_one hdiff.ne' (p-1), sub_add_cancel]
      _ ≤ ε * (u-s) := mul_le_mul_of_nonneg_right (hfactor _ hdiff.le (hus.trans (min_le_right _ _))) hdiff.le
  have hh := mul_le_mul_of_nonneg_left ht.2 he.le
  dsimp [ε] at hlinear hh he
  linarith

theorem tail_zero {X Y : ℝ → ℝ} {α β : ℝ} (hb : 0 < β) (hθ : 1 < α + β)
    (hM : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ M)
    (hX : HolderUnit X β) (hY : HolderUnit Y α) (h0 : Y 0 = 0)
    (hR : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      |Y t - Y s - Y s * (X t - X s)| ≤ K * (t-s)^(α+β)) :
    ∀ t ∈ Icc (0 : ℝ) 1, Y t = 0 := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨Cx, hx, hX⟩ := hX
  obtain ⟨Cy, hy, hY⟩ := hY
  obtain ⟨K, hk, hR⟩ := hR
  obtain ⟨b, hbp, hsmall⟩ := small_power_factor hx hb (show (0 : ℝ) < 1 by norm_num)
  let W := fun u : ℝ => Real.exp (-X u) * Y u
  let A := Real.exp M * (K + (Cy + K) * Cx)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) (hmesh : t-s ≤ b) : |W t - W s| ≤ A * (t-s)^(α+β) := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp only [sub_self, abs_zero]; positivity
    let u := X t - X s
    let R := Y t - Y s - Y s * u
    have hpos := sub_pos.mpr hlt
    have hle : t-s ≤ 1 := by linarith [ht.2, hs.1]
    have hDX : |u| ≤ Cx * (t-s)^β := by
      simpa only [abs_of_pos hpos, u] using hX s hs t ht
    have hDY : |Y t - Y s| ≤ Cy * (t-s)^α := by
      simpa only [abs_of_pos hpos] using hY s hs t ht
    have hrem : |R| ≤ K * (t-s)^(α+β) := hR s hs t ht hlt.le
    have hscale := Real.rpow_le_rpow_of_exponent_ge hpos hle (show α ≤ α+β by linarith)
    have hYu : |Y s * u| ≤ (Cy + K) * (t-s)^α := by
      calc
        |Y s * u| = |(Y t - Y s) - R| := by dsimp [R]; ring_nf
        _ ≤ |Y t - Y s| + |R| := abs_sub _ _
        _ ≤ Cy * (t-s)^α + K * (t-s)^α := add_le_add hDY (hrem.trans (mul_le_mul_of_nonneg_left hscale hk))
        _ = _ := by ring
    have hcor : |Y s * (Real.exp u - 1 - u)| ≤ ((Cy+K)*Cx) * (t-s)^(α+β) := by
      have hTaylor := Real.abs_exp_sub_one_sub_id_le (hDX.trans (hsmall _ hpos.le hmesh))
      calc
        |Y s * (Real.exp u - 1 - u)| = |Y s| * |Real.exp u - 1 - u| := abs_mul _ _
        _ ≤ |Y s| * u^2 := mul_le_mul_of_nonneg_left hTaylor (abs_nonneg _)
        _ = |Y s * u| * |u| := by rw [abs_mul, mul_assoc, ← sq_abs]; ring
        _ ≤ ((Cy+K) * (t-s)^α) * (Cx * (t-s)^β) :=
          mul_le_mul hYu hDX (abs_nonneg _) (mul_nonneg (add_nonneg hy hk) (Real.rpow_nonneg hpos.le _))
        _ = _ := by rw [Real.rpow_add hpos]; ring
    have hext : Real.exp (-X t) * Real.exp u = Real.exp (-X s) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    have hfactor : W t - W s = Real.exp (-X t) * (R - Y s * (Real.exp u - 1 - u)) := by
      dsimp only [W, R]; rw [← hext]; ring
    have hexp : Real.exp (-X t) ≤ Real.exp M := Real.exp_le_exp.mpr (neg_le_abs (X t) |>.trans (hM t ht))
    calc
      |W t - W s| = Real.exp (-X t) * |R - Y s * (Real.exp u - 1 - u)| := by
        rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp M * (|R| + |Y s * (Real.exp u - 1 - u)|) :=
        mul_le_mul hexp (abs_sub _ _) (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp M * (K * (t-s)^(α+β) + ((Cy+K)*Cx) * (t-s)^(α+β)) :=
        mul_le_mul_of_nonneg_left (add_le_add hrem hcor) (Real.exp_nonneg _)
      _ = _ := by dsimp [A]; ring
  intro t ht
  have hw0 : W 0 = 0 := by simp [W, h0]
  have hh := (const_of_short_power hθ hA hbp hw ht).trans hw0
  exact (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero _)

end MO366379

open OMA.S_mo_366379

theorem OMA.solution : type_of% @OMA.S_mo_366379.main := by
  intro X Y α β hβ _ hα hM hX hY
  constructor
  · rintro ⟨h0,hI⟩
    have hθ : 1 < α+β := by linarith
    exact MO366379.tail_zero hβ hθ hM hX hY h0 (MO366379.young_remainder hθ hX hY hI)
  · intro hz
    exact ⟨hz 0 ⟨by norm_num, by norm_num⟩, fun _ ht => MO366379.zero_integral hz ht⟩
