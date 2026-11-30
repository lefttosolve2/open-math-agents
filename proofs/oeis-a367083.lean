import OMAStatements.S_oeis_a367083

/-!
Proof of the nested run patterns of A367083 (powers of 3 and 4 merged).

Idea: with alpha = log 3 / log 4, the k-th power of 3 sits at position k + ceil(k alpha) - 1 of the
merged sequence, so pairs of consecutive odd terms start at the Beatty positions 2 floor(n c) - n.
Every further level is a Beatty sequence of the next constant in the chain c, delta, zeta, omegaSlope:
for x + y = K with 0 < y < 1, floor(n x) + ceil(n y) = K n, and ceil((i+1) y) - ceil(i y) is 1
exactly when i = floor(m / y) for some m. Irrationality of alpha (3^q is odd, 4^p is even) settles
the strict inequalities, and the numerical bounds come from 4^527 < 3^665 and 3^612 < 4^485.
The frequencies follow because the counting functions stay within distance 2 of n times the limit.
-/

namespace OMA.P_oeis_a367083

open OMA.S_oeis_a367083 Filter Topology

/-! ### Comparing powers of 3 and 4 through alpha = log 3 / log 4 -/

lemma log3_pos : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
lemma log4_pos : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
lemma alpha_pos : 0 < alpha := div_pos log3_pos log4_pos

lemma four_lt_three_iff (p q : ℕ) : (4:ℕ)^p < 3^q ↔ (p:ℝ) < q * alpha := by
  have e : (4:ℕ)^p < 3^q ↔ (4:ℝ)^p < (3:ℝ)^q := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [e, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold alpha
  rw [mul_div_assoc', lt_div_iff₀ log4_pos]

lemma three_lt_four_iff (p q : ℕ) : (3:ℕ)^q < 4^p ↔ (q:ℝ) * alpha < p := by
  have e : (3:ℕ)^q < 4^p ↔ (3:ℝ)^q < (4:ℝ)^p := by
    constructor <;> intro h <;> exact_mod_cast h
  rw [e, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold alpha
  rw [mul_div_assoc', div_lt_iff₀ log4_pos]

lemma three_ne_four (p q : ℕ) (hp : 0 < p) : (3:ℕ)^q ≠ 4^p := by
  intro e
  have h1 : Odd ((3:ℕ)^q) := Odd.pow (by decide)
  have h2 : Even ((4:ℕ)^p) := Nat.even_pow.2 ⟨by decide, hp.ne'⟩
  rw [e] at h1
  exact (Nat.not_even_iff_odd.2 h1) h2

lemma mul_alpha_ne (p q : ℕ) (hq : 0 < q) : (q:ℝ) * alpha ≠ p := by
  intro h
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    rw [Nat.cast_zero] at h
    have : (0:ℝ) < q * alpha := mul_pos (by exact_mod_cast hq) alpha_pos
    linarith
  · rcases lt_trichotomy ((3:ℕ)^q) (4^p) with h1 | h1 | h1
    · rw [three_lt_four_iff] at h1; linarith
    · exact three_ne_four p q hp h1
    · rw [four_lt_three_iff] at h1; linarith

lemma alpha_irr : Irrational alpha := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have e : alpha * b = a := by rw [h, div_mul_cancel₀ _ hb']
  have e2 : |alpha * (b:ℝ)| = |(a:ℝ)| := by rw [e]
  rw [abs_mul, abs_of_pos alpha_pos] at e2
  apply mul_alpha_ne a.natAbs b.natAbs (Int.natAbs_pos.2 hb)
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, mul_comm]
  exact e2

lemma beta_irr : Irrational beta := by
  have := alpha_irr.natCast_sub 1
  simpa [beta] using this

lemma c_irr : Irrational c := by
  have := beta_irr.inv
  simpa [c, one_div] using this

lemma delta_irr : Irrational delta := by
  have := c_irr.natCast_sub 5
  simpa [delta] using this

lemma eps_irr : Irrational eps := by
  have := delta_irr.inv.sub_natCast 5
  simpa [eps, one_div] using this

lemma zeta_irr : Irrational zeta := by
  have := eps_irr.natCast_sub 1
  simpa [zeta] using this

lemma omega_irr : Irrational omegaSlope := by
  have := zeta_irr.inv.sub_natCast 2
  simpa [omegaSlope, one_div] using this

lemma iomega_irr : Irrational (1/omegaSlope) := by
  rw [one_div]; exact omega_irr.inv

/-! ### Numerical bounds on the nested constants -/

lemma alpha_lo : (527:ℝ)/665 < alpha := by
  have h : (4:ℕ)^(31*17) < 3^(35*19) := by rw [pow_mul, pow_mul]; norm_num
  rw [four_lt_three_iff] at h
  push_cast at h
  rw [div_lt_iff₀ (by norm_num)]; linarith

lemma alpha_hi : alpha < (485:ℝ)/612 := by
  have h : (3:ℕ)^(36*17) < 4^(97*5) := by rw [pow_mul, pow_mul]; norm_num
  rw [three_lt_four_iff] at h
  push_cast at h
  rw [lt_div_iff₀ (by norm_num)]; linarith

lemma beta_lo : (127:ℝ)/612 < beta := by unfold beta; linarith [alpha_hi]
lemma beta_hi : beta < (138:ℝ)/665 := by unfold beta; linarith [alpha_lo]
lemma beta_pos : 0 < beta := lt_trans (by norm_num) beta_lo

lemma c_lo : (665:ℝ)/138 < c := by
  have h := one_div_lt_one_div_of_lt beta_pos beta_hi
  rw [one_div_div] at h
  unfold c; exact h

lemma c_hi : c < (612:ℝ)/127 := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 127/612) beta_lo
  rw [one_div_div] at h
  unfold c; exact h

lemma delta_lo : (23:ℝ)/127 < delta := by unfold delta; linarith [c_hi]
lemma delta_hi : delta < (25:ℝ)/138 := by unfold delta; linarith [c_lo]
lemma delta_pos : 0 < delta := lt_trans (by norm_num) delta_lo

lemma idelta_lo : (138:ℝ)/25 < 1/delta := by
  have h := one_div_lt_one_div_of_lt delta_pos delta_hi
  rw [one_div_div] at h; exact h

lemma idelta_hi : 1/delta < (127:ℝ)/23 := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 23/127) delta_lo
  rw [one_div_div] at h; exact h

lemma zeta_lo : (11:ℝ)/23 < zeta := by unfold zeta eps; linarith [idelta_hi]
lemma zeta_hi : zeta < (12:ℝ)/25 := by unfold zeta eps; linarith [idelta_lo]
lemma zeta_pos : 0 < zeta := lt_trans (by norm_num) zeta_lo

lemma izeta_lo : (25:ℝ)/12 < 1/zeta := by
  have h := one_div_lt_one_div_of_lt zeta_pos zeta_hi
  rw [one_div_div] at h; exact h

lemma izeta_hi : 1/zeta < (23:ℝ)/11 := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 11/23) zeta_lo
  rw [one_div_div] at h; exact h

lemma om_lo : (1:ℝ)/12 < omegaSlope := by unfold omegaSlope; linarith [izeta_lo]
lemma om_hi : omegaSlope < (1:ℝ)/11 := by unfold omegaSlope; linarith [izeta_hi]
lemma om_pos : 0 < omegaSlope := lt_trans (by norm_num) om_lo

lemma iom_lo : (11:ℝ) < 1/omegaSlope := by
  have h := one_div_lt_one_div_of_lt om_pos om_hi
  rw [one_div_one_div] at h; exact h

lemma iom_hi : 1/omegaSlope < 12 := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1/12) om_lo
  rw [one_div_one_div] at h; exact h

/-! ### Generic Beatty-type facts -/

/-- ceiling counter -/
noncomputable def cl (y : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ) * y⌉₊

lemma nat_eq_of_near {a b : ℕ} (h1 : (a:ℝ) < b + 1) (h2 : (b:ℝ) < a + 1) : a = b := by
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

lemma floor_add_cl (x y : ℝ) (K : ℕ) (hxy : x + y = K) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    F x n + cl y n = K * n := by
  unfold F cl
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have a1 := Nat.floor_le (mul_nonneg hn hx)
  have a2 := Nat.lt_floor_add_one ((n:ℝ) * x)
  have b1 := Nat.le_ceil ((n:ℝ) * y)
  have b2 := Nat.ceil_lt_add_one (mul_nonneg hn hy)
  have hs : (n:ℝ) * x + n * y = K * n := by rw [← mul_add, hxy, mul_comm]
  apply nat_eq_of_near <;> push_cast <;> linarith

lemma hit_eq_iff (y : ℝ) (hy : 0 < y) (m i : ℕ) :
    hit y m = i ↔ (i:ℝ) * y ≤ m ∧ (m:ℝ) < (i + 1) * y := by
  unfold hit F
  rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) (one_div_nonneg.2 hy.le)), mul_one_div,
    le_div_iff₀ hy, div_lt_iff₀ hy]

lemma cl_zero (y : ℝ) : cl y 0 = 0 := by simp [cl]

lemma cl_step (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1) (i : ℕ) :
    (cl y (i+1) = cl y i + 1 ∧ ∃ m : ℕ, hit y m = i) ∨
      (cl y (i+1) = cl y i ∧ ¬ ∃ m : ℕ, hit y m = i) := by
  have hmono : cl y i ≤ cl y (i+1) := by
    unfold cl; apply Nat.ceil_mono; push_cast; nlinarith
  have hle : cl y (i+1) ≤ cl y i + 1 := by
    unfold cl; rw [Nat.ceil_le]; push_cast
    have := Nat.le_ceil ((i:ℝ) * y); nlinarith
  by_cases hex : ∃ m : ℕ, hit y m = i
  · left; refine ⟨?_, hex⟩
    obtain ⟨m, hm⟩ := hex
    rw [hit_eq_iff y h0] at hm
    have u1 : cl y i ≤ m := by unfold cl; rw [Nat.ceil_le]; exact hm.1
    have u2 : m < cl y (i+1) := by unfold cl; rw [Nat.lt_ceil]; push_cast; exact hm.2
    omega
  · right; refine ⟨?_, hex⟩
    by_contra hne
    apply hex
    refine ⟨cl y i, ?_⟩
    rw [hit_eq_iff y h0]
    constructor
    · exact Nat.le_ceil _
    · have h2 : cl y i < cl y (i+1) := by omega
      unfold cl at h2; rw [Nat.lt_ceil] at h2; push_cast at h2; exact h2

lemma level_gen (x y : ℝ) (K : ℕ) (hxy : x + y = K) (hx : 0 ≤ x) (h0 : 0 < y) (h1 : y ≤ 1)
    (i : ℕ) :
    F x i + cl y i = K * i ∧ F x (i+1) + cl y (i+1) = K * (i+1) ∧ cl y i ≤ i ∧
    ((cl y (i+1) = cl y i + 1 ∧ ∃ m : ℕ, hit y m = i) ∨
      (cl y (i+1) = cl y i ∧ ¬ ∃ m : ℕ, hit y m = i)) := by
  refine ⟨floor_add_cl x y K hxy hx h0.le i, floor_add_cl x y K hxy hx h0.le (i+1), ?_,
    cl_step y h0 h1 i⟩
  unfold cl; rw [Nat.ceil_le]
  have : (0:ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

/-! ### Counting and frequencies -/

lemma count_succ (w : ℕ → ℕ) (v n : ℕ) :
    countValue w v (n+1) = countValue w v n + if w n = v then 1 else 0 := by
  unfold countValue
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

lemma count_eq_of (w : ℕ → ℕ) (v : ℕ) (B : ℕ → ℕ)
    (h : ∀ i, (w i = v ∧ B (i+1) = B i + 1) ∨ (w i ≠ v ∧ B (i+1) = B i)) (n : ℕ) :
    countValue w v n + B 0 = B n := by
  induction n with
  | zero => simp [countValue]
  | succ n ih =>
    rw [count_succ]
    rcases h n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1]; omega
    · rw [if_neg h1]; omega

lemma count_compl (w : ℕ → ℕ) (v v' : ℕ) (hne : v ≠ v') (h : ∀ i, w i = v ∨ w i = v')
    (n : ℕ) : countValue w v n + countValue w v' n = n := by
  unfold countValue
  have e : (Finset.range n).filter (fun i => w i = v') =
      (Finset.range n).filter (fun i => ¬ w i = v) := by
    apply Finset.filter_congr
    intro i _
    rcases h i with h1 | h1 <;> simp [h1, hne, hne.symm]
  rw [e, Finset.card_filter_add_card_filter_not, Finset.card_range]

lemma freq_of_bound (w : ℕ → ℕ) (v : ℕ) (y C : ℝ)
    (h : ∀ n : ℕ, |(countValue w v n : ℝ) - n * y| ≤ C) : frequency w v y := by
  unfold frequency
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hn'.ne'
  rw [Real.norm_eq_abs]
  have e : (countValue w v n : ℝ) / n - y = ((countValue w v n : ℝ) - n * y) / n := by
    rw [eq_div_iff hn0, sub_mul, div_mul_cancel₀ _ hn0]; ring
  rw [e, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h n) hn'.le

lemma freq_compl (w : ℕ → ℕ) (v v' : ℕ) (hne : v ≠ v') (h : ∀ i, w i = v ∨ w i = v')
    (y C : ℝ) (hb : ∀ n : ℕ, |(countValue w v n : ℝ) - n * y| ≤ C) :
    frequency w v' (1 - y) := by
  apply freq_of_bound w v' (1 - y) C
  intro n
  have e := count_compl w v v' hne h n
  have e' : (countValue w v' n : ℝ) = n - countValue w v n := by
    have : ((countValue w v n + countValue w v' n : ℕ) : ℝ) = n := by rw [e]
    push_cast at this; linarith
  rw [e']
  have : (n:ℝ) - countValue w v n - n * (1 - y) = -((countValue w v n : ℝ) - n * y) := by ring
  rw [this, abs_neg]; exact hb n

lemma cl_bound (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : |(cl y n : ℝ) - n * y| ≤ 1 := by
  unfold cl
  have h1 := Nat.le_ceil ((n:ℝ) * y)
  have h2 := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hy)
  rw [abs_le]; constructor <;> linarith

/-! ### The three ceiling levels -/

noncomputable def gS : ℝ := 12 - 1/omegaSlope

lemma L1 (i : ℕ) : hit beta i + cl delta i = 5 * i ∧ hit beta (i+1) + cl delta (i+1) = 5 * (i+1) ∧
    cl delta i ≤ i ∧ ((cl delta (i+1) = cl delta i + 1 ∧ ∃ m, shortAt m = i) ∨
      (cl delta (i+1) = cl delta i ∧ ¬ ∃ m, shortAt m = i)) :=
  level_gen (1/beta) delta 5 (by unfold delta c; push_cast; ring) (one_div_pos.2 beta_pos).le
    delta_pos (by linarith [delta_hi]) i

lemma L2 (i : ℕ) : shortAt i + cl zeta i = 6 * i ∧ shortAt (i+1) + cl zeta (i+1) = 6 * (i+1) ∧
    cl zeta i ≤ i ∧ ((cl zeta (i+1) = cl zeta i + 1 ∧ ∃ m, fourAt m = i) ∨
      (cl zeta (i+1) = cl zeta i ∧ ¬ ∃ m, fourAt m = i)) :=
  level_gen (1/delta) zeta 6 (by unfold zeta eps; push_cast; ring) (one_div_pos.2 delta_pos).le
    zeta_pos (by linarith [zeta_hi]) i

lemma L4 (t : ℕ) : hit omegaSlope t + cl gS t = 12 * t ∧
    hit omegaSlope (t+1) + cl gS (t+1) = 12 * (t+1) ∧ cl gS t ≤ t ∧
    ((cl gS (t+1) = cl gS t + 1 ∧ ∃ m, hit gS m = t) ∨
      (cl gS (t+1) = cl gS t ∧ ¬ ∃ m, hit gS m = t)) :=
  level_gen (1/omegaSlope) gS 12 (by unfold gS; push_cast; ring) (by linarith [iom_lo])
    (by unfold gS; linarith [iom_hi]) (by unfold gS; linarith [iom_lo]) t

/-! ### Positions of the powers of 3 in the merged sequence -/

lemma four_lt_iff_of (i M : ℕ) (h1 : M = 0 ∨ (M:ℝ) < i * alpha) (h2 : (i:ℝ) * alpha ≤ M + 1)
    (j : ℕ) : (4:ℕ)^(j+1) < 3^i ↔ j < M := by
  rw [four_lt_three_iff]
  push_cast
  constructor
  · intro h
    have : (j:ℝ) < M := by linarith
    exact_mod_cast this
  · intro h
    rcases h1 with h1 | h1
    · omega
    · have h' : j + 1 ≤ M := h
      have : (j:ℝ) + 1 ≤ M := by exact_mod_cast h'
      linarith

lemma card_earlier (i M : ℕ) (h1 : M = 0 ∨ (M:ℝ) < i * alpha) (h2 : (i:ℝ) * alpha ≤ M + 1) :
    (earlier (3^i)).card = i + M := by
  classical
  have key : earlier (3^i) =
      (Finset.range i).image (fun a => 3^a) ∪ (Finset.range M).image (fun j => 4^(j+1)) := by
    ext v
    simp only [earlier, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      inMerge]
    constructor
    · rintro ⟨hv, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩
      · exact Or.inl ⟨a, (Nat.pow_lt_pow_iff_right (by norm_num)).1 hv, rfl⟩
      · rcases b with _ | j
        · refine Or.inl ⟨0, ?_, by simp⟩
          rcases Nat.eq_zero_or_pos i with hi | hi
          · subst hi; simp at hv
          · exact hi
        · exact Or.inr ⟨j, (four_lt_iff_of i M h1 h2 j).1 hv, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨(Nat.pow_lt_pow_iff_right (by norm_num)).2 ha, Or.inl ⟨a, rfl⟩⟩
      · exact ⟨(four_lt_iff_of i M h1 h2 j).2 hj, Or.inr ⟨j+1, rfl⟩⟩
  have hinj3 : Function.Injective (fun a : ℕ => 3^a) := Nat.pow_right_injective (by norm_num)
  have hinj4 : Function.Injective (fun j : ℕ => 4^(j+1)) := by
    intro a b hab
    have hab' : 4^(a+1) = 4^(b+1) := hab
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) hab'
    omega
  have hdisj : Disjoint ((Finset.range i).image (fun a => 3^a))
      ((Finset.range M).image (fun j => 4^(j+1))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_range] at hv1 hv2
    obtain ⟨a, -, rfl⟩ := hv1
    obtain ⟨j, -, hj⟩ := hv2
    exact three_ne_four (j+1) a (Nat.succ_pos j) hj.symm
  rw [key, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj3,
    Finset.card_image_of_injective _ hinj4, Finset.card_range, Finset.card_range]

lemma earlier_mono {v w : ℕ} (h : v ≤ w) : earlier v ⊆ earlier w := by
  intro x hx
  simp only [earlier, Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

lemma P_strict {i i' : ℕ} (h : i < i') : (earlier (3^i)).card < (earlier (3^i')).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (earlier_mono (Nat.pow_le_pow_right (by norm_num) h.le))]
  refine ⟨3^i, ?_, ?_⟩
  · simp only [earlier, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.pow_lt_pow_right (by norm_num) h, Or.inl ⟨i, rfl⟩⟩
  · simp [earlier]

lemma oddAt_iff (k : ℕ) : oddAt k ↔ ∃ i, (earlier (3^i)).card = k := by
  constructor
  · rintro ⟨v, hv, hk, hodd⟩
    rcases hv with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨i, hk⟩
    · rcases j with _ | j
      · exact ⟨0, by simpa using hk⟩
      · exfalso
        have : Even ((4:ℕ)^(j+1)) := Nat.even_pow.2 ⟨by decide, by omega⟩
        exact (Nat.not_even_iff_odd.2 hodd) this
  · rintro ⟨i, hi⟩
    exact ⟨3^i, Or.inl ⟨i, rfl⟩, hi, Odd.pow (by decide)⟩

lemma beta_mul_c : beta * c = 1 := by unfold c; exact mul_one_div_cancel beta_pos.ne'

lemma alpha_eq : alpha = 1 - beta := by unfold beta; ring

lemma hit_beta_bounds (n : ℕ) : (hit beta n : ℝ) ≤ n * c ∧ (n:ℝ) * c < hit beta n + 1 :=
  ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (one_div_pos.2 beta_pos).le),
    Nat.lt_floor_add_one _⟩

lemma level0_cond (n : ℕ) :
    ((hit beta n - n = 0 ∨ ((hit beta n - n : ℕ):ℝ) < ((hit beta n : ℕ):ℝ) * alpha) ∧
      ((hit beta n : ℕ):ℝ) * alpha ≤ ((hit beta n - n : ℕ):ℝ) + 1) ∧
    ((hit beta n - n = 0 ∨ ((hit beta n - n : ℕ):ℝ) < ((hit beta n + 1 : ℕ):ℝ) * alpha) ∧
      ((hit beta n + 1 : ℕ):ℝ) * alpha ≤ ((hit beta n - n : ℕ):ℝ) + 1) := by
  obtain ⟨e1, -, e3, -⟩ := L1 n
  have hna : n ≤ hit beta n := by omega
  obtain ⟨f1, f2⟩ := hit_beta_bounds n
  have hcast : ((hit beta n - n : ℕ) : ℝ) = (hit beta n : ℝ) - n := by rw [Nat.cast_sub hna]
  have hb := beta_mul_c
  have hbp := beta_pos
  have hb1 : beta < 1 := by linarith [beta_hi]
  have g1 : (hit beta n : ℝ) * beta ≤ n := by
    have := mul_le_mul_of_nonneg_right f1 hbp.le
    calc (hit beta n : ℝ) * beta ≤ n * c * beta := this
      _ = n := by rw [mul_assoc, mul_comm c, hb, mul_one]
  have g2 : (n:ℝ) < (hit beta n : ℝ) * beta + beta := by
    have := mul_lt_mul_of_pos_right f2 hbp
    calc (n:ℝ) = n * c * beta := by rw [mul_assoc, mul_comm c, hb, mul_one]
      _ < (hit beta n + 1) * beta := this
      _ = (hit beta n : ℝ) * beta + beta := by ring
  rw [hcast, alpha_eq]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · left; omega
    · right
      have f3 : (hit beta n : ℝ) < n * c :=
        lt_of_le_of_ne f1 (fun e => ((c_irr.natCast_mul hn.ne').ne_nat (hit beta n)) e.symm)
      have g3 : (hit beta n : ℝ) * beta < n := by
        have := mul_lt_mul_of_pos_right f3 hbp
        calc (hit beta n : ℝ) * beta < n * c * beta := this
          _ = n := by rw [mul_assoc, mul_comm c, hb, mul_one]
      nlinarith
  · nlinarith
  · right; nlinarith
  · nlinarith

lemma level0 (n : ℕ) : (earlier (3^(hit beta n))).card = boundary n ∧
    (earlier (3^(hit beta n + 1))).card = boundary n + 1 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := level0_cond n
  obtain ⟨e1, -, e3, -⟩ := L1 n
  rw [card_earlier _ _ h1 h2, card_earlier _ _ h3 h4]
  unfold boundary
  constructor <;> omega

lemma card_earlier_exists (i : ℕ) (hi : 0 < i) : ∃ M : ℕ, (earlier (3^i)).card = i + M ∧
    (M:ℝ) < i * alpha ∧ (i:ℝ) * alpha ≤ M + 1 := by
  have hpos : 0 < (i:ℝ) * alpha := mul_pos (by exact_mod_cast hi) alpha_pos
  have h1 : 1 ≤ ⌈(i:ℝ) * alpha⌉₊ := Nat.ceil_pos.2 hpos
  have hc : ((⌈(i:ℝ) * alpha⌉₊ - 1 : ℕ) : ℝ) = ⌈(i:ℝ) * alpha⌉₊ - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hM1 : ((⌈(i:ℝ) * alpha⌉₊ - 1 : ℕ) : ℝ) < i * alpha := by
    rw [hc]; linarith [Nat.ceil_lt_add_one hpos.le]
  have hM2 : (i:ℝ) * alpha ≤ ((⌈(i:ℝ) * alpha⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    rw [hc]; linarith [Nat.le_ceil ((i:ℝ) * alpha)]
  exact ⟨_, card_earlier i _ (Or.inr hM1) hM2, hM1, hM2⟩

lemma conj1 (k : ℕ) : oddPair k ↔ ∃ n, boundary n = k := by
  unfold oddPair
  rw [oddAt_iff, oddAt_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
    have hlt : i < i' := by
      rcases lt_trichotomy i i' with h | h | h
      · exact h
      · subst h; omega
      · have := P_strict h; omega
    have heq : i' = i + 1 := by
      by_contra hne
      have h2 : i + 1 < i' := by omega
      have := P_strict h2
      have := P_strict (show i < i + 1 by omega)
      omega
    subst heq
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      refine ⟨0, ?_⟩
      have h00 := card_earlier 0 0 (Or.inl rfl) (by simp)
      have hb0 : boundary 0 = 0 := by simp [boundary, hit, F]
      omega
    · obtain ⟨M, hM, hM1, hM2⟩ := card_earlier_exists i h0
      obtain ⟨M', hM', hM1', hM2'⟩ := card_earlier_exists (i+1) (by omega)
      have hMM : M' = M := by omega
      subst hMM
      rw [alpha_eq] at hM1 hM2'
      push_cast at hM2'
      have hbp := beta_pos
      have hib : (0:ℝ) ≤ i * beta := mul_nonneg (Nat.cast_nonneg i) hbp.le
      have hMi : M' < i := by
        have : (M':ℝ) < i := by nlinarith
        exact_mod_cast this
      have hcast : ((i - M' : ℕ):ℝ) = i - M' := by rw [Nat.cast_sub hMi.le]
      have hh : hit beta (i - M') = i := by
        unfold hit F
        rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (one_div_pos.2 hbp).le), hcast,
          mul_one_div, le_div_iff₀ hbp, div_lt_iff₀ hbp]
        constructor
        · nlinarith
        · have hle : (i:ℝ) - M' ≤ (i + 1) * beta := by nlinarith
          have hne : ((i+1 : ℕ):ℝ) * beta ≠ ((i - M' : ℕ) : ℝ) :=
            (beta_irr.natCast_mul (by omega)).ne_nat _
          rw [hcast] at hne; push_cast at hne
          exact lt_of_le_of_ne hle (fun e => hne e.symm)
      refine ⟨i - M', ?_⟩
      unfold boundary; rw [hh]; omega
  · rintro ⟨n, rfl⟩
    obtain ⟨h1, h2⟩ := level0 n
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

lemma conj2 : StrictMono boundary := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨e1, e2, e3, e4⟩ := L1 n
  unfold boundary
  rcases e4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

lemma conj3 (j : ℕ) : ∃ i : ℕ, 4^j < 3^i ∧ 3^i < (4:ℕ)^(j+1) := by
  have ha := alpha_pos
  have ha1 : alpha < 1 := by linarith [alpha_hi]
  refine ⟨⌊(j:ℝ) / alpha⌋₊ + 1, ?_, ?_⟩
  · rw [four_lt_three_iff]
    have h := Nat.lt_floor_add_one ((j:ℝ) / alpha)
    rw [div_lt_iff₀ ha] at h
    push_cast; exact h
  · rw [three_lt_four_iff]
    have h := Nat.floor_le (div_nonneg (Nat.cast_nonneg j) ha.le)
    rw [le_div_iff₀ ha] at h
    push_cast; nlinarith

lemma conj4 (n : ℕ) : groupLen n = 2 * (foursInGroup n).card + 1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := level0_cond n
  obtain ⟨⟨h1', h2'⟩, -⟩ := level0_cond (n+1)
  obtain ⟨e1, e2, e3, e4⟩ := L1 n
  have key : foursInGroup n = Finset.Ico (hit beta n - n) (hit beta (n+1) - (n+1)) := by
    ext j
    simp only [foursInGroup, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have A := four_lt_iff_of _ _ h1 h2 j
    have B := four_lt_iff_of _ _ h1' h2' j
    have hne : (3:ℕ)^(hit beta n) ≠ 4^(j+1) := three_ne_four (j+1) _ (Nat.succ_pos j)
    constructor
    · rintro ⟨-, hlo, hhi⟩
      refine ⟨?_, B.1 hhi⟩
      by_contra hcon
      exact absurd (A.2 (not_le.1 hcon)) (not_lt.2 hlo.le)
    · rintro ⟨hlo, hhi⟩
      refine ⟨by omega, ?_, B.2 hhi⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact absurd (A.1 h) (by omega)
  rw [key, Nat.card_Ico]
  unfold groupLen boundary
  rcases e4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-! ### Groups, runs and their lengths -/

lemma groupLen_cases (i : ℕ) : (groupLen i = 7 ∧ ∃ m, shortAt m = i) ∨
    (groupLen i = 9 ∧ ¬ ∃ m, shortAt m = i) := by
  obtain ⟨e1, e2, e3, e4⟩ := L1 i
  unfold groupLen boundary
  rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
  · left; exact ⟨by omega, hex⟩
  · right; exact ⟨by omega, hex⟩

lemma conj5 (i : ℕ) : groupLen i = 7 ∨ groupLen i = 9 := by
  rcases groupLen_cases i with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

lemma conj6 (i : ℕ) : groupLen i = 7 ↔ ∃ j, shortAt j = i := by
  rcases groupLen_cases i with ⟨h, hex⟩ | ⟨h, hex⟩
  · exact ⟨fun _ => hex, fun _ => h⟩
  · exact ⟨fun h7 => by omega, fun hh => absurd hh hex⟩

lemma runLen_cases (i : ℕ) : (runLen i = 4 ∧ ∃ m, fourAt m = i) ∨
    (runLen i = 5 ∧ ¬ ∃ m, fourAt m = i) := by
  obtain ⟨e1, e2, e3, e4⟩ := L2 i
  unfold runLen
  rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
  · left; exact ⟨by omega, hex⟩
  · right; exact ⟨by omega, hex⟩

lemma conj9 (i : ℕ) : runLen i = 4 ∨ runLen i = 5 := by
  rcases runLen_cases i with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

lemma conj10 (i : ℕ) : runLen i = 4 ↔ ∃ j, fourAt j = i := by
  rcases runLen_cases i with ⟨h, hex⟩ | ⟨h, hex⟩
  · exact ⟨fun _ => hex, fun _ => h⟩
  · exact ⟨fun h4 => by omega, fun hh => absurd hh hex⟩

lemma runLen5 (i : ℕ) : runLen i = 5 ↔ ¬ ∃ m, fourAt m = i := by
  rcases runLen_cases i with ⟨h, hex⟩ | ⟨h, hex⟩
  · exact ⟨fun h5 => by omega, fun hh => absurd hex hh⟩
  · exact ⟨fun _ => hex, fun _ => h⟩

lemma shortAt_strict : StrictMono shortAt := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨e1, e2, e3, e4⟩ := L2 j
  rcases e4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

lemma conj8 (j i : ℕ) (h1 : shortAt j < i) (h2 : i < shortAt (j+1)) : groupLen i = 9 := by
  rcases groupLen_cases i with ⟨h, m, rfl⟩ | ⟨h, -⟩
  · exfalso
    have a := shortAt_strict.lt_iff_lt.1 h1
    have b := shortAt_strict.lt_iff_lt.1 h2
    omega
  · exact h

/-! ### Four-runs and double fives -/

noncomputable def Eo (m : ℕ) : ℕ := ⌊(m:ℝ) * omegaSlope⌋₊

lemma fourAt_eq (m : ℕ) : fourAt m = 2 * m + Eo m := by
  have h : (m:ℝ) * (1/zeta) = (m:ℝ) * omegaSlope + ((2*m : ℕ):ℝ) := by
    unfold omegaSlope; push_cast; ring
  show ⌊(m:ℝ) * (1/zeta)⌋₊ = 2 * m + Eo m
  rw [h, Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg m) om_pos.le)]
  unfold Eo; ring

lemma Eo_step (m : ℕ) : Eo m ≤ Eo (m+1) ∧ Eo (m+1) ≤ Eo m + 1 := by
  have hw := om_pos
  have hw1 : omegaSlope < 1 := by linarith [om_hi]
  constructor
  · unfold Eo; apply Nat.floor_mono; push_cast; nlinarith
  · have h1 : (m:ℝ) * omegaSlope < (Eo m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((m+1:ℕ):ℝ) * omegaSlope < ((Eo m + 2 : ℕ):ℝ) := by push_cast; nlinarith
    have := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (m+1)) hw.le)).2 h2
    unfold Eo at this ⊢
    omega

lemma fourAt_strict : StrictMono fourAt := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [fourAt_eq, fourAt_eq]
  have := Eo_step m
  omega

lemma conj12 (i : ℕ) (h : runLen i = 4) : runLen (i+1) = 5 := by
  obtain ⟨m, hm⟩ := (conj10 i).1 h
  rw [runLen5]
  rintro ⟨m', hm'⟩
  have a : m < m' := fourAt_strict.lt_iff_lt.1 (by omega)
  have c' := fourAt_strict.monotone (show m + 1 ≤ m' by omega)
  have b := fourAt_eq m
  have b' := fourAt_eq (m+1)
  have hs := Eo_step m
  omega

lemma exists_bracket (f : ℕ → ℕ) (hf : StrictMono f) (h0 : f 0 = 0) (i : ℕ) :
    ∃ M, f M ≤ i ∧ i < f (M+1) := by
  induction i with
  | zero =>
    refine ⟨0, by rw [h0], ?_⟩
    have := hf (show 0 < 0 + 1 by omega)
    omega
  | succ i ih =>
    obtain ⟨M, h1, h2⟩ := ih
    by_cases h : i + 1 < f (M+1)
    · exact ⟨M, by omega, h⟩
    · refine ⟨M+1, by omega, ?_⟩
      have := hf (show M + 1 < M + 1 + 1 by omega)
      omega

lemma double_iff (i : ℕ) : ((¬ ∃ m, fourAt m = i) ∧ (¬ ∃ m, fourAt m = i+1)) ↔
    ∃ j, doubleAt j = i := by
  have hw := om_pos
  have hw1 : omegaSlope < 1 := by linarith [om_hi]
  constructor
  · rintro ⟨h1, h2⟩
    have hf0 : fourAt 0 = 0 := by simp [fourAt, hit, F]
    obtain ⟨M, hM1, hM2⟩ := exists_bracket fourAt fourAt_strict hf0 i
    have hlt1 : fourAt M < i := lt_of_le_of_ne hM1 (fun e => h1 ⟨M, e⟩)
    have hlt2 : i + 1 < fourAt (M+1) := by
      rcases Nat.lt_or_ge (i+1) (fourAt (M+1)) with h | h
      · exact h
      · exfalso; exact h2 ⟨M+1, by omega⟩
    rw [fourAt_eq] at hlt1 hlt2
    have hs := Eo_step M
    have hE : Eo (M+1) = Eo M + 1 := by omega
    have hi : i = 2 * M + Eo M + 1 := by omega
    refine ⟨Eo M, ?_⟩
    have hh : hit omegaSlope (Eo M + 1) = M := by
      have a1 : (M:ℝ) * omegaSlope < (Eo M : ℝ) + 1 := Nat.lt_floor_add_one _
      have a2 : ((Eo (M+1) : ℕ) : ℝ) ≤ ((M+1 : ℕ):ℝ) * omegaSlope :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hw.le)
      rw [hE] at a2
      have hne : ((M+1 : ℕ):ℝ) * omegaSlope ≠ ((Eo M + 1 : ℕ):ℝ) :=
        (omega_irr.natCast_mul (by omega)).ne_nat _
      have a4 : ((Eo M + 1 : ℕ):ℝ) < ((M + 1 : ℕ):ℝ) * omegaSlope :=
        lt_of_le_of_ne a2 (fun e => hne e.symm)
      rw [hit_eq_iff omegaSlope hw]
      push_cast at a4 ⊢
      constructor <;> linarith
    unfold doubleAt; rw [hh]; omega
  · rintro ⟨j, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ M, M = hit omegaSlope (j+1) := ⟨_, rfl⟩
    have hd : doubleAt j = 2 * M + (j + 1) := by subst hMdef; rfl
    have hm := (hit_eq_iff omegaSlope hw (j+1) M).1 hMdef.symm
    have hne : ((j+1 : ℕ):ℝ) * (1/omegaSlope) ≠ (M:ℝ) :=
      (iomega_irr.natCast_mul (by omega)).ne_nat _
    have hlt : (M:ℝ) * omegaSlope < ((j+1 : ℕ):ℝ) := by
      rcases lt_or_eq_of_le hm.1 with h | h
      · exact h
      · exfalso; apply hne
        rw [← h, mul_one_div, mul_div_assoc, div_self hw.ne', mul_one]
    obtain ⟨-, hm2⟩ := hm
    push_cast at hlt hm2
    have hE0 : Eo M = j := by
      unfold Eo
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hw.le)]
      constructor <;> nlinarith
    have hE1 : Eo (M+1) = j + 1 := by
      unfold Eo
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hw.le)]
      push_cast
      constructor <;> nlinarith
    have b := fourAt_eq M
    have b' := fourAt_eq (M+1)
    rw [hd]
    constructor
    · rintro ⟨m, hm⟩
      have a := fourAt_strict.lt_iff_lt.1 (show fourAt M < fourAt m by omega)
      have a' := fourAt_strict.lt_iff_lt.1 (show fourAt m < fourAt (M+1) by omega)
      omega
    · rintro ⟨m, hm⟩
      have a := fourAt_strict.lt_iff_lt.1 (show fourAt M < fourAt m by omega)
      have a' := fourAt_strict.lt_iff_lt.1 (show fourAt m < fourAt (M+1) by omega)
      omega

lemma conj13 (i : ℕ) : (runLen i = 5 ∧ runLen (i+1) = 5) ↔ ∃ j, doubleAt j = i := by
  rw [runLen5, runLen5]; exact double_iff i

lemma dgap_cases (j : ℕ) : (doubleGap j = 23 ∧ ∃ t, hit gS t = j+1) ∨
    (doubleGap j = 25 ∧ ¬ ∃ t, hit gS t = j+1) := by
  obtain ⟨e1, e2, e3, e4⟩ := L4 (j+1)
  unfold doubleGap doubleAt
  rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
  · left; exact ⟨by omega, hex⟩
  · right; exact ⟨by omega, hex⟩

lemma doubleAt_strict : StrictMono doubleAt := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨e1, e2, e3, e4⟩ := L4 (j+1)
  unfold doubleAt
  rcases e4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

lemma conj15 (j : ℕ) : doubleGap j = 23 ∨ doubleGap j = 25 := by
  rcases dgap_cases j with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

lemma conj16 (j : ℕ) : doubleGap j = 23 ↔ ∃ t, hit gS t = j+1 := by
  rcases dgap_cases j with ⟨h, hex⟩ | ⟨h, hex⟩
  · exact ⟨fun _ => hex, fun _ => h⟩
  · exact ⟨fun h23 => by omega, fun hh => absurd hh hex⟩

lemma init : boundary 0 = 0 ∧ groupLen 0 = 7 ∧ shortAt 0 = 0 ∧ runLen 0 = 4 ∧
    runLen 1 = 5 ∧ fourAt 0 = 0 ∧ doubleAt 0 = 23 := by
  have hs0 : shortAt 0 = 0 := by simp [shortAt, hit, F]
  have hf0 : fourAt 0 = 0 := by simp [fourAt, hit, F]
  have hr0 : runLen 0 = 4 := (conj10 0).2 ⟨0, hf0⟩
  refine ⟨by simp [boundary, hit, F], (conj6 0).2 ⟨0, hs0⟩, hs0, hr0, conj12 0 hr0, hf0, ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := L4 0
  have hg0 : hit gS 0 = 0 := by simp [hit, F]
  unfold doubleAt
  rcases e4 with ⟨h, -⟩ | ⟨-, hex⟩
  · omega
  · exact absurd ⟨0, hg0⟩ hex

/-! ### Frequencies -/

lemma count7 (n : ℕ) : countValue groupLen 7 n = cl delta n := by
  have hcases : ∀ i, (groupLen i = 7 ∧ cl delta (i+1) = cl delta i + 1) ∨
      (groupLen i ≠ 7 ∧ cl delta (i+1) = cl delta i) := by
    intro i
    obtain ⟨-, -, -, e4⟩ := L1 i
    rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
    · exact Or.inl ⟨(conj6 i).2 hex, h⟩
    · exact Or.inr ⟨fun h7 => hex ((conj6 i).1 h7), h⟩
  have := count_eq_of groupLen 7 (cl delta) hcases n
  rw [cl_zero] at this; omega

lemma count4 (n : ℕ) : countValue runLen 4 n = cl zeta n := by
  have hcases : ∀ i, (runLen i = 4 ∧ cl zeta (i+1) = cl zeta i + 1) ∨
      (runLen i ≠ 4 ∧ cl zeta (i+1) = cl zeta i) := by
    intro i
    obtain ⟨-, -, -, e4⟩ := L2 i
    rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
    · exact Or.inl ⟨(conj10 i).2 hex, h⟩
    · exact Or.inr ⟨fun h4 => hex ((conj10 i).1 h4), h⟩
  have := count_eq_of runLen 4 (cl zeta) hcases n
  rw [cl_zero] at this; omega

lemma count23 (n : ℕ) : countValue doubleGap 23 n + cl gS 1 = cl gS (n+1) := by
  have hcases : ∀ i, (doubleGap i = 23 ∧ cl gS (i+1+1) = cl gS (i+1) + 1) ∨
      (doubleGap i ≠ 23 ∧ cl gS (i+1+1) = cl gS (i+1)) := by
    intro i
    obtain ⟨-, -, -, e4⟩ := L4 (i+1)
    rcases e4 with ⟨h, hex⟩ | ⟨h, hex⟩
    · exact Or.inl ⟨(conj16 i).2 hex, h⟩
    · exact Or.inr ⟨fun h23 => hex ((conj16 i).1 h23), h⟩
  exact count_eq_of doubleGap 23 (fun j => cl gS (j+1)) hcases n

lemma bound7 (n : ℕ) : |(countValue groupLen 7 n : ℝ) - n * delta| ≤ 1 := by
  rw [count7]; exact cl_bound delta delta_pos.le n

lemma freq7 : frequency groupLen 7 (5 - c) := freq_of_bound groupLen 7 delta 1 bound7

lemma freq9 : frequency groupLen 9 (c - 4) := by
  have e : c - 4 = 1 - delta := by unfold delta; ring
  rw [e]
  exact freq_compl groupLen 7 9 (by norm_num) conj5 delta 1 bound7

lemma bound4 (n : ℕ) : |(countValue runLen 4 n : ℝ) - n * zeta| ≤ 1 := by
  rw [count4]; exact cl_bound zeta zeta_pos.le n

lemma freq4 : frequency runLen 4 (1 - eps) := freq_of_bound runLen 4 zeta 1 bound4

lemma freq5 : frequency runLen 5 eps := by
  have e : eps = 1 - zeta := by unfold zeta; ring
  rw [e]
  exact freq_compl runLen 4 5 (by norm_num) conj9 zeta 1 bound4

lemma bound23 (n : ℕ) : |(countValue doubleGap 23 n : ℝ) - n * gS| ≤ 2 := by
  have hg : 0 ≤ gS := by unfold gS; linarith [iom_hi]
  have e := count23 n
  have e' : (countValue doubleGap 23 n : ℝ) = cl gS (n+1) - cl gS 1 := by
    have : ((countValue doubleGap 23 n + cl gS 1 : ℕ) : ℝ) = cl gS (n+1) := by rw [e]
    push_cast at this; linarith
  have b1 := cl_bound gS hg (n+1)
  have b2 := cl_bound gS hg 1
  rw [abs_le] at b1 b2 ⊢
  push_cast at b1 b2
  rw [e']
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

lemma freq23 : frequency doubleGap 23 (12 - 1/omegaSlope) :=
  freq_of_bound doubleGap 23 gS 2 bound23

lemma freq25 : frequency doubleGap 25 (1/omegaSlope - 11) := by
  have e : 1/omegaSlope - 11 = 1 - gS := by unfold gS; ring
  rw [e]
  exact freq_compl doubleGap 23 25 (by norm_num) conj15 gS 2 bound23

theorem main_proof : Statement := by
  unfold Statement
  exact ⟨conj1, conj2, conj3, conj4, conj5, conj6, shortAt_strict, conj8, conj9, conj10,
    fourAt_strict, conj12, conj13, doubleAt_strict, conj15, conj16, init, freq7, freq9, freq4,
    freq5, freq23, freq25⟩

end OMA.P_oeis_a367083

theorem OMA.solution : type_of% @OMA.S_oeis_a367083.main := by
  exact OMA.P_oeis_a367083.main_proof
