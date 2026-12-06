import OMAStatements.S_mo_190458

namespace OMA.S_mo_190458
open Filter
open scoped Topology

lemma binMass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ binMass n p k := by
  unfold binMass
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma binMass_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : binMass n p k ≤ 1 := by
  unfold binMass
  rcases le_or_gt k n with hk | hk
  · have h := add_pow p (1 - p) n
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    have hq : 0 ≤ 1 - p := by linarith
    calc p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)
        ≤ ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
          Finset.single_le_sum (f := fun m => p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      _ = 1 := h.symm
  · rw [Nat.choose_eq_zero_of_lt hk]; simp

lemma binMass_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have : 0 < 1 - p := by linarith
  have : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  positivity

lemma cylinder_succ (n : ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ) (d : ℕ) :
    cylinder n p k (d+1) = cylinder n p k d * binMass n (p d) (k d) := by
  unfold cylinder; rw [Finset.prod_range_succ]

lemma cylinder_nonneg {n : ℕ} {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (k : ℕ → ℕ)
    (d : ℕ) : 0 ≤ cylinder n p k d :=
  Finset.prod_nonneg (fun j _ => binMass_nonneg (hp0 j) (hp1 j) _)

lemma cylinder_anti {n : ℕ} {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (k : ℕ → ℕ) :
    Antitone (cylinder n p k) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [cylinder_succ]
  have h1 := cylinder_nonneg hp0 hp1 k d (n := n)
  have h2 := binMass_le_one (n := n) (hp0 d) (hp1 d) (k d)
  nlinarith

lemma pointMass_tendsto {n : ℕ} {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (k : ℕ → ℕ) :
    Tendsto (cylinder n p k) atTop (𝓝 (pointMass n p k)) :=
  tendsto_atTop_ciInf (cylinder_anti hp0 hp1 k) ⟨0, by
    rintro _ ⟨d, rfl⟩; exact cylinder_nonneg hp0 hp1 k d⟩

lemma pointMass_le {n : ℕ} {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (k : ℕ → ℕ)
    (d : ℕ) : pointMass n p k ≤ cylinder n p k d :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact cylinder_nonneg hp0 hp1 k d⟩ d

lemma part1 : ∀ n : ℕ, 0 < n → ∀ k, pointMass n (fun _ => 1/2) k = 0 := by
  intro n hn k
  have hp0 : ∀ j : ℕ, (0:ℝ) ≤ (fun _ => (1/2:ℝ)) j := fun _ => by norm_num
  have hp1 : ∀ j : ℕ, (fun _ => (1/2:ℝ)) j ≤ 1 := fun _ => by norm_num
  have hb : ∀ j, binMass n (1/2) (k j) ≤ 1/2 := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold binMass
    rcases le_or_gt (k j) (m+1) with hk | hk
    · rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
      have h1 : ((m+1).choose (k j) : ℝ) ≤ 2^m := by exact_mod_cast Nat.choose_succ_le_two_pow m (k j)
      rw [pow_succ, one_div_pow, mul_comm]
      have h2 : (0:ℝ) < 2^m := by positivity
      calc ((m+1).choose (k j) : ℝ) * (1 / 2 ^ m * (1 / 2)) ≤ 2^m * (1 / 2 ^ m * (1 / 2)) := by
            gcongr
        _ = 1/2 := by field_simp
    · rw [Nat.choose_eq_zero_of_lt hk]; simp
  have hc : ∀ d, cylinder n (fun _ => 1/2) k d ≤ (1/2)^d := by
    intro d; induction d with
    | zero => simp [cylinder]
    | succ d ih =>
      rw [cylinder_succ, pow_succ]
      have := cylinder_nonneg hp0 hp1 k d (n := n)
      have := binMass_nonneg (n := n) (p := 1/2) (by norm_num) (by norm_num) (k d)
      exact mul_le_mul ih (hb d) (by assumption) (by positivity)
  have hT := pointMass_tendsto hp0 hp1 k (n := n)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto' hT (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)) hc
  · exact ge_of_tendsto' hT (fun d => cylinder_nonneg hp0 hp1 k d)

lemma prob_pos (j : ℕ) : 0 < prob j := by unfold prob; positivity
lemma prob_le_half (j : ℕ) : prob j ≤ 1/2 := by
  unfold prob; rw [pow_succ]
  have : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith
lemma prob_lt_one (j : ℕ) : prob j < 1 := by linarith [prob_le_half j]

lemma mode_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have : (n+1) / 2^(j+1) ≤ (n+1) / 2 :=
    Nat.div_le_div_left (by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · omega

def J (n : ℕ) : ℕ := Nat.log 2 (n+1)

lemma mode_eq_zero {n j : ℕ} (h : J n ≤ j) : mode n j = 0 := by
  unfold mode J at *
  apply Nat.div_eq_of_lt
  calc n + 1 < 2^(Nat.log 2 (n+1)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma one_le_mode {n j : ℕ} (h : j < J n) : 1 ≤ mode n j := by
  unfold mode J at *
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  rw [one_mul]
  calc 2^(j+1) ≤ 2^(Nat.log 2 (n+1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ n+1 := Nat.pow_log_le_self 2 (by omega)

lemma n_mul_half_pow_J_le (n : ℕ) : (n:ℝ) * (1/2)^(J n) ≤ 2 := by
  have h1 : n + 1 < 2^(J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (n:ℝ) + 1 < 2^(J n + 1) := by exact_mod_cast h1
  rw [pow_succ] at h2
  rw [one_div_pow]
  have : (0:ℝ) < 2^(J n) := by positivity
  rw [mul_one_div, div_le_iff₀ this]
  linarith

lemma exp_neg_two_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) : Real.exp (-(2*p)) ≤ 1 - p := by
  have h := Real.add_one_le_exp (2*p)
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (2*p) := Real.exp_pos _
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

lemma sum_prob_Ico (a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, prob j = (1/2)^a - (1/2)^b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]; unfold prob; ring

lemma cyl_tail (n d : ℕ) (hd : J n ≤ d) :
    cylinder n prob (mode n) (J n) * Real.exp (-4) ≤ cylinder n prob (mode n) d := by
  unfold cylinder
  rw [← Finset.prod_range_mul_prod_Ico _ hd]
  have hc : 0 ≤ ∏ j ∈ Finset.range (J n), binMass n (prob j) (mode n j) :=
    Finset.prod_nonneg (fun j _ => binMass_nonneg (prob_pos j).le (prob_lt_one j).le _)
  apply mul_le_mul_of_nonneg_left _ hc
  have hprod : ∀ j ∈ Finset.Ico (J n) d, Real.exp (-(2 * n * prob j)) ≤ binMass n (prob j) (mode n j) := by
    intro j hj
    rw [mode_eq_zero (Finset.mem_Ico.1 hj).1]
    unfold binMass
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [show -(2 * (n:ℝ) * prob j) = n * (-(2 * prob j)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_le (prob_pos j).le (prob_le_half j)) n
  calc Real.exp (-4) ≤ Real.exp (∑ j ∈ Finset.Ico (J n) d, -(2 * n * prob j)) := by
        apply Real.exp_le_exp.2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_prob_Ico _ _ hd]
        have := n_mul_half_pow_J_le n
        have : (0:ℝ) ≤ (1/2)^d := by positivity
        have : (0:ℝ) ≤ n := by positivity
        nlinarith
    _ = ∏ j ∈ Finset.Ico (J n) d, Real.exp (-(2 * n * prob j)) := Real.exp_sum _ _
    _ ≤ _ := Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) hprod

lemma cylJ_pos (n : ℕ) : 0 < cylinder n prob (mode n) (J n) :=
  Finset.prod_pos (fun j _ => binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))

lemma prob0 : ∀ j, 0 ≤ prob j := fun j => (prob_pos j).le
lemma prob1 : ∀ j, prob j ≤ 1 := fun j => (prob_lt_one j).le

lemma modal_le (n : ℕ) : modalMass n ≤ cylinder n prob (mode n) (J n) :=
  pointMass_le prob0 prob1 _ _

lemma modal_ge (n : ℕ) : cylinder n prob (mode n) (J n) * Real.exp (-4) ≤ modalMass n := by
  apply le_ciInf
  intro d
  rcases le_or_gt (J n) d with h | h
  · exact cyl_tail n d h
  · calc _ ≤ cylinder n prob (mode n) (J n) * 1 :=
          mul_le_mul_of_nonneg_left (by rw [Real.exp_le_one_iff]; norm_num) (cylJ_pos n).le
      _ = _ := mul_one _
      _ ≤ _ := cylinder_anti prob0 prob1 _ h.le

lemma part2 (n : ℕ) : 0 < modalMass n :=
  lt_of_lt_of_le (mul_pos (cylJ_pos n) (Real.exp_pos _)) (modal_ge n)

lemma binMass_succ {n i : ℕ} (hi : i < n) (p : ℝ) :
    binMass n p (i+1) * (((i:ℝ)+1) * (1-p)) = binMass n p i * (((n:ℝ) - i) * p) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i+1), by omega⟩
  have hc := Nat.choose_succ_right_eq (i+1+r) i
  rw [show i + 1 + r - i = r + 1 by omega] at hc
  have hc' : ((i+1+r).choose (i+1) : ℝ) * ((i:ℝ)+1) = ((i+1+r).choose i : ℝ) * ((r:ℝ)+1) := by
    exact_mod_cast hc
  unfold binMass
  rw [show i + 1 + r - (i+1) = r by omega, show i + 1 + r - i = r + 1 by omega]
  push_cast
  have : ((i:ℝ) + 1 + r - i) = r + 1 := by ring
  rw [this]
  calc p ^ (i + 1) * (1 - p) ^ r * ((i+1+r).choose (i+1) : ℝ) * ((i + 1) * (1 - p))
      = p ^ (i + 1) * (1 - p) ^ (r+1) * (((i+1+r).choose (i+1) : ℝ) * ((i:ℝ) + 1)) := by ring
    _ = p ^ (i + 1) * (1 - p) ^ (r+1) * (((i+1+r).choose i : ℝ) * ((r:ℝ)+1)) := by rw [hc']
    _ = _ := by ring

lemma log_one_add_approx {t : ℝ} (ht : |t| ≤ 1/2) : |Real.log (1+t) - t| ≤ 2 * t^2 := by
  have h1 : -(1/2) ≤ t ∧ t ≤ 1/2 := abs_le.1 ht
  have hpos : 0 < 1 + t := by linarith
  have hu : Real.log (1+t) ≤ t := by have := Real.log_le_sub_one_of_pos hpos; linarith
  have hl : 1 - (1+t)⁻¹ ≤ Real.log (1+t) := Real.one_sub_inv_le_log_of_pos hpos
  have : 1 - (1+t)⁻¹ = t - t^2/(1+t) := by field_simp; ring
  have h3 : t^2/(1+t) ≤ 2 * t^2 := by
    rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg t]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]

noncomputable def Fb (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  Real.log (binMass n p i) + ((i:ℝ) - n*p)^2 / (2*(n*p*(1-p)))

lemma Fb_step {n i : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1/2) (hi : i < n)
    (hx : |(i:ℝ) - n*p| + 1 ≤ n*p/2) :
    |Fb n p (i+1) - Fb n p i| ≤ 4 * (|(i:ℝ) - n*p| + 1)^2 / (n*p)^2 + 1 / (2*(n*p*(1-p))) := by
  set μ := (n:ℝ)*p with hμ
  set x := (i:ℝ) - μ with hx'
  have hq : 1/2 ≤ 1 - p := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hμpos : 0 < μ := by positivity
  have hv : 0 < μ * (1-p) := by positivity
  have hb0 := binMass_pos hp0 (by linarith : p < 1) hi.le (n := n)
  have hb1 := binMass_pos hp0 (by linarith : p < 1) (Nat.succ_le_of_lt hi) (n := n)
  have hrec := binMass_succ hi p
  -- log step
  set a := -x / (n*(1-p)) with ha
  set b := (x+1)/μ with hb
  have hnq : μ ≤ n * (1-p) := by rw [hμ]; nlinarith
  have hnqpos : 0 < (n:ℝ) * (1-p) := by positivity
  have hax : |x| + 1 ≤ μ/2 := hx
  have habs_a : |a| ≤ (|x|+1)/μ := by
    rw [ha, abs_div, abs_neg, abs_of_pos hnqpos]
    calc |x| / (n*(1-p)) ≤ |x| / μ := div_le_div_of_nonneg_left (abs_nonneg _) hμpos hnq
      _ ≤ (|x|+1)/μ := by gcongr; linarith
  have habs_b : |b| ≤ (|x|+1)/μ := by
    rw [hb, abs_div, abs_of_pos hμpos]; gcongr; exact (abs_add_le _ _).trans (by simp)
  have hr : (|x|+1)/μ ≤ 1/2 := by rw [div_le_iff₀ hμpos]; linarith
  have e1 : ((n:ℝ) - i) * p = μ * (1-p) * (1 + a) := by
    rw [ha, hx', hμ]; field_simp; ring
  have e2 : ((i:ℝ) + 1) * (1-p) = μ * (1-p) * (1 + b) := by
    rw [hb, hx', hμ]; field_simp; ring
  have h1a : 0 < 1 + a := by have := (abs_le.1 (habs_a.trans hr)).1; linarith
  have h1b : 0 < 1 + b := by have := (abs_le.1 (habs_b.trans hr)).1; linarith
  have hlog : Real.log (binMass n p (i+1)) - Real.log (binMass n p i) =
      Real.log (1 + a) - Real.log (1 + b) := by
    have : binMass n p (i+1) = binMass n p i * (1+a) / (1+b) := by
      rw [eq_div_iff h1b.ne']
      have := hrec; rw [e1, e2] at this
      have hvne : μ * (1-p) ≠ 0 := hv.ne'
      have : binMass n p (i+1) * (1+b) * (μ * (1-p)) = binMass n p i * (1+a) * (μ * (1-p)) := by
        linear_combination this
      exact mul_right_cancel₀ hvne this
    rw [this, Real.log_div (by positivity) h1b.ne', Real.log_mul hb0.ne' h1a.ne']; ring
  have La := log_one_add_approx (habs_a.trans hr)
  have Lb := log_one_add_approx (habs_b.trans hr)
  have hlin : a - b + (2*x+1)/(2*(μ*(1-p))) = (2*p - 1)/(2*(μ*(1-p))) := by
    rw [ha, hb, hμ]; field_simp; ring
  have hlinb : |(2*p - 1)/(2*(μ*(1-p)))| ≤ 1/(2*(μ*(1-p))) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*(μ*(1-p)))]
    gcongr; rw [abs_le]; constructor <;> linarith
  have hsq : 2*a^2 + 2*b^2 ≤ 4 * (|x|+1)^2/μ^2 := by
    have : a^2 ≤ ((|x|+1)/μ)^2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) habs_a 2
    have : b^2 ≤ ((|x|+1)/μ)^2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) habs_b 2
    have e : ((|x|+1)/μ)^2 = (|x|+1)^2/μ^2 := div_pow _ _ _
    have e' : 4 * (|x|+1)^2/μ^2 = 4 * ((|x|+1)^2/μ^2) := by ring
    linarith
  have hF : Fb n p (i+1) - Fb n p i = (Real.log (1+a) - a) - (Real.log (1+b) - b)
      + (a - b + (2*x+1)/(2*(μ*(1-p)))) := by
    unfold Fb
    rw [← hμ]
    have : ((↑(i+1):ℝ) - μ) = x + 1 := by push_cast; rw [hx']; ring
    rw [this, ← hx']
    have : (x+1)^2/(2*(μ*(1-p))) - x^2/(2*(μ*(1-p))) = (2*x+1)/(2*(μ*(1-p))) := by
      field_simp; ring
    linear_combination hlog + this
  rw [hF, hlin]
  calc _ ≤ |Real.log (1+a) - a| + |Real.log (1+b) - b| + |(2*p - 1)/(2*(μ*(1-p)))| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 2*a^2 + 2*b^2 + 1/(2*(μ*(1-p))) := by linarith
    _ ≤ _ := by linarith

lemma chain_bound (f : ℕ → ℝ) (ε : ℝ) (a c : ℕ) (hac : a ≤ c)
    (h : ∀ i, a ≤ i → i < c → |f (i+1) - f i| ≤ ε) : |f c - f a| ≤ ((c:ℝ) - a) * ε := by
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    have h1 := ih (fun i hi hic => h i hi (by omega))
    have h2 := h c hac (by omega)
    push_cast
    calc |f (c+1) - f a| ≤ |f (c+1) - f c| + |f c - f a| := abs_sub_le _ _ _
      _ ≤ ε + ((c:ℝ) - a) * ε := by linarith
      _ = _ := by ring

lemma coord_bound_le {n a c : ℕ} {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1/2) (hac : a ≤ c)
    (ha : |(a:ℝ) - n*p| ≤ R) (hc : |(c:ℝ) - n*p| ≤ R) (hR : R + 1 ≤ n*p/2) :
    |Fb n p c - Fb n p a| ≤ ((c:ℝ) - a) * (4 * (R+1)^2 / (n*p)^2 + 1 / (2*(n*p*(1-p)))) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans ha
  have hμ : 0 < (n:ℝ)*p := by linarith
  have hcn : (c:ℝ) < n := by
    have := (abs_le.1 hc).2
    have h0 : (0:ℝ) ≤ n := by positivity
    have : (n:ℝ) * p ≤ n/2 := by nlinarith
    linarith
  have hcn' : c ≤ n := by exact_mod_cast hcn.le
  apply chain_bound (Fb n p) _ a c hac
  intro i hai hic
  have hai' : (a:ℝ) ≤ i := by exact_mod_cast hai
  have hic' : (i:ℝ) ≤ c := by exact_mod_cast hic.le
  have hxi : |(i:ℝ) - n*p| ≤ R := by
    rw [abs_le]; constructor
    · linarith [(abs_le.1 ha).1]
    · linarith [(abs_le.1 hc).2]
  have := Fb_step hp0 hp1 (show i < n by omega) (by linarith)
  refine this.trans ?_
  gcongr

lemma coord_bound {n k m : ℕ} {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1/2)
    (hk : |(k:ℝ) - n*p| ≤ R) (hm : |(m:ℝ) - n*p| ≤ R) (hR : R + 1 ≤ n*p/2) :
    |Fb n p k - Fb n p m| ≤ |(k:ℝ) - m| * (4 * (R+1)^2 / (n*p)^2 + 1 / (2*(n*p*(1-p)))) := by
  rcases le_total m k with h | h
  · have h' : (m:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (k:ℝ) - m)]
    exact coord_bound_le hp0 hp1 h hm hk hR
  · have h' : (k:ℝ) ≤ m := by exact_mod_cast h
    rw [abs_sub_comm, abs_sub_comm (k:ℝ), abs_of_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ) - k)]
    exact coord_bound_le hp0 hp1 h hk hm hR

lemma coord_final {n k m : ℕ} {p A : ℝ} (hA : 0 < A) (hp0 : 0 < p) (hp1 : p ≤ 1/2)
    (hs : 2*(A+3) ≤ Real.sqrt (n*p))
    (hk : |(k:ℝ) - n*p| ≤ A * Real.sqrt (n*p*(1-p))) (hm : |(m:ℝ) - n*p| ≤ 1) :
    |(Real.log (binMass n p k) - Real.log (binMass n p m)) -
      (-(1/2) * ((((k:ℝ) - n*p)^2 - ((m:ℝ) - n*p)^2) / (n*p*(1-p))))| ≤
      (A+1)*(4*(A+2)^2+1) / Real.sqrt (n*p) := by
  set s := Real.sqrt (n*p) with hs_def
  have hs1 : 1 ≤ s := by linarith
  have hspos : 0 < s := by linarith
  have hμ : (n:ℝ)*p = s^2 := by
    rw [hs_def, Real.sq_sqrt]; positivity
  have hμpos : 0 < (n:ℝ)*p := by rw [hμ]; positivity
  have hv : s^2/2 ≤ (n:ℝ)*p*(1-p) := by rw [← hμ]; nlinarith
  have hvle : Real.sqrt (n*p*(1-p)) ≤ s := by
    rw [hs_def]; apply Real.sqrt_le_sqrt; nlinarith
  set R := A * s + 1 with hR
  have hk' : |(k:ℝ) - n*p| ≤ R := by
    refine hk.trans ?_; rw [hR]; nlinarith
  have hm' : |(m:ℝ) - n*p| ≤ R := by
    refine hm.trans ?_; rw [hR]; nlinarith
  have hRc : R + 1 ≤ n*p/2 := by rw [hμ, hR]; nlinarith
  have hcb := coord_bound hp0 hp1 hk' hm' hRc
  have hkm : |(k:ℝ) - m| ≤ (A+1) * s := by
    calc |(k:ℝ) - m| = |((k:ℝ) - n*p) - ((m:ℝ) - n*p)| := by ring_nf
      _ ≤ |(k:ℝ) - n*p| + |(m:ℝ) - n*p| := abs_sub _ _
      _ ≤ A * s + 1 := by linarith [hk.trans (mul_le_mul_of_nonneg_left hvle hA.le)]
      _ ≤ (A+1)*s := by nlinarith
  have hε : 4 * (R+1)^2 / (n*p)^2 + 1 / (2*(n*p*(1-p))) ≤ (4*(A+2)^2+1) / s^2 := by
    have h1 : 4 * (R+1)^2 / (n*p)^2 ≤ 4*(A+2)^2 / s^2 := by
      rw [hμ, div_le_div_iff₀ (by positivity) (by positivity)]
      have : R + 1 ≤ (A+2)*s := by rw [hR]; nlinarith
      have : (R+1)^2 ≤ ((A+2)*s)^2 := pow_le_pow_left₀ (by rw [hR]; positivity) this 2
      have : (0:ℝ) ≤ s^2 := by positivity
      nlinarith
    have h2 : 1 / (2*(n*p*(1-p))) ≤ 1 / s^2 := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have : (4*(A+2)^2+1) / s^2 = 4*(A+2)^2 / s^2 + 1/s^2 := by ring
    linarith
  have hid : (Real.log (binMass n p k) - Real.log (binMass n p m)) -
      (-(1/2) * ((((k:ℝ) - n*p)^2 - ((m:ℝ) - n*p)^2) / (n*p*(1-p)))) = Fb n p k - Fb n p m := by
    unfold Fb
    have : (n:ℝ)*p*(1-p) ≠ 0 := (mul_pos hμpos (by linarith : (0:ℝ) < 1 - p)).ne'
    field_simp; ring
  rw [hid]
  refine hcb.trans ?_
  calc |(k:ℝ) - m| * (4 * (R+1)^2 / (n*p)^2 + 1 / (2*(n*p*(1-p))))
      ≤ ((A+1) * s) * ((4*(A+2)^2+1) / s^2) := by
        have hv0 : 0 < (n:ℝ)*p*(1-p) := mul_pos hμpos (by linarith)
        apply mul_le_mul hkm hε (add_nonneg (by positivity) (div_nonneg zero_le_one (by linarith)))
          (by positivity)
    _ = _ := by field_simp

lemma pointMass_ratio {n : ℕ} {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (D : ℕ)
    (k m : ℕ → ℕ) (hkm : ∀ j, D ≤ j → k j = m j) (hpos : 0 < cylinder n p m D) :
    pointMass n p k = (cylinder n p k D / cylinder n p m D) * pointMass n p m := by
  have hk := (pointMass_tendsto hp0 hp1 k (n := n)).comp (tendsto_add_atTop_nat D)
  have hm := ((pointMass_tendsto hp0 hp1 m (n := n)).comp (tendsto_add_atTop_nat D)).const_mul
    (cylinder n p k D / cylinder n p m D)
  refine tendsto_nhds_unique hk (hm.congr (fun d => ?_))
  simp only [Function.comp]
  unfold cylinder
  rw [add_comm d D, Finset.prod_range_add, Finset.prod_range_add]
  have : ∏ x ∈ Finset.range d, binMass n (p (D + x)) (m (D + x)) =
      ∏ x ∈ Finset.range d, binMass n (p (D + x)) (k (D + x)) :=
    Finset.prod_congr rfl (fun x _ => by rw [hkm (D+x) (by omega)])
  rw [this]
  have hne : (∏ j ∈ Finset.range D, binMass n (p j) (m j)) ≠ 0 := hpos.ne'
  field_simp

lemma mode_close (n j : ℕ) : |(mode n j : ℝ) - n * prob j| ≤ 1 := by
  unfold mode prob
  set P := 2^(j+1) with hP
  have hP0 : 0 < P := by positivity
  have h1 := Nat.div_add_mod (n+1) P
  have h2 := Nat.mod_lt (n+1) hP0
  have h1' : (P:ℝ) * ((n+1)/P : ℕ) + ((n+1) % P : ℕ) = n + 1 := by exact_mod_cast h1
  have h2' : (((n+1) % P : ℕ):ℝ) < P := by exact_mod_cast h2
  have h3 : (0:ℝ) ≤ ((n+1) % P : ℕ) := by positivity
  have hPr : ((P:ℕ):ℝ) = 2^(j+1) := by rw [hP]; push_cast; ring
  have hhalf : (1/2:ℝ)^(j+1) = 1 / (P:ℝ) := by rw [hPr, one_div_pow]
  rw [hhalf]
  have hPpos : (0:ℝ) < P := by exact_mod_cast hP0
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP0
  set q : ℝ := (((n+1)/P : ℕ) : ℝ)
  set r : ℝ := (((n+1) % P : ℕ) : ℝ)
  have key : q - n * (1/P) = (1 - r)/P := by
    field_simp; linarith [h1']
  rw [key, abs_le]; constructor
  · rw [le_div_iff₀ hPpos]; linarith
  · rw [div_le_iff₀ hPpos]; linarith

lemma geom_sqrt2 (D : ℕ) : ∑ j ∈ Finset.range D, Real.sqrt 2 ^ (j+1) ≤ 4 * Real.sqrt 2 ^ D := by
  have hw : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ Real.sqrt 2 ^ D := by positivity
    have h43 : 4/3 ≤ Real.sqrt 2 := by nlinarith
    nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 3 * Real.sqrt 2 - 4)]

lemma sqrt_np (n j : ℕ) : Real.sqrt (n * prob j) = Real.sqrt n / Real.sqrt 2 ^ (j+1) := by
  have hw : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2 ^ (j+1))^2 = 2^(j+1) := by rw [← pow_mul, mul_comm, pow_mul, hw]
  rw [show (n:ℝ) * prob j = (Real.sqrt n / Real.sqrt 2 ^ (j+1))^2 by
    rw [div_pow, Real.sq_sqrt (by positivity), h2]; unfold prob
    rw [one_div_pow, mul_one_div]]
  exact Real.sqrt_sq (by positivity)

lemma w_pow_dim_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt 2 ^ (dim n) ≤ Real.sqrt (Real.sqrt n) := by
  have hw : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul, hw,
    Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
  have h1 : 2 ^ (dim n * 2) ≤ n := by
    calc 2 ^ (dim n * 2) ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) (by unfold dim; omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact_mod_cast h1

lemma k_le_n {n k : ℕ} {p A : ℝ} (hA : 0 < A) (hp0 : 0 < p) (hp1 : p ≤ 1/2)
    (hs : 2*(A+3) ≤ Real.sqrt (n*p))
    (hk : |(k:ℝ) - n*p| ≤ A * Real.sqrt (n*p*(1-p))) : k ≤ n := by
  set s := Real.sqrt (n*p) with hs_def
  have hμ : (n:ℝ)*p = s^2 := by rw [hs_def, Real.sq_sqrt]; positivity
  have hvle : Real.sqrt (n*p*(1-p)) ≤ s := by
    rw [hs_def]; apply Real.sqrt_le_sqrt; nlinarith [hμ, sq_nonneg s]
  have h1 := (abs_le.1 hk).2
  have h2 : A * Real.sqrt (n*p*(1-p)) ≤ A * s := mul_le_mul_of_nonneg_left hvle hA.le
  have h3 : A * s ≤ s^2/2 := by nlinarith
  have h4 : (n:ℝ)*p ≤ n/2 := by have : (0:ℝ) ≤ n := by positivity
                                nlinarith
  have : (k:ℝ) ≤ n := by nlinarith
  exact_mod_cast this

lemma part4 (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ → ℕ, central n A k → (∀ j, dim n ≤ j → k j = mode n j) →
        |(pointMass n prob k / modalMass n) / gaussRatio n k - 1| ≤
          C / Real.sqrt (Real.sqrt n) := by
  set K := (A+1)*(4*(A+2)^2+1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨8*K, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (max (2*(A+3)) (4*K)), eventually_ge_atTop 1]
    with n hr hn k hc hk
  set r := Real.sqrt (Real.sqrt n) with hr_def
  have hr1 : 2*(A+3) ≤ r := (le_max_left _ _).trans hr
  have hr2 : 4*K ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := by linarith
  have hsq : Real.sqrt n = r^2 := by rw [hr_def, Real.sq_sqrt (Real.sqrt_nonneg _)]
  set D := dim n with hD
  set w := Real.sqrt 2 with hw_def
  have hw1 : 1 ≤ w := by rw [hw_def, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hwD : w ^ D ≤ r := w_pow_dim_le hn
  have hsnp : ∀ j < D, r ≤ Real.sqrt (n * prob j) := by
    intro j hj
    rw [sqrt_np, hsq, le_div_iff₀ (by positivity)]
    have : w^(j+1) ≤ w^D := pow_le_pow_right₀ hw1 (by omega)
    nlinarith
  have hcoord : ∀ j ∈ Finset.range D,
      |(Real.log (binMass n (prob j) (k j)) - Real.log (binMass n (prob j) (mode n j))) -
        (-(1/2) * ((((k j:ℝ) - n*prob j)^2 - ((mode n j:ℝ) - n*prob j)^2) / variance n j))| ≤
        K / Real.sqrt (n * prob j) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact coord_final hA (prob_pos j) (prob_le_half j) (hr1.trans (hsnp j hj')) (hc j hj')
      (mode_close n j)
  have hkn : ∀ j ∈ Finset.range D, k j ≤ n := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact k_le_n hA (prob_pos j) (prob_le_half j) (hr1.trans (hsnp j hj')) (hc j hj')
  -- the sum bound
  have hsum : ∑ j ∈ Finset.range D, K / Real.sqrt (n * prob j) ≤ 4*K / r := by
    have : ∀ j ∈ Finset.range D, K / Real.sqrt (n * prob j) = K / r^2 * w^(j+1) := by
      intro j _
      rw [sqrt_np, hsq, ← hw_def]
      have : (0:ℝ) < w^(j+1) := by positivity
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have hg := geom_sqrt2 D
    rw [← hw_def] at hg
    calc K / r^2 * ∑ j ∈ Finset.range D, w^(j+1) ≤ K / r^2 * (4 * r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      _ = 4*K/r := by field_simp
  -- identity
  have hmpos : 0 < cylinder n prob (mode n) D :=
    Finset.prod_pos (fun j _ => binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))
  have hpm := pointMass_ratio prob0 prob1 D k (mode n) hk hmpos (n := n)
  have hratio : cylinder n prob k D / cylinder n prob (mode n) D =
      Real.exp (∑ j ∈ Finset.range D,
        (Real.log (binMass n (prob j) (k j)) - Real.log (binMass n (prob j) (mode n j)))) := by
    unfold cylinder
    rw [← Finset.prod_div_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Real.exp_sub, Real.exp_log (binMass_pos (prob_pos j) (prob_lt_one j) (hkn j hj)),
      Real.exp_log (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))]
  have hmodal := part2 n
  set E := ∑ j ∈ Finset.range D,
      ((Real.log (binMass n (prob j) (k j)) - Real.log (binMass n (prob j) (mode n j))) -
        (-(1/2) * ((((k j:ℝ) - n*prob j)^2 - ((mode n j:ℝ) - n*prob j)^2) / variance n j))) with hE
  have hid : (pointMass n prob k / modalMass n) / gaussRatio n k = Real.exp E := by
    rw [hpm]
    unfold modalMass
    rw [mul_div_assoc, div_self (by unfold modalMass at hmodal; exact hmodal.ne'), mul_one, hratio]
    unfold gaussRatio
    rw [← hD, ← Real.exp_sub, Finset.mul_sum, hE, ← Finset.sum_sub_distrib]
  have hEb : |E| ≤ 4*K/r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum hcoord).trans hsum
  have hE1 : |E| ≤ 1 := by
    refine hEb.trans ?_
    rw [div_le_one hrpos]; exact hr2
  rw [hid]
  calc |Real.exp E - 1| ≤ 2 * |E| := Real.abs_exp_sub_one_le hE1
    _ ≤ 2 * (4*K/r) := by linarith
    _ = 8*K/r := by ring

lemma log_fact {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) = Real.log (Stirling.stirlingSeq k) + (1/2) * Real.log 2
      + (1/2) * Real.log k + k * Real.log k - k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hsq : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.2 (by positivity)
  have hpow : 0 < ((k:ℝ) / Real.exp 1)^k := by positivity
  have hf : (k.factorial : ℝ) = Stirling.stirlingSeq k * (Real.sqrt (2*k) * ((k:ℝ) / Real.exp 1)^k) := by
    unfold Stirling.stirlingSeq
    field_simp
  have hs : 0 < Stirling.stirlingSeq k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
    exact Stirling.stirlingSeq'_pos k'
  rw [hf, Real.log_mul hs.ne' (by positivity), Real.log_mul hsq.ne' hpow.ne', Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_div hk0.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by norm_num) hk0.ne']
  ring

lemma stirling_bounds {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq k) ∧
    Real.log (Stirling.stirlingSeq k) ≤ Real.log (Real.exp 1 / Real.sqrt 2) := by
  have h1 : Real.sqrt Real.pi ≤ Stirling.stirlingSeq k := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k')
  rw [Stirling.stirlingSeq_one] at h2
  exact ⟨Real.log_le_log hpi h1, Real.log_le_log (hpi.trans_le h1) h2⟩

noncomputable def KL (n m : ℕ) (p : ℝ) : ℝ :=
  (m:ℝ) * (Real.log (n*p) - Real.log m) + ((n:ℝ) - m) * (Real.log (n*(1-p)) - Real.log ((n:ℝ) - m))

lemma kl_bounds {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    -(((m:ℝ) - n*p)^2 / (n*p*(1-p))) ≤ KL n m p ∧ KL n m p ≤ 0 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hnm : (0:ℝ) < (n:ℝ) - m := by
    have : (m:ℝ) + 1 ≤ n := by exact_mod_cast hmn
    linarith
  have hn : (0:ℝ) < n := by linarith
  have hq : 0 < 1 - p := by linarith
  have hnp : 0 < (n:ℝ)*p := by positivity
  have hnq : 0 < (n:ℝ)*(1-p) := by positivity
  have e1 : Real.log (n*p) - Real.log m = Real.log ((n*p)/m) := (Real.log_div hnp.ne' hm0.ne').symm
  have e2 : Real.log (n*(1-p)) - Real.log ((n:ℝ) - m) = Real.log ((n*(1-p))/((n:ℝ)-m)) :=
    (Real.log_div hnq.ne' hnm.ne').symm
  have u1 := Real.log_le_sub_one_of_pos (show 0 < (n*p)/m by positivity)
  have u2 := Real.log_le_sub_one_of_pos (show 0 < (n*(1-p))/((n:ℝ)-m) by positivity)
  have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < (n*p)/m by positivity)
  have l2 := Real.one_sub_inv_le_log_of_pos (show 0 < (n*(1-p))/((n:ℝ)-m) by positivity)
  rw [inv_div] at l1 l2
  simp only [KL, e1, e2]
  constructor
  · have a1 : (m:ℝ) * (1 - m/(n*p)) ≤ m * Real.log ((n*p)/m) := mul_le_mul_of_nonneg_left l1 hm0.le
    have a2 : ((n:ℝ)-m) * (1 - ((n:ℝ)-m)/(n*(1-p))) ≤ ((n:ℝ)-m) * Real.log ((n*(1-p))/((n:ℝ)-m)) :=
      mul_le_mul_of_nonneg_left l2 hnm.le
    have : (m:ℝ) * (1 - m/(n*p)) + ((n:ℝ)-m) * (1 - ((n:ℝ)-m)/(n*(1-p))) = -(((m:ℝ) - n*p)^2 / (n*p*(1-p))) := by
      field_simp; ring
    linarith
  · have a1 : (m:ℝ) * Real.log ((n*p)/m) ≤ m * ((n*p)/m - 1) := mul_le_mul_of_nonneg_left u1 hm0.le
    have a2 : ((n:ℝ)-m) * Real.log ((n*(1-p))/((n:ℝ)-m)) ≤ ((n:ℝ)-m) * ((n*(1-p))/((n:ℝ)-m) - 1) :=
      mul_le_mul_of_nonneg_left u2 hnm.le
    have : (m:ℝ) * ((n*p)/m - 1) + ((n:ℝ)-m) * ((n*(1-p))/((n:ℝ)-m) - 1) = 0 := by
      field_simp; ring
    linarith

lemma log_binMass_formula {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    Real.log (binMass n p m) =
      (Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (n-m)))
      - (1/2) * Real.log 2 + (1/2) * (Real.log n - Real.log m - Real.log ((n:ℝ) - m))
      + ((m:ℝ) * (Real.log (n*p) - Real.log m) + ((n:ℝ) - m) * (Real.log (n*(1-p)) - Real.log ((n:ℝ) - m))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hnm' : 1 ≤ n - m := by omega
  have hcast : ((n - m : ℕ) : ℝ) = (n:ℝ) - m := by push_cast [show m ≤ n by omega]; ring
  have hnm : (0:ℝ) < (n:ℝ) - m := by rw [← hcast]; exact_mod_cast (show 0 < n - m by omega)
  have hn : (0:ℝ) < n := by linarith
  have hq : 0 < 1 - p := by linarith
  have hC : (n.choose m : ℝ) = n.factorial / (m.factorial * (n-m).factorial) := Nat.cast_choose ℝ (by omega)
  have hf1 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hf2 : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hf3 : (0:ℝ) < (n-m).factorial := by exact_mod_cast Nat.factorial_pos (n-m)
  unfold binMass
  rw [hC, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div hf1.ne' (by positivity), Real.log_mul hf2.ne' hf3.ne', Real.log_pow, Real.log_pow,
    log_fact (by omega : 1 ≤ n), log_fact hm, log_fact hnm', hcast,
    Real.log_mul hn.ne' hp0.ne', Real.log_mul hn.ne' hq.ne']
  ring

lemma abs_log_sub_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (h1 : y / c ≤ x) (h2 : x ≤ c * y) :
    |Real.log x - Real.log y| ≤ Real.log c := by
  rw [← Real.log_div hx.ne' hy.ne', abs_le]
  constructor
  · rw [← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hy]; rw [div_le_iff₀ hc] at h1; field_simp; linarith
  · apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hy]; linarith

noncomputable def c1 : ℝ := |Real.log (Real.sqrt Real.pi)| + |Real.log (Real.exp 1 / Real.sqrt 2)|
noncomputable def K0 : ℝ := 3 * c1 + 2 * Real.log 2 + 4

lemma mode_mul_le (n j : ℕ) : (mode n j : ℝ) ≤ (n+1) * prob j := by
  have h := Nat.div_mul_le_self (n+1) (2^(j+1))
  have h' : (mode n j : ℝ) * 2^(j+1) ≤ n + 1 := by unfold mode; exact_mod_cast h
  unfold prob
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  exact h'

lemma term_bound {n j : ℕ} (hn : 2 ≤ n) (hj : j < J n) :
    |Real.log (binMass n (prob j) (mode n j)) + (1/2) * (Real.log n + Real.log (prob j))| ≤ K0 := by
  set m := mode n j with hm_def
  set p := prob j with hp_def
  have hm1 : 1 ≤ m := one_le_mode hj
  have hmn : m + 1 ≤ n := by
    have : m ≤ (n+1)/2 := by
      rw [hm_def]; unfold mode
      exact Nat.div_le_div_left (by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
    omega
  have hp0 : 0 < p := prob_pos j
  have hp1 : p ≤ 1/2 := prob_le_half j
  have hplt : p < 1 := by linarith
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmnr : (m:ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hmle : (m:ℝ) ≤ (n+1) * p := mode_mul_le n j
  have hclose : |(m:ℝ) - n*p| ≤ 1 := mode_close n j
  have hcl := abs_le.1 hclose
  have hnp : (1/2:ℝ) ≤ n * p := by nlinarith
  rw [log_binMass_formula hp0 hplt hm1 hmn]
  obtain ⟨klo, khi⟩ := kl_bounds hp0 hplt hm1 hmn
  have hT : |KL n m p| ≤ 4 := by
    rw [abs_le]; constructor
    · have hv : (1/4:ℝ) ≤ n*p*(1-p) := by nlinarith
      have : ((m:ℝ) - n*p)^2 ≤ 1 := by nlinarith
      have : ((m:ℝ) - n*p)^2 / (n*p*(1-p)) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    · linarith
  have hS := stirling_bounds (by omega : 1 ≤ n)
  have hS2 := stirling_bounds hm1
  have hS3 := stirling_bounds (by omega : 1 ≤ n - m)
  have hc1a : |Real.log (Real.sqrt Real.pi)| ≤ c1 := by unfold c1; linarith [abs_nonneg (Real.log (Real.exp 1 / Real.sqrt 2))]
  have hc1b : |Real.log (Real.exp 1 / Real.sqrt 2)| ≤ c1 := by unfold c1; linarith [abs_nonneg (Real.log (Real.sqrt Real.pi))]
  have ha := abs_le.1 hc1a
  have hb := abs_le.1 hc1b
  -- half-log term
  have hnm0 : (0:ℝ) < (n:ℝ) - m := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hlog8 : |Real.log ((m:ℝ) * ((n:ℝ) - m)) - Real.log ((n:ℝ) * (n*p))| ≤ Real.log 8 := by
    apply abs_log_sub_le (by positivity) (by positivity) (by norm_num)
    · have h1 : (n:ℝ)*p/2 ≤ m := by nlinarith
      have h2 : (n:ℝ)/4 ≤ (n:ℝ) - m := by nlinarith
      have : (n:ℝ)*p/2 * ((n:ℝ)/4) ≤ m * ((n:ℝ) - m) := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    · have h1 : (m:ℝ) ≤ 3 * (n*p) := by linarith
      have h2 : (n:ℝ) - m ≤ n := by linarith
      have : (m:ℝ) * ((n:ℝ) - m) ≤ 3 * (n*p) * n := mul_le_mul h1 h2 hnm0.le (by positivity)
      have : 0 ≤ (n:ℝ)*(n*p) := by positivity
      nlinarith
  rw [Real.log_mul hm0.ne' hnm0.ne', Real.log_mul hn0.ne' (by positivity), Real.log_mul hn0.ne' hp0.ne']
    at hlog8
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hl8] at hlog8
  obtain ⟨h8a, h8b⟩ := abs_le.1 hlog8
  obtain ⟨hTa, hTb⟩ := abs_le.1 hT
  obtain ⟨hS1, hS1'⟩ := hS
  obtain ⟨hS2, hS2'⟩ := hS2
  obtain ⟨hS3, hS3'⟩ := hS3
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold KL at hTa hTb
  unfold K0
  rw [abs_le]; constructor <;> linarith

lemma log_prob (j : ℕ) : Real.log (prob j) = -((j:ℝ)+1) * Real.log 2 := by
  unfold prob
  rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring

lemma sum_formula (L l2 : ℝ) (D : ℕ) :
    ∑ j ∈ Finset.range D, (-(1/2) * (L - ((j:ℝ)+1) * l2)) = -(1/2) * (D * L - l2 * D * (D+1) / 2) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma J_bounds {n : ℕ} (hn : 1 ≤ n) :
    (J n : ℝ) * Real.log 2 ≤ Real.log n + Real.log 2 ∧ Real.log n ≤ ((J n : ℝ) + 1) * Real.log 2 := by
  have h1 : 2^(J n) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : n + 1 < 2^(J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1' : (2:ℝ)^(J n) ≤ 2 * n := by
    have : (2:ℝ)^(J n) ≤ n + 1 := by exact_mod_cast h1
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2' : (n:ℝ) ≤ 2^(J n + 1) := by
    have : ((n:ℝ) + 1) < 2^(J n + 1) := by exact_mod_cast h2
    linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · have := Real.log_le_log (by positivity) h1'
    rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne'] at this
    linarith
  · have := Real.log_le_log hn0 h2'
    rw [Real.log_pow] at this
    push_cast at this; linarith

lemma main_bound {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (modalMass n) + (Real.log n)^2 / (4 * Real.log 2)| ≤
      4 + (Real.log n + Real.log 2) * K0 / Real.log 2 + Real.log n / 4 + Real.log 2 / 2 := by
  set L := Real.log n with hL
  set l2 := Real.log 2 with hl2
  have hl2pos : 0 < l2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K0 := by
    unfold K0 c1; positivity
  obtain ⟨hJ1, hJ2⟩ := J_bounds (by omega : 1 ≤ n)
  rw [← hL, ← hl2] at hJ1 hJ2
  have hcylpos := cylJ_pos n
  have hlogcyl : Real.log (cylinder n prob (mode n) (J n)) =
      ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) := by
    unfold cylinder
    exact Real.log_prod (fun j _ => (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)).ne')
  have hdiff : |Real.log (cylinder n prob (mode n) (J n)) -
      ∑ j ∈ Finset.range (J n), (-(1/2) * (L - ((j:ℝ)+1) * l2))| ≤ (J n) * K0 := by
    rw [hlogcyl, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range (J n), K0 := by
          apply Finset.sum_le_sum
          intro j hj
          have := term_bound hn (Finset.mem_range.1 hj)
          rw [log_prob] at this
          have e : Real.log (binMass n (prob j) (mode n j)) - (-(1/2) * (L - ((j:ℝ)+1) * l2)) =
              Real.log (binMass n (prob j) (mode n j)) + 1 / 2 * (Real.log n + -((j:ℝ) + 1) * Real.log 2) := by
            rw [hL, hl2]; ring
          rw [e]; exact this
      _ = _ := by simp
  rw [sum_formula] at hdiff
  have hm1 : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) (J n)) :=
    Real.log_le_log (part2 n) (modal_le n)
  have hm2 : Real.log (cylinder n prob (mode n) (J n)) - 4 ≤ Real.log (modalMass n) := by
    have := Real.log_le_log (by positivity) (modal_ge n)
    rw [Real.log_mul hcylpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith
  set u := (J n : ℝ) * l2 with hu
  have hJ : (J n : ℝ) = u / l2 := by rw [hu]; field_simp
  have hS : -(1/2) * ((J n:ℝ) * L - l2 * (J n) * ((J n) + 1) / 2) + L^2 / (4 * l2)
      = (u - L)^2 / (4 * l2) + u / 4 := by
    rw [hJ]; field_simp; ring
  have hJK : (J n : ℝ) * K0 ≤ (L + l2) * K0 / l2 := by
    rw [hJ, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hl2pos.le
    exact mul_le_mul_of_nonneg_right (by rw [hu] at *; linarith) hK0
  have hu1 : (u - L)^2 ≤ l2^2 := by
    have : -l2 ≤ u - L := by rw [hu]; linarith
    have : u - L ≤ l2 := by rw [hu]; linarith
    nlinarith
  have hq1 : (u - L)^2 / (4 * l2) ≤ l2 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq0 : 0 ≤ (u - L)^2 / (4 * l2) := by positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu2 : u ≤ L + l2 := by rw [hu]; linarith
  obtain ⟨hd1, hd2⟩ := abs_le.1 hdiff
  rw [abs_le]; constructor <;> nlinarith

lemma part3 : Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) := by
  set l2 := Real.log 2 with hl2
  have hl2pos : 0 < l2 := Real.log_pos (by norm_num)
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  set a := 4 + K0 + l2 / 2 with ha
  set b := K0 / l2 + 1/4 with hb
  have hlim : Tendsto (fun n : ℕ => a * ((Real.log n)⁻¹)^2 + b * (Real.log n)⁻¹) atTop (𝓝 0) := by
    have := ((hinv.pow 2).const_mul a).add (hinv.const_mul b)
    simpa using this
  have hg : Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2 + 1 / (4 * l2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hLpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hmb := main_bound hn
    rw [← hl2] at hmb
    rw [Real.norm_eq_abs]
    have : Real.log (modalMass n) / (Real.log n)^2 + 1 / (4 * l2) =
        (Real.log (modalMass n) + (Real.log n)^2 / (4 * l2)) / (Real.log n)^2 := by
      field_simp
    rw [this, abs_div, abs_of_pos (by positivity : (0:ℝ) < (Real.log n)^2), div_le_iff₀ (by positivity)]
    have e : (a * ((Real.log n)⁻¹)^2 + b * (Real.log n)⁻¹) * (Real.log n)^2 = a + b * Real.log n := by
      field_simp
    rw [e, ha, hb]
    have : (Real.log n + l2) * K0 / l2 = K0 / l2 * Real.log n + K0 := by field_simp
    linarith
  have := hg.add_const (-(1 / (4 * l2)))
  simp only [zero_add, add_neg_cancel_right] at this
  exact this

end OMA.S_mo_190458

theorem OMA.solution : type_of% @OMA.S_mo_190458.main := by
  exact ⟨OMA.S_mo_190458.part1, OMA.S_mo_190458.part2, OMA.S_mo_190458.part3, OMA.S_mo_190458.part4⟩
