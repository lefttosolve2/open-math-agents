import OMAStatements.S_mo_339089
open OMA.S_mo_339089 Finset

private lemma tangent (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(n+1) + ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hy
    have k := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*x^n by positivity) (sq_nonneg (y-x))
    rw [pow_succ x n,pow_succ y n] at h
    push_cast
    simp only [pow_succ]
    linarith

private lemma step (n : ℕ) (hn : 1 ≤ n) {k a b d : ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : (k+1)*b ≤ k*a + d) :
    b^(n+1) + 2*(k+1)*b^(n+1) ≤ 2*k*a^(n+1) + 2*(n+1:ℝ)*4^n*d^(n+1) := by
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left (tangent n hb ha) hk
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*b^n by positivity)
  have hx : (k+1)*b^(n+1) + n*b^(n+1) ≤ k*a^(n+1) + ((n:ℝ)+1)*b^n*d := by
    rw [pow_succ b n] at ht ⊢
    linarith
  rcases le_total b (4*d) with h1|h2
  · have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h1 n)
      (show 0 ≤ ((n:ℝ)+1)*d by positivity)
    rw [mul_pow] at he
    have h3 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hb (n+1))
    rw [pow_succ d n]
    linarith [pow_nonneg hb (n+1)]
  · have he := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ((n:ℝ)+1)*b^n by positivity)
    have h3 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hb (n+1))
    rw [pow_succ b n] at h3 hx ⊢
    linarith [show 0 ≤ 2*(n+1:ℝ)*4^n*d^(n+1) by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro p hp
  constructor
  · intro a d W ha hd hw hstep hlo hi
    cases p with
    | zero => omega
    | succ n =>
      let K := (1 + 2*(n+1)*4^n : ℝ)
      have hk : 0 ≤ K := by unfold K; positivity
      have aux (m : ℕ) : (∑ k ∈ range m, W k) + 2*m*a m^(n+1) ≤
          K * ∑ k ∈ range m, d k^(n+1) := by
        induction m with
        | zero => simp
        | succ m ih =>
          have h := step n (by omega) (Nat.cast_nonneg m) (ha m) (ha (m+1)) (hd m) (hstep m)
          rw [sum_range_succ,sum_range_succ]
          push_cast
          unfold K at ih ⊢
          linarith [hlo m]
      have bound (m : ℕ) : (∑ k ∈ range m, W k) ≤ K * ∑' k, d k^(n+1) := by
        have ht := hi.sum_le_tsum (range m) (fun k _ => pow_nonneg (hd k) _)
        exact (le_trans (le_add_of_nonneg_right (by have := ha m; positivity))
          (aux m)).trans (mul_le_mul_of_nonneg_left ht hk)
      refine ⟨summable_of_sum_range_le hw bound,?_⟩
      simpa [K] using Real.tsum_le_of_sum_range_le hw bound
  intro V _ _ E A he C hc hcut
  apply Metric.dense_iff.mpr
  intro u ε hε
  obtain ⟨w,hwu,hw⟩ := Metric.dense_iff.mp he u (ε/2) (half_pos hε)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (|A w|^p*C/(ε/2)^p))
  have hn1 : 1 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨v,hv,hav,hvle⟩ := hcut n (by exact_mod_cast hn1.le)
  let c := A w / (n:ℝ)
  have he' : ‖c • v‖ < ε/2 := by
    apply lt_of_pow_lt_pow_left₀ p (half_pos hε).le
    rw [norm_smul,Real.norm_eq_abs,mul_pow,show |c| = |A w| / n by
      unfold c; rw [abs_div,abs_of_pos hn0],div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < (ε/2)^p)).mp
      (lt_of_le_of_lt (le_max_right _ _) hn)
    have h2 := mul_lt_mul_of_pos_left h1 hn0
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1.le hp)
      (show 0 ≤ (ε/2)^p by positivity)
    linarith [mul_le_mul_of_nonneg_left hvle (pow_nonneg (abs_nonneg (A w)) p)]
  refine ⟨w - c • v, ?_, E.sub_mem hw (E.smul_mem c hv),?_⟩
  · rw [Metric.mem_ball] at hwu ⊢
    have heq : dist (w - c • v) w = ‖c • v‖ := by simp
    exact (dist_triangle _ w _).trans_lt (by linarith)
  · change A (w - c • v) = 0
    rw [map_sub,map_smul,hav,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ hn0.ne', sub_self]

