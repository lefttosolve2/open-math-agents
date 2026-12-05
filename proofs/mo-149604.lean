import OMAStatements.S_mo_149604
/-! The normalized gamma factor at integer shape is a Poisson upper tail.
Its exponential generating function bounds the omitted and retained tails
separately, without assuming either proposed sharp cutoff. -/
namespace GammaCutoffs
open Real Finset OMA.S_mo_149604
private noncomputable def w (t : ℝ) (j : ℕ) := exp (-t) * t^j / j.factorial
private noncomputable def approx (k : ℕ) (t : ℝ) := 1 - ∑ j ∈ range k, w t j

private theorem wder (j : ℕ) (t : ℝ) :
    HasDerivAt (fun x => w x (j+1)) (w t j-w t (j+1)) t := by
  have h := (((hasDerivAt_id t).neg.exp.mul (hasDerivAt_pow (j+1) t)).div_const ((j+1).factorial : ℝ))
  convert h using 1 <;> try rfl
  simp [w,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

private theorem ader (k : ℕ) (t : ℝ) : HasDerivAt (approx (k+1)) (w t k) t := by
  induction k with
  | zero =>
    unfold approx
    simpa [w] using ((hasDerivAt_id t).neg.exp.const_sub 1)
  | succ k ih =>
    convert ih.sub (wder k t) using 1 <;> try rfl
    · funext x
      simp [approx,sum_range_succ]; ring
    · ring

private theorem p_eq (k : ℕ) (t : ℝ) : P k t = approx k t := by
  cases k with
  | zero => simp [P,approx]
  | succ k =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun x _ => ader k x) ((by unfold w;fun_prop : Continuous (fun x => w x k)).intervalIntegrable 0 t)
    have ha : approx (k+1) 0 = 0 := by
      simp [approx,sum_range_succ',w]
    simpa [ha,w,intervalIntegral.integral_div,Real.Gamma_nat_eq_factorial,P] using h

private theorem exact_formula (n : ℕ) (a t : ℝ) : S n a t =
    ∑ k ∈ range (n+1), (n.choose k : ℝ)*a^k*(1-exp (-t)*∑ j ∈ range k, t^j/(j.factorial:ℝ)) := by
  simp only [S,p_eq,approx,w,Finset.mul_sum,mul_div_assoc]

private theorem examples : S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  rw [exact_formula,exact_formula]
  have hcut : (range 3).filter (fun k => k ≤ 1) = {0,1} := by decide
  norm_num [binomCut,Finset.sum_range_succ,hcut,Real.exp_neg]
  constructor <;> field_simp <;> linarith [Real.exp_one_lt_three,Real.exp_one_gt_d9]

private theorem mgf (t r : ℝ) : HasSum (fun j => w t j * r^j) (exp (t*(r-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t*r)).mul_left (exp (-t))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add] at h
  rw [show t*(r-1) = -t+t*r by ring]
  apply h.congr_fun
  intro j; dsimp [w]; rw [mul_pow]; ring

private theorem nong {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ w t j := by unfold w; positivity



private theorem normalized (t : ℝ) : HasSum (w t) 1 := by simpa using mgf t 1

private theorem shifted {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (k : ℕ) :
    HasSum (fun j => f (j+k)) (a-∑ j ∈ range k, f j) :=
  (hasSum_nat_add_iff k).mpr (by simpa using h)

private theorem bounds (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ P k t ∧ P k t ≤ 1 := by
  rw [p_eq]; unfold approx
  have h := (normalized t).summable.sum_le_tsum (range k) (fun j _ => nong ht j)
  rw [(normalized t).tsum_eq] at h
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (sum_nonneg (fun j _ => nong ht j))⟩

private theorem lower {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr' : r ≤ 1) {k m : ℕ}
    (hk : k ≤ m) : 1-exp (t*(r-1))/r^m ≤ P k t := by
  rw [p_eq]; unfold approx
  apply sub_le_sub_left
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ range k, w t j*r^j := sum_le_sum fun j hj =>
       mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' (by have := mem_range.mp hj; omega)) (nong ht j)
    _ ≤ _ := by
      rw [← (mgf t r).tsum_eq]
      exact (mgf t r).summable.sum_le_tsum _ (fun j _ => mul_nonneg (nong ht j) (pow_nonneg hr.le j))

private theorem upper {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) {k m : ℕ} (hk : m < k) :
    P k t ≤ exp (t*(s-1))/s^(m+1) := by
  have hpos : 0 < s := by linarith
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  let f (j : ℕ) := w t j*s^j
  have hn := (shifted (normalized t) k).mul_right (s^(m+1))
  have he := shifted (mgf t s) k
  have hle := hn.summable.tsum_le_tsum (g := fun j => f (j+k)) (fun j =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega : m+1 ≤ j+k)) (nong ht _)) he.summable
  change _ ≤ ∑' j, w t (j+k)*s^(j+k) at hle
  rw [hn.tsum_eq,he.tsum_eq] at hle
  exact (by simpa only [p_eq, approx] using hle : P k t * s^(m+1) ≤ _).trans
    (sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (nong ht j) (pow_nonneg hpos.le _)))


private theorem cutoffs (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 1 ≤ s) :
    (1 - exp (t*(r-1))/r^m) * binomCut n m a ≤ S n a t ∧
    S n a t ≤ binomCut n m a + exp (t*(s-1))/s^(m+1)*((1+a)^n-binomCut n m a) := by
  let W (k : ℕ) : ℝ := n.choose k * a^k
  let U := (range (n+1)).filter (fun k => k ≤ m)
  let V := (range (n+1)).filter (fun k => ¬ k ≤ m)
  let L := 1-exp (t*(r-1))/r^m
  let H := exp (t*(s-1))/s^(m+1)
  have hw (k : ℕ) : 0 ≤ W k := by dsimp [W]; positivity
  have hwP (k : ℕ) : 0 ≤ W k * P k t := mul_nonneg (hw k) (bounds t ht.le k).1
  have part (f : ℕ → ℝ) : (∑ k ∈ U, f k)+(∑ k ∈ V, f k) = ∑ k ∈ range (n+1), f k :=
    sum_filter_add_sum_filter_not _ _ _
  have hsum : S n a t = (∑ k ∈ U, W k*P k t) + ∑ k ∈ V, W k*P k t := (part _).symm
  have total : ∑ k ∈ range (n+1), W k = (1+a)^n := by
    rw [add_comm 1 a,add_pow]
    simp [W,mul_comm]
  have rest : (1+a)^n-binomCut n m a = ∑ k ∈ V, W k := by
    rw [← total,← part W]
    change _ + _ - (∑ k ∈ U,W k) = _
    ring
  rw [hsum,rest]
  change L*(∑ k ∈ U,W k) ≤ _ ∧ _ ≤ (∑ k ∈ U,W k)+H*(∑ k ∈ V,W k)
  simp only [Finset.mul_sum]
  constructor
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun k _ => hwP k)
    apply sum_le_sum
    intro k hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (lower ht.le hr hr' (mem_filter.mp hk).2) (hw k)
  · apply add_le_add
    · apply sum_le_sum
      intro k _
      exact mul_le_of_le_one_right (hw k) (bounds t ht.le k).2
    · apply sum_le_sum
      intro k hk
      rw [mul_comm H]
      exact mul_le_mul_of_nonneg_left (upper ht.le hs (lt_of_not_ge (mem_filter.mp hk).2)) (hw k)

end GammaCutoffs

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  exact ⟨fun n a t _ => GammaCutoffs.exact_formula n a t,GammaCutoffs.examples,GammaCutoffs.cutoffs⟩
