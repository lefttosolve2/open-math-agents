import OMAStatements.S_mo_283096

namespace OMA.S_mo_283096
open Filter Real Finset
noncomputable section
open scoped Classical

private lemma block_le (D : Set ℕ) {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 < t) : block D x y t ≤ (y-x)*t⁻¹+1 := by
  have hl := Nat.floor_mono (div_le_div_of_nonneg_right hxy ht.le)
  unfold block factors
  refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
  rw [Nat.card_Ioc, Nat.cast_sub hl, ← div_eq_mul_inv, sub_div]
  linarith [Nat.floor_le (div_nonneg (hx.trans hxy) ht.le),
    Nat.lt_floor_add_one (x/t)]

private lemma geom {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑ i ∈ range n, q⁻¹ ^ i ≤ 1 / (1 - q⁻¹) := by
  simpa only [range_eq_Ico, pow_zero] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (by positivity : 0 ≤ q⁻¹)
      (inv_lt_one_of_one_lt₀ hq))

private lemma cut_le {q y : ℝ} (hq : 1 < q) (hy : 1 ≤ log y) :
    (cut q y : ℝ) ≤ log y * (1 / log q + 1) := by
  unfold cut
  push_cast
  have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ log y) (log_pos hq).le)
  linarith [show log y * (1 / log q + 1) = log y / log q + log y by ring]

private lemma log_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (log x)^2 ≤ ε*x := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).bound hε
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hx0
  simpa only [rpow_two, rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hx0] using hx

-- Keep both error sources separate so no logarithm multiplies the interval length.
private lemma count_le (D : Set ℕ) {a b x y : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ log y) :
    count D a b x y ≤
      (y-x) * (1 / (1-a⁻¹)) * (1 / (1-b⁻¹)) +
      (log y)^2 * (1 / log a + 1) * (1 / log b + 1) := by
  have hab : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hbb : 0 < 1-b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have hla := log_pos ha
  have hlb := log_pos hb
  have hy' : 0 ≤ log y := by linarith
  let A := cut a y
  let B := cut b y
  calc
    _ ≤ ∑ i ∈ range A, ∑ j ∈ range B, ((y-x)*a⁻¹^i*b⁻¹^j+1) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [mul_inv, inv_pow, mul_assoc] using
        block_le D hx hxy (show 0 < a^i*b^j by positivity)
    _ = (y-x) * (∑ i ∈ range A, a⁻¹^i) * (∑ j ∈ range B, b⁻¹^j) +
        (A:ℝ)*B := by
      simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const,
        card_range, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · have : 0 ≤ y-x := sub_nonneg.mpr hxy
        exact mul_le_mul (mul_le_mul_of_nonneg_left (geom ha A) this) (geom hb B)
          (by positivity) (by positivity)
      · convert! mul_le_mul (cut_le ha hy) (cut_le hb hy) (by positivity) (by positivity)
          using 1
        ring


private lemma enumeration (D : Set ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ExactEnumeration D a b := by
  intro x y hx hy i j m
  have ht : 0 < a^i * b^j := by positivity
  have hy' : 0 < y := by linarith
  have hcut (q : ℝ) (hq : 1 < q) (k : ℕ) (h : q^k ≤ y) : k < cut q y := by
    refine Nat.lt_succ_of_le ((Nat.le_floor_iff
      (div_nonneg (log_nonneg hy) (log_pos hq).le)).mpr ?_)
    rw [le_div_iff₀ (log_pos hq), ← log_pow]
    exact log_le_log (by positivity) h
  simp only [factors, mem_filter, mem_Ioc, Nat.floor_lt (div_nonneg hx ht.le),
    Nat.le_floor_iff (div_nonneg hy'.le ht.le), div_lt_iff₀ ht, le_div_iff₀ ht]
  constructor
  · rintro ⟨_, _, ⟨h₁, h₂⟩, hc⟩
    refine ⟨Nat.pos_of_ne_zero ?_, hc, h₁, h₂⟩
    intro hm
    simp [hm] at h₁
    linarith
  · rintro ⟨hm, hc, h₁, h₂⟩
    have h₃ : a^i * b^j ≤ y := le_trans
      (le_mul_of_one_le_left ht.le (by exact_mod_cast hm)) h₂
    exact ⟨hcut a ha i ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le)).trans h₃),
      hcut b hb j ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha.le)).trans h₃),
      ⟨h₁, h₂⟩, hc⟩

-- At this deletion scale the discrepancy is absorbed by the RH allowance.
-- Multiplying by log x still gives o(x), as needed for PNT.
private lemma transfer (D : Set ℕ) (a b : ℝ) (hs : Sparse D) :
    (PNT pi0 → PNT (perturbed D a b)) ∧ (RH pi0 → RH (perturbed D a b)) := by
  obtain ⟨K, hK, hdel⟩ := hs
  have he : ∀ᶠ x : ℝ in atTop, |perturbed D a b x - pi0 x| ≤ (K+2) * √x * log x := by
    filter_upwards [hdel, tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop 1, eventually_ge_atTop a, eventually_ge_atTop b] with x h hx hx' ha hb
    have hn : 0 ≤ removed D x := by unfold removed; positivity
    have h₁ := one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hx') hx
    rw [perturbed, if_pos ha, if_pos hb, abs_le]
    constructor <;> linarith
  constructor
  · intro hp ε hε
    have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).bound
      (show 0 < (ε/2)/(K+2) by positivity)
    filter_upwards [hp (ε/2) (by positivity), he, h,
      tendsto_log_atTop.eventually_ge_atTop 0, eventually_ge_atTop 0] with x h h' h'' hx hx'
    simp only [rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg _)] at h''
    have hm := mul_le_mul_of_nonneg_right h'' (show 0 ≤ (K+2)*√x by positivity)
    have hu : ε/2/(K+2) * √x * ((K+2)*√x) = (ε/2)*x := by
      conv_rhs => rw [← sq_sqrt hx']
      field_simp
    rw [hu] at hm
    rw [abs_le] at h h' ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_right h'.1 hx,
      mul_le_mul_of_nonneg_right h'.2 hx]
  · rintro ⟨C, hc, h⟩
    refine ⟨C+(K+2), by positivity, ?_⟩
    filter_upwards [h, he] with x h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

-- The next retained prime is at most two ordinary steps away. The ordinary
-- Cramér bound itself gives eventual doubling at each step.
private lemma gaps {D : Set ℕ} {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hn : ∀ᶠ n : ℕ in atTop, n ∉ D ∨ n+1 ∉ D)
    (hc : ordinaryCramer) : newCramer D a b := by
  obtain ⟨C, hC, hgap⟩ := hc
  have hA : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hB : 0 < 1-b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have hla := log_pos ha
  have hlb := log_pos hb
  refine ⟨32*C*(1/(1-a⁻¹))*(1/(1-b⁻¹)) + 16*(1/log a+1)*(1/log b+1),
    by positivity, ?_⟩
  have hmono : Monotone p := by
    intro i j hij
    unfold p
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hij
  have hp : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    unfold p
    exact_mod_cast (Nat.le_add_right i 2).trans (Nat.add_two_le_nth_prime i)
  have hev : ∀ᶠ i : ℕ in atTop,
      (i ∉ D ∨ i+1 ∉ D) ∧ 1 ≤ p i ∧ 1 ≤ log (p i) ∧
      p (i+1) - p i ≤ C * (log (p i))^2 ∧ p (i+1) ≤ 2*p i := by
    filter_upwards [hn, hp.eventually_ge_atTop 1, (tendsto_log_atTop.comp hp).eventually_ge_atTop 1,
      hgap, hp.eventually (log_sq C⁻¹ (by positivity))] with i hn' hp' hl hg hq
    refine ⟨hn', hp', hl, hg, ?_⟩
    have := mul_le_mul_of_nonneg_left hq hC.le
    rw [← mul_assoc C C⁻¹, mul_inv_cancel₀ hC.ne', one_mul] at this
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop N] with n hnN
  intro _ m hnm _ hmin
  obtain ⟨_, hx, hlx, h1, h2⟩ := hN n hnN
  obtain ⟨hd, _, _, h3, h4⟩ := hN (n+1) (by omega)
  have hm : m ≤ n+2 := by
    by_contra! h
    exact hd.elim (fun h' => h' (hmin _ (by omega) (by omega)))
      (fun h' => h' (hmin _ (by omega) (by omega)))
  have hx' : 0 < p n := by linarith
  have hmy := hmono hm
  have hxy := hmono hnm.le
  have hny := hmono (show n+1 ≤ m by omega)
  have hl : log (p n) ≤ log (p m) := log_le_log hx' hxy
  have hl' : log (p (n+1)) ≤ log (p m) :=
    log_le_log (hx'.trans_le (hmono (by omega))) hny
  have hbnd : log (p m) ≤ 4 * log (p n) := by
    refine (log_le_log (hx'.trans_le hxy) (show p m ≤ 4 * p n by linarith)).trans ?_
    rw [log_mul (by norm_num) hx'.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ log (p n) by linarith) hl 2
  have hsq' := pow_le_pow_left₀ (log_nonneg (show 1 ≤ p (n+1) from
    hx.trans (hmono (by omega)))) hl' 2
  have hsq'' := pow_le_pow_left₀ (show 0 ≤ log (p m) by linarith) hbnd 2
  have hdist : p m - p n ≤ 32*C*(log (p n))^2 := by
    linarith [mul_le_mul_of_nonneg_left hsq hC.le,
      mul_le_mul_of_nonneg_left hsq' hC.le, mul_le_mul_of_nonneg_left hsq'' hC.le]
  refine (count_le D ha hb hx'.le hxy (hlx.trans hl)).trans ?_
  have hG : 0 ≤ (1/(1-a⁻¹))*(1/(1-b⁻¹)) := by positivity
  have hM : 0 ≤ (1/log a+1)*(1/log b+1) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hdist hG, mul_le_mul_of_nonneg_right hsq'' hM]

end
end OMA.S_mo_283096

open OMA.S_mo_283096 in
theorem OMA.solution : type_of% @OMA.S_mo_283096.main := by
  intro D a b ha hab _
  exact ⟨enumeration D ha (ha.trans hab), transfer D a b, gaps ha (ha.trans hab)⟩
