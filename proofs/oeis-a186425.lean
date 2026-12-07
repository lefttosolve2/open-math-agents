import OMAStatements.S_oeis_a186425
import Mathlib

namespace GranvikTriangle
open Finset Filter
open scoped Topology

def shift (f : ℕ → ℕ) (n i : ℕ) : ℕ := if i ≤ n then f (n - i) else 0
lemma shift_succ (f : ℕ → ℕ) (n i : ℕ) : shift f (n + 1) (i + 1) = shift f n i := by simp [shift]

def entry : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | k + 1 => fun n => ∑ j ∈ range (k + 1), shift (entry k) n (j + 2)

lemma entry_supp : ∀ k n, n < 2 * k → entry k n = 0
  | 0, _, h => by omega
  | k + 1, n, h => by rw [entry]; exact sum_eq_zero fun j _ => by unfold shift; split; exact entry_supp k _ (by omega); rfl

def a (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), entry k n
def error (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), shift (entry k) n (k + 3)

lemma sum_entry (n L : ℕ) (hL : n + 1 ≤ L) : a n = ∑ k ∈ range L, entry k n :=
  sum_subset (range_mono hL) fun k _ hk => entry_supp k n (by have := Nat.le_of_not_lt fun h => hk (mem_range.2 h); omega)

lemma recurrence (n : ℕ) : a (n + 2) + error (n + 2) = a (n + 1) + a n := by
  let L := n + 3
  have hst (m : ℕ) (hm : m + 1 ≤ L + 1) : a m = (∑ k ∈ range L, entry (k + 1) m) + 1 := by rw [sum_entry m (L + 1) hm, sum_range_succ']; rfl
  have hs : (∑ k ∈ range L, entry (k + 1) (n + 2)) + error (n + 2) = (∑ k ∈ range L, entry (k + 1) (n + 1)) + ∑ k ∈ range L, entry k n := by
    have hterm (k : ℕ) : entry (k + 1) (n + 2) + shift (entry k) (n + 2) (k + 3) = entry (k + 1) (n + 1) + entry k n := by
      rw [shift_succ, show entry k n = shift (entry k) (n + 2) 2 by simp [shift]]
      simp only [entry.eq_2]; rw [sum_range_succ', sum_range_succ]
      simp only [show ∀ j : ℕ, j + 1 + 2 = j + 2 + 1 by omega, shift_succ]; omega
    simpa only [sum_add_distrib, error] using sum_congr (s₁ := range L) rfl fun k _ => hterm k
  rw [hst (n + 2) (by dsimp [L]; omega), hst (n + 1) (by dsimp [L]; omega), sum_entry n L (by dsimp [L]; omega)]; omega

lemma entry_bound (k n : ℕ) : (entry k n : ℝ) ≤ (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ k := by
  induction k generalizing n with
  | zero => simp only [entry, Nat.cast_one, pow_zero, mul_one]; exact one_le_pow₀ (by norm_num)
  | succ k ih =>
    rw [entry, Nat.cast_sum]
    have hsum : (∑ j ∈ range (k + 1), (2 / 3 : ℝ) ^ j) ≤ 3 := by
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (k + 1); norm_num [div_eq_mul_inv]; linarith
    calc _ ≤ ∑ j ∈ range (k + 1), (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ (j + 2) := sum_le_sum fun j _ => by
            unfold shift; split
            · rename_i hj; refine (ih (n - (j + 2))).trans (le_of_eq ?_)
              rw [show (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ (n - (j + 2)) * (3 / 2 : ℝ) ^ (j + 2) by rw [← pow_add, Nat.sub_add_cancel hj]]
              have h1 : (3 / 2 : ℝ) ^ (j + 2) * (2 / 3 : ℝ) ^ (j + 2) = 1 := by rw [← mul_pow]; norm_num
              linear_combination -(3 / 2 : ℝ) ^ (n - (j + 2)) * (4 / 3 : ℝ) ^ k * h1
            · push_cast; positivity
      _ = ((3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ 2) * ∑ j ∈ range (k + 1), (2 / 3 : ℝ) ^ j := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_add (2 / 3 : ℝ)]; ring
      _ ≤ ((3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ k * (2 / 3 : ℝ) ^ 2) * 3 := by gcongr
      _ = _ := by rw [pow_succ]; norm_num; ring

lemma error_bound (n : ℕ) : (error n : ℝ) ≤ (8 / 3 : ℝ) * (3 / 2 : ℝ) ^ n := by
  rw [error, Nat.cast_sum]
  have hsum : (∑ k ∈ range (n + 1), (8 / 9 : ℝ) ^ k) ≤ 9 := by
    rw [geom_sum_eq (by norm_num : (8 / 9 : ℝ) ≠ 1)]
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) (n + 1); norm_num [div_eq_mul_inv]; linarith
  calc _ ≤ ∑ k ∈ range (n + 1), (3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ 3 * (8 / 9 : ℝ) ^ k := sum_le_sum fun k _ => by
          unfold shift; split
          · rename_i hk; refine (entry_bound k (n - (k + 3))).trans (le_of_eq ?_)
            rw [show (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ (n - (k + 3)) * (3 / 2 : ℝ) ^ (k + 3) by rw [← pow_add, Nat.sub_add_cancel hk],
              mul_assoc, show (2 / 3 : ℝ) ^ 3 * (8 / 9 : ℝ) ^ k = (2 / 3 : ℝ) ^ (k + 3) * (4 / 3 : ℝ) ^ k by rw [pow_add, show (8 / 9 : ℝ) = (2 / 3) * (4 / 3) by norm_num, mul_pow]; ring]
            have h1 : (3 / 2 : ℝ) ^ (k + 3) * (2 / 3 : ℝ) ^ (k + 3) = 1 := by rw [← mul_pow]; norm_num
            linear_combination -(3 / 2 : ℝ) ^ (n - (k + 3)) * (4 / 3 : ℝ) ^ k * h1
          · push_cast; positivity
    _ = ((3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ 3) * ∑ k ∈ range (n + 1), (8 / 9 : ℝ) ^ k := (mul_sum ..).symm
    _ ≤ ((3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ 3) * 9 := by gcongr
    _ = _ := by norm_num; ring

lemma antidiag {T : ℕ → ℕ → ℕ} (h1 : ∀ n, 0 < n → T n 1 = 1) (ho : ∀ n k, n < k → T n k = 0)
    (hs : ∀ n k, 1 < k → k ≤ n → T n k = ∑ j ∈ range (k - 1), T (n - (j + 1)) (k - 1)) (n : ℕ) :
    (∑ k ∈ range (n + 1), T (n + 1 - k) (k + 1)) = a n := by
  have he : ∀ k m, k ≤ m → T (m + 1 - k) (k + 1) = entry k m := fun k => by
    induction k with
    | zero => intro m _; exact h1 (m + 1) (by omega)
    | succ k ih =>
      intro m hkm
      if h : m < 2 * (k + 1) then rw [ho _ _ (by omega), entry_supp _ _ h]
      else
        rw [hs _ _ (by omega) (by omega), entry, show k + 1 + 1 - 1 = k + 1 by omega]
        exact sum_congr rfl fun j hj => by
          have := mem_range.1 hj; rw [shift, if_pos (by omega), ← ih (m - (j + 2)) (by omega)]; congr 1; omega
  exact sum_congr rfl fun k hk => he k n (by have := mem_range.1 hk; omega)

noncomputable section

def r : ℝ := (Real.sqrt 5 - 1) / 2
def b (n : ℕ) : ℝ := r ^ n * (a n : ℝ)
def pert (n : ℕ) : ℝ := r ^ n * (error n : ℝ)
def rate : ℝ := 1857 / 2000
def state (n : ℕ) : ℝ := b (n + 1) + r ^ 2 * b n
def prodR : ℕ → ℝ | 0 => 1 | k + 1 => prodR k * (1 - r ^ (k + 1))

lemma r_bounds : (617 / 1000 : ℝ) ≤ r ∧ r ≤ 619 / 1000 := by
  have h0 := Real.sqrt_nonneg (5 : ℝ); have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold r; constructor <;> nlinarith

lemma r_pos : 0 < r := by linarith [r_bounds.1]
lemma r_lt1 : r < 1 := by linarith [r_bounds.2]
lemma r_eq : r + r ^ 2 = 1 := by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma pert_bound (n : ℕ) : 0 ≤ pert n ∧ pert n ≤ (8 / 3 : ℝ) * rate ^ n := by
  unfold pert
  refine ⟨mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left (error_bound n) (pow_nonneg r_pos.le _)).trans ?_⟩
  rw [← mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg r_pos.le (by norm_num)) (by unfold rate; linarith [r_bounds.2]) _) (by norm_num)

lemma norm_rec (n : ℕ) : b (n + 2) + pert (n + 2) = r * b (n + 1) + r ^ 2 * b n := by
  have h : (a (n + 2) : ℝ) + (error (n + 2) : ℝ) = (a (n + 1) : ℝ) + a n := by exact_mod_cast recurrence n
  unfold b pert; rw [← mul_add, h, pow_succ r (n + 1), pow_succ r n]; ring

lemma diff_bound (n : ℕ) : |b (n + 1) - b n| ≤ 16 * rate ^ n := by
  have hr2 : r ^ 2 ≤ 1 / 2 := by have := pow_le_pow_left₀ r_pos.le r_bounds.2 2; linarith
  induction n with
  | zero =>
    have ha0 : a 0 = 1 := by decide +kernel
    have ha1 : a 1 = 1 := by decide +kernel
    simp only [b, ha0, ha1, Nat.cast_one, mul_one, pow_zero, Nat.zero_add, pow_one]; rw [abs_le]; constructor <;> linarith [r_bounds.1, r_bounds.2]
  | succ n ih =>
    have h : b (n + 2) - b (n + 1) = -(r ^ 2 * (b (n + 1) - b n) + pert (n + 2)) := by linear_combination norm_rec n + b (n + 1) * r_eq
    change |b (n + 2) - b (n + 1)| ≤ _; rw [h, abs_neg]
    calc _ ≤ |r ^ 2 * (b (n + 1) - b n)| + |pert (n + 2)| := abs_add_le _ _
      _ ≤ r ^ 2 * (16 * rate ^ n) + (8 / 3) * rate ^ (n + 2) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (pert_bound _).1]
          exact add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg r)) (pert_bound _).2
      _ = (16 * r ^ 2 + (8 / 3) * rate ^ 2) * rate ^ n := by rw [pow_add rate n 2]; ring
      _ ≤ 16 * rate ^ (n + 1) := by
          rw [pow_succ]; have hc : 16 * r ^ 2 + (8 / 3) * rate ^ 2 ≤ 16 * rate := by norm_num [rate]; linarith
          calc _ ≤ (16 * rate) * rate ^ n := mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num [rate] : 0 ≤ rate) n)
            _ = _ := by ring

lemma wshift_le (f : ℕ → ℕ) (L i : ℕ) : (∑ n ∈ range L, r ^ n * (shift f n i : ℝ)) ≤ r ^ i * ∑ n ∈ range L, r ^ n * (f n : ℝ) := by
  have heq : ∀ j M, (∑ n ∈ range M, r ^ n * (shift f n j : ℝ)) = r ^ j * ∑ n ∈ range (M - j), r ^ n * (f n : ℝ) := fun j => by
    induction j with
    | zero => intro M; simp [shift]
    | succ j ih =>
      intro M; cases M with
      | zero => simp
      | succ M =>
        rw [sum_range_succ', show shift f 0 (j + 1) = 0 by simp [shift]]
        simp only [Nat.cast_zero, mul_zero, add_zero, shift_succ, Nat.succ_sub_succ_eq_sub]
        calc _ = (∑ n ∈ range M, r ^ n * (shift f n j : ℝ)) * r := by rw [sum_mul]; exact sum_congr rfl fun n _ => by rw [pow_succ]; ring
          _ = _ := by rw [ih M, pow_succ]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) fun _ _ _ => mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _)) (pow_nonneg r_pos.le _)

lemma ratio : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  have hpnn : ∀ k, 0 ≤ prodR k := fun k => by
    induction k with | zero => simp [prodR] | succ k ih => exact mul_nonneg ih (sub_nonneg.2 (pow_le_one₀ r_pos.le r_lt1.le))
  have hpanti : Antitone prodR := antitone_nat_of_succ_le fun k => mul_le_of_le_one_right (hpnn k) (by linarith [pow_nonneg r_pos.le (k + 1)])
  have hgeom : ∀ k, (∑ j ∈ range k, r ^ (j + 2)) = 1 - r ^ k := fun k => by
    induction k with | zero => simp | succ k ih => rw [sum_range_succ, ih, pow_succ r k, pow_add r k 2]; linear_combination r ^ k * r_eq
  have hentry : ∀ k L, (∑ n ∈ range L, r ^ n * (entry k n : ℝ)) ≤ prodR k / (1 - r) := fun k => by
    induction k with
    | zero =>
      intro L; simp only [entry, Nat.cast_one, mul_one, prodR]; rw [geom_sum_eq r_lt1.ne]
      rw [show (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) by field_simp [sub_ne_zero.2 r_lt1.ne, (sub_pos.2 r_lt1).ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg r_pos.le L]) (by linarith [r_lt1])
    | succ k ih =>
      intro L
      calc _ = ∑ j ∈ range (k + 1), ∑ n ∈ range L, r ^ n * (shift (entry k) n (j + 2) : ℝ) := by simp only [entry.eq_2, Nat.cast_sum, mul_sum]; exact sum_comm
        _ ≤ ∑ j ∈ range (k + 1), r ^ (j + 2) * (prodR k / (1 - r)) := sum_le_sum fun _ _ => (wshift_le _ _ _).trans (mul_le_mul_of_nonneg_left (ih L) (pow_nonneg r_pos.le _))
        _ = _ := by rw [← sum_mul, hgeom, prodR]; ring
  have hspert (L : ℕ) : (∑ n ∈ range L, pert n) ≤ 1 - prodR L := by
    have hpad (n : ℕ) (hn : n ∈ range L) : error n = ∑ k ∈ range L, shift (entry k) n (k + 3) :=
      sum_subset (range_mono (mem_range.1 hn)) fun k _ hk => by have := Nat.le_of_not_lt fun h => hk (mem_range.2 h); simp [shift, show ¬ k + 3 ≤ n by omega]
    calc _ = ∑ k ∈ range L, ∑ n ∈ range L, r ^ n * (shift (entry k) n (k + 3) : ℝ) := by rw [sum_comm]; exact sum_congr rfl fun n hn => by rw [pert, hpad n hn, Nat.cast_sum, mul_sum]
      _ ≤ ∑ k ∈ range L, r ^ (k + 1) * prodR k := sum_le_sum fun k _ => by
          have hpow : r ^ (k + 3) = r ^ (k + 1) * (1 - r) := by rw [pow_add r (k + 1) 2, show r ^ 2 = 1 - r by linarith [r_eq]]
          exact ((wshift_le _ _ _).trans (mul_le_mul_of_nonneg_left (hentry k L) (pow_nonneg r_pos.le _))).trans_eq (by rw [hpow]; field_simp [(sub_pos.2 r_lt1).ne'])
      _ = 1 - prodR L := by clear hpad; induction L with | zero => simp [prodR] | succ L ih => rw [sum_range_succ, ih, prodR]; ring
  have hsp : ∀ n, state n + ∑ m ∈ range (n + 2), pert m = 1 := fun n => by
    induction n with
    | zero =>
      have ha0 : a 0 = 1 := by decide +kernel
      have ha1 : a 1 = 1 := by decide +kernel
      have he0 : error 0 = 0 := by decide +kernel
      have he1 : error 1 = 0 := by decide +kernel
      change state 0 + (∑ m ∈ range 2, pert m) = 1
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, state, b, pert, ha0, ha1, he0, he1, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_zero, mul_one, add_zero]
      exact r_eq
    | succ n ih => rw [sum_range_succ]; unfold state at ih ⊢; linear_combination norm_rec n + b (n + 1) * r_eq + ih
  have hpl (k : ℕ) : (1 / 32 : ℝ) ≤ prodR k := by
    have hr : r ≤ 2 / 3 := by linarith [r_bounds.2]
    have hr2 : r ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ r_pos.le hr 2
    have hr3 : r ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ r_pos.le hr 3
    have hp3 : (1 / 12 : ℝ) ≤ prodR 3 := by
      change (1 / 12 : ℝ) ≤ 1 * (1 - r ^ 1) * (1 - r ^ 2) * (1 - r ^ 3)
      have h1 : (1 / 3 : ℝ) ≤ 1 - r ^ 1 := by rw [pow_one]; linarith
      have h2 : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by linarith
      have h3 : (1 / 2 : ℝ) ≤ 1 - r ^ 3 := by linarith
      calc (1 / 12 : ℝ) = 1 * (1 / 3) * (1 / 2) * (1 / 2) := by norm_num
        _ ≤ _ := by gcongr
    if hk : k ≤ 3 then exact (by norm_num : (1 / 32 : ℝ) ≤ 1 / 12).trans (hp3.trans (hpanti hk)) else
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    let R n := r ^ (n + 1) / (1 - r)
    have hR n : R (n + 1) + r ^ (n + 1) = R n := by dsimp [R]; rw [pow_succ r (n + 1)]; field_simp [(sub_pos.2 r_lt1).ne']; ring
    have hR3 : R 3 = r ^ 2 := by change r ^ 4 / (1 - r) = r ^ 2; rw [← show r ^ 2 = 1 - r by linarith [r_eq], show (4 : ℕ) = 2 + 2 by decide, pow_add]; exact mul_div_cancel_right₀ _ (pow_ne_zero _ r_pos.ne')
    have htail : ∀ j, prodR 3 * (1 - R 3) ≤ prodR (3 + j) - prodR 3 * R (3 + j) := fun j => by
      induction j with
      | zero => simp only [Nat.add_zero]; ring_nf; rfl
      | succ j ih =>
        exact ih.trans (by
          have hx := mul_le_mul_of_nonneg_right (hpanti (show 3 ≤ 3 + j by omega)) (pow_nonneg r_pos.le (3 + j + 1))
          change _ ≤ prodR ((3 + j) + 1) - prodR 3 * R ((3 + j) + 1)
          rw [show prodR ((3 + j) + 1) = prodR (3 + j) * (1 - r ^ (3 + j + 1)) from rfl]
          linear_combination hx + prodR 3 * hR (3 + j))
    have hpos : 0 ≤ R (3 + m) := div_nonneg (pow_nonneg r_pos.le _) (by linarith [r_lt1])
    have hmul := mul_le_mul hp3 (show (1 / 2 : ℝ) ≤ 1 - R 3 by rw [hR3]; linarith) (by norm_num) (hpnn 3)
    linarith [htail m, mul_nonneg (hpnn 3) hpos]
  have ht : Tendsto (fun n : ℕ => (16 : ℝ) * rate ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate] : 0 ≤ rate) (by norm_num [rate] : rate < 1)).const_mul (16 : ℝ)
  have hb_low : ∀ᶠ n : ℕ in atTop, (1 / 128 : ℝ) ≤ b n := by
    filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 64)] with n hd
    have hs : (1 / 32 : ℝ) ≤ state n := by linarith [hsp n, hspert (n + 2), hpl (n + 2)]
    have hd' := (abs_le.1 (diff_bound n)).2.trans hd.le
    have hm : r ^ 2 * b n ≤ b n := mul_le_of_le_one_left (mul_nonneg (pow_nonneg r_pos.le _) (Nat.cast_nonneg _)) (pow_le_one₀ r_pos.le r_lt1.le (n := 2))
    unfold state at hs; linarith
  have hrb : Tendsto (fun n : ℕ => b (n + 1) / b n) atTop (𝓝 1) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [hb_low, ht.eventually_lt_const (show 0 < ε / 128 by positivity)] with n hb hd
    have hb0 : 0 < b n := by linarith
    rw [Real.dist_eq, show b (n + 1) / b n - 1 = (b (n + 1) - b n) / b n by field_simp [hb0.ne'], abs_div, abs_of_pos hb0, div_lt_iff₀ hb0]
    exact (diff_bound n).trans_lt (hd.trans_le (by nlinarith))
  have hinv : r⁻¹ = (1 + Real.sqrt 5) / 2 := inv_eq_of_mul_eq_one_right (by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
  rw [← hinv]; convert (by simpa using hrb.const_mul r⁻¹) using 1
  ext n; change (a (n + 1) : ℝ) / a n = r⁻¹ * (r ^ (n + 1) * (a (n + 1) : ℝ) / (r ^ n * (a n : ℝ)))
  by_cases hz : (a n : ℝ) = 0
  · simp [hz]
  · rw [pow_succ]; field_simp [r_pos.ne', hz]

end
end GranvikTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a186425.main := fun _ h1 ho hs => by
  dsimp only; simp only [GranvikTriangle.antidiag h1 ho hs]; exact GranvikTriangle.ratio
