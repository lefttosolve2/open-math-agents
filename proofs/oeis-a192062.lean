import OMAStatements.S_oeis_a192062

namespace OMA.S_oeis_a192062

open Polynomial

lemma closed (j : ℕ) (t u : ℝ) (h : t*u=1) (hj : (t-u)^2=(j:ℝ)) (n : ℕ) :
    if n % 2 = 0 then
      (t-u)*(t+u)*(T n j : ℝ) = t^n-u^n ∧ (A n j : ℝ) = t^n+u^n
    else
      (t+u)*(T n j : ℝ) = t^n+u^n ∧ (t-u)*(A n j : ℝ) = t^n-u^n := by
  have ht : t ^ 2 = (t-u)*t+1 := by linear_combination h
  have hu : u ^ 2 = -(t-u)*u+1 := by linear_combination h
  have hd (m : ℕ) : t^(m+2)-u^(m+2) = t^m-u^m+(t-u)*(t^(m+1)+u^(m+1)) := by
    rw [pow_add t m 2, pow_add u m 2, ht, hu, pow_succ t m, pow_succ u m]; ring
  have hs (m : ℕ) : t^(m+2)+u^(m+2) = t^m+u^m+(t-u)*(t^(m+1)-u^(m+1)) := by
    rw [pow_add t m 2, pow_add u m 2, ht, hu, pow_succ t m, pow_succ u m]; ring
  induction n using Nat.twoStepInduction with
  | zero => norm_num [T, A]
  | one => norm_num [T, A]
  | more n ih ih' =>
    have h₀ : (n + 2) % 2 = n % 2 := by omega
    by_cases he : n % 2 = 0
    · have ho : (n+1) % 2 ≠ 0 := by omega
      simp only [he, ho, if_true, if_false] at ih ih'
      simp only [h₀, he, if_true, T, A, one_mul, Nat.cast_add, Nat.cast_mul]
      rw [hd, hs, ← ih.1, ← ih.2, ← ih'.1, ← ih'.2, ← hj]
      constructor <;> ring
    · have ho : (n+1) % 2 = 0 := by omega
      simp only [he, ho, if_true, if_false] at ih ih'
      simp only [h₀, he, if_false, T, A, one_mul, Nat.cast_add, Nat.cast_mul]
      rw [hd, hs, ← ih.1, ← ih.2, ← ih'.1, ← ih'.2, ← hj]
      constructor <;> ring

lemma doubleT (j : ℕ) (t u : ℝ) (h : t*u=1) (hj : (t-u)^2=(j:ℝ))
    (h₁ : u < t) (h₂ : 0 < t+u) (n : ℕ) :
    (T (2*n) j : ℝ) = (T n j : ℝ) * (A n j : ℝ) := by
  have hz : (2*n) % 2 = 0 := by omega
  have he := closed j t u h hj (2*n)
  rw [if_pos hz] at he
  have hn := closed j t u h hj n
  have hfac : t^(2*n)-u^(2*n) = (t^n-u^n)*(t^n+u^n) := by
    rw [mul_comm 2 n, pow_mul, pow_mul]; ring
  apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr h₁).ne' h₂.ne')
  rw [he.1, hfac]
  by_cases hp : n % 2 = 0
  · rw [if_pos hp] at hn
    rw [← hn.1, ← hn.2]; ring
  · rw [if_neg hp] at hn
    rw [← hn.1, ← hn.2]; ring

lemma tripleA (j : ℕ) (t u : ℝ) (h : t*u=1) (hj : (t-u)^2=(j:ℝ))
    (h₁ : u < t) (n : ℕ) :
    (A (3*n) j : ℝ) = (A n j : ℝ) *
      ((t^n)^2+(u^n)^2+(if n%2=0 then -1 else 1)) := by
  have hz : (3*n) % 2 = n % 2 := by omega
  have he := closed j t u h hj (3*n)
  rw [hz] at he
  have hn := closed j t u h hj n
  have hpu : t^n*u^n = 1 := by rw [← mul_pow, h, one_pow]
  by_cases hp : n % 2 = 0
  · rw [if_pos hp] at he hn ⊢
    rw [he.2, hn.2, mul_comm 3 n, pow_mul, pow_mul]
    linear_combination -(t^n+u^n)*hpu
  · rw [if_neg hp] at he hn ⊢
    apply mul_left_cancel₀ (sub_pos.mpr h₁).ne'
    rw [he.2, ← mul_assoc, hn.2, mul_comm 3 n, pow_mul, pow_mul]
    linear_combination (t^n-u^n)*hpu

lemma root_int (j : ℕ) (t u : ℝ) (h : t*u=1) (hj : (t-u)^2=(j:ℝ)) : IsIntegral ℤ t := by
  refine ⟨X^4 - (C ((j : ℤ)+2)*X^2 - 1), ?_, ?_⟩
  · apply monic_X_pow_sub
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      rw [degree_X_pow]
      exact lt_of_le_of_lt (add_le_add degree_C_le (le_refl (2 : WithBot ℕ))) (by norm_num)
    · simp
  · simp [eval₂_mul, eval₂_add]
    linear_combination t^2*hj + (2*t^2-t*u-1)*h

lemma params (j : ℕ) (hj : 0 < j) :
    ∃ t u : ℝ, 0 < u ∧ u < t ∧ t*u=1 ∧ (t-u)^2=(j:ℝ) := by
  let a := Real.sqrt ((j : ℝ)+4)
  let b := Real.sqrt (j : ℝ)
  have ha : a^2=(j:ℝ)+4 := Real.sq_sqrt (by positivity)
  have hb : b^2=(j:ℝ) := Real.sq_sqrt (by positivity)
  have hab : b < a := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hb' : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast hj)
  refine ⟨(a+b)/2, (a-b)/2, by linarith, by linarith, ?_, ?_⟩
  · linear_combination (ha-hb)/4
  · linear_combination hb

lemma prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_at (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

def idx (P : ℕ → ℕ) (i : ℕ) : ℕ := ∏ l ∈ Finset.range (i+1), P (l+1)

lemma idx_zero : idx (Nat.nth Nat.Prime) 0 = 3 := by simp [idx]

lemma idx_succ (i : ℕ) : idx (Nat.nth Nat.Prime) (i+1) =
    idx (Nat.nth Nat.Prime) i * Nat.nth Nat.Prime (i+2) := by
  simp [idx, Finset.prod_range_succ]

lemma idx_gt (i : ℕ) : 2 < idx (Nat.nth Nat.Prime) i := by
  induction i with
  | zero => rw [idx_zero]; decide
  | succ i ih =>
    rw [idx_succ]
    exact ih.trans_le (Nat.le_mul_of_pos_right _ (prime_at (i+2)).pos)

lemma idx_not_dvd (i m : ℕ) (hm : i+1 < m) : ¬ Nat.nth Nat.Prime m ∣ idx (Nat.nth Nat.Prime) i := by
  have hnd (l : ℕ) (hl : l < m) : ¬ Nat.nth Nat.Prime m ∣ Nat.nth Nat.Prime l :=
    fun hd => (prime_mono hl).ne ((Nat.prime_dvd_prime_iff_eq (prime_at _) (prime_at _)).mp hd).symm
  induction i with
  | zero => simpa [idx] using hnd 1 hm
  | succ i ih =>
    rw [idx_succ]
    exact (prime_at m).not_dvd_mul (ih (by omega)) (hnd (i+2) hm)

def arg (t : ℝ) (n : ℕ) : ℝ := if n%2=0 then -(t^(2*n)) else t^(2*n)

lemma arg_mul (t : ℝ) (n p : ℕ) (h : Odd p) : arg t (p*n) = arg t n ^ p := by
  have he : (p*n)%2=n%2 := by
    rw [Nat.mul_mod, Nat.odd_iff.mp h]; simp
  have hpow : t^(2*(p*n)) = (t^(2*n))^p := by rw [← pow_mul]; congr 1; ring
  simp only [arg, he, hpow]
  split
  · exact (h.neg_pow _).symm
  · rfl

lemma int_eval {x : ℝ} (h : IsIntegral ℤ x) (f : ℤ[X]) : IsIntegral ℤ (aeval x f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := a)).mul (h.pow n)

lemma build_cv (t u : ℝ) (h : t*u=1) (hu : 0 < u)
    (hti : IsIntegral ℤ t) (hui : IsIntegral ℤ u) :
    ∃ F : ℕ → ℕ → ℝ,
      (∀ n, F 0 n = (t^n)^2+(u^n)^2+(if n%2=0 then -1 else 1)) ∧
      (∀ i n, F i (Nat.nth Nat.Prime (i+2)*n) = F i n * F (i+1) n) ∧
      (∀ i n, IsIntegral ℤ (F i n)) ∧ (∀ i n, F i n ≠ 0) := by
  let d := idx (Nat.nth Nat.Prime)
  let F : ℕ → ℕ → ℝ := fun i n => u^(n*(d i).totient) * eval (arg t n) (cyclotomic (d i) ℝ)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro n
    have hc : cyclotomic 3 ℝ = X ^ 2 + X + 1 := by
      rw [cyclotomic_prime ℝ 3]
      norm_num [Finset.sum_range_succ]
      ring
    have htu : t^n*u^n=1 := by rw [← mul_pow, h, one_pow]
    have htus : (t^n)^2*(u^n)^2=1 := by rw [← mul_pow, htu, one_pow]
    simp only [F, d, idx_zero, hc, Nat.totient_prime Nat.prime_three, show 3-1=2 by decide,
      pow_mul u n 2, eval_add, eval_X, eval_one, eval_pow, arg, mul_comm 2 n, pow_mul t n 2]
    split
    · linear_combination ((t^n)^2-1)*htus
    · linear_combination ((t^n)^2+1)*htus
  · intro i n
    let p := Nat.nth Nat.Prime (i+2)
    have hp : Nat.Prime p := prime_at _
    have hpodd : Odd p := by
      have hlt : 2 < p := by simpa [p] using prime_mono (show 0 < i+2 by omega)
      exact Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hlt.ne')
    have hnd : ¬ p ∣ d i := idx_not_dvd i (i+2) (by omega)
    have hds : d (i+1) = d i * p := idx_succ i
    have ht : (d i).totient + (d (i+1)).totient = p * (d i).totient := by
      rw [hds, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hnd).symm), Nat.totient_prime hp,
        mul_comm p, ← mul_one_add]
      have he : 1+(p-1)=p := by have := hp.pos; omega
      rw [he]
    have hpow : (p*n)*(d i).totient = n*(d i).totient+n*(d (i+1)).totient := by
      rw [← Nat.mul_add, ht]; ring
    have hev : eval ((arg t n)^p) (cyclotomic (d i) ℝ) =
        eval (arg t n) (cyclotomic (d i) ℝ) * eval (arg t n) (cyclotomic (d (i+1)) ℝ) := by
      rw [← expand_eval, cyclotomic_expand_eq_cyclotomic_mul hp hnd, eval_mul, hds, mul_comm]
    change F i (p*n) = _
    dsimp only [F]
    rw [hpow, pow_add, arg_mul _ _ _ hpodd, hev]
    ring
  · intro i n
    have hx : IsIntegral ℤ (arg t n) := by
      unfold arg
      split
      · exact (hti.pow _).neg
      · exact hti.pow _
    apply (hui.pow _).mul
    rw [← map_cyclotomic_int, eval_map]
    exact int_eval hx _
  · intro i n
    exact mul_ne_zero (pow_ne_zero _ hu.ne') (cyclotomic_pos (idx_gt i) _).ne'

lemma integer_of_div (a b : ℤ) (x : ℝ) (hb : (b:ℝ) ≠ 0)
    (he : (a:ℝ) = (b:ℝ)*x) (hx : IsIntegral ℤ x) : ∃ z : ℤ, (z:ℝ) = x := by
  let q : ℚ := (a:ℚ)/(b:ℚ)
  have hq : (q : ℝ) = x := by
    dsimp [q]
    push_cast
    exact (div_eq_iff hb).mpr (by rw [he, mul_comm])
  have hr : IsIntegral ℤ ((algebraMap ℚ ℝ) q) := by
    change IsIntegral ℤ (q : ℝ)
    rwa [hq]
  have hrat : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)
    (algebraMap ℚ ℝ).injective).mp hr
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hrat
  refine ⟨z, ?_⟩
  rw [← hq, ← hz]; simp

def Col (j : ℕ) : Prop := ∃ Y : ℕ → ℕ → ℤ,
    (∀ n, Y 0 n = (T n j : ℤ)) ∧ (∀ n, Y 1 n = (A n j : ℤ)) ∧
    (∀ k n, 0 < n → Y k (Nat.nth Nat.Prime k*n) = Y k n * Y (k+1) n)

lemma lift_col (j : ℕ) (W : ℕ → ℕ → ℝ) (w0 : ∀ n, W 0 n = (T n j : ℝ))
    (w1 : ∀ n, W 1 n = (A n j : ℝ))
    (wstep : ∀ k n, 0 < n → W k (Nat.nth Nat.Prime k*n) = W k n * W (k+1) n)
    (wint : ∀ k n, IsIntegral ℤ (W (k+2) n))
    (wne : ∀ k n, 0 < n → W (k+1) n ≠ 0) : Col j := by
  classical
  have hrep (k n : ℕ) (hn : 0 < n) : ∃ z : ℤ, (z:ℝ) = W (k+1) n := by
    induction k generalizing n with
    | zero => exact ⟨A n j, by rw [w1]; simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih _ (Nat.mul_pos (prime_at _).pos hn)
      obtain ⟨b, hb⟩ := ih n hn
      exact integer_of_div a b _ (hb.symm ▸ wne k n hn)
        (by rw [ha, hb]; exact wstep _ _ hn) (wint k n)
  let Y : ℕ → ℕ → ℤ := fun k n => match k with
    | 0 => T n j
    | 1 => A n j
    | k+2 => if hn : 0 < n then Classical.choose (hrep (k+1) n hn) else 0
  have hy (k n : ℕ) (hn : 0 < n) : (Y k n : ℝ) = W k n := by
    rcases k with _ | _ | k
    · simp [Y, w0]
    · simp [Y, w1]
    · simpa [Y, hn] using Classical.choose_spec (hrep (k+1) n hn)
  refine ⟨Y, fun _ => rfl, fun _ => rfl, ?_⟩
  intro k n hn
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, hy _ _ (Nat.mul_pos (prime_at _).pos hn), hy _ _ hn, hy _ _ hn]
  exact wstep k n hn

lemma pos_column (j : ℕ) (hj : 0 < j) : Col j := by
  obtain ⟨t, u, hu, hut, htu, hd⟩ := params j hj
  have ht : 0 < t := hu.trans hut
  have huti : IsIntegral ℤ u := root_int j u t (by rwa [mul_comm]) (by linear_combination hd)
  obtain ⟨F, hF, hs, hi, hne⟩ := build_cv t u htu hu (root_int j t u htu hd) huti
  let W : ℕ → ℕ → ℝ := fun k n => match k with
    | 0 => T n j
    | 1 => A n j
    | k+2 => F k n
  refine lift_col j W (fun _ => rfl) (fun _ => rfl) ?_ hi ?_
  · intro k n hn
    rcases k with _ | _ | k
    · simpa only [W, Nat.nth_prime_zero_eq_two] using doubleT j t u htu hd hut (by positivity) n
    · change (A (Nat.nth Nat.Prime 1*n) j : ℝ) = (A n j : ℝ) * F 0 n
      rw [Nat.nth_prime_one_eq_three, hF]
      exact tripleA j t u htu hd hut n
    · exact hs k n
  · intro k n hn
    cases k with
    | zero =>
      change (A n j : ℝ) ≠ 0
      have hc := closed j t u htu hd n
      by_cases he : n % 2 = 0
      · rw [if_pos he] at hc
        rw [hc.2]
        positivity
      · rw [if_neg he] at hc
        intro hz
        have hlt : u^n < t^n := pow_lt_pow_left₀ hut hu.le hn.ne'
        exact (sub_pos.mpr hlt).ne' (by simpa only [hz, mul_zero] using hc.2.symm)
    | succ k => exact hne k n

lemma zero_vals (n : ℕ) :
    (if n % 2 = 0 then T n 0 = n / 2 ∧ A n 0 = 2 else T n 0 = 1 ∧ A n 0 = n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T, A]
  | one => simp [T, A]
  | more n ih ih' =>
    have h₀ : (n + 2) % 2 = n % 2 := by omega
    by_cases h : n % 2 = 0
    · have h' : (n+1) % 2 ≠ 0 := by omega
      simp only [h, h', if_true, if_false] at ih ih'
      simp [T, A, h, h₀, ih.1, ih.2, ih'.1]
    · have h' : (n+1) % 2 = 0 := by omega
      simp only [h, h', if_true, if_false] at ih ih'
      simp [T, A, h, h₀, ih.1, ih.2, ih'.2]

lemma zero_column : Col 0 := by
  let Y : ℕ → ℕ → ℤ := fun k n => match k with
    | 0 => T n 0
    | 1 => A n 0
    | 2 => if n % 2 = 0 then 1 else 3
    | _ + 3 => 1
  refine ⟨Y, fun _ => rfl, fun _ => rfl, ?_⟩
  intro k n hn
  have h2n : (2*n) % 2 = 0 := by omega
  have h3n : (3*n) % 2 = n % 2 := by omega
  have ht := zero_vals (2*n)
  simp [h2n] at ht
  have ha := zero_vals (3*n)
  have h := zero_vals n
  rcases k with _ | _ | _ | k
  · simp only [Y, Nat.nth_prime_zero_eq_two, ht.1]
    by_cases he : n % 2 = 0
    · simp [he] at h
      rw [h.1, h.2]
      push_cast
      omega
    · simp [he] at h
      simp only [h.1, h.2, Nat.cast_one, one_mul]
  · simp only [Y]
    by_cases he : n % 2 = 0 <;> simp [he, h3n] at h ha ⊢
    · simp [ha.2, h.2]
    · simp [ha.2, h.2]; ring
  · have h5n : (5*n) % 2 = n % 2 := by omega
    simp [Y, h5n]
  · rfl

end OMA.S_oeis_a192062

open OMA.S_oeis_a192062

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := by
  have h (j : ℕ) : Col j := by
    cases j with
    | zero => exact zero_column
    | succ j => exact pos_column (j+1) (by omega)
  simp only [Col] at h
  choose Y h0 h1 hs using h
  exact ⟨fun k n j => Y j k n, fun n j => h0 j n, fun n j => h1 j n, fun k n j => hs j k n⟩