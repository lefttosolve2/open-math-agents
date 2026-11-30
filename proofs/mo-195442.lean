import OMAStatements.S_mo_195442

namespace Hypergeom

open OMA.S_mo_195442
open Finset

theorem average_one {w b N : ℕ} (h : N ≤ w+b) :
    average w b N (fun _ => 1) = 1 := by
  have hd : ((w+b).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  unfold average mass
  simp only [mul_one]
  rw [← Finset.sum_div]
  have hv := Nat.add_choose_eq w b N
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have hv' : (∑ k ∈ range (N+1), (w.choose k : ℝ) * (b.choose (N-k) : ℝ)) =
      ((w+b).choose N : ℝ) := by exact_mod_cast hv.symm
  rw [hv', div_self hd]

theorem average_mono_support {a N x : ℕ} {f g : ℕ → ℝ}
    (hxN : x ≤ N) (h : ∀ k : ℕ, x ≤ k → k ≤ a*x → f k ≤ g k) :
    average (a*x) (N-x) N f ≤ average (a*x) (N-x) N g := by
  apply Finset.sum_le_sum
  intro k hk
  have hkN := Finset.mem_range.mp hk
  by_cases hx : x ≤ k
  · by_cases hw : k ≤ a*x
    · exact mul_le_mul_of_nonneg_left (h k hx hw) (by unfold mass; positivity)
    · simp [mass, Nat.choose_eq_zero_of_lt (lt_of_not_ge hw)]
  · have : N-x < N-k := by omega
    simp [mass, Nat.choose_eq_zero_of_lt this]

theorem average_const {w b N : ℕ} (h : N ≤ w+b) (t : ℝ) :
    average w b N (fun _ => t) = t := by
  unfold average
  calc
    (∑ k ∈ range (N+1), mass w b N k * t) =
        (∑ k ∈ range (N+1), mass w b N k * 1) * t := by
      simp [Finset.sum_mul]
    _ = t := by rw [← average, average_one h, one_mul]

theorem average_sub (w b N : ℕ) (f g : ℕ → ℝ) :
    average w b N (fun k => f k - g k) = average w b N f - average w b N g := by
  simp [average, mul_sub, Finset.sum_sub_distrib]

theorem average_mul_left (w b N : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    average w b N (fun k => t * f k) = t * average w b N f := by
  simp [average, Finset.mul_sum, mul_left_comm t]

theorem mass_shift (w b N k : ℕ) (h : N ≤ w+b) :
    mass w b N k / ((k : ℝ)+1) =
      (((w : ℝ)+b+1) / (((w : ℝ)+1)*((N : ℝ)+1))) * mass (w+1) b (N+1) (k+1) := by
  have hm : w+1+b = w+b+1 := by omega
  have hs : N+1-(k+1) = N-k := by omega
  have h₁ : ((w+b).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have h₂ : ((w+b+1).choose (N+1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show N+1 ≤ w+b+1 by omega)).ne'
  have e₁ := Nat.add_one_mul_choose_eq w k
  have e₂ := Nat.add_one_mul_choose_eq (w+b) N
  have e₁' : ((w : ℝ)+1)*(w.choose k : ℝ) =
      ((w+1).choose (k+1) : ℝ)*((k : ℝ)+1) := by exact_mod_cast e₁
  have e₂' : ((w : ℝ)+b+1)*((w+b).choose N : ℝ) =
      ((w+b+1).choose (N+1) : ℝ)*((N : ℝ)+1) := by exact_mod_cast e₂
  unfold mass
  rw [hm, hs]
  have e₁'' : (w.choose k : ℝ) / ((k : ℝ)+1) =
      ((w+1).choose (k+1) : ℝ) / ((w : ℝ)+1) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    simpa [mul_comm] using e₁'
  have e₂'' : (((w : ℝ)+b+1) / ((N : ℝ)+1)) /
      ((w+b+1).choose (N+1) : ℝ) = 1 / ((w+b).choose N : ℝ) := by
    field_simp
    linear_combination e₂'
  calc
    _ = ((w.choose k : ℝ) / ((k : ℝ)+1)) * (b.choose (N-k) : ℝ) /
          ((w+b).choose N : ℝ) := by ring
    _ = _ := by
      rw [e₁'', div_eq_mul_one_div _ ((w+b).choose N : ℝ), ← e₂'', div_mul_eq_div_div ((w : ℝ)+b+1)]
      ring

theorem average_shift (w b N : ℕ) (h : N ≤ w+b) (hb : b ≤ N) (f : ℕ → ℝ) :
    average w b N (fun k => f (k+1) / ((k : ℝ)+1)) =
      (((w : ℝ)+b+1) / (((w : ℝ)+1)*((N : ℝ)+1))) * average (w+1) b (N+1) f := by
  unfold average
  conv_rhs => rw [Finset.sum_range_succ']
  have hz : mass (w+1) b (N+1) 0 = 0 := by
    simp [mass, Nat.choose_eq_zero_of_lt (show b < N+1 by omega)]
  simp only [hz, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show mass w b N k * (f (k+1) / ((k : ℝ)+1)) =
      (mass w b N k / ((k : ℝ)+1)) * f (k+1) by ring, mass_shift w b N k h, mul_assoc]

theorem moment_one {w b N : ℕ} (h : N ≤ w+b) (hb : b ≤ N) :
    average w b N (fun k => 1 / ((k : ℝ)+1)) =
      (((w : ℝ)+b+1) / (((w : ℝ)+1)*((N : ℝ)+1))) := by
  rw [average_shift w b N h hb (fun _ => 1),
      average_one (show N+1 ≤ w+1+b by omega), mul_one]

theorem moment_two {w b N : ℕ} (h : N ≤ w+b) (hb : b ≤ N) :
    average w b N (fun k => 1 / (((k : ℝ)+1)*((k : ℝ)+2))) =
      (((w : ℝ)+b+1) / (((w : ℝ)+1)*((N : ℝ)+1))) *
      (((w : ℝ)+b+2) / (((w : ℝ)+2)*((N : ℝ)+2))) := by
  have he : (fun k : ℕ => 1 / (((k : ℝ)+1)*((k : ℝ)+2))) =
      (fun k : ℕ => (1 / (((k+1 : ℕ) : ℝ)+1)) / ((k : ℝ)+1)) := by
    funext k
    push_cast
    rw [← div_mul_eq_div_div]
    field_simp
    ring
  rw [he, average_shift w b N h hb (fun k => 1 / ((k : ℝ)+1)),
      moment_one (show N+1 ≤ w+1+b by omega) (show b ≤ N+1 by omega)]
  push_cast
  ring



theorem population {a N x : ℕ} (ha : 1 < a) (hxN : x ≤ N) :
    N ≤ a*x + (N-x) := by
  have hx : x ≤ a*x := by simpa using Nat.mul_le_mul_right x (show 1 ≤ a by omega)
  omega

noncomputable def q (a n c x : ℝ) : ℝ :=
  (1 + (a-1)/(n+c)*x)/(a*x+c)

theorem moment_one_q {a N x : ℕ} (ha : 1 < a) (hxN : x ≤ N) :
    average (a*x) (N-x) N (fun k => 1 / ((k : ℝ)+1)) = q a N 1 x := by
  rw [moment_one (population ha hxN) (Nat.sub_le ..)]
  push_cast [Nat.cast_sub hxN]
  unfold q
  field_simp
  ring

theorem moment_two_q {a N x : ℕ} (ha : 1 < a) (hxN : x ≤ N) :
    average (a*x) (N-x) N (fun k => 1 / (((k : ℝ)+1)*((k : ℝ)+2))) =
      q a N 1 x * q a N 2 x := by
  rw [moment_two (population ha hxN) (Nat.sub_le ..)]
  push_cast [Nat.cast_sub hxN]
  unfold q
  field_simp
  ring

theorem remainder_bound {a N x : ℕ} (ha : 1 < a) (hx : 0 < x) (hxN : x ≤ N) :
    |reciprocalMean a N x - q a N 1 x - q a N 1 x * q a N 2 x| ≤
      2 / (x : ℝ)^3 := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  rw [reciprocalMean, ← moment_two_q ha hxN, ← moment_one_q ha hxN,
      ← average_sub, ← average_sub]
  have he (k : ℕ) (hk : x ≤ k) :
      1 / (k : ℝ) - 1 / ((k : ℝ)+1) - 1 / (((k : ℝ)+1)*((k : ℝ)+2)) =
        2 / ((k : ℝ)*((k : ℝ)+1)*((k : ℝ)+2)) := by
    have hk' : 0 < (k : ℝ) := lt_of_lt_of_le hx' (by exact_mod_cast hk)
    field_simp
    ring
  rw [abs_of_nonneg]
  · rw [← average_const (population ha hxN) (2/(x : ℝ)^3)]
    apply average_mono_support hxN
    intro k hk _
    rw [he k hk]
    have h : (x : ℝ) ≤ k := by exact_mod_cast hk
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  · rw [← average_const (population ha hxN) 0]
    apply average_mono_support hxN
    intro k hk _
    rw [he k hk]
    positivity

theorem small_bound {a N x : ℕ} (ha : 1 < a) (hx : 0 < x) (hxN : x ≤ N) :
    |reciprocalMean a N x - 1 / ((a : ℝ)*x)| ≤ 4 / ((N : ℝ)+1) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hw : 1 ≤ (a : ℝ)*x := by nlinarith
  have hp := population ha hxN
  rw [reciprocalMean, ← average_const hp (1/((a : ℝ)*x)), ← average_sub, abs_of_nonneg]
  · calc
      _ ≤ average (a*x) (N-x) N
          (fun k => 4 * (1/((k : ℝ)+1) - 1/((a : ℝ)*x+1))) := by
        apply average_mono_support hxN
        intro k hk hk'
        have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (hx.trans_le hk)
        have hk₂ : (k : ℝ) ≤ (a : ℝ)*x := by exact_mod_cast hk'
        rw [div_sub_div 1 1 (by positivity) (by positivity),
            div_sub_div 1 1 (by positivity) (by positivity), ← mul_div_assoc]
        simp only [one_mul, mul_one]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hd : ((k : ℝ)+1)*((a : ℝ)*x+1) ≤ 4*((k : ℝ)*((a : ℝ)*x)) := by
          calc
            _ ≤ (2*(k : ℝ))*(2*((a : ℝ)*x)) := by gcongr <;> linarith
            _ = _ := by ring
        calc
          _ ≤ ((a : ℝ)*x-k) * (4*((k : ℝ)*((a : ℝ)*x))) :=
            mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk₂)
          _ = _ := by ring
      _ = 4 * (((a : ℝ)-1)*x / (((a : ℝ)*x+1)*((N : ℝ)+1))) := by
        rw [average_mul_left, average_sub, average_const hp,
            moment_one hp (Nat.sub_le ..)]
        push_cast [Nat.cast_sub hxN]
        congr 1
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h₁ : 4 * (((a : ℝ)-1)*x) ≤ 4*((a : ℝ)*x+1) := by linarith
        exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring)
  · rw [← average_const hp 0]
    apply average_mono_support hxN
    intro k hk hk'
    have hk₁ : 0 < (k : ℝ) := by exact_mod_cast (hx.trans_le hk)
    have hk₂ : (k : ℝ) ≤ (a : ℝ)*x := by exact_mod_cast hk'
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hk₁ hk₂)

theorem q_bounds {a n c x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hxn : x ≤ n) (hc : 0 < c) :
    0 ≤ q a n c x ∧ q a n c x ≤ 1/x := by
  have ha₀ : 0 < a := by linarith
  have hn : 0 < n+c := by linarith
  have hax : 0 < a*x+c := by positivity
  have hm : 0 ≤ a-1 := sub_nonneg.mpr ha
  have h : (a-1)/(n+c)*x ≤ a-1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).2
    gcongr
    linarith
  constructor
  · unfold q
    positivity
  · unfold q
    apply (div_le_div_iff₀ hax hx).2
    simp only [one_mul]
    calc
      _ ≤ a*x := by gcongr; linarith
      _ ≤ a*x+c := by linarith

noncomputable def p (a c x : ℝ) : ℝ := x/(a*x+c)

theorem p_bounds {a c x : ℝ} (ha : 0 < a) (hx : 0 < x) (hc : 0 < c) :
    0 ≤ p a c x ∧ p a c x ≤ 1/a := by
  unfold p
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) ha).2 ?_⟩
  linarith

theorem q_difference {a n c x : ℝ} (ha : 0 < a) (hn : 0 ≤ n) (hx : 0 < x) (hc : 0 < c) :
    x*(x+1)*(q a n c x - q a n c (x+1)) =
      (a-c*((a-1)/(n+c))) * (p a c x * p a c (x+1)) := by
  unfold q p
  field_simp
  ring

theorem q_difference_bounds {a n c x : ℝ} (ha : 1 ≤ a) (hn : 0 ≤ n)
    (hx : 0 < x) (hc : 0 < c) :
    0 ≤ x*(x+1)*(q a n c x - q a n c (x+1)) ∧
      x*(x+1)*(q a n c x - q a n c (x+1)) ≤ 1 := by
  have ha₀ : 0 < a := by linarith
  have hm : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hp := p_bounds ha₀ hx hc
  have hp' := p_bounds ha₀ (show 0 < x+1 by positivity) hc
  have h : c*((a-1)/(n+c)) ≤ a-1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm c]
    gcongr
    linarith
  have h₁ : 0 ≤ a-c*((a-1)/(n+c)) := by linarith
  have h₂ : a-c*((a-1)/(n+c)) ≤ a := by
    have : 0 ≤ c*((a-1)/(n+c)) := by positivity
    linarith
  rw [q_difference ha₀ hn hx hc]
  constructor
  · exact mul_nonneg h₁ (mul_nonneg hp.1 hp'.1)
  · calc
      _ ≤ a * ((1/a)*(1/a)) :=
        mul_le_mul h₂ (mul_le_mul hp.2 hp'.2 hp'.1 (by positivity))
          (mul_nonneg hp.1 hp'.1) ha₀.le
      _ = 1/a := by field_simp
      _ ≤ 1 := (div_le_iff₀ ha₀).2 (by linarith)

theorem q_one_difference_error {a n x : ℝ} (ha : 1 ≤ a) (hn : 0 ≤ n) (hx : 0 < x) :
    |x*(x+1)*(q a n 1 x - q a n 1 (x+1)) - 1/a| ≤ 2/x+1/(n+1) := by
  have ha₀ : 0 < a := by linarith
  have hn₁ : 0 < n+1 := by positivity
  have hm : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hp := p_bounds ha₀ hx zero_lt_one
  have hp' := p_bounds ha₀ (show 0 < x+1 by positivity) zero_lt_one
  have hdiff (z : ℝ) (hz : 0 < z) :
      0 ≤ 1/a-p a 1 z ∧ 1/a-p a 1 z ≤ 1/z := by
    refine ⟨sub_nonneg.mpr (p_bounds ha₀ hz zero_lt_one).2, ?_⟩
    have hId : 1/a-p a 1 z = 1/(a*(a*z+1)) := by
      unfold p
      field_simp
      ring
    rw [hId]
    apply one_div_le_one_div_of_le hz
    have h₁ : z ≤ a*z := by nlinarith
    calc
      z ≤ a*z+1 := by linarith
      _ ≤ a*(a*z+1) := by nlinarith [mul_nonneg hm (show 0 ≤ a*z+1 by positivity)]
  have hb := hdiff x hx
  have hb' := hdiff (x+1) (by positivity)
  have hb'' : 1/a-p a 1 (x+1) ≤ 1/x :=
    hb'.2.trans (one_div_le_one_div_of_le hx (by linarith))
  let t := (a-1)/(n+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hy : t*(p a 1 x*p a 1 (x+1)) ≤ 1/(n+1) := by
    calc
      _ ≤ (a/(n+1))*((1/a)*(1/a)) := by
        apply mul_le_mul _ (mul_le_mul hp.2 hp'.2 hp'.1 (by positivity))
          (mul_nonneg hp.1 hp'.1) (by positivity)
        dsimp [t]
        exact div_le_div_of_nonneg_right (by linarith) hn₁.le
      _ = (1/a)/(n+1) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ ha₀).2 (by linarith)) hn₁.le
  have hs : a*(1/a) = 1 := by field_simp
  have h₁ : a*((1/a-p a 1 x)*(1/a)) ≤ 1/x := by
    calc
      _ ≤ a*((1/x)*(1/a)) := by gcongr; exact hb.2
      _ = _ := by calc
        _ = (a*(1/a))*(1/x) := by ring
        _ = _ := by rw [hs, one_mul]
  have h₂ : a*(p a 1 x*(1/a-p a 1 (x+1))) ≤ 1/x := by
    calc
      _ ≤ a*((1/a)*(1/x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hp.2 hb'' hb'.1 (by positivity)) ha₀.le
      _ = _ := by rw [← mul_assoc, hs, one_mul]
  rw [q_difference ha₀ hn hx zero_lt_one, one_mul]
  change |(a-t)*(p a 1 x*p a 1 (x+1)) - 1/a| ≤ _
  have hs' : a*((1/a)*(1/a)) = 1/a := by rw [← mul_assoc, hs, one_mul]
  have hdecomp : 1/a-(a-t)*(p a 1 x*p a 1 (x+1)) =
      a*((1/a-p a 1 x)*(1/a)) + a*(p a 1 x*(1/a-p a 1 (x+1))) +
        t*(p a 1 x*p a 1 (x+1)) := by
    calc
      _ = a*((1/a)*(1/a))-(a-t)*(p a 1 x*p a 1 (x+1)) := by rw [hs']
      _ = _ := by ring
  have hPos := add_nonneg
    (add_nonneg (mul_nonneg ha₀.le (mul_nonneg hb.1 (by positivity : 0 ≤ 1/a)))
      (mul_nonneg ha₀.le (mul_nonneg hp.1 hb'.1))) (mul_nonneg ht (mul_nonneg hp.1 hp'.1))
  rw [abs_sub_comm, hdecomp, abs_of_nonneg hPos, show 2/x = 1/x+1/x by ring]
  exact add_le_add (add_le_add h₁ h₂) hy

theorem q_product_difference {a n x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hxn : x+1 ≤ n) :
    |x*(x+1)*(q a n 1 x*q a n 2 x-q a n 1 (x+1)*q a n 2 (x+1))| ≤ 2/x := by
  have hn : 0 ≤ n := by linarith
  have hb₁ := q_difference_bounds ha hn hx (show (0:ℝ) < 1 by norm_num)
  have hb₂ := q_difference_bounds ha hn hx (show (0:ℝ) < 2 by norm_num)
  have hq₁ := q_bounds ha (show 0 < x+1 by positivity) hxn (show (0:ℝ) < 1 by norm_num)
  have hq₂ := q_bounds ha hx (show x ≤ n by linarith) (show (0:ℝ) < 2 by norm_num)
  have hAdd : x*(x+1)*(q a n 1 x*q a n 2 x-q a n 1 (x+1)*q a n 2 (x+1)) =
      x*(x+1)*(q a n 1 x-q a n 1 (x+1))*q a n 2 x +
      q a n 1 (x+1)*(x*(x+1)*(q a n 2 x-q a n 2 (x+1))) := by ring
  rw [hAdd, abs_of_nonneg (add_nonneg (mul_nonneg hb₁.1 hq₂.1) (mul_nonneg hq₁.1 hb₂.1)),
    show 2/x = 1/x+1/x by ring]
  have h₁ : x*(x+1)*(q a n 1 x-q a n 1 (x+1))*q a n 2 x ≤ 1/x := by
    simpa only [one_mul] using mul_le_mul hb₁.2 hq₂.2 hq₂.1 (by norm_num : (0:ℝ) ≤ 1)
  have h₂ : q a n 1 (x+1)*(x*(x+1)*(q a n 2 x-q a n 2 (x+1))) ≤ 1/x := by
    have hq : q a n 1 (x+1) ≤ 1/x := hq₁.2.trans (one_div_le_one_div_of_le hx (by linarith))
    simpa only [mul_one] using mul_le_mul hq hb₂.2 hb₂.1 (by positivity : 0 ≤ 1/x)
  exact add_le_add h₁ h₂

theorem small_difference {a N x : ℕ} (ha : 1 < a) (hx : 0 < x) (hxN : x+1 ≤ N) :
    |(x : ℝ)*((x : ℝ)+1)*(reciprocalMean a N x-reciprocalMean a N (x+1)) - 1/(a : ℝ)| ≤
      8*((x : ℝ)+1)^2/((N : ℝ)+1) := by
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hx₀ : 0 < (x : ℝ) := by exact_mod_cast hx
  have h₁ := small_bound ha hx (show x ≤ N by omega)
  have h₂ := small_bound ha (show 0 < x+1 by omega) hxN
  simp only [Nat.cast_add, Nat.cast_one] at h₂
  have hMain : (x : ℝ)*((x : ℝ)+1)*
      (1/((a : ℝ)*x)-1/((a : ℝ)*((x : ℝ)+1))) = 1/(a : ℝ) := by
    field_simp
    ring
  rw [← hMain]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    show reciprocalMean a N x-reciprocalMean a N (x+1) -
      (1/((a : ℝ)*x)-1/((a : ℝ)*((x : ℝ)+1))) =
      (reciprocalMean a N x-1/((a : ℝ)*x))-
      (reciprocalMean a N (x+1)-1/((a : ℝ)*((x : ℝ)+1))) by ring]
  calc
    _ ≤ ((x : ℝ)+1)^2 * (4 / ((N : ℝ)+1) + 4 / ((N : ℝ)+1)) := by
      apply mul_le_mul
      · rw [pow_two]
        gcongr
        linarith
      · apply abs_le.mpr
        rcases abs_le.mp h₁ with ⟨h₁l,h₁u⟩
        rcases abs_le.mp h₂ with ⟨h₂l,h₂u⟩
        constructor <;> linarith
      · exact abs_nonneg _
      · positivity
    _ = _ := by ring

theorem large_difference {a N x : ℕ} (ha : 1 < a) (hx : 0 < x) (hxN : x+1 ≤ N) :
    |(x : ℝ)*((x : ℝ)+1)*(reciprocalMean a N x-reciprocalMean a N (x+1)) - 1/(a : ℝ)| ≤
      12/(x : ℝ)+1/((N : ℝ)+1) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxn : (x : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast hxN
  let wx : ℝ := (x : ℝ)*((x : ℝ)+1)
  let u (z : ℝ) := q (a : ℝ) (N : ℝ) 1 z
  let v (z : ℝ) := u z * q (a : ℝ) (N : ℝ) 2 z
  let e := reciprocalMean a N x-u x-v x
  let f := reciprocalMean a N (x+1)-u ((x : ℝ)+1)-v ((x : ℝ)+1)
  have h₁ : |wx*(u x-u ((x : ℝ)+1))-1/(a : ℝ)| ≤ 2/(x : ℝ)+1/((N : ℝ)+1) :=
    q_one_difference_error ha' (by positivity) (by linarith)
  have h₂ : |wx*(v x-v ((x : ℝ)+1))| ≤ 2/(x : ℝ) :=
    q_product_difference ha' (by linarith) hxn
  have he : |e| ≤ 2/(x : ℝ)^3 := remainder_bound ha hx (show x ≤ N by omega)
  have hf : |f| ≤ 2/((x : ℝ)+1)^3 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      remainder_bound ha (show 0 < x+1 by omega) hxN
  have hscale (r : ℝ) (hr : |r| ≤ 2/(x : ℝ)^3) : |wx*r| ≤ 4/(x : ℝ) := by
    have hw : 0 ≤ wx := by dsimp [wx]; positivity
    rw [abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ wx*(2/(x : ℝ)^3) := mul_le_mul_of_nonneg_left hr hw
      _ ≤ (x : ℝ)*(2*(x : ℝ))*(2/(x : ℝ)^3) := by
        dsimp [wx]
        gcongr
        linarith
      _ = _ := by field_simp; ring
  have h₃ := hscale e he
  have h₄ := hscale f (hf.trans (by gcongr; linarith))
  have hId : wx*(reciprocalMean a N x-reciprocalMean a N (x+1))-1/(a : ℝ) =
      (wx*(u x-u ((x : ℝ)+1))-1/(a : ℝ)) + wx*(v x-v ((x : ℝ)+1)) + wx*e - wx*f := by
    dsimp [e, f]
    ring
  change |wx*(reciprocalMean a N x-reciprocalMean a N (x+1))-1/(a : ℝ)| ≤ _
  rw [hId]
  rw [show 12/(x : ℝ)+1/((N : ℝ)+1) =
    (2/(x : ℝ)+1/((N : ℝ)+1))+2/(x : ℝ)+4/(x : ℝ)+4/(x : ℝ) by ring]
  rcases abs_le.mp h₁ with ⟨h₁l,h₁u⟩
  rcases abs_le.mp h₂ with ⟨h₂l,h₂u⟩
  rcases abs_le.mp h₃ with ⟨h₃l,h₃u⟩
  rcases abs_le.mp h₄ with ⟨h₄l,h₄u⟩
  exact abs_le.mpr ⟨by linarith only [h₁l,h₂l,h₃l,h₄u],
    by linarith only [h₁u,h₂u,h₃u,h₄l]⟩

end Hypergeom

open Hypergeom

theorem OMA.solution : type_of% @OMA.S_mo_195442.main := by
  intro a ha ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (24/ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((16*((K : ℝ)+1)^2+2)/ε)
  refine ⟨N₀, ?_⟩
  intro N hN x hx hxN
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 16*((K : ℝ)+1)^2+2 < ((N : ℝ)+1)*ε := by
    have h := (div_lt_iff₀ hε).mp hN₀
    exact h.trans_le (mul_le_mul_of_nonneg_right (by linarith) hε.le)
  have hNpos : 0 < (N : ℝ)+1 := by positivity
  by_cases h : K ≤ x
  · refine (large_difference ha hx hxN.le).trans_lt ?_
    have hK' : (K : ℝ) ≤ x := by exact_mod_cast h
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
    have hxε : 24 < (x : ℝ)*ε :=
      ((div_lt_iff₀ hε).mp hK).trans_le (mul_le_mul_of_nonneg_right hK' hε.le)
    have h₁ : 12/(x : ℝ) < ε/2 := (div_lt_iff₀ hx').2 (by linarith)
    have h₂ : 1/((N : ℝ)+1) < ε/2 := (div_lt_iff₀ hNpos).2 (by nlinarith)
    linarith
  · refine (small_difference ha hx hxN.le).trans_lt ?_
    have hK' : (x : ℝ) ≤ K := by exact_mod_cast (le_of_not_ge h)
    apply (div_lt_iff₀ hNpos).2
    have hsq : ((x : ℝ)+1)^2 ≤ ((K : ℝ)+1)^2 := by gcongr
    nlinarith
