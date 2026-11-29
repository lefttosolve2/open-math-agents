import OMAReductions.R_arxiv_2604_14639_R1
import Mathlib

/-!
# Peak location of the generalized Glasby-Paseman sequence: reduction to a bounded window

Target: step H3 of arxiv-2604.14639.R1 (Byun-Poznanovic, arXiv:2604.14639, Conjecture 1.1(c)).
Write N r for the numerator sum, D r for the denominator sum, t i = C(m,i) a^i and
c = (a*m+a+2)/(2*a+1) (integer division).

Proved in this file, for every l and a:
* `ascent`: x r < x (r+1) whenever (r+1)(a+1) <= a(m-r); this covers every r with r+2 <= c.
  Reason: D (r+1) <= (1+a)^l * D r (convexity of y^l, a Minkowski-type bound), and
  t (r+1) >= (1+a) * t r in that range gives N r * ((1+a)^l - 1) < t (r+1)^l by induction.
* `descent_far`: x (r+1) < x r whenever m <= 2r and r < m.
  Reason: D (r+1) >= (1+a^l) * D r (superadditivity of y^l) and t (r+1) < a * t r.

So the unique maximum is never left of c-1, and what remains is local:
* `H1`: one-step descent x (r+1) < x r in the bounded range c+1 <= r < m/2. Easier than the
  target: a single comparison of consecutive terms instead of a global strict maximum, and
  the range no longer reaches m. It has slack: the worst ratio x (c+2) / x (c+1) seen is 0.951.
* `H2`: among the three terms x (c-1), x c, x (c+1) one is strictly largest. A three-term
  comparison; by the proved unimodality (step H1 of arxiv-2604.14639.R1) it is equivalent to
  x (c-1) ≠ x c and x c ≠ x (c+1).

Tested exactly (integer arithmetic), no failure of H1 or H2: a<=12, l<=12, m<=60;
a<=40, l<=6, m<=80; and the target itself for a<=3, l<=300, m<=40; a<=200, l<=3, m<=40;
a<=6, l<=4, m<=250; a<=8, l<=60, m<=30 (the source tested a<=10, l<=20, m<=100).
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m r : ℕ, 0 < l → 0 < a → 2 ≤ m →
  (a * m + a + 2) / (2 * a + 1) + 1 ≤ r → 2 * r < m → x m l a (r + 1) < x m l a r

def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
  ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧ r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
    ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 → s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
      s ≠ r → x m l a s < x m l a r

lemma pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    (f + A * h) ^ l ≤ (1 + A) ^ l / (1 + A) * f ^ l + A * (1 + A) ^ l / (1 + A) * h ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hc := (convexOn_pow l).2 (show (1 + A) * f ∈ Set.Ici (0:ℝ) from by
      simp only [Set.mem_Ici]; positivity)
    (show (1 + A) * h ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; positivity)
    (show (0:ℝ) ≤ 1 / (1 + A) by positivity) (show (0:ℝ) ≤ A / (1 + A) by positivity)
    (show 1 / (1 + A) + A / (1 + A) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have e1 : 1 / (1 + A) * ((1 + A) * f) + A / (1 + A) * ((1 + A) * h) = f + A * h := by
    field_simp
  rw [e1, mul_pow, mul_pow] at hc
  calc (f + A * h) ^ l ≤ _ := hc
    _ = _ := by field_simp

lemma D_shift (A : ℝ) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l + 1 =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
  simp only [Nat.cast_zero, zero_mul, zero_pow hl.ne', add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, one_pow] at this
  linarith

lemma D_step (A : ℝ) (hA : 0 < A) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l ≤
      (1 + A) ^ l * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  have key : ∀ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤
      (1 + A) ^ l / (1 + A) * ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l +
        A * (1 + A) ^ l / (1 + A) * ((r.choose i : ℝ) * A ^ i) ^ l := by
    intro i _
    have e : ((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1) =
        (r.choose (i + 1) : ℝ) * A ^ (i + 1) + A * ((r.choose i : ℝ) * A ^ i) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    rw [e]
    exact pt_bound A _ _ l hA (by positivity) (by positivity)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hsh := D_shift A l r hl
  have hc1 : 1 ≤ (1 + A) ^ l / (1 + A) := by
    rw [le_div_iff₀ h1, one_mul]
    calc 1 + A = (1 + A) ^ 1 := (pow_one _).symm
      _ ≤ (1 + A) ^ l := pow_le_pow_right₀ (by linarith) hl
  have hsum : (1 + A) ^ l / (1 + A) + A * (1 + A) ^ l / (1 + A) = (1 + A) ^ l := by
    field_simp
  set S := ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
  have hS : S = D - 1 := by linarith
  rw [hS] at hs
  rw [← hsum]
  nlinarith

lemma t_step (a m r : ℕ) (ha : 0 < a) (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    (1 + (a:ℝ)) * ((m.choose r : ℝ) * (a:ℝ) ^ r) ≤ (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1) := by
  have hrm : r < m := by
    by_contra hc
    rw [not_lt] at hc
    have : a * m ≤ a * r := Nat.mul_le_mul_left a hc
    nlinarith
  have hch := Nat.choose_succ_right_eq m r
  have hch' : (m.choose (r + 1) : ℝ) * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hch
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrm.le] at this
    exact this
  have hR : ((r:ℝ) + 1) * ((a:ℝ) + 1) + (a:ℝ) * r ≤ (a:ℝ) * m := by exact_mod_cast h
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hC : (0:ℝ) ≤ (m.choose r : ℝ) := by positivity
  have hpow : (0:ℝ) < (a:ℝ) ^ r := by positivity
  rw [pow_succ]
  have hk : (1 + (a:ℝ)) * (m.choose r : ℝ) ≤ (m.choose (r + 1) : ℝ) * a := by
    have hr1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
    have : (1 + (a:ℝ)) * (m.choose r : ℝ) * ((r:ℝ) + 1) ≤
        (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) := by
      have e : (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) * a := by
        rw [← hch']; ring
      rw [e]
      have : ((r:ℝ) + 1) * (1 + (a:ℝ)) ≤ ((m:ℝ) - r) * a := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hr1
  nlinarith

lemma N_bound (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) : ∀ r : ℕ,
    (r + 1) * (a + 1) + a * r ≤ a * m →
    (∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) * ((1 + (a:ℝ)) ^ l - 1) <
      ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  intro r
  induction r with
  | zero =>
    intro h
    have ht := t_step a m 0 ha (by simpa using h)
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      one_pow, mul_one, zero_add] at ht ⊢
    have : (1 + (a:ℝ)) ^ l ≤ ((m.choose 1 : ℝ) * (a:ℝ) ^ 1) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    linarith
  | succ r ih =>
    intro h
    have h' : (r + 1) * (a + 1) + a * r ≤ a * m := by nlinarith
    have hI := ih h'
    have ht := t_step a m (r + 1) ha h
    rw [Finset.sum_range_succ]
    set t1 := (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)
    have ht1 : 0 ≤ t1 := by positivity
    have hp : ((1 + (a:ℝ)) * t1) ^ l ≤ ((m.choose (r + 1 + 1) : ℝ) * (a:ℝ) ^ (r + 1 + 1)) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    rw [mul_pow] at hp
    nlinarith

theorem ascent (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a)
    (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    x m l (a : ℝ) r < x m l (a : ℝ) (r + 1) := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have Dpos : ∀ s : ℕ, 0 < ∑ i ∈ Finset.range (s + 1), ((s.choose i : ℝ) * (a:ℝ) ^ i) ^ l := by
    intro s
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
    have : 0 ≤ ∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℝ) * (a:ℝ) ^ (i + 1)) ^ l :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  unfold x
  rw [div_lt_div_iff₀ (Dpos r) (Dpos (r + 1))]
  have hD := D_step (a:ℝ) hA l r hl
  have hN := N_bound a m l hl ha r h
  rw [Finset.sum_range_succ (fun i => ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) (r + 1)]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D' := ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set T := ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => by positivity)
  have hDp := Dpos r
  have e1 : 0 ≤ N * ((1 + (a:ℝ)) ^ l * D - D') := mul_nonneg hN0 (by linarith)
  have e2 : 0 < (T - N * ((1 + (a:ℝ)) ^ l - 1)) * D := mul_pos (by linarith) hDp
  nlinarith

theorem desc_pow_add (f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (l : ℕ) (hl : 0 < l) :
    f ^ l + g ^ l ≤ (f + g) ^ l := by
  induction l with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have := ih hn
      rw [pow_succ, pow_succ, pow_succ]
      have h1 : f ^ n ≤ (f + g) ^ n := pow_le_pow_left₀ hf (by linarith) n
      have h2 : g ^ n ≤ (f + g) ^ n := pow_le_pow_left₀ hg (by linarith) n
      nlinarith [mul_le_mul_of_nonneg_right h1 hf, mul_le_mul_of_nonneg_right h2 hg]

theorem desc_D (r l : ℕ) (A : ℝ) (hA : 0 ≤ A) (hl : 0 < l) :
    (1 + A ^ l) * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l ≤
      ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * A ^ i) ^ l := by
  have e1 : ∑ i ∈ Finset.range (r + 1 + 1), ((r.choose i : ℝ) * A ^ i) ^ l =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp [zero_pow hl.ne']
  have key : ∀ i ∈ Finset.range (r + 1),
      A ^ l * ((r.choose i : ℝ) * A ^ i) ^ l + ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤
        (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l := by
    intro i _
    rw [Nat.choose_succ_succ, Nat.cast_add, ← mul_pow]
    have := desc_pow_add (A * ((r.choose i : ℝ) * A ^ i)) ((r.choose (i + 1) : ℝ) * A ^ (i + 1))
      (by positivity) (by positivity) l hl
    convert this using 2
    ring
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have e2 := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [e1] at e2
  rw [Finset.sum_range_succ' (fun i => (((r + 1).choose i : ℝ) * A ^ i) ^ l)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow] at e2 ⊢
  nlinarith

theorem descent_far (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a) (hrm : r < m) (h : m ≤ 2 * r) :
    x m l (a : ℝ) (r + 1) < x m l (a : ℝ) r := by
  unfold x
  have hA : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set A : ℝ := (a : ℝ) with hAdef
  have hA0 : 0 < A := by linarith
  have hDD := desc_D r l A hA0.le hl
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * A ^ i) ^ l with hN
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l with hD
  set D' := ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * A ^ i) ^ l with hD'
  have hN1 : ∑ i ∈ Finset.range (r + 1 + 1), ((m.choose i : ℝ) * A ^ i) ^ l =
      N + ((m.choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l := Finset.sum_range_succ _ _
  rw [hN1]
  have htr : ((m.choose r : ℝ) * A ^ r) ^ l ≤ N := by
    rw [hN]
    exact Finset.single_le_sum (f := fun i => ((m.choose i : ℝ) * A ^ i) ^ l)
      (fun i _ => by positivity) (Finset.self_mem_range_succ r)
  have hD1 : ((r.choose 0 : ℝ) * A ^ 0) ^ l ≤ D := by
    rw [hD]
    exact Finset.single_le_sum (f := fun i => ((r.choose i : ℝ) * A ^ i) ^ l)
      (fun i _ => by positivity) (by simp)
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow] at hD1
  have hDpos : 0 < D := by linarith
  have hAl : 0 < A ^ l := pow_pos hA0 l
  have hD'pos : 0 < D' := by nlinarith
  have hpos : 0 < m.choose r := Nat.choose_pos (by omega)
  have hcmp : m.choose (r + 1) < m.choose r := by
    have h1 := Nat.choose_succ_right_eq m r
    have h2 : m - r < r + 1 := by omega
    apply Nat.lt_of_mul_lt_mul_right (a := r + 1)
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left h2 hpos
  have ht : (m.choose (r + 1) : ℝ) * A ^ (r + 1) < A * ((m.choose r : ℝ) * A ^ r) := by
    have h3 : (m.choose (r + 1) : ℝ) < m.choose r := by exact_mod_cast hcmp
    have h4 := pow_pos hA0 r
    rw [pow_succ]
    nlinarith [mul_lt_mul_of_pos_right h3 (mul_pos h4 hA0)]
  have htl : ((m.choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l < A ^ l * ((m.choose r : ℝ) * A ^ r) ^ l := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ ht (by positivity) hl.ne'
  have hNnn : 0 ≤ N := le_trans (by positivity) htr
  rw [div_lt_div_iff₀ hD'pos hDpos]
  have k1 : ((m.choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l < A ^ l * N :=
    lt_of_lt_of_le htl (mul_le_mul_of_nonneg_left htr hAl.le)
  nlinarith [mul_lt_mul_of_pos_right k1 hDpos, mul_le_mul_of_nonneg_left hDD hNnn]

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1.H3 := by
  intro h1 h2 l a m hl ha hm
  obtain ⟨c, hc⟩ : ∃ c, c = (a * m + a + 2) / (2 * a + 1) := ⟨_, rfl⟩
  have hcm : c + 1 ≤ m := by
    have : c < m := by
      rw [hc, Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have hc2 : c * (2 * a + 1) ≤ a * m + a + 2 := by
    rw [hc]; exact Nat.div_mul_le_self _ _
  obtain ⟨r, hr1, hr2, hr3⟩ := h2 l a m hl ha hm
  rw [← hc] at hr1 hr2 hr3
  -- strict ascent below the window
  have up : ∀ k s : ℕ, s + k + 1 ≤ c → x m l a s < x m l a (s + k) ∨ k = 0 := by
    intro k
    induction k with
    | zero => intro s _; right; rfl
    | succ k ih =>
      intro s hs
      left
      have hstep : x m l (a : ℝ) (s + k) < x m l (a : ℝ) (s + k + 1) := by
        apply ascent l a m (s + k) hl ha
        nlinarith
      rcases ih s (by omega) with h | h
      · exact lt_trans h hstep
      · subst h; simpa using hstep
  have down : ∀ k s : ℕ, c + 1 ≤ s → s + k ≤ m → x m l a (s + k) < x m l a s ∨ k = 0 := by
    intro k
    induction k with
    | zero => intro s _ _; right; rfl
    | succ k ih =>
      intro s hs hsm
      left
      have hstep : x m l (a : ℝ) (s + k + 1) < x m l (a : ℝ) (s + k) := by
        by_cases hfar : 2 * (s + k) < m
        · exact h1 l a m (s + k) hl ha hm (by omega) hfar
        · exact descent_far l a m (s + k) hl ha (by omega) (by omega)
      rcases ih s hs (by omega) with h | h
      · exact lt_trans hstep h
      · subst h; simpa using hstep
  have wmax : ∀ s : ℕ, c ≤ s + 1 → s ≤ c + 1 → x m l a s ≤ x m l a r := by
    intro s hs1 hs2
    by_cases hsr : s = r
    · rw [hsr]
    · exact (hr3 s hs1 hs2 hsr).le
  refine ⟨r, by omega, ?_, by omega, by omega⟩
  intro s hsm hsr
  by_cases hlow : s + 2 ≤ c
  · have h := up (c - 1 - s) s (by omega)
    rcases h with h | h
    · have e : s + (c - 1 - s) = c - 1 := by omega
      rw [e] at h
      exact lt_of_lt_of_le h (wmax (c - 1) (by omega) (by omega))
    · omega
  · by_cases hhigh : c + 2 ≤ s
    · have h := down (s - (c + 1)) (c + 1) le_rfl (by omega)
      rcases h with h | h
      · have e : c + 1 + (s - (c + 1)) = s := by omega
        rw [e] at h
        exact lt_of_lt_of_le h (wmax (c + 1) (by omega) (by omega))
      · omega
    · exact hr3 s (by omega) (by omega) hsr

end OMA.R_arxiv_2604_14639_R1_H3_R1
