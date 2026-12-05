import OMAStatements.S_oeis_a227359

/-!
Let w count the ones in a binary expansion. If P indicates a value missed by
x+w(x), and D is 1 or −1 according as x−w(x) misses or hits it, the joint
omission indicator is P(1+D)/2. We prove that P has a natural mean and PD has
mean zero.

In an aligned binary block, the high bits translate the two low-bit maps in
opposite directions. Averaging their relative shift over a larger block gives
binomial weights. The minus image consists of the strictly increasing values
2j−w(j). Its parity discrepancy on intervals is small because w(2i) and
w(2i+1) have opposite parity. Summation by parts against the binomial weights
then bounds the correlation, including the errors at the block endpoints.
-/

namespace BinaryDiscrepancy
abbrev w := OMA.S_oeis_a227359.weight
def f (n : ℕ) : ℕ := 2*n-w n

@[simp] lemma w_even (n : ℕ) : w (2*n) = w n := by simp [w, OMA.S_oeis_a227359.weight]
@[simp] lemma w_odd (n : ℕ) : w (2*n+1) = w n+1 := by simp [w, OMA.S_oeis_a227359.weight]

lemma q100 (n : ℕ) : w n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h, w, OMA.S_oeis_a227359.weight]
    · have hn : n / 2 < n := by omega
      have hi := ih (n/2) hn
      rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have hn' : n = 2*(n/2) := by omega
        rw [hn', w_even]
        omega
      · have hn' : n = 2*(n/2)+1 := by omega
        rw [hn', w_odd]
        omega

lemma q68 (n : ℕ) : w (n+1) ≤ w n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have hn : n = 2*(n/2) := by omega
      rw [hn, w_even, w_odd]
    · by_cases hn : n = 1
      · subst n; decide
      · have hlt : n/2 < n := by omega
        have hi := ih (n/2) hlt
        have hn' : n = 2*(n/2)+1 := by omega
        have hn'' : n+1 = 2*(n/2+1) := by omega
        have hw : w n = w (n/2)+1 := by
          conv_lhs => rw [hn']
          exact w_odd _
        rw [hn'', w_even, hw]
        omega

lemma q80 : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := q68 n
  have h1 := q100 n
  have h2 := q100 (n+1)
  unfold f
  omega

lemma q109 (n : ℕ) : (∃ k : ℕ, k-w k=n) ↔ ∃ j : ℕ, f j=n := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · have hk' : k = 2*(k/2) := by omega
      refine ⟨k/2, ?_⟩
      rw [hk', w_even] at hk
      exact hk
    · have hk' : k = 2*(k/2)+1 := by omega
      refine ⟨k/2, ?_⟩
      rw [hk', w_odd] at hk
      unfold f
      omega
  · rintro ⟨j, hj⟩
    refine ⟨2*j, ?_⟩
    simpa [f] using hj

lemma q30 (n : ℕ) : f n % 2 = w n % 2 := by
  have h := q100 n
  unfold f
  omega

lemma q91 (k q r : ℕ) (hr : r < 2^k) : w (2^k*q+r) = w q + w r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    simp [w, OMA.S_oeis_a227359.weight]
  | succ k ih =>
    have hr' : r/2 < 2^k := by
      rw [pow_succ] at hr
      omega
    have hrec := ih (r/2) hr'
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · have re : r = 2*(r/2) := by omega
      have eq : 2^(k+1)*q+r = 2*(2^k*q+r/2) := by
        rw [pow_succ]; nlinarith [re]
      calc
        w (2^(k+1)*q+r) = w (2^k*q+r/2) := by rw [eq, w_even]
        _ = w q + w (r/2) := hrec
        _ = w q + w r := by conv_rhs => rw [re, w_even]
    · have ro : r = 2*(r/2)+1 := by omega
      have eq : 2^(k+1)*q+r = 2*(2^k*q+r/2)+1 := by
        rw [pow_succ]; nlinarith [ro]
      calc
        w (2^(k+1)*q+r) = w (2^k*q+r/2)+1 := by rw [eq, w_odd]
        _ = w q + w (r/2)+1 := by rw [hrec]
        _ = w q + w r := by
          conv_rhs => rw [ro, w_odd]
          omega

lemma q81 (k n : ℕ) (h : n < 2^k) : w n ≤ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, w, OMA.S_oeis_a227359.weight]
  | succ k ih =>
    have hn : n/2 < 2^k := by rw [pow_succ] at h; omega
    have hi := ih (n/2) hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have ne : n = 2*(n/2) := by omega
      conv_lhs => rw [ne, w_even]
      omega
    · have no : n = 2*(n/2)+1 := by omega
      conv_lhs => rw [no, w_odd]
      omega

lemma q16 (k q r : ℕ) (hr : r < 2^k) : w (q*2^k+r) = w q + w r := by
  simpa [Nat.mul_comm] using q91 k q r hr

lemma q69 {n m : ℕ} (h : n < 2^m) : w n ≤ m := q81 m n h

lemma q92 (n : ℕ) : w n ≤ Nat.log 2 n + 1 := by
  exact q69 (Nat.lt_pow_succ_log_self (by decide) n)

lemma q76 : Monotone (fun n => n-w n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hh := q68 n
  omega

def q4 (n : ℕ) : ℤ := if w n % 2 = 0 then 1 else -1

lemma q93 (n : ℕ) : q4 (2*n) + q4 (2*n+1) = 0 := by
  simp only [q4, w_even, w_odd]
  have h := Nat.mod_two_eq_zero_or_one (w n)
  omega

lemma q22 (n : ℕ) : (∑ j ∈ Finset.range (2*n), q4 j) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = (2*n+1)+1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hp := q93 n
    omega

lemma q17 (N : ℕ) : |∑ j ∈ Finset.range N, q4 j| ≤ 1 := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · have h : N = 2*(N/2) := by omega
    rw [h, q22]
    norm_num
  · have h : N = 2*(N/2)+1 := by omega
    rw [h, Finset.sum_range_succ, q22, zero_add]
    unfold q4
    split_ifs <;> norm_num

lemma q36 (a b : ℕ) (hab : a ≤ b) :
    |∑ j ∈ Finset.Ico a b, q4 j| ≤ 2 := by
  have h := Finset.sum_range_add_sum_Ico (f := q4) hab
  have ha := q17 a
  have hb := q17 b
  rw [abs_le] at ha hb ⊢
  omega

lemma q110 (n : ℕ) : n ≤ f n := by
  have h := q100 n
  unfold f
  omega

noncomputable def q14 (n : ℕ) : ℕ := Nat.find (show ∃ j, n ≤ f j from ⟨n, q110 n⟩)

lemma q28 (n : ℕ) : n ≤ f (q14 n) := by
  unfold q14
  exact Nat.find_spec (show ∃ j : ℕ, n ≤ f j from ⟨n, q110 n⟩)

lemma q12 (n j : ℕ) : q14 n ≤ j ↔ n ≤ f j := by
  constructor
  · intro h
    exact le_trans (q28 n) (q80.monotone h)
  · intro h
    exact Nat.find_min' _ h

lemma q15 (a b j : ℕ) : (a ≤ f j ∧ f j < b) ↔ (q14 a ≤ j ∧ j < q14 b) := by
  rw [← q12, ← not_le, ← q12, not_le]


lemma q108 (n : ℕ) : q14 n ≤ n := (q12 n n).2 (q110 n)

lemma q37 (k n : ℕ) (hn : n ≤ 2 * 2^k) :
    n ≤ 2*q14 n ∧ 2*q14 n ≤ n+k+4 := by
  have hp : 0 < 2^k := pow_pos (by omega) _
  have hp2 : 2*2^k < 2^(k+2) := by
    rw [pow_add]
    norm_num
    omega
  have hl : q14 n ≤ n := q108 n
  have hweight : w (q14 n - 1) ≤ k+2 := q69 (n := q14 n - 1) (m := k+2) (by omega)
  have hs := q28 n
  have hw := q100 (q14 n)
  have hw' := q100 (q14 n-1)
  have hmin : q14 n > 0 → f (q14 n-1) < n := by
    intro hpos
    have hnot : ¬ q14 n ≤ q14 n-1 := by omega
    have := (q12 n (q14 n-1)).not.mp hnot
    omega
  unfold f at hs hmin
  have hm := hmin
  omega


lemma q51 (a b r : ℕ) (hab : a ≤ b) :
    |(2 : ℤ) * (((Finset.Ico a b).filter (fun j => w j % 2 = r % 2)).card : ℤ) -
      ((b-a : ℕ) : ℤ)| ≤ 2 := by
  classical
  let S := Finset.Ico a b
  let P : ℕ → Prop := fun j => w j % 2 = r % 2
  have heq : (∑ j ∈ S, (if P j then (2:ℤ) else 0)) =
      2 * ((S.filter P).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hc : (∑ j ∈ S, (1:ℤ)) = ((b-a : ℕ):ℤ) := by simp [S]
  have hs : (∑ j ∈ S, ((if P j then (2:ℤ) else 0) - 1)) =
      if r % 2 = 0 then (∑ j ∈ S, q4 j) else -(∑ j ∈ S, q4 j) := by
    split_ifs with hr
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [P, q4, hr]
      split_ifs <;> omega
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [P, q4]
      have hj' := Nat.mod_two_eq_zero_or_one (w j)
      have hr' := Nat.mod_two_eq_zero_or_one r
      split_ifs <;> omega
  rw [Finset.sum_sub_distrib, heq, hc] at hs
  have hh := q36 a b hab
  change |∑ j ∈ S, q4 j| ≤ 2 at hh
  change |(2:ℤ) * ((S.filter P).card:ℤ) - ((b-a:ℕ):ℤ)| ≤ 2
  split_ifs at hs <;> rw [abs_le] at hh ⊢ <;> omega

noncomputable def q101 (a L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter (fun t => ∃ j, f j = a+2*t)

lemma q106 (a L : ℕ) : (q101 a L).card =
    ((Finset.Ico (q14 a) (q14 (a+2*L))).filter (fun j => w j % 2 = a % 2)).card := by
  classical
  symm
  apply Finset.card_bij (fun j _ => (f j-a)/2)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have hh := (q15 a (a+2*L) j).2 hj.1
    have hp := q30 j
    simp only [q101, Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · refine ⟨j, ?_⟩
      omega
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
    have hi' := (q15 a (a+2*L) i).2 hi.1
    have hj' := (q15 a (a+2*L) j).2 hj.1
    have hpi := q30 i
    have hpj := q30 j
    apply q80.injective
    omega
  · intro t ht
    simp only [q101, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨j, hj⟩ := ht.2
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · apply (q15 a (a+2*L) j).1
        omega
      · have hp := q30 j
        omega
    · omega

lemma q102 (k a L : ℕ) (hend : a+2*L ≤ 2*2^k) :
    |(2:ℤ)*((q101 a L).card:ℤ) - (L:ℤ)| ≤ (k:ℤ)+8 := by
  let A := q14 a
  let B := q14 (a+2*L)
  have hAB : A ≤ B := by
    apply (q12 a B).2
    have hs := q28 (a+2*L)
    change a+2*L ≤ f B at hs
    omega
  have ha := q37 k a (by omega)
  have hb := q37 k (a+2*L) hend
  change a ≤ 2*A ∧ 2*A ≤ a+k+4 at ha
  change a+2*L ≤ 2*B ∧ 2*B ≤ a+2*L+k+4 at hb
  have hc := q51 A B a hAB
  rw [← q106 a L] at hc
  rw [abs_le] at hc ⊢
  have hsub : (((B-A:ℕ):ℤ)) = (B:ℤ)-(A:ℤ) := by exact Nat.cast_sub hAB
  rw [hsub] at hc
  have ha1 : (a:ℤ) ≤ 2*(A:ℤ) := by exact_mod_cast ha.1
  have ha2 : 2*(A:ℤ) ≤ (a:ℤ)+(k:ℤ)+4 := by exact_mod_cast ha.2
  have hb1 : (a:ℤ)+2*(L:ℤ) ≤ 2*(B:ℤ) := by exact_mod_cast hb.1
  have hb2 : 2*(B:ℤ) ≤ (a:ℤ)+2*(L:ℤ)+(k:ℤ)+4 := by exact_mod_cast hb.2
  omega

open Classical in
lemma q82 (k a L : ℕ) (hend : a+2*L ≤ 2*2^k) :
    |∑ t ∈ Finset.range L,
      ((if ¬ ∃ j : ℕ, j-w j = a+2*t then (2:ℤ) else 0) - 1)| ≤ (k:ℤ)+8 := by
  classical
  have hs : (∑ t ∈ Finset.range L,
      ((if ¬ ∃ j : ℕ, j-w j = a+2*t then (2:ℤ) else 0) - 1)) =
      (L:ℤ)-2*((q101 a L).card:ℤ) := by
    have hp : ∀ t : ℕ,
        ((if ¬ ∃ j : ℕ, j-w j = a+2*t then (2:ℤ) else 0) - 1) =
          1 - (if ∃ j : ℕ, f j = a+2*t then (2:ℤ) else 0) := by
      intro t
      rw [q109]
      split_ifs <;> omega
    simp_rw [hp, Finset.sum_sub_distrib]
    simp [← Finset.sum_filter, q101, mul_comm]
  rw [hs]
  have hh := q102 k a L hend
  rw [abs_le] at hh ⊢
  omega

open Classical in
lemma q52 (k a L : ℕ) (hend : a+2*L ≤ 2*2^k) :
    |∑ t ∈ Finset.range L,
      ((if ¬ ∃ j : ℕ, j-w j = a+2*t then (2:ℝ) else 0) - 1)| ≤ (k:ℝ)+8 := by
  have h := q82 k a L hend
  exact_mod_cast h
end BinaryDiscrepancy

open scoped BigOperators

namespace BinarySmooth

def q8 (v : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, v i

lemma q77 (w v : ℕ → ℝ) (n : ℕ) (K : ℝ) (_hK : 0 ≤ K)
    (hpref : ∀ j ≤ n, |q8 v j| ≤ K) :
    |∑ i ∈ Finset.range n, w i * v i| ≤
      K * (|w (n - 1)| + ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i|) := by
  have heq := Finset.sum_range_by_parts w v n
  simp only [smul_eq_mul] at heq
  rw [heq]
  calc
    _ ≤ |w (n - 1) * q8 v n| +
        |∑ i ∈ Finset.range (n - 1), (w (i + 1) - w i) * q8 v (i + 1)| := abs_sub _ _
    _ ≤ |w (n - 1)| * K +
        ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i| * K := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hpref n le_rfl) (abs_nonneg _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left (hpref (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring


lemma q53 (w : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (h0 : 0 ≤ w 0) (hn : 0 ≤ w n)
    (hinc : ∀ i < m, w i ≤ w (i + 1))
    (hdec : ∀ i, m ≤ i → i < n → w (i + 1) ≤ w i) :
    |w n| + ∑ i ∈ Finset.range n, |w (i + 1) - w i| ≤ 2 * w m := by
  have hl : (∑ i ∈ Finset.range m, |w (i + 1) - w i|) = w m - w 0 := by
    calc
      _ = ∑ i ∈ Finset.range m, (w (i + 1) - w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact abs_of_nonneg (sub_nonneg.mpr (hinc i (Finset.mem_range.mp hi)))
      _ = _ := Finset.sum_range_sub w m
  have hr : (∑ i ∈ Finset.Ico m n, |w (i + 1) - w i|) = w m - w n := by
    calc
      _ = ∑ i ∈ Finset.Ico m n, -(w (i + 1) - w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact abs_of_nonpos (sub_nonpos.mpr (hdec i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2))
      _ = -(w n - w m) := by rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub w hm]
      _ = _ := by ring
  have hs := Finset.sum_range_add_sum_Ico (fun i ↦ |w (i + 1) - w i|) hm
  rw [hl, hr] at hs
  rw [abs_of_nonneg hn, ← hs]
  linarith

lemma q56 (w v : ℕ → ℝ) (n m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hm : m ≤ n) (h0 : 0 ≤ w 0) (hn : 0 ≤ w n)
    (hinc : ∀ i < m, w i ≤ w (i + 1))
    (hdec : ∀ i, m ≤ i → i < n → w (i + 1) ≤ w i)
    (hpref : ∀ j ≤ n + 1, |q8 v j| ≤ K) :
    |∑ i ∈ Finset.range (n + 1), w i * v i| ≤ 2 * K * w m := by
  have h := q77 w v (n+1) K hK hpref
  have hv := q53 w n m hm h0 hn hinc hdec
  simp only [Nat.add_sub_cancel] at h
  calc
    _ ≤ K * (|w n| + ∑ i ∈ Finset.range n, |w (i + 1) - w i|) := h
    _ ≤ K * (2 * w m) := mul_le_mul_of_nonneg_left hv hK
    _ = _ := by ring


lemma q23 (h i : ℕ) (hmid : h / 2 ≤ i) (hi : i < h) :
    h.choose (i + 1) ≤ h.choose i := by
  by_cases hj : h - (i + 1) < h / 2
  · have hc := Nat.choose_le_succ_of_lt_half_left (n := h) (r := h - (i + 1)) hj
    have heq : h - i = h - (i + 1) + 1 := by omega
    rw [← heq, Nat.choose_symm (by omega : i ≤ h),
      Nat.choose_symm (by omega : i + 1 ≤ h)] at hc
    exact hc
  · have heq : h - i = i + 1 := by omega
    rw [← heq, Nat.choose_symm (by omega : i ≤ h)]

lemma q43 (h : ℕ) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpref : ∀ j ≤ h + 1, |q8 v j| ≤ K) :
    |∑ i ∈ Finset.range (h+1), ((h.choose i : ℝ) / (2:ℝ)^h) * v i| ≤
      2 * K * ((h.choose (h/2) : ℝ) / (2:ℝ)^h) := by
  apply q56 (fun i ↦ ((h.choose i : ℝ) / (2:ℝ)^h)) v h (h/2) K hK
  · omega
  · positivity
  · positivity
  · intro i hi
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left hi
  · intro i hmid hi
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast q23 h i hmid hi
  · exact hpref


noncomputable def q3 (n : ℕ) : ℝ := (n.centralBinom : ℝ) / (4:ℝ)^n

lemma q13 (n : ℕ) : 0 ≤ q3 n := by
  unfold q3
  positivity

lemma q34 (n : ℕ) :
    (2 * ((n : ℝ) + 1)) * q3 (n+1) = (2*(n:ℝ)+1) * q3 n := by
  have hc : ((n:ℝ)+1)*(n+1).centralBinom = 2*(2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold q3
  rw [pow_succ]
  field_simp
  nlinarith

lemma q57 (n : ℕ) : ((n : ℝ) + 1) * q3 n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [q3]
  | succ n ih =>
    let a : ℝ := (n:ℝ) + 1
    let x : ℝ := q3 n
    let y : ℝ := q3 (n+1)
    have ha : 1 ≤ a := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hx : 0 ≤ x := q13 n
    have hy : 0 ≤ y := q13 (n+1)
    have hi : a*x^2 ≤ 1 := ih
    have hrec : 2*a*y = (2*a-1)*x := by
      dsimp [a, x, y]
      convert q34 n using 1; ring_nf
    have hsq := congrArg (fun t : ℝ ↦ t^2) hrec
    have hcoef : (2*a-1)^2*(a+1) ≤ 4*a^3 := by nlinarith
    have hbound1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
    have hbound2 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*a^2 by positivity)
    simp only [Nat.cast_add, Nat.cast_one]
    change (a+1)*y^2 ≤ 1
    nlinarith [sq_nonneg (a*y)]


lemma q26 (n : ℕ) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpref : ∀ j ≤ 2*n + 1, |q8 v j| ≤ K) :
    |∑ i ∈ Finset.range (2*n+1), (((2*n).choose i : ℝ) / (2:ℝ)^(2*n)) * v i| ≤
      2*K*q3 n := by
  have h := q43 (2*n) v K hK hpref
  have hp : (2:ℝ)^(2*n) = (4:ℝ)^n := by
    rw [pow_mul]
    norm_num
  simpa [q3, Nat.centralBinom, hp] using h

lemma q38 (j : ℕ) (hj : 1 ≤ j) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hpref : ∀ t ≤ 2*j^4+1, |q8 v t| ≤ K) :
    |∑ i ∈ Finset.range (2*j^4+1),
      (((2*j^4).choose i : ℝ) / (2:ℝ)^(2*j^4)) * v i| ≤ 2*K/(j:ℝ)^2 := by
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj2 : 0 < (j:ℝ)^2 := by positivity
  have hb := q57 (j^4)
  have hp := q13 (j^4)
  have hs : (((j:ℝ)^2) * q3 (j^4))^2 ≤ 1 := by
    push_cast at hb
    nlinarith [sq_nonneg (q3 (j^4))]
  have hpbound : q3 (j^4) ≤ 1/(j:ℝ)^2 := by
    apply (le_div_iff₀ hj2).2
    nlinarith
  calc
    _ ≤ 2*K*q3 (j^4) := q26 (j^4) v K hK hpref
    _ ≤ 2*K*(1/(j:ℝ)^2) := mul_le_mul_of_nonneg_left hpbound (by positivity)
    _ = _ := by ring

end BinarySmooth

namespace BinarySmooth

def q70 (N : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt N))

lemma q39 (N : ℕ) : q70 N ^ 8 ≤ N ∧ N < (q70 N + 1)^8 := by
  let a := Nat.sqrt N
  let b := Nat.sqrt a
  let c := Nat.sqrt b
  have ha : a^2 ≤ N := Nat.sqrt_le' N
  have hb : b^2 ≤ a := Nat.sqrt_le' a
  have hc : c^2 ≤ b := Nat.sqrt_le' b
  have ha' : N < (a+1)^2 := Nat.lt_succ_sqrt' N
  have hb' : a < (b+1)^2 := Nat.lt_succ_sqrt' a
  have hc' : b < (c+1)^2 := Nat.lt_succ_sqrt' b
  constructor
  · change c^8 ≤ N
    calc
      c^8 = ((c^2)^2)^2 := by ring
      _ ≤ (b^2)^2 := by gcongr
      _ ≤ a^2 := by gcongr
      _ ≤ N := ha
  · change N < (c+1)^8
    calc
      N < (a+1)^2 := ha'
      _ ≤ (((b+1)^2)^2) := by gcongr; omega
      _ ≤ (((c+1)^2)^2)^2 := by gcongr; omega
      _ = (c+1)^8 := by ring


open Filter
open scoped Topology

lemma q83 : Tendsto q70 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^8)] with N hN
  have h := (q39 N).2
  by_contra hn
  have hle : q70 N + 1 ≤ b := by omega
  have hp : (q70 N + 1)^8 ≤ b^8 := Nat.pow_le_pow_left hle 8
  omega

lemma q20 :
    Tendsto (fun j : ℕ ↦ ((j:ℝ)+1)^8 / (2:ℝ)^j) atTop (nhds 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 8 (r := (2:ℝ)) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  have h' := h.const_mul 2
  simp only [mul_zero] at h'
  convert h' using 1
  ext j
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

lemma q24 :
    Tendsto (fun j : ℕ ↦ ((j:ℝ)+1)/(j:ℝ)^2) atTop (nhds 0) := by
  have h1 := tendsto_const_div_pow (1:ℝ) 1 (by decide)
  have h2 := tendsto_const_div_pow (1:ℝ) 2 (by decide)
  have h := h1.add h2
  simp only [add_zero] at h
  convert h using 1
  ext j
  by_cases hj : j = 0
  · simp [hj]
  · have hn : (j:ℝ) ≠ 0 := by exact_mod_cast hj
    field_simp

lemma q78 {j : ℕ} (hj : 2 ≤ j) : 2*j^4 + 2*j + 2 ≤ j^8 := by
  have hsmall : j ≤ j^4 := le_self_pow (by omega) (by decide)
  have hbig : 5 ≤ j^4 := by
    have h := Nat.pow_le_pow_left hj 4
    norm_num at h
    omega
  have hproduct : 5 * (j^4) ≤ (j^4) * (j^4) := Nat.mul_le_mul_right _ hbig
  have hpow : j^8 = (j^4)*(j^4) := by ring
  rw [hpow]
  omega

end BinarySmooth

open Filter Topology

namespace BinaryDensity

/-- A bounded decreasing sequence of block densities has a limit. -/
lemma q45 (d : ℕ → ℝ) (hmono : ∀ k, d (k+1) ≤ d k)
    (hnonneg : ∀ k, 0 ≤ d k) :
    ∃ c, Tendsto d atTop (𝓝 c) := by
  have ha : Antitone d := antitone_nat_of_succ_le hmono
  have hb : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  exact ⟨sInf (Set.range d), tendsto_atTop_ciInf ha hb⟩

/-- Approximating frequencies by block densities with vanishing error transfers the limit. -/
lemma q31 (d f : ℕ → ℝ) (k : ℕ → ℕ) (e : ℕ → ℝ)
    (hd : ∃ c, Tendsto d atTop (𝓝 c))
    (hk : Tendsto k atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (herror : ∀ n, |f n - d (k n)| ≤ e n) :
    ∃ c, Tendsto f atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  have hz : Tendsto (fun n ↦ f n - d (k n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun n ↦ abs_nonneg _) herror he
  have h := hz.add (hc.comp hk)
  simpa using h


def q1 (w : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (2^k)).image (fun n ↦ n + w n)

lemma q63 (w : ℕ → ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hone : w 1 = 1) (k : ℕ) :
    q1 w (k+1) = q1 w k ∪
      (q1 w k).image (fun n ↦ 2^k+1+n) := by
  ext n
  simp only [q1, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    by_cases h : x < 2^k
    · exact Or.inl ⟨x, h, rfl⟩
    · have hr : x-2^k < 2^k := by omega
      have hx' : x = 2^k*1+(x-2^k) := by omega
      have hw := hsplit k 1 (x-2^k) hr
      rw [hone] at hw
      right
      refine ⟨(x-2^k)+w (x-2^k), ⟨x-2^k, hr, rfl⟩, ?_⟩
      rw [← hx'] at hw
      omega
  · rintro (⟨x, hx, rfl⟩ | ⟨y, ⟨x, hx, rfl⟩, hy⟩)
    · exact ⟨x, by rw [pow_succ]; omega, rfl⟩
    · refine ⟨2^k+x, by rw [pow_succ]; omega, ?_⟩
      have hw := hsplit k 1 x hx
      simp only [mul_one, hone] at hw
      rw [hw]
      omega


lemma q84 (w : ℕ → ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hone : w 1 = 1) (k : ℕ) :
    (q1 w (k+1)).card ≤ 2 * (q1 w k).card := by
  rw [q63 w hsplit hone k]
  have h := Finset.card_union_le (q1 w k)
    ((q1 w k).image (fun n ↦ 2^k+1+n))
  have h' := Finset.card_image_le (s := q1 w k) (f := fun n ↦ 2^k+1+n)
  omega

lemma q46 (w : ℕ → ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hone : w 1 = 1) :
    ∃ c, Tendsto (fun k : ℕ ↦ ((q1 w k).card : ℝ) / 2^k) atTop (𝓝 c) := by
  apply q45
  · intro k
    have hc : ((q1 w (k+1)).card : ℝ) ≤ 2 * (q1 w k).card := by
      exact_mod_cast q84 w hsplit hone k
    have hp : (0 : ℝ) < 2^k := by positivity
    rw [pow_succ]
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  · intro k
    positivity


lemma q71 (S : Finset ℕ) (a b D : ℕ)
    (hS : S ⊆ Finset.Ico a (b+D)) :
    S.card ≤ (S ∩ Finset.Ico a b).card + D := by
  have hs : S \ Finset.Ico a b ⊆ Finset.Ico b (b+D) := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxb : x ∉ Finset.Ico a b := (Finset.mem_sdiff.mp hx).2
    have hxa := Finset.mem_Ico.mp (hS hxS)
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hxb
    simp only [Finset.mem_Ico]
    omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Ico] at hc
  have he := Finset.card_sdiff_add_card_inter S (Finset.Ico a b)
  omega


lemma q58 (I : Finset ℕ) (S T : ℕ → Finset ℕ) (C D : ℕ)
    (hdisj : (↑I : Set ℕ).PairwiseDisjoint T)
    (hsub : ∀ i ∈ I, T i ⊆ S i)
    (hcard : ∀ i ∈ I, (S i).card = C)
    (hclip : ∀ i ∈ I, (S i).card ≤ (T i).card + D) :
    I.card*C ≤ (I.biUnion S).card + I.card*D ∧
      (I.biUnion S).card ≤ I.card*C := by
  have hsuball : I.biUnion T ⊆ I.biUnion S := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, hsub i hi hx⟩
  have hcardle := Finset.card_le_card hsuball
  rw [Finset.card_biUnion hdisj] at hcardle
  have hsum : ∑ i ∈ I, (S i).card ≤ ∑ i ∈ I, ((T i).card + D) :=
    Finset.sum_le_sum hclip
  have hsumS : ∑ i ∈ I, (S i).card = I.card*C := by
    calc
      _ = ∑ i ∈ I, C := Finset.sum_congr rfl hcard
      _ = _ := by simp
  have hsumT : ∑ i ∈ I, ((T i).card + D) =
      (∑ i ∈ I, (T i).card) + I.card*D := by simp [Finset.sum_add_distrib]
  have hu := (Finset.card_biUnion_le : (I.biUnion S).card ≤ ∑ i ∈ I, (S i).card)
  omega


lemma q35 (P : Finset ℕ) (v : ℕ → ℕ) (B K L m : ℕ)
    (hP : ∀ x ∈ P, x < B+K) (hv : ∀ q < m, v q ≤ L) :
    let S := fun q ↦ P.image (fun x ↦ q*B+v q+x)
    m*P.card ≤ ((Finset.range m).biUnion S).card + m*(K+L) ∧
      ((Finset.range m).biUnion S).card ≤ m*P.card := by
  dsimp
  let S := fun q ↦ P.image (fun x ↦ q*B+v q+x)
  let T := fun q ↦ S q ∩ Finset.Ico (q*B) ((q+1)*B)
  have hsub : ∀ q ∈ Finset.range m, T q ⊆ S q := by
    intro q hq x hx
    exact (Finset.mem_inter.mp hx).1
  have hcard : ∀ q ∈ Finset.range m, (S q).card = P.card := by
    intro q hq
    apply Finset.card_image_of_injective
    intro x y h
    change q*B+v q+x = q*B+v q+y at h
    omega
  have hclip : ∀ q ∈ Finset.range m, (S q).card ≤ (T q).card + (K+L) := by
    intro q hq
    apply q71
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hp := hP y hy
    have hqv := hv q (Finset.mem_range.mp hq)
    simp only [Finset.mem_Ico]
    constructor <;> nlinarith
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint T := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
    have hy' := Finset.mem_Ico.mp (Finset.mem_inter.mp hy).2
    rcases lt_or_gt_of_ne hne with hqr | hrq <;> nlinarith
  simpa only [Finset.card_range] using
    q58 (Finset.range m) S T P.card (K+L) hdisj hsub hcard hclip


lemma q85 (w : ℕ → ℕ) (k m : ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r) :
    (Finset.range (m*2^k)).image (fun x ↦ x+w x) =
      (Finset.range m).biUnion (fun q ↦
        (q1 w k).image (fun x ↦ q*2^k+w q+x)) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_biUnion]
  have hB : 0 < 2^k := by positivity
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hr : x % 2^k < 2^k := Nat.mod_lt x hB
    have hq : x / 2^k < m := (Nat.div_lt_iff_lt_mul hB).2 hx
    have hx' : 2^k*(x/2^k)+x%2^k = x := by
      simpa [Nat.mul_comm] using Nat.div_add_mod x (2^k)
    refine ⟨x/2^k, hq, (x%2^k)+w (x%2^k), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨x%2^k, Finset.mem_range.mpr hr, rfl⟩
    · have hw := hsplit k (x/2^k) (x%2^k) hr
      rw [hx'] at hw
      rw [hw]
      nlinarith
  · rintro ⟨q, hq, z, hz, hy⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    have hr' := Finset.mem_range.mp hr
    refine ⟨q*2^k+r, ?_, ?_⟩
    · nlinarith
    · have hw := hsplit k q r hr'
      rw [Nat.mul_comm] at hw
      rw [hw]
      omega


lemma q59 (w : ℕ → ℕ) (k m L : ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hbound : ∀ k r, r < 2^k → w r ≤ k)
    (hq : ∀ q < m, w q ≤ L) :
    m*(q1 w k).card ≤
      ((Finset.range (m*2^k)).image (fun x ↦ x+w x)).card + m*(k+L) ∧
    ((Finset.range (m*2^k)).image (fun x ↦ x+w x)).card ≤
      m*(q1 w k).card := by
  rw [q85 w k m hsplit]
  apply q35 (q1 w k) w (2^k) k L m
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr' := Finset.mem_range.mp hr
    have h := hbound k r hr'
    omega
  · exact hq


lemma q40 (f : ℕ → ℕ) (M N : ℕ) (hMN : M ≤ N) :
    ((Finset.range M).image f).card ≤ ((Finset.range N).image f).card ∧
    ((Finset.range N).image f).card ≤ ((Finset.range M).image f).card + (N-M) := by
  let A := (Finset.range M).image f
  let C := (Finset.range N).image f
  have hsub : A ⊆ C := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by
      have := Finset.mem_range.mp ha; omega), rfl⟩
  have hdiff : C \ A ⊆ (Finset.Ico M N).image f := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    have hnot := (Finset.mem_sdiff.mp hx).2
    have hlo : M ≤ a := by
      by_contra h
      apply hnot
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_Ico.mpr ⟨hlo, Finset.mem_range.mp ha⟩, rfl⟩
  have hd := Finset.card_le_card hdiff
  have hi := Finset.card_image_le (s := Finset.Ico M N) (f := f)
  rw [Nat.card_Ico] at hi
  have he := Finset.card_sdiff_add_card_eq_card hsub
  constructor
  · exact Finset.card_le_card hsub
  · dsimp [A, C] at *
    omega

lemma q103 (w : ℕ → ℕ) (N L : ℕ) (hw : ∀ n < N, w n ≤ L) :
    let S := (Finset.range N).image (fun n ↦ n+w n)
    S.card ≤ (S ∩ Finset.range N).card + L := by
  dsimp
  have hs : (Finset.range N).image (fun n ↦ n+w n) ⊆ Finset.Ico 0 (N+L) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hn' := Finset.mem_range.mp hn
    have h := hw n hn'
    simp only [Finset.mem_Ico]
    omega
  simpa only [Nat.Ico_zero_eq_range] using
    q71 ((Finset.range N).image (fun n ↦ n+w n)) 0 N L hs


lemma q32 (w : ℕ → ℕ) (k N L : ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hbound : ∀ k r, r < 2^k → w r ≤ k)
    (hw : ∀ n < N, w n ≤ L) :
    let B := 2^k
    let m := N/B
    let A := (Finset.range N).image (fun n ↦ n+w n) ∩ Finset.range N
    m*(q1 w k).card ≤ A.card + m*(k+L) + L ∧
    A.card ≤ m*(q1 w k).card + (N-m*B) := by
  dsimp
  have hM : N / 2^k * 2^k ≤ N := Nat.div_mul_le_self N (2^k)
  have hq : ∀ q < N / 2^k, w q ≤ L := by
    intro q hq
    exact hw q (lt_of_lt_of_le hq (Nat.div_le_self N _))
  have hblock := q59 w k (N / 2^k) L hsplit hbound hq
  have hseg := q40 (fun n ↦ n+w n) (N/2^k*2^k) N hM
  have hclip := q103 w N L hw
  have hint := Finset.card_le_card (Finset.inter_subset_left :
    ((Finset.range N).image (fun n ↦ n+w n) ∩ Finset.range N) ⊆
      (Finset.range N).image (fun n ↦ n+w n))
  dsimp at hclip
  omega


lemma q94 (a p m B N D L r : ℝ)
    (hB : 0 < B) (hN : 0 < N) (hp : 0 ≤ p) (hpB : p ≤ B)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hr : 0 ≤ r) (hrB : r ≤ B) (hNrep : N = m*B+r)
    (hlo : m*p ≤ a+m*D+L) (hhi : a ≤ m*p+r) :
    |a/N-p/B| ≤ D/B+(L+B)/N := by
  have hNB : 0 < N*B := mul_pos hN hB
  have hB0 : B ≠ 0 := ne_of_gt hB
  have hN0 : N ≠ 0 := ne_of_gt hN
  have heq : a/N-p/B = (a*B-p*N)/(N*B) := by field_simp
  have heq' : D/B+(L+B)/N = (D*N+(L+B)*B)/(N*B) := by field_simp
  rw [heq, heq', abs_div, abs_of_pos hNB, div_le_div_iff_of_pos_right hNB, abs_le]
  have h1 := mul_nonneg (sub_nonneg.mpr hlo) (le_of_lt hB)
  have h2 := mul_nonneg (sub_nonneg.mpr hhi) (le_of_lt hB)
  have h3 := mul_nonneg (sub_nonneg.mpr hpB) hr
  have h4 := mul_nonneg hD hr
  have h5 := mul_nonneg (sub_nonneg.mpr hrB) (le_of_lt hB)
  constructor <;> nlinarith




def q2 (N : ℕ) : ℕ := Nat.log 2 N / 2

lemma q18 : Tendsto q2 atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(2*b))] with N hN
  have hlog : 2*b ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  unfold q2
  omega

lemma q33 :
    Tendsto (fun k : ℕ ↦ (5*(k : ℝ)+5)/(2:ℝ)^k) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2:ℝ)) (by norm_num)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2:ℝ)) (by norm_num)
  have h := (h1.const_mul 5).add (h0.const_mul 5)
  simpa only [pow_one, pow_zero, mul_zero, add_zero, ← mul_div_assoc, ← add_div, mul_one] using h

lemma q47 :
    Tendsto (fun N : ℕ ↦ (5*(q2 N : ℝ)+5)/(2:ℝ)^(q2 N)) atTop (𝓝 0) :=
  q33.comp q18


lemma q95 (N : ℕ) (hN : 0 < N) :
    Nat.log 2 N + 1 ≤ 2*q2 N+2 ∧
      (2^q2 N)^2 ≤ N := by
  have hlog : 2*q2 N ≤ Nat.log 2 N := by
    unfold q2
    omega
  have hlog' : Nat.log 2 N ≤ 2*q2 N+1 := by
    unfold q2
    omega
  constructor
  · omega
  · calc
      (2^q2 N)^2 = 2^(2*q2 N) := by rw [Nat.mul_comm 2 (q2 N), pow_mul]
      _ ≤ 2^(Nat.log 2 N) := Nat.pow_le_pow_right (by decide) hlog
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)

lemma q86 (k B N L : ℝ) (hk : 0 ≤ k) (hB : 1 ≤ B)
    (hN : B^2 ≤ N) (hL' : L ≤ 2*k+2) :
    (k+L)/B+(L+B)/N ≤ (5*k+5)/B := by
  have hBpos : 0 < B := by linarith
  have hNpos : 0 < N := by nlinarith
  have hnum : L+B ≤ (2*k+3)*B := by nlinarith
  have hfirst : (k+L)/B ≤ (3*k+2)/B := div_le_div_of_nonneg_right (by linarith) (le_of_lt hBpos)
  have hsecond : (L+B)/N ≤ ((2*k+3)*B)/(B^2) :=
    div_le_div₀ (by positivity) hnum (by positivity) hN
  have heq : ((2*k+3)*B)/(B^2) = (2*k+3)/B := by field_simp
  rw [heq] at hsecond
  have hsum : (3*k+2)/B+(2*k+3)/B = (5*k+5)/B := by ring
  linarith


lemma q29 (w : ℕ → ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hbound : ∀ k r, r < 2^k → w r ≤ k)
    (hlog : ∀ n, w n ≤ Nat.log 2 n+1)
    (N : ℕ) (hN : 0 < N) :
    let k := q2 N
    |(((((Finset.range N).image (fun x ↦ x+w x)) ∩ Finset.range N).card : ℝ) / N) -
      ((q1 w k).card : ℝ)/(2:ℝ)^k| ≤ (5*(k:ℝ)+5)/(2:ℝ)^k := by
  dsimp
  let k := q2 N
  let B := 2^k
  let L := Nat.log 2 N+1
  let m := N/B
  let r := N-m*B
  let p := (q1 w k).card
  let a := (((Finset.range N).image (fun x ↦ x+w x)) ∩ Finset.range N).card
  have hB : 0 < B := by dsimp [B]; positivity
  have hBN : 1 ≤ B := hB
  have hmB : m*B ≤ N := Nat.div_mul_le_self N B
  have hrB : r ≤ B := by
    dsimp [r, m]
    have hh := Nat.mod_lt N hB
    have he := Nat.div_add_mod N B
    rw [Nat.mul_comm B (N/B)] at he
    omega
  have hNrep : N = m*B+r := by dsimp [r]; omega
  have hp : p ≤ B := by
    dsimp [p, q1, B]
    exact (Finset.card_image_le).trans (by simp)
  have hw : ∀ n < N, w n ≤ L := by
    intro n hn
    exact (hlog n).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have hc := q32 w k N L hsplit hbound hw
  change m*p ≤ a+m*(k+L)+L ∧ a ≤ m*p+r at hc
  have hboundR : |(a:ℝ)/N-(p:ℝ)/B| ≤ ((k:ℝ)+L)/B+((L:ℝ)+B)/N := by
    apply q94 (a:ℝ) p m B N ((k:ℝ)+L) L r
    · exact_mod_cast hB
    · exact_mod_cast hN
    · exact Nat.cast_nonneg p
    · exact_mod_cast hp
    · exact add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg L)
    · exact Nat.cast_nonneg L
    · exact Nat.cast_nonneg r
    · exact_mod_cast hrB
    · exact_mod_cast hNrep
    · exact_mod_cast hc.1
    · exact_mod_cast hc.2
  have hspec := q95 N hN
  have hBsquare : (B:ℝ)^2 ≤ N := by exact_mod_cast hspec.2
  have hLs : (L:ℝ) ≤ 2*(k:ℝ)+2 := by exact_mod_cast hspec.1
  have heb := q86 (k:ℝ) B N L (by positivity) (by exact_mod_cast hBN) hBsquare hLs
  simpa only [a, p, B, k, Nat.cast_pow, Nat.cast_ofNat] using hboundR.trans heb


lemma q25 (w : ℕ → ℕ)
    (hsplit : ∀ k q r, r < 2^k → w (2^k*q+r) = w q + w r)
    (hbound : ∀ k r, r < 2^k → w r ≤ k)
    (hone : w 1 = 1)
    (hlog : ∀ n, w n ≤ Nat.log 2 n+1) :
    ∃ c : ℝ, Tendsto (fun N : ℕ ↦
      (((((Finset.range N).image (fun x ↦ x+w x)) ∩ Finset.range N).card : ℝ) / N))
      atTop (𝓝 c) := by
  apply q31
    (fun k ↦ ((q1 w k).card : ℝ)/(2:ℝ)^k) _ q2
    (fun N ↦ (5*(q2 N : ℝ)+5)/(2:ℝ)^(q2 N))
  · exact q46 w hsplit hone
  · exact q18
  · exact q47
  · intro N
    by_cases hN : N = 0
    · subst N
      have hzero : w 0 = 0 := by
        have h := hbound 0 0 (by norm_num)
        omega
      norm_num [q2, q1, hzero]
    · exact q29 w hsplit hbound hlog N (Nat.pos_of_ne_zero hN)


end BinaryDensity

namespace JointBinary
open OMA.S_oeis_a227359 Finset

def q6 (n : ℕ) : ℕ := n - weight n
def q21 (k y : ℕ) : Prop := ¬ ∃ r < 2^k, r + weight r = y
def q9 (y : ℕ) : Prop := ¬ ∃ r, q6 r = y

noncomputable def q64 (P : Prop) : ℝ := by classical exact if P then 1 else 0
noncomputable def q7 (P : Prop) : ℝ := 2 * q64 P - 1

noncomputable def q10 (n : ℕ) : ℝ := q64 (self n) * q7 (q9 n)

lemma q54 (p : Prop) : |q64 p| ≤ 1 := by
  classical
  by_cases h : p <;> simp [q64,h]

lemma q41 (p : Prop) : |q7 p| = 1 := by
  classical
  by_cases h : p <;> norm_num [q7,q64,h]

lemma q42 (n : ℕ) : |q10 n| ≤ 1 := by
  rw [q10, abs_mul, q41, mul_one]
  exact q54 _

lemma q87 (n : ℕ) : q10 n = 2 * q64 (missed n) - q64 (self n) := by
  classical
  by_cases h : self n <;> by_cases m : q9 n <;>
    simp_all [q10,q64,q7,missed,q9,q6]

lemma q104
    (q16 : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (k q y M : ℕ)
    (hw : ∀ x < q*2^k, weight x ≤ M) (hy : M ≤ y)
    (hi : weight q + y < 2^k) :
    self (q*2^k + weight q + y) ↔ q21 k y := by
  unfold self q21
  apply not_congr
  constructor
  · rintro ⟨x,hx⟩
    have hlo : q*2^k ≤ x := by
      by_contra! h
      have := hw x h
      omega
    have hhi : x-q*2^k < 2^k := by omega
    refine ⟨x-q*2^k,hhi,?_⟩
    have he : q*2^k + (x-q*2^k) = x := by omega
    have hs := q16 k q (x-q*2^k) hhi
    rw [he] at hs
    omega
  · rintro ⟨r,hr,he⟩
    refine ⟨q*2^k+r,?_⟩
    rw [q16 k q r hr]
    omega

lemma q96
    (q16 : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (hle : ∀ r : ℕ, weight r ≤ r)
    (hm : Monotone q6)
    (k q y M : ℕ) (ht : weight q ≤ M) (ht' : weight (q+1) ≤ M)
    (hi : y + 3*M+2 < 2^k) (wB : weight (2^k) ≤ 1) (wz : weight 0 = 0) :
    q9 (q*2^k + weight q + y) ↔ q9 (y + 2*weight q) := by
  unfold q9
  apply not_congr
  have Bpos : 0 < 2^k := by positivity
  have bnext := q16 k (q+1) 0 Bpos
  simp only [Nat.add_zero, wz] at bnext
  have he (r : ℕ) (hr : r < 2^k) :
      q6 (q*2^k + r) = q*2^k + weight q + y ↔
        q6 r = y + 2*weight q := by
    unfold q6
    rw [q16 k q r hr]
    have hb : q ≤ q*2^k := Nat.le_mul_of_pos_right _ Bpos
    have := hle q
    have := hle r
    omega
  constructor
  · rintro ⟨x,hx⟩
    have hlo : q*2^k ≤ x := by
      have h : q6 x ≤ x := Nat.sub_le _ _
      omega
    have hhi : x < (q+1)*2^k := by
      by_contra! hh
      have hm' := hm hh
      rw [hx] at hm'
      unfold q6 at hm'
      rw [bnext, Nat.add_mul, Nat.one_mul] at hm'
      omega
    have hr : x - q*2^k < 2^k := by rw [Nat.add_mul, Nat.one_mul] at hhi; omega
    refine ⟨x-q*2^k,(he _ hr).mp ?_⟩
    rwa [show q*2^k + (x-q*2^k) = x by omega]
  · rintro ⟨r,hr⟩
    have hbr : r < 2^k := by
      by_contra! hh
      have hm' := hm hh
      rw [hr] at hm'
      unfold q6 at hm'
      omega
    exact ⟨q*2^k+r,(he r hbr).mpr hr⟩

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 Finset

lemma q5 (f : ℕ → ℝ) (n : ℕ) {C : ℝ} (h : ∀ i < n, |f i| ≤ C) :
    |∑ i ∈ range n, f i| ≤ n*C := by
  calc
    _ ≤ ∑ i ∈ range n, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, C := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by simp

lemma q97 (f : ℕ → ℝ) (B t : ℕ) (hf : ∀ n, |f n| ≤ 1) :
    |(∑ y ∈ range B, f y) - ∑ y ∈ range B, f (t+y)| ≤ 2*t := by
  have e := calc (∑ i ∈ range B, f i) + ∑ i ∈ range t, f (B+i)
                    = ∑ i ∈ range (B+t), f i := (sum_range_add f B t).symm
                 _ = ∑ i ∈ range (t+B), f i := by rw [Nat.add_comm B t]
                 _ = (∑ i ∈ range t, f i) + ∑ i ∈ range B, f (t+i) := sum_range_add f t B
  have h0 := q5 f t (fun i _ => hf i)
  have h1 := q5 (fun i => f (B+i)) t (fun i _ => hf (B+i))
  rw [abs_le] at *
  constructor <;> linarith

lemma q60 (f : ℕ → ℝ) (Q B : ℕ) :
    ∑ i ∈ range (Q*B), f i = ∑ q ∈ range Q, ∑ y ∈ range B, f (q*B+y) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma q65 (u v : ℕ → ℝ) (L I R : ℕ) (hu : ∀ n, |u n| ≤ 1) (hv : ∀ n, |v n| ≤ 1)
    (heq : ∀ i < I, u (L+i) = v (L+i)) :
    |(∑ i ∈ range (L+I+R), u i) - ∑ i ∈ range (L+I+R), v i| ≤ 2*(L+R : ℕ) := by
  let d := fun n => u n - v n
  have hb (n : ℕ) : |d n| ≤ 2 := (abs_sub _ _).trans (by linarith [hu n,hv n])
  have hL := q5 d L (fun i _ => hb i)
  have hR := q5 (fun i => d (L+I+i)) R (fun i _ => hb _)
  have hI : ∑ i ∈ range I, d (L+i) = 0 := sum_eq_zero fun i hi =>
    sub_eq_zero.mpr (heq i (mem_range.mp hi))
  rw [← sum_sub_distrib]
  change |∑ i ∈ range (L+I+R), d i| ≤ _
  rw [sum_range_add, sum_range_add, hI, add_zero]
  have ht := abs_add_le (∑ i ∈ range L, d i) (∑ i ∈ range R, d (L+I+i))
  push_cast
  linarith

noncomputable def q27 (k t y : ℕ) : ℝ :=
  q64 (q21 k y) * q7 (q9 (y+2*t))

lemma q107 (k t y : ℕ) : |q27 k t y| ≤ 1 := by
  rw [q27, abs_mul, q41, mul_one]
  exact q54 _

lemma q98
    (q16 : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (hle : ∀ r : ℕ, weight r ≤ r) (hm : Monotone q6)
    (k q M : ℕ) (hw : ∀ x < q*2^k, weight x ≤ M)
    (ht : weight q ≤ M) (ht' : weight (q+1) ≤ M) (wide : 4*M+3 ≤ 2^k)
    (wB : weight (2^k) ≤ 1) (wz : weight 0 = 0) :
    |(∑ y ∈ range (2^k), q10 (q*2^k+y)) -
      ∑ y ∈ range (2^k), q27 k (weight q) y| ≤ 10*(M:ℝ)+6 := by
  let I := 2^k - (4*M+3)
  have hB : M+I+(3*M+3) = 2^k := by dsimp [I]; omega
  have hsame (i : ℕ) (hi : i < I) :
      q10 (q*2^k+(weight q+(M+i))) = q27 k (weight q) (M+i) := by
    have hwin : M+i+3*M+2 < 2^k := by dsimp [I] at hi; omega
    have hplus := q104 q16 k q (M+i) M hw (by omega) (by omega)
    have hminus := q96 q16 hle hm k q (M+i) M ht ht' hwin wB wz
    rw [q10, q27, ← Nat.add_assoc (q*2^k) (weight q) (M+i), propext hplus, propext hminus]
  have cmp := q65 (fun i => q10 (q*2^k+(weight q+i))) (q27 k (weight q))
    M I (3*M+3) (fun _ => q42 _) (q107 _ _) hsame
  rw [hB] at cmp
  have shift := q97 (fun y => q10 (q*2^k+y)) (2^k) (weight q) (fun _ => q42 _)
  have tr := abs_sub_le (∑ y ∈ range (2^k), q10 (q*2^k+y))
    (∑ y ∈ range (2^k), q10 (q*2^k+(weight q+y))) (∑ y ∈ range (2^k), q27 k (weight q) y)
  push_cast at cmp
  have htR : (weight q:ℝ) ≤ M := by exact_mod_cast ht
  linarith

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 Finset

lemma q105 (h : ℕ) (g : ℕ → ℝ) :
    (∑ t ∈ range (h+2), ((h+1).choose t:ℝ)*g t) =
    (∑ t ∈ range (h+1), (h.choose t:ℝ)*g t) +
    (∑ t ∈ range (h+1), (h.choose t:ℝ)*g (t+1)) := by
  have edge : (∑ t ∈ range (h+1), (h.choose (t+1):ℝ)*g (t+1)) + g 0 =
      ∑ t ∈ range (h+1), (h.choose t:ℝ)*g t := by
    have e := sum_range_succ' (fun t => (h.choose t:ℝ)*g t) (h+1)
    rw [sum_range_succ (fun t => (h.choose t:ℝ)*g t) (h+1)] at e
    simpa [Nat.choose_succ_self_right] using e.symm
  rw [sum_range_succ' (fun t => ((h+1).choose t:ℝ)*g t) (h+1)]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.cast_add, add_mul, sum_add_distrib]
  linarith

lemma q61
    (q16 : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (w0 : weight 0 = 0) (w1 : weight 1 = 1)
    (h : ℕ) (g : ℕ → ℝ) :
    ∑ b ∈ range (2^h), g (weight b) = ∑ t ∈ range (h+1), (h.choose t:ℝ) * g t := by
  induction h generalizing g with
  | zero => simp [w0]
  | succ h ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have hs (b : ℕ) (hb : b ∈ range (2^h)) : weight (2^h+b) = weight b+1 := by
      simpa [w1, Nat.add_comm] using q16 h 1 b (mem_range.mp hb)
    have e : (∑ b ∈ range (2^h), g (weight (2^h+b))) = ∑ b ∈ range (2^h), g (weight b+1) :=
      sum_congr rfl fun b hb => congrArg g (hs b hb)
    rw [e, ih g, ih (fun i => g (i+1))]
    exact (q105 h g).symm

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 Finset

lemma q48 (B H : ℕ) (F G : ℕ → ℕ → ℝ) (E δ : ℝ)
    (hrow : ∀ b < H, |(∑ y ∈ range B, F b y) - ∑ y ∈ range B, G b y| ≤ E)
    (hcol : ∀ y < B, |∑ b ∈ range H, G b y| ≤ H*δ) :
    |∑ b ∈ range H, ∑ y ∈ range B, F b y| ≤ H*E + B*(H*δ) := by
  have hr := q5 (fun b => (∑ y ∈ range B, F b y) - ∑ y ∈ range B, G b y) H hrow
  have hc := q5 (fun y => ∑ b ∈ range H, G b y) B hcol
  rw [sum_sub_distrib] at hr
  rw [sum_comm] at hc
  rw [abs_le] at *
  constructor <;> linarith

lemma q79 (k h M N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (wide : 4*M+3 ≤ 2^k)
    (hM : ∀ n ≤ N, weight n ≤ M)
    (hsplit : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (hle : ∀ r : ℕ, weight r ≤ r) (hm : Monotone q6)
    (wz : weight 0 = 0) (wB : weight (2^k) ≤ 1)
    (smooth : ∀ z < N/(2^h*2^k), ∀ y < 2^k,
      |∑ b ∈ range (2^h), q27 k (weight z + weight b) y| ≤ (2^h : ℕ)*δ) :
    |∑ n ∈ range N, q10 n| ≤
      (N:ℝ) * ((10*(M:ℝ)+6)/(2:ℝ)^k + δ) + (2:ℝ)^h*(2:ℝ)^k := by
  let H : ℕ := 2^h
  let B : ℕ := 2^k
  let S := H*B
  let Q := N/S
  have hH : 0 < H := by dsimp [H]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hS : 0 < S := Nat.mul_pos hH hB
  have hQN : Q*S ≤ N := Nat.div_mul_le_self _ _
  have hspl : Q*S + N%S = N := by simpa only [Q,Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N S
  have hblock (z : ℕ) (hz : z < Q) :
      |∑ i ∈ range S, q10 (z*S+i)| ≤ (H:ℝ)*(10*M+6) + B*(H*δ) := by
    let F := fun b y => q10 ((z*H+b)*B+y)
    let G := fun b y => q27 k (weight z+weight b) y
    have hr (b : ℕ) (hb : b < H) : |(∑ y ∈ range B, F b y) - ∑ y ∈ range B, G b y| ≤ 10*M+6 := by
      let q := z*H+b
      have hq : (q+1)*B ≤ N := by
        have hsmall : q+1 ≤ (z+1)*H := by dsimp [q]; rw [Nat.add_mul,Nat.one_mul]; omega
        have zsmall := Nat.mul_le_mul_right S (show z+1 ≤ Q by omega)
        apply (Nat.mul_le_mul_right B hsmall).trans
        simpa only [S, Nat.mul_assoc] using zsmall.trans hQN
      have hq' := (Nat.le_mul_of_pos_right (q+1) hB).trans hq
      have hwq := hsplit h z b hb
      change weight q = _ at hwq
      simp only [F,G,← hwq]
      exact q98 hsplit hle hm k q M (fun i hi => hM _ (by
        have hh : q*B ≤ (q+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact hi.le.trans (hh.trans hq))) (hM _ (by omega)) (hM _ hq') wide wB wz
    have hc (y : ℕ) (hy : y < B) : |∑ b ∈ range H, G b y| ≤ H*δ := smooth z hz y hy
    have main := q48 B H F G (10*M+6) δ hr hc
    rw [show S = H*B from rfl, q60]
    simpa only [F, S, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using main
  have hall := q5 (fun z => ∑ i ∈ range S, q10 (z*S+i)) Q hblock
  rw [← q60 q10 Q S] at hall
  have hrem := q5 (fun i => q10 (Q*S+i)) (N%S) (fun i _ => q42 _)
  have hnear := abs_add_le (∑ i ∈ range (Q*S), q10 i) (∑ i ∈ range (N%S), q10 (Q*S+i))
  rw [← sum_range_add, hspl] at hnear
  have hQR : (Q:ℝ)*(H*B) ≤ N := by exact_mod_cast hQN
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hremR : ((N%S:ℕ):ℝ) ≤ H*B := by exact_mod_cast (Nat.mod_lt _ hS).le
  have hE : 0 ≤ (10*(M:ℝ)+6)/(B:ℝ) + δ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hQR hE
  have hid : (Q:ℝ)*(H*B)*((10*(M:ℝ)+6)/(B:ℝ)+δ) =
      (Q:ℝ)*((H:ℝ)*(10*M+6)+(B:ℝ)*(H*δ)) := by field_simp
  rw [hid] at hmul
  change _ ≤ _ * ((10*(M:ℝ)+6)/(2:ℝ)^k+δ) + (2:ℝ)^h*(2:ℝ)^k
  have hcB : (B:ℝ)=(2:ℝ)^k := by simp [B]
  have hcH : (H:ℝ)=(2:ℝ)^h := by simp [H]
  rw [← hcB,← hcH]
  linarith

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 Finset Filter Topology

lemma q62 (P : ℕ → Prop) (N : ℕ) :
    frequency P N = (∑ n ∈ range N, q64 (P n)) / (N:ℝ) := by
  classical
  simp [frequency,q64, Finset.sum_boole]

lemma q72 (N : ℕ) :
    frequency missed N = ((∑ n ∈ range N, q10 n)/(N:ℝ) + frequency self N)/2 := by
  rw [q62, q62]
  simp_rw [q87]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem q66
    (hd : ∃ c, Tendsto (frequency self) atTop (𝓝 c))
    (hc : Tendsto (fun N : ℕ => (∑ n ∈ range N, q10 n)/(N:ℝ)) atTop (𝓝 0)) :
    ∃ c, Tendsto (frequency self) atTop (𝓝 c) ∧ Tendsto (frequency missed) atTop (𝓝 (c/2)) := by
  obtain ⟨c,hc'⟩ := hd
  refine ⟨c,hc',?_⟩
  simpa only [←q72,zero_add] using (hc.add hc').div_const 2

lemma q49
    (hsplit : ∀ k q r : ℕ, r < 2^k → weight (q*2^k+r) = weight q + weight r)
    (w0 : weight 0 = 0) (w1 : weight 1 = 1)
    (k h z y : ℕ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hs : |∑ t ∈ range (h+1), ((h.choose t:ℝ)/(2:ℝ)^h) *
      q7 (q9 (y+2*(weight z+t)))| ≤ δ) :
    |∑ b ∈ range (2^h), q27 k (weight z + weight b) y| ≤ (2^h:ℕ)*δ := by
  let g := fun t : ℕ => q7 (q9 (y+2*(weight z+t)))
  have he := q61 hsplit w0 w1 h g
  have hf : (∑ t ∈ range (h+1), (h.choose t:ℝ)*g t) =
      (2:ℝ)^h * ∑ t ∈ range (h+1), ((h.choose t:ℝ)/(2:ℝ)^h)*g t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    field_simp
  have hp : 0 ≤ (2:ℝ)^h := by positivity
  change |∑ b ∈ range (2^h), q64 (q21 k y) * g (weight b)| ≤ _
  rw [← Finset.mul_sum,he,hf,abs_mul,abs_mul,abs_of_nonneg hp]
  have hbound := mul_le_mul (q54 (q21 k y)) (mul_le_mul_of_nonneg_left hs hp)
    (mul_nonneg hp (abs_nonneg _)) zero_le_one
  simpa only [Nat.cast_pow,Nat.cast_ofNat,one_mul,g] using hbound

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 BinaryDiscrepancy BinarySmooth Filter Topology Finset

noncomputable def q19 (C : ℝ) (j : ℕ) :=
    (10*((j:ℝ)+1)^8+6)/(2:ℝ)^j + 2*(C*(j+1))/(j:ℝ)^2 + 1/(2:ℝ)^j

lemma q55 (C : ℝ) (hC : 0 ≤ C)
    (par : ∀ k a t : ℕ, a+2*t ≤ 2^(k+1) →
      |∑ u ∈ range t, q7 (q9 (a+2*u))| ≤ C*(k+1))
    (N M j : ℕ) (hN : 0 < N) (hM : ∀ n ≤ N, weight n ≤ M) (hj : 1 ≤ j)
    (hlow : 2*j^4 + 2*j + 1 ≤ M) (hupper : M ≤ (j+1)^8)
    (hpow : 2^(M-1) ≤ N) (hwide : 4*M+3 ≤ 2^j) :
    |(∑ n ∈ range N, q10 n)/(N:ℝ)| ≤ q19 C j := by
  let h := 2*j^4
  let K : ℝ := C*(j+1)
  let δ := 2*K/(j:ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have sm (z : ℕ) (hz : z < N/(2^h*2^j)) (y : ℕ) (hy : y < 2^j) :
      |∑ b ∈ range (2^h), q27 j (weight z + weight b) y| ≤ (2^h:ℕ)*δ := by
    have hzN : z ≤ N := hz.le.trans (Nat.div_le_self _ _)
    have hzt := hM z hzN
    apply q49 q16 (by rfl) (by decide) j h z y δ hd
    apply q38 j hj _ K hK
    intro t ht
    have hp : y+2*weight z+2*t ≤ 2^(j+1) := by rw [pow_succ]; dsimp [h] at *; omega
    simpa only [BinarySmooth.q8,Nat.mul_add,Nat.add_assoc] using par j (y+2*weight z) t hp
  have hraw := q79 j h M N δ hd hwide hM q16 q100 q76 (by rfl)
    (by simp [weight]) sm
  have hpN : (0:ℝ) < N := by exact_mod_cast hN
  have hpB : (0:ℝ) < (2:ℝ)^j := by positivity
  have hNpow : (2:ℕ)^(h+j+j) ≤ N := by
    apply le_trans _ hpow
    exact Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
  have hratio : (2:ℝ)^h * (2:ℝ)^j / N ≤ 1 / (2:ℝ)^j := by
    apply (div_le_div_iff₀ hpN hpB).mpr
    have re : (2:ℝ)^(h+j+j) ≤ N := by exact_mod_cast hNpow
    simpa only [pow_add,one_mul] using re
  have hMR : (M:ℝ) ≤ ((j:ℝ)+1)^8 := by exact_mod_cast hupper
  rw [abs_div, abs_of_pos hpN]
  calc
    _ ≤ ((N:ℝ) * ((10*M+6)/(2:ℝ)^j+δ) + (2:ℝ)^h*(2:ℝ)^j)/N :=
      div_le_div_of_nonneg_right hraw hpN.le
    _ = ((10*M+6)/(2:ℝ)^j+δ) + (2:ℝ)^h*(2:ℝ)^j/N := by field_simp
    _ ≤ _ := by
      unfold q19
      dsimp [δ,K]
      have hb : (10*(M:ℝ)+6)/(2:ℝ)^j ≤ (10*((j:ℝ)+1)^8+6)/(2:ℝ)^j :=
        div_le_div_of_nonneg_right (by linarith) hpB.le
      linarith

end JointBinary

namespace JointBinary
open BinarySmooth BinaryDiscrepancy OMA.S_oeis_a227359 Finset Filter Topology

lemma q73 (C : ℝ) : Tendsto (q19 C) atTop (𝓝 0) := by
  have hi : Tendsto (fun j : ℕ => 1/(2:ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2:ℝ)) (by norm_num))
  have ht := (((q20.const_mul 10).add (hi.const_mul 6)).add
    (q24.const_mul (2*C))).add hi
  simp only [mul_zero, add_zero] at ht
  apply ht.congr
  intro j
  unfold q19
  ring

lemma q74 : ∀ᶠ j : ℕ in atTop, 4*(j+1)^8+3 ≤ 2^j := by
  filter_upwards [q20.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)] with j hj
  have hp : (0:ℝ) < 2^j := by positivity
  have hs := (div_lt_iff₀ hp).mp hj
  have hu : 1 ≤ ((j:ℝ)+1)^8 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))])
  have hw : 4*((j:ℝ)+1)^8+3 ≤ (2:ℝ)^j := by linarith
  exact_mod_cast hw

lemma q67 : Tendsto (fun N : ℕ => Nat.log 2 N + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((2:ℕ)^b), eventually_gt_atTop (0:ℕ)] with N hN hp
  have hh := (Nat.le_log_iff_pow_le Nat.one_lt_two hp.ne').mpr hN
  exact hh.trans (Nat.le_succ _)

theorem q99 (C : ℝ) (hC : 0 ≤ C)
    (par : ∀ k a t : ℕ, a+2*t ≤ 2^(k+1) →
      |∑ u ∈ range t, q7 (q9 (a+2*u))| ≤ C*(k+1)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, q10 n)/(N:ℝ)) atTop (𝓝 0) := by
  let m := fun N : ℕ => Nat.log 2 N + 1
  let j := fun N : ℕ => q70 (m N)
  have hj : Tendsto j atTop atTop := q83.comp q67
  have hu := (q73 C).comp hj
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hu
  filter_upwards [eventually_gt_atTop (0:ℕ), hj.eventually_ge_atTop 2, hj.eventually q74]
    with N hN h2 hw
  have hs := q39 (m N)
  change j N ^ 8 ≤ m N ∧ m N < (j N+1)^8 at hs
  have hwide : 4*m N+3 ≤ 2^j N := by omega
  have hm (x : ℕ) (hx : x ≤ N) : weight x ≤ m N :=
    q69 (hx.trans_lt (Nat.lt_pow_succ_log_self (by decide) N))
  have hlow := (q78 h2).trans hs.1
  have hp : (2:ℕ)^(m N-1) ≤ N := by simpa [m] using Nat.pow_log_le_self 2 hN.ne'
  exact q55 C hC par N (m N) (j N) hN hm (by omega) (by omega) hs.2.le hp hwide

end JointBinary

namespace JointBinary
open OMA.S_oeis_a227359 BinaryDiscrepancy Finset Filter Topology

lemma q88 (k a L : ℕ) (hend : a+2*L ≤ 2^(k+1)) :
    |∑ t ∈ range L, q7 (q9 (a+2*t))| ≤ (8:ℝ)*(k+1) := by
  classical
  have eq (n : ℕ) : q7 (q9 n) = (if ¬ ∃ r : ℕ, r-w r = n then (2:ℝ) else 0) - 1 := by
    by_cases hp : ¬ ∃ r : ℕ, r-w r = n <;> norm_num [q7,q64,q9,q6,hp]
  simp_rw [eq]
  have h := q52 k a L (by simpa only [pow_succ,Nat.mul_comm] using hend)
  exact h.trans (by linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))])

theorem q44 :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, q10 n)/(N:ℝ)) atTop (𝓝 0) :=
  q99 8 (by norm_num) q88

end JointBinary


namespace BinaryComplement
open Finset Filter Topology OMA.S_oeis_a227359

noncomputable def q11 (N : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range N).image (fun n => n + weight n)) ∩ Finset.range N

open Classical in
lemma q50 (N : ℕ) :
    q11 N = (Finset.range N).filter (fun n => ¬ self n) := by
  classical
  ext n
  simp only [q11, Finset.mem_inter, Finset.mem_image, Finset.mem_range,
    Finset.mem_filter, self, not_not]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩, hn⟩
    exact ⟨hn, k, rfl⟩
  · rintro ⟨hn,k,hk⟩
    exact ⟨⟨k, by omega, hk⟩, hn⟩


open Classical in
lemma q75 (N : ℕ) :
    ((Finset.range N).filter self).card + (q11 N).card = N := by
  rw [q50]
  simpa using (Finset.card_filter_add_card_filter_not (s := Finset.range N) self)

open Classical in
lemma q89 (N : ℕ) (hN : N ≠ 0) :
    frequency self N = 1 - ((q11 N).card : ℝ) / N := by
  have hc := q75 N
  have hc' : (((Finset.range N).filter self).card : ℝ) + (q11 N).card = N := by
    exact_mod_cast hc
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  unfold frequency
  field_simp
  linarith

lemma q90 (d : ℝ)
    (hd : Tendsto (fun N : ℕ => ((q11 N).card : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (frequency self) atTop (𝓝 (1-d)) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      frequency self N = 1 - ((q11 N).card : ℝ) / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact q89 N (by omega)
  exact (tendsto_const_nhds.sub hd).congr' (heq.mono fun _ h => h.symm)
end BinaryComplement

theorem OMA.solution : type_of% @OMA.S_oeis_a227359.main := by
  obtain ⟨c,hc⟩ := BinaryDensity.q25 OMA.S_oeis_a227359.weight
    BinaryDiscrepancy.q91 BinaryDiscrepancy.q81 (by decide) BinaryDiscrepancy.q92
  have hd := BinaryComplement.q90 c (by simpa only [BinaryComplement.q11] using hc)
  exact JointBinary.q66 ⟨1-c,hd⟩ JointBinary.q44
