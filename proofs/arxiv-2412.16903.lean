import OMAStatements.S_arxiv_2412_16903

namespace OMA.X_arxiv_2412_16903
open OMA.S_arxiv_2412_16903

variable (S : Set ℕ)

lemma mul_add_l (u v w : ℕ+ →₀ ℤ) : mul S (u + v) w = mul S u w + mul S v w := by
  unfold mul
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a1 a2
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro t _
    rw [add_mul, add_smul]

lemma mul_add_r (u v w : ℕ+ →₀ ℤ) : mul S u (v + w) = mul S u v + mul S u w := by
  unfold mul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro s _
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t b1 b2; rw [mul_add, add_smul]

lemma mul_smul_l (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S (k • u) v = k • mul S u v := by
  unfold mul
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro s _
    rw [Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro t _
    rw [smul_smul, smul_eq_mul, mul_assoc]
  · intro s; simp

lemma mul_smul_r (k : ℤ) (u v : ℕ+ →₀ ℤ) : mul S u (k • v) = k • mul S u v := by
  unfold mul
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro s _
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.smul_sum]
    apply Finsupp.sum_congr
    intro t _
    rw [smul_smul]; congr 1; ring
  · intro t; simp

lemma mul_nsmul_r (k : ℕ) (u v : ℕ+ →₀ ℤ) : mul S u (k • v) = k • mul S u v := by
  rw [← Nat.cast_smul_eq_nsmul ℤ k v, mul_smul_r, Nat.cast_smul_eq_nsmul]

lemma mul_nsmul_l (k : ℕ) (u v : ℕ+ →₀ ℤ) : mul S (k • u) v = k • mul S u v := by
  rw [← Nat.cast_smul_eq_nsmul ℤ k u, mul_smul_l, Nat.cast_smul_eq_nsmul]

lemma mul_zero_l (v : ℕ+ →₀ ℤ) : mul S 0 v = 0 := by
  unfold mul; simp

lemma mul_zero_r (v : ℕ+ →₀ ℤ) : mul S v 0 = 0 := by
  unfold mul; simp

lemma mul_single (s t : ℕ+) (a b : ℤ) :
    mul S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  unfold mul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp


lemma x_zero : x 0 = 0 := by simp [x]

lemma x_pnat (s : ℕ+) : x (s : ℕ) = Finsupp.single s 1 := by
  simp [x]

lemma single_eq (s : ℕ+) (a : ℤ) : Finsupp.single s a = a • x (s : ℕ) := by
  rw [x_pnat, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma mxx_ne (m n : ℕ) (h : m ≠ n) : mul S (x m) (x n) = 2 • x (min m n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [x_zero, mul_zero_l]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [x_zero, mul_zero_r]
  have e1 : x m = Finsupp.single m.toPNat' 1 := by simp [x, hm]
  have e2 : x n = Finsupp.single n.toPNat' 1 := by simp [x, hn]
  rw [e1, e2, mul_single, bp]
  have c1 : ((m.toPNat' : ℕ+) : ℕ) = m := by simp [Nat.toPNat'_coe, hm]
  have c2 : ((n.toPNat' : ℕ+) : ℕ) = n := by simp [Nat.toPNat'_coe, hn]
  rw [c1, c2, if_neg h]; simp

lemma mxx_in (m : ℕ) (hm : 0 < m) (h : m ∈ S) : mul S (x m) (x m) = x (m - 1) + x (m + 1) := by
  have e1 : x m = Finsupp.single m.toPNat' 1 := by simp [x, hm]
  rw [e1, mul_single, bp]
  have c1 : ((m.toPNat' : ℕ+) : ℕ) = m := by simp [Nat.toPNat'_coe, hm]
  rw [c1, if_pos rfl, if_pos h]; simp

lemma mxx_nin (m : ℕ) (h : m ∉ S) : mul S (x m) (x m) = 2 • x m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [x_zero, mul_zero_l]
  have e1 : x m = Finsupp.single m.toPNat' 1 := by simp [x, hm]
  rw [e1, mul_single, bp]
  have c1 : ((m.toPNat' : ℕ+) : ℕ) = m := by simp [Nat.toPNat'_coe, hm]
  rw [c1, if_pos rfl, if_neg h]; simp [e1]

lemma keyQ (hS : ∀ n, n ∈ S → n + 1 ∉ S) (s t : ℕ) (hs : 0 < s) (hst : s ≠ t) :
    mul S (mul S (x s) (x s)) (x t) = mul S (x s) (mul S (x s) (x t)) := by
  rw [mxx_ne S s t hst, mul_nsmul_r]
  by_cases hsS : s ∈ S
  · rw [mxx_in S s hs hsS, mul_add_l]
    rcases lt_or_gt_of_ne hst with h | h
    · -- s < t
      rw [min_eq_left h.le, mxx_in S s hs hsS, mxx_ne S (s - 1) t (by omega),
        min_eq_left (by omega)]
      by_cases ht : t = s + 1
      · subst ht
        rw [mxx_nin S (s + 1) (hS s hsS), smul_add]
      · rw [mxx_ne S (s + 1) t (by omega), min_eq_left (by omega), smul_add]
    · -- t < s
      rw [min_eq_right h.le, mxx_ne S s t hst, min_eq_right h.le,
        mxx_ne S (s + 1) t (by omega), min_eq_right (by omega)]
      by_cases ht : t = s - 1
      · subst ht
        have : s - 1 ∉ S := by
          intro h1; have := hS (s - 1) h1; rw [Nat.sub_add_cancel hs] at this; exact this hsS
        rw [mxx_nin S (s - 1) this, smul_smul, ← add_smul]; norm_num
      · rw [mxx_ne S (s - 1) t (by omega), min_eq_right (by omega), smul_smul, ← add_smul]; norm_num
  · rw [mxx_nin S s hsS, mul_nsmul_l]
    rcases lt_or_gt_of_ne hst with h | h
    · rw [min_eq_left h.le, mxx_nin S s hsS, mxx_ne S s t hst, min_eq_left h.le]
    · rw [min_eq_right h.le]

lemma bp_comm (s t : ℕ+) : bp S s t = bp S t s := by
  unfold bp
  by_cases h : (s : ℕ) = t
  · have : s = t := PNat.coe_injective h
    subst this; rfl
  · rw [if_neg h, if_neg (Ne.symm h), min_comm]

lemma mul_comm' (u v : ℕ+ →₀ ℤ) : mul S u v = mul S v u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [mul_zero_l, mul_zero_r]
  | add a b ha hb => rw [mul_add_l, mul_add_r, ha, hb]
  | single s a =>
    induction v using Finsupp.induction_linear with
    | zero => rw [mul_zero_l, mul_zero_r]
    | add c d hc hd => rw [mul_add_l, mul_add_r, hc, hd]
    | single t b => rw [mul_single, mul_single, bp_comm, mul_comm]


lemma assoc_x (hS : ∀ n, n ∈ S → n + 1 ∉ S) (m n p : ℕ) :
    mul S (mul S (x m) (x n)) (x p) = mul S (x m) (mul S (x n) (x p)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [x_zero, mul_zero_l]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [x_zero, mul_zero_l, mul_zero_r]
  by_cases h1 : m = n
  · subst h1
    by_cases h2 : m = p
    · subst h2; rw [mul_comm' S (x m) (mul S (x m) (x m))]
    · exact keyQ S hS m p hm h2
  · by_cases h2 : n = p
    · subst h2
      rw [mul_comm' S (x m) (mul S (x n) (x n)), keyQ S hS n m hn (Ne.symm h1),
        mul_comm' S (mul S (x m) (x n)) (x n), mul_comm' S (x m) (x n)]
    · by_cases h3 : m = p
      · subst h3
        rw [mul_comm' S (mul S (x m) (x n)) (x m), mul_comm' S (x n) (x m)]
      · rw [mxx_ne S m n h1, mxx_ne S n p h2, mul_nsmul_l, mul_nsmul_r,
          mxx_ne S (min m n) p (by omega), mxx_ne S m (min n p) (by omega), min_assoc]

lemma assoc (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : ℕ+ →₀ ℤ) :
    mul S (mul S u v) w = mul S u (mul S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [mul_zero_l]
  | add a b ha hb => rw [mul_add_l, mul_add_l, mul_add_l, ha, hb]
  | single s a =>
    induction v using Finsupp.induction_linear with
    | zero => simp [mul_zero_l, mul_zero_r]
    | add c d hc hd => rw [mul_add_r, mul_add_l, mul_add_l, mul_add_r, hc, hd]
    | single t b =>
      induction w using Finsupp.induction_linear with
      | zero => simp [mul_zero_r]
      | add c d hc hd => rw [mul_add_r, mul_add_r, mul_add_r, hc, hd]
      | single r c =>
        rw [single_eq s a, single_eq t b, single_eq r c]
        simp only [mul_smul_l, mul_smul_r]
        rw [assoc_x S hS]

lemma x_nonneg (n : ℕ) (r : ℕ+) : 0 ≤ x n r := by
  unfold x; split_ifs
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · simp

lemma f_add (u v : ℕ+ →₀ ℤ) : f (u + v) = f u + f v := by
  unfold f
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a b; ring

lemma f_nsmul (k : ℕ) (u : ℕ+ →₀ ℤ) : f (k • u) = k * f u := by
  induction k with
  | zero => simp [f]
  | succ k ih => rw [succ_nsmul, f_add, ih]; push_cast; ring

lemma f_x (n : ℕ) : f (x n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [x_zero, f]
  simp [x, hn, f, Finsupp.sum_single_index, Nat.toPNat'_coe]

end OMA.X_arxiv_2412_16903

open OMA.S_arxiv_2412_16903 OMA.X_arxiv_2412_16903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := by
  intro S hS
  refine ⟨assoc S hS, mul_comm' S, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_single, one_mul, one_smul]
    unfold bp
    split_ifs
    · rw [Finsupp.add_apply]; exact add_nonneg (x_nonneg _ _) (x_nonneg _ _)
    · rw [Finsupp.smul_apply]; exact nsmul_nonneg (x_nonneg _ _) 2
    · rw [Finsupp.smul_apply]; exact nsmul_nonneg (x_nonneg _ _) 2
  · rw [mul_single, one_mul, one_smul, bp]
    simp [x]; rfl
  · intro s t
    rw [mul_single, one_mul, one_smul, bp]
    split_ifs with h1 h2
    · rw [f_add, f_x, f_x]
      have : (1 : ℕ) ≤ s := s.pos
      rw [← h1]; push_cast [this]; try omega
    · rw [f_nsmul, f_x, ← h1]; simp; try ring
    · rw [f_nsmul, f_x]; simp
