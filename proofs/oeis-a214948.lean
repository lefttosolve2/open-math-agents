import OMAStatements.S_oeis_a214948
open OMA.S_oeis_a214948
open scoped BigOperators
open Filter Finset
namespace A214948
def pc (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

def mult (n i : ℕ) : ℕ := ∑ p : Nat.Partition n, p.parts.count i

lemma part_le {n i : ℕ} (p : Nat.Partition n) (h : i ∈ p.parts) : i ≤ n :=
  p.parts_sum ▸ Multiset.le_sum_of_mem h

def addPart (n i : ℕ) (hi : 0 < i) (hin : i ≤ n)
    (p : Nat.Partition (n - i)) : Nat.Partition n :=
  ⟨i ::ₘ p.parts, by
    intro j hj
    rcases Multiset.mem_cons.mp hj with h | h
    · simpa [h] using hi
    · exact p.parts_pos h,
    by rw [Multiset.sum_cons, p.parts_sum]; omega⟩

def erasePart {n i : ℕ} (p : Nat.Partition n) (h : i ∈ p.parts) :
    Nat.Partition (n - i) :=
  ⟨p.parts.erase i, fun hj => p.parts_pos (Multiset.mem_of_mem_erase hj), by
    have hh := congrArg Multiset.sum (Multiset.cons_erase h)
    rw [Multiset.sum_cons, p.parts_sum] at hh
    omega⟩

lemma mult_zero (n : ℕ) : mult n 0 = 0 := by
  unfold mult
  apply Finset.sum_eq_zero
  intro p _
  rw [Multiset.count_eq_zero]
  intro h
  exact Nat.lt_irrefl 0 (p.parts_pos h)

lemma mult_out {n i : ℕ} (h : n < i) : mult n i = 0 := by
  unfold mult
  apply Finset.sum_eq_zero
  intro p _
  rw [Multiset.count_eq_zero]
  intro hm
  exact (not_le_of_gt h) (part_le p hm)

lemma mult_step {n i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    mult n i = pc (n - i) + mult (n - i) i := by
  classical
  have he : (∑ p : Nat.Partition (n - i), ((addPart n i hi hin p).parts.count i)) =
      ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => i ∈ p.parts),
        p.parts.count i := by
    apply Finset.sum_bij (fun p _ => addPart n i hi hin p)
    · intro p _
      simp [addPart]
    · intro p _ q _ h
      apply Nat.Partition.ext
      simpa [addPart] using congrArg (fun x : Nat.Partition n => x.parts) h
    · intro p hp
      have hh := (mem_filter.mp hp).2
      refine ⟨erasePart p hh, mem_univ _, Nat.Partition.ext ?_⟩
      exact Multiset.cons_erase hh
    · intros
      rfl
  have hf : (∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => i ∈ p.parts),
        p.parts.count i) = mult n i := by
    apply sum_subset (filter_subset _ _)
    intro p _ hp
    apply Multiset.count_eq_zero.mpr
    simpa using hp
  rw [← hf, ← he]
  simp [addPart, sum_add_distrib, mult, pc, add_comm]

lemma sum_by_count (s : Multiset ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, i < n) :
    (s.map f).sum = ∑ i ∈ range n, s.count i * f i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih (fun i hi => h i (by simp [hi]))]
    simp only [Multiset.count_cons, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    simp [h j (by simp), add_comm]

lemma weighted_pc (n : ℕ) :
    n * pc n = ∑ i ∈ range (n + 1), mult n i * i := by
  classical
  unfold mult pc
  simp only [sum_mul]
  rw [sum_comm]
  have hs (p : Nat.Partition n) : (∑ i ∈ range (n + 1), p.parts.count i * i) = n := by
    have hh := sum_by_count p.parts id (n + 1) (fun i hi => Nat.lt_succ_of_le (part_le p hi))
    simpa [p.parts_sum] using hh.symm
  simp only [hs, sum_const, card_univ, nsmul_eq_mul]
  exact Nat.mul_comm _ _

lemma pc0 : pc 0 = 1 := by
  have h (p : Nat.Partition 0) : p = Nat.Partition.indiscrete 0 := by
    apply Nat.Partition.ext
    have hp : p.parts = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hn
      have := p.parts_pos hi
      have := part_le p hi
      omega
    simpa [Nat.Partition.indiscrete] using hp
  letI : Unique (Nat.Partition 0) := ⟨⟨Nat.Partition.indiscrete 0⟩, h⟩
  exact Fintype.card_unique

lemma a_step (n : ℕ) (h : 2 ≤ n) :
    a n = ∑ i ∈ range n, mult n i * a i := by
  classical
  conv_lhs => unfold a; rw [Nat.strongRec_eq]
  simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
  have hs (p : Nat.Partition n) :
      (p.parts.map (fun i => if i < n then a i else 0)).sum =
        ∑ i ∈ range n, p.parts.count i * a i := by
    rw [sum_by_count _ _ (n + 1) (fun i hi => Nat.lt_succ_of_le (part_le p hi))]
    rw [sum_range_succ, if_neg (lt_irrefl n), mul_zero, add_zero]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  change (∑ p ∈ univ.filter (fun p : Nat.Partition n => p.parts ≠ {n}),
    (p.parts.map (fun i => if i < n then a i else 0)).sum) = _
  rw [sum_subset (filter_subset _ _) (fun p _ hp => by
    have hp' : p.parts = {n} := by simpa using hp
    simp [hp'])]
  simp_rw [hs]
  unfold mult
  simp only [sum_mul]
  exact sum_comm

lemma a0 : a 0 = 0 := by rw [a, Nat.strongRec_eq]; rfl

lemma a1 : a 1 = 1 := by rw [a, Nat.strongRec_eq]; rfl
lemma mult_formula (n i : ℕ) (hi : 0 < i) :
    mult n i = ∑ j ∈ range (n / i), pc (n - (j + 1) * i) := by
  induction n using Nat.strongRec with
  | ind n ih =>
    by_cases h : i ≤ n
    · have hdiv : n / i = (n - i) / i + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel h]
        rw [Nat.add_div_right _ hi]
      rw [mult_step hi h, ih (n - i) (by omega), hdiv, sum_range_succ']
      rw [add_comm]
      congr 1
      · apply sum_congr rfl
        intro j _
        congr 1
        rw [show (j + 1 + 1) * i = (j + 1) * i + i by ring]
        omega
      · simp
    · rw [mult_out (by omega), Nat.div_eq_of_lt (by omega), sum_range_zero]

def finiteSum {R : Type*} [AddMonoid R] (n : ℕ) (f : ℕ → R) : R :=
  (List.ofFn (fun j : Fin n => f j.val)).sum

lemma finiteSum_eq {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    finiteSum n f = ∑ j ∈ range n, f j := by
  rw [finiteSum, List.sum_ofFn, Fin.sum_univ_eq_sum_range]

def counts : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292]

def tab (n : ℕ) : ℕ := counts.getD n 0

def tabWeight (n : ℕ) : ℕ :=
  finiteSum n fun i => (i + 1) * finiteSum (n / (i + 1))
    (fun j => tab (n - (j + 1) * (i + 1)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma tab_check : ∀ i : Fin 100, (i.val + 1) * tab (i.val + 1) = tabWeight (i.val + 1) := by
  decide +kernel

lemma pc_tab (n : ℕ) (hn : n ≤ 100) : pc n = tab n := by
  induction n using Nat.strongRec with
  | ind n ih =>
    cases n with
    | zero => rw [pc0]; rfl
    | succ n =>
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      rw [weighted_pc]
      have ht := tab_check ⟨n, by omega⟩
      change (n + 1) * tab (n + 1) = tabWeight (n + 1) at ht
      rw [ht, tabWeight, finiteSum_eq, sum_range_succ', mult_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      rw [mult_formula _ _ (by omega), finiteSum_eq, mul_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      apply ih <;> have : 0 < (j + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega) <;> omega

lemma mult_bound_aux (n i : ℕ) (hi : 0 < i)
    (h : ∀ k < n, pc k ≤ 2 ^ k) : mult n i ≤ 2 ^ (n - i + 1) := by
  induction n using Nat.strongRec with
  | ind n ih =>
    by_cases hh : i ≤ n
    · rw [mult_step hi hh]
      have hs := h (n - i) (by omega)
      by_cases hl : i ≤ n - i
      · have hb := ih (n - i) (by omega) (fun k hk => h k (by omega))
        have hm : 2 ^ (n - i - i + 1) ≤ (2 : ℕ) ^ (n - i) := by
          exact Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ]
        omega
      · rw [mult_out (by omega), add_zero, pow_succ]
        omega
    · rw [mult_out (by omega)]
      exact Nat.zero_le _

lemma geom_weight (n : ℕ) :
    (∑ i ∈ range n, (i + 1) * (2 : ℕ) ^ (n - (i + 1))) + n + 2 =
      2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have he : (∑ i ∈ range n, (i + 1) * (2 : ℕ) ^ (n + 1 - (i + 1))) =
        (∑ i ∈ range n, (i + 1) * (2 : ℕ) ^ (n - (i + 1))) * 2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      rw [show n + 1 - (i + 1) = n - (i + 1) + 1 by omega, pow_succ, mul_assoc]
    rw [he, Nat.sub_self, pow_zero, mul_one, pow_succ]
    omega

lemma pc_bound (n : ℕ) : pc n ≤ 2 ^ n := by
  induction n using Nat.strongRec with
  | ind n ih =>
    by_cases hn : n < 4
    · rw [pc_tab n (by omega)]
      interval_cases n <;> decide
    · have hs : n * pc n ≤ 2 ^ (n + 2) := calc
        _ = ∑ i ∈ range n, mult n (i + 1) * (i + 1) := by
          rw [weighted_pc, sum_range_succ', mul_zero, add_zero]
        _ ≤ ∑ i ∈ range n, 2 ^ (n - (i + 1) + 1) * (i + 1) := by
          exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (mult_bound_aux n (i + 1) (by omega) ih)
        _ = (∑ i ∈ range n, (i + 1) * (2 : ℕ) ^ (n - (i + 1))) * 2 := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ ≤ 2 ^ (n + 2) := by
          have h := geom_weight n
          rw [pow_succ]
          omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      calc
        n * pc n ≤ 2 ^ (n + 2) := hs
        _ = 4 * 2 ^ n := by rw [pow_add]; ring
        _ ≤ n * 2 ^ n := Nat.mul_le_mul_right _ (by omega)

lemma mult_bound (n i : ℕ) (hi : 0 < i) : mult n i ≤ 2 ^ (n - i + 1) :=
  mult_bound_aux n i hi (fun k _ => pc_bound k)

lemma pc_pos (n : ℕ) : 0 < pc n := by
  letI : Nonempty (Nat.Partition n) := ⟨Nat.Partition.indiscrete n⟩
  exact Fintype.card_pos
def loQ : ℚ := 370599715800 / 1000000000000
def hiQ : ℚ := 370599715810 / 1000000000000
def lo : ℝ := loQ
def hi : ℝ := hiQ

lemma lo_pos : 0 < lo := by norm_num [lo, loQ]
lemma lo_le_hi : lo ≤ hi := by norm_num [lo, hi, loQ, hiQ]
lemma hi_le : hi ≤ 3 / 8 := by norm_num [hi, hiQ]

def mass (r : ℝ) (j : ℕ) : ℝ := (pc (j + 1) : ℝ) * r ^ (j + 1)

noncomputable def tail (r : ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, mass r (j + n)

lemma mass_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ mass r j := by
  unfold mass
  positivity

lemma mass_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (j : ℕ) :
    mass r j ≤ (3 / 4 : ℝ) ^ (j + 1) := by
  calc
    mass r j ≤ (2 : ℝ) ^ (j + 1) * r ^ (j + 1) := by
      unfold mass
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
      exact_mod_cast pc_bound (j + 1)
    _ = (2 * r) ^ (j + 1) := by rw [mul_pow]
    _ ≤ _ := by gcongr <;> linarith

lemma mass_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (n : ℕ) :
    Summable fun j : ℕ => mass r (j + n) := by
  apply Summable.of_nonneg_of_le (fun j => mass_nonneg h0 (j + n))
    (fun j => mass_bound h0 h1 (j + n))
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_right ((3 / 4 : ℝ) ^ (n + 1))
  simpa only [Nat.add_assoc, pow_add] using hg

lemma tail_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ tail r n :=
  tsum_nonneg fun j => mass_nonneg hr (j + n)

lemma tail_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (n : ℕ) :
    tail r n ≤ 4 * (3 / 4 : ℝ) ^ (n + 1) := by
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num : (3 / 4 : ℝ) < 1)
  unfold tail
  calc
    _ ≤ ∑' j : ℕ, (3 / 4 : ℝ) ^ (n + 1) * (3 / 4 : ℝ) ^ j := by
      apply Summable.tsum_le_tsum _ (mass_summable h0 h1 n) (hg.mul_left _)
      intro j
      rw [← pow_add, show n + 1 + j = j + n + 1 by omega]
      exact mass_bound h0 h1 _
    _ = _ := by
      rw [hg.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring

lemma tail_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (n : ℕ) :
    Summable fun j : ℕ => tail r (j + n) := by
  apply Summable.of_nonneg_of_le (fun j => tail_nonneg h0 (j + n))
    (fun j => tail_bound h0 h1 (j + n))
  simp_rw [Nat.add_assoc, pow_add, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_right _

lemma tail_split {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (n : ℕ) :
    (∑ j ∈ range n, mass r j) + tail r n = tail r 0 := by
  simpa [tail] using (mass_summable h0 h1 0).sum_add_tsum_nat_add n

lemma tail_step {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (n : ℕ) :
    mass r n + tail r (n + 1) = tail r n := by
  simpa [tail, Nat.add_right_comm, Nat.add_assoc] using (mass_summable h0 h1 n).sum_add_tsum_nat_add 1

def sample (x : ℚ) (n : ℕ) : ℚ := finiteSum n fun j => (tab (j + 1) : ℚ) * x ^ (j + 1)

lemma sample_real (x : ℚ) (n : ℕ) (hn : n ≤ 100) :
    (sample x n : ℝ) = ∑ j ∈ range n, mass (x : ℝ) j := by
  rw [sample, finiteSum_eq, Rat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [mass, pc_tab _ (by have := mem_range.mp hj; omega)]
  push_cast
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma lo_check : sample loQ 100 + 4 * (3 / 4 : ℚ) ^ 101 < 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma hi_check : 1 < sample hiQ 100 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma tail_check :
    (finiteSum 30 fun j => 1 - sample loQ (j + 1)) + 16 * (3 / 4 : ℚ) ^ 32 < 3 / 2 := by
  decide +kernel

lemma lo_sign : tail lo 0 < 1 := by
  have h : ((sample loQ 100 + 4 * (3 / 4 : ℚ) ^ 101 : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by
    exact_mod_cast lo_check
  push_cast at h
  rw [sample_real _ _ (by omega)] at h
  change (∑ j ∈ range 100, mass lo j) + _ < _ at h
  rw [← tail_split lo_pos.le (lo_le_hi.trans hi_le) 100]
  exact lt_of_le_of_lt (add_le_add (le_refl _) (tail_bound lo_pos.le (lo_le_hi.trans hi_le) 100)) h

lemma hi_sign : 1 < tail hi 0 := by
  have h : (1 : ℝ) < (sample hiQ 100 : ℝ) := by exact_mod_cast hi_check
  rw [sample_real _ _ (by omega)] at h
  change 1 < ∑ j ∈ range 100, mass hi j at h
  rw [← tail_split (lo_pos.le.trans lo_le_hi) hi_le 100]
  linarith [tail_nonneg (lo_pos.le.trans lo_le_hi) 100]

lemma root_exists : ∃ r ∈ Set.Icc lo hi, tail r 0 = 1 := by
  have hc : ContinuousOn (fun r : ℝ => tail r 0) (Set.Icc lo hi) := by
    simp only [tail, Nat.add_zero]
    apply continuousOn_tsum (u := fun j : ℕ => (3 / 4 : ℝ) ^ (j + 1))
    · intro j
      unfold mass
      fun_prop
    · simpa only [pow_succ] using
        (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
          (by norm_num : (3 / 4 : ℝ) < 1)).mul_right (3 / 4)
    · intro j r hr
      have h := lo_pos.le.trans hr.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg h j)]
      exact mass_bound h (hr.2.trans hi_le) j
  exact intermediate_value_Icc lo_le_hi hc ⟨lo_sign.le, hi_sign.le⟩

lemma tail_small {r : ℝ} (hr : r ∈ Set.Icc lo hi) (hroot : tail r 0 = 1) :
    (∑' j : ℕ, tail r (j + 1)) < 3 / 2 := by
  have h0 := lo_pos.le.trans hr.1
  have h1 := hr.2.trans hi_le
  have hfin : (∑ j ∈ range 30, tail r (j + 1)) ≤
      ∑ j ∈ range 30, (1 - (sample loQ (j + 1) : ℝ)) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    rw [sample_real _ _ (by omega)]
    have hs := tail_split h0 h1 (j + 1)
    have hle : (∑ i ∈ range (j + 1), mass lo i) ≤ ∑ i ∈ range (j + 1), mass r i := by
      apply sum_le_sum
      intro i _
      unfold mass
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo_pos.le hr.1 _) (by positivity)
    change tail r (j + 1) ≤ 1 - ∑ i ∈ range (j + 1), mass lo i
    linarith
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num : (3 / 4 : ℝ) < 1)
  have ht : (∑' j : ℕ, tail r (j + 30 + 1)) ≤ 16 * (3 / 4 : ℝ) ^ 32 := by
    calc
      _ ≤ ∑' j : ℕ, (4 * (3 / 4 : ℝ) ^ 32) * (3 / 4 : ℝ) ^ j := by
        apply Summable.tsum_le_tsum _ _ (hg.mul_left _)
        · intro j
          rw [mul_assoc, ← pow_add, show 32 + j = j + 30 + 1 + 1 by omega]
          exact tail_bound h0 h1 _
        · simpa only [Nat.add_assoc] using tail_summable h0 h1 31
      _ = _ := by
        rw [hg.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  have hnum : (∑ j ∈ range 30, (1 - (sample loQ (j + 1) : ℝ))) +
      16 * (3 / 4 : ℝ) ^ 32 < 3 / 2 := by
    have h : ((finiteSum 30 (fun j => 1 - sample loQ (j + 1)) +
        16 * (3 / 4 : ℚ) ^ 32 : ℚ) : ℝ) < ((3 / 2 : ℚ) : ℝ) := by
      exact_mod_cast tail_check
    rw [finiteSum_eq] at h
    push_cast at h
    exact h
  have he := (tail_summable h0 h1 1).sum_add_tsum_nat_add 30
  rw [← he]
  linarith

def exSample (x : ℚ) : ℚ := finiteSum 18 fun j => x ^ j / (j.factorial : ℚ)
def lowK : ℚ := 992632731 / 1000000000
def highK : ℚ := 992632732 / 1000000000
def errK : ℚ := 1 / 100000000000000

lemma exSample_err (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (exSample x : ℝ)| ≤ (errK : ℝ) := by
  rw [exSample, finiteSum_eq, Rat.cast_sum]
  push_cast
  apply (Real.exp_bound hx (n := 18) (by omega)).trans
  have hp : |(x : ℝ)| ^ 18 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have h := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (19 : ℝ) / (((18 : ℕ).factorial : ℝ) * 18) by positivity)
  norm_num [errK, Nat.factorial] at h ⊢
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma ex_lo_check : (exSample lowK + errK) * hiQ < 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma ex_hi_check : 1 < (exSample highK - errK) * loQ := by decide +kernel

lemma log_bounds {r : ℝ} (hr : r ∈ Set.Icc lo hi) :
    (0.992632731 : ℝ) ≤ - Real.log r ∧ - Real.log r < 0.992632732 := by
  have h0 := lo_pos.trans_le hr.1
  have hl := exSample_err lowK (by norm_num [lowK, abs_of_nonneg])
  have hu := exSample_err highK (by norm_num [highK, abs_of_nonneg])
  have hl' : ((exSample lowK : ℝ) + (errK : ℝ)) * hi < 1 := by
    unfold hi
    exact_mod_cast ex_lo_check
  have hu' : 1 < ((exSample highK : ℝ) - (errK : ℝ)) * lo := by
    unfold lo
    exact_mod_cast ex_hi_check
  have hle : Real.exp (lowK : ℝ) * r < 1 := by
    apply lt_of_le_of_lt _ hl'
    exact (mul_le_mul_of_nonneg_left hr.2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hl).2]) (lo_pos.le.trans lo_le_hi))
  have hgt : 1 < Real.exp (highK : ℝ) * r := by
    apply hu'.trans_le
    exact (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hu).1]) lo_pos.le).trans
      (mul_le_mul_of_nonneg_left hr.1 (Real.exp_pos _).le)
  constructor
  · apply (Real.exp_le_exp).mp
    rw [Real.exp_neg, Real.exp_log h0]
    rw [← show (lowK : ℝ) = 0.992632731 by norm_num [lowK], ← one_div]
    exact (le_div_iff₀ h0).mpr hle.le
  · apply (Real.exp_lt_exp).mp
    rw [Real.exp_neg, Real.exp_log h0]
    rw [← show (highK : ℝ) = 0.992632732 by norm_num [highK], ← one_div]
    exact (div_lt_iff₀ h0).mpr hgt
def w (r : ℝ) (n : ℕ) : ℝ := (a n : ℝ) * r ^ n

lemma w_zero (r : ℝ) : w r 0 = 0 := by simp [w, a0]

lemma w_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ w r n := by
  unfold w
  positivity

def beta (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n = 0 then r else
      ∑ i ∈ range n, (mult (n - i) (i + 1) : ℝ) * r ^ (n - i) * w r (i + 1)

lemma beta_one (r : ℝ) : beta r 1 = r := by simp [beta]

lemma beta_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ beta r n := by
  cases n with
  | zero => simp [beta]
  | succ n =>
    rw [beta]
    split
    · exact hr
    · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (w_nonneg hr _)

lemma w_recur (r : ℝ) (n : ℕ) :
    w r (n + 1) = (∑ j ∈ range (n + 1), mass r j * w r (n - j)) + beta r (n + 1) := by
  cases n with
  | zero => simp [w, a0, a1, beta]
  | succ m =>
    have hn : m + 1 ≠ 0 := by omega
    let n := m + 1
    change w r (n + 1) = (∑ j ∈ range (n + 1), mass r j * w r (n - j)) + beta r (n + 1)
    rw [sum_range_succ, Nat.sub_self, w_zero, mul_zero, add_zero]
    rw [← sum_range_reflect (fun j => mass r j * w r (n - j)) n]
    have hs : (∑ j ∈ range n, mass r (n - 1 - j) * w r (n - (n - 1 - j))) =
        ∑ i ∈ range n, mass r (n - 1 - i) * w r (i + 1) := by
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      rw [show n - (n - 1 - i) = i + 1 by omega]
    rw [hs, beta, if_neg hn, ← sum_add_distrib]
    conv_lhs =>
      unfold w
      rw [a_step (n + 1) (by omega), sum_range_succ', mult_zero, zero_mul, add_zero,
        Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    have he : n + 1 - (i + 1) = n - i := by omega
    have hp : n - 1 - i + 1 = n - i := by omega
    have hf : n + 1 = (n - i) + (i + 1) := by omega
    rw [mult_step (by omega) (by omega), he, Nat.cast_mul, Nat.cast_add, mass, hp, w]
    conv_lhs => rw [hf, pow_add]
    ring

def total (r : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), beta r i

noncomputable def weighted (r : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), tail r j * w r (n - j)

lemma weighted_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (hr : tail r 0 = 1) (n : ℕ) :
    weighted r n = total r n := by
  induction n with
  | zero => simp [weighted, total, beta, w_zero]
  | succ n ih =>
    unfold weighted at *
    rw [sum_range_succ' (fun j => tail r j * w r (n + 1 - j)) (n + 1),
      Nat.sub_zero, hr, one_mul, w_recur r n]
    rw [show total r (n + 1) = total r n + beta r (n + 1) by
      unfold total
      exact sum_range_succ _ (n + 1), ← ih]
    have hs :
        (∑ x ∈ range (n + 1), tail r (x + 1) * w r (n + 1 - (x + 1))) =
        ∑ x ∈ range (n + 1), tail r (x + 1) * w r (n - x) := by
      apply sum_congr rfl
      intro x _
      rw [Nat.add_sub_add_right]
    rw [hs]
    calc
      _ = (∑ x ∈ range (n + 1), (tail r (x + 1) + mass r x) * w r (n - x)) +
          beta r (n + 1) := by simp only [add_mul, sum_add_distrib]; ring
      _ = _ := by simp_rw [add_comm (tail r (_ + 1)) (mass r _), tail_step h0 h1]

lemma w_le_total {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (hr : tail r 0 = 1) (n : ℕ) :
    w r n ≤ total r n := by
  rw [← weighted_eq h0 h1 hr, weighted, sum_range_succ' (fun j => tail r j * w r (n - j)) n,
    Nat.sub_zero, hr, one_mul]
  have h : 0 ≤ ∑ j ∈ range n, tail r (j + 1) * w r (n - (j + 1)) :=
    sum_nonneg fun j _ => mul_nonneg (tail_nonneg h0 _) (w_nonneg h0 _)
  linarith

lemma total_mono {r : ℝ} (hr : 0 ≤ r) : Monotone (total r) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold total
  rw [sum_range_succ (beta r) (n + 1)]
  linarith [beta_nonneg hr (n + 1)]

noncomputable def eps (n : ℕ) : ℝ := (2 : ℝ) * n * (9 / 10 : ℝ) ^ (n + 1)

lemma eps_nonneg (n : ℕ) : 0 ≤ eps n := by unfold eps; positivity

lemma eps_summable : Summable eps := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (9 / 10 : ℝ)) (by norm_num [Real.norm_eq_abs])
  have he (n : ℕ) : eps n = (2 * (9 / 10 : ℝ)) * ((n : ℝ) ^ 1 * (9 / 10 : ℝ) ^ n) := by
    simp [eps, pow_succ]
    ring
  simpa only [← he] using h.mul_left (2 * (9 / 10 : ℝ))

lemma beta_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (hr : tail r 0 = 1)
    (n : ℕ) (hn : n ≠ 0) : beta r (n + 1) ≤ eps n * total r n := by
  rw [beta, if_neg hn]
  have hcoef (i : ℕ) : (mult (n - i) (i + 1) : ℝ) * r ^ (n - i) ≤
      2 * (9 / 10 : ℝ) ^ (n + 1) := by
    by_cases h : i + 1 ≤ n - i
    · calc
        _ ≤ ((2 : ℝ) ^ (n - i + 1)) * r ^ (n - i) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
          have hh := mult_bound (n - i) (i + 1) (by omega)
          have hh' : (2 : ℕ) ^ (n - i - (i + 1) + 1) ≤ 2 ^ (n - i + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast hh.trans hh'
        _ = 2 * (2 * r) ^ (n - i) := by rw [pow_succ, mul_pow]; ring
        _ ≤ 2 * ((9 / 10 : ℝ) ^ 2) ^ (n - i) := by gcongr <;> linarith
        _ = 2 * (9 / 10 : ℝ) ^ (2 * (n - i)) := by rw [pow_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · rw [mult_out (by omega), Nat.cast_zero, zero_mul]
      positivity
  calc
    _ ≤ ∑ i ∈ range n, 2 * (9 / 10 : ℝ) ^ (n + 1) * total r n := by
      apply sum_le_sum
      intro i hi
      have him := mem_range.mp hi
      apply mul_le_mul (hcoef i) _ (w_nonneg h0 _) (by positivity)
      exact (w_le_total h0 h1 hr (i + 1)).trans (total_mono h0 (by omega))
    _ = _ := by simp [eps]; ring

lemma total_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (hr : tail r 0 = 1)
    (n : ℕ) : total r (n + 1) ≤ r * Real.exp (∑ j ∈ range n, eps (j + 1)) := by
  induction n with
  | zero => simp [total, beta, sum_range_succ]
  | succ n ih =>
    have hp : 0 ≤ total r (n + 1) := sum_nonneg fun i _ => beta_nonneg h0 i
    have he : 1 + eps (n + 1) ≤ Real.exp (eps (n + 1)) := by
      linarith [Real.add_one_le_exp (eps (n + 1))]
    rw [sum_range_succ, Real.exp_add, ← mul_assoc]
    calc
      total r (n + 2) = total r (n + 1) + beta r (n + 2) := by
        unfold total
        rw [sum_range_succ]
      _ ≤ (1 + eps (n + 1)) * total r (n + 1) := by
        linarith [beta_le h0 h1 hr (n + 1) (by omega)]
      _ ≤ Real.exp (eps (n + 1)) * total r (n + 1) := mul_le_mul_of_nonneg_right he hp
      _ ≤ _ := by rw [mul_comm (Real.exp (eps (n + 1)))]; gcongr

lemma beta_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 3 / 8) (hr : tail r 0 = 1) :
    Summable (beta r) := by
  have he : Summable fun j : ℕ => eps (j + 1) := eps_summable.comp_injective (by
    intro x y h
    change x + 1 = y + 1 at h
    omega)
  have hb (n : ℕ) : total r n ≤ r * Real.exp (∑' j : ℕ, eps (j + 1)) := by
    cases n with
    | zero => simp only [total, zero_add, sum_range_one, beta]; positivity
    | succ n =>
      apply (total_bound h0 h1 hr n).trans
      gcongr
      exact he.sum_le_tsum _ (fun j _ => eps_nonneg _) 
  refine (summable_nat_add_iff 2).mp ?_
  apply Summable.of_nonneg_of_le (fun j : ℕ => beta_nonneg h0 (j + 2))
    (fun j => ?_) (he.mul_right (r * Real.exp (∑' j : ℕ, eps (j + 1))))
  exact (beta_le h0 h1 hr (j + 1) (by omega)).trans
    (mul_le_mul_of_nonneg_left (hb _) (eps_nonneg _))
lemma contraction_limit (u d c : ℕ → ℝ) (B : ℝ)
    (hb : ∀ n, |u n| ≤ B) (hc : Summable (fun n => |c n|))
    (hk : (∑' n : ℕ, |c n|) < 1)
    (hd : Tendsto d atTop (nhds 0))
    (he : ∀ n, u (n + 1) = d n - ∑ j ∈ range (n + 1), c j * u (n - j)) :
    Tendsto u atTop (nhds 0) := by
  let C := ∑' n : ℕ, |c n|
  let L := limsup (fun n => |u n|) atTop
  have hC : 0 ≤ C := tsum_nonneg fun j => abs_nonneg _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hub : IsBoundedUnder (· ≤ ·) atTop (fun n => |u n|) := isBoundedUnder_of ⟨B, hb⟩
  have huc : IsCoboundedUnder (· ≤ ·) atTop (fun n => |u n|) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n => abs_nonneg (u n))
  have hL : 0 ≤ L := by
    apply le_limsup_of_le hub
    intro x hx
    obtain ⟨n, hn⟩ := hx.exists
    exact (abs_nonneg _).trans hn
  have lim_bound (η : ℝ) (hη : 0 < η) : L ≤ C * (L + η) + 2 * η := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (show L < L + η by linarith) hub)
    obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp hd η hη
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hc.tendsto_sum_tsum_nat (η / (B + 1))
      (div_pos hη (by linarith))
    let P := ∑ j ∈ range J, |c j|
    have hp : P ≤ C := hc.sum_le_tsum _ (fun j _ => abs_nonneg _)
    have htail : (C - P) * B ≤ η := by
      have hh := hJ J le_rfl
      change dist P C < η / (B + 1) at hh
      rw [Real.dist_eq, abs_lt] at hh
      have h := (le_div_iff₀ (show 0 < B + 1 by linarith)).mp
        (show C - P ≤ η / (B + 1) by linarith [hh.1])
      nlinarith
    have help (n : ℕ) (hn : N + D + J ≤ n) : |u (n + 1)| ≤ C * (L + η) + 2 * η := by
      have hs : (∑ j ∈ range (n + 1), |c j| * |u (n - j)|) ≤ C * (L + η) + η := by
        have hnj : n + 1 = J + (n + 1 - J) := by omega
        rw [show range (n + 1) = range (J + (n + 1 - J)) by rw [← hnj], sum_range_add]
        have hfirst : (∑ j ∈ range J, |c j| * |u (n - j)|) ≤ C * (L + η) := by
          calc
            _ ≤ ∑ j ∈ range J, |c j| * (L + η) := by
              apply sum_le_sum
              intro j hj
              have hj' := mem_range.mp hj
              exact mul_le_mul_of_nonneg_left (hN (n - j) (by omega)).le (abs_nonneg _)
            _ = P * (L + η) := by dsimp [P]; rw [sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hp (by linarith)
        have hrest : (∑ j ∈ range (n + 1 - J), |c (J + j)| * |u (n - (J + j))|) ≤ η := by
          have hr : (∑ j ∈ range (n + 1 - J), |c (J + j)|) ≤ C - P := by
            have hh := hc.sum_le_tsum (range (J + (n + 1 - J))) (fun j _ => abs_nonneg (c j))
            rw [sum_range_add] at hh
            change P + _ ≤ C at hh
            linarith
          calc
            _ ≤ ∑ j ∈ range (n + 1 - J), |c (J + j)| * B := by
              exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
            _ ≤ (C - P) * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hr hB
            _ ≤ η := htail
        linarith
      have hv := hD n (by omega)
      rw [Real.dist_eq, sub_zero] at hv
      rw [he n]
      calc
        _ ≤ |d n| + |∑ j ∈ range (n + 1), c j * u (n - j)| := by
          simpa using abs_sub_le (d n) 0 (∑ j ∈ range (n + 1), c j * u (n - j))
        _ ≤ |d n| + ∑ j ∈ range (n + 1), |c j| * |u (n - j)| := by
          gcongr
          simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => c j * u (n - j)) (range (n + 1))
        _ ≤ _ := by linarith
    apply limsup_le_of_le huc
    apply eventually_atTop.mpr
    refine ⟨N + D + J + 1, fun n hn => ?_⟩
    have hh := help (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hh
    exact hh
  have hzero : L = 0 := by
    by_contra hn
    have hl : 0 < L := lt_of_le_of_ne hL (Ne.symm hn)
    have hC' : C < 1 := hk
    let η := (1 - C) * L / 4
    have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr hC') hl) (by norm_num)
    have hh := lim_bound η hη
    have hm : C * η ≤ η := by simpa using mul_le_mul_of_nonneg_right hC'.le hη.le
    dsimp [η] at hh hm hη
    nlinarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (show L < ε by rwa [hzero]) hub)
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
lemma w_limit {r : ℝ} (hr : r ∈ Set.Icc lo hi) (hroot : tail r 0 = 1) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (w r) atTop (nhds L) := by
  have hp := lo_pos.trans_le hr.1
  have h0 := hp.le
  have h1 := hr.2.trans hi_le
  have hb := beta_summable h0 h1 hroot
  have hq : Summable (tail r) := by simpa using tail_summable h0 h1 0
  have hq1 := tail_summable h0 h1 1
  let T := ∑' n : ℕ, beta r n
  let Q := ∑' n : ℕ, tail r n
  have hT : 0 < T := by
    have hh := hb.sum_le_tsum {1} (fun n _ => beta_nonneg h0 n)
    rw [sum_singleton, beta_one] at hh
    exact hp.trans_le hh
  have hQ : 0 < Q := by
    have hh : 0 ≤ ∑' n : ℕ, tail r (n + 1) := tsum_nonneg fun n => tail_nonneg h0 _
    dsimp [Q]
    rw [hq.tsum_eq_zero_add, hroot]
    linarith
  let L := T / Q
  refine ⟨L, div_pos hT hQ, ?_⟩
  let c (n : ℕ) := tail r (n + 1) - (1 / 2 : ℝ) * tail r n
  have hc : Summable c := hq1.sub (hq.mul_left _)
  have hcabs := hc.abs
  have hc_le (n : ℕ) : |c n| ≤ (1 / 2 : ℝ) * tail r n := by
    have h := tail_step h0 h1 n
    have hm := mass_nonneg h0 n
    have ht := tail_nonneg h0 (n + 1)
    dsimp [c]
    rw [abs_le]
    constructor <;> linarith
  have hc0 : |c 0| ≤ 1 / 4 := by
    have hm : mass r 0 = r := by
      have hh : pc 1 = 1 := (pc_tab 1 (by omega)).trans (by rfl)
      simp [mass, hh]
    have ht := tail_step h0 h1 0
    rw [hroot, hm] at ht
    have hl : (1 / 4 : ℝ) ≤ lo := by norm_num [lo, loQ]
    dsimp [c]
    rw [hroot, abs_le]
    constructor <;> linarith [hl.trans hr.1]
  have hK : (∑' n : ℕ, |c n|) < 1 := by
    rw [hcabs.tsum_eq_zero_add]
    have hca : Summable (fun n : ℕ => |c (n + 1)|) := (summable_nat_add_iff 1).2 hcabs
    have he := Summable.tsum_le_tsum (fun n => hc_le (n + 1)) hca (hq1.mul_left (1 / 2))
    rw [hq1.tsum_mul_left] at he
    linarith [tail_small hr hroot]
  have hcsum : (∑' n : ℕ, c n) = Q - 1 - (1 / 2 : ℝ) * Q := by
    have hh : Q = 1 + ∑' n : ℕ, tail r (n + 1) := by
      dsimp [Q]
      rw [hq.tsum_eq_zero_add, hroot]
    have ht := hq1.tsum_sub (hq.mul_left (1 / 2 : ℝ))
    rw [hq.tsum_mul_left] at ht
    change (∑' n : ℕ, c n) = (∑' n : ℕ, tail r (n + 1)) - (1 / 2 : ℝ) * Q at ht
    linarith
  have htot : Tendsto (total r) atTop (nhds T) :=
    hb.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hwstep (n : ℕ) :
      total r (n + 1) - (1 / 2 : ℝ) * total r n =
        w r (n + 1) + ∑ j ∈ range (n + 1), c j * w r (n - j) := by
    rw [← weighted_eq h0 h1 hroot (n + 1), ← weighted_eq h0 h1 hroot n]
    simp only [weighted]
    rw [sum_range_succ' (fun j => tail r j * w r (n + 1 - j)) (n + 1), Nat.sub_zero,
      hroot, one_mul, mul_sum]
    simp only [c, sub_mul, mul_assoc, sum_sub_distrib, Nat.add_sub_add_right]
    ring
  let d (n : ℕ) :=
    total r (n + 1) - (1 / 2 : ℝ) * total r n - L * (1 + ∑ j ∈ range (n + 1), c j)
  have hd : Tendsto d atTop (nhds 0) := by
    have ht := (htot.comp (tendsto_add_atTop_nat 1)).sub (htot.const_mul (1 / 2 : ℝ))
    have htc := hc.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have htc' := (hconst.add htc).const_mul L
    have hlim : T - (1 / 2 : ℝ) * T - L * (1 + ∑' j : ℕ, c j) = 0 := by
      rw [hcsum]
      dsimp [L]
      field_simp
      ring
    simpa only [hlim, d, Function.comp_apply] using ht.sub htc'
  let u (n : ℕ) := w r n - L
  have hu (n : ℕ) : |u n| ≤ T + |L| := by
    have hh := hb.sum_le_tsum (range (n + 1)) (fun j _ => beta_nonneg h0 j)
    change total r n ≤ T at hh
    change |w r n - L| ≤ T + |L|
    calc
      _ ≤ |w r n| + |L| := by simpa using abs_sub_le (w r n) 0 L
      _ ≤ _ := by
        rw [abs_of_nonneg (w_nonneg h0 _)]
        exact add_le_add (le_trans (w_le_total h0 h1 hroot n) hh) le_rfl
  have he (n : ℕ) :
      u (n + 1) = d n - ∑ j ∈ range (n + 1), c j * u (n - j) := by
    simp only [u, d, hwstep, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have hf := contraction_limit u d c (T + |L|) hu hcabs hK hd he
  have hconst : Tendsto (fun _ : ℕ => L) atTop (nhds L) := tendsto_const_nhds
  have ht := hf.add hconst
  simpa only [u, sub_add_cancel, zero_add] using ht

end A214948

theorem OMA.solution : type_of% @OMA.S_oeis_a214948.main := by
  open A214948 in
  obtain ⟨r, hr, hroot⟩ := root_exists
  have h0 := lo_pos.trans_le hr.1
  have hb := log_bounds hr
  refine ⟨- Real.log r, hb.1, hb.2, ?_⟩
  obtain ⟨L, hL, hw⟩ := w_limit hr hroot
  have hstep : Tendsto (fun n => w r (n + 1)) atTop (nhds L) :=
    hw.comp (tendsto_add_atTop_nat 1)
  have ht := (hstep.div hw hL.ne').const_mul r⁻¹
  rw [div_self hL.ne', mul_one] at ht
  rw [Real.exp_neg, Real.exp_log h0]
  apply ht.congr
  intro n
  change r⁻¹ * (w r (n + 1) / w r n) = (a (n + 1) : ℝ) / (a n : ℝ)
  by_cases hn : a n = 0
  · simp [w, hn]
  · have hn' : (a n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [w, pow_succ]
    field_simp [h0.ne', pow_ne_zero _ h0.ne', hn']
