import OMAStatements.S_oeis_a286809
import Mathlib

/-!
Proof idea. After the initial 00, every iterate is a concatenation of the blocks 1 and 10, and on
blocks the mapping acts as the morphism tau: (1) -> (10)(1), (10) -> (10)(10) (`step_code`);
so iter k = 0 0 code (T k) with T (k+1) = (1) :: tau (T k) (`iter_eq`). Every block contains
exactly one 1, at its start, so the n-th 1 of the word sits at 3 + (length of the first n - 1
blocks) = 2n + 1 - f, where f is the number of blocks (1) among the first n - 1 blocks. Since
tau keeps the number of blocks (1) and T k has 2^k - 1 blocks, exactly k of them (1), we get
0 <= f <= log2(n - 1) + 1. Hence 2n - log2 n <= a(n) <= 2n + 1, which gives the limit 2 and,
for every n >= 1, a(n)/n < 4.
-/

namespace OMA.P286809

open OMA.S_oeis_a286809 Filter Topology

/-- Blocks: `false` is the block 1 and `true` the block 10. -/
def code : List Bool → List ℕ
  | [] => []
  | false :: t => 1 :: code t
  | true :: t => 1 :: 0 :: code t

/-- The mapping on blocks: (1) -> (10)(1), (10) -> (10)(10). -/
def tau : List Bool → List Bool
  | [] => []
  | false :: t => true :: false :: tau t
  | true :: t => true :: true :: tau t

lemma step_zero_code (c : List Bool) : step (0 :: code c) = 0 :: step (code c) := by
  cases c with
  | nil => rfl
  | cons b t => cases b <;> rfl

lemma step_code (c : List Bool) : step (code c) = code (tau c) := by
  induction c with
  | nil => rfl
  | cons b t ih =>
    cases b
    · show step (1 :: code t) = 1 :: 0 :: 1 :: code (tau t)
      rw [show step (1 :: code t) = 1 :: 0 :: 1 :: step (code t) from rfl, ih]
    · show step (1 :: 0 :: code t) = 1 :: 0 :: 1 :: 0 :: code (tau t)
      rw [show step (1 :: 0 :: code t) = 1 :: 0 :: 1 :: step (0 :: code t) from rfl,
        step_zero_code, ih]

/-- The block words of the iterates. -/
def T : ℕ → List Bool
  | 0 => []
  | k + 1 => false :: tau (T k)

lemma iter_eq (k : ℕ) : iter k = 0 :: 0 :: code (T k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (iter k) = 0 :: 0 :: 1 :: code (tau (T k))
    rw [ih, show step (0 :: 0 :: code (T k)) = 0 :: 0 :: 1 :: step (code (T k)) from rfl,
      step_code]

lemma tau_append (u v : List Bool) : tau (u ++ v) = tau u ++ tau v := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [tau, ih]

lemma code_append (u v : List Bool) : code (u ++ v) = code u ++ code v := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp [code, ih]

lemma T_prefix (k : ℕ) : T k <+: T (k + 1) := by
  induction k with
  | zero => exact List.nil_prefix
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨tau t, ?_⟩
    show false :: tau (T k) ++ tau t = false :: tau (T (k + 1))
    rw [← ht, tau_append]; rfl

lemma T_prefix_le {i K : ℕ} (h : i ≤ K) : T i <+: T K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (T_prefix K)

lemma length_tau (c : List Bool) : (tau c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons b t ih => cases b <;> simp [tau, ih] <;> ring

lemma length_T (k : ℕ) : (T k).length + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (tau (T k)).length + 1 + 1 = 2 ^ (k + 1)
    rw [length_tau, pow_succ]; omega

lemma count_false_tau (c : List Bool) : (tau c).count false = c.count false := by
  induction c with
  | nil => rfl
  | cons b t ih => cases b <;> simp [tau, ih]

lemma count_false_T (k : ℕ) : (T k).count false = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (false :: tau (T k)).count false = k + 1
    rw [List.count_cons_self, count_false_tau, ih]

lemma count_bool (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp <;> omega

lemma length_code (c : List Bool) : (code c).length = c.length + c.count true := by
  induction c with
  | nil => rfl
  | cons b t ih => cases b <;> simp [code, ih] <;> omega

lemma count_one_code (c : List Bool) : (code c).count 1 = c.length := by
  induction c with
  | nil => rfl
  | cons b t ih => cases b <;> simp [code, ih]

/-! ### Reading the infinite word -/

lemma iter_prefix_le {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  rw [iter_eq, iter_eq]
  obtain ⟨t, ht⟩ := T_prefix_le h
  exact ⟨code t, by rw [← ht, code_append]; simp⟩

lemma length_iter (k : ℕ) : 2 ^ k + 1 ≤ (iter k).length := by
  rw [iter_eq]
  simp only [List.length_cons, length_code]
  have := length_T k
  omega

lemma W_eq {i K : ℕ} (h : i < K) : W i = (iter K).getD i 0 := by
  unfold W
  obtain ⟨t, ht⟩ := iter_prefix_le (show i + 1 ≤ K by omega)
  have hlen : i < (iter (i + 1)).length := by
    have := length_iter (i + 1)
    have : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    omega
  rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma count_eq (K q : ℕ) (hq : q ≤ K) :
    Nat.count (fun i => W i = 1) q = ((iter K).take q).count 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.count_succ, ih (by omega)]
    have hW := W_eq (i := q) (K := K) (by omega)
    have hlen : q < (iter K).length := by
      have := length_iter K
      have : K < 2 ^ K := Nat.lt_two_pow_self
      omega
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hlen]
    have hg : (iter K).getD q 0 = (iter K)[q] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    by_cases h1 : (iter K)[q] = 1
    · have : W q = 1 := by rw [hW, hg, h1]
      simp [this, h1]
    · have : W q ≠ 1 := by rw [hW, hg]; exact h1
      simp [this, h1]

/-- The position (from 0) of the 1 starting block j. -/
def q (j : ℕ) : ℕ := 2 + (code ((T (2 * j + 3)).take j)).length

lemma q_le (j : ℕ) : q j ≤ 2 * j + 2 := by
  unfold q
  rw [length_code]
  have h1 := List.count_le_length (a := true) (l := (T (2 * j + 3)).take j)
  have h2 : ((T (2 * j + 3)).take j).length ≤ j := List.length_take_le _ _
  omega

lemma j_lt (j : ℕ) : j < (T (2 * j + 3)).length := by
  have := length_T (2 * j + 3)
  have : 2 * j + 3 < 2 ^ (2 * j + 3) := Nat.lt_two_pow_self
  omega

lemma W_q (j : ℕ) : W (q j) = 1 := by
  rw [W_eq (K := 2 * j + 3) (by have := q_le j; omega), iter_eq]
  have hd : (T (2 * j + 3)).drop j ≠ [] := by
    simp only [ne_eq, List.drop_eq_nil_iff, not_le]; exact j_lt j
  obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil hd
  have hsplit : code (T (2 * j + 3)) = code ((T (2 * j + 3)).take j) ++ code (b :: r) := by
    rw [← hbr, ← code_append, List.take_append_drop]
  rw [hsplit]
  unfold q
  have : ∃ s, code (b :: r) = 1 :: s := by cases b <;> exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := this
  rw [hs]
  have e : (0 :: 0 :: (code ((T (2 * j + 3)).take j) ++ 1 :: s)) =
      (0 :: 0 :: code ((T (2 * j + 3)).take j)) ++ 1 :: s := by simp
  have h0 : 2 + (code ((T (2 * j + 3)).take j)).length -
      (0 :: 0 :: code ((T (2 * j + 3)).take j)).length = 0 := by simp; omega
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), h0]
  rfl

lemma count_q (j : ℕ) : Nat.count (fun i => W i = 1) (q j) = j := by
  rw [count_eq (2 * j + 3) (q j) (by have := q_le j; omega), iter_eq]
  have hd : (T (2 * j + 3)).drop j ≠ [] := by
    simp only [ne_eq, List.drop_eq_nil_iff, not_le]; exact j_lt j
  have hsplit : code (T (2 * j + 3)) = code ((T (2 * j + 3)).take j) ++
      code ((T (2 * j + 3)).drop j) := by
    rw [← code_append, List.take_append_drop]
  rw [hsplit]
  unfold q
  rw [show 2 + (code ((T (2 * j + 3)).take j)).length =
      (0 :: 0 :: code ((T (2 * j + 3)).take j)).length by simp; omega]
  rw [← List.cons_append, ← List.cons_append, List.take_left]
  simp only [List.count_cons, count_one_code, List.length_take]
  have := j_lt j
  simp
  omega

lemma nth_eq (j : ℕ) : Nat.nth (fun i => W i = 1) j = q j := by
  have := Nat.nth_count (p := fun i => W i = 1) (W_q j)
  rwa [count_q] at this

/-- The number of blocks (1) among the first j blocks. -/
lemma q_formula (j : ℕ) : ∃ f, q j = 2 + 2 * j - f ∧ f ≤ j ∧ f ≤ Nat.log 2 j + 1 := by
  set c := (T (2 * j + 3)).take j with hc
  have hlen : c.length = j := by rw [hc, List.length_take]; have := j_lt j; omega
  have hcb := count_bool c
  refine ⟨c.count false, ?_, ?_, ?_⟩
  · unfold q; rw [← hc, length_code]; omega
  · have := List.count_le_length (a := false) (l := c); omega
  · -- c is also the first j blocks of T K with K = log2 j + 1
    set K := Nat.log 2 j + 1 with hK
    have hjK : j ≤ (T K).length := by
      have h1 := length_T K
      have h2 : j < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) j
      omega
    have hKle : K ≤ 2 * j + 3 := by
      have hlog : Nat.log 2 j ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | hj
        · rw [h0]; simp
        · have h1 : Nat.log 2 j < 2 ^ Nat.log 2 j := Nat.lt_two_pow_self
          have h2 := Nat.pow_log_le_self 2 hj.ne'
          omega
      omega
    have hpre := T_prefix_le hKle
    have htake : c = (T K).take j := by
      rw [hc]
      obtain ⟨t, ht⟩ := hpre
      rw [← ht, List.take_append_of_le_length hjK]
    rw [htake]
    calc ((T K).take j).count false ≤ (T K).count false :=
          (List.take_sublist _ _).count_le _
      _ = K := count_false_T K

lemma a_formula (n : ℕ) (hn : 1 ≤ n) :
    ∃ f, a n = 2 * n + 1 - f ∧ f ≤ n - 1 ∧ f ≤ Nat.log 2 n + 1 := by
  obtain ⟨f, h1, h2, h3⟩ := q_formula (n - 1)
  refine ⟨f, ?_, h2, h3.trans (by have := Nat.log_mono_right (b := 2) (show n - 1 ≤ n by omega); omega)⟩
  unfold a
  rw [nth_eq, h1]
  omega

lemma log_div_tendsto :
    Tendsto (fun n : ℕ => ((Nat.log 2 n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h2 : Tendsto (fun n : ℕ => Real.log n / n / Real.log 2) atTop (𝓝 0) := by
    have := (hlog.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
    have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    rw [div_div, mul_comm (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hnpos]
    rw [le_div_iff₀ hl2]
    exact hL

end OMA.P286809

open OMA.S_oeis_a286809 OMA.P286809 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a286809.main := by
  refine ⟨?_, ?_⟩
  · have hup : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / n) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hlo : Tendsto (fun n : ℕ => (2 : ℝ) - ((Nat.log 2 n : ℕ) : ℝ) / n) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub log_div_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨f, ha, hf1, hf2⟩ := a_formula n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hreal : (a n : ℝ) = 2 * n + 1 - f := by
        rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
      have e : (2 * (n : ℝ) + 1 - f) / n = 2 - ((f : ℝ) - 1) / n := by
        field_simp; ring
      have hf : (f : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by exact_mod_cast hf2
      have hle : ((f : ℝ) - 1) / n ≤ ((Nat.log 2 n : ℕ) : ℝ) / n :=
        (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
      show (2 : ℝ) - ((Nat.log 2 n : ℕ) : ℝ) / n ≤ (a n : ℝ) / n
      rw [hreal, e]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨f, ha, hf1, hf2⟩ := a_formula n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hreal : (a n : ℝ) = 2 * n + 1 - f := by
        rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
      have e : (2 * (n : ℝ) + 1 - f) / n = 2 + (1 - (f : ℝ)) / n := by
        field_simp; ring
      have hf0 : (0 : ℝ) ≤ f := by positivity
      have hle : (1 - (f : ℝ)) / n ≤ 1 / n :=
        (div_le_div_iff_of_pos_right hnpos).mpr (by linarith)
      show (a n : ℝ) / n ≤ (2 : ℝ) + 1 / n
      rw [hreal, e]
      linarith
  · intro n hn
    obtain ⟨f, ha, hf1, hf2⟩ := a_formula n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hreal : (a n : ℝ) = 2 * n + 1 - f := by
      rw [ha, Nat.cast_sub (by omega)]; push_cast; ring
    have hf0 : (0 : ℝ) ≤ f := by positivity
    have e : (2 : ℝ) - (a n : ℝ) / n = ((f : ℝ) - 1) / n := by
      rw [hreal]; field_simp; ring
    rw [e]
    constructor
    · rw [lt_div_iff₀ hnpos]; nlinarith
    · rw [div_lt_iff₀ hnpos]
      have hfle : f ≤ n - 1 := hf1
      have : (f : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hfle
      rw [Nat.cast_sub hn, Nat.cast_one] at this
      nlinarith
