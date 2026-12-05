import OMAReductions.R_oeis_a055180_R1

-- Step oeis-a055180.R1.H1: hypothesis H1 of reduction oeis-a055180.R1
-- Credit: @markgoho
-- H1 := ∀ m : ℕ, 0 < m → m ≤ 179 → ∃ n : ℕ, m ∈ stage n
--
-- Method: every m in 1..179 occurs in stage 63. Let c(y) be the number of times y is written in
-- stage n. The next segment writes each present y once and each present count c(y) once, so
--   c'(x) = c(x) + [c(x) > 0] + #{y : c(y) > 0 and c(y) = x}.
-- Packing the counts as base-W digits of one natural number (W = 2^128, 256 digits) turns this
-- into  enc' = enc + sum over present y of (W^y + W^c(y)),  which the kernel evaluates with
-- big-number arithmetic. Counts are at most the stage length, at most 3^n < W, so digits never
-- carry, and a checked bound (all digits below 256) keeps every written value below 256.

namespace OMA.A055180H1

open OMA.S_oeis_a055180

def W : ℕ := 2 ^ 128

def B : ℕ := 256

def stepE (C : ℕ) : ℕ :=
  C + ((List.range B).map fun y =>
    if 0 < C / W ^ y % W then W ^ y + W ^ (C / W ^ y % W) else 0).sum

def E : ℕ → ℕ
  | 0 => W ^ 4
  | n + 1 => stepE (E n)

def okE : ℕ → Bool
  | 0 => true
  | n + 1 => okE n && (List.range B).all (fun y => decide (E n / W ^ y % W < B))

lemma count_pairs (f : ℕ → ℕ) (x : ℕ) (l : List ℕ) :
    (l.flatMap (fun y => [y, f y])).count x = l.count x + l.countP (fun y => f y = x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons, List.countP_cons]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, decide_eq_true_eq]
    split_ifs <;> omega

lemma length_pairs (f : ℕ → ℕ) (l : List ℕ) :
    (l.flatMap (fun y => [y, f y])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

lemma nodup_eraseDups : ∀ (k : ℕ) (l : List ℕ), l.length ≤ k → l.eraseDups.Nodup := by
  intro k
  induction k with
  | zero =>
    intro l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih _ ?_⟩
      · simp
      · have := List.length_filter_le (fun b => !b == a) as
        simp only [List.length_cons] at hl
        omega

lemma toFinset_eraseDups (l : List ℕ) : l.eraseDups.toFinset = l.toFinset := by
  ext x
  simp

lemma count_nextSegment (xs : List ℕ) (x : ℕ) :
    (nextSegment xs).count x =
      (if x ∈ xs then 1 else 0) + (xs.toFinset.filter (fun y => xs.count y = x)).card := by
  unfold nextSegment
  rw [count_pairs]
  have hnd := nodup_eraseDups _ xs le_rfl
  congr 1
  · by_cases hx : x ∈ xs
    · rw [if_pos hx]
      exact List.count_eq_one_of_mem hnd (List.mem_eraseDups.mpr hx)
    · rw [if_neg hx]
      exact List.count_eq_zero_of_not_mem (by simpa using hx)
  · rw [← toFinset_eraseDups, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
    congr 1
    ext y
    simp

lemma enc_step (xs : List ℕ) (hB : ∀ y ∈ xs, y < B) (hc : ∀ y ∈ xs, xs.count y < B) :
    ∑ x ∈ Finset.range B, (xs ++ nextSegment xs).count x * W ^ x =
      ∑ x ∈ Finset.range B, xs.count x * W ^ x +
        ∑ y ∈ Finset.range B, (if 0 < xs.count y then W ^ y + W ^ xs.count y else 0) := by
  have hT : xs.toFinset = (Finset.range B).filter (fun y => 0 < xs.count y) := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, List.count_pos_iff]
    exact ⟨fun h => ⟨hB y h, h⟩, fun h => h.2⟩
  have h3 : ∀ y ∈ Finset.range B,
      (∑ x ∈ Finset.range B, (if 0 < xs.count y ∧ xs.count y = x then W ^ x else 0)) =
        if 0 < xs.count y then W ^ xs.count y else 0 := by
    intro y _
    by_cases hy : 0 < xs.count y
    · have hlt : xs.count y < B := hc y (List.count_pos_iff.mp hy)
      rw [if_pos hy, Finset.sum_eq_single (xs.count y)]
      · simp [hy]
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb h.2.symm
      · intro h
        exact absurd (Finset.mem_range.mpr hlt) h
    · rw [if_neg hy]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      exact fun h => hy h.1
  calc ∑ x ∈ Finset.range B, (xs ++ nextSegment xs).count x * W ^ x
      = ∑ x ∈ Finset.range B, (xs.count x * W ^ x + ((if 0 < xs.count x then W ^ x else 0) +
          ∑ y ∈ Finset.range B, (if 0 < xs.count y ∧ xs.count y = x then W ^ x else 0))) := by
        apply Finset.sum_congr rfl
        intro x _
        have e1 : (if x ∈ xs then 1 else 0) * W ^ x = if 0 < xs.count x then W ^ x else 0 := by
          by_cases hx : x ∈ xs
          · rw [if_pos hx, if_pos (List.count_pos_iff.mpr hx), one_mul]
          · rw [if_neg hx, if_neg (by rwa [List.count_pos_iff]), zero_mul]
        have e2 : ∀ y ∈ Finset.range B,
            (if 0 < xs.count y ∧ xs.count y = x then 1 else 0) * W ^ x =
              if 0 < xs.count y ∧ xs.count y = x then W ^ x else 0 := by
          intro y _
          split_ifs <;> simp
        rw [List.count_append, count_nextSegment, hT, Finset.filter_filter, Finset.card_filter,
          add_mul, add_mul, Finset.sum_mul, e1, Finset.sum_congr rfl e2]
    _ = ∑ x ∈ Finset.range B, xs.count x * W ^ x +
          (∑ x ∈ Finset.range B, (if 0 < xs.count x then W ^ x else 0) +
            ∑ y ∈ Finset.range B, (if 0 < xs.count y then W ^ xs.count y else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
          Finset.sum_congr rfl h3]
    _ = _ := by
        have h4 : ∀ y ∈ Finset.range B,
            (if 0 < xs.count y then W ^ y else 0) + (if 0 < xs.count y then W ^ xs.count y else 0) =
              if 0 < xs.count y then W ^ y + W ^ xs.count y else 0 := by
          intro y _
          split_ifs <;> simp
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h4]

lemma W_pos : 0 < W := by unfold W; positivity

lemma digit (f : ℕ → ℕ) (hf : ∀ y, f y < W) : ∀ k,
    (∑ y ∈ Finset.range k, f y * W ^ y < W ^ k) ∧
      ∀ x < k, (∑ y ∈ Finset.range k, f y * W ^ y) / W ^ x % W = f x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ]
    have hWk : 0 < W ^ k := pow_pos W_pos k
    refine ⟨?_, ?_⟩
    · have h1 : (f k + 1) * W ^ k ≤ W * W ^ k := Nat.mul_le_mul_right _ (hf k)
      have h2 : W ^ (k + 1) = W * W ^ k := by ring
      rw [h2]
      have h3 : (f k + 1) * W ^ k = f k * W ^ k + W ^ k := by ring
      omega
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · obtain ⟨d, rfl⟩ : ∃ d, k = x + 1 + d := ⟨k - x - 1, by omega⟩
        have e : f (x + 1 + d) * W ^ (x + 1 + d) = (f (x + 1 + d) * W ^ d) * W * W ^ x := by ring
        rw [e, Nat.add_mul_div_right _ _ (pow_pos W_pos x), Nat.add_mul_mod_self_right]
        exact ih2 x hlt
      · rw [Nat.add_mul_div_right _ _ hWk, Nat.div_eq_of_lt ih1, zero_add,
          Nat.mod_eq_of_lt (hf x)]

lemma len_le : ∀ n, (stage n).length ≤ 3 ^ n := by
  intro n
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h1 : (stage n).eraseDups.length ≤ (stage n).length := by
      rw [← List.toFinset_card_of_nodup (nodup_eraseDups _ (stage n) le_rfl), toFinset_eraseDups]
      exact List.toFinset_card_le _
    have h2 : stage (n + 1) = stage n ++ nextSegment (stage n) := rfl
    rw [h2, List.length_append]
    unfold nextSegment
    rw [length_pairs, pow_succ]
    omega

lemma count_lt_W (n : ℕ) (hn : n ≤ 64) (y : ℕ) : (stage n).count y < W := by
  have h1 : (stage n).count y ≤ (stage n).length := List.count_le_length
  have h2 := len_le n
  have h3 : 3 ^ n ≤ 3 ^ 64 := Nat.pow_le_pow_right (by norm_num) hn
  have h4 : 3 ^ 64 < W := by unfold W; norm_num
  omega

/-- The counts of stage `n`, packed as base-`W` digits. -/
def enc (n : ℕ) : ℕ := ∑ y ∈ Finset.range B, (stage n).count y * W ^ y

lemma digit_eq (n : ℕ) (hn : n ≤ 64) (x : ℕ) (hx : x < B) :
    enc n / W ^ x % W = (stage n).count x :=
  (digit (fun y => (stage n).count y) (count_lt_W n hn) B).2 x hx

lemma sum_range_list (f : ℕ → ℕ) :
    ∀ k, ∑ y ∈ Finset.range k, f y = ((List.range k).map f).sum := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

lemma main_inv : ∀ n, n ≤ 64 → okE n = true → (∀ y ∈ stage n, y < B) ∧ enc n = E n := by
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro y hy
      have : y = 4 := by simpa [stage] using hy
      subst this
      decide
    · show ∑ y ∈ Finset.range B, ([4] : List ℕ).count y * W ^ y = W ^ 4
      rw [Finset.sum_eq_single 4]
      · simp
      · intro b _ hb
        have : ([4] : List ℕ).count b = 0 := List.count_eq_zero_of_not_mem (by simpa using hb)
        rw [this, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.mpr (by decide : 4 < B)) h
  | succ n ih =>
    intro hn hok
    have hok' : okE n = true ∧ ∀ y < B, E n / W ^ y % W < B := by
      simpa [okE, List.all_eq_true] using hok
    obtain ⟨hB, he⟩ := ih (by omega) hok'.1
    have hd : ∀ y < B, (stage n).count y = E n / W ^ y % W := fun y hy => by
      rw [← he, digit_eq n (by omega) y hy]
    have hc : ∀ y ∈ stage n, (stage n).count y < B := fun y hy => by
      rw [hd y (hB y hy)]
      exact hok'.2 y (hB y hy)
    refine ⟨?_, ?_⟩
    · intro y hy
      have hy' : y ∈ stage n ++ nextSegment (stage n) := hy
      rcases List.mem_append.mp hy' with h | h
      · exact hB y h
      · unfold nextSegment at h
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp h
        have hz' : z ∈ stage n := List.mem_eraseDups.mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyz
        rcases hyz with rfl | rfl
        · exact hB _ hz'
        · exact hc _ hz'
    · show ∑ y ∈ Finset.range B, (stage n ++ nextSegment (stage n)).count y * W ^ y = stepE (E n)
      unfold stepE
      have he' : ∑ y ∈ Finset.range B, (stage n).count y * W ^ y = E n := he
      have ht : ∀ y ∈ Finset.range B,
          (if 0 < (stage n).count y then W ^ y + W ^ (stage n).count y else 0) =
            if 0 < E n / W ^ y % W then W ^ y + W ^ (E n / W ^ y % W) else 0 := by
        intro y hy
        rw [hd y (Finset.mem_range.mp hy)]
      rw [enc_step _ hB hc, ← sum_range_list, he', Finset.sum_congr rfl ht]

end OMA.A055180H1

open OMA.A055180H1 OMA.S_oeis_a055180

theorem OMA.solution : OMA.R_oeis_a055180_R1.H1 := by
  intro m hm hm'
  refine ⟨63, ?_⟩
  have hok : okE 63 = true := by decide +kernel
  obtain ⟨_, he⟩ := main_inv 63 (by norm_num) hok
  have hpos : ((List.range 180).all fun m => m = 0 || 0 < E 63 / W ^ m % W) = true := by
    decide +kernel
  rw [List.all_eq_true] at hpos
  have h := hpos m (List.mem_range.mpr (by omega))
  have h2 : 0 < E 63 / W ^ m % W := by simpa [hm.ne'] using h
  rw [← he, digit_eq 63 (by norm_num) m (by unfold B; omega)] at h2
  exact List.count_pos_iff.mp h2
