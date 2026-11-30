import OMAStatements.S_oeis_a276797

-- Problem: oeis-a276797 (statement written in this run, statements/oeis-a276797.lean)
-- Credit: @julianibarz

namespace OMA.A276797Proof

open OMA.S_oeis_a276797

theorem map_prefix {w v : List (Fin 3)} (h : w <+: v) :
    w.flatMap tribStep <+: v.flatMap tribStep := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u.flatMap tribStep, by simp⟩

theorem word_succ_prefix (n : ℕ) : tribWord n <+: tribWord (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact map_prefix ih

theorem word_prefix {i j : ℕ} (h : i ≤ j) : tribWord i <+: tribWord j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨[], by simp⟩
  | succ j ih =>
    by_cases h' : i ≤ j
    · exact (ih h').trans (word_succ_prefix j)
    · obtain rfl : i = j + 1 := by omega
      exact ⟨[], by simp⟩

theorem word_growth (w : List (Fin 3)) : w.length ≤ (w.flatMap tribStep).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    have hx : 0 < (tribStep x).length := by fin_cases x <;> decide
    omega

theorem word_head (n : ℕ) : [0] <+: tribWord n :=
  word_prefix (Nat.zero_le n)

theorem word_long (n : ℕ) : n < (tribWord n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨u, hu⟩ := word_head n
    have hg := word_growth u
    rw [← hu] at ih
    change n + 1 < ((tribWord n).flatMap tribStep).length
    rw [← hu]
    simp [tribStep] at *
    omega

theorem letter_stable {i k : ℕ} (h : i ≤ k) : (tribWord k).getD i 0 = trib i := by
  obtain ⟨u, hu⟩ := word_prefix h
  unfold trib
  rw [← hu, List.getD_append _ _ _ _ (word_long i)]

-- Every finite prefix of the infinite word can be taken from any sufficiently long iterate.
def pref (n : ℕ) : List (Fin 3) := (tribWord n).take n

theorem pref_length (n : ℕ) : (pref n).length = n := by
  simp [pref, Nat.min_eq_left (Nat.le_of_lt (word_long n))]

theorem pref_eq {w : List (Fin 3)} {k : ℕ} (h : w <+: tribWord k) :
    pref w.length = w := by
  apply List.ext_getElem
  · exact pref_length _
  intro i hi hj
  have h₁ : i ≤ w.length := by omega
  have h₂ : i < (tribWord k).length := lt_of_lt_of_le hj h.length_le
  have h₃ : (tribWord k).getD i 0 = trib i := by
    by_cases hk : i ≤ k
    · exact letter_stable hk
    · obtain ⟨u, hu⟩ := word_prefix (show k ≤ i by omega)
      unfold trib
      rw [← hu, List.getD_append _ _ _ _ h₂]
  have h₄ := letter_stable h₁
  obtain ⟨v, hv⟩ := h
  have h₅ : i < (tribWord w.length).length := lt_trans hj (word_long _)
  calc
    (pref w.length)[i] = (tribWord w.length)[i] := by simp [pref]
    _ = (tribWord w.length).getD i 0 := (List.getD_eq_getElem _ _ h₅).symm
    _ = (tribWord k).getD i 0 := h₄.trans h₃.symm
    _ = w[i] := by rw [← hv, List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj]

theorem pref_letter {n i : ℕ} (h : i < n) : (pref n).getD i 0 = trib i := by
  have h' : i < (pref n).length := by rwa [pref_length]
  have hi : i < (tribWord n).length := lt_trans h (word_long n)
  calc
    (pref n).getD i 0 = (pref n)[i] := List.getD_eq_getElem _ _ h'
    _ = (tribWord n)[i] := by simp [pref]
    _ = trib i :=
      (List.getD_eq_getElem _ _ hi).symm.trans (letter_stable (Nat.le_of_lt h))

theorem pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [trib n] := by
  have h₁ : n < (tribWord (n + 1)).length := lt_trans (Nat.lt_succ_self _) (word_long _)
  have h₂ : pref n = (tribWord (n + 1)).take n := by
    simpa [Nat.min_eq_left (Nat.le_of_lt h₁)] using
      (pref_eq (List.take_prefix n (tribWord (n + 1))))
  have h₃ := letter_stable (Nat.le_succ n)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at h₃
  calc
    pref (n + 1) = (tribWord (n + 1)).take n ++ [(tribWord (n + 1))[n]] := by
      exact List.take_succ_eq_append_getElem h₁
    _ = pref n ++ [trib n] := by rw [← h₂, h₃]

theorem pref_expand (n : ℕ) :
    pref ((pref n).flatMap tribStep).length = (pref n).flatMap tribStep :=
  pref_eq (k := n + 1) (map_prefix (List.take_prefix _ _))

-- For coordinates use one morphism step and mark 0. For differences and sums use two
-- steps and mark 1. Each image block contains exactly one marked letter.
def shift (diagonal : Bool) : ℕ := if diagonal then 1 else 0

def mark (diagonal : Bool) : Fin 3 := if diagonal then 1 else 0

def block (diagonal : Bool) (x : Fin 3) : List (Fin 3) :=
  if diagonal then (tribStep x).flatMap tribStep else tribStep x

def weight (diagonal : Bool) (x : Fin 3) : ℕ := if x = mark diagonal then 2 else 1

def total (diagonal : Bool) (w : List (Fin 3)) : ℕ := (w.map (weight diagonal)).sum

theorem total_append (b : Bool) (w v : List (Fin 3)) :
    total b (w ++ v) = total b w + total b v := by
  simp [total, List.sum_append]

theorem block_length (b : Bool) (x : Fin 3) : shift b < (block b x).length := by
  cases b <;> fin_cases x <;> decide

theorem block_mark (b : Bool) (x : Fin 3) (r : ℕ) (hr : r < (block b x).length) :
    (block b x).getD r 0 = mark b ↔ r = shift b := by
  have h : (block b x).length ≤ 4 := by cases b <;> fin_cases x <;> decide
  have h' : r < 4 := lt_of_lt_of_le hr h
  interval_cases r <;> cases b <;> fin_cases x <;> first | decide | contradiction

theorem block_head : ∀ x, (block true x).getD 0 0 = 0 := by
  intro x
  fin_cases x <;> decide

def pos (b : Bool) (n : ℕ) : ℕ := ((pref n).flatMap (block b)).length

theorem pos_zero (b : Bool) : pos b 0 = 0 := rfl

theorem pos_succ (b : Bool) (n : ℕ) :
    pos b (n + 1) = pos b n + (block b (trib n)).length := by
  simp only [pos, pref_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append]

theorem expanded (b : Bool) (n : ℕ) : pref (pos b n) = (pref n).flatMap (block b) := by
  cases b
  · exact pref_expand n
  · unfold pos
    change pref ((pref n).flatMap (fun x => (tribStep x).flatMap tribStep)).length =
      (pref n).flatMap (fun x => (tribStep x).flatMap tribStep)
    rw [← List.flatMap_assoc, ← pref_expand n]
    exact pref_expand _

theorem pos_letter (b : Bool) (n r : ℕ) (hr : r < (block b (trib n)).length) :
    trib (pos b n + r) = (block b (trib n)).getD r 0 := by
  have h : pos b n + r < pos b (n + 1) := by rw [pos_succ]; omega
  rw [← pref_letter h, expanded, pref_succ]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getD_append_right]
  · simp [pos]
  · change pos b n ≤ pos b n + r
    omega

theorem between_consecutive (f : ℕ → ℕ) (hf : StrictMono f) (m : ℕ) (hm : f 0 ≤ m) :
    ∃ i, f i ≤ m ∧ m < f (i + 1) := by
  induction m with
  | zero =>
    exact ⟨0, hm, lt_of_le_of_lt (Nat.zero_le _) (hf (Nat.zero_lt_succ 0))⟩
  | succ m ih =>
    by_cases hm' : f 0 ≤ m
    · obtain ⟨i, hle, hlt⟩ := ih hm'
      by_cases h : m + 1 < f (i + 1)
      · exact ⟨i, by omega, h⟩
      · have hs : f (i + 1) < f (i + 1 + 1) := hf (Nat.lt_succ_self _)
        exact ⟨i + 1, by omega, lt_of_le_of_lt (by omega) hs⟩
    · have hs : f 0 < f (0 + 1) := hf (Nat.zero_lt_succ 0)
      exact ⟨0, hm, lt_of_le_of_lt (by omega) hs⟩

theorem mark_positions (b : Bool) (i : ℕ) :
    trib i = mark b ↔ ∃ n, i = pos b n + shift b := by
  constructor
  · intro hi
    have hm : StrictMono (pos b) := strictMono_nat_of_lt_succ fun n => by
      rw [pos_succ]
      have := block_length b (trib n)
      omega
    obtain ⟨n, hn, hn'⟩ := between_consecutive (pos b) hm i (by simp [pos_zero])
    have he : pos b n + (i - pos b n) = i := by omega
    have hr : i - pos b n < (block b (trib n)).length := by
      rw [pos_succ] at hn'
      omega
    have hh := pos_letter b n (i - pos b n) hr
    rw [he, hi] at hh
    have := (block_mark b (trib n) _ hr).mp hh.symm
    exact ⟨n, by omega⟩
  · rintro ⟨n, rfl⟩
    rw [pos_letter b n _ (block_length b _)]
    exact (block_mark b _ _ (block_length b _)).mpr rfl

def yWeight (x : Fin 3) : ℕ := if x = 2 then 2 else 3

def upperWeight (b : Bool) (x : Fin 3) : ℕ :=
  if b then weight false x + yWeight x else yWeight x

theorem block_total (b : Bool) (x : Fin 3) :
    total b (block b x) = upperWeight b x := by
  cases b <;> fin_cases x <;> decide

theorem total_blocks (b : Bool) (w : List (Fin 3)) :
    total b (w.flatMap (block b)) = (w.map (upperWeight b)).sum := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, total_append, block_total, ih, List.map_cons, List.sum_cons]

def lower (b : Bool) (n : ℕ) : ℕ := 1 + total b (pref n)

def upper (b : Bool) (n : ℕ) : ℕ := 2 + shift b + ((pref n).map (upperWeight b)).sum

theorem lower_succ (b : Bool) (n : ℕ) :
    lower b (n + 1) = lower b n + weight b (trib n) := by
  simp [lower, pref_succ, total, Nat.add_assoc]

theorem upper_succ (b : Bool) (n : ℕ) :
    upper b (n + 1) = upper b n + upperWeight b (trib n) := by
  simp [upper, pref_succ, List.sum_append, Nat.add_assoc]

theorem lower_increasing (b : Bool) : StrictMono (lower b) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [lower_succ]
    unfold weight
    split <;> omega

theorem upper_increasing (b : Bool) : StrictMono (upper b) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [upper_succ]
    have hy : 0 < yWeight (trib n) := by
      unfold yWeight
      split <;> omega
    cases b <;> simp only [upperWeight, Bool.false_eq_true, if_false, if_true] <;> omega

-- A jump of size two at a marked letter leaves one missing value, given by the
-- weighted sum of the preceding blocks. This describes the entire upper sequence.
theorem at_marker (b : Bool) (n : ℕ) : lower b (pos b n + shift b) + 1 = upper b n := by
  have ht : total b (pref (pos b n)) = ((pref n).map (upperWeight b)).sum := by
    rw [expanded, total_blocks]
  have hoff : total b (pref (pos b n + shift b)) = total b (pref (pos b n)) + shift b := by
    cases b
    · simp [shift]
    · have hb := block_length true (trib n)
      have hz := pos_letter true n 0 (show 0 < (block true (trib n)).length by omega)
      rw [Nat.add_zero, block_head] at hz
      simp only [shift, if_true]
      rw [pref_succ, total_append, hz]
      rfl
  unfold lower upper
  omega

theorem upper_between (b : Bool) (n : ℕ) :
    lower b (pos b n + shift b) < upper b n ∧
      upper b n < lower b (pos b n + shift b + 1) := by
  have h := (mark_positions b _).mpr ⟨n, rfl⟩
  have h' := at_marker b n
  rw [lower_succ, weight, if_pos h]
  omega

theorem disjoint_values (b : Bool) (i j : ℕ) : lower b i ≠ upper b j := by
  obtain ⟨hl, hr⟩ := upper_between b j
  by_cases hi : i ≤ pos b j + shift b
  · exact ne_of_lt (lt_of_le_of_lt ((lower_increasing b).monotone hi) hl)
  · exact ne_of_gt (lt_of_lt_of_le hr ((lower_increasing b).monotone (by omega)))

theorem covers (b : Bool) (m : ℕ) (hm : 0 < m) :
    (∃ i, m = lower b i) ∨ ∃ i, m = upper b i := by
  obtain ⟨i, hl, hr⟩ := between_consecutive (lower b) (lower_increasing b) m
    (show 1 ≤ m by omega)
  by_cases he : m = lower b i
  · exact Or.inl ⟨i, he⟩
  · rw [lower_succ, weight] at hr
    split at hr
    next h =>
      obtain ⟨n, hn⟩ := (mark_positions b i).mp h
      have h' := at_marker b n
      rw [← hn] at h'
      exact Or.inr ⟨n, by omega⟩
    next => omega

theorem coordinate_identities (n : ℕ) :
    upper false n = lower false n + lower true n ∧
    upper true n = lower false n + upper false n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    have hw : yWeight (trib n) = weight false (trib n) + weight true (trib n) := by
      generalize trib n = x
      fin_cases x <;> decide
    simp only [upper_succ, lower_succ, upperWeight, Bool.false_eq_true, if_false, if_true]
    omega

def candidateX (n : ℕ) : ℕ := lower false (n - 1)

def candidateY (n : ℕ) : ℕ := if n = 0 then 0 else upper false (n - 1)

theorem candidateX_succ (n : ℕ) : candidateX (n + 1) = lower false n := by
  simp [candidateX]

theorem candidateY_succ (n : ℕ) : candidateY (n + 1) = upper false n := by
  simp [candidateY]

theorem candidate_used (i m : ℕ) :
    Used candidateX candidateY (i + 1) m ↔
      m = 0 ∨ ∃ j, j < i ∧ (m = lower false j ∨ m = upper false j) := by
  unfold Used
  have h : candidateY 0 = 0 := rfl
  rw [h]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k, hk, hki, hm⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨j, by omega, by simpa [candidateX_succ, candidateY_succ] using hm⟩
  · rintro ⟨j, hj, hm⟩
    exact ⟨j + 1, by omega, by omega, by simpa [candidateX_succ, candidateY_succ] using hm⟩

theorem candidate_forbidden (i d : ℕ) :
    Forbidden candidateX candidateY (i + 1) d ↔
      ∃ j, j < i ∧ (d = lower true j ∨ d = upper true j) := by
  have h (j : ℕ) :
      (d = candidateY (j + 1) - candidateX (j + 1) ∨
        d = candidateY (j + 1) + candidateX (j + 1)) ↔
      (d = lower true j ∨ d = upper true j) := by
    obtain ⟨ha, hb⟩ := coordinate_identities j
    rw [candidateX_succ, candidateY_succ, add_comm (upper false j), ← hb, ha,
      Nat.add_sub_cancel_left]
  unfold Forbidden
  constructor
  · rintro ⟨k, hk, hki, hd⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨j, by omega, (h j).mp hd⟩
  · rintro ⟨j, hj, hd⟩
    exact ⟨j + 1, by omega, by omega, (h j).mpr hd⟩

theorem lower_positive (b : Bool) (n : ℕ) : 0 < lower b n := by unfold lower; omega

theorem coordinate_lt (n : ℕ) : lower false n < upper false n := by
  have := (coordinate_identities n).1
  have := lower_positive true n
  omega

theorem sum_lt (n : ℕ) : lower true n < upper true n := by
  obtain ⟨ha, hb⟩ := coordinate_identities n
  have := lower_positive false n
  omega

-- Complementarity finds the least unused coordinate and rules out smaller positive
-- differences. The strict inequalities within each pair put each obstruction earlier.
theorem candidate_greedy : IsGreedyPair candidateX candidateY := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  simp only [candidateX_succ, candidateY_succ, candidate_used, candidate_forbidden]
  obtain ⟨ha, _⟩ := coordinate_identities i
  have hdiff : upper false i - lower false i = lower true i := by omega
  constructor
  · refine ⟨⟨lower_positive false i, ?_⟩, ?_⟩
    · rintro (h | ⟨j, hj, h | h⟩)
      · have := lower_positive false i
        omega
      · exact (ne_of_gt (lower_increasing false hj)) h
      · exact disjoint_values false i j h
    · intro m hm
      obtain ⟨hp, hu⟩ := hm
      by_contra! hmi
      apply hu
      apply Or.inr
      rcases covers false m hp with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, (lower_increasing false).lt_iff_lt.mp (hj ▸ hmi), Or.inl hj⟩
      · have hh := coordinate_lt j
        exact ⟨j, (lower_increasing false).lt_iff_lt.mp (by omega), Or.inr hj⟩
  · refine ⟨⟨coordinate_lt i, ?_, ?_⟩, ?_⟩
    · rintro (h | ⟨j, hj, h | h⟩)
      · have := lower_positive false i
        have := coordinate_lt i
        omega
      · exact disjoint_values false j i h.symm
      · exact (ne_of_gt (upper_increasing false hj)) h
    · rw [hdiff]
      rintro ⟨j, hj, h | h⟩
      · exact (ne_of_gt (lower_increasing true hj)) h
      · exact disjoint_values true i j h
    · intro m hm
      obtain ⟨hmx, _, hf⟩ := hm
      by_contra! hmy
      have hp : 0 < m - lower false i := by omega
      have hd : m - lower false i < lower true i := by omega
      apply hf
      rcases covers true (m - lower false i) hp with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, (lower_increasing true).lt_iff_lt.mp (hj ▸ hd), Or.inl hj⟩
      · have hh := sum_lt j
        exact ⟨j, (lower_increasing true).lt_iff_lt.mp (by omega), Or.inr hj⟩

theorem greedy_unique {X Y X' Y' : ℕ → ℕ}
    (h : IsGreedyPair X Y) (h' : IsGreedyPair X' Y') :
    ∀ n, 1 ≤ n → X n = X' n ∧ Y n = Y' n := by
  obtain ⟨h0, h1, h2, hg⟩ := h
  obtain ⟨h0', h1', h2', hg'⟩ := h'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n = 1
    · subst n
      exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩
    have hn' : 2 ≤ n := by omega
    have hu (m : ℕ) : Used X Y n m ↔ Used X' Y' n m := by
      unfold Used
      rw [h0, h0']
      apply or_congr Iff.rfl
      apply exists_congr
      intro k
      apply and_congr_right
      intro hk
      apply and_congr_right
      intro hkn
      rw [(ih k hkn hk).1, (ih k hkn hk).2]
    have hf (d : ℕ) : Forbidden X Y n d ↔ Forbidden X' Y' n d := by
      unfold Forbidden
      apply exists_congr
      intro k
      apply and_congr_right
      intro hk
      apply and_congr_right
      intro hkn
      rw [(ih k hkn hk).1, (ih k hkn hk).2]
    obtain ⟨hx, hy⟩ := hg n hn'
    obtain ⟨hx', hy'⟩ := hg' n hn'
    simp only [hu] at hx
    have hex := hx.unique hx'
    simp only [hex, hu, hf] at hy
    exact ⟨hex, hy.unique hy'⟩

theorem lower_formula (n : ℕ) : lower true n = n + 1 + a n := by
  induction n with
  | zero => simp [lower, total, pref, a]
  | succ n ih =>
    have ha : a (n + 1) = a n + (if trib n = 1 then 1 else 0) := by
      unfold a
      rw [Finset.sum_range_succ]
    rw [lower_succ, ih, ha]
    by_cases h : trib n = 1 <;> simp [weight, mark, h] <;> omega

end OMA.A276797Proof

open OMA.A276797Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a276797.main := by
  intro X Y h n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hX, hY⟩ := greedy_unique h candidate_greedy (i + 1) (by omega)
  rw [hX, hY, candidateX_succ, candidateY_succ, (coordinate_identities i).1]
  rw [Nat.add_sub_cancel_left, lower_formula, Nat.add_sub_cancel_left]
  simp
