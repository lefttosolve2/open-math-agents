import OMAStatements.S_oeis_a373321

open OMA.S_oeis_a373321

private def cutMatches (n : ℕ) (w : List ℕ) : Bool :=
  (List.range (w.length + 1)).any fun i =>
    Nat.dist (w.take i).sum (w.drop i).sum == n

private theorem cutMatches_spec (n : ℕ) (w : List ℕ) :
    cutMatches n w = true ↔
      ∃ i ≤ w.length, Nat.dist (w.take i).sum (w.drop i).sum = n := by
  simp only [cutMatches, List.any_eq_true, List.mem_range, beq_iff_eq, Nat.lt_succ_iff]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem small_check : ∀ n : Fin 1000,
    (threeDigits n true).length ≤ 30 ∧ (threeDigits n false).length ≤ 30 ∧
      ((threeDigits n true).all (· ≤ 26) = true) ∧
      ((threeDigits n false).all (· ≤ 26) = true) ∧
      (n.val ≠ 0 → (cutMatches n (threeDigits n true) = true ↔ n.val ∈ listed)) := by
  decide +kernel

private theorem small_length (n : ℕ) (h : n < 1000) (b : Bool) :
    (threeDigits n b).length ≤ 30 := by
  cases b
  · exact (small_check ⟨n,h⟩).2.1
  · exact (small_check ⟨n,h⟩).1

private theorem letters_length (s : String) : (letters s).length = s.length := by
  simp [letters, String.length_toList]

private theorem units_length (scale : ℕ → String) (n : ℕ) (hn : n < 1000) :
    (group scale n 0).length ≤ 30 := by
  by_cases hz : n = 0
  · simp [group, hz]
  · simpa only [group, if_neg hz] using small_length n hn true

private theorem thousands_length (scale : ℕ → String) (n : ℕ) (hn : n < 1000) :
    (group scale n 1).length ≤ 35 := by
  by_cases hz : n = 0
  · simp [group, hz]
  simp only [group, if_neg hz, List.length_append, letters_length]
  have h5 : mille.length = 5 := rfl
  rw [h5]
  split
  · decide
  · have hh := small_length n hn false
    omega

private theorem group_length (scale : ℕ → String)
    (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n k : ℕ) (hn : n < 1000) :
    (group scale n k).length ≤ 100 * (k + 1) := by
  by_cases hz : n = 0
  · simp [group, hz]
  match k with
  | 0 => have := units_length scale n hn; omega
  | 1 => have := thousands_length scale n hn; omega
  | k + 2 =>
    have h := small_length n hn true
    have hsc := hs (k+2) (by omega)
    simp only [group, if_neg hz, List.length_append, letters_length]
    have hp : (if n = 1 then [] else [19]).length ≤ 1 := by
      split <;> decide
    omega

private theorem spelling_length (scale : ℕ → String)
    (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) (n k : ℕ) :
    (spelling scale n k).length ≤ 100 * (k + 1) * n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · simp [spelling, hn]
    rw [spelling, if_neg hn, List.length_append]
    have h₁ := ih (n / 1000) (Nat.div_lt_self (by omega) (by decide)) (k + 1)
    have h₂ := group_length scale hs (n % 1000) k (Nat.mod_lt _ (by decide))
    have h₃ : 100 * (k + 1 + 1) ≤ 2 * (100 * (k + 1)) := by omega
    have h₄ := Nat.mul_le_mul_right (n / 1000) h₃
    have h₅ := Nat.mul_le_mul_left (100 * (k + 1))
      (show 2 * (n / 1000) + 1 ≤ n by omega)
    calc
      _ ≤ (2 * (100 * (k + 1))) * (n / 1000) + 100 * (k + 1) :=
        Nat.add_le_add (h₁.trans h₄) h₂
      _ = 100 * (k + 1) * (2 * (n / 1000) + 1) := by ring
      _ ≤ _ := h₅

private theorem spelling_zero (scale : ℕ → String) (k : ℕ) :
    spelling scale 0 k = [] := by rw [spelling]; rfl

private theorem under_thousand (scale : ℕ → String) (n : ℕ)
    (h : n < 1000) (hn : n ≠ 0) :
    spelling scale n 0 = threeDigits n true := by
  rw [spelling, if_neg hn, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  simp [spelling_zero, group, hn]

private theorem large_length (scale : ℕ → String)
    (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) (n : ℕ)
    (hn : 1000 ≤ n) : 26 * (spelling scale n 0).length < n := by
  have h₁ : n / 1000 ≠ 0 := by omega
  rw [spelling, if_neg (by omega : n ≠ 0), spelling, if_neg h₁]
  change 26 * ((spelling scale (n / 1000 / 1000) 2 ++
      group scale (n / 1000 % 1000) 1 ++ group scale (n % 1000) 0).length) < n
  have h₂ := units_length scale (n % 1000) (Nat.mod_lt _ (by decide))
  have h₃ := thousands_length scale (n / 1000 % 1000) (Nat.mod_lt _ (by decide))
  simp only [List.length_append]
  by_cases h₄ : n < 1000000
  · have hc : n / 1000 / 1000 = 0 := by omega
    rw [hc]
    simp only [spelling_zero, List.length_nil, zero_add]
    by_cases hlo : n < 2000
    · have hq : n / 1000 % 1000 = 1 := by omega
      rw [hq]
      have h5 : (group scale 1 1).length = 5 := by rfl
      omega
    · omega
  · have h₅ := spelling_length scale hs (n / 1000 / 1000) 2
    norm_num at h₅
    omega

private theorem letters_rank (s : String) : ∀ x ∈ letters s, x ≤ 26 := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
  exact min_le_left _ _

private theorem threeDigits_rank (n : ℕ) (hn : n < 1000) (b : Bool) :
    ∀ x ∈ threeDigits n b, x ≤ 26 := by
  cases b
  · simpa only [List.all_eq_true, decide_eq_true_eq] using (small_check ⟨n,hn⟩).2.2.2.1
  · simpa only [List.all_eq_true, decide_eq_true_eq] using (small_check ⟨n,hn⟩).2.2.1

private theorem group_rank (scale : ℕ → String) (n k : ℕ) (hn : n < 1000) :
    ∀ x ∈ group scale n k, x ≤ 26 := by
  by_cases hz : n = 0
  · simp [group, hz]
  match k with
  | 0 => simpa only [group, if_neg hz] using threeDigits_rank n hn true
  | 1 =>
    simp only [group, if_neg hz]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · simp at hx
      · exact threeDigits_rank n hn false x hx
    · simp [mille] at hx
      omega
  | k + 2 =>
    simp only [group, if_neg hz]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact threeDigits_rank n hn true x hx
      · exact letters_rank _ x hx
    · split at hx
      · simp at hx
      · simp at hx
        omega

private theorem spelling_rank (scale : ℕ → String) (n k : ℕ) :
    ∀ x ∈ spelling scale n k, x ≤ 26 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [spelling]
    split
    · simp
    · rename_i hz
      intro x hx
      rcases List.mem_append.mp hx with hp | hp
      · exact ih (n / 1000) (Nat.div_lt_self (by omega) (by decide)) (k+1) x hp
      · exact group_rank scale _ _ (Nat.mod_lt _ (by decide)) x hp

private theorem total_rank (w : List ℕ) (h : ∀ x ∈ w, x ≤ 26) :
    w.sum ≤ 26 * w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 26 := h a (by simp)
    have ht := ih fun x hx => h x (by simp [hx])
    simp only [List.sum_cons, List.length_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hs n hn
  by_cases h : n < 1000
  · rw [under_thousand scale n h (by omega), ← cutMatches_spec]
    exact (small_check ⟨n,h⟩).2.2.2.2 (Nat.ne_of_gt hn)
  · have hl := large_length scale hs n (by omega)
    have hr := total_rank (spelling scale n 0) (spelling_rank scale n 0)
    constructor
    · rintro ⟨i, _, hi⟩
      have ht : ((spelling scale n 0).take i).sum + ((spelling scale n 0).drop i).sum =
          (spelling scale n 0).sum := by
        rw [← List.sum_append, List.take_append_drop]
      unfold Nat.dist at hi
      omega
    · intro hn'
      simp [listed] at hn'
      omega
