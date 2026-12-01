import OMAStatements.S_oeis_a373321

namespace OMA.Sol
open OMA.S_oeis_a373321

def g0 (m : ℕ) : List ℕ := if m = 0 then [] else threeDigits m true
def g1 (m : ℕ) : List ℕ :=
  if m = 0 then [] else (if m = 1 then [] else threeDigits m false) ++ mille
def sp (n : ℕ) : List ℕ := g1 (n / 1000) ++ g0 (n % 1000)

theorem group0 (scale : ℕ → String) (m : ℕ) : group scale m 0 = g0 m := by
  simp [group, g0]

theorem group1 (scale : ℕ → String) (m : ℕ) : group scale m 1 = g1 m := by
  simp [group, g1]

theorem td_bound : ∀ m < 1000, (threeDigits m true).sum ≤ 401 ∧ (threeDigits m false).sum ≤ 401 := by
  decide +kernel

theorem g0_bound (m : ℕ) (hm : m < 1000) : (g0 m).sum ≤ 401 := by
  unfold g0
  split_ifs
  · simp
  · exact (td_bound m hm).1

theorem g1_bound (m : ℕ) (hm : m < 1000) : (g1 m).sum ≤ 452 := by
  have := (td_bound m hm).2
  unfold g1
  split_ifs <;> simp [mille]
  omega

theorem map_bound (l : List Char) :
    (l.map fun c => min 26 (c.toNat - 64)).sum ≤ 26 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : min 26 (a.toNat - 64) ≤ 26 := min_le_left _ _
    omega

theorem letters_bound (s : String) : (letters s).sum ≤ 26 * s.length := by
  have := map_bound s.toList
  have e : s.toList.length = s.length := String.length_toList
  rw [e] at this
  exact this

theorem group_bound (scale : ℕ → String) (h : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (m k : ℕ) (hm : m < 1000) : (group scale m k).sum ≤ 940 + 520 * k := by
  match k with
  | 0 => rw [group0]; have := g0_bound m hm; omega
  | 1 => rw [group1]; have := g1_bound m hm; omega
  | k + 2 =>
    have h1 := (td_bound m hm).1
    have h2 := letters_bound (scale (k + 2))
    have h3 := h (k + 2) (by omega)
    unfold group
    split_ifs <;> simp <;> omega

theorem spelling_eq (scale : ℕ → String) (n k : ℕ) :
    spelling scale n k =
      if n = 0 then [] else spelling scale (n / 1000) (k + 1) ++ group scale (n % 1000) k := by
  rw [spelling]

theorem spelling_bound (scale : ℕ → String) (h : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) :
    ∀ n k : ℕ, (spelling scale n k).sum ≤ (940 + 520 * k) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rw [spelling_eq]
    split_ifs with hn
    · simp
    · have h1 := ih (n / 1000) (by omega) (k + 1)
      have h2 := group_bound scale h (n % 1000) k (Nat.mod_lt _ (by norm_num))
      rw [List.sum_append]
      have hqn : 1000 * (n / 1000) ≤ n := Nat.mul_div_le n 1000
      rw [show 940 + 520 * (k + 1) = (940 + 520 * k) + 520 by ring] at h1
      have hA : 520 ≤ 940 + 520 * k := by omega
      generalize 940 + 520 * k = A at *
      generalize n / 1000 = q at *
      generalize (spelling scale q (k + 1)).sum = S at *
      generalize (group scale (n % 1000) k).sum = G at *
      have a0 : A * 1 ≤ A * n := Nat.mul_le_mul_left _ (by omega)
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        simp at h1
        omega
      · have a1 : A * (1000 * q) ≤ A * n := Nat.mul_le_mul_left _ hqn
        have a2 : A * 1 ≤ A * q := Nat.mul_le_mul_left _ h0
        have a3 : 520 * q ≤ A * q := Nat.mul_le_mul_right _ hA
        have e1 : (A + 520) * q = A * q + 520 * q := by ring
        have e2 : A * (1000 * q) = 1000 * (A * q) := by ring
        rw [e1] at h1
        rw [e2] at a1
        rw [Nat.mul_one] at a0 a2
        generalize A * q = X at *
        generalize A * n = Y at *
        omega

theorem spelling_small (scale : ℕ → String) (n : ℕ) (hn : 0 < n) (hlt : n < 1000000) :
    spelling scale n 0 = sp n := by
  rw [spelling_eq, if_neg (by omega), spelling_eq, group0, sp]
  congr 1
  split_ifs with h0
  · simp [h0, g1]
  · have : n / 1000 / 1000 = 0 := by omega
    rw [this, spelling_eq, if_pos rfl, group1, Nat.mod_eq_of_lt (by omega)]
    simp

theorem small_check : ∀ n < 854, 0 < n →
    ((∃ i ≤ (sp n).length, Nat.dist ((sp n).take i).sum ((sp n).drop i).sum = n) ↔ n ∈ listed) := by
  decide +kernel

theorem dist_le (l : List ℕ) (i : ℕ) : Nat.dist (l.take i).sum (l.drop i).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l i
  unfold Nat.dist
  omega

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale h n hn
  by_cases h1 : n < 854
  · rw [OMA.Sol.spelling_small scale n hn (by omega)]
    exact OMA.Sol.small_check n h1 hn
  · have hnot : n ∉ OMA.S_oeis_a373321.listed := by
      simp only [OMA.S_oeis_a373321.listed, List.mem_cons, List.not_mem_nil, or_false]
      omega
    refine ⟨fun ⟨i, _, hi⟩ => ?_, fun hm => absurd hm hnot⟩
    exfalso
    have hd := OMA.Sol.dist_le (OMA.S_oeis_a373321.spelling scale n 0) i
    rw [hi] at hd
    by_cases h2 : n < 1000000
    · rw [OMA.Sol.spelling_small scale n hn h2, OMA.Sol.sp, List.sum_append] at hd
      have b1 := OMA.Sol.g1_bound (n / 1000) (by omega)
      have b0 := OMA.Sol.g0_bound (n % 1000) (Nat.mod_lt _ (by norm_num))
      omega
    · rw [OMA.Sol.spelling_eq, if_neg (by omega), OMA.Sol.spelling_eq, if_neg (by omega),
        List.sum_append, List.sum_append, OMA.Sol.group0, OMA.Sol.group1] at hd
      have b1 := OMA.Sol.g1_bound (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
      have b0 := OMA.Sol.g0_bound (n % 1000) (Nat.mod_lt _ (by norm_num))
      have b2 := OMA.Sol.spelling_bound scale h (n / 1000 / 1000) (0 + 1 + 1)
      omega
