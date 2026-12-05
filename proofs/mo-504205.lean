import OMAStatements.S_mo_504205
import Mathlib

lemma alt_bound : ∀ (L : ℕ) (a : ℕ → ℝ), (∀ i, 0 < a i) → (∀ i, a (i + 1) < a i) →
    0 ≤ ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * a i ∧
    ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * a i ≤ a 0 ∧
    (0 < L → 0 < ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * a i) := by
  intro L
  induction L with
  | zero =>
    intro a hp hd
    refine ⟨by simp, by simpa using (hp 0).le, fun h => absurd h (lt_irrefl 0)⟩
  | succ L ih =>
    intro a hp hd
    have h := ih (fun i => a (i + 1)) (fun i => hp (i + 1)) (fun i => hd (i + 1))
    have e : ∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i * a i
        = a 0 - ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * a (i + 1) := by
      rw [Finset.sum_range_succ']
      have e' : ∑ i ∈ Finset.range L, (-1 : ℝ) ^ (i + 1) * a (i + 1)
          = -∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * a (i + 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e']
      ring
    rw [e]
    have h0 := hd 0
    obtain ⟨h1, h2, _⟩ := h
    refine ⟨by linarith, by linarith, fun _ => by linarith⟩

lemma alt_recip (y : ℝ) (hy : 0 < y) (L : ℕ) :
    0 ≤ ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * (1 / (y + i)) ∧
    (0 < L → 0 < ∑ i ∈ Finset.range L, (-1 : ℝ) ^ i * (1 / (y + i))) := by
  have hp : ∀ i : ℕ, 0 < 1 / (y + (i : ℝ)) := fun i =>
    one_div_pos.mpr (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hd : ∀ i : ℕ, 1 / (y + ((i + 1 : ℕ) : ℝ)) < 1 / (y + (i : ℝ)) := fun i =>
    one_div_lt_one_div_of_lt (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
      (by push_cast; linarith)
  have h := alt_bound L (fun i => 1 / (y + (i : ℝ))) hp hd
  exact ⟨h.1, h.2.2⟩

lemma left_part (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / (x - k)
      = (-1) ^ (m + 1) * ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (1 / (x - m + 1 + i)) := by
  rw [← Finset.sum_range_reflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := Finset.mem_range.mp hi
  obtain ⟨r, rfl⟩ : ∃ r, m = i + 1 + r := ⟨m - 1 - i, by omega⟩
  have e1 : i + 1 + r - 1 - i = r := by omega
  rw [e1]
  have hd : x - ((i + 1 + r : ℕ) : ℝ) + 1 + i = x - r := by push_cast; ring
  rw [hd]
  have hs : (-1 : ℝ) ^ (i + 1 + r + 1) * (-1) ^ i = (-1) ^ r := by
    have h2 : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ (i + 1 + r + 1) * (-1) ^ i = (-1) ^ r * ((-1) ^ i * (-1) ^ i) := by ring
      _ = (-1) ^ r := by rw [h2, mul_one]
  rw [← mul_assoc, hs]
  ring

lemma right_part (m n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Ico m (n + 1), (-1 : ℝ) ^ k / (x - k)
      = (-1) ^ (m + 1) * ∑ i ∈ Finset.range (n + 1 - m), (-1 : ℝ) ^ i * (1 / ((m : ℝ) - x + i)) := by
  rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (m : ℝ) - x + i = -(x - ((m + i : ℕ) : ℝ)) := by push_cast; ring
  rw [hd, div_neg]
  ring

lemma S_ne (n : ℕ) (x : ℝ) (hx : ∀ k, k ≤ n → x ≠ (k : ℝ)) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = min (n + 1) ⌈x⌉₊ := ⟨_, rfl⟩
  have hmle : m ≤ n + 1 := by omega
  have hlt : ∀ k, k < m → (k : ℝ) < x := fun k hk => Nat.lt_ceil.mp (by omega)
  have hgt : m ≤ n → x < (m : ℝ) := by
    intro hmn
    have h1 : ⌈x⌉₊ ≤ m := by omega
    exact lt_of_le_of_ne (Nat.ceil_le.mp h1) (hx m hmn)
  rw [← Finset.sum_range_add_sum_Ico _ hmle, left_part, right_part, ← mul_add]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  apply ne_of_gt
  have hB0 : 0 ≤ ∑ i ∈ Finset.range (n + 1 - m), (-1 : ℝ) ^ i * (1 / ((m : ℝ) - x + i)) := by
    rcases Nat.lt_or_ge n m with h | h
    · have h' : n + 1 - m = 0 := by omega
      rw [h']
      simp
    · exact (alt_recip ((m : ℝ) - x) (by linarith [hgt h]) (n + 1 - m)).1
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have hmn : m ≤ n := by omega
    have hB := (alt_recip ((m : ℝ) - x) (by linarith [hgt hmn]) (n + 1 - m)).2 (by omega)
    have hA0 : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (1 / (x - m + 1 + i)) = 0 := by
      rw [h0]
      simp
    linarith
  · have hy : 0 < x - m + 1 := by
      have h1 := hlt (m - 1) (by omega)
      rw [Nat.cast_pred hpos] at h1
      linarith
    have hA := (alt_recip (x - m + 1) hy m).2 hpos
    linarith

lemma P_eq (n : ℕ) (x : ℝ) (hx : ∀ k ∈ Finset.range (n + 1), x - (k : ℝ) ≠ 0) :
    OMA.S_mo_504205.P n x = (∏ j ∈ Finset.range (n + 1), (x - (j : ℝ))) *
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
  unfold OMA.S_mo_504205.P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (x - (k : ℝ)) * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - (j : ℝ))
      = ∏ j ∈ Finset.range (n + 1), (x - (j : ℝ)) :=
    Finset.mul_prod_erase (Finset.range (n + 1)) (fun j : ℕ => x - (j : ℝ)) hk
  have hk0 := hx k hk
  rw [← h]
  field_simp

lemma P_at_nat (n k₀ : ℕ) (hk : k₀ ∈ Finset.range (n + 1)) :
    OMA.S_mo_504205.P n (k₀ : ℝ) ≠ 0 := by
  unfold OMA.S_mo_504205.P
  rw [Finset.sum_eq_single k₀]
  · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjk : j ≠ k₀ := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h => hjk (Nat.cast_injective h).symm)
  · intro k _ hne
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hk⟩) (sub_self _)
  · intro h
    exact absurd hk h

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  by_cases hx : ∃ k ∈ Finset.range (n + 1), x = (k : ℝ)
  · obtain ⟨k, hk, rfl⟩ := hx
    exact P_at_nat n k hk
  · have hx' : ∀ k ∈ Finset.range (n + 1), x ≠ (k : ℝ) := fun k hk h => hx ⟨k, hk, h⟩
    rw [P_eq n x (fun k hk => sub_ne_zero.mpr (hx' k hk))]
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      exact fun k hk => sub_ne_zero.mpr (hx' k hk)
    · exact S_ne n x (fun k hk => hx' k (Finset.mem_range.mpr (by omega)))
