import OMAReductions.R_oeis_a351064_R1
import Mathlib

-- Step oeis-a351064.R1.H1: hypothesis H1 of reduction oeis-a351064.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 71 → ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔ n ∈ ({15, 23, 55, 62, 71} : Finset ℕ))
-- Method: for n ≤ 71 a summand b ^ e with b ≥ 2 has e ≤ 6, so every representation is c ones (base 1)
-- plus at most one power b ^ e for each e ∈ [2, 6]; a kernel `decide` over these finitely many shapes shows
-- the five listed values need five summands, and explicit representations settle every other case.

namespace OMA.A351064H1

open OMA.S_oeis_a351064

def ind (v : ℕ) : ℕ := if v = 0 then 0 else 1

def Pw (k v : ℕ) : Prop := v = 0 ∨ ∃ b, 2 ≤ b ∧ v = b ^ k ∧ b ^ k ≤ 71

theorem reduce (n m : ℕ) (hn : n ≤ 71) (h : HasRepresentation n m) :
    ∃ c v2 v3 v4 v5 v6 : ℕ, Pw 2 v2 ∧ Pw 3 v3 ∧ Pw 4 v4 ∧ Pw 5 v5 ∧ Pw 6 v6 ∧
      n = c + (v2 + v3 + v4 + v5 + v6) ∧
      m = c + (ind v2 + ind v3 + ind v4 + ind v5 + ind v6) := by
  obtain ⟨S, base, hcard, hS, hsum⟩ := h
  set T := S.filter (fun e => 2 ≤ base e) with hTdef
  set U := S.filter (fun e => ¬ 2 ≤ base e) with hUdef
  set f : ℕ → ℕ := fun e => if e ∈ T then base e ^ e else 0 with hfdef
  have hU : ∑ e ∈ U, base e ^ e = U.card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro e he
    rw [hUdef, Finset.mem_filter] at he
    have := (hS e he.1).2
    have h1 : base e = 1 := by omega
    rw [h1, one_pow]
  have hsplit : ∑ e ∈ S, base e ^ e = ∑ e ∈ T, base e ^ e + ∑ e ∈ U, base e ^ e :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hcsplit : S.card = T.card + U.card := (Finset.card_filter_add_card_filter_not _).symm
  have hT : T ⊆ Finset.Icc 2 6 := by
    intro e he
    rw [hTdef, Finset.mem_filter] at he
    have h2e := (hS e he.1).1
    have hle : base e ^ e ≤ 71 := by
      have := Finset.single_le_sum (f := fun x => base x ^ x) (fun _ _ => Nat.zero_le _) he.1
      try simp only at this
      omega
    have h3 : 2 ^ e ≤ base e ^ e := Nat.pow_le_pow_left he.2 e
    have h6 : e ≤ 6 := by
      by_contra hc
      have : 2 ^ 7 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      omega
    rw [Finset.mem_Icc]
    omega
  have hTsum : ∑ e ∈ T, base e ^ e = ∑ e ∈ Finset.Icc 2 6, f e := by
    rw [hfdef, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT]
  have hTcard : T.card = ∑ e ∈ Finset.Icc 2 6, ind (f e) := by
    rw [Finset.card_eq_sum_ones, ← Finset.inter_eq_right.mpr hT, ← Finset.sum_ite_mem]
    apply Finset.sum_congr rfl
    intro e _
    simp only [hfdef, ind]
    by_cases h1 : e ∈ T
    · have hb : 2 ≤ base e := by
        rw [hTdef, Finset.mem_filter] at h1
        exact h1.2
      have : base e ^ e ≠ 0 := by positivity
      rw [if_pos h1, if_pos h1, if_neg this]
    · simp [h1]
  have hP : ∀ k, Pw k (f k) := by
    intro k
    by_cases hk : k ∈ T
    · right
      have hb : 2 ≤ base k := by
        rw [hTdef, Finset.mem_filter] at hk
        exact hk.2
      have hle : base k ^ k ≤ 71 := by
        have hk1 : k ∈ S := (Finset.mem_filter.mp (hTdef ▸ hk)).1
        have := Finset.single_le_sum (f := fun x => base x ^ x) (fun _ _ => Nat.zero_le _) hk1
        try simp only at this
        omega
      exact ⟨base k, hb, by simp [hfdef, hk], hle⟩
    · left
      simp [hfdef, hk]
  have hI : Finset.Icc 2 6 = {2, 3, 4, 5, 6} := by decide
  rw [hI] at hTsum hTcard
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hTsum hTcard
  refine ⟨U.card, f 2, f 3, f 4, f 5, f 6, hP 2, hP 3, hP 4, hP 5, hP 6, ?_, ?_⟩
  · omega
  · omega

theorem mem2 (v : ℕ) (h : Pw 2 v) : v ∈ [0, 4, 9, 16, 25, 36, 49, 64] := by
  rcases h with rfl | ⟨b, hb, rfl, hle⟩
  · simp
  · have : b ≤ 8 := by
      by_contra hc
      have : 9 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases b <;> simp

theorem mem3 (v : ℕ) (h : Pw 3 v) : v ∈ [0, 8, 27, 64] := by
  rcases h with rfl | ⟨b, hb, rfl, hle⟩
  · simp
  · have : b ≤ 4 := by
      by_contra hc
      have : 5 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    interval_cases b <;> simp

theorem memk (k v : ℕ) (hk : 4 ≤ k) (h : Pw k v) : v = 0 ∨ v = 2 ^ k := by
  rcases h with rfl | ⟨b, hb, rfl, hle⟩
  · simp
  · have : b ≤ 2 := by
      by_contra hc
      have h1 : 3 ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at h2
      omega
    right
    have : b = 2 := by omega
    rw [this]

theorem table : ∀ n ∈ [15, 23, 55, 62, 71], ∀ v2 ∈ [0, 4, 9, 16, 25, 36, 49, 64],
    ∀ v3 ∈ [0, 8, 27, 64], ∀ v4 ∈ [0, 16], ∀ v5 ∈ [0, 32], ∀ v6 ∈ [0, 64],
    v2 + v3 + v4 + v5 + v6 ≤ n →
      5 ≤ (n - (v2 + v3 + v4 + v5 + v6)) + (ind v2 + ind v3 + ind v4 + ind v5 + ind v6) := by
  decide +kernel

theorem noSmallRep (n m : ℕ) (hn : n ∈ [15, 23, 55, 62, 71]) (hm : m < 5)
    (hr : HasRepresentation n m) : False := by
  have hn71 : n ≤ 71 := by simp at hn; omega
  obtain ⟨c, v2, v3, v4, v5, v6, h2, h3, h4, h5, h6, hs, hc⟩ := reduce n m hn71 hr
  have m4 : v4 ∈ [0, 16] := by
    rcases memk 4 v4 (le_refl _) h4 with h | h <;> simp [h]
  have m5 : v5 ∈ [0, 32] := by
    rcases memk 5 v5 (by norm_num) h5 with h | h <;> simp [h]
  have m6 : v6 ∈ [0, 64] := by
    rcases memk 6 v6 (by norm_num) h6 with h | h <;> simp [h]
  have := table n hn v2 (mem2 v2 h2) v3 (mem3 v3 h3) v4 m4 v5 m5 v6 m6 (by omega)
  omega

end OMA.A351064H1

open OMA.S_oeis_a351064 OMA.A351064H1 in
theorem OMA.solution : OMA.R_oeis_a351064_R1.H1 := by
  intro n h0 h71
  interval_cases n
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({7} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({7, 8} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({2} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 7} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 7, 8} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({3} : Finset ℕ), fun e => ([0, 0, 1, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({2} : Finset ℕ), fun e => ([0, 0, 3, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 7} : Finset ℕ), fun e => ([0, 0, 3, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 7, 8} : Finset ℕ), fun e => ([0, 0, 3, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 3} : Finset ℕ), fun e => ([0, 0, 2, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 3, 7} : Finset ℕ), fun e => ([0, 0, 2, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 3, 7, 8} : Finset ℕ), fun e => ([0, 0, 2, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_true ⟨⟨({2, 3, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 2, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩, fun m hm hr => noSmallRep _ m (by decide) hm hr⟩ (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({4} : Finset ℕ), fun e => ([0, 0, 1, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({4, 7} : Finset ℕ), fun e => ([0, 0, 1, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({4, 7, 8} : Finset ℕ), fun e => ([0, 0, 1, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({4, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 4} : Finset ℕ), fun e => ([0, 0, 2, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 4, 7} : Finset ℕ), fun e => ([0, 0, 2, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 4, 7, 8} : Finset ℕ), fun e => ([0, 0, 2, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_true ⟨⟨({2, 4, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 2, 1, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩, fun m hm hr => noSmallRep _ m (by decide) hm hr⟩ (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({3, 4} : Finset ℕ), fun e => ([0, 0, 1, 2, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({2} : Finset ℕ), fun e => ([0, 0, 5, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 7} : Finset ℕ), fun e => ([0, 0, 5, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({3} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({3, 7} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({3, 7, 8} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({3, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 3} : Finset ℕ), fun e => ([0, 0, 2, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({5} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({5, 7} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({5, 7, 8} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({5, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({2} : Finset ℕ), fun e => ([0, 0, 6, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 7} : Finset ℕ), fun e => ([0, 0, 6, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 7, 8} : Finset ℕ), fun e => ([0, 0, 6, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 6, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({3, 5} : Finset ℕ), fun e => ([0, 0, 1, 2, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 5} : Finset ℕ), fun e => ([0, 0, 3, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 5, 7} : Finset ℕ), fun e => ([0, 0, 3, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({3, 4} : Finset ℕ), fun e => ([0, 0, 1, 3, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 3} : Finset ℕ), fun e => ([0, 0, 6, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 3, 7} : Finset ℕ), fun e => ([0, 0, 6, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 3, 7, 8} : Finset ℕ), fun e => ([0, 0, 6, 2, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 3, 4} : Finset ℕ), fun e => ([0, 0, 2, 3, 2, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({4, 5} : Finset ℕ), fun e => ([0, 0, 1, 1, 2, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({2} : Finset ℕ), fun e => ([0, 0, 7, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 7} : Finset ℕ), fun e => ([0, 0, 7, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 7, 8} : Finset ℕ), fun e => ([0, 0, 7, 1, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 3} : Finset ℕ), fun e => ([0, 0, 5, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 3, 7} : Finset ℕ), fun e => ([0, 0, 5, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 3, 7, 8} : Finset ℕ), fun e => ([0, 0, 5, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_true ⟨⟨({2, 3, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 5, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩, fun m hm hr => noSmallRep _ m (by decide) hm hr⟩ (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({3, 4, 5} : Finset ℕ), fun e => ([0, 0, 1, 2, 2, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 5} : Finset ℕ), fun e => ([0, 0, 5, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 5, 7} : Finset ℕ), fun e => ([0, 0, 5, 1, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({3, 5} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({3, 5, 7} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({3, 5, 7, 8} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_true ⟨⟨({3, 5, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 3, 1, 2, 1] : List ℕ).getD e 1, by decide +kernel⟩, fun m hm hr => noSmallRep _ m (by decide) hm hr⟩ (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 3} : Finset ℕ), fun e => ([0, 0, 6, 3, 1, 1, 1] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 1 (by norm_num) ⟨({6} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({6, 7} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({6, 7, 8} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({6, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 1, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 2 (by norm_num) ⟨({2, 6} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 3 (by norm_num) ⟨({2, 6, 7} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_false (fun h => h.2 4 (by norm_num) ⟨({2, 6, 7, 8} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩) (by decide)
  · exact iff_of_true ⟨⟨({2, 6, 7, 8, 9} : Finset ℕ), fun e => ([0, 0, 2, 1, 1, 1, 2] : List ℕ).getD e 1, by decide +kernel⟩, fun m hm hr => noSmallRep _ m (by decide) hm hr⟩ (by decide)
