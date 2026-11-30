import OMAStatements.S_arxiv_2304_13823
import Mathlib

-- Check A * M = 1 entrywise; each row of A has two nonzero entries, so
-- (A M)_{ij} = b_i M_{ij} + M_{i+1,j}. Off the diagonal the two terms cancel: the interval
-- for row i+1 is the one for row i extended by i, and the sign exponent drops by one. On the
-- diagonal the loop gives (∏ b + (-1)^{k-1}) / D = 1 and the chain gives (∏ b) / ∏ b = 1.

namespace OMA.Proof_arxiv_2304_13823

open OMA.S_arxiv_2304_13823 Fin.CommRing

theorem ofNat_val {n : ℕ} (x : Fin (n + 1)) : Fin.ofNat (n + 1) (x : ℕ) = x := by
  rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

theorem val_sub_one {n : ℕ} (a : Fin (n + 1)) (h : a ≠ 0) : ((a - 1 : Fin (n + 1)) : ℕ) + 1 = a := by
  rw [Fin.coe_sub_one, if_neg h]
  have : (a : ℕ) ≠ 0 := fun e => h (Fin.ext e)
  omega

theorem loop (n : ℕ) (hn : 1 ≤ n) (b : Fin (n + 1) → ℚ)
    (hD : ∏ t, b t + (-1) ^ (n + 1 - 1) ≠ 0) : Aloop (n + 1) b * Mloop (n + 1) b = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hne : i + 1 ≠ i := by
    intro h
    have : (1 : Fin (n + 1)) = 0 := by linear_combination h
    rw [Fin.one_eq_zero_iff] at this
    omega
  have hterm : ∀ m, Aloop (n + 1) b i m * Mloop (n + 1) b m j =
      (if m = i then b i * Mloop (n + 1) b i j else 0) +
        (if m = i + 1 then Mloop (n + 1) b (i + 1) j else 0) := by
    intro m
    unfold Aloop
    by_cases h1 : m = i
    · subst h1; simp [Ne.symm hne]
    · by_cases h2 : m = i + 1
      · subst h2; simp [hne]
      · simp [h1, h2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    unfold Mloop
    have e1 : i - 1 - i = -1 := by ring
    have e2 : i - (i + 1) = -1 := by ring
    have e3 : i + 1 - 1 - i = 0 := by ring
    rw [e1, e2, e3, sub_self]
    simp only [Fin.coe_neg_one, Fin.val_zero, pow_zero, Finset.prod_range_zero, one_mul,
      mul_one]
    have hP : b i * ∏ t ∈ Finset.range n, b (i + 1 + Fin.ofNat (n + 1) t) = ∏ t, b t := by
      have h1 : ∏ t ∈ Finset.range (n + 1), b (i + 1 + Fin.ofNat (n + 1) t) =
          (∏ t ∈ Finset.range n, b (i + 1 + Fin.ofNat (n + 1) t)) * b i := by
        rw [Finset.prod_range_succ]
        congr 2
        have hl : Fin.ofNat (n + 1) n = -1 := by
          ext
          rw [Fin.val_ofNat, Fin.coe_neg_one]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hl]
        ring
      have h2 : ∏ t ∈ Finset.range (n + 1), b (i + 1 + Fin.ofNat (n + 1) t) = ∏ t, b t := by
        rw [← Fin.prod_univ_eq_prod_range (fun t => b (i + 1 + Fin.ofNat (n + 1) t))]
        simp only [ofNat_val]
        exact Equiv.prod_comp (Equiv.addLeft (i + 1)) b
      rw [mul_comm, ← h1, h2]
    have hn1 : n + 1 - 1 = n := by omega
    rw [hn1] at hD ⊢
    rw [← mul_div_assoc, ← add_div, hP, div_self hD]
  · rw [Matrix.one_apply_ne hij]
    unfold Mloop
    have hij' : i - j ≠ 0 := sub_ne_zero.2 hij
    have hji' : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
    have e1 : i + 1 - 1 - j = i - j := by ring
    have e2 : i - 1 - j = (i - j) - 1 := by ring
    have e3 : j - (i + 1) = (j - i) - 1 := by ring
    have hL := val_sub_one (i - j) hij'
    have hS := val_sub_one (j - i) hji'
    rw [e1, e3, e2]
    set L := ((i - j - 1 : Fin (n + 1)) : ℕ)
    set S := ((j - i - 1 : Fin (n + 1)) : ℕ)
    rw [← hL, ← hS, Finset.prod_range_succ]
    have hidx : j + 1 + Fin.ofNat (n + 1) L = i := by
      simp only [L, ofNat_val]
      ring
    rw [hidx]
    ring

theorem chain (n : ℕ) (b : Fin (n + 1) → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain (n + 1) b * Mchain (n + 1) b = 1 := by
  have hP : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.2 (fun t _ => hb t)
  ext i j
  rw [Matrix.mul_apply]
  have hterm : ∀ m, Achain (n + 1) b i m * Mchain (n + 1) b m j =
      (if m = i then b i * Mchain (n + 1) b i j else 0) +
        (if (m : ℕ) = i + 1 then Mchain (n + 1) b m j else 0) := by
    intro m
    unfold Achain
    by_cases h1 : m = i
    · subst h1; simp
    · have h1' : i ≠ m := Ne.symm h1
      by_cases h2 : (m : ℕ) = i + 1
      · simp [h1, h1', h2]
      · simp [h1, h1', h2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsecond : (∑ m : Fin (n + 1), if (m : ℕ) = i + 1 then Mchain (n + 1) b m j else 0) =
      if h : (i : ℕ) + 1 < n + 1 then Mchain (n + 1) b ⟨i + 1, h⟩ j else 0 := by
    by_cases h : (i : ℕ) + 1 < n + 1
    · rw [dif_pos h]
      have : ∀ m : Fin (n + 1), ((m : ℕ) = i + 1) ↔ m = ⟨i + 1, h⟩ := by
        intro m; rw [Fin.ext_iff]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [dif_neg h]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [if_neg (by have := m.isLt; omega)]
  rw [hsecond]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hlt' : (i : ℕ) < j := hlt
    have h : (i : ℕ) + 1 < n + 1 := by have := j.isLt; omega
    rw [dif_pos h, Matrix.one_apply_ne (ne_of_lt hlt)]
    unfold Mchain
    have hle1 : i ≤ j := le_of_lt hlt
    have hle2 : (⟨i + 1, h⟩ : Fin (n + 1)) ≤ j := by
      rw [Fin.le_iff_val_le_val]; exact hlt'
    rw [if_pos hle1, if_pos hle2]
    have hset : Finset.univ.filter (fun t : Fin (n + 1) => t < ⟨i + 1, h⟩ ∨ j < t) =
        insert i (Finset.univ.filter (fun t => t < i ∨ j < t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (fun t : Fin (n + 1) => t < i ∨ j < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
      exact ⟨le_rfl, hle1⟩
    rw [hset, Finset.prod_insert hnot]
    have hexp : (j : ℕ) - i = ((j : ℕ) - (i + 1)) + 1 := by omega
    simp only [Fin.val_mk]
    rw [hexp, pow_succ]
    field_simp
    ring
  · subst heq
    rw [Matrix.one_apply_eq]
    have hz : (if h : (i : ℕ) + 1 < n + 1 then Mchain (n + 1) b ⟨i + 1, h⟩ i else 0) = 0 := by
      by_cases h : (i : ℕ) + 1 < n + 1
      · rw [dif_pos h]
        unfold Mchain
        rw [if_neg (by rw [Fin.le_iff_val_le_val]; simp)]
      · rw [dif_neg h]
    rw [hz, add_zero]
    unfold Mchain
    rw [if_pos le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hset : Finset.univ.filter (fun t : Fin (n + 1) => t < i ∨ i < t) = Finset.univ.erase i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        Fin.lt_def, ne_eq, Fin.ext_iff]
      omega
    rw [hset, ← mul_div_assoc, Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
      div_self hP]
  · rw [Matrix.one_apply_ne (ne_of_gt hgt)]
    unfold Mchain
    rw [if_neg (not_le.2 hgt), mul_zero, zero_add]
    by_cases h : (i : ℕ) + 1 < n + 1
    · rw [dif_pos h, if_neg]
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.val_mk, not_le]
      have : (j : ℕ) < i := hgt
      omega
    · rw [dif_neg h]

theorem main_proof : ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ b : Fin k → ℚ,
    (∏ t, b t + (-1) ^ (k - 1) ≠ 0 → (Aloop k b)⁻¹ = Mloop k b) ∧
    ((∀ t, b t ≠ 0) → (Achain k b)⁻¹ = Mchain k b) := by
  intro k _ hk b
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ⟨fun hD => Matrix.inv_eq_right_inv (loop n (by omega) b hD),
    fun hb => Matrix.inv_eq_right_inv (chain n b hb)⟩

end OMA.Proof_arxiv_2304_13823

open OMA.Proof_arxiv_2304_13823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := main_proof
