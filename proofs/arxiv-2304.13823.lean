import OMAStatements.S_arxiv_2304_13823
import Mathlib

namespace OMA.S_arxiv_2304_13823

lemma fin_sub_val {k : ℕ} (x y : Fin k) :
    ((x - y : Fin k) : ℕ) = if y.val ≤ x.val then x.val - y.val else k + x.val - y.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr h
  · exact Fin.coe_sub_iff_lt.mpr (by omega)

lemma fin_add_val {k : ℕ} (x y : Fin k) :
    ((x + y : Fin k) : ℕ) = if k ≤ x.val + y.val then x.val + y.val - k else x.val + y.val :=
  Fin.val_add_eq_ite x y

lemma loop_mul (k : ℕ) [NeZero k] (hk : 2 ≤ k) (b : Fin k → ℚ)
    (hD : ∏ t, b t + (-1) ^ (k - 1) ≠ 0) : Aloop k b * Mloop k b = 1 := by
  have h1 : ((1 : Fin k) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hofNat : ∀ t, t < k → ((Fin.ofNat k t : Fin k) : ℕ) = t := fun t ht => by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht]
  ext i j
  have hik := i.isLt
  have hjk := j.isLt
  have hne : i + 1 ≠ i := by
    intro h
    have := congrArg Fin.val h
    rw [fin_add_val, h1] at this
    split_ifs at this <;> omega
  rw [Matrix.mul_apply, Finset.sum_eq_add i (i + 1) hne.symm]
  rotate_left
  · intro c _ hc
    simp [Aloop, hc.1, hc.2]
  · simp
  · simp
  have hA1 : Aloop k b i i = b i := by simp [Aloop]
  have hA2 : Aloop k b i (i + 1) = 1 := by simp [Aloop, hne]
  rw [hA1, hA2, one_mul, Matrix.one_apply]
  unfold Mloop
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have e1 : ((i - i : Fin k) : ℕ) = 0 := by
      simp only [fin_sub_val]; split_ifs <;> omega
    have e2 : ((i - 1 - i : Fin k) : ℕ) = k - 1 := by
      simp only [fin_sub_val, h1]; split_ifs <;> omega
    have e3 : ((i - (i + 1) : Fin k) : ℕ) = k - 1 := by
      simp only [fin_sub_val, fin_add_val, h1]; split_ifs <;> omega
    have e4 : ((i + 1 - 1 - i : Fin k) : ℕ) = 0 := by
      simp only [fin_sub_val, fin_add_val, h1]; split_ifs <;> omega
    rw [e1, e2, e3, e4]
    have hrot : ∏ t ∈ Finset.range k, b (i + 1 + Fin.ofNat k t) = ∏ t, b t := by
      rw [Finset.prod_range]
      simp only [Fin.ofNat_val_eq_self]
      exact Equiv.prod_comp (Equiv.addLeft (i + 1)) b
    have hlast : i + 1 + Fin.ofNat k (k - 1) = i := by
      apply Fin.ext
      simp only [fin_add_val, h1, hofNat (k - 1) (by omega)]
      split_ifs <;> omega
    have hsucc := Finset.prod_range_succ (fun t => b (i + 1 + Fin.ofNat k t)) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, hrot, hlast] at hsucc
    rw [Finset.prod_range_zero, pow_zero, one_mul, mul_one, ← mul_div_assoc, mul_comm (b i),
      ← hsucc, ← add_div, div_self hD]
  · rw [if_neg hij]
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have e1 : ((j - i : Fin k) : ℕ) = (k - ((i - j : Fin k) : ℕ) - 1) + 1 := by
      simp only [fin_sub_val]; split_ifs <;> omega
    have e2 : ((i - 1 - j : Fin k) : ℕ) = ((i - j : Fin k) : ℕ) - 1 := by
      simp only [fin_sub_val, h1]; split_ifs <;> omega
    have e3 : ((j - (i + 1) : Fin k) : ℕ) = k - ((i - j : Fin k) : ℕ) - 1 := by
      simp only [fin_sub_val, fin_add_val, h1]; split_ifs <;> omega
    have e4 : ((i + 1 - 1 - j : Fin k) : ℕ) = (((i - j : Fin k) : ℕ) - 1) + 1 := by
      simp only [fin_sub_val, fin_add_val, h1]; split_ifs <;> omega
    have hd : ((i - j : Fin k) : ℕ) - 1 < k := by
      have := (i - j).isLt
      omega
    have hlast : j + 1 + Fin.ofNat k (((i - j : Fin k) : ℕ) - 1) = i := by
      apply Fin.ext
      simp only [fin_add_val, h1, hofNat _ hd]
      simp only [fin_sub_val]
      split_ifs <;> omega
    rw [e1, e2, e3, e4, Finset.prod_range_succ, hlast, pow_succ]
    ring

lemma chain_mul (k : ℕ) (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain k b * Mchain k b = 1 := by
  have hP : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hb t)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · -- i < j
    have hik : i.val + 1 < k := by
      have := j.isLt
      have : i.val < j.val := hlt
      omega
    have hne : i ≠ (⟨i.val + 1, hik⟩ : Fin k) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Finset.sum_eq_add i ⟨i.val + 1, hik⟩ hne]
    rotate_left
    · intro c _ hc
      have hc2 : ¬ (c.val = i.val + 1) := fun h => hc.2 (Fin.ext h)
      simp [Achain, hc.1, hc2]
    · simp
    · simp
    have hA1 : Achain k b i i = b i := by simp [Achain]
    have hA2 : Achain k b i ⟨i.val + 1, hik⟩ = 1 := by
      have : ¬ ((⟨i.val + 1, hik⟩ : Fin k) = i) := fun h => hne h.symm
      simp [Achain, this]
    have hle1 : i ≤ j := le_of_lt hlt
    have hle2 : (⟨i.val + 1, hik⟩ : Fin k) ≤ j := by
      show i.val + 1 ≤ j.val
      exact hlt
    have hfilt : Finset.univ.filter (fun t : Fin k => t < (⟨i.val + 1, hik⟩ : Fin k) ∨ j < t)
        = insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [Fin.ext_iff]
      simp only [Fin.lt_def]
      omega
    have hnotin : i ∉ Finset.univ.filter (fun t : Fin k => t < i ∨ j < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      have : i.val < j.val := hlt
      omega
    have hexp : (j : ℕ) - (i : ℕ) = ((j : ℕ) - (i.val + 1)) + 1 := by
      have : i.val < j.val := hlt
      omega
    rw [hA1, hA2, one_mul, if_neg (ne_of_lt hlt)]
    simp only [Mchain]
    rw [if_pos hle1, if_pos hle2, hfilt, Finset.prod_insert hnotin, hexp, pow_succ]
    ring
  · -- i = j
    subst heq
    rw [if_pos rfl, Finset.sum_eq_single i]
    rotate_left
    · intro c _ hc
      by_cases h : c.val = i.val + 1
      · have : ¬ (c ≤ i) := by
          rw [Fin.le_def]; omega
        simp [Mchain, this]
      · simp [Achain, hc, h]
    · simp
    have hA1 : Achain k b i i = b i := by simp [Achain]
    have hfilt : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [Ne, Fin.ext_iff]
      simp only [Fin.lt_def]
      omega
    rw [hA1]
    simp only [Mchain]
    rw [if_pos le_rfl, hfilt, Nat.sub_self, pow_zero, one_mul, ← mul_div_assoc,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i), div_self hP]
  · -- j < i
    rw [if_neg (ne_of_gt hgt)]
    apply Finset.sum_eq_zero
    intro c _
    have hgt' : j.val < i.val := hgt
    by_cases h1 : c = i
    · subst h1
      have : ¬ (c ≤ j) := by rw [Fin.le_def]; omega
      simp [Mchain, this]
    · by_cases h2 : c.val = i.val + 1
      · have : ¬ (c ≤ j) := by rw [Fin.le_def]; omega
        simp [Mchain, this]
      · simp [Achain, h1, h2]

end OMA.S_arxiv_2304_13823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k _ hk b
  exact ⟨fun hD => Matrix.inv_eq_right_inv (OMA.S_arxiv_2304_13823.loop_mul k hk b hD),
    fun hb => Matrix.inv_eq_right_inv (OMA.S_arxiv_2304_13823.chain_mul k b hb)⟩
