import OMAStatements.S_arxiv_2304_13823

namespace OMA.P_arxiv_2304_13823

open OMA.S_arxiv_2304_13823

private lemma loop_mul_eq_one (k : ℕ) [NeZero k] (hk : 2 ≤ k) (b : Fin k → ℚ)
    (hden : ∏ t, b t + (-1) ^ (k - 1) ≠ 0) :
    Aloop k b * Mloop k b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hval1 : ((1 : Fin k) : ℕ) = 1 := by
    change 1 % k = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval_neg1 : ((-1 : Fin k) : ℕ) = k - 1 := by
    rw [Fin.val_neg', hval1, Nat.mod_eq_of_lt (by omega)]
  have hi_ne : i + 1 ≠ i := by
    intro h
    have h1 : (1 : Fin k) = 0 := by simpa using congrArg (fun x => x - i) h
    have hval : ((1 : Fin k) : ℕ) = 0 := congrArg Fin.val h1
    omega
  have hsum : ∑ r : Fin k, Aloop k b i r * Mloop k b r j =
      b i * Mloop k b i j + Mloop k b (i + 1) j := by
    rw [Finset.sum_eq_add i (i + 1) hi_ne.symm]
    · simp [Aloop, hi_ne]
    · rintro r _ ⟨hri, hri1⟩
      simp [Aloop, hri, hri1]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro h; exact absurd (Finset.mem_univ (i + 1)) h
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Mloop, sub_self, Fin.val_zero, pow_zero, one_mul]
    have hsub1 : ((i - 1 - i : Fin k) : ℕ) = k - 1 := by
      have : i - 1 - i = -1 := by abel
      rw [this, hval_neg1]
    have hsub2 : ((i - (i + 1) : Fin k) : ℕ) = k - 1 := by
      have : i - (i + 1) = -1 := by abel
      rw [this, hval_neg1]
    have hsub3 : ((i + 1 - 1 - i : Fin k) : ℕ) = 0 := by
      have : i + 1 - 1 - i = 0 := by abel
      rw [this]; rfl
    rw [hsub1, hsub2, hsub3, Finset.range_zero, Finset.prod_empty, mul_one]
    have hprod_all : b i * ∏ t ∈ Finset.range (k - 1), b (i + 1 + Fin.ofNat k t) = ∏ t : Fin k, b t := by
      have hbij : ∏ t ∈ Finset.range k, b (i + Fin.ofNat k t) = ∏ t : Fin k, b t := by
        refine Finset.prod_bij (fun t _ => i + Fin.ofNat k t) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_range] at ht₁ ht₂
          have h0 : Fin.ofNat k t₁ = Fin.ofNat k t₂ := add_left_cancel heq
          have hv := congrArg Fin.val h0
          simpa [Fin.val_ofNat, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using hv
        · intro x _
          refine ⟨((x - i : Fin k) : ℕ), Finset.mem_range.mpr (x - i).isLt, ?_⟩
          have : Fin.ofNat k ((x - i : Fin k) : ℕ) = x - i := by
            ext; simp
          rw [this, add_sub_cancel]
      rw [← hbij]
      have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
      rw [hrange, Finset.prod_range_succ']
      simp only [Fin.ofNat_zero, add_zero, mul_comm (b i)]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_ofNat, hval1]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1
      ring
    rw [mul_div_assoc', ← add_div, hprod_all, div_self hden]
  · simp only [hij, ↓reduceIte, Mloop]
    set m : ℕ := ((i - 1 - j : Fin k) : ℕ)
    have hm_lt : m < k - 1 := by
      have hne : i - 1 - j ≠ -1 := by
        intro h
        apply hij
        have := congrArg (fun x => x + j + 1) h
        simpa [sub_add_cancel] using this
      have hle : m < k := (i - 1 - j).isLt
      have hne_val : m ≠ k - 1 := by
        intro hval
        apply hne
        ext
        rw [hval_neg1]
        exact hval
      omega
    have hm_succ : ((i + 1 - 1 - j : Fin k) : ℕ) = m + 1 := by
      have h1 : i + 1 - 1 - j = (i - 1 - j) + 1 := by abel
      rw [h1, Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
    have hpow_eq : ((j - i : Fin k) : ℕ) = ((j - (i + 1) : Fin k) : ℕ) + 1 := by
      have h1 : j - i = (j - (i + 1)) + 1 := by abel
      have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have hlt : ((j - (i + 1) : Fin k) : ℕ) + 1 < k := by
        have hne2 : j - (i + 1) ≠ -1 := by
          intro h
          apply hne
          rw [h1, h]; abel
        have hlt2 : ((j - (i + 1) : Fin k) : ℕ) < k := (j - (i + 1)).isLt
        have hne_val : ((j - (i + 1) : Fin k) : ℕ) ≠ k - 1 := by
          intro hval
          apply hne2
          ext
          rw [hval_neg1]
          exact hval
        omega
      rw [h1, Fin.val_add, hval1, Nat.mod_eq_of_lt hlt]
    have hlast : j + 1 + Fin.ofNat k m = i := by
      have : Fin.ofNat k m = i - 1 - j := by
        ext; simp [m]
      rw [this]; abel
    rw [hm_succ, Finset.prod_range_succ, hlast, hpow_eq, pow_succ]
    ring

private lemma chain_mul_eq_one (k : ℕ) (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    Achain k b * Mchain k b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hPne : ∏ t : Fin k, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hb t
  by_cases hlast : (i : ℕ) + 1 < k
  · let i1 : Fin k := ⟨(i : ℕ) + 1, hlast⟩
    have hi_ne : i ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [i1] at this
      omega
    have hsum : ∑ r : Fin k, Achain k b i r * Mchain k b r j =
        b i * Mchain k b i j + Mchain k b i1 j := by
      rw [Finset.sum_eq_add i i1 hi_ne]
      · simp [Achain, i1, hi_ne.symm]
      · rintro r _ ⟨hri, hri1⟩
        have hrval : (r : ℕ) ≠ (i : ℕ) + 1 := by
          intro h; apply hri1; ext; exact h
        simp [Achain, hri, hrval]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro h; exact absurd (Finset.mem_univ i1) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i1 ≤ i := by
        show ¬ (i : ℕ) + 1 ≤ (i : ℕ); omega
      simp only [↓reduceIte, Mchain, le_refl, hnot, add_zero, Nat.sub_self, pow_zero, one_mul]
      have hfil : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ne_iff_lt_or_gt.symm
      rw [hfil, mul_div_assoc', Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), div_self hPne]
    · simp only [hij, ↓reduceIte]
      by_cases hle : i ≤ j
      · have hle1 : i1 ≤ j := by
          have hlt : i < j := lt_of_le_of_ne hle hij
          exact hlt
        simp only [Mchain, hle, hle1, ↓reduceIte]
        have hfil : Finset.univ.filter (fun t : Fin k => t < i1 ∨ j < t) =
            insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ht
            rcases ht with ht | ht
            · have ht' : (t : ℕ) < (i : ℕ) + 1 := ht
              by_cases hti : t = i
              · exact Or.inl hti
              · right; left
                have : (t : ℕ) ≠ (i : ℕ) := fun h => hti (Fin.ext h)
                show (t : ℕ) < (i : ℕ); omega
            · exact Or.inr (Or.inr ht)
          · rintro (hti | ht | ht)
            · subst hti; left; show (t : ℕ) < (t : ℕ) + 1; omega
            · left; exact lt_trans ht (show (i : ℕ) < (i : ℕ) + 1 by omega)
            · right; exact ht
        have hi_not : i ∉ Finset.univ.filter (fun t : Fin k => t < i ∨ j < t) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
          exact ⟨le_rfl, hle⟩
        rw [hfil, Finset.prod_insert hi_not]
        have hsub : (j : ℕ) - (i : ℕ) = ((j : ℕ) - (i1 : ℕ)) + 1 := by
          dsimp only [i1]
          have : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hle (Fin.val_ne_of_ne hij)
          omega
        rw [hsub, pow_succ]
        ring
      · have hle1 : ¬ i1 ≤ j := by
          intro h
          apply hle
          exact le_trans (show i ≤ i1 by show (i : ℕ) ≤ (i : ℕ) + 1; omega) h
        simp [Mchain, hle, hle1]
  · have hsum : ∑ r : Fin k, Achain k b i r * Mchain k b r j = b i * Mchain k b i j := by
      rw [Finset.sum_eq_single i]
      · simp [Achain]
      · intro r _ hri
        have hrval : (r : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp [Achain, hri, hrval]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Mchain, le_refl, Nat.sub_self, pow_zero, one_mul]
      have hfil : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ne_iff_lt_or_gt.symm
      rw [hfil, mul_div_assoc', Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), div_self hPne]
    · have hnot : ¬ i ≤ j := by
        intro h
        have h1 : (i : ℕ) ≤ (j : ℕ) := h
        have h2 : (j : ℕ) < k := j.isLt
        have h3 : (i : ℕ) = (j : ℕ) := by omega
        exact hij (Fin.ext h3)
      simp [Mchain, hij, hnot]

theorem solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k _ hk b
  refine ⟨fun hden => ?_, fun hb => ?_⟩
  · exact Matrix.inv_eq_right_inv (loop_mul_eq_one k hk b hden)
  · exact Matrix.inv_eq_right_inv (chain_mul_eq_one k b hb)

end OMA.P_arxiv_2304_13823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main :=
  OMA.P_arxiv_2304_13823.solution
