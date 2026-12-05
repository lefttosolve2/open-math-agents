import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1


private lemma natural_hyperbolic {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (h : (1 / m : ℝ) + 1 / n + 1 / k < 1) :
    n * k + m * k + m * n < m * n * k := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul := mul_lt_mul_of_pos_right h
    (mul_pos (mul_pos hmR hnR) hkR)
  have clear :
      ((1 / m : ℝ) + 1 / n + 1 / k) * ((m : ℝ) * n * k) =
        (n : ℝ) * k + (m : ℝ) * k + (m : ℝ) * n := by
    field_simp [hmR.ne', hnR.ne', hkR.ne'] <;> ring
  rw [clear, one_mul] at hmul
  exact_mod_cast hmul

/-- A height bound for ordered signatures gives finiteness for every signature. -/
theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1.H1 := by
  intro height m n k hm hn hk h
  have hnat := natural_hyperbolic hm hn hk h
  have hbound : ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      a ^ m + b ^ n = c ^ k → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → c ≤ B := by
    rcases le_or_gt m n with hmn | hnm
    · exact height m n k hm hmn hk hnat
    · have hswap : m * k + n * k + n * m < n * m * k := by
        simpa only [Nat.add_comm (m * k) (n * k), Nat.mul_comm n m] using hnat
      obtain ⟨B, hB⟩ := height n m k hn hnm.le hk hswap
      refine ⟨B, fun a b c ha hb hc heq hcop => hB b a c hb ha hc ?_ ?_⟩
      · simpa only [Nat.add_comm] using heq
      · simpa only [Set.insert_comm b a] using hcop
  obtain ⟨B, hB⟩ := hbound
  have hfinite :
      (Set.Iic (B ^ k) ×ˢ (Set.Iic (B ^ k) ×ˢ Set.Iic B)).Finite :=
    (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
  refine hfinite.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hcop⟩
  have hcb := hB a b c ha hb hc heq hcop
  have hpow := Nat.pow_le_pow_left hcb k
  have hapow : a ≤ a ^ m := le_self_pow₀ (by omega) hm.ne'
  have hbpow : b ≤ b ^ n := le_self_pow₀ (by omega) hn.ne'
  have hal : a ≤ B ^ k := by omega
  have hbl : b ≤ B ^ k := by omega
  exact ⟨hal, hbl, hcb⟩

