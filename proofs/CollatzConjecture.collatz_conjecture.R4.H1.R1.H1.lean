import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R4.H1.R1.H1`

Proves that natural density zero implies logarithmic density zero in `ℚ`:
1. Cauchy condensation lower bound `k / 2 ≤ ∑_{1 ≤ n < 2 ^ k} 1 / n`.
2. Dyadic block upper bound: when `m * |P ∩ [2, 2 ^ (j + 1))| ≤ 2 ^ (j + 1)`, the harmonic sum of
   `P` on `[2 ^ j, 2 ^ (j + 1))` is at most `2 / m`.
3. Summing dyadic blocks from `2 ^ J` up to `2 ^ (⌊log₂ X⌋ + 1)` with `m = 8 * d` gives total
   weighted sum `≤ d * 2 ^ J + (⌊log₂ X⌋ + 1) / 4 < ⌊log₂ X⌋ / 2 ≤ ∑_{1 ≤ n < X} 1 / n`.
-/

private lemma harmonic_pow_two_ge (k : ℕ) :
    (k : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ k), (1 : ℚ) / (n : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        simp only [Finset.mem_Ico] at hx₁ hx₂
        omega
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.sum_union hdisj]
    have hblock : (1 : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℚ) / (n : ℚ) := by
      have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
          (1 : ℚ) / (2 ^ (k + 1) : ℚ) ≤ (1 : ℚ) / (n : ℚ) := by
        intro n hn
        simp only [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
        have hn_le : (n : ℚ) ≤ (2 ^ (k + 1) : ℚ) := by exact_mod_cast hn.2.le
        exact one_div_le_one_div_of_le hn_pos hn_le
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℚ) = (2 ^ k : ℚ) := by
        have hnat : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
        rw [hnat]
        push_cast
        rfl
      rw [hcard] at hsum
      have hhalf : (1 : ℚ) / 2 = (2 ^ k : ℚ) * ((1 : ℚ) / (2 ^ (k + 1) : ℚ)) := by
        have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
        rw [pow_succ]
        field_simp
      linarith
    push_cast
    linarith

private lemma dyadic_block_le (P : ℕ → Prop) [DecidablePred P] {j m : ℕ}
    (hj : 1 ≤ j) (hm : 0 < m)
    (hdens : m * ((Finset.Ico 2 (2 ^ (j + 1))).filter P).card ≤ 2 ^ (j + 1)) :
    ∑ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P, (1 : ℚ) / n ≤ (2 : ℚ) / m := by
  have h2j : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hterm : ∀ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P,
      (1 : ℚ) / n ≤ (1 : ℚ) / (2 ^ j : ℚ) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    have hpos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
    have hle : (2 ^ j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn.1.1
    exact one_div_le_one_div_of_le hpos hle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P ⊆
      (Finset.Ico 2 (2 ^ (j + 1))).filter P :=
    Finset.filter_subset_filter P (Finset.Ico_subset_Ico_left h2j)
  have hcard_le : ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P).card ≤
      ((Finset.Ico 2 (2 ^ (j + 1))).filter P).card := Finset.card_le_card hsub
  have hmul_nat : m * ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P).card ≤ 2 ^ (j + 1) :=
    (Nat.mul_le_mul_left m hcard_le).trans hdens
  have hmul_q : (m : ℚ) * (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P).card : ℚ) ≤
      (2 ^ (j + 1) : ℚ) := by
    exact_mod_cast hmul_nat
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have h2j_pos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
  have hfrac : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P).card : ℚ) *
      ((1 : ℚ) / (2 ^ j : ℚ)) ≤ (2 : ℚ) / m := by
    rw [mul_one_div, div_le_div_iff₀ h2j_pos hm_pos, mul_comm]
    have h2j1 : (2 ^ (j + 1) : ℚ) = 2 * (2 ^ j : ℚ) := by rw [pow_succ]; ring
    linarith [hmul_q, h2j1]
  exact hsum.trans hfrac

private lemma dyadic_tail_le (P : ℕ → Prop) [DecidablePred P] {J K m : ℕ}
    (hJK : J ≤ K)
    (hblk : ∀ j, J ≤ j →
      ∑ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P, (1 : ℚ) / n ≤ (2 : ℚ) / m) :
    ∑ n ∈ (Finset.Ico (2 ^ J) (2 ^ K)).filter P, (1 : ℚ) / n ≤
      ((K - J : ℕ) : ℚ) * ((2 : ℚ) / m) := by
  induction K, hJK using Nat.le_induction with
  | base => simp
  | succ K hJK ih =>
    have h1 : 2 ^ J ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hJK
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K)
    have hdisj : Disjoint ((Finset.Ico (2 ^ J) (2 ^ K)).filter P)
        ((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter P) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
        omega
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.sum_union hdisj]
    have hstep := hblk K hJK
    have hsub : ((K + 1 - J : ℕ) : ℚ) = ((K - J : ℕ) : ℚ) + 1 := by
      have hnat : K + 1 - J = (K - J) + 1 := by omega
      rw [hnat]
      push_cast
      rfl
    rw [hsub]
    linarith

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1.H1 := by
  intro P _ hdens d hd
  let m : ℕ := 8 * d
  have hm : 0 < m := by omega
  obtain ⟨N₀, hN₀⟩ := hdens m hm
  let J : ℕ := max 1 N₀
  have hJ1 : 1 ≤ J := le_max_left 1 N₀
  have hJN₀ : N₀ ≤ J := le_max_right 1 N₀
  have hblk : ∀ j, J ≤ j →
      ∑ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter P, (1 : ℚ) / n ≤ (2 : ℚ) / m := by
    intro j hj
    have hpow : N₀ ≤ 2 ^ (j + 1) := by
      calc N₀ ≤ J := hJN₀
      _ ≤ j := hj
      _ ≤ j + 1 := Nat.le_succ j
      _ ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self.le
    exact dyadic_block_le P (hJ1.trans hj) hm (hN₀ (2 ^ (j + 1)) hpow)
  let K₀ : ℕ := max J (4 * d * 2 ^ J + 2)
  refine ⟨2 ^ K₀, fun X hX => ?_⟩
  have h2K₀ : 1 ≤ 2 ^ K₀ := Nat.one_le_pow K₀ 2 (by omega)
  have hXpos : 0 < X := by omega
  let K : ℕ := Nat.log 2 X
  have hK₀K : K₀ ≤ K := Nat.le_log_of_pow_le (by omega) hX
  have hJK : J ≤ K := (le_max_left _ _).trans hK₀K
  have hKbig : 4 * d * 2 ^ J + 2 ≤ K := (le_max_right _ _).trans hK₀K
  have h2KX : 2 ^ K ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX2K1 : X ≤ 2 ^ (K + 1) := (Nat.lt_pow_succ_log_self (by omega) X).le
  have h2J : 2 ≤ 2 ^ J := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hJ1
  have h2J2K1 : 2 ^ J ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (hJK.trans (Nat.le_succ K))
  have hnonneg : ∀ n : ℕ, (0 : ℚ) ≤ (1 : ℚ) / n := fun n => by positivity
  have hup1 : ∑ n ∈ (Finset.Ico 2 X).filter P, (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 2 (2 ^ (K + 1))).filter P, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter P (Finset.Ico_subset_Ico_right hX2K1))
      (fun n _ _ => hnonneg n)
  have hdisj : Disjoint ((Finset.Ico 2 (2 ^ J)).filter P)
      ((Finset.Ico (2 ^ J) (2 ^ (K + 1))).filter P) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
  have hsplit : ∑ n ∈ (Finset.Ico 2 (2 ^ (K + 1))).filter P, (1 : ℚ) / n =
      (∑ n ∈ (Finset.Ico 2 (2 ^ J)).filter P, (1 : ℚ) / n) +
      ∑ n ∈ (Finset.Ico (2 ^ J) (2 ^ (K + 1))).filter P, (1 : ℚ) / n := by
    rw [← Finset.Ico_union_Ico_eq_Ico h2J h2J2K1, Finset.filter_union, Finset.sum_union hdisj]
  have hhead : ∑ n ∈ (Finset.Ico 2 (2 ^ J)).filter P, (1 : ℚ) / n ≤ (2 ^ J : ℚ) := by
    have hle1 : ∀ n ∈ (Finset.Ico 2 (2 ^ J)).filter P, (1 : ℚ) / n ≤ 1 := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      have h1n : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_le_one_of_le₀ h1n (by linarith)
    have hsum := Finset.sum_le_sum hle1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hcard : ((Finset.Ico 2 (2 ^ J)).filter P).card ≤ 2 ^ J := by
      calc ((Finset.Ico 2 (2 ^ J)).filter P).card
          ≤ (Finset.Ico 2 (2 ^ J)).card := Finset.card_filter_le _ _
      _ = 2 ^ J - 2 := Nat.card_Ico 2 (2 ^ J)
      _ ≤ 2 ^ J := Nat.sub_le _ _
    exact hsum.trans (by exact_mod_cast hcard)
  have htail := dyadic_tail_le P (hJK.trans (Nat.le_succ K)) hblk
  have htail2 : ((K + 1 - J : ℕ) : ℚ) * ((2 : ℚ) / m) ≤ ((K : ℚ) + 1) * ((2 : ℚ) / m) := by
    have hsub : ((K + 1 - J : ℕ) : ℚ) ≤ (K : ℚ) + 1 := by
      have hnat : K + 1 - J ≤ K + 1 := Nat.sub_le _ _
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hsub (by positivity)
  have hlow : (K : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
    calc (K : ℚ) / 2 ≤ ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ) := harmonic_pow_two_ge K
    _ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h2KX)
          (fun n _ _ => hnonneg n)
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdm : (d : ℚ) * ((2 : ℚ) / m) = 1 / 4 := by
    have hd0 : (d : ℚ) ≠ 0 := hd_pos.ne'
    have hm_eq : (m : ℚ) = 8 * (d : ℚ) := by
      dsimp [m]
      push_cast
      rfl
    rw [hm_eq]
    field_simp [hd0]
    ring
  have hbig_q : 4 * (d : ℚ) * (2 ^ J : ℚ) + 2 ≤ (K : ℚ) := by
    exact_mod_cast hKbig
  have hcomb : ∑ n ∈ (Finset.Ico 2 X).filter P, (1 : ℚ) / n ≤
      (2 ^ J : ℚ) + ((K : ℚ) + 1) * ((2 : ℚ) / m) := by
    linarith [hup1, hsplit, hhead, htail, htail2]
  have hmul := mul_le_mul_of_nonneg_left hcomb hd_pos.le
  have hmul' : (d : ℚ) * ((2 ^ J : ℚ) + ((K : ℚ) + 1) * ((2 : ℚ) / m)) =
      (d : ℚ) * (2 ^ J : ℚ) + ((K : ℚ) + 1) / 4 := by
    calc (d : ℚ) * ((2 ^ J : ℚ) + ((K : ℚ) + 1) * ((2 : ℚ) / m))
        = (d : ℚ) * (2 ^ J : ℚ) + ((K : ℚ) + 1) * ((d : ℚ) * ((2 : ℚ) / m)) := by ring
    _ = (d : ℚ) * (2 ^ J : ℚ) + ((K : ℚ) + 1) / 4 := by rw [hdm]; ring
  linarith
