import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1

/-
For every cutoff t, the exceptional integers have the form p^t * b with
p ≤ M and b ≤ N / 2^t. The remaining integers have the form d * b with
d ≤ M^t and b coprime to M. Counting the two boxes gives the estimate
before choosing t in terms of ε.
-/

open Finset

/-- Strip one prime, then recurse on the remaining part of the modulus. -/
private lemma stripFactors {M n t : ℕ} (hM : 0 < M) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ M → ¬ p ^ t ∣ n) :
    ∃ d b : ℕ, 0 < d ∧ d ≤ M ^ t ∧ b.Coprime M ∧ d * b = n := by
  induction M using Nat.strong_induction_on generalizing n with
  | h M ih =>
    by_cases one : M = 1
    · exact ⟨1, n, by simp [one]⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd one
    have hm := Nat.div_pos (Nat.le_of_dvd hM hd) hp.pos
    have hpow := hp.pow_dvd_iff_le_factorization (k := t) hn.ne'
    have ht : n.factorization p < t := lt_of_not_ge (mt hpow.mpr (h p hp hd))
    obtain ⟨m, he⟩ := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl (n.factorization p))
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he; omega)
    have hmn : m ∣ n := ⟨_, he.trans (Nat.mul_comm _ _)⟩
    have hcop : p.Coprime m := by
      apply hp.coprime_iff_not_dvd.mpr
      rintro ⟨q, hq⟩
      have hnext : p ^ (n.factorization p + 1) ∣ n :=
        ⟨q, he.trans (by rw [hq, pow_succ, mul_assoc])⟩
      exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn.ne').mp hnext)
    obtain ⟨d, b, hdpos, hbound, hb, hdb⟩ := ih (M / p) (Nat.div_lt_self hM hp.one_lt)
      hm hmpos (fun q hq hqm heq => h q hq (hqm.trans (Nat.div_dvd_of_dvd hd)) (heq.trans hmn))
    have hbp : b.Coprime p := Nat.Coprime.of_dvd_left ⟨d, hdb.symm.trans (Nat.mul_comm _ _)⟩ hcop.symm
    refine ⟨p ^ n.factorization p * d, b, Nat.mul_pos (pow_pos hp.pos _) hdpos, ?_, ?_, ?_⟩
    · calc
        _ ≤ p ^ t * (M / p) ^ t := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos ht.le) hbound
        _ = M ^ t := by rw [← mul_pow, Nat.mul_div_cancel' hd]
    · simpa only [Nat.mul_div_cancel' hd] using hbp.mul_right hb
    · rw [mul_assoc, hdb, ← he]

private lemma countBoxes (M N t : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : A ⊆ range N)
    (h0 : 0 ∉ A) (hdiv : ∀ a ∈ A, ∀ b : ℕ, b ∣ a → b ∈ A) :
    A.card ≤ M * (N / 2 ^ t) + M ^ t * (A.filter fun n => n.Coprime M).card := by
  let X := Icc 1 M ×ˢ Icc 1 (N / 2 ^ t)
  let Y := Icc 1 (M ^ t) ×ˢ (A.filter fun n => n.Coprime M)
  let f : ℕ × ℕ → ℕ := fun v => v.1 ^ t * v.2
  let g : ℕ × ℕ → ℕ := fun v => v.1 * v.2
  have cover : A ⊆ X.image f ∪ Y.image g := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => h0 (hz ▸ ha))
    by_cases h : ∀ p : ℕ, p.Prime → p ∣ M → ¬ p ^ t ∣ a
    · obtain ⟨d, b, hd, hdm, hb, he⟩ := stripFactors hM ha0 h
      have hba : b ∣ a := ⟨d, he.symm.trans (Nat.mul_comm _ _)⟩
      exact mem_union_right _ (mem_image.mpr ⟨(d, b), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hd, hdm⟩, mem_filter.mpr ⟨hdiv a ha b hba, hb⟩⟩, he⟩)
    · push Not at h
      obtain ⟨p, hp, hpm, b, he⟩ := h
      have hb : 0 < b := Nat.pos_of_ne_zero (by intro hz; simp [hz] at he; omega)
      have hbn : b ≤ N / 2 ^ t := by
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ t)).mpr
        calc
          _ ≤ b * p ^ t := Nat.mul_le_mul_left b (Nat.pow_le_pow_left hp.two_le _)
          _ = a := (Nat.mul_comm _ _).trans he.symm
          _ ≤ N := (mem_range.mp (hA ha)).le
      exact mem_union_left _ (mem_image.mpr ⟨(p, b), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hM hpm⟩, mem_Icc.mpr ⟨hb, hbn⟩⟩, he.symm⟩)
  calc
    _ ≤ (X.image f ∪ Y.image g).card := card_le_card cover
    _ ≤ (X.image f).card + (Y.image g).card := card_union_le _ _
    _ ≤ X.card + Y.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [X, Y]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro M hM ε hε
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt ((M : ℝ) / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨M ^ t, pow_pos hM _, fun N A hA h0 hdiv => ?_⟩
  have hsize : ((N / 2 ^ t : ℕ) : ℝ) * 2 ^ t ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (2 ^ t)
  have herr : (M : ℝ) * ((N / 2 ^ t : ℕ) : ℝ) ≤ ε * N := by
    calc
      _ ≤ (2 ^ t * ε) * ((N / 2 ^ t : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp ht).le (by positivity)
      _ = ε * (((N / 2 ^ t : ℕ) : ℝ) * 2 ^ t) := by ring
      _ ≤ ε * N := mul_le_mul_of_nonneg_left hsize hε.le
  apply le_trans _ (add_le_add_left herr _)
  exact_mod_cast countBoxes M N t hM A hA h0 hdiv
