import OMAStatements.S_arxiv_2608_16737

namespace OMAAux

lemma bern (m y : ℝ) (hm : 0 ≤ m) (hy : 0 ≤ y) (k : ℕ) :
    m ^ (k+1) + (k+1) * m ^ k * (y - m) ≤ y ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y * (m ^ (k+1) + (k+1) * m ^ k * (y - m)) ≤ y * y ^ (k+1) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : 0 ≤ (k+1:ℝ) * m ^ k * ((y - m) * (y - m)) := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hm _)) (mul_self_nonneg _)
    push_cast
    have e1 : y ^ (k+1+1) = y * y ^ (k+1) := by ring
    rw [e1]
    have e2 : y * (m ^ (k+1) + (k+1) * m ^ k * (y - m)) - (m ^ (k+1+1) + ((k:ℝ)+1+1) * m ^ (k+1) * (y - m))
        = (k+1:ℝ) * m ^ k * ((y - m) * (y - m)) := by ring
    linarith

lemma key (n k : ℕ) (m x : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    (n.choose (k+1) : ℝ) * m ^ (k+1) + x * ((n.choose k : ℝ) * m ^ k)
      ≤ ((n+1).choose (k+1) : ℝ) * ((n * m + x) / (n+1 : ℕ)) ^ (k+1) := by
  set y := (n * m + x) / (n+1 : ℕ) with hydef
  have hn : (0:ℝ) < (n+1 : ℕ) := by positivity
  have hy0 : 0 ≤ y := div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) hx) hn.le
  have hb := bern m y hm hy0 k
  have hym : y - m = (x - m) / (n+1 : ℕ) := by
    rw [hydef]; field_simp; push_cast; ring
  have c1 : ((n+1).choose (k+1) : ℝ) = n.choose k + n.choose (k+1) := by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have c2 : ((n+1 : ℕ) : ℝ) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1) := by
    have := Nat.add_one_mul_choose_eq n k
    exact_mod_cast this
  have hC : (0:ℝ) ≤ ((n+1).choose (k+1) : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hb hC
  have e : ((n+1).choose (k+1) : ℝ) * (m ^ (k+1) + (k+1) * m ^ k * (y - m))
      = (n.choose (k+1) : ℝ) * m ^ (k+1) + x * ((n.choose k : ℝ) * m ^ k) := by
    rw [hym]
    have : ((n+1).choose (k+1) : ℝ) * (k+1) / (n+1 : ℕ) = n.choose k := by
      rw [← c2]; field_simp
    calc ((n+1).choose (k+1) : ℝ) * (m ^ (k+1) + (k+1) * m ^ k * ((x - m) / (n+1 : ℕ)))
        = ((n+1).choose (k+1) : ℝ) * m ^ (k+1)
          + (((n+1).choose (k+1) : ℝ) * (k+1) / (n+1 : ℕ)) * m ^ k * (x - m) := by ring
      _ = _ := by rw [this, c1]; ring
  linarith

lemma gen {ι : Type*} [DecidableEq ι] (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (s : Finset ι) :
    ∀ k : ℕ, ∑ T ∈ s.powersetCard k, ∏ i ∈ T, b i
      ≤ (s.card.choose k : ℝ) * ((∑ i ∈ s, b i) / s.card) ^ k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert a s ha ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
        Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      · have hsplit : ∑ T ∈ s.powersetCard k, ∏ i ∈ insert a T, b i
            = b a * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, b i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have : a ∉ T := fun h => ha ((Finset.mem_powersetCard.1 hT).1 h)
          rw [Finset.prod_insert this]
        rw [hsplit]
        set m := (∑ i ∈ s, b i) / s.card
        have hm : 0 ≤ m := by
          have := Finset.sum_nonneg (fun i (_ : i ∈ s) => hb i)
          exact div_nonneg this (Nat.cast_nonneg _)
        have hT : ∑ i ∈ s, b i = s.card * m := by
          rcases Nat.eq_zero_or_pos s.card with h0 | hpos
          · rw [Finset.card_eq_zero.1 h0]; simp
          · simp only [m]; field_simp
        have := key s.card k m (b a) hm (hb a)
        have h1 := ih (k+1)
        have h2 := mul_le_mul_of_nonneg_left (ih k) (hb a)
        rw [hT, add_comm (b a)]
        calc _ ≤ (s.card.choose (k+1) : ℝ) * m ^ (k+1) + b a * ((s.card.choose k : ℝ) * m ^ k) :=
              add_le_add h1 h2
          _ ≤ _ := this
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.1 hT₁).1 h)
        have h2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.1 hT₂).1 h)
        simpa [h1, h2] using congrArg (fun U => U.erase a) heq
      · rw [Finset.disjoint_left]
        intro T hT hT'
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hT'
        exact ha ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self a U))

end OMAAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  have := OMAAux.gen b hb Finset.univ k
  simpa using this
