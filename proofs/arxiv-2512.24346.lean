import OMAStatements.S_arxiv_2512_24346

namespace OMA.X_arxiv_2512_24346

private def prepend (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) where
  blocks := (p.1.val + 1) :: p.2.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact p.2.blocks_pos hi
  blocks_sum := by
    simp only [List.sum_cons, Composition.blocks_sum]
    have := p.1.isLt
    omega

private noncomputable def prependEquiv (n : ℕ) :
    (Σ i : Fin (n + 1), Composition (n - i.val)) ≃ Composition (n + 1) :=
  Equiv.ofBijective (prepend n) ⟨by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    have he := List.cons.inj (congrArg (fun e => e.blocks) h)
    have hij : i = j := Fin.ext (Nat.add_right_cancel he.1)
    subst j
    have hcd : c = d := Composition.ext he.2
    subst d
    rfl, by
    intro c
    cases hb : c.blocks with
    | nil =>
      have := c.blocks_sum
      simp [hb] at this
    | cons b bs =>
      have hbpos : 0 < b := c.blocks_pos (by simp [hb])
      have hs := c.blocks_sum
      rw [hb, List.sum_cons] at hs
      let i : Fin (n + 1) := ⟨b - 1, by omega⟩
      let d : Composition (n - i.val) := ⟨bs,
        fun hi => c.blocks_pos (by rw [hb]; exact List.mem_cons_of_mem _ hi),
        by dsimp [i]; omega⟩
      refine ⟨⟨i, d⟩, Composition.ext ?_⟩
      change (b - 1 + 1) :: bs = c.blocks
      rw [hb, Nat.sub_add_cancel hbpos]⟩

private noncomputable def weight {m : ℕ} (c : Composition m) : ℚ :=
  (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ)

private theorem weight_prepend (n : ℕ) (i : Fin (n + 1)) (c : Composition (n - i.val)) :
    weight (prepend n ⟨i, c⟩) =
      ((-1 : ℚ) ^ i.val / ((i.val + 1).factorial : ℚ)) * weight c := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hc := c.length_le
  unfold weight
  change (-1 : ℚ) ^ (n + 1 - (c.length + 1)) /
      (((i.val + 1).factorial * (c.blocks.map Nat.factorial).prod : ℕ) : ℚ) = _
  rw [show n + 1 - (c.length + 1) = i.val + (n - i.val - c.length) by omega,
    pow_add, Nat.cast_mul, mul_div_mul_comm]

private theorem alternating (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i /
      (((i + 1).factorial : ℚ) * ((n - i).factorial : ℚ))) =
      1 / ((n + 1).factorial : ℚ) := by
  have hsum : (∑ k ∈ Finset.range (n + 2),
      (-1 : ℚ) ^ k / ((k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ))) = 0 := by
    have hb := add_pow (-1 : ℚ) 1 (n + 1)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hb
    calc
      _ = (∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ)) /
          ((n + 1).factorial : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hf : (Nat.choose (n + 1) k : ℚ) * (k.factorial : ℚ) *
            ((n + 1 - k).factorial : ℚ) = ((n + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have ha : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hc : ((n + 1 - k).factorial : ℚ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (n + 1 - k)
        have hd : ((n + 1).factorial : ℚ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (n + 1)
        apply (div_eq_div_iff (mul_ne_zero ha hc) hd).2
        rw [← hf]
        ring
      _ = 0 := by rw [← hb, zero_div]
  rw [Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero] at hsum
  have htail : (∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (k + 1) / (((k + 1).factorial : ℚ) * ((n + 1 - (k + 1)).factorial : ℚ))) =
      -(∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i /
        (((i + 1).factorial : ℚ) * ((n - i).factorial : ℚ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_div]
  rw [htail] at hsum
  linarith only [hsum]

private theorem sum_weight (m : ℕ) :
    (∑ c : Composition m, weight c) = 1 / (m.factorial : ℚ) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have h (c : Composition 0) : c = Composition.ones 0 :=
        Composition.ext (by simp [(c.blocks_eq_nil).2 rfl])
      rw [Finset.sum_eq_single (Composition.ones 0)]
      · norm_num [weight]
      · intro b hb hne
        exact (hne (h b)).elim
      · simp
    | succ n =>
      rw [← (prependEquiv n).sum_comp (fun c => weight c), Fintype.sum_sigma]
      have hs (i : Fin (n + 1)) :
          (∑ c : Composition (n - i.val), weight (prependEquiv n ⟨i, c⟩)) =
            (-1 : ℚ) ^ i.val / (((i.val + 1).factorial : ℚ) * ((n - i.val).factorial : ℚ)) := by
        change (∑ c : Composition (n - i.val), weight (prepend n ⟨i, c⟩)) = _
        simp_rw [weight_prepend, ← Finset.mul_sum, ih (n - i.val) (by omega)]
        rw [div_mul_div_comm, mul_one]
      simp_rw [hs]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (-1 : ℚ) ^ i /
        (((i + 1).factorial : ℚ) * ((n - i).factorial : ℚ)))]
      exact alternating n

end OMA.X_arxiv_2512_24346

open OMA.X_arxiv_2512_24346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := by
  intro m _
  exact sum_weight m
