import OMAStatements.S_mo_307388

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_307388 Finset

private lemma sum_prefix {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (g : Fin n → ℝ) (t : ℕ) (ht : t ≤ n) :
    (∑ x : Fin n, if (σ.symm x).val < t then g x else 0) =
      ∑ j ∈ range t, g (atRank σ j) := by
  rw [← sum_filter]
  apply sum_bij (fun x _ => (σ.symm x).val)
  · exact fun x hx => mem_range.mpr (mem_filter.mp hx).2
  · intro x _ y _ he
    exact σ.symm.injective (Fin.ext he)
  · intro j hj
    have h := mem_range.mp hj
    let r : Fin n := ⟨j,lt_of_lt_of_le h ht⟩
    exact ⟨σ r, by simp [r,h], by simp [r]⟩
  · intro x hx
    simp [atRank]

theorem OMA.solution : type_of% @OMA.S_mo_307388.main := by
  classical
  intro n _ f ρ δ shift _ _
  have sorted : Antitone (ρ ∘ order ρ) := by
    intro x y h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun j => -ρ j) h)
  have hw : 0 < width n := Nat.succ_pos _
  refine ⟨sorted, ?_, ?_⟩
  · have hsq : n < width n * width n := by simpa [width, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hd := (Nat.div_lt_iff_lt_mul hw).2 hsq
    omega
  · intro i
    dsimp only
    let c := cutoff ρ (δ i)
    let w := width n
    have hc : c ≤ n := by
      simpa [c,cutoff] using (card_filter_le (s := (univ : Finset (Fin n)))
        (p := fun j => δ i ≤ ρ (order ρ j)))
    have test (j : Fin n) : j.val < c ↔ δ i ≤ ρ (order ρ j) :=
      Tuple.lt_card_ge_iff_apply_ge_of_antitone sorted
    refine ⟨test,Nat.div_le_div_right hc,Nat.mod_lt c hw,?_⟩
    have aligned : c / w * w ≤ n := (Nat.div_mul_le_self c w).trans hc
    let g (x : Fin n) := f (x + shift i)
    have hfull : (∑ x : Fin n, if δ i ≤ ρ x then g x else 0) =
        ∑ j ∈ range c, g (atRank (order ρ) j) := by
      rw [← sum_prefix _ _ c hc]
      apply sum_congr rfl
      intro x _
      simp only [test, Equiv.apply_symm_apply]
    rw [hfull]
    change _ = table f ρ (c/w) (shift i) + ∑ j ∈ range (c%w), g (atRank (order ρ) (c/w*w+j))
    have hb : table f ρ (c/w) (shift i) =
        ∑ j ∈ range (c/w*w), g (atRank (order ρ) j) := by
      simpa [table,g,w,ite_mul] using sum_prefix (order ρ) g (c/w*w) aligned
    rw [hb, ← sum_range_add]
    congr 2
    simpa only [Nat.mul_comm] using (Nat.div_add_mod c w).symm
