import OMAStatements.S_mo_452206
import Mathlib

open OMA.S_mo_452206

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨fun n _ p f => ⟨Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1),
    fun q hq => Function.update_of_ne hq _ _, ?_⟩, ?_⟩
  · unfold generalCoeff
    have hpos : ∀ q : Nat.Partition n, 0 < (q.parts.map Nat.factorial).prod := by
      intro q
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.factorial_pos y
    apply Finset.sum_lt_sum
    · intro q _
      by_cases h : q = p
      · subst h
        rw [Function.update_self]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · have hne : (⟨n, q⟩ : Σ m : ℕ, Nat.Partition m) ≠ ⟨n, p⟩ := by
          intro h'
          exact h (eq_of_heq (Sigma.mk.inj h').2)
        rw [Function.update_of_ne hne]
    · refine ⟨p, Finset.mem_univ _, ?_⟩
      rw [Function.update_self]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (hpos p)
  · intro R _ a
    refine ⟨?_, ?_, ?_⟩
    · intro M
      unfold bounded
      rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
      · simp
      · intro b _ hb
        exact absurd (Subsingleton.elim _ _) hb
      · intro h
        exfalso
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        exact i.elim0
    · intro L
      unfold bounded
      rw [Finset.sum_eq_single (fun _ : Fin L => (0 : Fin (0 + 1)))]
      · simp [partWeight]
      · intro b _ hb
        refine absurd (funext fun i => Fin.ext ?_) hb
        have := (b i).isLt
        simp only [Fin.val_zero]
        omega
      · intro h
        exfalso
        apply h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j _
        exact le_refl _
    · intro L M
      unfold bounded
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u 0 = Fin.last (M + 1)), add_comm]
      congr 1
      · symm
        apply Finset.sum_bij (fun (u' : Fin (L + 1) → Fin (M + 1)) _ => fun i => (u' i).castSucc)
        · intro u' hu'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
          refine ⟨?_, ?_⟩
          · intro i j hij
            exact Fin.castSucc_le_castSucc_iff.mpr (hu' hij)
          · exact (Fin.castSucc_lt_last _).ne
        · intro u₁ _ u₂ _ h
          funext i
          exact Fin.castSucc_injective _ (congrFun h i)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hlt : ∀ i, (u i).val < M + 1 := by
            intro i
            have h1 : u i ≤ u 0 := hu.1 (Fin.zero_le i)
            have h2 : u 0 < Fin.last (M + 1) := lt_of_le_of_ne (Fin.le_last _) hu.2
            have h3 : (u i).val ≤ (u 0).val := h1
            have h4 : (u 0).val < M + 1 := h2
            omega
          refine ⟨fun i => ⟨(u i).val, hlt i⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i j hij
            exact hu.1 hij
          · funext i
            rfl
        · intro u' _
          rfl
      · symm
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun (t : Fin L → Fin (M + 1 + 1)) _ =>
          (Fin.cons (Fin.last (M + 1)) t : Fin (L + 1) → Fin (M + 1 + 1)))
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          refine ⟨?_, Fin.cons_zero _ _⟩
          intro i j hij
          induction j using Fin.cases with
          | zero =>
            have : i = 0 := le_antisymm hij (Fin.zero_le _)
            subst this
            exact le_refl _
          | succ j =>
            induction i using Fin.cases with
            | zero =>
              rw [Fin.cons_zero]
              exact Fin.le_last _
            | succ i =>
              rw [Fin.cons_succ, Fin.cons_succ]
              exact ht (Fin.succ_le_succ_iff.mp hij)
        · intro t₁ _ t₂ _ h
          exact Fin.cons_right_injective _ h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨Fin.tail u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i j hij
            exact hu.1 (Fin.succ_le_succ_iff.mpr hij)
          · rw [← hu.2]
            exact Fin.cons_self_tail u
        · intro t _
          rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_last, Fin.val_zero, Fin.val_succ]
          rfl
