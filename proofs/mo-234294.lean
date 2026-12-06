import OMAStatements.S_mo_234294

/-!
# Proof of MathOverflow 234294 (Pieri / opposite-flag interval conditions)

For antitone sequences `l, μ : Fin m → ℕ` bounded by `n` with
`(∑ i, l i) + (∑ i, μ i) + k = m * n`, both `μ i.rev + l i ≤ n` and
`n ≤ l i + μ j.rev` for adjacent `j = i + 1` are equivalent to the interval
containment/disjointness and length-sum conditions for `u i = n - μ i.rev`
and to nonemptiness and pairwise disjointness of `C i = Icc (μ i.rev + i + 1) (n + i + 1 - l i)`.
-/

namespace OMA.P_mo_234294

open Finset OMA.S_mo_234294

private lemma rev_le_rev {m : ℕ} {i j : Fin m} (hij : i ≤ j) : j.rev ≤ i.rev := by
  change (j.rev : ℕ) ≤ (i.rev : ℕ)
  simp only [Fin.val_rev]
  have hlt : (i : ℕ) ≤ (j : ℕ) := hij
  omega

end OMA.P_mo_234294

open Finset OMA.S_mo_234294 OMA.P_mo_234294

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hl_le hμ_le _hk hsum u C chain
  have hrev_sum : (∑ i : Fin m, μ i.rev) = ∑ i : Fin m, μ i :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      have hlu : ∀ i, l i ≤ u i := fun i => by
        have hli := hl_le i
        have hμi := hμ_le i.rev
        have h1i := h1 i
        dsimp only [u]
        omega
      refine ⟨hlu, ?_, ?_⟩
      · intro i j hij c hci hcu hcj hcu'
        let i' : Fin m := ⟨i.val + 1, by have := hij; omega⟩
        have hii' : i'.val = i.val + 1 := rfl
        have h2i := h2 i i' hii'
        have hij' : i' ≤ j := by
          change i.val + 1 ≤ j.val
          exact hij
        have hμ_mono : μ i'.rev ≤ μ j.rev := hμ (rev_le_rev hij')
        have hμj := hμ_le j.rev
        dsimp only [u] at hcu'
        omega
      · have hterm : ∀ i : Fin m, (u i - l i) + (l i + μ i.rev) = n := fun i => by
          have h1i := h1 i
          dsimp only [u]
          omega
        have hsum_eq : (∑ i : Fin m, (u i - l i)) + (∑ i : Fin m, (l i + μ i.rev)) =
            ∑ _i : Fin m, n := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hterm i
        rw [Finset.sum_add_distrib, hrev_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_eq
        omega
    · rintro ⟨hlu, hdisj, _⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have hli := hl_le i
        have hμi := hμ_le i.rev
        have hlui := hlu i
        dsimp only [u] at hlui
        omega
      · have hlt : i < j := by
          change i.val < j.val
          omega
        by_contra hbad
        push_neg at hbad
        have hμj := hμ_le j.rev
        have hli := hl_le i
        have huj : l i < u j := by
          dsimp only [u]
          omega
        have hui : u j ≤ u i := by
          have hμ_mono : μ i.rev ≤ μ j.rev := hμ (rev_le_rev hlt.le)
          dsimp only [u]
          omega
        have hlj : l j < u j := by
          have hlji : l j ≤ l i := hl hlt.le
          omega
        exact hdisj i j hlt (u j) huj hui hlj le_rfl
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [Finset.nonempty_Icc]
        have h1i := h1 i
        have hli := hl_le i
        omega
      · rw [Finset.disjoint_left]
        intro c hci hcj
        rw [Finset.mem_Icc] at hci hcj
        let i' : Fin m := ⟨i.val + 1, by have := hij; omega⟩
        have hii' : i'.val = i.val + 1 := rfl
        have h2i := h2 i i' hii'
        have hij' : i' ≤ j := by
          change i.val + 1 ≤ j.val
          exact hij
        have hμ_mono : μ i'.rev ≤ μ j.rev := hμ (rev_le_rev hij')
        have hli := hl_le i
        omega
    · rintro ⟨hne, hdisj⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · obtain ⟨c, hc⟩ := hne i
        rw [Finset.mem_Icc] at hc
        have hli := hl_le i
        omega
      · have hlt : i < j := by
          change i.val < j.val
          omega
        have hdj := hdisj i j hlt
        rw [Finset.disjoint_left] at hdj
        by_contra hbad
        push_neg at hbad
        have hli := hl_le i
        have hμj := hμ_le j.rev
        have hμ_mono : μ i.rev ≤ μ j.rev := hμ (rev_le_rev hlt.le)
        have hlj : l j ≤ l i := hl hlt.le
        have hmem_i : μ j.rev + j.val + 1 ∈ C i := by
          rw [Finset.mem_Icc]
          omega
        have hmem_j : μ j.rev + j.val + 1 ∈ C j := by
          rw [Finset.mem_Icc]
          have h1j : μ j.rev + l j ≤ n := by
            obtain ⟨c, hc⟩ := hne j
            rw [Finset.mem_Icc] at hc
            omega
          omega
        exact hdj hmem_i hmem_j
