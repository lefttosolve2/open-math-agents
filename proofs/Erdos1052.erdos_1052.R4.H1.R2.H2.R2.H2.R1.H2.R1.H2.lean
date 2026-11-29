import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1

/-! Fixed-length positive solutions form a finite antichain by Dickson’s lemma. -/

private lemma boundTuples (n : ℕ) : ∃ B : ℕ, ∀ f : Fin n → ℕ,
    ((∀ i, 0 < f i) ∧ (∏ i, (1 + f i)) = 2 * ∏ i, f i) → ∀ i, f i ≤ B := by
  classical
  let T : Set (Fin n → ℕ) := {f | (∀ i, 0 < f i) ∧ (∏ i, (1 + f i)) = 2 * ∏ i, f i}
  have ha : IsAntichain (· ≤ ·) T := by
    intro f hf g hg hne hle
    obtain ⟨pf, ef⟩ := hf
    obtain ⟨pg, eg⟩ := hg
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ g j := Function.ne_iff.mp hne
    have strict : (∏ i, (1 + g i) * f i) < ∏ i, (1 + f i) * g i := by
      apply Finset.prod_lt_prod
      · intro i _
        exact Nat.mul_pos (by omega) (pf i)
      · intro i _
        have hi : f i ≤ g i := hle i
        simp only [add_mul, one_mul, mul_comm (g i) (f i)]
        omega
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        have hjlt : f j < g j := lt_of_le_of_ne (hle j) hj
        simp only [add_mul, one_mul, mul_comm (g j) (f j)]
        omega
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ef, eg] at strict
    nlinarith
  let ts := (WellQuasiOrderedLE.finite_of_isAntichain ha).toFinset
  refine ⟨ts.sup (fun f => Finset.univ.sup f), ?_⟩
  intro f hf i
  exact (Finset.le_sup (f := f) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun g => Finset.univ.sup g) (by simpa [ts, T] using hf : f ∈ ts))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro K
  choose b hb using boundTuples
  refine ⟨(Finset.range (K + 1)).sup b, ?_⟩
  intro S q hc hp he p hmem
  let e := S.equivFin.symm
  let f : Fin S.card → ℕ := fun i => q (e i)
  have reindex (g : ℕ → ℕ) : (∏ i : Fin S.card, g (e i)) = ∏ x ∈ S, g x :=
    (e.prod_comp (fun x : S => g x)).trans (Finset.prod_coe_sort S g)
  have eqn : (∏ i, (1 + f i)) = 2 * ∏ i, f i := by
    change (∏ i, (fun x => 1 + q x) (e i)) = 2 * ∏ i, q (e i)
    rwa [reindex (fun x => 1 + q x), reindex q]
  have h := hb S.card f ⟨fun i => hp _ (e i).property, eqn⟩ (e.symm ⟨p, hmem⟩)
  have h' : q p ≤ b S.card := by simpa [f] using h
  exact h'.trans (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega)))
