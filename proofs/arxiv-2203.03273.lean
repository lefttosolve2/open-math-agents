import OMAStatements.S_arxiv_2203_03273

open OMA.S_arxiv_2203_03273

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have h : ((⊤ : Subgroup G) : Set G) ⊆
        (Subgroup.closure (E G X) : Set G) ∪ Subgroup.closure (F G X) := by
      intro g _
      by_cases hg : g ∈ F G X
      · exact Or.inr (Subgroup.subset_closure hg)
      · exact Or.inl (Subgroup.subset_closure (not_exists.mp hg))
    simpa only [top_le_iff] using SubgroupClass.subset_union.mp h
  · intro g x ⟨f, hf, hgx⟩
    apply ((Subgroup.closure (F G X)).mul_mem_cancel_left (inv_mem hf)).mp
    exact Subgroup.subset_closure ⟨x, by rw [mul_smul, hgx, inv_smul_smul]⟩
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      let S : Subgroup G := Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)}
      have hgen : ∀ n : ℕ, ∀ g : G, g ∈ F G X → orderOf g = n → g ∈ S := by
        apply Nat.recOnPosPrimePosCoprime
        · intro p k hp hk g hg hord
          exact Subgroup.subset_closure ⟨hg, hord.symm ▸ hp.isPrimePow.pow hk.ne'⟩
        · intro g _ hord
          exact ((orderOf_pos g).ne' hord).elim
        · intro g _ hord
          rw [orderOf_eq_one_iff.mp hord]
          exact S.one_mem
        · intro a b ha hb hcop ia ib g hg hord
          have hpow_F (m : ℕ) : g ^ m ∈ F G X := by
            obtain ⟨x, hx⟩ := hg
            exact ⟨x, MulAction.mem_stabilizer_iff.mp
              ((MulAction.stabilizer G x).pow_mem (MulAction.mem_stabilizer_iff.mpr hx) m)⟩
          have ord (c d : ℕ) (hd : 0 < d) (hcd : orderOf g = c * d) :
              orderOf (g ^ c) = d := by
            have hdvd : d ∣ orderOf g := ⟨c, by rw [hcd, mul_comm]⟩
            simpa [hcd, Nat.mul_div_cancel _ hd] using
              orderOf_pow_orderOf_div (x := g) (orderOf_pos g).ne' hdvd
          have hga := ib (g ^ a) (hpow_F a) (ord a b (by omega) hord)
          have hgb := ia (g ^ b) (hpow_F b) (ord b a (by omega) (by simpa [mul_comm] using hord))
          have hbez := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
          have hg_decomp : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
            rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add,
              ← hbez, zpow_one]
          rw [hg_decomp]
          exact S.mul_mem (S.zpow_mem hga _) (S.zpow_mem hgb _)
      intro g hg
      exact hgen (orderOf g) g hg rfl
    · exact Subgroup.closure_mono (fun _ h => h.1)
