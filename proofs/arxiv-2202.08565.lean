import OMAStatements.S_arxiv_2202_08565

namespace OMA.P_arxiv_2202_08565

open OMA.S_arxiv_2202_08565 MvPolynomial

private lemma exists_split_degree {n : ℕ} (b : Fin (n + 1) →₀ ℕ) (d : ℕ) (hd : d ≤ b.degree) :
    ∃ a c : Fin (n + 1) →₀ ℕ, a + c = b ∧ a.degree = d := by
  induction d generalizing b with
  | zero => exact ⟨0, b, zero_add b, rfl⟩
  | succ d ih =>
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0] at hd
      simp at hd
    have hex : ∃ i : Fin (n + 1), 0 < b i := by
      by_contra hall
      push Not at hall
      apply hb_ne
      ext i
      exact Nat.le_zero.mp (hall i)
    obtain ⟨i, hi⟩ := hex
    let b' : Fin (n + 1) →₀ ℕ := b - Finsupp.single i 1
    have hb_eq : Finsupp.single i 1 + b' = b := by
      ext j
      simp only [b', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp only [ite_true]; omega
      · simp [hji]
    have hdeg_b : b.degree = 1 + b'.degree := by
      have h := congrArg Finsupp.degree hb_eq
      rw [map_add, Finsupp.degree_single] at h
      exact h.symm
    have hd' : d ≤ b'.degree := by omega
    obtain ⟨a', c, hac, hda'⟩ := ih b' hd'
    refine ⟨Finsupp.single i 1 + a', c, ?_, ?_⟩
    · rw [add_assoc, hac, hb_eq]
    · rw [map_add, Finsupp.degree_single, hda']
      omega

theorem solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro p hp
    rw [Submodule.mem_comap, mem_homogeneousSubmodule]
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hdeg_s : s.degree = t := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (Finsupp.mem_support_iff.mp hs)
    rw [AlgHom.coe_toLinearMap, monomial_eq, map_mul]
    have hC : (substitution K n d) (C (coeff s p)) = C (coeff s p) := by
      simp [substitution]
    rw [hC]
    change IsHomogeneous (C (coeff s p) * (substitution K n d) (∏ a ∈ s.support, X a ^ s a)) (t * d)
    have hprod : (substitution K n d) (∏ a ∈ s.support, X a ^ s a) =
        monomial (∑ a ∈ s.support, s a • a.val) 1 := by
      rw [map_prod]
      have hterm : ∀ a ∈ s.support, (substitution K n d) (X a ^ s a) = monomial (s a • a.val) 1 := by
        intro a _
        rw [map_pow, substitution, aeval_X, monomial_pow, one_pow]
      rw [Finset.prod_congr rfl hterm]
      have hpm : ∀ (S : Finset (VeroneseVariables n d)),
          ∏ a ∈ S, monomial (s a • a.val) (1 : K) = monomial (∑ a ∈ S, s a • a.val) 1 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, monomial_mul, mul_one]
      exact hpm s.support
    rw [hprod, C_mul_monomial, mul_one]
    apply isHomogeneous_monomial
    have hsum_deg : (∑ a ∈ s.support, s a • a.val).degree = t * d := by
      rw [map_sum]
      calc ∑ a ∈ s.support, (s a • a.val).degree
          = ∑ a ∈ s.support, s a * d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [map_nsmul, a.property, smul_eq_mul]
        _ = (∑ a ∈ s.support, s a) * d := (Finset.sum_mul _ _ _).symm
        _ = t * d := by rw [← hdeg_s]; rfl
    exact hsum_deg
  · intro q hq
    rw [mem_homogeneousSubmodule] at hq
    rw [q.as_sum]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hdeg_b : b.degree = t * d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hq (Finsupp.mem_support_iff.mp hb)
    -- Prove by induction on t that monomial b 1 is in the image of homogeneousSubmodule t
    have hmon : ∀ (m : ℕ) (e : Fin (n + 1) →₀ ℕ), e.degree = m * d →
        ∃ p ∈ homogeneousSubmodule (VeroneseVariables n d) K m,
          (substitution K n d) p = monomial e 1 := by
      intro m
      induction m with
      | zero =>
        intro e he
        have he0 : e = 0 := by
          rw [zero_mul] at he
          ext i
          by_contra hne
          have hle : e i ≤ e.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hne)
          rw [he] at hle
          exact hne (Nat.le_zero.mp hle)
        subst he0
        refine ⟨1, ?_, by simp⟩
        rw [mem_homogeneousSubmodule]
        exact isHomogeneous_one _ _
      | succ m ih =>
        intro e he
        have hd_le : d ≤ e.degree := by rw [he, Nat.succ_mul]; omega
        obtain ⟨a, c, hac, hda⟩ := exists_split_degree e d hd_le
        have hdc : c.degree = m * d := by
          have := congrArg Finsupp.degree hac
          rw [map_add, hda, he, Nat.succ_mul] at this
          omega
        obtain ⟨p, hp, hp_eq⟩ := ih c hdc
        let v : VeroneseVariables n d := ⟨a, hda⟩
        refine ⟨X v * p, ?_, ?_⟩
        · rw [mem_homogeneousSubmodule] at hp ⊢
          have hXv : (X v : MvPolynomial (VeroneseVariables n d) K).IsHomogeneous 1 :=
            isHomogeneous_X _ _
          simpa [add_comm] using hXv.mul hp
        · rw [map_mul, hp_eq, substitution, aeval_X, monomial_mul, mul_one, hac]
    obtain ⟨p, hp, hp_eq⟩ := hmon t b hdeg_b
    refine ⟨coeff b q • p, Submodule.smul_mem _ _ hp, ?_⟩
    rw [LinearMap.map_smul, AlgHom.coe_toLinearMap, hp_eq, smul_monomial, smul_eq_mul, mul_one]

end OMA.P_arxiv_2202_08565

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main :=
  OMA.P_arxiv_2202_08565.solution
