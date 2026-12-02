import OMAStatements.S_mo_477522

-- Problem: Polynomial $f(x)$ has positive coefficients and only real roots. How many polynomials formed from terms of $f(x)$ also have only real roots?
-- Upstream: formal-conjectures statements/mo-477522.lean:0 (declaration OMA.S_mo_477522.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea: a real polynomial with nonnegative coefficients that splits has all roots
-- nonpositive, hence is a constant times a product of factors X - r with r ≤ 0.
-- Such a product has nonnegative coefficients whose support is a block of
-- consecutive exponents. So every successful selection is an interval, and
-- (i, j) ↦ Icc i j is a bijection from successful intervals to successful selections.

open Polynomial

namespace OMA.Aux477522

/-- Nonnegative coefficients with support a block of consecutive exponents. -/
def Good (P : ℝ[X]) : Prop :=
  (∀ k, 0 ≤ P.coeff k) ∧
  (∀ i k j, i ≤ k → k ≤ j → 0 < P.coeff i → 0 < P.coeff j → 0 < P.coeff k)

theorem good_step (Q : ℝ[X]) (r : ℝ) (hr : r ≤ 0) (hQ : Good Q) :
    Good ((X - C r) * Q) := by
  obtain ⟨hn, hI⟩ := hQ
  have h0 : ((X - C r) * Q).coeff 0 = -r * Q.coeff 0 := by
    simp [mul_coeff_zero]
  have hs : ∀ k, ((X - C r) * Q).coeff (k + 1) = Q.coeff k - Q.coeff (k + 1) * r := by
    intro k
    rw [coeff_X_sub_C_mul (p := Q) (r := r) (a := k)]
    ring
  have hw : ∀ m, 0 < ((X - C r) * Q).coeff m →
      ∃ m', m' ≤ m ∧ m ≤ m' + 1 ∧ 0 < Q.coeff m' := by
    intro m hm
    cases m with
    | zero =>
      refine ⟨0, le_refl _, by omega, ?_⟩
      rw [h0] at hm
      rcases (hn 0).lt_or_eq with h | h
      · exact h
      · rw [← h] at hm
        simp at hm
    | succ m0 =>
      rw [hs] at hm
      rcases (hn m0).lt_or_eq with h | h
      · exact ⟨m0, by omega, by omega, h⟩
      · refine ⟨m0 + 1, le_refl _, by omega, ?_⟩
        rcases (hn (m0 + 1)).lt_or_eq with h' | h'
        · exact h'
        · rw [← h, ← h'] at hm
          simp at hm
  refine ⟨?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      rw [h0]
      exact mul_nonneg (by linarith) (hn 0)
    | succ k0 =>
      rw [hs]
      nlinarith [hn k0, hn (k0 + 1), mul_nonneg (hn (k0 + 1)) (neg_nonneg.mpr hr)]
  · intro i k j hik hkj hi hj
    rcases hik.eq_or_lt with h | h
    · rw [← h]
      exact hi
    · obtain ⟨i', hi1, hi2, hi3⟩ := hw i hi
      obtain ⟨j', hj1, hj2, hj3⟩ := hw j hj
      cases k with
      | zero => omega
      | succ k0 =>
        have hk0 : 0 < Q.coeff k0 := hI i' k0 j' (by omega) (by omega) hi3 hj3
        rw [hs]
        nlinarith [hn (k0 + 1), mul_nonneg (hn (k0 + 1)) (neg_nonneg.mpr hr)]

theorem good_prod (m : Multiset ℝ) (hm : ∀ r ∈ m, r ≤ 0) :
    Good (m.map (fun r => X - C r)).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    have key : ∀ t, 0 < (1 : ℝ[X]).coeff t → t = 0 := by
      intro t ht
      by_contra h
      simp [coeff_one, h] at ht
    refine ⟨?_, ?_⟩
    · intro k
      simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
      split_ifs <;> norm_num
    · intro i k j hik hkj hi hj
      simp only [Multiset.map_zero, Multiset.prod_zero] at hi hj ⊢
      have hj0 := key j hj
      have hk0 : k = 0 := by omega
      have hi0 : i = 0 := by omega
      rw [hk0]
      rw [hi0] at hi
      exact hi
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact good_step _ a (hm a (Multiset.mem_cons_self a s))
      (ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr)))

theorem interval_of_splits (f : ℝ[X]) (hf : f.Splits) (hnn : ∀ k, 0 ≤ f.coeff k)
    (i k j : ℕ) (hik : i ≤ k) (hkj : k ≤ j) (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) :
    f.coeff k ≠ 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hi
  have hroots : ∀ r ∈ f.roots, r ≤ 0 := by
    intro r hr
    by_contra hpos
    have hpos' : 0 < r := not_le.mp hpos
    have hev : f.eval r = 0 := (mem_roots hf0).mp hr
    rw [eval_eq_sum_range] at hev
    have hsum : 0 < ∑ t ∈ Finset.range (f.natDegree + 1), f.coeff t * r ^ t := by
      apply Finset.sum_pos'
      · intro t _
        exact mul_nonneg (hnn t) (pow_nonneg hpos'.le t)
      · refine ⟨i, ?_, mul_pos (lt_of_le_of_ne (hnn i) (Ne.symm hi)) (pow_pos hpos' i)⟩
        rw [Finset.mem_range]
        have := le_natDegree_of_ne_zero hi
        omega
    linarith
  have hG := good_prod f.roots hroots
  have heq := hf.eq_prod_roots
  have hc : ∀ t, f.coeff t =
      f.leadingCoeff * ((f.roots.map (fun r => X - C r)).prod).coeff t := by
    intro t
    calc f.coeff t
        = (C f.leadingCoeff * (f.roots.map (fun r => X - C r)).prod).coeff t := by
          rw [← heq]
      _ = _ := coeff_C_mul _
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hpi : 0 < ((f.roots.map (fun r => X - C r)).prod).coeff i := by
    refine lt_of_le_of_ne (hG.1 i) ?_
    intro h
    apply hi
    rw [hc, ← h, mul_zero]
  have hpj : 0 < ((f.roots.map (fun r => X - C r)).prod).coeff j := by
    refine lt_of_le_of_ne (hG.1 j) ?_
    intro h
    apply hj
    rw [hc, ← h, mul_zero]
  have hpk := hG.2 i k j hik hkj hpi hpj
  rw [hc]
  exact mul_ne_zero hlc hpk.ne'

end OMA.Aux477522

theorem OMA.solution : type_of% @OMA.S_mo_477522.main := by
  intro n a ha _
  classical
  symm
  apply Finset.card_bij (fun ij _ => Finset.Icc ij.1 ij.2)
  · intro ij hij
    simp only [OMA.S_mo_477522.intervals, OMA.S_mo_477522.options, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_powerset] at hij ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hij
    refine ⟨?_, ⟨ij.1, Finset.mem_Icc.mpr ⟨le_refl _, h3⟩⟩, h4⟩
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  · intro ij hij ij' hij' heq
    simp only [OMA.S_mo_477522.intervals, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hij hij'
    obtain ⟨_, h3, _⟩ := hij
    obtain ⟨_, h3', _⟩ := hij'
    have heq' : Finset.Icc ij.1 ij.2 = Finset.Icc ij'.1 ij'.2 := heq
    have a1 : ij.1 ∈ Finset.Icc ij'.1 ij'.2 := by
      rw [← heq']
      exact Finset.mem_Icc.mpr ⟨le_refl _, h3⟩
    have a2 : ij.2 ∈ Finset.Icc ij'.1 ij'.2 := by
      rw [← heq']
      exact Finset.mem_Icc.mpr ⟨h3, le_refl _⟩
    have a3 : ij'.1 ∈ Finset.Icc ij.1 ij.2 := by
      rw [heq']
      exact Finset.mem_Icc.mpr ⟨le_refl _, h3'⟩
    have a4 : ij'.2 ∈ Finset.Icc ij.1 ij.2 := by
      rw [heq']
      exact Finset.mem_Icc.mpr ⟨h3', le_refl _⟩
    rw [Finset.mem_Icc] at a1 a2 a3 a4
    exact Prod.ext (by omega) (by omega)
  · intro s hs
    simp only [OMA.S_mo_477522.options, Finset.mem_filter, Finset.mem_powerset] at hs
    obtain ⟨hsub, hne, hsp⟩ := hs
    have hc : ∀ k, (OMA.S_mo_477522.chosen a s).coeff k = if k ∈ s then a k else 0 := by
      intro k
      simp [OMA.S_mo_477522.chosen]
    have hle : ∀ k ∈ s, k ≤ n := by
      intro k hk
      have := Finset.mem_range.mp (hsub hk)
      omega
    have hnn : ∀ k, 0 ≤ (OMA.S_mo_477522.chosen a s).coeff k := by
      intro k
      rw [hc]
      split_ifs with h
      · exact (ha k (hle k h)).le
      · exact le_refl _
    have hmem : ∀ k ∈ s, (OMA.S_mo_477522.chosen a s).coeff k ≠ 0 := by
      intro k hk
      rw [hc, if_pos hk]
      exact (ha k (hle k hk)).ne'
    have hmin := Finset.min'_mem s hne
    have hmax := Finset.max'_mem s hne
    have hIcc : Finset.Icc (s.min' hne) (s.max' hne) = s := by
      ext k
      rw [Finset.mem_Icc]
      constructor
      · rintro ⟨hk1, hk2⟩
        have hk := OMA.Aux477522.interval_of_splits _ hsp hnn _ k _ hk1 hk2
          (hmem _ hmin) (hmem _ hmax)
        by_contra hks
        rw [hc, if_neg hks] at hk
        exact hk rfl
      · intro hk
        exact ⟨Finset.min'_le s k hk, Finset.le_max' s k hk⟩
    refine ⟨(s.min' hne, s.max' hne), ?_, hIcc⟩
    simp only [OMA.S_mo_477522.intervals, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, Finset.min'_le s _ hmax, ?_⟩
    · have := hle _ hmin
      omega
    · have := hle _ hmax
      omega
    · rw [hIcc]
      exact hsp
