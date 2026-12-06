import OMAStatements.S_arxiv_2202_08565

open OMA.S_arxiv_2202_08565
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  have hdeg_single : ∀ {α : Type} (i : α) (k : ℕ), (Finsupp.single i k).degree = k := by
    intro α i k
    change (Finsupp.single i k).sum (fun _ e => e) = k
    exact Finsupp.sum_single_index rfl
  have hdeg_nsmul : ∀ {α : Type} (k : ℕ) (u : α →₀ ℕ), (k • u).degree = k * u.degree := by
    intro α k u
    induction k with
    | zero => simp [Finsupp.degree]
    | succ k ih =>
      rw [succ_nsmul', map_add, ih, add_mul, one_mul, add_comm]
  have hmon_pow : ∀ {α : Type} (a : α →₀ ℕ) (k : ℕ),
      (monomial a (1 : K)) ^ k = monomial (k • a) (1 : K) := by
    intro α a k
    induction k with
    | zero => simp [monomial_zero']
    | succ k ih =>
      rw [pow_succ, ih, monomial_mul, one_mul]
      congr 1
      simp [add_smul, add_comm]
  have hprod_mon : ∀ (s : VeroneseVariables n d →₀ ℕ) (f : Finset (VeroneseVariables n d)),
      (∏ a ∈ f, (monomial a.val (1 : K)) ^ (s a)) =
        monomial (∑ a ∈ f, s a • a.val) (1 : K) := by
    intro s f
    classical
    induction f using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a f ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, hmon_pow a.val (s a), ih,
        monomial_mul, one_mul]
  have hsub_mon : ∀ (s : VeroneseVariables n d →₀ ℕ) (c : K),
      substitution K n d (monomial s c) =
        monomial (∑ a ∈ s.support, s a • a.val) c := by
    intro s c
    rw [substitution, aeval_monomial, algebraMap_eq, Finsupp.prod, hprod_mon]
    rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
  have hsum_deg : ∀ (s : VeroneseVariables n d →₀ ℕ),
      (∑ a ∈ s.support, s a • a.val).degree = s.degree * d := by
    intro s
    have h1 : ∀ f : Finset (VeroneseVariables n d),
        (∑ a ∈ f, s a • a.val).degree = ∑ a ∈ f, s a * a.val.degree := by
      intro f
      classical
      induction f using Finset.induction_on with
      | empty => simp [Finsupp.degree]
      | insert a f ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, hdeg_nsmul, ih]
    rw [h1 s.support]
    have h2 : ∑ a ∈ s.support, s a * a.val.degree = ∑ a ∈ s.support, s a * d :=
      Finset.sum_congr rfl fun a _ => by rw [a.property]
    rw [h2, ← Finset.sum_mul]
    rfl
  have hdeg_wt : ∀ {σ : Type} (u : σ →₀ ℕ), Finsupp.weight (1 : σ → ℕ) u = u.degree := by
    intro σ u
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
    rfl
  have hhom_mon : ∀ {σ : Type} (u : σ →₀ ℕ) (c : K) (m : ℕ),
      u.degree = m → (monomial u c).IsHomogeneous m := by
    intro σ u c m hm v hv
    have hvu : v = u := Finset.mem_singleton.1 (support_monomial_subset (mem_support_iff.2 hv))
    rw [hdeg_wt, hvu]
    exact hm
  have exists_le : ∀ (m : Fin (n + 1) →₀ ℕ) (k : ℕ),
      k ≤ m.degree → ∃ a : Fin (n + 1) →₀ ℕ, a ≤ m ∧ a.degree = k := by
    intro m k
    induction k with
    | zero =>
      intro _
      exact ⟨0, bot_le, by simp [Finsupp.degree]⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ham, ha_deg⟩ := ih (Nat.le_of_succ_le hk)
      have hex : ∃ i : Fin (n + 1), a i < m i := by
        by_contra hno
        push Not at hno
        have hma : m ≤ a := fun i => hno i
        have heq : m = a := le_antisymm hma ham
        rw [heq, ha_deg] at hk
        exact Nat.not_succ_le_self k hk
      obtain ⟨i, hi⟩ := hex
      refine ⟨a + Finsupp.single i 1, ?_, ?_⟩
      · intro j
        classical
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hj), add_zero]
          exact ham j
      · rw [map_add, ha_deg, hdeg_single]
  have exists_pre : ∀ (k : ℕ) (m : Fin (n + 1) →₀ ℕ),
      m.degree = k * d →
        ∃ s : VeroneseVariables n d →₀ ℕ,
          s.degree = k ∧ substitution K n d (monomial s 1) = monomial m 1 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [zero_mul] at hm
      have hm0 : m = 0 := by
        ext i
        rw [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hi
        have hmem : i ∈ m.support := Finsupp.mem_support_iff.2 hi
        have hle : m i ≤ m.degree :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        omega
      subst hm0
      refine ⟨0, by simp [Finsupp.degree], ?_⟩
      simp [substitution, monomial_zero']
    | succ k ih =>
      intro m hm
      have hd_le : d ≤ m.degree := by
        rw [hm, Nat.succ_mul]
        exact Nat.le_add_left d (k * d)
      obtain ⟨a, ham, ha_deg⟩ := exists_le m d hd_le
      let m' : Fin (n + 1) →₀ ℕ := m - a
      have hmm' : a + m' = m := by
        ext i
        exact Nat.add_sub_of_le (ham i)
      have hm'_deg : m'.degree = k * d := by
        have h1 := congrArg Finsupp.degree hmm'
        rw [map_add, ha_deg, hm, Nat.succ_mul] at h1
        omega
      obtain ⟨s', hs'_deg, hs'_eq⟩ := ih m' hm'_deg
      let v : VeroneseVariables n d := ⟨a, ha_deg⟩
      refine ⟨s' + Finsupp.single v 1, ?_, ?_⟩
      · rw [map_add, hs'_deg, hdeg_single]
      · have hs_mul : monomial (s' + Finsupp.single v 1) (1 : K) =
            monomial s' (1 : K) * monomial (Finsupp.single v 1) (1 : K) := by
          rw [monomial_mul, one_mul]
        have hv_sub : substitution K n d (monomial (Finsupp.single v 1) (1 : K)) =
            monomial a (1 : K) := by
          rw [substitution, aeval_monomial, map_one, one_mul]
          rw [Finsupp.prod_single_index (by simp)]
          simp [v]
        rw [hs_mul, map_mul, hs'_eq, hv_sub, monomial_mul, one_mul, add_comm m' a, hmm']
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_homogeneousSubmodule]
    rw [SetLike.mem_coe, mem_homogeneousSubmodule] at hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem (homogeneousSubmodule (Fin (n + 1)) K (t * d)) ?_
    intro s hs
    have hs_deg : s.degree = t := by
      rw [← hdeg_wt]
      exact hp (mem_support_iff.1 hs)
    rw [mem_homogeneousSubmodule, AlgHom.toLinearMap_apply, hsub_mon]
    exact hhom_mon _ _ (t * d) (by rw [hsum_deg, hs_deg])
  · intro q hq
    rw [mem_homogeneousSubmodule] at hq
    rw [q.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_deg : m.degree = t * d := by
      rw [← hdeg_wt]
      exact hq (mem_support_iff.1 hm)
    obtain ⟨s, hs_deg, hs_eq⟩ := exists_pre t m hm_deg
    refine ⟨q.coeff m • monomial s (1 : K), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_homogeneousSubmodule, smul_monomial]
      exact hhom_mon s (q.coeff m • 1) t hs_deg
    · change substitution K n d (q.coeff m • monomial s (1 : K)) = monomial m (q.coeff m)
      rw [map_smul, hs_eq, smul_monomial, smul_eq_mul, mul_one]
