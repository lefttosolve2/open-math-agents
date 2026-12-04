import OMAStatements.S_arxiv_2203_03273
import Mathlib

theorem OMA.aux_2203_03273 (G X : Type) [Group G] [Finite G] [MulAction G X] :
    ∀ n : ℕ, ∀ g : G, orderOf g = n → (∃ x : X, g • x = x) →
      g ∈ Subgroup.closure
        {g : G | g ∈ OMA.S_arxiv_2203_03273.F G X ∧ IsPrimePow (orderOf g)} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hx
    by_cases hpp : IsPrimePow n
    · apply Subgroup.subset_closure
      exact ⟨hx, hg ▸ hpp⟩
    · by_cases h1 : n = 1
      · have hg1 : g = 1 := orderOf_eq_one_iff.mp (hg.trans h1)
        rw [hg1]
        exact Subgroup.one_mem _
      · have hn0 : n ≠ 0 := by
          rw [← hg]
          exact (orderOf_pos g).ne'
        have hp : (n.minFac).Prime := Nat.minFac_prime h1
        have hpn : n.minFac ∣ n := Nat.minFac_dvd n
        have hk : 0 < n.factorization n.minFac := hp.factorization_pos_of_dvd hn0 hpn
        obtain ⟨a, ha_def⟩ : ∃ a, a = n.minFac ^ n.factorization n.minFac := ⟨_, rfl⟩
        obtain ⟨b, hb_def⟩ : ∃ b, b = n / n.minFac ^ n.factorization n.minFac := ⟨_, rfl⟩
        have hab : a * b = n := by
          rw [ha_def, hb_def]
          exact Nat.ordProj_mul_ordCompl_eq_self n n.minFac
        have hcop : Nat.Coprime a b := by
          rw [ha_def, hb_def]
          exact (Nat.coprime_ordCompl hp hn0).pow_left _
        have ha1 : 1 < a := by
          rw [ha_def]
          exact Nat.one_lt_pow hk.ne' hp.one_lt
        have hb0 : b ≠ 0 := by
          rintro h
          rw [h, mul_zero] at hab
          exact hn0 hab.symm
        have hb1 : 1 < b := by
          by_contra hb
          have hbe : b = 1 := by omega
          rw [hbe, mul_one] at hab
          apply hpp
          rw [← hab, ha_def]
          exact hp.isPrimePow.pow hk.ne'
        obtain ⟨x, hx⟩ := hx
        have hfix : ∀ m : ℕ, (g ^ m) • x = x := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ, mul_smul, hx, ihm]
        have hoa : orderOf (g ^ a) = b := by
          rw [orderOf_pow_of_dvd (by omega) (by rw [hg]; exact Dvd.intro _ hab), hg]
          exact Nat.div_eq_of_eq_mul_right (by omega) hab.symm
        have hob : orderOf (g ^ b) = a := by
          rw [orderOf_pow_of_dvd hb0 (by rw [hg]; exact Dvd.intro_left _ hab), hg]
          exact Nat.div_eq_of_eq_mul_left (by omega) hab.symm
        have hga := ih b (by nlinarith) (g ^ a) hoa ⟨x, hfix a⟩
        have hgb := ih a (by nlinarith) (g ^ b) hob ⟨x, hfix b⟩
        have hbez : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
          have h := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one] at h
          exact_mod_cast h
        have hgeq : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez,
            zpow_one]
        rw [hgeq]
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hga _) (Subgroup.zpow_mem _ hgb _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  have hEF : ∀ g : G, g ∈ OMA.S_arxiv_2203_03273.E G X ∨
      g ∈ OMA.S_arxiv_2203_03273.F G X := by
    intro g
    by_cases h : ∃ x : X, g • x = x
    · exact Or.inr h
    · left
      intro x hx
      exact h ⟨x, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hE, hF⟩ := hcon
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Subgroup.closure (OMA.S_arxiv_2203_03273.E G X) := by
      by_contra h
      push_neg at h
      exact hE ((Subgroup.eq_top_iff' _).mpr h)
    obtain ⟨b, hb⟩ : ∃ b, b ∉ Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) := by
      by_contra h
      push_neg at h
      exact hF ((Subgroup.eq_top_iff' _).mpr h)
    have haF : a ∈ Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) := by
      rcases hEF a with h | h
      · exact absurd (Subgroup.subset_closure h) ha
      · exact Subgroup.subset_closure h
    have hbE : b ∈ Subgroup.closure (OMA.S_arxiv_2203_03273.E G X) := by
      rcases hEF b with h | h
      · exact Subgroup.subset_closure h
      · exact absurd (Subgroup.subset_closure h) hb
    rcases hEF (a * b) with h | h
    · apply ha
      have h3 := Subgroup.mul_mem _ (Subgroup.subset_closure h) (Subgroup.inv_mem _ hbE)
      rwa [mul_inv_cancel_right] at h3
    · apply hb
      have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ haF) (Subgroup.subset_closure h)
      rwa [inv_mul_cancel_left] at h3
  · rintro g x ⟨f, hf, hgx⟩
    have h1 : (f⁻¹ * g) • x = x := by
      rw [mul_smul, hgx, inv_smul_smul]
    have h2 : f⁻¹ * g ∈ Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) :=
      Subgroup.subset_closure ⟨x, h1⟩
    have h3 := Subgroup.mul_mem _ hf h2
    rwa [mul_inv_cancel_left] at h3
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      exact OMA.aux_2203_03273 G X (orderOf g) g rfl hg
    · exact Subgroup.closure_mono (fun g hg => hg.1)
