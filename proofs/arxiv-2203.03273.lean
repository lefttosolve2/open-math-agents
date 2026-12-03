import OMAStatements.S_arxiv_2203_03273
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  have hEF : ∀ g : G, g ∈ OMA.S_arxiv_2203_03273.E G X ∨ g ∈ OMA.S_arxiv_2203_03273.F G X := by
    intro g
    by_cases h : ∃ x : X, g • x = x
    · exact Or.inr h
    · left
      intro x hx
      exact h ⟨x, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hE, hF⟩ := hcon
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Subgroup.closure (OMA.S_arxiv_2203_03273.E G X) := by
      by_contra h
      rw [not_exists] at h
      exact hE ((Subgroup.eq_top_iff' _).mpr (fun x => not_not.mp (h x)))
    obtain ⟨b, hb⟩ : ∃ b, b ∉ Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) := by
      by_contra h
      rw [not_exists] at h
      exact hF ((Subgroup.eq_top_iff' _).mpr (fun x => not_not.mp (h x)))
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
      have h1 := Subgroup.mul_mem _ (Subgroup.subset_closure h) (Subgroup.inv_mem _ hbE)
      rwa [mul_inv_cancel_right] at h1
    · apply hb
      have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ haF) (Subgroup.subset_closure h)
      rwa [inv_mul_cancel_left] at h1
  · rintro g x ⟨f, hf, hgx⟩
    have hfix : (f⁻¹ * g) • x = x := by
      rw [mul_smul, hgx, inv_smul_smul]
    have h1 : f⁻¹ * g ∈ Subgroup.closure (OMA.S_arxiv_2203_03273.F G X) :=
      Subgroup.subset_closure ⟨x, hfix⟩
    have h2 := Subgroup.mul_mem _ hf h1
    rwa [mul_inv_cancel_left] at h2
  · have hP : ∀ n : ℕ, ∀ g : G, orderOf g = n → (∃ x : X, g • x = x) →
        g ∈ Subgroup.closure {g : G | g ∈ OMA.S_arxiv_2203_03273.F G X
          ∧ IsPrimePow (orderOf g)} := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro g hg hfix
        by_cases hpp : IsPrimePow n
        · exact Subgroup.subset_closure ⟨hfix, hg ▸ hpp⟩
        · have hn0 : 0 < n := hg ▸ orderOf_pos g
          by_cases hn1 : n = 1
          · have hg1 : g = 1 := orderOf_eq_one_iff.mp (hg.trans hn1)
            rw [hg1]
            exact Subgroup.one_mem _
          · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
            obtain ⟨x, hx⟩ := hfix
            have hfixpow : ∀ k : ℕ, (g ^ k) • x = x := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk => rw [pow_succ, mul_smul, hx, ihk]
            have hab : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
              Nat.ordProj_mul_ordCompl_eq_self n p
            have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0.ne' hpn
            have ha1 : 1 < p ^ n.factorization p := Nat.one_lt_pow hk.ne' hp.one_lt
            have hb0 : n / p ^ n.factorization p ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hab
              exact hn0.ne hab
            have hb1 : 1 < n / p ^ n.factorization p := by
              by_contra hcon
              have hb : n / p ^ n.factorization p = 1 :=
                le_antisymm (not_lt.mp hcon) (Nat.one_le_iff_ne_zero.mpr hb0)
              apply hpp
              rw [isPrimePow_nat_iff]
              refine ⟨p, n.factorization p, hp, hk, ?_⟩
              rw [hb, mul_one] at hab
              exact hab
            have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
              (Nat.coprime_ordCompl hp hn0.ne').pow_left _
            have hda : p ^ n.factorization p ∣ orderOf g := by
              rw [hg]
              exact Dvd.intro _ hab
            have hdb : n / p ^ n.factorization p ∣ orderOf g := by
              rw [hg]
              exact Dvd.intro_left _ hab
            have hoa : orderOf (g ^ (p ^ n.factorization p)) < n := by
              rw [orderOf_pow_of_dvd (show p ^ n.factorization p ≠ 0 from (lt_trans Nat.zero_lt_one ha1).ne') hda, hg]
              exact Nat.div_lt_self hn0 ha1
            have hob : orderOf (g ^ (n / p ^ n.factorization p)) < n := by
              rw [orderOf_pow_of_dvd hb0 hdb, hg]
              exact Nat.div_lt_self hn0 hb1
            have hma := ih _ hoa (g ^ (p ^ n.factorization p)) rfl ⟨x, hfixpow _⟩
            have hmb := ih _ hob (g ^ (n / p ^ n.factorization p)) rfl ⟨x, hfixpow _⟩
            have hbez := Nat.gcd_eq_gcd_ab (p ^ n.factorization p) (n / p ^ n.factorization p)
            rw [Nat.Coprime] at hcop
            rw [hcop] at hbez
            have hgdec : g = (g ^ (p ^ n.factorization p))
                  ^ (Nat.gcdA (p ^ n.factorization p) (n / p ^ n.factorization p))
                * (g ^ (n / p ^ n.factorization p))
                  ^ (Nat.gcdB (p ^ n.factorization p) (n / p ^ n.factorization p)) := by
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez]
              simp
            rw [hgdec]
            exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hma _) (Subgroup.zpow_mem _ hmb _)
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      exact hP _ g rfl hg
    · exact Subgroup.closure_mono (fun g hg => hg.1)
