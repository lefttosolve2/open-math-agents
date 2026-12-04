import OMAStatements.S_arxiv_2203_03273

namespace OMA.P_arxiv_2203_03273

open OMA.S_arxiv_2203_03273

private lemma mem_closure_primePow_of_mem_F {G X : Type} [Group G] [Finite G] [MulAction G X] :
    ∀ n : ℕ, ∀ g : G, orderOf g = n → g ∈ F G X →
      g ∈ Subgroup.closure {h : G | h ∈ F G X ∧ IsPrimePow (orderOf h)} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hord hgF
    rcases hgF with ⟨x, hx⟩
    have hpow_fix : ∀ k : ℕ, (g ^ k) • x = x := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm => rw [pow_succ', mul_smul, ihm, hx]
    have hord_pos : 0 < n := hord ▸ orderOf_pos g
    by_cases hn1 : n = 1
    · have hg1 : g = 1 := orderOf_eq_one_iff.mp (hord.trans hn1)
      rw [hg1]
      exact Subgroup.one_mem _
    · by_cases hpp : IsPrimePow n
      · exact Subgroup.subset_closure ⟨⟨x, hx⟩, hord.symm ▸ hpp⟩
      · have hn_ge2 : 2 ≤ n := by omega
        obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        let e : ℕ := n.factorization p
        let a : ℕ := p ^ e
        let b : ℕ := n / a
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
        have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
        have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt he_pos.ne'
        have hb_gt1 : 1 < b := by
          by_contra hb_le
          have hb1 : b = 1 := by
            have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hord_pos ha_dvd) (by positivity)
            omega
          have hna : n = a := by rw [← hab, hb1, mul_one]
          exact hpp (hna ▸ hp.isPrimePow.pow he_pos.ne')
        have hcop : Nat.Coprime a b :=
          (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left e
        have hbez : (Nat.gcdA a b : ℤ) * (a : ℤ) + (Nat.gcdB a b : ℤ) * (b : ℤ) = 1 := by
          have := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one] at this
          push_cast at this
          linarith
        have hga_ord : orderOf (g ^ a) = b := by
          rw [orderOf_pow g, hord]
          have hgcdn : Nat.gcd n a = a := Nat.gcd_eq_right ha_dvd
          rw [hgcdn]
        have hgb_ord : orderOf (g ^ b) = a := by
          rw [orderOf_pow g, hord]
          have hb_dvd : b ∣ n := ⟨a, by rw [← hab, mul_comm]⟩
          have hgcdn : Nat.gcd n b = b := Nat.gcd_eq_right hb_dvd
          rw [hgcdn, ← hab, Nat.mul_div_cancel _ (by omega)]
        have hb_lt : b < n := by nlinarith
        have ha_lt : a < n := by nlinarith
        have hga_mem : g ^ a ∈ Subgroup.closure {h : G | h ∈ F G X ∧ IsPrimePow (orderOf h)} :=
          ih b hb_lt (g ^ a) hga_ord ⟨x, hpow_fix a⟩
        have hgb_mem : g ^ b ∈ Subgroup.closure {h : G | h ∈ F G X ∧ IsPrimePow (orderOf h)} :=
          ih a ha_lt (g ^ b) hgb_ord ⟨x, hpow_fix b⟩
        have hg_eq : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
          have hexp : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by linarith
          rw [hexp, zpow_one]
        rw [hg_eq]
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hga_mem _) (Subgroup.zpow_mem _ hgb_mem _)

theorem solution : ∀ (G X : Type) [Group G] [Finite G] [MulAction G X],
    (Subgroup.closure (E G X) = ⊤ ∨ Subgroup.closure (F G X) = ⊤) ∧
    (∀ (g : G) (x : X), (∃ f ∈ Subgroup.closure (F G X), g • x = f • x) →
      g ∈ Subgroup.closure (F G X)) ∧
    Subgroup.closure (F G X) = Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
  intro G X _ _ _
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    rcases h with ⟨hE_ne, hF_ne⟩
    have hE_ex : ∃ a : G, a ∉ Subgroup.closure (E G X) := by
      by_contra hall
      push Not at hall
      exact hE_ne (eq_top_iff.mpr fun x _ => hall x)
    have hF_ex : ∃ b : G, b ∉ Subgroup.closure (F G X) := by
      by_contra hall
      push Not at hall
      exact hF_ne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨a, ha⟩ := hE_ex
    obtain ⟨b, hb⟩ := hF_ex
    have haF : a ∈ Subgroup.closure (F G X) := by
      by_cases hax : ∃ x : X, a • x = x
      · exact Subgroup.subset_closure hax
      · exfalso
        push Not at hax
        exact ha (Subgroup.subset_closure (show a ∈ E G X from hax))
    have hbE : b ∈ Subgroup.closure (E G X) := by
      by_cases hbx : ∃ x : X, b • x = x
      · exact absurd (Subgroup.subset_closure (show b ∈ F G X from hbx)) hb
      · push Not at hbx
        exact Subgroup.subset_closure (show b ∈ E G X from hbx)
    by_cases hab : ∃ x : X, (a * b) • x = x
    · have habF : a * b ∈ Subgroup.closure (F G X) :=
        Subgroup.subset_closure (show a * b ∈ F G X from hab)
      have : b = a⁻¹ * (a * b) := (inv_mul_cancel_left a b).symm
      rw [this] at hb
      exact hb (Subgroup.mul_mem _ (Subgroup.inv_mem _ haF) habF)
    · push Not at hab
      have habE : a * b ∈ Subgroup.closure (E G X) :=
        Subgroup.subset_closure (show a * b ∈ E G X from hab)
      have : a = (a * b) * b⁻¹ := (mul_inv_cancel_right a b).symm
      rw [this] at ha
      exact ha (Subgroup.mul_mem _ habE (Subgroup.inv_mem _ hbE))
  · rintro g x ⟨f, hf, hgf⟩
    have hfix : (f⁻¹ * g) • x = x := by
      rw [mul_smul, hgf, inv_smul_smul]
    have hfg : f⁻¹ * g ∈ Subgroup.closure (F G X) :=
      Subgroup.subset_closure (show f⁻¹ * g ∈ F G X from ⟨x, hfix⟩)
    have : g = f * (f⁻¹ * g) := (mul_inv_cancel_left f g).symm
    rw [this]
    exact Subgroup.mul_mem _ hf hfg
  · refine le_antisymm ?_ (Subgroup.closure_mono fun g hg => hg.1)
    rw [Subgroup.closure_le]
    intro g hg
    exact mem_closure_primePow_of_mem_F (orderOf g) g rfl hg

end OMA.P_arxiv_2203_03273

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := OMA.P_arxiv_2203_03273.solution
