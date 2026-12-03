import OMAStatements.S_arxiv_2203_03273

namespace OMAAux2203

theorem split (n : ℕ) (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    ∃ a b, 1 < a ∧ 1 < b ∧ a * b = n ∧ Nat.Coprime a b := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hn0 : n ≠ 0 := by omega
  have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
  have hcpos : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
  refine ⟨p ^ n.factorization p, n / p ^ n.factorization p, ?_, ?_,
    Nat.ordProj_mul_ordCompl_eq_self n p, (Nat.coprime_ordCompl hp hn0).pow_left _⟩
  · exact Nat.one_lt_pow hk.ne' hp.one_lt
  · by_contra hc
    have h1 : n / p ^ n.factorization p = 1 := by omega
    apply hpp
    have := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [h1, mul_one] at this
    exact ⟨p, n.factorization p, hp.prime, hk, this⟩

theorem hfix {G X : Type} [Group G] [MulAction G X] (g : G) (x : X) (hx : g • x = x) :
    ∀ k : ℕ, (g ^ k) • x = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hx, ih]

end OMAAux2203

open OMA.S_arxiv_2203_03273 OMAAux2203 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · by_cases hF : Subgroup.closure (F G X) = ⊤
    · right; exact hF
    · left
      set H := Subgroup.closure (F G X)
      obtain ⟨y, hy⟩ : ∃ y, y ∉ H := by
        by_contra hc
        push Not at hc
        exact hF (eq_top_iff.2 (fun g _ => hc g))
      have hE : ∀ z, z ∉ H → z ∈ E G X := fun z hz x hx => hz (Subgroup.subset_closure ⟨x, hx⟩)
      rw [eq_top_iff]
      intro g _
      by_cases hg : g ∈ H
      · have h1 : y * g ∉ H := fun h => hy (by
          have := H.mul_mem h (H.inv_mem hg)
          simpa using this)
        have : g = y⁻¹ * (y * g) := by group
        rw [this]
        exact (Subgroup.closure _).mul_mem
          ((Subgroup.closure _).inv_mem (Subgroup.subset_closure (hE y hy)))
          (Subgroup.subset_closure (hE _ h1))
      · exact Subgroup.subset_closure (hE g hg)
  · rintro g x ⟨f, hf, hgx⟩
    have h1 : f⁻¹ * g ∈ F G X := ⟨x, by rw [mul_smul, hgx, inv_smul_smul]⟩
    have := (Subgroup.closure _).mul_mem hf (Subgroup.subset_closure h1)
    simpa using this
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      have key : ∀ n, ∀ g : G, orderOf g = n → (∃ x : X, g • x = x) →
          g ∈ Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro g hn ⟨x, hx⟩
          have hpos : 0 < orderOf g := orderOf_pos g
          by_cases h1 : n = 1
          · rw [h1, orderOf_eq_one_iff] at hn
            rw [hn]; exact one_mem _
          by_cases hpp : IsPrimePow n
          · exact Subgroup.subset_closure ⟨⟨x, hx⟩, hn ▸ hpp⟩
          obtain ⟨a, b, ha, hb, hab, hcop⟩ := split n (by omega) hpp
          have hga : orderOf (g ^ a) = b := by
            rw [orderOf_pow_of_dvd (by omega) (hn ▸ ⟨b, hab.symm⟩), hn, ← hab,
              Nat.mul_div_cancel_left _ (by omega)]
          have hgb : orderOf (g ^ b) = a := by
            rw [orderOf_pow_of_dvd (by omega) (hn ▸ ⟨a, by rw [← hab, mul_comm]⟩), hn, ← hab,
              Nat.mul_div_cancel _ (by omega)]
          have m1 := ih b (by nlinarith) (g ^ a) hga ⟨x, hfix g x hx a⟩
          have m2 := ih a (by nlinarith) (g ^ b) hgb ⟨x, hfix g x hx b⟩
          have hbez := Nat.gcd_eq_gcd_ab a b
          rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at hbez
          have hg : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
            conv_lhs => rw [← zpow_one g]
            rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          rw [hg]
          exact mul_mem (zpow_mem m1 _) (zpow_mem m2 _)
      intro g hg
      exact key _ g rfl hg
    · exact Subgroup.closure_mono (fun g hg => hg.1)
