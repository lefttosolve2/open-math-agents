import OMAStatements.S_arxiv_2203_03273
import Mathlib

open OMA.S_arxiv_2203_03273

theorem OMA.Fzpow_03273 {G X : Type} [Group G] [MulAction G X] (g : G) (hg : g ∈ F G X) (k : ℤ) :
    g ^ k ∈ F G X := by
  obtain ⟨x, hx⟩ := hg
  have h1 : g ∈ MulAction.stabilizer G x := hx
  exact ⟨x, (MulAction.stabilizer G x).zpow_mem h1 k⟩

theorem OMA.pp_03273 {G X : Type} [Group G] [Finite G] [MulAction G X] :
    ∀ n : ℕ, ∀ g ∈ F G X, orderOf g = n →
      g ∈ Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hg hn
  have hpos : 0 < orderOf g := orderOf_pos g
  by_cases h1 : n = 1
  · rw [h1, orderOf_eq_one_iff] at hn; rw [hn]; exact Subgroup.one_mem _
  by_cases hpp : IsPrimePow n
  · exact Subgroup.subset_closure ⟨hg, hn ▸ hpp⟩
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac with hp
  have hprime : p.Prime := Nat.minFac_prime h1
  set k := n.factorization p with hk
  have hkpos : 0 < k := hprime.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
  set a := p ^ k with ha
  set b := n / a with hb
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hprime hn0).pow_left k
  have ha1 : 1 < a := Nat.one_lt_pow hkpos.ne' hprime.one_lt
  have hb1 : 1 < b := by
    rcases Nat.lt_trichotomy b 1 with h | h | h
    · exfalso; have : b = 0 := Nat.lt_one_iff.mp h
      rw [this, mul_zero] at hab; omega
    · exfalso; apply hpp; rw [h, mul_one] at hab
      exact ⟨p, k, hprime.prime, hkpos, hab⟩
    · exact h
  have hadvd : a ∣ orderOf g := hn ▸ ⟨b, hab.symm⟩
  have hbdvd : b ∣ orderOf g := hn ▸ ⟨a, by rw [mul_comm]; exact hab.symm⟩
  have hoa : orderOf (g ^ a) = b := by
    rw [orderOf_pow_of_dvd (by omega) hadvd, hn, ← hab, Nat.mul_div_cancel_left _ (by omega)]
  have hob : orderOf (g ^ b) = a := by
    rw [orderOf_pow_of_dvd (by omega) hbdvd, hn, ← hab, Nat.mul_div_cancel _ (by omega)]
  have hga : g ^ a ∈ Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} :=
    ih b (by rw [← hab]; nlinarith) _ (by simpa using OMA.Fzpow_03273 g hg (a : ℤ)) hoa
  have hgb : g ^ b ∈ Subgroup.closure {g | g ∈ F G X ∧ IsPrimePow (orderOf g)} :=
    ih a (by rw [← hab]; nlinarith) _ (by simpa using OMA.Fzpow_03273 g hg (b : ℤ)) hob
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; rfl
  have : g = (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hga _) (Subgroup.zpow_mem _ hgb _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_03273.main := by
  intro G X _ _ _
  have hFK : ∀ g, g ∉ Subgroup.closure (F G X) → g ∈ E G X := by
    intro g hg x hx
    exact hg (Subgroup.subset_closure ⟨x, hx⟩)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hK : Subgroup.closure (F G X) = ⊤
    · exact Or.inr hK
    · left
      obtain ⟨y, hy⟩ : ∃ y, y ∉ Subgroup.closure (F G X) := by
        by_contra h; push Not at h; exact hK (eq_top_iff.mpr (fun g _ => h g))
      rw [eq_top_iff]
      intro g _
      by_cases hg : g ∈ Subgroup.closure (F G X)
      · have h1 : g * y ∉ Subgroup.closure (F G X) := by
          intro h; apply hy
          have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) h
          simpa using this
        have h2 : y⁻¹ ∉ Subgroup.closure (F G X) := fun h => hy (by simpa using Subgroup.inv_mem _ h)
        have := Subgroup.mul_mem _ (Subgroup.subset_closure (hFK _ h1))
          (Subgroup.subset_closure (hFK _ h2))
        simpa using this
      · exact Subgroup.subset_closure (hFK g hg)
  · rintro g x ⟨f, hf, hgf⟩
    have h1 : f⁻¹ * g ∈ F G X := ⟨x, by rw [mul_smul, hgf, inv_smul_smul]⟩
    have := Subgroup.mul_mem _ hf (Subgroup.subset_closure h1)
    simpa using this
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      exact OMA.pp_03273 _ g hg rfl
    · exact Subgroup.closure_mono (fun g hg => hg.1)
