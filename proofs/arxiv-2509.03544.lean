import OMAStatements.S_arxiv_2509_03544

namespace OMA.P_arxiv_2509_03544

open OMA.S_arxiv_2509_03544

theorem disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro hmain
  have hcard :
      ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
          DihedralGroup 5)).filter
        (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
          x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
          x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card =
      ∑ x₃ : DihedralGroup 5,
        (Finset.univ.filter fun x₁ : DihedralGroup 5 => x₃ * x₁ = x₁ * x₃).card *
        (Finset.univ.filter fun x₄ : DihedralGroup 5 => x₃ * x₄ = x₄ * x₃).card := by
    have hbij :
        ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
            DihedralGroup 5)).filter
          (fun x =>
            x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
            x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card =
        ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5)).filter
          (fun t => t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1)).card := by
      refine Finset.card_bij (fun x _ => (x.2.2.1, x.1, x.2.2.2)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨_, _, h3, h4⟩
        constructor
        · calc
            x.2.2.1 * x.1 = x.2.2.1 * (x.2.2.1⁻¹ * x.1 * x.2.2.1) := by conv_lhs => rw [h3]
            _ = x.1 * x.2.2.1 := by group
        · calc
            x.2.2.1 * x.2.2.2 = x.2.2.1 * (x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1) := by conv_lhs => rw [h4]
            _ = x.2.2.2 * x.2.2.1 := by group
      · intro x hx y hy heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨h3, h1, h4⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have h2 : x.2.1 = y.2.1 := by rw [hx.1, hy.1, h1, h3]
        rcases x with ⟨a, b, c, d⟩
        rcases y with ⟨a', b', c', d'⟩
        simp only at h1 h2 h3 h4
        subst h1 h2 h3 h4; rfl
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨hc1, hc4⟩
        refine ⟨(t.2.1, t.1, t.1, t.2.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc t.1 = t.2.1⁻¹ * (t.2.1 * t.1) := by group
            _ = t.2.1⁻¹ * (t.1 * t.2.1) := by rw [hc1]
            _ = t.2.1⁻¹ * t.1 * t.2.1 := by group
        · calc t.1 = t.2.2⁻¹ * (t.2.2 * t.1) := by group
            _ = t.2.2⁻¹ * (t.1 * t.2.2) := by rw [hc4]
            _ = t.2.2⁻¹ * t.1 * t.2.2 := by group
        · calc t.2.1 = t.1⁻¹ * (t.1 * t.2.1) := by group
            _ = t.1⁻¹ * (t.2.1 * t.1) := by rw [hc1]
            _ = t.1⁻¹ * t.2.1 * t.1 := by group
        · calc t.2.2 = t.1⁻¹ * (t.1 * t.2.2) := by group
            _ = t.1⁻¹ * (t.2.2 * t.1) := by rw [hc4]
            _ = t.1⁻¹ * t.2.2 * t.1 := by group
    rw [hbij]
    have hsum : ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5)).filter
        (fun t => t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1)).card =
        ∑ t : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5,
          if t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1 then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Fintype.sum_prod_type]
    have hfac : ∀ x₁ : DihedralGroup 5,
        (∑ x₄ : DihedralGroup 5, if x₃ * x₁ = x₁ * x₃ ∧ x₃ * x₄ = x₄ * x₃ then 1 else 0) =
        (if x₃ * x₁ = x₁ * x₃ then 1 else 0) *
          (Finset.univ.filter fun x₄ : DihedralGroup 5 => x₃ * x₄ = x₄ * x₃).card := by
      intro x₁
      by_cases h1 : x₃ * x₁ = x₁ * x₃
      · simp [h1, Finset.sum_boole]
      · simp [h1]
    simp_rw [hfac, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
  have hval :
      (∑ x₃ : DihedralGroup 5,
        (Finset.univ.filter fun x₁ : DihedralGroup 5 => x₃ * x₁ = x₁ * x₃).card *
        (Finset.univ.filter fun x₄ : DihedralGroup 5 => x₃ * x₄ = x₄ * x₃).card) = 220 := by
    decide
  rw [hcard, hval] at hmain
  omega

end OMA.P_arxiv_2509_03544

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) :=
  OMA.P_arxiv_2509_03544.disproof
