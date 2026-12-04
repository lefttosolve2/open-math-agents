import OMAStatements.S_arxiv_2009_10909
import Mathlib

namespace OMA.S_arxiv_2009_10909

open Module

section Helpers

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W]
  [Module ℂ U] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

private def IsMorph (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (f : End ℂ U) (g : End ℂ W) : Prop :=
  (∀ i x, g (a i x) = a i (f x)) ∧
  (∀ j y, f (b j y) = b j (g y)) ∧
  (∀ x, f (c x) = c (f x)) ∧
  (∀ y, g (d y) = d (g y))

private lemma isMorph_sub_smul {a : Fin 2 → U →ₗ[ℂ] W} {b : Fin 2 → W →ₗ[ℂ] U}
    {c : End ℂ U} {d : End ℂ W} {f : End ℂ U} {g : End ℂ W}
    (hm : IsMorph a b c d f g) (μ : ℂ) :
    IsMorph a b c d (f - μ • 1) (g - μ • 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    simp [hm.1 i x, map_sub, map_smul]
  · intro j y
    simp [hm.2.1 j y, map_sub, map_smul]
  · intro x
    simp [hm.2.2.1 x, map_sub, map_smul]
  · intro y
    simp [hm.2.2.2 y, map_sub, map_smul]

private lemma morph_zero_or_bijective {a : Fin 2 → U →ₗ[ℂ] W} {b : Fin 2 → W →ₗ[ℂ] U}
    {c : End ℂ U} {d : End ℂ W} {s t : ℝ} (hst : Stable a b c d s t)
    {f : End ℂ U} {g : End ℂ W} (hm : IsMorph a b c d f g) :
    (f = 0 ∧ g = 0) ∨ (Function.Bijective f ∧ Function.Bijective g) := by
  by_cases h0 : f = 0 ∧ g = 0
  · exact Or.inl h0
  by_cases hker : LinearMap.ker f = ⊥ ∧ LinearMap.ker g = ⊥
  · right
    have hfi : Function.Injective f := LinearMap.ker_eq_bot.mp hker.1
    have hgi : Function.Injective g := LinearMap.ker_eq_bot.mp hker.2
    exact ⟨⟨hfi, LinearMap.injective_iff_surjective.mp hfi⟩,
      ⟨hgi, LinearMap.injective_iff_surjective.mp hgi⟩⟩
  · exfalso
    have hker_ne_bot : LinearMap.ker f ≠ ⊥ ∨ LinearMap.ker g ≠ ⊥ := by
      by_contra h
      push Not at h
      exact hker h
    have hker_ne_top : LinearMap.ker f ≠ ⊤ ∨ LinearMap.ker g ≠ ⊤ := by
      by_contra h
      push Not at h
      exact h0 ⟨LinearMap.ker_eq_top.mp h.1, LinearMap.ker_eq_top.mp h.2⟩
    have hker_lt : s * finrank ℂ (LinearMap.ker f) + t * finrank ℂ (LinearMap.ker g) < 0 := by
      refine hst.2 (LinearMap.ker f) (LinearMap.ker g) ?_ ?_ ?_ ?_ hker_ne_bot hker_ne_top
      · intro i x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hm.1 i x, hx, map_zero]
      · intro j y hy
        rw [LinearMap.mem_ker] at hy ⊢
        rw [hm.2.1 j y, hy, map_zero]
      · intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hm.2.2.1 x, hx, map_zero]
      · intro y hy
        rw [LinearMap.mem_ker] at hy ⊢
        rw [hm.2.2.2 y, hy, map_zero]
    have hrange_ne_bot : LinearMap.range f ≠ ⊥ ∨ LinearMap.range g ≠ ⊥ := by
      by_contra h
      push Not at h
      exact h0 ⟨LinearMap.range_eq_bot.mp h.1, LinearMap.range_eq_bot.mp h.2⟩
    have hrange_ne_top : LinearMap.range f ≠ ⊤ ∨ LinearMap.range g ≠ ⊤ := by
      by_contra h
      push Not at h
      have hfs : Function.Surjective f := LinearMap.range_eq_top.mp h.1
      have hgs : Function.Surjective g := LinearMap.range_eq_top.mp h.2
      have hfi : Function.Injective f := LinearMap.injective_iff_surjective.mpr hfs
      have hgi : Function.Injective g := LinearMap.injective_iff_surjective.mpr hgs
      exact hker ⟨LinearMap.ker_eq_bot.mpr hfi, LinearMap.ker_eq_bot.mpr hgi⟩
    have hrange_lt : s * finrank ℂ (LinearMap.range f) + t * finrank ℂ (LinearMap.range g) < 0 := by
      refine hst.2 (LinearMap.range f) (LinearMap.range g) ?_ ?_ ?_ ?_ hrange_ne_bot hrange_ne_top
      · rintro i _ ⟨x, rfl⟩
        exact ⟨a i x, hm.1 i x⟩
      · rintro j _ ⟨y, rfl⟩
        exact ⟨b j y, hm.2.1 j y⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨c x, hm.2.2.1 x⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨d y, hm.2.2.2 y⟩
    have hrf : (finrank ℂ (LinearMap.range f) : ℝ) + (finrank ℂ (LinearMap.ker f) : ℝ) =
        (finrank ℂ U : ℝ) := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker f
    have hrg : (finrank ℂ (LinearMap.range g) : ℝ) + (finrank ℂ (LinearMap.ker g) : ℝ) =
        (finrank ℂ W : ℝ) := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker g
    have htot := hst.1
    have hsum0 :
        (s * finrank ℂ (LinearMap.range f) + t * finrank ℂ (LinearMap.range g)) +
        (s * finrank ℂ (LinearMap.ker f) + t * finrank ℂ (LinearMap.ker g)) = 0 := by
      linear_combination s * hrf + t * hrg + htot
    linarith

private lemma morph_eq_smul {a : Fin 2 → U →ₗ[ℂ] W} {b : Fin 2 → W →ₗ[ℂ] U}
    {c : End ℂ U} {d : End ℂ W} {s t : ℝ} (hst : Stable a b c d s t)
    (hU : 0 < finrank ℂ U) {f : End ℂ U} {g : End ℂ W} (hm : IsMorph a b c d f g) :
    ∃ μ : ℂ, f = μ • 1 ∧ g = μ • 1 := by
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
  rcases Module.End.exists_eigenvalue f with ⟨μ, hμ⟩
  have hker_ne : LinearMap.ker (f - μ • 1) ≠ ⊥ := by
    intro hbot
    have heig : f.eigenspace μ = ⊥ := by
      simpa [Module.End.eigenspace_def] using hbot
    exact hμ heig
  rcases morph_zero_or_bijective hst (isMorph_sub_smul hm μ) with ⟨hf0, hg0⟩ | ⟨hfb, _⟩
  · exact ⟨μ, sub_eq_zero.mp hf0, sub_eq_zero.mp hg0⟩
  · exact absurd (LinearMap.ker_eq_bot.mpr hfb.1) hker_ne

end Helpers

end OMA.S_arxiv_2009_10909

open Module OMA.S_arxiv_2009_10909 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hst
  by_cases hU0 : finrank ℂ U = 0
  · right; left
    have : Subsingleton U := Module.finrank_zero_iff.mp hU0
    ext i x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  by_cases hW0 : finrank ℂ W = 0
  · right; right
    have : Subsingleton W := Module.finrank_zero_iff.mp hW0
    ext j y
    rw [Subsingleton.elim y 0, map_zero]
    rfl
  by_cases ha0 : a = 0
  · exact Or.inr (Or.inl ha0)
  by_cases hb0 : b = 0
  · exact Or.inr (Or.inr hb0)
  left
  have hUpos : 0 < finrank ℂ U := Nat.pos_of_ne_zero hU0
  have hWpos : 0 < finrank ℂ W := Nat.pos_of_ne_zero hW0
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hUpos
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
  have hcd_morph : IsMorph a b c d c d :=
    ⟨fun i x => ca i x, fun j y => db j y, fun _ => rfl, fun _ => rfl⟩
  rcases morph_eq_smul hst hUpos hcd_morph with ⟨γ, hc_eq, hd_eq⟩
  have hcomp_morph : ∀ i j : Fin 2, IsMorph a b c d (b j ∘ₗ a i) (a i ∘ₗ b j) := by
    intro i j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k x; exact (aba k j i x).symm
    · intro l y; exact (bab l i j y).symm
    · intro x; simp [ca, db]
    · intro y; simp [ca, db]
  have hcomp_smul : ∀ i j : Fin 2, ∃ μ : ℂ, b j ∘ₗ a i = μ • 1 ∧ a i ∘ₗ b j = μ • 1 :=
    fun i j => morph_eq_smul hst hUpos (hcomp_morph i j)
  choose lam hlam_ba hlam_ab using hcomp_smul
  by_cases hnonzero : ∃ i j : Fin 2, lam i j ≠ 0
  · rcases hnonzero with ⟨i₀, j₀, hlam0⟩
    have hbi_inj : Function.Injective (b j₀) := by
      intro y₁ y₂ hy
      have h1 := congrArg (fun f => f y₁) (hlam_ab i₀ j₀)
      have h2 := congrArg (fun f => f y₂) (hlam_ab i₀ j₀)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] at h1 h2
      rw [hy] at h1
      exact smul_right_injective W hlam0 (h1.symm.trans h2)
    have hai_inj : Function.Injective (a i₀) := by
      intro x₁ x₂ hx
      have h1 := congrArg (fun f => f x₁) (hlam_ba i₀ j₀)
      have h2 := congrArg (fun f => f x₂) (hlam_ba i₀ j₀)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] at h1 h2
      rw [hx] at h1
      exact smul_right_injective U hlam0 (h1.symm.trans h2)
    have hdim_eq : finrank ℂ U = finrank ℂ W :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hai_inj)
        (LinearMap.finrank_le_finrank_of_injective hbi_inj)
    have hst_sum : s + t = 0 := by
      have h1 : (finrank ℂ U : ℝ) * (s + t) = 0 := by
        have htot := hst.1
        rw [hdim_eq] at htot ⊢
        linarith
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hU0)
    have ha_prop : ∀ k : Fin 2, ∀ x : U, a k x = (lam k j₀ / lam i₀ j₀) • a i₀ x := by
      intro k x
      apply hbi_inj
      have h1 := congrArg (fun f => f x) (hlam_ba k j₀)
      have h2 := congrArg (fun f => f x) (hlam_ba i₀ j₀)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] at h1 h2
      rw [map_smul, h1, h2, smul_smul, div_mul_cancel₀ _ hlam0]
    rcases exists_ne (0 : U) with ⟨u₀, hu₀⟩
    let P : Submodule ℂ U := Submodule.span ℂ {u₀}
    let Q : Submodule ℂ W := Submodule.span ℂ {a i₀ u₀}
    have hP_dim : finrank ℂ P = 1 := finrank_span_singleton (K := ℂ) hu₀
    have hau₀ : a i₀ u₀ ≠ 0 := fun h => hu₀ (hai_inj (h.trans (map_zero _).symm))
    have hQ_dim : finrank ℂ Q = 1 := finrank_span_singleton (K := ℂ) hau₀
    have hP_ne_bot : P ≠ ⊥ := by
      intro h
      have huP : u₀ ∈ P := Submodule.mem_span_singleton_self u₀
      rw [h, Submodule.mem_bot] at huP
      exact hu₀ huP
    have hPQ_top : P = ⊤ ∧ Q = ⊤ := by
      by_contra hnot
      have hne_top : P ≠ ⊤ ∨ Q ≠ ⊤ := by
        by_contra h
        push Not at h
        exact hnot h
      have hlt : s * finrank ℂ P + t * finrank ℂ Q < 0 := by
        refine hst.2 P Q ?_ ?_ ?_ ?_ (Or.inl hP_ne_bot) hne_top
        · intro k x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨z, rfl⟩
          rw [map_smul, ha_prop k u₀, smul_smul]
          exact Submodule.smul_mem Q _ (Submodule.mem_span_singleton_self _)
        · intro l y hy
          rcases Submodule.mem_span_singleton.mp hy with ⟨z, rfl⟩
          have hba := congrArg (fun f => f u₀) (hlam_ba i₀ l)
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply] at hba
          rw [map_smul, hba, smul_smul]
          exact Submodule.smul_mem P _ (Submodule.mem_span_singleton_self _)
        · intro x hx
          rw [hc_eq]
          simp only [LinearMap.smul_apply, Module.End.one_apply]
          exact Submodule.smul_mem P γ hx
        · intro y hy
          rw [hd_eq]
          simp only [LinearMap.smul_apply, Module.End.one_apply]
          exact Submodule.smul_mem Q γ hy
      rw [hP_dim, hQ_dim] at hlt
      simp only [Nat.cast_one, mul_one] at hlt
      linarith
    have hU1 : finrank ℂ U = 1 := by
      have := congrArg (fun S : Submodule ℂ U => finrank ℂ S) hPQ_top.1
      rw [hP_dim, finrank_top] at this
      exact this.symm
    have hW1 : finrank ℂ W = 1 := by
      have := congrArg (fun S : Submodule ℂ W => finrank ℂ S) hPQ_top.2
      rw [hQ_dim, finrank_top] at this
      exact this.symm
    exact ⟨hU1, hW1⟩
  · exfalso
    push Not at hnonzero
    have hba0 : ∀ i j x, b j (a i x) = 0 := by
      intro i j x
      have h1 := congrArg (fun f => f x) (hlam_ba i j)
      simpa [hnonzero i j] using h1
    have hab0 : ∀ i j y, a i (b j y) = 0 := by
      intro i j y
      have h1 := congrArg (fun f => f y) (hlam_ab i j)
      simpa [hnonzero i j] using h1
    let Q₁ : Submodule ℂ W := LinearMap.range (a 0) ⊔ LinearMap.range (a 1)
    have hQ₁_ne_bot : Q₁ ≠ ⊥ := by
      intro hbot
      apply ha0
      ext i x
      have hmem : a i x ∈ Q₁ := by
        fin_cases i
        · exact Submodule.mem_sup_left ⟨x, rfl⟩
        · exact Submodule.mem_sup_right ⟨x, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have hbotU_ne_top : (⊥ : Submodule ℂ U) ≠ ⊤ := bot_ne_top
    have ht_lt : s * finrank ℂ (⊥ : Submodule ℂ U) + t * finrank ℂ Q₁ < 0 := by
      refine hst.2 ⊥ Q₁ ?_ ?_ ?_ ?_ (Or.inr hQ₁_ne_bot) (Or.inl hbotU_ne_top)
      · intro i x hx
        rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
        exact Submodule.zero_mem _
      · intro j y hy
        rw [Submodule.mem_bot]
        rcases Submodule.mem_sup.mp hy with ⟨y₀, ⟨x₀, rfl⟩, y₁, ⟨x₁, rfl⟩, rfl⟩
        rw [map_add, hba0 0 j x₀, hba0 1 j x₁, add_zero]
      · intro x hx
        rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
        exact Submodule.zero_mem _
      · intro y hy
        rw [hd_eq]
        exact Submodule.smul_mem Q₁ γ hy
    have hQ₁_pos : 0 < finrank ℂ Q₁ :=
      Nat.pos_of_ne_zero fun h0 => hQ₁_ne_bot (Submodule.finrank_eq_zero.mp h0)
    have ht_neg : t < 0 := by
      simp only [finrank_bot, Nat.cast_zero, mul_zero, zero_add] at ht_lt
      have hpos : (0 : ℝ) < (finrank ℂ Q₁ : ℝ) := Nat.cast_pos.mpr hQ₁_pos
      nlinarith
    let P₁ : Submodule ℂ U := LinearMap.range (b 0) ⊔ LinearMap.range (b 1)
    have hP₁_ne_bot : P₁ ≠ ⊥ := by
      intro hbot
      apply hb0
      ext j y
      have hmem : b j y ∈ P₁ := by
        fin_cases j
        · exact Submodule.mem_sup_left ⟨y, rfl⟩
        · exact Submodule.mem_sup_right ⟨y, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have hbotW_ne_top : (⊥ : Submodule ℂ W) ≠ ⊤ := bot_ne_top
    have hs_lt : s * finrank ℂ P₁ + t * finrank ℂ (⊥ : Submodule ℂ W) < 0 := by
      refine hst.2 P₁ ⊥ ?_ ?_ ?_ ?_ (Or.inl hP₁_ne_bot) (Or.inr hbotW_ne_top)
      · intro i x hx
        rw [Submodule.mem_bot]
        rcases Submodule.mem_sup.mp hx with ⟨x₀, ⟨y₀, rfl⟩, x₁, ⟨y₁, rfl⟩, rfl⟩
        rw [map_add, hab0 i 0 y₀, hab0 i 1 y₁, add_zero]
      · intro j y hy
        rw [(Submodule.mem_bot ℂ).mp hy, map_zero]
        exact Submodule.zero_mem _
      · intro x hx
        rw [hc_eq]
        exact Submodule.smul_mem P₁ γ hx
      · intro y hy
        rw [(Submodule.mem_bot ℂ).mp hy, map_zero]
        exact Submodule.zero_mem _
    have hP₁_pos : 0 < finrank ℂ P₁ :=
      Nat.pos_of_ne_zero fun h0 => hP₁_ne_bot (Submodule.finrank_eq_zero.mp h0)
    have hs_neg : s < 0 := by
      simp only [finrank_bot, Nat.cast_zero, mul_zero, add_zero] at hs_lt
      have hpos : (0 : ℝ) < (finrank ℂ P₁ : ℝ) := Nat.cast_pos.mpr hP₁_pos
      nlinarith
    have hU_r : (0 : ℝ) < (finrank ℂ U : ℝ) := Nat.cast_pos.mpr hUpos
    have hW_r : (0 : ℝ) < (finrank ℂ W : ℝ) := Nat.cast_pos.mpr hWpos
    have htot := hst.1
    nlinarith
