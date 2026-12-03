import OMAStatements.S_arxiv_2112_01268
import Mathlib

/-!
Averaging argument. With e x = |H|⁻¹ • ∑ g, ρ g x, e x is invariant and ω u (e x) = ω u x for u
invariant. Hence the invariants U meet their orthogonal W trivially, so ω restricted to U is
nondegenerate and U, W are complementary; W is then nondegenerate and invariant. An invariant
complement W' is orthogonal to U because e w lies in U ⊓ W' = ⊥, so W' ≤ W, and equality follows.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨e, he⟩ : ∃ e : V → V, ∀ x, e x = (Fintype.card H : ℂ)⁻¹ • ∑ g, ρ g x :=
    ⟨_, fun _ => rfl⟩
  have F1 : ∀ x, e x ∈ ρ.invariants := by
    intro x
    rw [ρ.mem_invariants]
    intro h
    calc ρ h (e x) = (Fintype.card H : ℂ)⁻¹ • ∑ g, ρ h (ρ g x) := by
          simp only [he, map_smul, map_sum]
      _ = (Fintype.card H : ℂ)⁻¹ • ∑ g, ρ (h * g) x := by
          simp only [map_mul, Module.End.mul_apply]
      _ = e x := by
          rw [he]
          congr 1
          exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)
  have K : ∀ u ∈ ρ.invariants, ∀ g x, ω u (ρ g x) = ω u x := by
    intro u hu g x
    rw [← hinv g u x, (ρ.mem_invariants u).1 hu g]
  have F2 : ∀ u ∈ ρ.invariants, ∀ x, ω u (e x) = ω u x := by
    intro u hu x
    rw [he, map_smul, map_sum, Finset.sum_congr rfl (fun g _ => K u hu g x), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have S1 : Disjoint ρ.invariants (ω.orthogonal ρ.invariants) := by
    rw [Submodule.disjoint_def]
    intro u hu hW
    apply hnd.1 u
    intro y
    rw [← F2 u hu y, ← halt.neg_eq, hW (e y) (F1 y), neg_zero]
  have S2 : (ω.restrict ρ.invariants).Nondegenerate :=
    ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl S1
  have S3 : IsCompl ρ.invariants (ω.orthogonal ρ.invariants) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate halt.isRefl S2
  have S4 : (ω.restrict (ω.orthogonal ρ.invariants)).Nondegenerate := by
    apply ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl
    rw [Submodule.disjoint_def]
    intro w hw hw'
    apply hnd.2 w
    intro x
    have hx : x ∈ ρ.invariants ⊔ ω.orthogonal ρ.invariants := by
      rw [S3.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, LinearMap.add_apply, hw y hy, hw' z hz, add_zero]
  have S5 : ∀ (g : H) (x : V), x ∈ ω.orthogonal ρ.invariants →
      ρ g x ∈ ω.orthogonal ρ.invariants := by
    intro g x hx u hu
    rw [K u hu g x]
    exact hx u hu
  have S6 : ∀ W' : Submodule ℂ V, IsCompl ρ.invariants W' →
      (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = ω.orthogonal ρ.invariants := by
    intro W' hW' hinvW'
    have hle : W' ≤ ω.orthogonal ρ.invariants := by
      intro w hw u hu
      have h3 : e w ∈ W' := by
        rw [he]
        exact W'.smul_mem _ (W'.sum_mem fun g _ => hinvW' g w hw)
      have h0 : e w = 0 := (Submodule.disjoint_def.1 hW'.disjoint) _ (F1 w) h3
      rw [← F2 u hu w, h0, map_zero]
    apply le_antisymm hle
    intro w hw
    have hx : w ∈ ρ.invariants ⊔ W' := by
      rw [hW'.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    have hyW : y ∈ ω.orthogonal ρ.invariants := by
      have := Submodule.sub_mem _ hw (hle hz)
      rwa [add_sub_cancel_right] at this
    rw [(Submodule.disjoint_def.1 S1) y hy hyW, zero_add]
    exact hz
  intro U W
  exact ⟨S2, S4, S3, S5, S6⟩
