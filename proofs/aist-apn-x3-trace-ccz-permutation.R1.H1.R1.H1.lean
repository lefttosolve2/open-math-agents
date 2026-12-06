import OMAReductions.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1

/-!
# Proof of `aist-apn-x3-trace-ccz-permutation.R1.H1.R1.H1`

Proves that any CCZ-equivalence `A '' graph n f = graph n g` with `g` bijective induces an
invertible `𝔽₂`-linear map `(L₁, L₂)` such that both `x ↦ L₁ (x, f x)` and `x ↦ L₂ (x, f x)`
are bijective.
-/

open OMA.S_aist_apn_x3_trace_ccz_permutation

theorem OMA.solution : OMA.R_aist_apn_x3_trace_ccz_permutation_R1_H1_R1.H1 := by
  intro n f g ⟨A, hA⟩ hg
  let L₁ : (GaloisField 2 n × GaloisField 2 n) →ₗ[ZMod 2] GaloisField 2 n :=
    (LinearMap.fst (ZMod 2) (GaloisField 2 n) (GaloisField 2 n)).comp A.linear.toLinearMap
  let L₂ : (GaloisField 2 n × GaloisField 2 n) →ₗ[ZMod 2] GaloisField 2 n :=
    (LinearMap.snd (ZMod 2) (GaloisField 2 n) (GaloisField 2 n)).comp A.linear.toLinearMap
  let c := A (0, 0)
  have hA_eq : ∀ p, A p = (L₁ p + c.1, L₂ p + c.2) := by
    intro p
    have h0 : A p = A.linear p + A (0, 0) := by
      have h := A.map_vadd (0, 0) p
      simp only [vadd_eq_add] at h
      rwa [show p + (0, 0) = p from Prod.ext (add_zero _) (add_zero _)] at h
    ext <;> simp [L₁, L₂, c, h0]
  have hmem : ∀ x, A (x, f x) ∈ graph n g := by
    intro x
    rw [← hA]
    exact ⟨(x, f x), rfl, rfl⟩
  have hgraph : ∀ x, L₂ (x, f x) + c.2 = g (L₁ (x, f x) + c.1) := by
    intro x
    have hx := hmem x
    simp only [graph, Set.mem_ofPred_eq, hA_eq] at hx
    exact hx
  have hL_bij : Function.Bijective (fun p => (L₁ p, L₂ p)) := by
    have heq : (fun p => (L₁ p, L₂ p)) = fun p => A.linear p := by
      funext p
      ext <;> rfl
    rw [heq]
    exact A.linear.bijective
  have h1_bij : Function.Bijective (fun x => L₁ (x, f x)) := by
    constructor
    · intro x₁ x₂ hx
      dsimp only at hx
      have h2 : L₂ (x₁, f x₁) + c.2 = L₂ (x₂, f x₂) + c.2 := by
        rw [hgraph x₁, hgraph x₂, hx]
      have hA_eq_pts : A (x₁, f x₁) = A (x₂, f x₂) := by
        rw [hA_eq, hA_eq, hx, h2]
      have hp := A.injective hA_eq_pts
      exact congrArg Prod.fst hp
    · intro u
      have hu : (u + c.1, g (u + c.1)) ∈ graph n g := rfl
      rw [← hA] at hu
      rcases hu with ⟨⟨x, y⟩, hxy, hAxy⟩
      simp only [graph, Set.mem_ofPred_eq] at hxy
      subst hxy
      have h1 : (A (x, f x)).1 = u + c.1 := congrArg Prod.fst hAxy
      rw [hA_eq] at h1
      dsimp at h1
      exact ⟨x, add_right_cancel h1⟩
  have h2_bij : Function.Bijective (fun x => L₂ (x, f x)) := by
    have heq : (fun x => L₂ (x, f x)) = fun x => g (L₁ (x, f x) + c.1) - c.2 := by
      funext x
      exact eq_sub_of_add_eq (hgraph x)
    rw [heq]
    exact (Equiv.subRight c.2).bijective.comp (hg.comp ((Equiv.addRight c.1).bijective.comp h1_bij))
  exact ⟨L₁, L₂, hL_bij, h1_bij, h2_bij⟩
