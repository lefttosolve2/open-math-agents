import OMAStatements.S_arxiv_2610_25780
import Mathlib

/-!
The sum of the particles and the sum of their squared norms have zero derivative within
[0, T]: the pair interactions are antisymmetric (A is even and linear), so their double sum
vanishes, and in the energy double sum, pairing (i, j) with (j, i) gives inner products of
z i - z j with A (z i - z j) v, which vanish by symmetry of A x and A x x = 0.
A function with zero derivative within [0, T] is constant there.
-/

open scoped InnerProductSpace in
open Set OMA.S_arxiv_2610_25780 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T _ A _ _ heven hsymm hrad s _ _ z ode
  have key : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ → G),
      (∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) → ∀ t ∈ Icc 0 T, f t = f 0 := by
    intro G _ _ f hf
    exact constant_of_has_deriv_right_zero (fun x hx => (hf x hx).continuousWithinAt)
      fun x hx => (hf x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
  have anti : ∀ (w : Fin N → Velocity d) (σ : Velocity d → Velocity d) (i j : Fin N),
      A (w j - w i) (σ (w j) - σ (w i)) = -A (w i - w j) (σ (w i) - σ (w j)) := by
    intro w σ i j
    rw [← neg_sub (w i) (w j), heven, ← neg_sub (σ (w i)) (σ (w j)), map_neg]
  have hS : ∀ (w : Fin N → Velocity d) (σ : Velocity d → Velocity d),
      ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) = 0 := by
    intro w σ
    have hswap : ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) =
        ∑ i, ∑ j, A (w j - w i) (σ (w j) - σ (w i)) := Finset.sum_comm
    have h2 : ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) +
        ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) = 0 := by
      calc ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) +
            ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j))
          = ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) +
            ∑ i, ∑ j, A (w j - w i) (σ (w j) - σ (w i)) := by rw [← hswap]
        _ = ∑ i, ∑ j, A (w i - w j) (σ (w i) - σ (w j)) +
            ∑ i, ∑ j, -A (w i - w j) (σ (w i) - σ (w j)) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti w σ i j
        _ = 0 := by simp only [Finset.sum_neg_distrib, add_neg_cancel]
    rw [← two_smul ℝ] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hW : ∀ (w : Fin N → Velocity d) (σ : Velocity d → Velocity d),
      ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ = 0 := by
    intro w σ
    have hswap : ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ =
        ∑ i, ∑ j, ⟪w j, A (w j - w i) (σ (w j) - σ (w i))⟫_ℝ := Finset.sum_comm
    have hneg : ∑ i, ∑ j, ⟪w j, A (w j - w i) (σ (w j) - σ (w i))⟫_ℝ =
        ∑ i, ∑ j, -⟪w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [anti w σ i j, inner_neg_right]
    have hsum : ∑ i, ∑ j, ⟪w i, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ +
        ∑ i, ∑ j, -⟪w j, A (w i - w j) (σ (w i) - σ (w j))⟫_ℝ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ => by
          rw [← sub_eq_add_neg, ← inner_sub_left, hsymm, hrad, inner_zero_left]
    linarith
  have hP : ∀ t ∈ Icc 0 T, ∑ i, z t i = ∑ i, z 0 i :=
    key (fun u => ∑ i, z u i) fun t ht =>
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => ode t ht i).congr_deriv (by
        calc ∑ i, force A (s t) (z t) i
            = (-(N : ℝ)⁻¹) • ∑ i, ∑ j, A (z t i - z t j) (s t (z t i) - s t (z t j)) := by
              simp only [force, Finset.smul_sum]
          _ = 0 := by rw [hS, smul_zero])
  have hQ : ∀ t ∈ Icc 0 T, ∑ i, ‖z t i‖ ^ 2 = ∑ i, ‖z 0 i‖ ^ 2 :=
    key (fun u => ∑ i, ‖z u i‖ ^ 2) fun t ht =>
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (ode t ht i).norm_sq).congr_deriv
        (by
          calc ∑ i, 2 * ⟪z t i, force A (s t) (z t) i⟫_ℝ
              = 2 * (-(N : ℝ)⁻¹ *
                  ∑ i, ∑ j, ⟪z t i, A (z t i - z t j) (s t (z t i) - s t (z t j))⟫_ℝ) := by
                simp only [force, inner_smul_right, inner_sum, Finset.mul_sum]
            _ = 0 := by rw [hW, mul_zero, mul_zero])
  intro t ht
  rw [hP t ht, hQ t ht]
  exact ⟨rfl, rfl⟩
