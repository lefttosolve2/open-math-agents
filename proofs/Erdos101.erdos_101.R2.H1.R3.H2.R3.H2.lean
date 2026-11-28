import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H2 := by
  classical
  open SimpleGraph.TripartiteFromTriangles in
  intro η₀ hη₀ S T₀ hED hTcard
  haveI := hED
  have hcap : ∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card := by
    intro x
    let Fx := T₀.filter (fun e => e.1 = x)
    have hinj : (Fx : Set (S × S × S)).InjOn (fun e => e.2.1) := by
      rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 hbeq
      simp only [Fx, Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp at hbeq
      subst b2
      have ha : a1 = a2 := h1.2.trans h2.2.symm
      subst a2
      rw [ExplicitDisjoint.inj₂ h1.1 h2.1]
    calc Fx.card = (Fx.image (fun e => e.2.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset S).card := Finset.card_le_univ _
      _ = S.card := Fintype.card_coe S
  refine ⟨hcap, ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · simp only [hS0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hinc_nat : (∑ x : S, (T₀.filter (fun e => e.1 = x)).card) = T₀.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hinc : (∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ)) = (T₀.card : ℝ) := by
    exact_mod_cast hinc_nat
  let deg : S → ℝ := fun x => ((T₀.filter (fun e => e.1 = x)).card : ℝ)
  have hcs : (∑ x : S, deg x) ^ 2 ≤ ((Finset.univ : Finset S).card : ℝ) * ∑ x : S, deg x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ, Fintype.card_coe S] at hcs
  apply le_of_mul_le_mul_right _ hSr
  calc η₀ ^ 2 * (S.card : ℝ) ^ 3 * (S.card : ℝ)
      = (η₀ * (S.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (T₀.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTcard 2
    _ = (∑ x : S, deg x) ^ 2 := by rw [← hinc]
    _ ≤ (S.card : ℝ) * ∑ x : S, deg x ^ 2 := hcs
    _ = (∑ x : S, deg x ^ 2) * (S.card : ℝ) := mul_comm _ _
