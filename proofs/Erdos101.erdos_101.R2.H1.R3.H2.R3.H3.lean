import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H3 := by
  classical
  open SimpleGraph.TripartiteFromTriangles in
  intro η₀ hη₀ S T₀ hS1 hED hTcard
  haveI := hED
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp hS1
  have huniv : (Finset.univ : Finset S).Nonempty := ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun y => (T₀.filter (fun e => e.2.1 = y)).card) huniv
  have hinc_nat : (∑ y : S, (T₀.filter (fun e => e.2.1 = y)).card) = T₀.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hle_nat : T₀.card ≤ S.card * (T₀.filter (fun e => e.2.1 = y₀)).card := by
    rw [← hinc_nat]
    calc (∑ y : S, (T₀.filter (fun e => e.2.1 = y)).card)
        ≤ ∑ _y : S, (T₀.filter (fun e => e.2.1 = y₀)).card :=
          Finset.sum_le_sum fun y hy => hmax y hy
      _ = S.card * (T₀.filter (fun e => e.2.1 = y₀)).card := by
          simp [Fintype.card_coe]
  have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS1
  have hdeg_lb : η₀ * (S.card : ℝ) ≤ ((T₀.filter (fun e => e.2.1 = y₀)).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hSr
    calc (S.card : ℝ) * (η₀ * (S.card : ℝ)) = η₀ * (S.card : ℝ) ^ 2 := by ring
      _ ≤ (T₀.card : ℝ) := hTcard
      _ ≤ (S.card : ℝ) * ((T₀.filter (fun e => e.2.1 = y₀)).card : ℝ) := by exact_mod_cast hle_nat
  let Fy := T₀.filter (fun e => e.2.1 = y₀)
  have hinj : (Fy : Set (S × S × S)).InjOn (fun e => e.1) := by
    rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 haeq
    simp only [Fy, Finset.mem_coe, Finset.mem_filter] at h1 h2
    dsimp at haeq
    subst a2
    have hb : b1 = b2 := h1.2.trans h2.2.symm
    subst b2
    rw [ExplicitDisjoint.inj₂ h1.1 h2.1]
  exact ⟨y₀, hdeg_lb, Finset.card_image_of_injOn hinj⟩
