import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1
import Mathlib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro η hη
  refine ⟨η ^ 3 / 16, by positivity, Nat.ceil (4 / η) + 1, ?_⟩
  intro X Y _ P W n hn hYn hP hW
  have hn_ge : 4 / η ≤ (n : ℝ) := by
    have h1 : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / η) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (4 / η) ≤ n by omega)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 4 / η := by positivity
    linarith
  have hηn : 2 ≤ (η / 2) * (n : ℝ) := by
    have h1 : 4 ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp hn_ge
    linarith
  have hW_off : ∀ a ∈ P, (η ^ 2 / 8) * (n : ℝ) ^ 2 ≤ ((W a).offDiag.card : ℝ) := by
    intro a ha
    have hwa := hW a ha
    have hwa1 : 1 ≤ (W a).card := by
      have : (1 : ℝ) ≤ ((W a).card : ℝ) := by linarith
      exact_mod_cast this
    have hoff : ((W a).offDiag.card : ℝ) = ((W a).card : ℝ) * (((W a).card : ℝ) - 1) := by
      rw [Finset.offDiag_card]
      have hsq : (W a).card ≤ (W a).card * (W a).card := Nat.le_mul_self _
      rw [Nat.cast_sub hsq, Nat.cast_mul]
      ring
    rw [hoff]
    nlinarith
  have hsum_eq : ∑ uv ∈ (Finset.univ : Finset Y).offDiag,
      (P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card =
      ∑ a ∈ P, (W a).offDiag.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsub : (W a).offDiag = (Finset.univ : Finset Y).offDiag.filter (fun uv => uv.1 ∈ W a ∧ uv.2 ∈ W a) := by
      ext ⟨u, v⟩
      simp [Finset.mem_offDiag]
      tauto
    rw [hsub, Finset.card_filter]
  have hsum_lower : (η ^ 3 / 8) * (n : ℝ) ^ 4 ≤
      ∑ uv ∈ (Finset.univ : Finset Y).offDiag, ((P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card : ℝ) := by
    have h1 : ((∑ uv ∈ (Finset.univ : Finset Y).offDiag,
        (P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card : ℕ) : ℝ) =
        ∑ a ∈ P, ((W a).offDiag.card : ℝ) := by
      rw [hsum_eq]; push_cast; rfl
    rw [← Nat.cast_sum, h1]
    have h2 : ∑ _a ∈ P, (η ^ 2 / 8) * (n : ℝ) ^ 2 ≤ ∑ a ∈ P, ((W a).offDiag.card : ℝ) :=
      Finset.sum_le_sum hW_off
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (η ^ 3 / 8) * (n : ℝ) ^ 4 ≤ (P.card : ℝ) * ((η ^ 2 / 8) * (n : ℝ) ^ 2) := by
      have : 0 ≤ (η ^ 2 / 8) * (n : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hne_off : (Finset.univ : Finset Y).offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_lower
    have : 0 < (η ^ 3 / 8) * (n : ℝ) ^ 4 := by positivity
    linarith
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Y).offDiag
    (fun uv => ((P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card : ℝ)) hne_off
  have hne : u ≠ v := (Finset.mem_offDiag.mp huv).2.2
  refine ⟨u, v, hne, ?_⟩
  have hoff_card_le : ((Finset.univ : Finset Y).offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (Finset.univ : Finset Y).offDiag.card ≤ Fintype.card Y * Fintype.card Y := by
      rw [Finset.offDiag_card, Finset.card_univ]
      exact Nat.sub_le _ _
    have h2 : (Fintype.card Y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hYn
    have h3 : ((Finset.univ : Finset Y).offDiag.card : ℝ) ≤ (Fintype.card Y : ℝ) * (Fintype.card Y : ℝ) := by
      exact_mod_cast h1
    nlinarith
  have hsum_upper : ∑ uv ∈ (Finset.univ : Finset Y).offDiag,
      ((P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card : ℝ) ≤
      (n : ℝ) ^ 2 * ((P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card : ℝ) := by
    calc ∑ uv ∈ (Finset.univ : Finset Y).offDiag, ((P.filter (fun a => uv.1 ∈ W a ∧ uv.2 ∈ W a)).card : ℝ)
        ≤ ∑ _uv ∈ (Finset.univ : Finset Y).offDiag, ((P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card : ℝ) :=
          Finset.sum_le_sum hmax
      _ = ((Finset.univ : Finset Y).offDiag.card : ℝ) * ((P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hoff_card_le (Nat.cast_nonneg _)
  have hcomb : (η ^ 3 / 16) * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      ((P.filter (fun a => u ∈ W a ∧ v ∈ W a)).card : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith [hsum_lower, hsum_upper]
  exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos hn_pos)
