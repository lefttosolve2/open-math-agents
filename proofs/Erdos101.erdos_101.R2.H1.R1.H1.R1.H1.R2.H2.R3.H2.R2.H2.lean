import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2.R2
-- Credit: @joffewilliam
-- Collisions give one popular value, pigeonholing the second edge gives a pivot, and the rectangle
-- identity through the pivot splits the weight into a row part and a column part.

open Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2 := by
  intro κ η hκ hη
  refine ⟨η * κ, mul_pos hη hκ, ?_⟩
  intro X _ E w Q δ hQ hcoll
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hn
  · refine ⟨∅, Finset.empty_subset _, ?_, fun _ => 0, fun _ => 0,
      fun p hp => absurd hp (Finset.notMem_empty p)⟩
    rw [h0]
    simp
  have hnR : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast hn
  have hQpos : (0 : ℝ) < Q.card := lt_of_lt_of_le (mul_pos hκ (pow_pos hnR 4)) hQ
  have hQne : Q.Nonempty := Finset.card_pos.1 (by exact_mod_cast hQpos)
  have hsum : ((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card
      = ∑ a ∈ Q, (Q.filter (fun b => δ a = δ b)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  obtain ⟨r, hr, hmax⟩ := Q.exists_max_image (fun a => (Q.filter (fun b => δ a = δ b)).card) hQne
  obtain ⟨M, hM⟩ : ∃ M, M = Q.filter (fun b => δ r = δ b) := ⟨_, rfl⟩
  have hMbig : η * (Q.card : ℝ) ≤ (M.card : ℝ) := by
    have h : ((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card ≤ Q.card * M.card := by
      rw [hsum, hM]
      refine (Finset.sum_le_card_nsmul Q _ _ hmax).trans_eq ?_
      rw [smul_eq_mul]
    have h' : (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ)
        ≤ (Q.card : ℝ) * (M.card : ℝ) := by exact_mod_cast h
    refine le_of_mul_le_mul_left ?_ hQpos
    calc (Q.card : ℝ) * (η * (Q.card : ℝ)) = η * (Q.card : ℝ) ^ 2 := by ring
      _ ≤ (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) := hcoll
      _ ≤ (Q.card : ℝ) * (M.card : ℝ) := h'
  have hMQ : M ⊆ Q := by
    rw [hM]
    exact Finset.filter_subset _ _
  have hQE : ∀ q ∈ Q, q.1 ∈ E ∧ q.2 ∈ E := fun q hq =>
    Finset.mem_product.1 (Finset.mem_filter.1 hq).1
  have hMsum : M.card = ∑ p ∈ E, (M.filter (fun q => q.2 = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => (hQE q (hMQ hq)).2)
  have hEne : E.Nonempty := by
    obtain ⟨q, hq⟩ := hQne
    exact ⟨q.1, (hQE q hq).1⟩
  obtain ⟨p, _, hpmax⟩ := E.exists_max_image (fun p => (M.filter (fun q => q.2 = p)).card) hEne
  obtain ⟨F, hF⟩ : ∃ F, F = M.filter (fun q => q.2 = p) := ⟨_, rfl⟩
  have hFbig : η * κ * (Fintype.card X : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hE : E.card ≤ Fintype.card X * Fintype.card X := by
      have h := Finset.card_le_univ E
      rwa [Fintype.card_prod] at h
    have h : M.card ≤ (Fintype.card X * Fintype.card X) * F.card := by
      have h1 : M.card ≤ E.card * F.card := by
        rw [hMsum, hF]
        refine (Finset.sum_le_card_nsmul E _ _ hpmax).trans_eq ?_
        rw [smul_eq_mul]
      exact h1.trans (Nat.mul_le_mul_right _ hE)
    have h' : (M.card : ℝ) ≤ ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)) * (F.card : ℝ) := by
      exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ (pow_pos hnR 2)
    calc η * κ * (Fintype.card X : ℝ) ^ 2 * (Fintype.card X : ℝ) ^ 2
        = η * (κ * (Fintype.card X : ℝ) ^ 4) := by ring
      _ ≤ η * (Q.card : ℝ) := mul_le_mul_of_nonneg_left hQ hη.le
      _ ≤ (M.card : ℝ) := hMbig
      _ ≤ ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)) * (F.card : ℝ) := h'
      _ = (F.card : ℝ) * (Fintype.card X : ℝ) ^ 2 := by ring
  have hinj : Set.InjOn (fun q : (X × X) × (X × X) => q.1) (F : Set ((X × X) × (X × X))) := by
    intro a ha b hb h
    rw [hF] at ha hb
    exact Prod.ext h ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  refine ⟨F.image (fun q => q.1), ?_, ?_, fun x => δ r + w (x, p.2) - w p,
    fun y => - w (p.1, y), ?_⟩
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    rw [hF] at hq
    exact (hQE q (hMQ (Finset.mem_filter.1 hq).1)).1
  · rw [Finset.card_image_of_injOn hinj]
    exact hFbig
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    rw [hF] at hq
    obtain ⟨hqM, hqp⟩ := Finset.mem_filter.1 hq
    rw [hM] at hqM
    have hv : δ r = δ q := (Finset.mem_filter.1 hqM).2
    have e : δ q = w q.1 - w (q.1.1, p.2) + w p - w (p.1, q.1.2) := by
      show w q.1 - w (q.1.1, q.2.2) + w q.2 - w (q.2.1, q.1.2) = _
      rw [hqp]
    show w q.1 = δ r + w (q.1.1, p.2) - w p - -w (p.1, q.1.2)
    rw [hv, e]
    ring
