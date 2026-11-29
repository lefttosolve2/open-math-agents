import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H2.R1
-- Credit: @joffewilliam
-- Each line through q holds one, two or three points of W. Few lines force the lines with one point to
-- be outnumbered by those with three, so one of the other two classes holds three sevenths of W.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1.H1 := by
  intro S W hWS q hqS hqW hline hfew
  obtain ⟨P, hP⟩ : ∃ P, P = W.image (fun p => line[ℝ, q, p]) := ⟨_, rfl⟩
  obtain ⟨fib, hfib⟩ : ∃ fib : AffineSubspace ℝ ℝ² → Finset ℝ²,
      fib = fun L => W.filter (fun b => b ∈ L) := ⟨_, rfl⟩
  have hne : ∀ p ∈ W, q ≠ p := fun p hp h => hqW (h ▸ hp)
  have hmemP : ∀ p ∈ W, line[ℝ, q, p] ∈ P := fun p hp => by
    rw [hP]
    exact Finset.mem_image.2 ⟨p, hp, rfl⟩
  have hsame : ∀ L ∈ P, W.filter (fun p => line[ℝ, q, p] = L) = fib L := by
    intro L hL
    rw [hP] at hL
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hL
    rw [hfib]
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      rw [← h]
      exact right_mem_affineSpan_pair _ _ _
    · rintro ⟨hp, h⟩
      exact ⟨hp, affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) h
        (hne p hp)⟩
  have hbound : ∀ L ∈ P, (fib L).card ∈ ({1, 2, 3} : Finset ℕ) := by
    intro L hL
    have hL' := hL
    rw [hP] at hL'
    obtain ⟨p0, hp0, e⟩ := Finset.mem_image.1 hL'
    have h4 := hline p0 hp0
    rw [e] at h4
    dsimp only [linesWithPointsFor] at h4
    have eq : ((L : Set ℝ²) ∩ (S : Set ℝ²))
        = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    have four : (S.filter fun p => p ∈ L).card = 4 := by
      have h2 := h4.2
      rwa [eq, Set.ncard_coe_finset] at h2
    have hqL : q ∈ L := by
      rw [← e]
      exact left_mem_affineSpan_pair _ _ _
    have hsub : fib L ⊆ (S.filter fun p => p ∈ L).erase q := by
      intro x hx
      rw [hfib] at hx
      obtain ⟨hxW, hxL⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_erase.2 ⟨(hne x hxW).symm, Finset.mem_filter.2 ⟨hWS hxW, hxL⟩⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hqS, hqL⟩), four] at h3
    have h1 : 0 < (fib L).card := by
      refine Finset.card_pos.2 ⟨p0, ?_⟩
      rw [hfib]
      refine Finset.mem_filter.2 ⟨hp0, ?_⟩
      rw [← e]
      exact right_mem_affineSpan_pair _ _ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Finset (AffineSubspace ℝ ℝ²),
      G = fun j => P.filter (fun L => (fib L).card = j) := ⟨_, rfl⟩
  have hGsum : ∀ j, ∑ L ∈ G j, (fib L).card = (G j).card * j := by
    intro j
    rw [Finset.sum_congr rfl (g := fun _ => j) (fun L hL => by
      rw [hG] at hL
      exact (Finset.mem_filter.1 hL).2), Finset.sum_const, smul_eq_mul]
  have split : ∀ F : AffineSubspace ℝ ℝ² → ℕ,
      ∑ L ∈ P, F L = ∑ L ∈ G 1, F L + ∑ L ∈ G 2, F L + ∑ L ∈ G 3, F L := by
    intro F
    have h := Finset.sum_fiberwise_of_maps_to (g := fun L => (fib L).card) hbound F
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    rw [← h, hG]
    ring
  have hW : W.card = ∑ L ∈ P, (fib L).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := P) (f := fun p => line[ℝ, q, p])
      (fun p hp => hmemP p hp)]
    exact Finset.sum_congr rfl fun L hL => by rw [hsame L hL]
  have hPc : P.card = (G 1).card + (G 2).card + (G 3).card := by
    have h := split (fun _ => 1)
    simpa using h
  have hWc : W.card = (G 1).card * 1 + (G 2).card * 2 + (G 3).card * 3 := by
    rw [hW, split, hGsum, hGsum, hGsum]
  have hclass : ∀ j, (W.filter (fun p => (W.filter (fun b => b ∈ line[ℝ, q, p])).card = j)).card
      = (G j).card * j := by
    intro j
    have hmaps : ∀ p ∈ W.filter (fun p => (W.filter (fun b => b ∈ line[ℝ, q, p])).card = j),
        line[ℝ, q, p] ∈ G j := by
      intro p hp
      obtain ⟨hpW, hc⟩ := Finset.mem_filter.1 hp
      rw [hG]
      refine Finset.mem_filter.2 ⟨hmemP p hpW, ?_⟩
      rw [hfib]
      exact hc
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← hGsum]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [hG] at hL
    obtain ⟨hLP, hLc⟩ := Finset.mem_filter.1 hL
    rw [← hsame L hLP]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, h⟩
      exact ⟨hp, h⟩
    · rintro ⟨hp, h⟩
      refine ⟨⟨hp, ?_⟩, h⟩
      rw [h]
      rw [hfib] at hLc
      exact hLc
  have hfew' : 2 * P.card < W.card := by
    rw [hP]
    exact hfew
  by_cases h2 : 3 * W.card ≤ 7 * ((G 2).card * 2)
  · refine ⟨2, by simp, ?_⟩
    rw [hclass]
    exact h2
  · refine ⟨3, by simp, ?_⟩
    rw [hclass]
    omega
