import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-!
# Heavy outside anchor by double counting (`Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H1`)

`def H1` of the parent reduction: let `A`, `B'` be finite point sets and let `W` assign to every
`u ∈ A` a four-element subset `W u ⊆ B'`. If `B'.card ^ 2 ≤ C * n` and `12 * n ≤ c * A.card`,
then some anchor `a ∈ B'` occurs in a quadratic number of the sets `W u`:

`∃ a ∈ B', 2304 * n ≤ c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2`.

This is the "extract a heavy outside anchor" step of the parent's docstring: the shared-anchor
slice `S = {u ∈ A : a ∈ W u}` is what the rest of the parent reduction (its steps H2 and H3) continues
with, so the content is a genuine pigeonhole statement about the incidence structure `(A, B', W)`,
not a restatement of the parent step.

Proof. Double counting the incidences `(u, a)` with `u ∈ A`, `a ∈ W u ⊆ B'` gives
`∑ a ∈ B', #{u ∈ A : a ∈ W u} = ∑ u ∈ A, (W u).card = 4 * A.card ≥ 48 * n / c`.
Taking `M` to be the maximum of `a ↦ #{u ∈ A : a ∈ W u}` over `B'`, this yields
`48 * n / c ≤ B'.card * M`, hence after squaring and using `B'.card ^ 2 ≤ C * n`,
`2304 * n ^ 2 ≤ c ^ 2 * C * n * M ^ 2`; cancelling `n > 0` and choosing `a` attaining `M`
gives the claim.
-/

open Finset

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB hA
  -- `B'` is nonempty: otherwise every `W u` with `u ∈ A` would be empty, forcing `A = ∅`,
  -- which contradicts `12 * n ≤ c * A.card` and `0 < n`.
  have hB'ne : B'.Nonempty := by
    rcases Finset.eq_empty_or_nonempty B' with h | h
    · exfalso
      have hAe : A = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        rintro ⟨u, hu⟩
        have hsub : W u ⊆ (∅ : Finset ℝ²) := by rw [← h]; exact (hW u hu).1
        have hcard : (W u).card = 4 := (hW u hu).2
        rw [Finset.subset_empty] at hsub
        rw [hsub] at hcard
        simp at hcard
      rw [hAe] at hA
      simp at hA
      omega
    · exact h
  -- Incidence count: every `u ∈ A` contributes its four points of `B'`.
  have hsum : ∑ a ∈ B', (A.filter (fun u => a ∈ W u)).card = 4 * A.card := by
    calc
      ∑ a ∈ B', (A.filter (fun u => a ∈ W u)).card
          = ∑ u ∈ A, (B'.filter (fun a => a ∈ W u)).card :=
            Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (s := B') (t := A) (r := fun a u => a ∈ W u)
      _ = ∑ u ∈ A, 4 := by
            refine Finset.sum_congr rfl ?_
            intro u hu
            have hWu := hW u hu
            have heq : B'.filter (fun a => a ∈ W u) = W u := by
              ext a
              simp only [Finset.mem_filter]
              exact ⟨fun hv => hv.2, fun hv => ⟨hWu.1 hv, hv⟩⟩
            rw [heq, hWu.2]
      _ = 4 * A.card := by simp; omega
  obtain ⟨a₀, ha₀, hmax⟩ :=
    Finset.exists_max_image B' (fun a => (A.filter (fun u => a ∈ W u)).card) hB'ne
  set M : ℝ := ((A.filter (fun u => a₀ ∈ W u)).card : ℝ) with hM
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcA : 12 * (n : ℝ) ≤ (c : ℝ) * (A.card : ℝ) := by exact_mod_cast hA
  have hcpos : (0 : ℝ) < (c : ℝ) := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hcA
      simp at hcA
      linarith
    · exact_mod_cast h
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hB2 : ((B'.card : ℝ)) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hB
  have hsumR : (∑ a ∈ B', ((A.filter (fun u => a ∈ W u)).card : ℝ)) = 4 * (A.card : ℝ) := by
    have hcast := congrArg (fun k : ℕ => (k : ℝ)) hsum
    push_cast at hcast
    exact hcast
  have hsum_le : (∑ a ∈ B', ((A.filter (fun u => a ∈ W u)).card : ℝ)) ≤ (B'.card : ℝ) * M := by
    have h1 : ∀ a ∈ B', ((A.filter (fun u => a ∈ W u)).card : ℝ) ≤ M := by
      intro a ha
      have h2 : (A.filter (fun u => a ∈ W u)).card ≤ (A.filter (fun u => a₀ ∈ W u)).card :=
        hmax a ha
      have h3 : ((A.filter (fun u => a ∈ W u)).card : ℝ) ≤
          ((A.filter (fun u => a₀ ∈ W u)).card : ℝ) := by exact_mod_cast h2
      rw [hM]
      exact h3
    calc ∑ a ∈ B', ((A.filter (fun u => a ∈ W u)).card : ℝ)
        ≤ ∑ _a ∈ B', M := Finset.sum_le_sum h1
      _ = (B'.card : ℝ) * M := by simp
  have h4k : 4 * (A.card : ℝ) ≤ (B'.card : ℝ) * M := by
    rw [← hsumR]
    exact hsum_le
  -- Squash the two linear bounds into `48 * n ≤ c * B'.card * M`.
  have h48 : 48 * (n : ℝ) ≤ (c : ℝ) * (B'.card : ℝ) * M := by
    nlinarith [h4k, hcA, hcpos.le, (Nat.cast_nonneg A.card : (0 : ℝ) ≤ (A.card : ℝ))]
  have hsq1 : (48 * (n : ℝ)) ^ 2 ≤ ((c : ℝ) * (B'.card : ℝ) * M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h48 2
  have hkey : ((c : ℝ) * (B'.card : ℝ) * M) ^ 2 ≤
      (c : ℝ) ^ 2 * ((C : ℝ) * (n : ℝ)) * M ^ 2 := by
    calc ((c : ℝ) * (B'.card : ℝ) * M) ^ 2
        = (c : ℝ) ^ 2 * ((B'.card : ℝ)) ^ 2 * M ^ 2 := by ring
      _ ≤ (c : ℝ) ^ 2 * ((C : ℝ) * (n : ℝ)) * M ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hMnn 2)
            exact mul_le_mul_of_nonneg_left hB2 (pow_nonneg hcpos.le 2)
  have hfinal : 2304 * (n : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * ((C : ℝ) * (n : ℝ)) * M ^ 2 := by
    nlinarith [hsq1, hkey]
  have hgoalR : 2304 * (n : ℝ) ≤ (c : ℝ) ^ 2 * (C : ℝ) * M ^ 2 := by
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have h : 2304 * (n : ℝ) ^ 2 / (n : ℝ) ≤
        ((c : ℝ) ^ 2 * ((C : ℝ) * (n : ℝ)) * M ^ 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right hfinal hnR.le
    field_simp at h
    linarith [h]
  refine ⟨a₀, ha₀, ?_⟩
  rw [hM] at hgoalR
  exact_mod_cast hgoalR
