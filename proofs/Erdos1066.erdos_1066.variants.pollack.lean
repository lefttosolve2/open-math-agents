import FormalConjectures.ErdosProblems.«1066»

-- Problem: Erdős Problem 1066 — pollack
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- No four colour theorem needed: the lowest point of a penny configuration has at most
-- three neighbours, so greedily removing it gives an independent set of size n/4.

/-! Original formalization by @luciusacarr. This shortening uses a lexicographic
minimum, an injective floor bucketing of neighbour angles and strong induction on finsets. -/

open scoped EuclideanGeometry

namespace OMA

open Real

theorem sq_dist (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Two unit vectors in the closed upper half plane with inner product at most 1/2 have
arccos-angles at least π/3 apart. -/
theorem angle_sep (x1 y1 x2 y2 : ℝ) (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hdot : x1 * x2 + y1 * y2 ≤ 1 / 2) :
    π / 3 ≤ |arccos x1 - arccos x2| := by
  have hcos : cos (arccos x1 - arccos x2) = x1 * x2 + y1 * y2 := by
    rw [cos_sub, cos_arccos (by nlinarith) (by nlinarith), cos_arccos (by nlinarith) (by nlinarith),
      sin_arccos, sin_arccos, show 1 - x1 ^ 2 = y1 ^ 2 by linarith,
      show 1 - x2 ^ 2 = y2 ^ 2 by linarith, sqrt_sq hy1, sqrt_sq hy2]
  by_contra! hlt
  linarith [cos_abs (arccos x1 - arccos x2), cos_pi_div_three,
    cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hlt]

/-- The lowest point has at most three neighbours: their angles fall in distinct thirds
of `[0, π)`. -/
theorem few_nbrs (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y))
    (v : ℝ²) (hmin : ∀ p ∈ X, toLex (v 1, v 0) ≤ toLex (p 1, p 0)) :
    (X.filter (fun p => dist p v = 1)).card ≤ 3 := by
  have hdata : ∀ p ∈ (X.filter (fun p => dist p v = 1) : Set ℝ²), p ∈ (X : Set ℝ²) ∧
      (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 = 1 ∧ 0 ≤ p 1 - v 1 ∧ -1 < p 0 - v 0 := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    have hd : (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 = 1 := by rw [← sq_dist, hp.2, one_pow]
    refine ⟨Finset.mem_coe.2 hp.1, hd, ?_⟩
    rcases Prod.Lex.toLex_le_toLex.1 (hmin p hp.1) with h | ⟨h, h'⟩ <;> constructor <;> nlinarith
  refine (Finset.card_le_card_of_injOn (fun p : ℝ² => ⌊arccos (p 0 - v 0) / (π / 3)⌋)
    (t := Finset.Ico 0 3) (fun p hp => ?_) fun p hp q hq hfl => ?_).trans (by simp)
  · simp only [Finset.coe_Ico, Set.mem_Ico, Int.floor_nonneg, Int.floor_lt, Int.cast_ofNat]
    refine ⟨div_nonneg (arccos_nonneg _) (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith [arccos_lt_pi.2 (hdata p hp).2.2.2]
  · by_contra hpq
    obtain ⟨hpX, hp1, hp2, -⟩ := hdata p hp
    obtain ⟨hqX, hq1, hq2, -⟩ := hdata q hq
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < π / 3),
      div_lt_one (by positivity)] at h1
    linarith [angle_sep _ _ _ _ hp1 hq1 hp2 hq2 (by nlinarith [sq_dist p q, hX hpX hqX hpq])]

/-- Greedy independent set: take the lowest point, drop it and its neighbours, recurse. -/
theorem greedy (X : Finset ℝ²) : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y) →
    ∃ I ⊆ X, (∀ p ∈ I, ∀ q ∈ I, dist p q ≠ 1) ∧ X.card ≤ 4 * I.card := by
  classical
  induction X using Finset.strongInduction with
  | _ X ih =>
    intro hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨v, hvX, hmin⟩ := X.exists_min_image (fun p : ℝ² => toLex (p 1, p 0)) hne
    have hN := few_nbrs X hX v hmin
    obtain ⟨I, hI, hind, hc⟩ := ih (X \ insert v (X.filter (dist · v = 1)))
      ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).2 ⟨v, hvX, by simp⟩)
      (hX.mono (Finset.coe_subset.2 Finset.sdiff_subset))
    have hfar : ∀ q ∈ I, q ≠ v ∧ dist q v ≠ 1 := fun q h => by
      have := hI h
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter, not_or] at this
      exact ⟨this.2.1, fun e => this.2.2 ⟨this.1, e⟩⟩
    refine ⟨insert v I, Finset.insert_subset hvX (hI.trans Finset.sdiff_subset), ?_, ?_⟩
    · simp only [Finset.mem_insert]
      rintro p (rfl | hp) q (rfl | hq)
      · simp
      · rw [dist_comm]; exact (hfar q hq).2
      · exact (hfar p hp).2
      · exact hind p hp q hq
    · have := Finset.card_le_card_sdiff_add_card (s := X) (t := insert v (X.filter (dist · v = 1)))
      have := Finset.card_insert_le v (X.filter (dist · v = 1))
      rw [Finset.card_insert_of_notMem fun h => (hfar v h).1 rfl]
      omega

end OMA

theorem OMA.solution : type_of% @Erdos1066.erdos_1066.variants.pollack := by
  classical
  intro n
  have hle : (n + 3) / 4 ≤ Erdos1066.g n := by
    unfold Erdos1066.g
    apply le_csSup
    · let f (i : ℕ) : ℝ² := !₂[(i : ℝ), 0]
      have h {i j : ℕ} (hij : i ≠ j) : 1 ≤ dist (f i) (f j) :=
        (Nat.pairwise_one_le_dist hij).trans (by simpa [f] using PiLp.dist_apply_le (f i) (f j) 0)
      have hinj : Function.Injective f := fun i j e => by simpa [f] using congrArg (· 0) e
      refine ⟨_, fun m hm => hm ((Finset.range n).image f)
        (by simp [Finset.card_image_of_injective _ hinj]) ?_⟩
      rw [Finset.coe_image]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hpq
      exact h (ne_of_apply_ne f hpq)
    · intro X hn hX
      obtain ⟨I, hIsub, hIind, hIcard⟩ := OMA.greedy X hX
      have hs : (SimpleGraph.UnitDistancePlaneGraph (X : Set ℝ²)).IsIndepSet
          (I.subtype (· ∈ (X : Set ℝ²)) : Set _) :=
        fun a ha b hb _ => hIind _ (by simpa using ha) _ (by simpa using hb)
      have := hs.card_le_indepNum
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun p hp => Finset.mem_coe.2 (hIsub hp)]
        at this
      omega
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show n ≤ Erdos1066.g n * 4 by omega)
