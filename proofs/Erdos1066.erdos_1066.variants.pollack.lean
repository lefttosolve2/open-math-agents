import FormalConjectures.ErdosProblems.«1066»

section
open Finset Real
open scoped EuclideanGeometry Topology

private lemma sd (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two, dist_eq, dist_eq, sq_abs, sq_abs]

private lemma as {x1 y1 x2 y2 : ℝ} (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hdot : x1 * x2 + y1 * y2 ≤ 1 / 2) : π / 3 ≤ |arccos x1 - arccos x2| := by
  have hx1 : -1 ≤ x1 ∧ x1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : -1 ≤ x2 ∧ x2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hs1 : sin (arccos x1) = y1 := by rw [sin_arccos, show 1 - x1 ^ 2 = y1 ^ 2 by linarith, sqrt_sq hy1]
  have hs2 : sin (arccos x2) = y2 := by rw [sin_arccos, show 1 - x2 ^ 2 = y2 ^ 2 by linarith, sqrt_sq hy2]
  by_contra! hlt
  have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos] : π / 3 ≤ π) hlt
  rw [cos_abs, cos_sub, cos_arccos hx1.1 hx1.2, cos_arccos hx2.1 hx2.2, hs1, hs2, cos_pi_div_three] at this
  linarith

private lemma fn (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (1 ≤ dist · ·))
    (v : ℝ²) (hmin : ∀ p ∈ X, v 1 < p 1 ∨ (v 1 = p 1 ∧ v 0 ≤ p 0)) : #{p ∈ X | dist p v = 1} ≤ 3 := by
  classical
  by_contra! hc
  obtain ⟨S, hSs, hSc⟩ := exists_subset_card_eq (show 4 ≤ _ from hc)
  let a (p : ℝ²) := arccos (p 0 - v 0)
  have hd p (hp : p ∈ S) : (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 = 1 ∧ 0 ≤ p 1 - v 1 ∧ a p < π := by
    obtain ⟨hpX, hp1⟩ := mem_filter.1 (hSs hp)
    have h1 : (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 = 1 := by rw [← sd, hp1]; norm_num
    rcases hmin p hpX with h | ⟨h0, h2⟩
    · exact ⟨h1, by linarith, arccos_lt_pi.2 (by nlinarith)⟩
    · refine ⟨h1, by linarith, arccos_lt_pi.2 ?_⟩; rw [show p 1 - v 1 = 0 by linarith] at h1; nlinarith
  have hb p (hp : p ∈ S) : ⌊a p / (π / 3)⌋₊ ∈ range 3 := by
    have := (hd p hp).2.2
    rw [mem_range, Nat.floor_lt (div_nonneg (arccos_nonneg _) (by positivity)), div_lt_iff₀ (by positivity)]
    push_cast; linarith [pi_pos]
  obtain ⟨p, hp, q, hq, hpq, hfl⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by rw [hSc, card_range]; norm_num) hb
  have h1 := hd p hp; have h2 := hd q hq
  have hdpq := hX (mem_coe.2 (mem_filter.1 (hSs hp)).1) (mem_coe.2 (mem_filter.1 (hSs hq)).1) hpq
  have hsq : 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [← sd]; nlinarith [dist_nonneg (x := p) (y := q)]
  have hsp := as h1.1 h2.1 h1.2.1 h2.2.1 (by nlinarith)
  have hfa : 0 ≤ a p / (π / 3) := div_nonneg (arccos_nonneg _) (by positivity)
  have hfb : 0 ≤ a q / (π / 3) := div_nonneg (arccos_nonneg _) (by positivity)
  have hfl1 := Nat.floor_le hfa; have hfl2 := Nat.lt_floor_add_one (a p / (π / 3)); rw [hfl] at hfl1 hfl2
  have hdiff : |a p / (π / 3) - a q / (π / 3)| < 1 := abs_lt.2 ⟨by linarith [Nat.floor_le hfb, Nat.lt_floor_add_one (a q / (π / 3))], by linarith [Nat.floor_le hfb, Nat.lt_floor_add_one (a q / (π / 3))]⟩
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < π / 3), div_lt_one (by positivity)] at hdiff
  linarith

private lemma gr : ∀ (n : ℕ) (X : Finset ℝ²), #X = n → (X : Set ℝ²).Pairwise (1 ≤ dist · ·) →
    ∃ I ⊆ X, (∀ p ∈ I, ∀ q ∈ I, dist p q ≠ 1) ∧ #X ≤ 4 * #I := fun n => by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hXn hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.refl _, by simp, by simp⟩
    obtain ⟨v, hvX, hmin⟩ := exists_min_image X (fun p : ℝ² => toLex (p 1, p 0)) hne
    have hN := fn X hX v fun p hp => Prod.Lex.toLex_le_toLex.1 (hmin p hp)
    set N := {p ∈ X | dist p v = 1}; set X' := (X.erase v) \ N
    have hX'sub : X' ⊆ X := sdiff_subset.trans (erase_subset _ _)
    have h1 := card_erase_of_mem hvX
    have h2 : #(X.erase v) - #N ≤ #X' := le_card_sdiff N (X.erase v)
    have h3 : #X' ≤ #(X.erase v) := card_le_card sdiff_subset
    have hpos := card_pos.2 hne
    obtain ⟨I', hI's, hI'i, hI'c⟩ := ih #X' (by omega) X' rfl (hX.mono (by exact_mod_cast hX'sub))
    have hvI' : v ∉ I' := fun h => (mem_erase.1 (mem_sdiff.1 (hI's h)).1).1 rfl
    have hfar q (hq : q ∈ I') (hd : dist q v = 1) : False := (mem_sdiff.1 (hI's hq)).2 (mem_filter.2 ⟨hX'sub (hI's hq), hd⟩)
    refine ⟨insert v I', insert_subset hvX (hI's.trans hX'sub), fun p hp q hq => ?_, by rw [card_insert_of_notMem hvI']; omega⟩
    rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
    · rw [dist_self]; norm_num
    · rw [dist_comm]; exact hfar q hq'
    · exact hfar p hp'
    · exact hI'i p hp' q hq'

theorem OMA.solution : type_of% @Erdos1066.erdos_1066.variants.pollack := fun n => by
  classical
  have hle : (n + 3) / 4 ≤ Erdos1066.g n := le_csSup (by
    let f (i : ℕ) : ℝ² := !₂[(i : ℝ), 0]
    have hinj : Function.Injective f := fun i j h => by simpa [f] using congrArg (· 0) h
    refine ⟨_, fun m hm => hm ((range n).image f) (by simp [card_image_of_injective _ hinj]) fun p hp q hq hpq => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp; obtain ⟨j, -, rfl⟩ := mem_image.1 hq
    have hij : i ≠ j := fun h => hpq (h ▸ rfl)
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases hij.lt_or_gt with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (by simpa [f, dist_eq] using PiLp.dist_apply_le (f i) (f j) 0)) fun X hn hX => by
      obtain ⟨I, hIs, hIi, hIc⟩ := gr #X X rfl hX
      let s : Finset (X : Set ℝ²) := I.subtype (· ∈ (X : Set ℝ²))
      have hs : (SimpleGraph.UnitDistancePlaneGraph (X : Set ℝ²)).IsIndepSet (s : Set (X : Set ℝ²)) :=
        fun a ha b hb _ hadj => hIi _ (by simpa [s] using ha) _ (by simpa [s] using hb) hadj
      have hsc : #s = #I := by rw [card_subtype]; congr 1; exact filter_true_of_mem fun p hp => mem_coe.2 (hIs hp)
      have := hs.card_le_indepNum; omega
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show n ≤ Erdos1066.g n * 4 by omega)

end
