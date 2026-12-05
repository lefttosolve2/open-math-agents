import OMAReductions.R_Erdos103_erdos_103_R2

/-!
Existence of separated diameter minimizers.
Adapted from the merged main file
proofs/Erdos103.erdos_103.variants.two_le.R1.H1.lean
at commit be697e68439862627da37904afac6a8ba17e16c9
of lefttosolve2/open-math-agents. Licensed under Apache-2.0.
-/

open EuclideanGeometry Filter Finset
open Erdos103
open scoped Classical ENNReal

namespace OMA.DiameterMinimizers

set_option maxHeartbeats 1000000 in
theorem exists_minimizer (n : ℕ) : ∃ A : Finset ℝ², IsMinimiser n A := by
  cases n with
  | zero =>
    refine ⟨∅,⟨?_,?_⟩⟩
    · simp [separatedSets, Metric.IsSeparated']
    · intro B _
      simpa using (Metric.diam_nonneg (s := (B : Set ℝ²)))
  | succ n =>
    let radius : ℝ := n+1
    let S : Set (Fin (n+1) → ℝ²) :=
      {f | ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)}
    let T := S ∩ Metric.closedBall 0 radius
    have contCoord (i : Fin (n+1)) : Continuous (fun f : Fin (n+1) → ℝ² => f i) :=
      continuous_apply i
    have hRadius : 0 ≤ radius := by dsimp [radius]; positivity
    have hS : IsClosed S := by
      dsimp [S]
      simp_rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      apply isClosed_iInter
      intro _
      exact isClosed_le continuous_const ((contCoord i).dist (contCoord j))
    have hT : IsCompact T := (isCompact_closedBall _ _).inter_left hS
    let pairs : Finset (Fin (n+1) × Fin (n+1)) := univ
    have hPairs : pairs.Nonempty := ⟨(0,0),mem_univ _⟩
    let cost (f : Fin (n+1) → ℝ²) : ℝ := pairs.sup' hPairs fun ij => dist (f ij.1) (f ij.2)
    have cost_pair (f : Fin (n+1) → ℝ²) (i j : Fin (n+1)) :
        dist (f i) (f j) ≤ cost f :=
      Finset.le_sup' (f := fun ij : Fin (n+1) × Fin (n+1) => dist (f ij.1) (f ij.2))
        (show (i,j) ∈ pairs from mem_univ _)
    have hCont : Continuous cost := by
      apply Continuous.finset_sup'_apply hPairs
      intro ij _
      exact (contCoord ij.1).dist (contCoord ij.2)
    have cost_diam (f : Fin (n+1) → ℝ²) : cost f = Metric.diam (Set.range f) := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro ij _
        exact Metric.dist_le_diam_of_mem (Set.finite_range f).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩
      · apply Metric.diam_le_of_forall_dist_le ((dist_nonneg (x:=f 0) (y:=f 0)).trans (cost_pair f 0 0))
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact cost_pair f i j
    let f₀ (i : Fin (n+1)) : ℝ² := EuclideanSpace.single 0 (i.val : ℝ)
    have hFdist (i j : Fin (n+1)) : dist (f₀ i) (f₀ j) = |(i.val:ℝ)-(j.val:ℝ)| := by
      rw [show dist (f₀ i) (f₀ j) = dist (i.val:ℝ) (j.val:ℝ)
        from PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) 0 _ _, Real.dist_eq]
    have hFi (i : Fin (n+1)) : (i.val:ℝ) ≤ radius := by
      dsimp [radius]
      exact_mod_cast (show i.val ≤ n+1 by omega)
    have hUpper (i j : Fin (n+1)) : dist (f₀ i) (f₀ j) ≤ radius := by
      rw [hFdist]
      exact abs_le.mpr ⟨by linarith [hFi j, show (0:ℝ) ≤ (i.val:ℝ) by positivity],
        by linarith [hFi i, show (0:ℝ) ≤ (j.val:ℝ) by positivity]⟩
    have hf₀ : f₀ ∈ T := by
      constructor
      · intro i j hij
        rw [hFdist]
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hij' with hlt|hlt
        · have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hh : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
      · rw [Metric.mem_closedBall, dist_pi_le_iff hRadius]
        intro i
        have hZero : f₀ 0 = 0 := by simp [f₀]
        simpa only [hZero,Pi.zero_apply] using hUpper i 0
    obtain ⟨f,hf,hMin⟩ := hT.exists_isMinOn ⟨f₀,hf₀⟩ hCont.continuousOn
    have hcost₀ : cost f₀ ≤ radius := by
      apply Finset.sup'_le
      intro ij _
      exact hUpper ij.1 ij.2
    have hcost : cost f ≤ radius := (hMin hf₀).trans hcost₀
    have hInjective : Function.Injective f := by
      intro i j hEq
      by_contra h
      have hh := hf.1 i j h
      simp only [hEq,dist_self] at hh
      linarith
    let A : Finset ℝ² := univ.image f
    have hA : (A : Set ℝ²) = Set.range f := by
      ext x
      simp [A]
    refine ⟨A,⟨⟨?_,?_⟩,?_⟩⟩
    · simp [A,card_image_of_injective _ hInjective]
    · rw [hA]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
      have hh := hf.1 i j (fun h => hij (congrArg f h))
      change (1:ℝ≥0∞) ≤ edist (f i) (f j)
      rw [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg]
      exact hh
    · intro B hB
      change Metric.diam (A:Set ℝ²) ≤ Metric.diam (B:Set ℝ²)
      rw [hA,←cost_diam]
      by_cases hLarge : radius ≤ Metric.diam (B:Set ℝ²)
      · exact hcost.trans hLarge
      have hCard : B.card = n+1 := hB.1
      let e : Fin (n+1) ≃ B := (equivFinOfCardEq hCard).symm
      let g (i : Fin (n+1)) : ℝ² := (e i : ℝ²) - (e 0 : ℝ²)
      have hDist (i j : Fin (n+1)) :
          dist (g i) (g j) = dist (e i : ℝ²) (e j : ℝ²) := dist_sub_right ..
      have hBound (i j : Fin (n+1)) : dist (g i) (g j) ≤ Metric.diam (B : Set ℝ²) := by
        rw [hDist]
        exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (e i).property (e j).property
      have hg : g ∈ T := by
        constructor
        · intro i j hij
          rw [hDist]
          have hij' : (e i : ℝ²) ≠ (e j : ℝ²) := fun h => hij (e.injective (Subtype.ext h))
          have hh := hB.2 (e i).property (e j).property hij'
          change (1:ℝ≥0∞) ≤ edist (e i : ℝ²) (e j : ℝ²) at hh
          rwa [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hh
        · rw [Metric.mem_closedBall,dist_pi_le_iff hRadius]
          intro i
          have hZero : g 0 = 0 := sub_self _
          simpa only [hZero,Pi.zero_apply] using (hBound i 0).trans (le_of_not_ge hLarge)
      refine (hMin hg).trans ?_
      apply Finset.sup'_le
      intro ij _
      exact hBound ij.1 ij.2

end OMA.DiameterMinimizers


namespace OMA.Erdos103Grid

noncomputable def point (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(↑((i : ℕ) % (Nat.sqrt n + 1)) : ℝ),
    (↑((i : ℕ) / (Nat.sqrt n + 1)) : ℝ)]

private lemma coords_le (n : ℕ) (i : Fin n) :
    (i : ℕ) % (Nat.sqrt n + 1) ≤ Nat.sqrt n ∧
    (i : ℕ) / (Nat.sqrt n + 1) ≤ Nat.sqrt n := by
  constructor
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    exact i.isLt.trans (Nat.lt_succ_sqrt n)

private lemma coord_bounds (n : ℕ) (i : Fin n) (j : Fin 2) :
    0 ≤ point n i j ∧ point n i j ≤ (Nat.sqrt n : ℝ) := by
  have h := coords_le n i
  fin_cases j
  · change 0 ≤ (↑((i : ℕ) % (Nat.sqrt n + 1)) : ℝ) ∧
      (↑((i : ℕ) % (Nat.sqrt n + 1)) : ℝ) ≤ (Nat.sqrt n : ℝ)
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.1⟩
  · change 0 ≤ (↑((i : ℕ) / (Nat.sqrt n + 1)) : ℝ) ∧
      (↑((i : ℕ) / (Nat.sqrt n + 1)) : ℝ) ≤ (Nat.sqrt n : ℝ)
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.2⟩

private lemma nat_one_le_dist {a b : ℕ} (h : a ≠ b) :
    1 ≤ dist (a : ℝ) (b : ℝ) := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne h with hab | hba
  · have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hba' : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hba
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem separated (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    1 ≤ dist (point n i) (point n j) := by
  by_cases hm : (i : ℕ) % (Nat.sqrt n + 1) = (j : ℕ) % (Nat.sqrt n + 1)
  · have hd : (i : ℕ) / (Nat.sqrt n + 1) ≠ (j : ℕ) / (Nat.sqrt n + 1) := by
      intro hd
      apply hij
      apply Fin.ext
      have hi := Nat.mod_add_div (i : ℕ) (Nat.sqrt n + 1)
      have hj := Nat.mod_add_div (j : ℕ) (Nat.sqrt n + 1)
      rw [hm, hd] at hi
      exact hi.symm.trans hj
    exact (nat_one_le_dist hd).trans (PiLp.dist_apply_le (point n i) (point n j) 1)
  · exact (nat_one_le_dist hm).trans (PiLp.dist_apply_le (point n i) (point n j) 0)

private lemma sub_sq_le {a b s : ℝ}
    (ha : 0 ≤ a ∧ a ≤ s) (hb : 0 ≤ b ∧ b ≤ s) : (a-b)^2 ≤ s^2 := by
  have h₁ : 0 ≤ s - (a-b) := by linarith
  have h₂ : 0 ≤ s + (a-b) := by linarith
  nlinarith [mul_nonneg h₁ h₂]

theorem distance_le (n : ℕ) (i j : Fin n) :
    dist (point n i) (point n j) ≤ Real.sqrt (2 * (n : ℝ)) := by
  have h₀ := sub_sq_le (coord_bounds n i 0) (coord_bounds n j 0)
  have h₁ := sub_sq_le (coord_bounds n i 1) (coord_bounds n j 1)
  have hs : (Nat.sqrt n : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have he : dist (point n i) (point n j)^2 =
      (point n i 0 - point n j 0)^2 + (point n i 1 - point n j 1)^2 := by
    simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hr := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  have hr₀ := Real.sqrt_nonneg (2 * (n : ℝ))
  nlinarith [dist_nonneg (x := point n i) (y := point n j)]

end OMA.Erdos103Grid

namespace OMA.Erdos103Grid

private theorem grid_candidate (n : ℕ) :
    ∃ B : Finset ℝ², B ∈ Erdos103.separatedSets n ∧
      Metric.diam (B : Set ℝ²) ≤ Real.sqrt (2 * (n : ℝ)) := by
  classical
  let B : Finset ℝ² := Finset.univ.image (point n)
  have hi : Function.Injective (point n) := by
    intro i j hij
    by_contra hne
    have hh := separated n i j hne
    rw [hij, dist_self] at hh
    norm_num at hh
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · simp [B, Finset.card_image_of_injective _ hi]
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hh := separated n i j (fun hij => hxy (congrArg (point n) hij))
    change (1 : ℝ≥0∞) ≤ edist (point n i) (point n j)
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact hh
  · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact distance_le n i j

end OMA.Erdos103Grid

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H1 := by
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨A, hA⟩ := OMA.DiameterMinimizers.exists_minimizer n
  obtain ⟨B, hB, hBD⟩ := OMA.Erdos103Grid.grid_candidate n
  exact ⟨A, hA, (hA.2 hB).trans hBD⟩
