import OMAStatements.S_mo_357760
import Mathlib

open Bornology

namespace OMA.S_mo_357760

theorem seminorm_bdd {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (q : Seminorm ℝ X) (hq : Continuous q) (s : Set X) (hs : IsVonNBounded ℝ s) :
    ∃ C : ℝ, ∀ x ∈ s, q x ≤ C := by
  have hV : {x | q x < 1} ∈ nhds (0 : X) := by
    apply (isOpen_lt hq continuous_const).mem_nhds
    simp
  obtain ⟨r, hr, h⟩ := (hs hV).exists_pos
  refine ⟨r, fun x hx => ?_⟩
  have := h r (by simp [abs_of_pos hr]) hx
  obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp this
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
  have : q v < 1 := hv
  nlinarith

theorem part1 : ∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] (U : Set E) (f : E → F),
      HasSeminormControl U f → MapsBounded U f := by
  intro E F _ _ _ _ _ _ _ _ _ U f hc s hsU hs
  have hW := with_gaugeSeminormFamily (𝕜 := ℝ) (E := F)
  rw [hW.isVonNBounded_iff_seminorm_bounded]
  intro i
  obtain ⟨q, ω, hq, hω, hω0, hb⟩ := hc _ (hW.continuous_seminorm i)
  obtain ⟨C, hC⟩ := seminorm_bdd q hq s hs
  refine ⟨ω C + 1, by linarith [hω0 C], ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hb x (hsU hx)
  have := hω (hC x hx)
  linarith

theorem part2 : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (U : Set E) (f : E → F),
      MapsBounded U f → HasSeminormControl U f := by
  intro E F _ _ _ _ _ U f hm p hp
  let A : ℝ → Set ℝ := fun r => insert 0 ((fun x => p (f x)) '' (U ∩ Metric.closedBall 0 r))
  have hbdd : ∀ r, BddAbove (A r) := by
    intro r
    have hB := hm (U ∩ Metric.closedBall 0 r) Set.inter_subset_left
      ((NormedSpace.isVonNBounded_closedBall ℝ E r).subset Set.inter_subset_right)
    obtain ⟨C, hC⟩ := seminorm_bdd p hp _ hB
    refine ⟨max C 0, ?_⟩
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact le_max_right _ _
    · exact (hC _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine ⟨normSeminorm ℝ E, fun r => sSup (A r), continuous_norm, ?_, ?_, ?_⟩
  · intro r r' hrr'
    apply csSup_le_csSup (hbdd r') ⟨0, Set.mem_insert _ _⟩
    apply Set.insert_subset_insert
    apply Set.image_mono
    exact Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hrr')
  · intro r
    exact le_csSup (hbdd r) (Set.mem_insert _ _)
  · intro x hx
    apply le_csSup (hbdd _)
    apply Set.mem_insert_of_mem
    exact ⟨x, ⟨hx, by simp⟩, rfl⟩

noncomputable def ff (x : ℕ → ℝ) : ℝ := |x (⌊|x 0|⌋₊ + 1)|

theorem part3_bdd : MapsBounded Set.univ ff := by
  intro s _ hs
  have hco : ∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ s, |x k| ≤ C := by
    intro k
    have := hs.image (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) k)
    rw [NormedSpace.isVonNBounded_iff'] at this
    obtain ⟨C, hC⟩ := this
    exact ⟨C, fun x hx => by simpa using hC _ ⟨x, hx, rfl⟩⟩
  choose C hC using hco
  set K := ⌊C 0⌋₊ + 1
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨∑ j ∈ Finset.range (K + 1), |C j|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hj : ⌊|x 0|⌋₊ + 1 ∈ Finset.range (K + 1) := by
    rw [Finset.mem_range]
    have := Nat.floor_le_floor (hC 0 x hx)
    omega
  unfold ff
  rw [Real.norm_eq_abs, abs_abs]
  calc |x (⌊|x 0|⌋₊ + 1)| ≤ |C (⌊|x 0|⌋₊ + 1)| := (hC _ x hx).trans (le_abs_self _)
    _ ≤ _ := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) hj

theorem part3_not : ¬ HasSeminormControl Set.univ ff := by
  intro hc
  obtain ⟨q, ω, hq, hω, hω0, hb⟩ := hc (normSeminorm ℝ ℝ) continuous_norm
  have hV : {x | q x < 1} ∈ nhds (0 : ℕ → ℝ) := by
    apply (isOpen_lt hq continuous_const).mem_nhds
    simp
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hsub⟩ := hV
  obtain ⟨N, hN⟩ := hI.bddAbove
  have hzero : ∀ n, N < n → q (Pi.single n 1) = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < q (Pi.single n 1) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
    have hmem : ((q (Pi.single n 1))⁻¹ * 2) • (Pi.single n (1 : ℝ) : ℕ → ℝ) ∈ I.pi t := by
      intro i hi
      have hin : i ≠ n := by have := hN hi; omega
      simpa [hin] using mem_of_mem_nhds (ht i)
    have := hsub hmem
    simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs] at this
    rw [abs_of_pos (by positivity), mul_assoc, mul_comm 2, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne'] at this
    linarith
  set M := ω ((N : ℝ) * q (Pi.single 0 1)) + 1
  let x : ℕ → ℝ := Pi.single 0 (N : ℝ) + Pi.single (N + 1) M
  have hx0 : x 0 = N := by simp [x, Pi.single_apply]
  have hxN : x (N + 1) = M := by simp [x, Pi.single_apply]
  have hfx : ff x = |M| := by
    unfold ff; rw [hx0, Nat.abs_cast, Nat.floor_natCast, hxN]
  have hqx : q x ≤ N * q (Pi.single 0 1) := by
    have e1 : (Pi.single 0 (N : ℝ) : ℕ → ℝ) = (N : ℝ) • Pi.single 0 1 := by
      rw [← Pi.single_smul]; simp
    have e2 : (Pi.single (N + 1) M : ℕ → ℝ) = M • Pi.single (N + 1) 1 := by
      rw [← Pi.single_smul]; simp
    calc q x ≤ q (Pi.single 0 (N : ℝ)) + q (Pi.single (N + 1) M) := map_add_le_add q _ _
      _ = N * q (Pi.single 0 1) := by
        rw [e1, e2, map_smul_eq_mul, map_smul_eq_mul, hzero (N + 1) (by omega)]
        simp
  have h1 := hb x (Set.mem_univ _)
  have h2 := hω hqx
  rw [coe_normSeminorm, hfx, Real.norm_eq_abs, abs_abs] at h1
  have : M ≤ |M| := le_abs_self M
  linarith


end OMA.S_mo_357760

open OMA.S_mo_357760

theorem OMA.solution : type_of% @OMA.S_mo_357760.main :=
  ⟨part1, part2, ff, part3_bdd, part3_not⟩
