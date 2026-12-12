import OMAStatements.S_flatness_constant_dimension_three

/-! A fixed inner polytope bounds the integer directions that can have small width.
Every remaining direction that is too wide on the body is already too wide on
some rational inner polytope. Combining these finitely many polytopes gives a
single hollow rational polytope that would violate the conjectured bound. -/

namespace OMA.R_flatness_constant_dimension_three_R1

open Set
open OMA.S_flatness_constant_dimension_three

private theorem continuous_pair (u : Fin 3 → ℤ) : Continuous (pair u) := by
  unfold pair
  fun_prop

private theorem pair_sub_le_width {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (u : Fin 3 → ℤ) {x y : Fin 3 → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    pair u x - pair u y ≤ width K u := by
  have himage := hK.image (continuous_pair u)
  exact sub_le_sub (le_csSup himage.bddAbove (mem_image_of_mem _ hx))
    (csInf_le himage.bddBelow (mem_image_of_mem _ hy))

private theorem exists_width_pair {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (u : Fin 3 → ℤ) :
    ∃ x ∈ K, ∃ y ∈ K, width K u = pair u x - pair u y := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKne (continuous_pair u).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (continuous_pair u).continuousOn
  have hsup : IsGreatest (pair u '' K) (pair u x) := by
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
  have hinf : IsLeast (pair u '' K) (pair u y) := by
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmin hz
  exact ⟨x, hx, y, hy, by rw [width, hsup.csSup_eq, hinf.csInf_eq]⟩

private theorem finite_small_directions {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (hKi : (interior K).Nonempty) (C : ℝ) :
    ∃ B : Finset (Fin 3 → ℤ), ∀ u, width K u ≤ C → u ∈ B := by
  obtain ⟨x, hx⟩ := hKi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hr' : 0 < r / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_int_gt (C / (r / 2))
  refine ⟨Finset.Icc (fun _ => -N) (fun _ => N), fun u hu => ?_⟩
  have hcoord (i : Fin 3) : |(u i : ℝ)| < (N : ℝ) := by
    let z : Fin 3 → ℝ := x + Pi.single i (r / 2)
    have hz : z ∈ K := by
      apply interior_subset
      apply hball
      change dist (x + Pi.single i (r / 2)) x < r
      rw [dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hr']
      linarith
    have hplus := (pair_sub_le_width hK u hz (interior_subset hx)).trans hu
    have hminus := (pair_sub_le_width hK u (interior_subset hx) hz).trans hu
    have hzpair : pair u z = pair u x + (u i : ℝ) * (r / 2) := by
      change (fun j => (u j : ℝ)) ⬝ᵥ (x + Pi.single i (r / 2)) =
        (fun j => (u j : ℝ)) ⬝ᵥ x + (u i : ℝ) * (r / 2)
      rw [dotProduct_add, dotProduct_single]
    rw [hzpair] at hplus hminus
    have habs : |(u i : ℝ)| * (r / 2) ≤ C := by
      rw [← abs_of_pos hr', ← abs_mul, abs_le]
      constructor <;> linarith
    exact ((le_div_iff₀ hr').2 habs).trans_lt hN
  refine Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (abs_lt.mp (hcoord i)).1.le
  · exact_mod_cast (abs_lt.mp (hcoord i)).2.le

/-- The sharp inequality for hollow convex hulls of finitely many rational points. -/
def H1 : Prop :=
  ∀ S : Finset (Fin 3 → ℚ),
    let P := convexHull ℝ ((fun q : Fin 3 → ℚ => fun i => (q i : ℝ)) '' (S : Set (Fin 3 → ℚ)))
    (interior P).Nonempty → (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior P) →
      ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ width P u ≤ 2 + Real.sqrt 2

/-- Full-dimensional rational inner polytopes approximate any compact convex body. -/
def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset (Fin 3 → ℚ),
      let P := convexHull ℝ ((fun q : Fin 3 → ℚ => fun i => (q i : ℝ)) '' (S : Set (Fin 3 → ℚ)))
      P ⊆ K ∧ (interior P).Nonempty ∧ ∀ x ∈ K, ∃ y ∈ P, dist x y < ε

theorem main : H1 → H2 → type_of% @OMA.S_flatness_constant_dimension_three.main := by
  classical
  intro h1 h2 K hK hconv hKi hhollow
  let C : ℝ := 2 + Real.sqrt 2
  let A : (Fin 3 → ℚ) → (Fin 3 → ℝ) := fun q i => q i
  let P (S : Finset (Fin 3 → ℚ)) := convexHull ℝ (A '' (S : Set (Fin 3 → ℚ)))
  have hcompact (S : Finset (Fin 3 → ℚ)) : IsCompact (P S) :=
    (S.finite_toSet.image A).isCompact_convexHull ℝ
  have hmono {S T : Finset (Fin 3 → ℚ)} (h : S ⊆ T) : P S ⊆ P T :=
    convexHull_mono (image_mono h)
  obtain ⟨S₀, hS₀, hS₀i, _⟩ := h2 K hK hconv hKi 1 (by norm_num)
  obtain ⟨B, hB⟩ := finite_small_directions (hcompact S₀) hS₀i C
  by_contra! hwide
  have hbad (u : Fin 3 → ℤ) : ∃ S : Finset (Fin 3 → ℚ), P S ⊆ K ∧
      (u ≠ 0 → ∃ a ∈ P S, ∃ b ∈ P S, C < pair u a - pair u b) := by
    by_cases hu : u = 0
    · exact ⟨S₀, hS₀, fun h => (h hu).elim⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_width_pair hK (hKi.mono interior_subset) u
    have hgap : C < pair u x - pair u y := hxy ▸ hwide u hu
    let η := (pair u x - pair u y - C) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δx, hδx, hnearx⟩ := Metric.continuousAt_iff.mp
      (continuous_pair u).continuousAt η hη
    obtain ⟨δy, hδy, hneary⟩ := Metric.continuousAt_iff.mp
      (continuous_pair u).continuousAt η hη
    obtain ⟨S, hS, _, hclose⟩ := h2 K hK hconv hKi (min δx δy) (lt_min hδx hδy)
    obtain ⟨a, ha, hax⟩ := hclose x hx
    obtain ⟨b, hb, hby⟩ := hclose y hy
    refine ⟨S, hS, fun _ => ⟨a, ha, b, hb, ?_⟩⟩
    have hxa := hnearx (dist_comm x a ▸ (hax.trans_le (min_le_left _ _)))
    have hyb := hneary (dist_comm y b ▸ (hby.trans_le (min_le_right _ _)))
    rw [Real.dist_eq] at hxa hyb
    have ha' := (abs_lt.mp hxa).1
    have hb' := (abs_lt.mp hyb).2
    dsimp [η] at ha' hb'
    linarith
  choose S hS hSwide using hbad
  let T := S₀ ∪ B.biUnion S
  have h₀T : P S₀ ⊆ P T := hmono Finset.subset_union_left
  have huT {u : Fin 3 → ℤ} (hu : u ∈ B) : P (S u) ⊆ P T :=
    hmono fun _ hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩)
  have hTK : P T ⊆ K := by
    apply convexHull_min _ hconv
    rintro _ ⟨q, hq, rfl⟩
    rcases Finset.mem_union.mp hq with hq₀ | hqB
    · exact hS₀ (subset_convexHull ℝ _ (mem_image_of_mem A hq₀))
    · obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp hqB
      exact hS u (subset_convexHull ℝ _ (mem_image_of_mem A hqu))
  obtain ⟨u, hu, hwidth⟩ := h1 T (hS₀i.mono (interior_mono h₀T))
    (fun z hz => hhollow z (interior_mono hTK hz))
  have hwidth₀ : width (P S₀) u ≤ C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_width_pair (hcompact S₀)
      (hS₀i.mono interior_subset) u
    rw [hxy]
    exact (pair_sub_le_width (hcompact T) u (h₀T hx) (h₀T hy)).trans hwidth
  have huB := hB u hwidth₀
  obtain ⟨a, ha, b, hb, hab⟩ := hSwide u hu
  exact hab.not_ge ((pair_sub_le_width (hcompact T) u (huT huB ha) (huT huB hb)).trans hwidth)

end OMA.R_flatness_constant_dimension_three_R1
