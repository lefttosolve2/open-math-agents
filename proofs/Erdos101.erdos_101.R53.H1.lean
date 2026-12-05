import OMAReductions.R_Erdos101_erdos_101_R53
import Mathlib

/-!
# Steiner's orthologic triangles theorem

The oriented sides of a triangle sum to zero. The first two perpendicularity equations
determine an intersection, and the cyclic sum of the three right-hand sides determines
whether that intersection lies on the third perpendicular.
-/

open EuclideanGeometry
open scoped InnerProductSpace

private noncomputable def planeDot (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

private lemma inner_eq_planeDot (u v : ℝ²) : ⟪u, v⟫_ℝ = planeDot u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, planeDot]

private lemma mem_iff_planeDot_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {O n : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hO : O ∈ L) (hn : n ≠ 0)
    (hperp : ∀ U ∈ L, planeDot (U - O) n = 0) (P : ℝ²) :
    P ∈ L ↔ planeDot P n = planeDot O n := by
  simp only [← inner_eq_planeDot] at hperp ⊢
  rw [← sub_eq_zero, ← inner_sub_left]
  refine ⟨hperp P, ?_⟩
  intro hP
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have ha := left_mem_affineSpan_pair ℝ a b
  have hb := right_mem_affineSpan_pair ℝ a b
  have hdir : ⟪n, b - a⟫_ℝ = 0 := by
    rw [real_inner_comm, ← sub_sub_sub_cancel_right b a O, inner_sub_left,
      hperp _ hb, hperp _ ha, sub_self]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn
      (sub_ne_zero.mpr hab.symm) ((real_inner_comm (P - O) n).trans hP) hdir)
  have hmem := (line[ℝ, a, b]).smul_vsub_vadd_mem t hb ha hO
  change t • (b - a) + O ∈ line[ℝ, a, b] at hmem
  simpa only [ht, sub_add_cancel] using hmem

private lemma exists_planeDot_eq {u v : ℝ²} (h : u 0 * v 1 - u 1 * v 0 ≠ 0) (r s : ℝ) :
    ∃ P : ℝ², planeDot P u = r ∧ planeDot P v = s := by
  let d := u 0 * v 1 - u 1 * v 0
  have hd : d ≠ 0 := h
  refine ⟨!₂[(r * v 1 - u 1 * s) / d, (u 0 * s - r * v 0) / d], ?_, ?_⟩
  all_goals
    simp only [planeDot, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hd]
    dsimp only [d]
    ring

private noncomputable def cyclicDot (A B C X Y Z : ℝ²) : ℝ :=
  planeDot X (C - B) + planeDot Y (A - C) + planeDot Z (B - A)

private lemma concurrent_iff_cyclicDot_eq_zero {S : Finset ℝ²}
    {L₁ L₂ L₃ : AffineSubspace ℝ ℝ²} (A B C X Y Z : ℝ²)
    (hABC : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0)
    (hL₁ : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hL₂ : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hL₃ : L₃ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hX : X ∈ L₁) (hperp₁ : ∀ U ∈ L₁, planeDot (U - X) (C - B) = 0)
    (hY : Y ∈ L₂) (hperp₂ : ∀ U ∈ L₂, planeDot (U - Y) (A - C) = 0)
    (hZ : Z ∈ L₃) (hperp₃ : ∀ U ∈ L₃, planeDot (U - Z) (B - A) = 0) :
    (∃ P : ℝ², P ∈ L₁ ∧ P ∈ L₂ ∧ P ∈ L₃) ↔ cyclicDot A B C X Y Z = 0 := by
  let u := C - B
  let v := A - C
  let w := B - A
  have huv : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    have hdet : u 0 * v 1 - u 1 * v 0 =
        (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by
      simp only [u, v, PiLp.sub_apply]
      ring
    rwa [hdet]
  have hu : u ≠ 0 := by
    intro he
    exact huv (by simp [he])
  have hv : v ≠ 0 := by
    intro he
    exact huv (by simp [he])
  have hw : w ≠ 0 := by
    intro he
    have hBA : B = A := sub_eq_zero.mp he
    exact hABC (by simp [hBA])
  have hsum (P : ℝ²) : planeDot P u + planeDot P v + planeDot P w = 0 := by
    simp only [← inner_eq_planeDot, u, v, w, inner_sub_right]
    abel
  change _ ↔ planeDot X u + planeDot Y v + planeDot Z w = 0
  simp only [mem_iff_planeDot_eq hL₁ hX hu hperp₁, mem_iff_planeDot_eq hL₂ hY hv hperp₂,
    mem_iff_planeDot_eq hL₃ hZ hw hperp₃]
  constructor
  · rintro ⟨P, hP₁, hP₂, hP₃⟩
    rw [← hP₁, ← hP₂, ← hP₃]
    exact hsum P
  · intro h
    obtain ⟨P, hP₁, hP₂⟩ := exists_planeDot_eq huv (planeDot X u) (planeDot Y v)
    have hP := hsum P
    rw [hP₁, hP₂] at hP
    exact ⟨P, hP₁, hP₂, add_left_cancel (hP.trans h.symm)⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R53.H1 := by
  intro S B hB A B₀ C X Y Z hABC hXYZ
    L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃
    hX hperpL₁ hY hperpL₂ hZ hperpL₃ hA hperpM₁ hB₀ hperpM₂ hC hperpM₃
  have hforward := concurrent_iff_cyclicDot_eq_zero A B₀ C X Y Z hABC
    (hB L₁ hL₁) (hB L₂ hL₂) (hB L₃ hL₃) hX hperpL₁ hY hperpL₂ hZ hperpL₃
  have hreverse := concurrent_iff_cyclicDot_eq_zero X Y Z A B₀ C hXYZ
    (hB M₁ hM₁) (hB M₂ hM₂) (hB M₃ hM₃) hA hperpM₁ hB₀ hperpM₂ hC hperpM₃
  constructor
  · rw [hforward]
    simp only [cyclicDot, planeDot, PiLp.sub_apply]
    constructor
    · intro h
      linear_combination 2 * h
    · intro h
      linear_combination (1 / 2 : ℝ) * h
  · rw [hforward, hreverse]
    have hswap : cyclicDot X Y Z A B₀ C = -cyclicDot A B₀ C X Y Z := by
      simp only [cyclicDot, planeDot, PiLp.sub_apply]
      ring
    rw [hswap, neg_eq_zero]
