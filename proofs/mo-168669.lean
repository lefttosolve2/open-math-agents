import OMAStatements.S_mo_168669
import Mathlib

/-!
# Proof for MathOverflow 168669: The two branches of a signature `(1, 1)` quadric

Proves `OMA.S_mo_168669.main`: the hyperbola `x² - y² = 1` in `ℝ × ℝ` splits into the
disjoint union of its positive-`x` branch `pos` and negative-`x` branch `neg`, each
homeomorphic to `ℝ` via `y ↦ (±√(1 + y²), y)` and therefore connected.
-/

open OMA.S_mo_168669 Set

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos_eq : pos = range (fun y : ℝ => (Real.sqrt (1 + y ^ 2), y)) := by
    ext ⟨x, y⟩
    simp only [pos, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨hxy, hx⟩
      refine ⟨y, Prod.ext ?_ rfl⟩
      have hsq : x ^ 2 = 1 + y ^ 2 := by linarith
      rw [← hsq, Real.sqrt_sq hx.le]
    · rintro ⟨y', h⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      have h1 : 0 ≤ 1 + y' ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · rw [Real.sq_sqrt h1]
        ring
      · exact Real.sqrt_pos.mpr (by positivity)
  have hneg_eq : neg = range (fun y : ℝ => (-Real.sqrt (1 + y ^ 2), y)) := by
    ext ⟨x, y⟩
    simp only [neg, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨hxy, hx⟩
      refine ⟨y, Prod.ext ?_ rfl⟩
      have hsq : (-x) ^ 2 = 1 + y ^ 2 := by linarith
      rw [← hsq, Real.sqrt_sq (by linarith)]
      ring
    · rintro ⟨y', h⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      have h1 : 0 ≤ 1 + y' ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · rw [neg_sq, Real.sq_sqrt h1]
        ring
      · linarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + y' ^ 2)]
  have hpos_conn : IsConnected pos := by
    rw [hpos_eq, ← image_univ]
    exact isConnected_univ.image _ (by fun_prop : Continuous (fun y : ℝ => (Real.sqrt (1 + y ^ 2), y))).continuousOn
  have hneg_conn : IsConnected neg := by
    rw [hneg_eq, ← image_univ]
    exact isConnected_univ.image _ (by fun_prop : Continuous (fun y : ℝ => (-Real.sqrt (1 + y ^ 2), y))).continuousOn
  have hdisj : Disjoint pos neg := by
    rw [Set.disjoint_iff]
    rintro p ⟨hp, hn⟩
    linarith [hp.2, hn.2]
  have hunion : pos ∪ neg = {p : ℝ × ℝ | p.1 ^ 2 - p.2 ^ 2 = 1} := by
    ext p
    simp only [pos, neg, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : p.1 ≠ 0 := by
        intro h0
        rw [h0] at h
        nlinarith [sq_nonneg p.2]
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
  exact ⟨hpos_conn, hneg_conn, hdisj, hunion⟩
