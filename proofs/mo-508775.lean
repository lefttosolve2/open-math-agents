import OMAStatements.S_mo_508775

-- Problem: Characterization of spacelike simplices in $1+n$-dimensional Minkowski
-- Upstream: formal-conjectures statements/mo-508775.lean:0 (declaration OMA.S_mo_508775.main)
-- Credit: @kenja-b (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_508775.Proof
open OMA.S_mo_508775 Matrix

theorem minkowski_eq {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    minkowski u v = u ⬝ᵥ (diagonal (Fin.cons (-1) (fun _ => 1) : Fin (d+1) → ℝ) *ᵥ v) := by
  simp [minkowski, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]

theorem gram_eq {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) :
    edgeGram x = (Matrix.of fun k i => (x i.succ - x 0) k)ᵀ *
      diagonal (Fin.cons (-1) (fun _ => 1) : Fin (d+1) → ℝ) * (Matrix.of fun k i => (x i.succ - x 0) k) := by
  ext i j
  rw [Matrix.mul_assoc, mul_apply]
  simp only [edgeGram, minkowski_eq, of_apply, diagonal_mul, dotProduct, mulVec_diagonal,
    transpose_apply]

theorem quad_eq {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) (c : Fin m → ℝ) :
    minkowski ((Matrix.of fun k i => (x i.succ - x 0) k) *ᵥ c) ((Matrix.of fun k i => (x i.succ - x 0) k) *ᵥ c)
      = star c ⬝ᵥ (edgeGram x *ᵥ c) := by
  rw [gram_eq, minkowski_eq, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c,
    vecMul_transpose]

theorem E_apply {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) (c : Fin m → ℝ) :
    (Matrix.of fun k i => (x i.succ - x 0) k) *ᵥ c = ∑ i, c i • (x i.succ - x 0) := by
  ext k
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem herm {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) : (edgeGram x).IsHermitian := by
  ext i j
  simp [edgeGram, minkowski, mul_comm]

theorem hull_sub {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) :
    convexHull ℝ (Set.range x) ⊆
      {u | ∃ c : Fin m → ℝ, u - x 0 = (Matrix.of fun (k : Fin (d + 1)) (i : Fin m) => (x i.succ - x 0) k) *ᵥ c} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨k, rfl⟩
    refine Fin.cases ⟨0, by simp⟩ (fun j => ⟨Pi.single j 1, ?_⟩) k
    rw [E_apply]
    simp [Pi.single_apply]
  · rintro u ⟨c1, h1⟩ v ⟨c2, h2⟩ a b ha hb hab
    refine ⟨a • c1 + b • c2, ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_smul, ← h1, ← h2]
    have : x 0 = (a + b) • x 0 := by rw [hab, one_smul]
    conv_lhs => rw [this]
    simp only [smul_sub, add_smul]
    abel

theorem conv_mem {d m : ℕ} (x : Fin (m + 1) → Fin (d + 1) → ℝ) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) :
    x 0 + (Matrix.of fun (k : Fin (d + 1)) (i : Fin m) => (x i.succ - x 0) k) *ᵥ p
      ∈ convexHull ℝ (Set.range x) := by
  have : x 0 + (Matrix.of fun (k : Fin (d + 1)) (i : Fin m) => (x i.succ - x 0) k) *ᵥ p
      = ∑ k, (Fin.cons (1 - ∑ i, p i) p : Fin (m + 1) → ℝ) k • x k := by
    rw [E_apply, Fin.sum_univ_succ]
    simp [smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul]
    abel
  rw [this]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_ (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  · refine Fin.cases ?_ (fun j => ?_) k
    · simp; linarith
    · simpa using hp j
  · rw [Fin.sum_univ_succ]; simp

end OMA.S_mo_508775.Proof

open OMA.S_mo_508775 OMA.S_mo_508775.Proof Matrix

theorem OMA.solution : type_of% @OMA.S_mo_508775.main := by
  intro d m x
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨herm x, fun c => ?_⟩
    set S : ℝ := 1 + ∑ i, |c i| with hS
    have hSpos : 0 < S := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (c i)); linarith
    have hu := conv_mem x (fun i => max (c i) 0 / S) (fun i => by positivity) (by
      rw [← Finset.sum_div, div_le_one hSpos]
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => max_le (le_abs_self (c i)) (abs_nonneg (c i)))
      linarith)
    have hv := conv_mem x (fun i => max (-c i) 0 / S) (fun i => by positivity) (by
      rw [← Finset.sum_div, div_le_one hSpos]
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => max_le (neg_le_abs (c i)) (abs_nonneg (c i)))
      linarith)
    have key := h _ hu _ hv
    have hpq : (fun i => max (c i) 0 / S) - (fun i => max (-c i) 0 / S) = S⁻¹ • c := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases le_total 0 (c i) with hc | hc
      · rw [max_eq_left hc, max_eq_right (by linarith)]; field_simp; ring
      · rw [max_eq_right hc, max_eq_left (by linarith)]; field_simp; ring
    rw [add_sub_add_left_eq_sub, ← mulVec_sub, hpq, quad_eq, mulVec_smul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, star_trivial] at key
    have h2 : 0 < S⁻¹ * S⁻¹ := by positivity
    rw [← mul_assoc] at key
    exact (mul_nonneg_iff_of_pos_left h2).mp key
  · rintro ⟨-, h⟩ u hu v hv
    obtain ⟨c1, h1⟩ := hull_sub x hu
    obtain ⟨c2, h2⟩ := hull_sub x hv
    have : u - v = (Matrix.of fun k i => (x i.succ - x 0) k) *ᵥ (c1 - c2) := by
      rw [mulVec_sub, ← h1, ← h2]; abel
    rw [this, quad_eq]
    exact h _
