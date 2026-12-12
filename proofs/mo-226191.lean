import OMAStatements.S_mo_226191
import Mathlib.Tactic.Ring

-- Source: https://mathoverflow.net/questions/226191
-- Credit: @manolosake

open Matrix Finset OMA.S_mo_226191

namespace VolterraMesh

variable {n : ℕ} {h : ℝ}

lemma mass (h : ℝ) (m : ℕ) :
    ∑ k ∈ range m, weight h k = 2 * Real.sqrt ((m : ℝ) * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold weight
    ring

lemma lower (h : ℝ) (x : Fin (n+1) → ℝ) : (kernel h x).IsLowerTriangular := by
  intro i j hij
  have hl : i < j := hij
  simp [kernel, not_le.mpr hl]

lemma determinant (h : ℝ) (x : Fin (n+1) → ℝ) :
    (kernel h x).det = (2 * Real.sqrt h) ^ n := by
  rw [det_of_isLowerTriangular _ (lower h x)]
  have hd (i : Fin n) : kernel h x i i = 2 * Real.sqrt h := by
    simp [kernel, weight]
  simp_rw [hd]
  simp

lemma unit_det (hh : 0 < h) (x : Fin (n+1) → ℝ) : IsUnit (kernel h x).det := by
  rw [determinant]
  have hp : 0 < 2 * Real.sqrt h := mul_pos (by norm_num) (Real.sqrt_pos.2 hh)
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hp.ne')

lemma solve {A : Matrix (Fin n) (Fin n) ℝ} (ha : IsUnit A.det) (b z : Fin n → ℝ) :
    A *ᵥ z = b ↔ z = A⁻¹ *ᵥ b := by
  constructor
  · intro hz
    rw [← hz, mulVec_mulVec, nonsing_inv_mul A ha, one_mulVec]
  · intro hz
    rw [hz, mulVec_mulVec, mul_nonsing_inv A ha, one_mulVec]

lemma feasible (hh : 0 < h) (x : Fin (n+1) → ℝ) :
    kernel h x *ᵥ state h x = rhs h x := by
  exact (solve (unit_det hh x) _ _).mpr rfl

-- The inverse can realize every signed residual. In particular it realizes
-- the corner of the residual box picked by the discrete multiplier.
lemma sharp {A : Matrix (Fin n) (Fin n) ℝ} (ha : IsUnit A.det)
    (b p ε : Fin n → ℝ) (hε : ∀ i, 0 ≤ ε i) :
    IsGreatest {e : ℝ | ∃ z : Fin n → ℝ, (∀ i, |(A *ᵥ z - b) i| ≤ ε i) ∧
      e = |p ⬝ᵥ (A *ᵥ z - b)|} (∑ i, |p i| * ε i) := by
  constructor
  · let r : Fin n → ℝ := fun i => if 0 ≤ p i then ε i else -ε i
    have hr (i : Fin n) : |r i| = ε i := by
      by_cases hs : 0 ≤ p i <;> simp [r, hs, abs_of_nonneg (hε i)]
    have hd : p ⬝ᵥ r = ∑ i, |p i| * ε i := by
      apply sum_congr rfl
      intro i _
      by_cases hs : 0 ≤ p i
      · simp [r, hs, abs_of_nonneg hs]
      · simp [r, hs, abs_of_neg (lt_of_not_ge hs)]
    have hv : 0 ≤ ∑ i, |p i| * ε i :=
      sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hε i)
    let z := A⁻¹ *ᵥ (b + r)
    have hz : A *ᵥ z - b = r := by rw [(solve ha (b+r) z).mpr rfl, add_sub_cancel_left]
    refine ⟨z, ?_, ?_⟩
    · rw [hz]
      exact fun i => (hr i).le
    · rw [hz, hd, abs_of_nonneg hv]
  · rintro e ⟨z, hz, rfl⟩
    unfold dotProduct
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

end VolterraMesh

open VolterraMesh

theorem OMA.solution : type_of% @OMA.S_mo_226191.main := by
  intro n h α hh
  refine ⟨mass h, ?_⟩
  intro x A j p
  have ha : IsUnit A.det := unit_det hh x
  have ht : IsUnit Aᵀ.det := by rw [det_transpose]; exact ha
  have hj : A *ᵥ j = rhs h x := feasible hh x
  have hp : Aᵀ *ᵥ p = (fun _ => h) := (solve ht _ p).mpr rfl
  have pair (z : Fin n → ℝ) : (fun _ => h) ⬝ᵥ z = p ⬝ᵥ (A *ᵥ z) := by
    rw [dotProduct_comm, ← hp, dotProduct_transpose_mulVec]
  have diff (z : Fin n → ℝ) :
      cost h α x z - cost h α x j = p ⬝ᵥ (A *ᵥ z - rhs h x) := by
    unfold cost
    rw [pair z, pair j, hj, dotProduct_sub]
    ring
  refine ⟨lower h x, determinant h x, solve ha _, solve ht _, ?_, ?_, ?_⟩
  · constructor
    · intro opt y hy
      exact opt y hy _ (feasible hh y)
    · intro opt y hy z hz
      have he : z = state h y := (solve (unit_det hh y) _ z).mp hz
      rw [he]
      exact opt y hy
  · intro y
    unfold cost
    rw [pair (state h y), pair j, hj, Matrix.sub_mulVec, feasible hh y,
      dotProduct_sub, dotProduct_sub, dotProduct_sub]
    ring
  · intro ε hε
    simp_rw [diff]
    exact sharp ha (rhs h x) p ε hε
