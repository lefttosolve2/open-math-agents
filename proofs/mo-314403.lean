import OMAStatements.S_mo_314403
import Mathlib

open OMA.S_mo_314403
open Matrix

namespace OMA.P314403

/-- metric weights -/
noncomputable def g (n : ℕ) (c : ℝ) (i : Fin (n + 1)) : ℝ := if (i : ℕ) < n then 1 else -c ^ 2

noncomputable def B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ := ∑ i, g n c i * u i * v i

lemma Q_eq (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : Q n c v = B n c v v := by
  unfold Q B
  rw [Fin.sum_univ_castSucc]
  simp [g, sq]
  ring

lemma g_ne (n : ℕ) (c : ℝ) (hc : 0 < c) (i : Fin (n + 1)) : g n c i ≠ 0 := by
  unfold g
  split_ifs
  · norm_num
  · have : 0 < c ^ 2 := by positivity
    linarith

lemma B_add_left (n : ℕ) (c : ℝ) (u u' v : Fin (n + 1) → ℝ) :
    B n c (u + u') v = B n c u v + B n c u' v := by
  unfold B; rw [← Finset.sum_add_distrib]; congr 1; funext i; simp; ring

lemma B_smul_left (n : ℕ) (c : ℝ) (r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c (r • u) v = r * B n c u v := by
  unfold B; rw [Finset.mul_sum]; congr 1; funext i; simp; ring

lemma B_sub_left (n : ℕ) (c : ℝ) (u u' v : Fin (n + 1) → ℝ) :
    B n c (u - u') v = B n c u v - B n c u' v := by
  unfold B; rw [← Finset.sum_sub_distrib]; congr 1; funext i; simp; ring

lemma B_comm (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : B n c u v = B n c v u := by
  unfold B; congr 1; funext i; ring

lemma polar (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    2 * B n c u v = B n c u u + B n c v v - B n c (u - v) (u - v) := by
  unfold B
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; funext i; simp; ring

lemma B_single (n : ℕ) (c : ℝ) (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) :
    B n c (Pi.single j 1) v = g n c j * v j := by
  unfold B
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- nondegeneracy along the image of a B-preserving map -/
lemma key (n : ℕ) (c : ℝ) (hc : 0 < c) (ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (hψ : ∀ u v, B n c (ψ u) (ψ v) = B n c u v) (w : Fin (n + 1) → ℝ)
    (hw : ∀ j, B n c (ψ (Pi.single j 1)) w = 0) : w = 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k j => ψ (Pi.single j 1) k
  let η : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal (g n c)
  let ηi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal fun i => (g n c i)⁻¹
  have hG : Mᵀ * η * M = η := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [η, Matrix.mul_diagonal, M, Matrix.transpose_apply, Matrix.of_apply]
    have := hψ (Pi.single i 1) (Pi.single j 1)
    rw [B_single] at this
    unfold B at this
    rw [show ∑ x, ψ (Pi.single i 1) x * g n c x * ψ (Pi.single j 1) x
        = ∑ x, g n c x * ψ (Pi.single i 1) x * ψ (Pi.single j 1) x from by
          congr 1; funext x; ring, this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Ne.symm hij]
  let N := ηi * (Mᵀ * η)
  have hNM : N * M = 1 := by
    simp only [N]
    rw [Matrix.mul_assoc, hG]
    simp only [ηi, η, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext i
    exact inv_mul_cancel₀ (g_ne n c hc i)
  have hMN : M * N = 1 := (mul_eq_one_comm_of_card_eq (Fin (n + 1)) (Fin (n + 1)) ℝ rfl).mp hNM
  have h1 : (Mᵀ * η) *ᵥ w = 0 := by
    funext j
    have := hw j
    unfold B at this
    simp only [Matrix.mulVec, dotProduct, η, Matrix.mul_diagonal, M, Matrix.transpose_apply,
      Matrix.of_apply, Pi.zero_apply]
    rw [← this]; congr 1; funext x; ring
  calc w = (M * N) *ᵥ w := by rw [hMN, Matrix.one_mulVec]
    _ = M *ᵥ (ηi *ᵥ ((Mᵀ * η) *ᵥ w)) := by
        simp only [N]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mulVec_zero, Matrix.mulVec_zero]

end OMA.P314403

open OMA.P314403 in
theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  -- interval preserved implies the interval squared is preserved
  have hQ : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have h := congrArg (fun z : ℂ => z ^ 2) (hφ x y)
    simp only [I, one_div, Complex.cpow_ofNat_inv_pow] at h
    exact_mod_cast h
  set ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - φ 0 with hψdef
  have hψQ : ∀ x y, B n c (ψ x - ψ y) (ψ x - ψ y) = B n c (x - y) (x - y) := by
    intro x y
    rw [← Q_eq, ← Q_eq, ← hQ x y]
    congr 1; simp only [ψ]; abel
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψB : ∀ u v, B n c (ψ u) (ψ v) = B n c u v := by
    intro u v
    have h1 := hψQ u 0
    have h2 := hψQ v 0
    have h3 := hψQ u v
    rw [hψ0, sub_zero, sub_zero] at h1 h2
    have p1 := polar n c (ψ u) (ψ v)
    have p2 := polar n c u v
    linarith
  have hadd : ∀ x y, ψ (x + y) = ψ x + ψ y := by
    intro x y
    have := key n c hc ψ hψB (ψ (x + y) - ψ x - ψ y) (fun j => by
      rw [B_comm, B_sub_left, B_sub_left, hψB, hψB, hψB, B_add_left]
      ring)
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hsmul : ∀ (r : ℝ) x, ψ (r • x) = r • ψ x := by
    intro r x
    have := key n c hc ψ hψB (ψ (r • x) - r • ψ x) (fun j => by
      rw [B_comm, B_sub_left, B_smul_left, hψB, hψB, B_smul_left]
      ring)
    rw [sub_eq_zero] at this
    exact this
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := ψ, map_add' := hadd, map_smul' := hsmul }
  refine ⟨φ 0, L, ?_, ?_, ?_⟩
  · intro x; simp [L, ψ]
  · intro v
    rw [Q_eq, Q_eq]
    have := hψQ v 0
    rw [hψ0, sub_zero, sub_zero] at this
    exact this
  · intro a' ψ' h
    have ha : a' = φ 0 := by
      have := h 0
      rw [map_zero, zero_add] at this
      exact this.symm
    refine ⟨ha, ?_⟩
    refine LinearMap.ext fun x => ?_
    show ψ' x = φ x - φ 0
    rw [h x, ha]; abel
