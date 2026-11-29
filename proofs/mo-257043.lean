import OMAStatements.S_mo_257043
import Mathlib

/-!
# Proof of mo-257043: uniqueness test for a non-negative solution of a linear system

Source: https://mathoverflow.net/questions/257043 (MO 257043)
Credit: @timlantin
AI-assisted (Claude).

If the support columns are dependent, perturb x* along a kernel vector supported on the support,
scaled small enough to stay non-negative. If they are independent and x* is LP-optimal, then
d.x* = 0 forces any non-negative solution x to vanish off the support, so x - x* is a kernel vector
supported on the support and hence zero.
-/

namespace OMA.P257043

open OMA.S_mo_257043

lemma key {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs : Fin n → ℝ) (G : Fin n → ℝ)
    (hG : ∀ i, i ∉ supp xs → G i = 0) :
    ∑ i : supp xs, G i • cols A xs i = A.mulVec G := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Matrix.mulVec, dotProduct]
  rw [Finset.sum_coe_sort (supp xs) (fun i => G i * A r i)]
  have := Finset.sum_subset (Finset.subset_univ (supp xs)) (f := fun i => G i * A r i)
    (by intro i _ hi; simp [hG i hi])
  rw [this]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma part1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (xs : Fin n → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hA : A.mulVec xs = y)
    (hdep : ¬ LinearIndependent ℝ (cols A xs)) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = y ∧ x ≠ xs := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, ⟨i0, hi0⟩⟩ := hdep
  obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ,
      G = fun i => if h : i ∈ supp xs then g ⟨i, h⟩ else 0 := ⟨_, rfl⟩
  have hGoff : ∀ i, i ∉ supp xs → G i = 0 := fun i hi => by simp [hGdef, hi]
  have hGon : ∀ i : supp xs, G i = g i := fun i => by simp [hGdef, i.2]
  have hAG : A.mulVec G = 0 := by
    rw [← key A xs G hGoff, ← hg]
    exact Finset.sum_congr rfl (fun i _ => by rw [hGon i])
  have hne : (supp xs).Nonempty := ⟨i0.1, i0.2⟩
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image (supp xs) (fun i => xs i / (|G i| + 1)) hne
  have hpos : ∀ i ∈ supp xs, 0 < xs i := fun i hi =>
    lt_of_le_of_ne (hxs i) (Ne.symm (by simpa [supp] using hi))
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = xs j / (|G j| + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact div_pos (hpos j hj) (by positivity)
  refine ⟨xs + ε • G, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ supp xs
    · have h1 : ε ≤ xs i / (|G i| + 1) := by rw [hε]; exact hmin i hi
      have h2 : (0:ℝ) < |G i| + 1 := by positivity
      rw [le_div_iff₀ h2] at h1
      have h3 := neg_abs_le (G i)
      have h4 := mul_le_mul_of_nonneg_left h3 hεpos.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [abs_nonneg (G i)]
    · simp [hGoff i hi, hxs i]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAG, hA]; simp
  · intro h
    have h4 : ε * G i0 = 0 := by
      have := congrFun h i0.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    rw [hGon i0] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact hεpos.ne' h5
    · exact hi0 h5

lemma part2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (xs : Fin n → ℝ)
    (hA : A.mulVec xs = y)
    (hli : LinearIndependent ℝ (cols A xs))
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → dvec xs ⬝ᵥ x ≤ dvec xs ⬝ᵥ xs)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hAx : A.mulVec x = y) : x = xs := by
  have h0 : dvec xs ⬝ᵥ xs = 0 := by
    simp only [dotProduct, dvec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : xs i = 0 <;> simp [hi]
  have h1 := h x hx hAx
  rw [h0] at h1
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ dvec xs i * x i := fun i _ =>
    mul_nonneg (by unfold dvec; split_ifs <;> norm_num) (hx i)
  have h2 : ∑ i, dvec xs i * x i = 0 := le_antisymm h1 (Finset.sum_nonneg hnn)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h2
  have hoff : ∀ i, i ∉ supp xs → (x - xs) i = 0 := by
    intro i hi
    have hxi : xs i = 0 := by simpa [supp] using hi
    have := h3 i (Finset.mem_univ i)
    simp only [dvec, hxi, if_true, one_mul] at this
    simp [this, hxi]
  have hk := key A xs (x - xs) hoff
  rw [Matrix.mulVec_sub, hAx, hA, sub_self] at hk
  have hz := Fintype.linearIndependent_iff.mp hli (fun i : supp xs => (x - xs) i) hk
  funext i
  by_cases hi : i ∈ supp xs
  · have := hz ⟨i, hi⟩
    simp only [Pi.sub_apply] at this
    linarith
  · have := hoff i hi
    simp only [Pi.sub_apply] at this
    linarith

end OMA.P257043

theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ _ _ hxs hA
  refine ⟨fun hdep => OMA.P257043.part1 A y xs hxs hA hdep, fun hli =>
    ⟨fun h x hx hAx => by rw [h x hx hAx], fun h x hx hAx =>
      OMA.P257043.part2 A y xs hA hli h x hx hAx⟩⟩
