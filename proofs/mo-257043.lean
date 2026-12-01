import OMAStatements.S_mo_257043
import Mathlib
open OMA.S_mo_257043
private theorem combine {m n} (A : Matrix (Fin m) (Fin n) ℝ) (s v : Fin n → ℝ) (hv : ∀ i, i ∉ supp s → v i = 0) : (∑ i : supp s, v i • cols A s i) = A.mulVec v := by
  classical
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subtype (supp s) (fun _ => Iff.rfl) (fun i => v i * A r i)]
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hv i hi])]
  simp [mul_comm]
theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  classical
  intro m n A y s _ _ _ hs hA
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff] at h
    push_neg at h
    obtain ⟨g, hg, j, hj⟩ := h
    let v (i : Fin n) := if hi : i ∈ supp s then g ⟨i,hi⟩ else 0
    have vo : ∀ i, i ∉ supp s → v i = 0 := by intro i hi; simp [v,hi]
    have vk : A.mulVec v = 0 := by
      rw [← combine A s v vo]
      simpa [v] using hg
    let f (i : Fin n) := s i / (|v i| + 1)
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image (supp s) f ⟨j,j.property⟩
    have sk : s k ≠ 0 := by simpa [supp] using hk
    have tpos : 0 < f k := div_pos (lt_of_le_of_ne (hs k) (Ne.symm sk)) (by positivity)
    refine ⟨s + f k • v, ?_, ?_, ?_⟩
    · intro i
      change 0 ≤ s i + f k * v i
      by_cases hi : i ∈ supp s
      · have hh := (le_div_iff₀ (by positivity : 0 < |v i| + 1)).mp (hmin i hi)
        have hh' := mul_le_mul_of_nonneg_left (neg_abs_le (v i)) tpos.le
        nlinarith
      · simpa [vo i hi] using hs i
    · simp [Matrix.mulVec_add, Matrix.mulVec_smul, vk, hA]
    · intro he
      have hh := congrFun he j
      change s j + f k * v j = s j at hh
      have : f k * v j = 0 := by linarith
      simpa [tpos.ne', v, hj] using this
  · intro h
    constructor
    · intro hu x hx ha
      rw [hu x hx ha]
    · intro ho x hx ha
      have hz : dvec s ⬝ᵥ s = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : s i = 0 <;> simp [dvec,hi]
      have hobj := ho x hx ha
      rw [hz] at hobj
      have hn (i : Fin n) : 0 ≤ dvec s i * x i := by by_cases hi : s i = 0 <;> simp [dvec, hi, hx]
      have outside (i) (hi : i ∉ supp s) : (x - s) i = 0 := by
        have si : s i = 0 := by simpa [supp] using hi
        have hh := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
        have := le_trans hh hobj
        simpa [dvec,si, le_antisymm this (hn i)] using (show dvec s i * x i = 0 from le_antisymm this (hn i))
      have hk := combine A s (x-s) outside
      rw [Matrix.mulVec_sub, ha, hA, sub_self] at hk
      have hi := Fintype.linearIndependent_iff.mp h _ hk
      funext i
      by_cases hm : i ∈ supp s
      · exact sub_eq_zero.mp (hi ⟨i,hm⟩)
      · exact sub_eq_zero.mp (outside i hm)