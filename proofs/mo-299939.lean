import OMAStatements.S_mo_299939
import Mathlib

namespace MO299939

theorem row_unit {n : ℕ} (a : Fin n → ℤ) (h : ∑ j, a j * a j = 1) :
    ∃ j₀, (a j₀ = 1 ∨ a j₀ = -1) ∧ ∀ j, j ≠ j₀ → a j = 0 := by
  have hex : ∃ j₀, a j₀ ≠ 0 := by
    by_contra hne
    have h0 : ∀ j, a j = 0 := fun j => by_contra fun hj => hne ⟨j, hj⟩
    simp [h0] at h
  obtain ⟨j₀, hj₀⟩ := hex
  have hsplit : a j₀ * a j₀ + ∑ j ∈ Finset.univ.erase j₀, a j * a j = 1 := by
    exact (Finset.add_sum_erase Finset.univ (fun j => a j * a j) (Finset.mem_univ j₀)).trans h
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, a j * a j :=
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (a j))
  have hpos : 1 ≤ a j₀ * a j₀ := Int.add_one_le_iff.mpr (mul_self_pos.mpr hj₀)
  have h1 : a j₀ * a j₀ = 1 := by linarith
  have h2 : ∑ j ∈ Finset.univ.erase j₀, a j * a j = 0 := by linarith
  refine ⟨j₀, ?_, ?_⟩
  · have h3 : (a j₀ - 1) * (a j₀ + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left
      linarith
    · right
      linarith
  · intro j hj
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp h2 j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact mul_self_eq_zero.mp h5

end MO299939

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro hA
    have hrow : ∀ i, ∑ j, A i j * A i j = 1 := by
      intro i
      have h := congrFun (congrFun hA i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      simpa [Matrix.transpose_apply] using h
    have hoff : ∀ i k, i ≠ k → ∑ j, A i j * A k j = 0 := by
      intro i k hik
      have h := congrFun (congrFun hA i) k
      rw [Matrix.mul_apply, Matrix.one_apply_ne hik] at h
      simpa [Matrix.transpose_apply] using h
    choose s hs1 hs2 using fun i => MO299939.row_unit (fun j => A i j) (hrow i)
    have hsinj : Function.Injective s := by
      intro i k hik
      by_contra hne
      have h := hoff i k hne
      rw [Finset.sum_eq_single (s i)] at h
      · have e1 := hs1 i
        have e2 := hs1 k
        rw [← hik] at e2
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] at h <;> norm_num at h
      · intro j _ hj
        rw [hs2 i j hj, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have hsbij : Function.Bijective s := Finite.injective_iff_bijective.mp hsinj
    refine ⟨Equiv.ofBijective s hsbij, fun i => A i (s i), hs1, ?_⟩
    intro i j
    rw [Equiv.ofBijective_apply]
    by_cases hj : j = s i
    · rw [if_pos hj, hj]
    · rw [if_neg hj]
      exact hs2 i j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, if_pos rfl]
        rcases hε i with h | h <;> rw [h] <;> norm_num
      · rw [if_neg hik, if_neg (fun h => hik (σ.injective h)), mul_zero]
    · intro j _ hj
      rw [if_neg hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
