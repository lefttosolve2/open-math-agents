import OMAStatements.S_mo_116947
import Mathlib

namespace P116947

open OMA.S_mo_116947

theorem mass_single (c : ℝ) (m : ℕ) : massOf (Finsupp.single c m) = m := by
  unfold massOf; exact Finsupp.sum_single_index rfl

theorem moment_single (c : ℝ) (m : ℕ) : momentOf (Finsupp.single c m) = m * c := by
  unfold momentOf; exact Finsupp.sum_single_index (by simp)

theorem mass_add (D E : ℝ →₀ ℕ) : massOf (D + E) = massOf D + massOf E := by
  unfold massOf
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem moment_add (D E : ℝ →₀ ℕ) : momentOf (D + E) = momentOf D + momentOf E := by
  unfold momentOf
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem mass_zero (D : ℝ →₀ ℕ) (h : massOf D = 0) : D = 0 := by
  unfold massOf Finsupp.sum at h
  rw [Finset.sum_eq_zero_iff] at h
  ext x
  by_contra hx
  exact (Finsupp.mem_support_iff.mp (Finsupp.mem_support_iff.mpr hx)) (h x (Finsupp.mem_support_iff.mpr hx))

theorem moment_compress (D : ℝ →₀ ℕ) : momentOf (compress D) = momentOf D := by
  unfold compress
  rw [moment_single]
  by_cases h : massOf D = 0
  · have hD := mass_zero D h
    subst hD
    rw [h]; unfold momentOf; simp
  · unfold center
    have : (massOf D : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem compress_eq (X Y : ℝ →₀ ℕ) (h1 : massOf X = massOf Y) (h2 : momentOf X = momentOf Y) :
    compress X = compress Y := by
  unfold compress center
  rw [h1, h2]

end P116947

open P116947 in
theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨fun D => ?_, fun D E => ?_, fun p q => ?_⟩
  · unfold OMA.S_mo_116947.compress; exact mass_single _ _
  · apply compress_eq
    · rw [mass_add, mass_add]
      unfold OMA.S_mo_116947.compress
      rw [mass_single, mass_single]
    · rw [moment_add, moment_add, moment_compress, moment_compress]
  · unfold OMA.S_mo_116947.compress OMA.S_mo_116947.center
    rw [mass_add, moment_add, mass_single, mass_single, moment_single, moment_single]
    congr 1
    push_cast
    ring
