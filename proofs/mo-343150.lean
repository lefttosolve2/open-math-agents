import OMAStatements.S_mo_343150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343150.main := by
  classical
  intro M _ _ h
  obtain ⟨F, hF⟩ := h
  let inv (u : M) : M := if h : ∃ s : M, s * u = 1 then h.choose else 1
  apply Finite.of_surjective (fun p : ↥F × ↥F => inv p.1.val * p.2.val)
  intro g
  obtain ⟨s, hs⟩ := hF ![1, g]
  obtain ⟨u, hu, h0⟩ := hs 0
  obtain ⟨v, hv, h1⟩ := hs 1
  change 1 = s * u at h0
  change g = s * v at h1
  have he : ∃ t : M, t * u = 1 := ⟨s, h0.symm⟩
  have hi : inv u * u = 1 := by simp only [inv, dif_pos he]; exact he.choose_spec
  have hus : u * s = 1 := by
    apply mul_left_cancel (a := s)
    rw [← mul_assoc, ← h0, one_mul, mul_one]
  have his : inv u = s := by
    calc
      inv u = inv u * (u * s) := by rw [hus, mul_one]
      _ = s := by rw [← mul_assoc, hi, one_mul]
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), by change inv u * v = g; rw [his, ← h1]⟩