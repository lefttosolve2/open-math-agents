import OMAStatements.S_mo_380168
import Mathlib
open OMA.S_mo_380168
theorem OMA.solution : type_of% @OMA.S_mo_380168.main := by
  intro A inst D r hr x y z hx hy hz u v hu hv hdu hdv
  rcases hx with ⟨hx, ha⟩
  rcases hy with ⟨hy, hb⟩
  rcases hz with ⟨hz, hc⟩
  simp only [zero_add] at ha hb hc
  let w := x*v + u*z + (x*D.d y)*z
  have dw : D.d w = D.d x*v + u*D.d z := by
    simp only [w, map_add, D.leib, hdv, hdu, D.sq, mul_zero, add_zero, mul_assoc]
    have h₁ := D.two (x*(D.d y*D.d z))
    have h₂ := D.two (D.d x*(D.d y*z))
    simp [w, Z, Hit] at *
    grind
  have h1 := D.mulF hx hv
  have h2 := D.mulF hu hz
  have h3 := D.mulF (D.mulF hx hb) hz
  simp only [zero_add, add_zero] at h1 h2 h3
  have le : r ≤ 2*r := by omega
  refine ⟨w, ⟨(D.F r).add_mem ((D.F r).add_mem (D.dec le h1) (D.dec le h2)) h3, ?_⟩, 0, 0, ?_, ?_, ?_⟩
  · rw [dw]
    apply (D.F _).add_mem (D.mulF ha hv)
    rw [add_comm r]
    exact D.mulF hu hc
  · exact ⟨(D.F _).zero_mem, by simp⟩
  · exact ⟨(D.F _).zero_mem, by simp⟩
  · simpa using dw
