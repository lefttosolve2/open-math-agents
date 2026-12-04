import OMAStatements.S_mo_156921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f _ hsum hdep hind b z
  simp only [Finset.sum_filter, Fin.sum_univ_two] at hind ⊢
  simp only [OMA.S_mo_156921.pX, OMA.S_mo_156921.pY, Fin.sum_univ_two] at *
  -- Step 1: f is constant, otherwise X and Y would be independent.
  have hf : f 0 = f 1 := by
    by_contra hne
    have hne' : ¬ f 1 = f 0 := fun h => hne h.symm
    obtain ⟨a, b', hab⟩ := hdep
    have h0 := hind a (f 0)
    have h1 := hind a (f 1)
    rw [if_pos rfl, if_neg hne', if_pos rfl, if_neg hne', add_zero, add_zero] at h0
    rw [if_neg hne, if_pos rfl, if_neg hne, if_pos rfl, zero_add, zero_add] at h1
    have hall : ∀ c, p a c = (p a 0 + p a 1) * (p 0 c + p 1 c) :=
      Fin.forall_fin_two.2 ⟨h0, h1⟩
    exact hab (hall b')
  have hb : f b = f 0 := by
    have hall : ∀ c, f c = f 0 := Fin.forall_fin_two.2 ⟨rfl, hf.symm⟩
    exact hall b
  -- Step 2: f(Y) is constant, so the conclusion is trivial.
  by_cases hz : f 0 = z
  · have hz1 : f 1 = z := by rw [← hf]; exact hz
    have hbz : f b = z := by rw [hb]; exact hz
    rw [if_pos hbz, if_pos hz, if_pos hz1]
    have h1 : p 0 0 + p 1 0 + (p 0 1 + p 1 1) = 1 := by linarith
    rw [h1, mul_one]
  · have hz1 : ¬ f 1 = z := by rw [← hf]; exact hz
    have hbz : ¬ f b = z := by rw [hb]; exact hz
    rw [if_neg hbz, if_neg hz, if_neg hz1, add_zero, mul_zero]
