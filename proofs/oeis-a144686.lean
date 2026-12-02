import OMAStatements.S_oeis_a144686
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144686.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  obtain ⟨_, D, ⟨⟨p, hq⟩, hac, _, _⟩, _⟩ := hN (N+3) (by omega)
  have h0 : (p⁻¹) (p ⟨0, by omega⟩) = ⟨0, by omega⟩ := by simp
  have h1 : (p⁻¹) (p ⟨1, by omega⟩) = ⟨1, by omega⟩ := by simp
  have h2 : (p⁻¹) (p ⟨2, by omega⟩) = ⟨2, by omega⟩ := by simp
  refine hac (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) ?_ ?_ ?_ ⟨p, hq, p, hq, p, hq, ?_, ?_, ?_⟩
  · intro e; have := p.injective e; simp [Fin.ext_iff] at this
  · intro e; have := p.injective e; simp [Fin.ext_iff] at this
  · intro e; have := p.injective e; simp [Fin.ext_iff] at this
  · left; rw [h0, h1, h2]; simp [Fin.lt_def]
  · right; right; rw [h0, h1, h2]; simp [Fin.lt_def]
  · right; left; rw [h0, h1, h2]; simp [Fin.lt_def]
