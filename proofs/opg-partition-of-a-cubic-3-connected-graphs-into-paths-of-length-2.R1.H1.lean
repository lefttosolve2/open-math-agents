import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1
import Mathlib

-- Step opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R1.H1: a Hamiltonian
-- path on 3 k vertices cut into consecutive triples is a partition into k paths of length 2.
-- Credit: @faddat

open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2 in
theorem OMA.solution :
    OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1.H1 := by
  intro V _ G k hcard ⟨f, hf, hadj⟩
  let g : Fin k × Fin 3 → V := fun p => f (3 * (p.1 : ℕ) + (p.2 : ℕ))
  have hinj : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [g] at h
    obtain ⟨m, _, huniq⟩ := hf (f (3 * (i : ℕ) + (j : ℕ)))
    have hi := i.isLt
    have hj := j.isLt
    have hi' := i'.isLt
    have hj' := j'.isLt
    have e1 := huniq (3 * (i : ℕ) + (j : ℕ)) ⟨by omega, rfl⟩
    have e2 := huniq (3 * (i' : ℕ) + (j' : ℕ)) ⟨by omega, h.symm⟩
    have e : 3 * (i : ℕ) + (j : ℕ) = 3 * (i' : ℕ) + (j' : ℕ) := e1.trans e2.symm
    have hii : (i : ℕ) = i' := by omega
    have hjj : (j : ℕ) = j' := by omega
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext hii, Fin.ext hjj⟩
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [hcard, mul_comm]
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  have hi := i.isLt
  simp only [Equiv.ofBijective_apply, g]
  constructor
  · simpa using hadj (3 * (i : ℕ)) (by omega)
  · simpa [add_assoc] using hadj (3 * (i : ℕ) + 1) (by omega)
