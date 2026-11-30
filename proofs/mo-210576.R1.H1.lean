import OMAReductions.R_mo_210576_R1
import Mathlib

-- Step mo-210576.R1.H1: a graph on 3m vertices with a Hamiltonian path v_0 - ... - v_{3m-1}
-- has a P_3-factor: cut the path into the consecutive triples v_{3j} - v_{3j+1} - v_{3j+2}.

open OMA.S_mo_210576 in
theorem OMA.solution : OMA.R_mo_210576_R1.H1 := by
  intro V _ G hdiv hham
  obtain ⟨f, hbij, hadj⟩ := hham
  obtain ⟨m, hm⟩ := hdiv
  have hidx : ∀ i i', i < Fintype.card V → i' < Fintype.card V → f i = f i' → i = i' := by
    intro i i' hi hi' he
    obtain ⟨k, _, hk⟩ := hbij (f i)
    have h1 := hk i ⟨hi, rfl⟩
    have h2 := hk i' ⟨hi', he.symm⟩
    omega
  refine ⟨{t | ∃ j, j < m ∧ t = (f (3 * j), f (3 * j + 1), f (3 * j + 2))}, ?_, ?_⟩
  · rintro t ⟨j, hj, rfl⟩
    refine ⟨hadj _ (by omega), hadj _ (by omega), ?_⟩
    intro he
    have := hidx _ _ (by omega) (by omega) he
    omega
  · intro v
    obtain ⟨i, ⟨hi, hfi⟩, _⟩ := hbij v
    refine ⟨(f (3 * (i / 3)), f (3 * (i / 3) + 1), f (3 * (i / 3) + 2)),
      ⟨⟨i / 3, by omega, rfl⟩, ?_⟩, ?_⟩
    · have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases this with h | h | h
      · left; rw [← hfi]; congr 1; omega
      · right; left; rw [← hfi]; congr 1; omega
      · right; right; rw [← hfi]; congr 1; omega
    · rintro t ⟨⟨j, hj, rfl⟩, hv⟩
      have hji : j = i / 3 := by
        rcases hv with hv | hv | hv
        · have := hidx _ _ hi (by omega) (hfi.trans hv); omega
        · have := hidx _ _ hi (by omega) (hfi.trans hv); omega
        · have := hidx _ _ hi (by omega) (hfi.trans hv); omega
      rw [hji]
