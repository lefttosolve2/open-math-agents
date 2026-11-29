import OMAStatements.S_mo_138010
import Mathlib

namespace OMA.S_mo_138010


end OMA.S_mo_138010

open OMA.S_mo_138010 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138010.main) := by
  intro h
  let f : ℕ → Polynomial ℤ := fun i =>
    if i = 0 then 1 else if i = 1 then (Polynomial.X - 1) * (Polynomial.X - 2) else 0
  have hf0 : f 0 = 1 := by simp [f]
  have hdeg : ∃ i, 0 < (f i).natDegree := by
    refine ⟨1, ?_⟩
    have e : f 1 = (Polynomial.X - 1) * (Polynomial.X - 2) := by simp [f]
    have h2 : ((Polynomial.X - 1 : Polynomial ℤ) * (Polynomial.X - 2)).natDegree = 2 := by
      compute_degree!
    rw [e, h2]; norm_num
  have key : ∀ (m : ℕ) (x : Fin 1 → ℕ), P f m x = (f m).eval ((x 0 : ℤ)) := by
    intro m x
    simp [P, Finset.Nat.antidiagonalTuple_one]
  obtain ⟨σ, hσ⟩ := h f hf0 hdeg 1 (fun _ => 1) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (by
      intro m
      rw [key, key]
      rcases m with _ | _ | m
      · simp [f]
      · simp [f]
      · simp [f])
  have := congrFun hσ 0
  have hs : σ 0 = 0 := Subsingleton.elim _ _
  simp [hs] at this

