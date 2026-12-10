import OMAStatements.S_mo_389425
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then (1 : ℝ) else 0)
  have hli : LinearIndependent ℝ (fun x : Fin (n + 1) => (fun k : Fin n => f k (x : ℕ))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum j
    have hk : ∀ k, ∑ i : Fin (n + 1), c i * f k (i : ℕ) = 0 := by
      intro k
      have := congrFun hsum k
      simpa [Finset.sum_apply] using this
    have e : ∀ i : Fin (n + 1),
        (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) = ∑ k, f k (i : ℕ) * g k (j : ℕ) :=
      fun i => hfg (i : ℕ) (j : ℕ)
    have e2 : c j = ∑ i : Fin (n + 1), c i * (∑ k, f k (i : ℕ) * g k (j : ℕ)) := by
      have : c j = ∑ i : Fin (n + 1), c i * (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
        simp [Fin.val_inj]
      rw [this]
      exact Finset.sum_congr rfl (fun i _ => by rw [e i])
    rw [e2]
    have : ∑ i : Fin (n + 1), c i * (∑ k, f k (i : ℕ) * g k (j : ℕ))
        = ∑ k, g k (j : ℕ) * ∑ i : Fin (n + 1), c i * f k (i : ℕ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [this]
    simp [hk]
  have := hli.fintype_card_le_finrank
  simp at this