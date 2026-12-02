import OMAStatements.S_mo_380336
import Mathlib

open SimpleGraph OMA.S_mo_380336

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨⟨Coloring.mk (Sum.elim (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => 1)) ?_⟩, ?_, ?_⟩
  · intro v w
    cases v <;> cases w <;> simp
  · decide
  · rintro ⟨c, hc, hadj⟩
    have hsub : ∀ v, L v ⊆ ({1, 2, 3} : Finset ℕ) := by decide
    have hbounds (v : Fin 3 ⊕ Fin 3) : 1 ≤ c v ∧ c v ≤ 3 := by
      have hv := hsub v (hc v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      omega
    let c' (v : Fin 3 ⊕ Fin 3) : Fin 3 := ⟨c v - 1, by have := hbounds v; omega⟩
    have he (v : Fin 3 ⊕ Fin 3) : (c' v).val + 1 = c v :=
      Nat.sub_add_cancel (hbounds v).1
    have impossible : ∀ c' : Fin 3 ⊕ Fin 3 → Fin 3,
        (∀ v, (c' v).val + 1 ∈ L v) →
        (∀ i j : Fin 3, c' (Sum.inl i) ≠ c' (Sum.inr j)) → False := by
      decide
    apply impossible c' (fun v => he v ▸ hc v) (fun i j hij => ?_)
    apply hadj (Sum.inl i) (Sum.inr j) (by simp)
    exact (he _).symm.trans ((congrArg (fun u : Fin 3 => u.val + 1) hij).trans (he _))
