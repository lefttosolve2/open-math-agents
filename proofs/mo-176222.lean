import OMAStatements.S_mo_176222
import Mathlib

theorem OMA.sm_id (n : ℕ) (f : Fin n → Fin n) (hf : StrictMono f) : f = id := by
  have hs : Function.Surjective f := Finite.injective_iff_surjective.mp hf.injective
  let e : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective f hf hs
  have he : ∀ x, e x = f x := fun x => rfl
  funext x
  apply le_antisymm
  · have h1 : x ≤ e.symm x := e.symm.strictMono.le_apply
    have h2 : e x ≤ e (e.symm x) := e.monotone h1
    rw [OrderIso.apply_symm_apply, he] at h2
    exact h2
  · exact hf.le_apply

theorem OMA.rc (n : ℕ) : OMA.S_mo_176222.rowCount n = 1 := by
  unfold OMA.S_mo_176222.rowCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨id, strictMono_id⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact Subtype.ext (OMA.sm_id n f hf)

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  refine ⟨OMA.rc, ?_⟩
  intro q hq
  simp only [OMA.rc, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
