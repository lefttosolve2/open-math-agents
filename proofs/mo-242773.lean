import OMAStatements.S_mo_242773
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Proof of Card Game Feasibility (`mo-242773`)

We apply Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`)
to the family of finite sets `t i := Finset.univ.filter (fun x : Spare D P => x.1 ∉ P i)`.
For every subset `s : Finset (Fin N)`, the union `s.biUnion t` equals the sigma finset
`(eligible P s).sigma (fun c => Finset.univ)`, whose cardinality is
`∑ c ∈ eligible P s, (D - used P c)`.
-/

open OMA.S_mo_242773

theorem OMA.solution : type_of% @OMA.S_mo_242773.main := by
  intro C D N P _
  classical
  let t : Fin N → Finset (Spare D P) := fun i =>
    Finset.univ.filter (fun x : Spare D P => x.1 ∉ P i)
  have hcard : ∀ s : Finset (Fin N),
      (s.biUnion t).card = ∑ c ∈ eligible P s, (D - used P c) := by
    intro s
    have hset : s.biUnion t =
        (eligible P s).sigma (fun c => (Finset.univ : Finset (Fin (D - used P c)))) := by
      ext ⟨c, k⟩
      simp [t, eligible]
    rw [hset, Finset.card_sigma]
    simp
  rw [show (∃ f : Fin N → Spare D P, Function.Injective f ∧ ∀ i, (f i).1 ∉ P i) ↔
      (∃ f : Fin N → Spare D P, Function.Injective f ∧ ∀ i, f i ∈ t i) by
    simp [t]]
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective t]
  simp only [hcard]
