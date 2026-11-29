import OMAStatements.S_mo_417824
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Set

open OMA.S_mo_417824

theorem OMA.solution : type_of% @OMA.S_mo_417824.main := by
  intro V _ G k
  classical
  let C := CyclicTuple G k
  let I := InjectiveTuple G k
  let R := {f : C // ¬Function.Injective f.val}
  let _ : Fintype C := by
    change Fintype {f : Fin (k + 1) → V // ∀ i : Fin (k + 1), G.Adj (f i) (f (i + 1))}
    infer_instance
  let _ : Fintype I := by
    change Fintype {f : C // Function.Injective f.val}
    infer_instance
  let _ : Fintype R := Fintype.ofFinite R
  have hcollision (f : R) :
      ∃ p : Fin (k+1) × Fin (k+1), p.1 ≠ p.2 ∧ f.val.val p.1 = f.val.val p.2 := by
    by_contra h
    apply f.prop
    intro i j heq
    by_contra hn
    exact h ⟨(i,j), hn, heq⟩
  choose pair hpair using hcollision
  let encode (f : R) : (Fin (k+1) × Fin (k+1)) × (Fin k → V) :=
    (pair f, fun i => f.val.val ((pair f).2.succAbove i))
  have hinj : Function.Injective encode := by
    intro f g h
    have hp : pair f = pair g := congrArg Prod.fst h
    have hr (i : Fin k) : f.val.val ((pair f).2.succAbove i) =
        g.val.val ((pair f).2.succAbove i) := by
      have hi := congrFun (congrArg Prod.snd h) i
      change f.val.val ((pair f).2.succAbove i) = g.val.val ((pair g).2.succAbove i) at hi
      rw [← hp] at hi
      exact hi
    have hrest (i : Fin (k+1)) (hne : i ≠ (pair f).2) : f.val.val i = g.val.val i := by
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
      exact hr j
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases he : i = (pair f).2
    · rw [he]
      have hpg := (hpair g).2
      rw [← hp] at hpg
      exact ((hpair f).2.symm.trans (hrest (pair f).1 (hpair f).1)).trans hpg
    · exact hrest i he
  have hle := Fintype.card_le_of_injective encode hinj
  have hsplit : Fintype.card I + Fintype.card R = Fintype.card C := by
    let e : I ⊕ R ≃ C := Equiv.sumCompl (fun f : C => Function.Injective f.val)
    rw [← Fintype.card_sum, Fintype.card_congr e]
  change Nat.card C - Nat.card I ≤ _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hsplit, Nat.add_sub_cancel_left]
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hle

