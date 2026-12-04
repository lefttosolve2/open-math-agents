import OMAStatements.S_mo_11647

open OMA.S_mo_11647

namespace OMA.X_mo_11647

private def equalNum {V : Type} (v : V) (n : ℕ) : Formula V :=
  .conj (.ltNum v (n+1)) (.neg (.ltNum v n))

private theorem equalNum_iff {V : Type} (v : V) (n : ℕ) (a : V → ℕ) :
    (equalNum v n).Holds a ↔ a v=n := by
  change (a v < n+1 ∧ ¬ a v < n) ↔ _
  omega

private theorem finite_disj {U V : Type} [DecidableEq U] (S : Finset U) (f : U → Formula V) :
    ∃ q : Formula V, ∀ a, q.Holds a ↔ ∃ x ∈ S, (f x).Holds a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.falsum,by simp [Formula.Holds]⟩
  | insert x S hx ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨.disj (f x) q,fun a => ?_⟩
    simp [Formula.Holds,hq,Finset.mem_insert,exists_eq_or_imp]

end OMA.X_mo_11647

open OMA.X_mo_11647 in
theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  classical
  have hp (A : Finset ℕ) : ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
    obtain ⟨p,hp⟩ := finite_disj A (equalNum ())
    exact ⟨p,fun x => by simp [hp,equalNum_iff,one,eq_comm]⟩
  have hq (E : Finset (ℕ × ℕ)) : ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y)∈E := by
    obtain ⟨q,hq⟩ := finite_disj E (fun z => .conj (equalNum false z.1) (equalNum true z.2))
    exact ⟨q,fun x y => by simp [hq,Formula.Holds,equalNum_iff,two,Prod.exists,eq_comm]⟩
  refine ⟨hp,hq,?_⟩
  intro n R
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun z => R z.1 z.2
  let E := S.image fun z => (z.1.val,z.2.val)
  obtain ⟨q,h⟩ := hq E
  refine ⟨.ltNum () n,q,fun x => Iff.rfl,fun i j => (h _ _).trans ?_⟩
  simp [E,S,Finset.mem_image,Prod.exists,Fin.val_inj]
