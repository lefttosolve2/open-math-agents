import OMAStatements.S_mo_488374
import Mathlib.Tactic

open OMA.S_mo_488374

namespace OMA.P_mo_488374

theorem elim_base (f p : ExtForm) (hf : IsBase f) :
    IsBase (elimDef f p) := by
  induction p <;> simp_all [elimDef, IsBase]

theorem elim_fix (f p : ExtForm) (hp : IsBase p) :
    elimDef f p = p := by
  induction p <;> simp_all [elimDef, IsBase]

theorem elim_twice (f p : ExtForm) (hf : IsBase f) :
    elimDef f (elimDef f p) = elimDef f p :=
  elim_fix f _ (elim_base f p hf)

theorem elim_rank (f p : ExtForm) :
    qRank (elimDef f p) ≤ qRank p + qRank f := by
  induction p <;> simp only [elimDef, qRank] at * <;> omega

theorem iter_base (n : Nat) : IsBase (iterQuant n (.atom 0)) := by
  induction n <;> simp_all [iterQuant, IsBase]

theorem iter_rank (n : Nat) : qRank (iterQuant n (.atom 0)) = n := by
  induction n <;> simp_all [iterQuant, qRank]

theorem full_amb : IsAmbivalent FullComp := by
  intro f p hf hp
  trivial

theorem bounded_not_amb (k : Nat) : ¬ IsAmbivalent (BoundedComp k) := by
  intro ha
  have h := ha (iterQuant (k+1) (.atom 0)) .defRel
    (iter_base (k+1)) (Nat.zero_le k)
  change qRank (iterQuant (k+1) (.atom 0)) ≤ k at h
  rw [iter_rank] at h
  omega

def AdmSent (A : ExtForm → Prop) : MetaSent → Prop
  | .comp p => A p
  | .taut => True
  | .bot => False

theorem ext_adm (A : ExtForm → Prop) (f : ExtForm)
    (ha : IsAmbivalent A) (hf : IsBase f)
    {s : MetaSent} (h : ExtProv A f s) : AdmSent A s := by
  induction h with
  | ofTaut => trivial
  | ofComp hp => exact hp
  | ofElim _ ih => exact ha f _ hf ih

theorem transfer (A : ExtForm → Prop) (f : ExtForm)
    (ha : IsAmbivalent A) (hf : IsBase f) :
    IsConservativeExt A f := by
  intro s hs he
  have h := ext_adm A f ha hf he
  cases s with
  | taut => exact BaseProv.ofTaut
  | bot => exact False.elim h
  | comp p => exact BaseProv.ofComp hs h

theorem base_bot (A : ExtForm → Prop) : ¬ BaseProv A .bot := by
  intro h
  cases h

theorem ext_bot (A : ExtForm → Prop) (f : ExtForm) :
    ¬ ExtProv A f .bot := by
  intro h
  cases h

theorem bounded_ext (k : Nat) :
    ExtProv (BoundedComp k) (iterQuant (k+1) (.atom 0))
      (.comp (iterQuant (k+1) (.atom 0))) := by
  exact ExtProv.ofElim (ψ := .defRel) (ExtProv.ofComp (Nat.zero_le k))

theorem bounded_not_base (k : Nat) :
    ¬ BaseProv (BoundedComp k) (.comp (iterQuant (k+1) (.atom 0))) := by
  intro h
  cases h with
  | ofComp hb ha =>
    change qRank (iterQuant (k+1) (.atom 0)) ≤ k at ha
    rw [iter_rank] at ha
    omega

theorem bounded_not_cons (k : Nat) :
    ¬ IsConservativeExt (BoundedComp k) (iterQuant (k+1) (.atom 0)) := by
  intro h
  exact bounded_not_base k (h _ (iter_base (k+1)) (bounded_ext k))

end OMA.P_mo_488374

open OMA.P_mo_488374

theorem OMA.solution : type_of% @OMA.S_mo_488374.main := by
  refine ⟨⟨elim_base, elim_fix, elim_twice, elim_rank⟩,
    ⟨full_amb, bounded_not_amb⟩, transfer, ?_, ?_⟩
  · exact ⟨BaseProv.ofTaut, base_bot _, ext_bot _ _,
      transfer FullComp _ full_amb (iter_base 1)⟩
  · intro k
    exact ⟨BaseProv.ofTaut, base_bot _, iter_base (k+1),
      bounded_ext k, bounded_not_base k, bounded_not_cons k⟩
