import OMAStatements.S_mo_361562
import Mathlib

/-!
# Proof of mo-361562

Proves that `{f : U | KalmarElementary f}` is the least unary function class
satisfying `KalmarClosure`: closure of `KalmarElementary` follows from
`E.subst` and pairing projections, and minimality follows by structural
induction on `E V f` via pullbacks `k : ℕ → X`.
-/

namespace OMA.P_mo_361562

open OMA.S_mo_361562

private lemma kalmarElementary_id : KalmarElementary id :=
  E.var (Set.mem_singleton id)

private lemma E_of_kalmarElementary {X : Type} {V : Set (X → ℕ)} {f : U} {g : X → ℕ}
    (hf : KalmarElementary f) (hg : E V g) : E V (f ∘ g) := by
  refine E.subst g hf ?_
  intro v hv
  rcases Set.mem_singleton_iff.mp hv with rfl
  exact hg

private lemma kalmarElementary_closure : KalmarClosure {f : U | KalmarElementary f} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact E.zero
  · exact kalmarElementary_id
  · exact E.succ kalmarElementary_id
  · exact E.fst kalmarElementary_id
  · exact E.snd kalmarElementary_id
  · intro f hf g hg
    exact E_of_kalmarElementary hf hg
  · intro f hf g hg
    exact E.add hf hg
  · intro f hf g hg
    exact E.sub hf hg
  · intro f hf g hg
    exact E.pair hf hg
  · intro f hf
    have hsub : E (ext ({id} : Set U)) (fun p : ℕ × ℕ => f (Nat.pair p.1.unpair.1 p.2)) := by
      refine E_of_kalmarElementary hf (E.pair (E.fst (E.var ?_)) (E.var ?_))
      · exact Set.mem_insert_of_mem _ ⟨id, Set.mem_singleton id, rfl⟩
      · exact Set.mem_insert Prod.snd _
    exact E.sum (E.snd kalmarElementary_id) hsub
  · intro f hf
    have hsub : E (ext ({id} : Set U)) (fun p : ℕ × ℕ => f (Nat.pair p.1.unpair.1 p.2)) := by
      refine E_of_kalmarElementary hf (E.pair (E.fst (E.var ?_)) (E.var ?_))
      · exact Set.mem_insert_of_mem _ ⟨id, Set.mem_singleton id, rfl⟩
      · exact Set.mem_insert Prod.snd _
    exact E.prod (E.snd kalmarElementary_id) hsub

private lemma E_mem_closure {C : Set U} (hC : KalmarClosure C) :
    ∀ {X : Type} {V : Set (X → ℕ)} {f : X → ℕ}, E V f →
      ∀ k : ℕ → X, (∀ v ∈ V, v ∘ k ∈ C) → f ∘ k ∈ C := by
  rcases hC with ⟨hzero, hid, hsucc, hfst, hsnd, hcomp, hadd, hsub, hpair, hsum, hprod⟩
  intro X V f h
  induction h with
  | var hv =>
      intro k hk
      exact hk _ hv
  | zero =>
      intro k _
      exact hzero
  | succ _ ih =>
      intro k hk
      exact hcomp Nat.succ hsucc _ (ih k hk)
  | add _ _ ihf ihg =>
      intro k hk
      exact hadd _ (ihf k hk) _ (ihg k hk)
  | sub _ _ ihf ihg =>
      intro k hk
      exact hsub _ (ihf k hk) _ (ihg k hk)
  | pair _ _ ihf ihg =>
      intro k hk
      exact hpair _ (ihf k hk) _ (ihg k hk)
  | fst _ ih =>
      intro k hk
      exact hcomp (fun x => x.unpair.1) hfst _ (ih k hk)
  | snd _ ih =>
      intro k hk
      exact hcomp (fun x => x.unpair.2) hsnd _ (ih k hk)
  | subst m _ _ ihf ihm =>
      intro k hk
      exact ihf (m ∘ k) fun v hv => ihm v hv k hk
  | sum _ _ ihb ihf =>
      intro k hk
      have hbody := ihf (fun n => (k n.unpair.1, n.unpair.2)) fun w hw => by
        rcases Set.mem_insert_iff.mp hw with rfl | ⟨v, hv, rfl⟩
        · exact hsnd
        · exact hcomp (v ∘ k) (hk v hv) _ hfst
      have hp := hpair id hid _ (ihb k hk)
      have hres := hcomp _ (hsum _ hbody) _ hp
      convert hres using 1
      ext n
      simp [Nat.unpair_pair]
  | prod _ _ ihb ihf =>
      intro k hk
      have hbody := ihf (fun n => (k n.unpair.1, n.unpair.2)) fun w hw => by
        rcases Set.mem_insert_iff.mp hw with rfl | ⟨v, hv, rfl⟩
        · exact hsnd
        · exact hcomp (v ∘ k) (hk v hv) _ hfst
      have hp := hpair id hid _ (ihb k hk)
      have hres := hcomp _ (hprod _ hbody) _ hp
      convert hres using 1
      ext n
      simp [Nat.unpair_pair]

theorem main_proof : IsLeast {C : Set U | KalmarClosure C} {f : U | KalmarElementary f} := by
  refine ⟨kalmarElementary_closure, fun C hC f hf => ?_⟩
  have hid : id ∈ C := hC.2.1
  have hk : ∀ v ∈ ({id} : Set U), v ∘ id ∈ C := by
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact hid
  exact E_mem_closure hC hf id hk

end OMA.P_mo_361562

theorem OMA.solution : type_of% @OMA.S_mo_361562.main := OMA.P_mo_361562.main_proof
