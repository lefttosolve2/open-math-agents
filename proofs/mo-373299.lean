import OMAStatements.S_mo_373299
import Mathlib

open OMA.S_mo_373299

private lemma cover (a b c d e f g : Fin 6) : ¬ [a,b,c,d,e,f,g].Nodup := by
  intro h
  have hh := List.Nodup.length_le_card h
  simp at hh

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro p q r hp hq hr hpq _ hqr
    apply Finset.eq_univ_of_forall
    intro v
    simp only [step, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_contra! h
    have hi : Function.Injective q := Function.Involutive.injective (fun x => (hq x).1)
    have hp' := (hp 0).1
    have h0 := (hp 0).2
    have h1 := (hq 0).2
    have h2 := hpq 0
    have h3 := (hq (p 0)).2
    have h4 := (hr v).2
    have h5 := (hq v).2
    have h6 := hqr v
    apply cover 0 (p 0) (q 0) (q (p 0)) v (r v) (q v)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    dsimp [IsPM, step] at *
    grind
  · refine ⟨![1,0,3,2,5,4], ![2,4,0,5,1,3], ![3,5,4,0,2,1], ?_⟩
    unfold IsPM
    decide
