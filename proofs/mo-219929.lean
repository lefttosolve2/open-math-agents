import OMAStatements.S_mo_219929

open OMA.S_mo_219929

namespace OMA.P_mo_219929

theorem idt {R : Type} {T G : Set (Formula R)} (p : Formula R) : Derives T G (.imp p p) :=
  Derives.mp (Derives.mp (Derives.s p (.imp p p) p) (Derives.k p (.imp p p))) (Derives.k p p)

theorem weak1 {R : Type} {T G : Set (Formula R)} {p q : Formula R} (h : Derives T G q) :
    Derives T G (.imp p q) :=
  Derives.mp (Derives.k q p) h

theorem ded {R : Type} {T G : Set (Formula R)} {p q : Formula R}
    (h : Derives T (insert p G) q) : Derives T G (.imp p q) := by
  induction h with
  | @hyp r hm =>
    rcases (Set.mem_insert_iff.mp hm) with rfl | hm
    · exact idt _
    · exact weak1 (Derives.hyp hm)
  | ax hm => exact weak1 (Derives.ax hm)
  | k a b => exact weak1 (Derives.k a b)
  | s a b c => exact weak1 (Derives.s a b c)
  | classicalCases a b => exact weak1 (Derives.classicalCases a b)
  | allImp x a b hx => exact weak1 (Derives.allImp x a b hx)
  | exImp x a b hx => exact weak1 (Derives.exImp x a b hx)
  | mp _ _ ih1 ih2 => exact Derives.mp (Derives.mp (Derives.s _ _ _) ih1) ih2
  | @gen x r hf _ ih =>
    have hp : x ∉ p.fv := hf p (Set.mem_insert _ _)
    have hG : Fresh x G := fun r hr => hf r (Set.mem_insert_of_mem _ hr)
    exact Derives.mp (Derives.allImp _ _ _ hp) (Derives.gen hG ih)

end OMA.P_mo_219929

theorem OMA.solution : type_of% @OMA.S_mo_219929.main := by
  intro R T G p q
  refine ⟨fun h1 h2 => ?_, fun x hx hq hex h => ?_⟩
  · exact Derives.mp (Derives.mp (Derives.classicalCases p q) (OMA.P_mo_219929.ded h1))
      (OMA.P_mo_219929.ded h2)
  · exact Derives.mp (Derives.mp (Derives.exImp x p q hq)
      (Derives.gen hx (OMA.P_mo_219929.ded h))) hex
