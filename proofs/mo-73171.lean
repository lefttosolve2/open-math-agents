import OMAStatements.S_mo_73171
import Mathlib
open TopologicalSpace OMA.S_mo_73171
private theorem obstruct {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) (x z : X) (hne : x ≠ z) (eq : f x = f z) : Fails f := by
  obtain ⟨S,T,hs,ht,hx,hz,hst⟩ := t2_separation hne
  let V : Opens X := ⟨S,hs⟩
  let W : Opens X := ⟨T,ht⟩
  let a : Rep f V := ⟨⊤, fun _ _ => trivial, fun _ => 0⟩
  let b : Rep f W := ⟨⊤, fun _ _ => trivial, fun _ => 1⟩
  refine ⟨hf,V,W,a,b,⟨⊥, ?_, bot_le, bot_le, fun y => False.elim y.property⟩, ?_⟩
  · rintro u ⟨hu,hv⟩
    exact False.elim (Set.disjoint_left.mp hst hu hv)
  · rintro ⟨c, ⟨N, hn, hc, ha, he⟩, M, hm, hd, hb, hg⟩
    have e := he ⟨f x, hn x hx⟩
    have g := hg ⟨f x, eq.symm ▸ hm z hz⟩
    change c.val ⟨f x, _⟩ = 0 at e
    change c.val ⟨f x, _⟩ = 1 at g
    omega

theorem OMA.solution : type_of% @OMA.S_mo_73171.main := by
  constructor
  · exact obstruct _ (by fun_prop) (-1) 1 (by norm_num) (by norm_num)
  · exact obstruct _ continuous_fst (0, (0 : ℝ)) (0, 1) (by simp) rfl
