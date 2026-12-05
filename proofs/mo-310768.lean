import OMAStatements.S_mo_310768
import Mathlib
open OMA.S_mo_310768
open scoped ContDiff Manifold
 theorem OMA.solution : type_of% @OMA.S_mo_310768.main := by
  intro E M P _ _ _ _ _ _ _ _ _ _ _ G H gs hs a b L R la lb ra rb comm ltor rtor
  classical
  let m : M := Classical.arbitrary M
  obtain ⟨p,hp⟩ := a.onto m
  obtain ⟨s,⟨sp,sa⟩,_⟩ := a.cov.existsUnique_continuousMap_lifts (ContinuousMap.id M) (a.map p) p rfl
  obtain ⟨t,⟨tp,tb⟩,_⟩ := b.cov.existsUnique_continuousMap_lifts (ContinuousMap.id M) (b.map p) p rfl
  have A (x : M) : a.map (s x) = x := congrFun sa x
  have B (x : M) : b.map (t x) = x := congrFun tb x
  let f := b.map.comp s
  let j := a.map.comp t
  have X : (t.comp f : M → P) = s := b.cov.eq_of_comp_eq (t.comp f).continuous s.continuous (funext fun x => B (f x)) (a.map p) (by change t (b.map (s (a.map p))) = s (a.map p); rw [sp,tp])
  have Y : (s.comp j : M → P) = t := a.cov.eq_of_comp_eq (s.comp j).continuous t.continuous (funext fun x => A (j x)) (b.map p) (by change s (a.map (t (b.map p))) = t (b.map p); rw [tp,sp])
  let F : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞ := { toFun := f, invFun := j, left_inv := fun x => (congrArg a.map (congrFun X x)).trans (A x), right_inv := fun x => (congrArg b.map (congrFun Y x)).trans (B x), contMDiff_toFun := b.smooth.comp (a.detect s (by rw [sa]; exact contMDiff_id)), contMDiff_invFun := a.smooth.comp (b.detect t (by rw [tb]; exact contMDiff_id)) }
  refine ⟨F, fun k => ⟨?_,?_⟩⟩
  · intro hk
    let h : H := ⟨k,hk⟩
    obtain ⟨g,hg,_⟩ := ltor (R h p) (t (k (b.map p))) (by rw [rb,B])
    have e : (fun x => L g (R h (t x))) = fun x => t (k x) := b.cov.eq_of_comp_eq ((L g).continuous.comp ((R h).continuous.comp t.continuous)) (t.continuous.comp (hs h).continuous) (funext fun x => by simp only [Function.comp_apply,lb,rb,B]; rfl) (b.map p) (by change L g (R h (t (b.map p))) = _; rw [tp]; exact hg)
    have eq : F.toEquiv.trans (k.trans F.toEquiv.symm) = g.val := by
      ext x
      change a.map (t (k (f x))) = g.val x
      have z := congrFun e (f x)
      change L g (R h (t (f x))) = t (k (f x)) at z
      rw [← z,la,ra]; exact congrArg g.val ((congrArg a.map (congrFun X x)).trans (A x))
    rw [eq]; exact g.property
  · intro hk
    let g : G := ⟨_,hk⟩
    obtain ⟨h,hh,_⟩ := rtor (L g p) (s (g.val (a.map p))) (by rw [la,A])
    have e : (fun x => R h (L g (s x))) = fun x => s (g.val x) := a.cov.eq_of_comp_eq ((R h).continuous.comp ((L g).continuous.comp s.continuous)) (s.continuous.comp (gs g).continuous) (funext fun x => by simp only [Function.comp_apply,ra,la,A]) (a.map p) (by change R h (L g (s (a.map p))) = _; rw [sp]; exact hh)
    have eq : k = h.val := by
      ext y
      have z := congrArg b.map (congrFun e (F.symm y))
      change b.map (R h (L g (s (F.symm y)))) = F (F.symm (k (F (F.symm y)))) at z
      rw [rb,lb,F.apply_symm_apply,F.apply_symm_apply] at z
      change h.val (F (F.symm y)) = k y at z
      rw [F.apply_symm_apply] at z
      exact z.symm
    rw [eq]; exact h.property
