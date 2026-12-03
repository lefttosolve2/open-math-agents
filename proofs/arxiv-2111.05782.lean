import OMAStatements.S_arxiv_2111_05782

open Quiver OMA.S_arxiv_2111_05782

namespace OMA.X_arxiv_2111_05782

private theorem parity_comp {V : Type} [Quiver V]
    (e : ∀ {u v : V}, Quiver.Hom u v → ZMod 2) {x y z : V} (p : Path x y) (q : Path y z) :
    pathParity e (p.comp q) = pathParity e p+pathParity e q := by
  induction q with
  | nil => simp [Path.comp,pathParity]
  | cons q f ih => simp only [Path.comp_cons,pathParity,ih,add_assoc]

end OMA.X_arxiv_2111_05782

open OMA.X_arxiv_2111_05782

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main := by
  classical
  intro V _ source sink e₁ e₂ reach
  let d {x y : V} (p : Path x y) := pathParity e₂ p-pathParity e₁ p
  have hcomp {x y z : V} (p : Path x y) (q : Path y z) : d (p.comp q) = d p+d q := by
    simp only [d,parity_comp]
    abel
  have hstep {x y z : V} (p : Path x y) (a : Quiver.Hom y z) :
      d (p.cons a) = d p+(e₂ a-e₁ a) := by
    simp only [d,pathParity]
    abel
  have ha (a : ZMod 2) : a+a = 0 := CharTwo.add_self_eq_zero a
  constructor
  · rintro ⟨η,hzero,hedge⟩
    have hp {x y : V} (p : Path x y) : d p = η x+η y := by
      induction p with
      | nil => simp [d,pathParity,ha]
      | @cons y z p a ih =>
        rw [hstep,ih,hedge]
        linear_combination ha (η y)
    refine ⟨?_,?_⟩
    · intro x y hx hy p
      apply Eq.symm
      apply sub_eq_zero.mp
      exact (hp p).trans (by simp [hzero x (Or.inl hx),hzero y (Or.inr hy)])
    · intro x p
      exact (sub_eq_zero.mp ((hp p).trans (ha _))).symm
  · rintro ⟨hbound,hcycle⟩
    let From (v : V) := ∃ s, source s ∧ Nonempty (Path s v)
    let To (v : V) := ∃ t, sink t ∧ Nonempty (Path v t)
    let p (v : V) (h : From v) : Path h.choose v := h.choose_spec.2.some
    let η (v : V) := if h : From v ∧ To v then d (p v h.1) else 0
    have hη {x v : V} (hx : source x) (q : Path x v) (ht : To v) : η v = d q := by
      have hf : From v ∧ To v := ⟨⟨x,hx,⟨q⟩⟩,ht⟩
      obtain ⟨t,ht,⟨r⟩⟩ := ht
      have h₁ : d (q.comp r) = 0 := sub_eq_zero.mpr (hbound x t hx ht _).symm
      have h₂ : d ((p v hf.1).comp r) = 0 :=
        sub_eq_zero.mpr (hbound _ t hf.1.choose_spec.1 ht _).symm
      rw [hcomp] at h₁ h₂
      simp only [η,dif_pos hf]
      exact add_right_cancel (h₂.trans h₁.symm)
    refine ⟨η,?_,?_⟩
    · intro v h
      by_cases hv : From v ∧ To v
      · rcases h with h | h
        · simpa [d,pathParity] using hη h (Path.nil : Path v v) hv.2
        · rw [hη hv.1.choose_spec.1 (p v hv.1) hv.2]
          exact sub_eq_zero.mpr (hbound _ v hv.1.choose_spec.1 h _).symm
      · simp [η,hv]
    · intro u v e
      obtain ⟨s,t,hs,ht,⟨q⟩,⟨r⟩⟩ := reach u v e
      have hu : To u := ⟨t,ht,⟨(Path.nil.cons e).comp r⟩⟩
      have hv : To v := ⟨t,ht,⟨r⟩⟩
      rw [hη hs q hu,hη hs (q.cons e) hv,hstep]
      linear_combination -(ha (d q))
