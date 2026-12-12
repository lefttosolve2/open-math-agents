import OMAStatements.S_mo_364681
import Mathlib.Tactic.Ring

open Set

theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  rintro X _ A B H crit a b ab top ⟨h,hh,ha,hb⟩ affine max strict flow
  let u := fun x => a + (b-a)*h x
  have hu : u ∈ H := affine h hh _ _
  have ua (x) (hx : x ∈ A) : u x = a := by simp [u,ha x hx]
  have ub (x) (hx : x ∈ B) : u x = b := by simp [u,hb x hx]
  refine ⟨u,hu,ua,ub,?_,?_⟩
  · intro v hv va vb
    have same (x) (hx : x ∈ A ∪ B) : v x = u x := by
      rcases hx with l|r
      · rw [va x l,ua x l]
      · rw [vb x r,ub x r]
    funext x
    exact le_antisymm (max v hv u hu (fun z hz => (same z hz).le) x)
      (max u hu v hv (fun z hz => (same z hz).ge) x)
  obtain ⟨inside,edge⟩ := strict u hu ua ub
  by_contra! no
  obtain ⟨F,law⟩ := flow u hu ua ub (fun x => by
    by_cases e : x ∈ A ∪ B
    · exact edge x e
    · exact no x e)
  let t := b-a
  have plus (x : A) : u x + t = b := by rw [ua _ x.property]; unfold t; ring
  have minus (x : B) : u x + -t = a := by rw [ub _ x.property]; unfold t; ring
  have fwd (x : A) := (law t).2 x (by rw [plus];exact ab.le) (plus x).le
  have back (x : B) := (law (-t)).2 x (minus x).ge (by rw [minus];exact ab.le)
  have toB (x) (e : u x = b) : x ∈ B := by
    by_contra bad
    by_cases m : x ∈ A
    · exact ab.ne ((ua _ m).symm.trans e)
    · exact (inside x (by simp [bad,m])).2.ne e
  have toA (x) (e : u x = a) : x ∈ A := by
    by_contra bad
    by_cases m : x ∈ B
    · exact ab.ne (e.symm.trans (ub _ m))
    · exact (inside x (by simp [bad,m])).1.ne e.symm
  refine top.false ?_
  exact {
    toFun := fun x => ⟨F t x, toB _ ((fwd x).1.trans (plus x))⟩
    invFun := fun x => ⟨F (-t) x, toA _ ((back x).1.trans (minus x))⟩
    left_inv := fun x => Subtype.ext (fwd x).2
    right_inv := fun x => Subtype.ext (by simpa using (back x).2)
    continuous_toFun := Continuous.subtype_mk ((law t).1.comp_continuous
      (continuous_subtype_val (p := fun x => x ∈ A)) (fun x => ⟨ab.le.trans (plus x).ge,(plus x).le⟩)) _
    continuous_invFun := Continuous.subtype_mk ((law (-t)).1.comp_continuous
      (continuous_subtype_val (p := fun x => x ∈ B)) (fun x => ⟨(minus x).ge, (minus x).le.trans ab.le⟩)) _ }
