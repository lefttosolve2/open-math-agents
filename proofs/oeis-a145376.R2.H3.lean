import OMAReductions.R_oeis_a145376_R2

namespace TriangularWindow
open OMA.S_oeis_a145376
private def tri (t : ℕ) := t*(t+1)/2
private theorem twice (t : ℕ) : tri t*2=t*(t+1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one t)
private theorem mono : Monotone tri := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
private theorem succ (t : ℕ) : tri (t+1)=tri t+(t+1) := by nlinarith only [twice t,twice (t+1)]

private theorem nearest (x s t : ℕ) (eq : tri s = x + tri t) (small : tri t < s) :
    IsTriangular (triCeil x - x) := by
  have witness : tri s ∈ {v : ℕ | IsTriangular v ∧ x ≤ v} := ⟨⟨s,rfl⟩,by omega⟩
  have le : triCeil x ≤ tri s := Nat.sInf_le witness
  have mem := Nat.sInf_mem (show {v : ℕ | IsTriangular v ∧ x ≤ v}.Nonempty from ⟨_,witness⟩)
  change IsTriangular (triCeil x) ∧ x ≤ triCeil x at mem
  obtain ⟨⟨j,hj⟩,jx⟩ := mem
  change triCeil x=tri j at hj
  have sj : s≤j := by
    by_contra! h
    cases s with
    | zero => omega
    | succ v => have ord := mono (show j≤v by omega); rw [succ] at eq; omega
  have ge := mono sj
  exact ⟨t,show triCeil x-x=tri t by omega⟩

/-- The window conclusion holds for arbitrary positive q and odd P, using the factor
pair P and 2q to construct the two triangular indices. -/
private theorem window (b q : ℕ) (hq : 0<q)
    (lo : ((2*b+1)-(2*q+2))^2 < 16*q+1)
    (hi : (2*q-(2*b+1+2))^2 < 8*(2*b+1)+1) : IsTriangular (triCeil (q*(2*b+1))-q*(2*b+1)) := by
  rcases le_or_gt q b with h | h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    apply nearest _ (q+t+q) t
    · nlinarith only [twice (q+t+q),twice t]
    · cases t with
      | zero => simp [tri]; omega
      | succ u =>
        rw [show 2*(q+(u+1))+1-(2*q+2)=2*u+1 by omega] at lo
        nlinarith only [lo,twice (u+1)]
  · obtain ⟨t,eq⟩ : ∃ t, q=b+(t+1) := ⟨q-b-1,by omega⟩
    subst q
    apply nearest _ (b+(b+(t+1))) t
    · nlinarith only [twice (b+(b+(t+1))),twice t]
    · cases t with
      | zero => simp [tri]
      | succ u =>
        rw [show 2*(b+(u+1+1))-(2*b+1+2)=2*u+1 by omega] at hi
        nlinarith only [hi,twice (u+1)]

end TriangularWindow

theorem OMA.solution : OMA.R_oeis_a145376_R2.H3 := by
  intro P q hP lower hq lo hi
  obtain ⟨b,hb⟩ := hP.odd_of_ne_two (by omega)
  rw [hb] at lo hi ⊢
  exact TriangularWindow.window b q hq.pos lo hi
