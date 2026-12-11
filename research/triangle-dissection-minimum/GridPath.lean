import ProfileTile
open Set
namespace TriLower

/-- Every exterior-free component of coordinate levels would have a highest
off-grid base. Its signed balance supplies a higher off-grid apex and base. -/
theorem integral_levels_of_balances {n : ℕ} (a p : Fin n → ℝ) (D : ℕ)
    (widths : ∀ v,∃ z : ℤ,(D:ℝ)*p v=z) (nz : ∀ v,p v≠0)
    (edge : ∀ h,(∑ v,if a v=h then p v else 0)=if h=0 then 1 else 0)
    (slope : ∀ h,(∑ v,if a v+p v=h then (1:ℝ) else 0)-(∑ v,if a v=h then (1:ℝ) else 0)
      = (if 1=h then 1 else 0)-(if 0=h then 1 else 0)) : ∀ v,∃ z : ℤ,(D:ℝ)*a v=z := by
  classical
  let G (h : ℝ) := ∃ z : ℤ, (D:ℝ)*h=z
  have g0 : G 0 := ⟨0,by simp⟩
  have g1 : G 1 := ⟨D,by simp⟩
  have pos (w : Fin n) (h : a w≠0) : ∃ v, a v=a w ∧ 0<p v := by
    by_contra! no
    have non (j : Fin n) : (if a j=a w then p j else 0)≤0 := by split <;> simp_all
    have su := edge (a w)
    rw [if_neg h] at su
    have z := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => non j).mp su w (Finset.mem_univ _)
    exact nz w (by simpa using z)
  have tip (v : Fin n) (ne : a v+p v≠1) : ∃ j, a j=a v+p v := by
    by_contra! no
    have H := slope (a v+p v)
    simp only [no,if_false,Finset.sum_const_zero,sub_zero,if_neg ne.symm,zero_sub] at H
    have lt : 0<(∑ j,if a j+p j=a v+p v then (1:ℝ) else 0) :=
      Finset.sum_pos' (fun j _ => by split <;> norm_num) ⟨v,Finset.mem_univ _,by simp⟩
    split_ifs at H <;> linarith
  intro start
  change G (a start)
  by_contra bad
  let F := Finset.univ.filter fun v => ¬G (a v)
  obtain ⟨v,vm,high⟩ := F.exists_max_image a ⟨start,by simpa [F] using bad⟩
  have bv : ¬G (a v) := (Finset.mem_filter.mp vm).2
  obtain ⟨u,eq,up⟩ := pos v (fun h => bv (h ▸ g0))
  have bt : ¬G (a u+p u) := by
    rintro ⟨z,hz⟩
    obtain ⟨s,hs⟩ := widths u
    apply bv
    refine ⟨z-s,?_⟩
    rw [Int.cast_sub,←hz,←hs,←eq,mul_add]
    ring
  obtain ⟨j,je⟩ := tip u (fun h => bt (h ▸ g1))
  have jm : j∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,je ▸ bt⟩
  have H := high j jm
  linarith

end TriLower
