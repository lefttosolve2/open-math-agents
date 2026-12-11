import ProfileFinite
open Set Matrix
namespace TriLower.PartitionProfile

/-- A rational solution of the edge and tile equations recovers the exact signed widths. -/
theorem rational_certificate {n : ℕ} (P : PartitionProfile n) :
    ∃ (q : Fin n → ℚ) (x : Fin 3 → Option (Fin n) → ℚ),
      (∀ i l,(∑ v,if P.tag i v=l then q v else 0)=if l=none then 1 else 0) ∧
      (∀ v, q v+∑ i,x i (P.tag i v)=1) ∧ (∀ v, P.p v=(q v : ℝ)) := by
  classical
  obtain ⟨F,hF⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ)≠0)
  let q (v : Fin n) := F (P.p v)
  let x (i : Fin 3) (l : Option (Fin n)) := F (P.height i l)
  have edge (i l) : (∑ v,if P.tag i v=l then q v else 0) = if l=none then 1 else 0 := by
    have H := congrArg F (P.at_level i l)
    simpa [q,map_sum,apply_ite F,hF] using H
  have tile (v) : q v + ∑ i,x i (P.tag i v)=1 := by
    have H := congrArg F (P.at_tile v)
    simpa [q,x,map_sum,hF] using H
  refine ⟨q,x,edge,tile,?_⟩
  let Q (v : Fin n) : ℝ := q v
  let X (row : Fin 3 × Option (Fin n)) : ℝ := x row.1 row.2
  have e : incidence P.tag *ᵥ Q = rhs := by
    funext row
    obtain ⟨i,l⟩ := row
    change (∑ v,(if P.tag i v=l then (1:ℝ) else 0)*Q v)=if l=none then 1 else 0
    simp only [ite_mul,one_mul,zero_mul,Q]
    have H := congrArg (fun t : ℚ => (t : ℝ)) (edge i l)
    simpa only [Rat.cast_sum,apply_ite (fun t : ℚ => (t : ℝ)),Rat.cast_zero,Rat.cast_one] using H
  have t : Q + (incidence P.tag)ᵀ *ᵥ X = fun _ => 1 := by
    funext v
    change Q v+(∑ row : Fin 3 × Option (Fin n),(if P.tag row.1 v=row.2 then (1:ℝ) else 0)*X row)=1
    rw [Fintype.sum_prod_type]
    simp only [X,Q,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact_mod_cast tile v
  exact congrFun (certified_widths e t P rfl)

/-- One positive integer denominator works for every normalized width in all profiles of a fixed order. -/
theorem uniform_integer_grid (n : ℕ) :
    ∃ d : ℕ, 0<d ∧ ∀ P : PartitionProfile n, ∀ v, ∃ z : ℤ, (d : ℝ)*P.p v=z := by
  classical
  let W := range (p (n:=n))
  let := (finite_width_vectors n).fintype
  have ex (v : W) (i : Fin n) : ∃ q : ℚ, v.val i=(q:ℝ) := by
    obtain ⟨P,hP⟩ := v.property
    obtain ⟨q,_,_,_,e⟩ := P.rational_certificate
    exact ⟨q i,hP ▸ e i⟩
  choose q eq using ex
  let d : ℕ := ∏ pair : W × Fin n, (q pair.1 pair.2).den
  have pos : 0<d := Finset.prod_pos fun pair _ => (q pair.1 pair.2).pos
  refine ⟨d,pos,?_⟩
  intro P i
  let v : W := ⟨P.p,⟨P,rfl⟩⟩
  obtain ⟨m,hm⟩ : (q v i).den ∣ d := Finset.dvd_prod_of_mem (fun pair : W × Fin n => (q pair.1 pair.2).den) (Finset.mem_univ (v,i))
  refine ⟨m*(q v i).num,?_⟩
  have h : P.p i = (q v i : ℝ) := eq v i
  rw [h,hm]
  have he := congrArg (fun t : ℚ => (t : ℝ)) (q v i).num_div_den
  push_cast at he ⊢
  have nz : ((q v i).den : ℝ)≠0 := by exact_mod_cast (q v i).den_nz
  rw [div_eq_iff nz] at he
  linarith only [congrArg (fun z : ℝ => (m : ℝ)*z) he]

end TriLower.PartitionProfile
