import HeightCertificate
import AxisRowOuts
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

theorem list_harmonic_certificate (R : OrderedAxisRow D w) (hD : 0<D) (q : List ℤ)
    (start : q[0]?.getD 0=0)
    (rows : ∀ k, k<R.r → ((R.fullRows[k+1]?.getD []).map
        (fun j=>q[j]?.getD 0-q[k+1]?.getD 0)).sum=0) :
    ∀ i : Fin (R.r+2), q[R.r+1]?.getD 0*R.height i=(D:ℤ)*q[i.val]?.getD 0 := by
  classical
  let Q (i : Fin (R.r+2)) := q[i.val]?.getD 0
  let d := q[R.r+1]?.getD 0
  have s0 : R.source=0 := le_antisymm (R.lowest _) (Fin.zero_le _)
  have st : R.sink=Fin.last (R.r+1) := le_antisymm (Fin.le_last _) (R.highest _)
  have q0 : Q R.source=0 := by rw [s0]; exact start
  have qt : Q R.sink=d := by rw [st]; rfl
  have harm (i : Fin (R.r+2)) (ns : i≠R.source) (nt : i≠R.sink) : ∑ j∈R.outs i,(Q j-Q i)=0 := by
    rw [s0] at ns
    rw [st] at nt
    have lo : i.val≠0 := fun e=>ns (Fin.ext e)
    have hi : i.val≠R.r+1 := fun e=>nt (Fin.ext e)
    have lim := i.isLt
    have H := rows (i.val-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at H
    have rr : R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
      unfold fullRows
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    rw [rr] at H
    let f (j : ℕ) := q[j]?.getD 0-Q i
    have sum := ((((R.outs i).image Fin.val).sort_perm_toList (·≤·)).map f).sum_eq
    rw [Finset.sum_map_toList,Finset.sum_image (fun a _ b _ h=>Fin.ext h)] at sum
    exact sum ▸ H
  have h := harmonic_height_unique R.outs R.source R.sink
    (fun i => (d:ℝ)*(R.height i:ℝ)) (fun i=>(D:ℝ)*(Q i:ℝ))
    (by simp [R.atSource,q0]) (by simp [R.atSink,qt,mul_comm])
    (fun i _ nt => by obtain ⟨j,hr,ij⟩ := R.ascend hD nt; exact ⟨j,(R.mem_outs _ _).mpr hr,ij⟩) (by
      intro i ns _
      have H := R.neighbor_balance i
      rw [if_neg ns] at H
      have HH : (∑ j∈R.outs i,((R.height j:ℝ)-(R.height i:ℝ)))=0 := by exact_mod_cast H
      simp_rw [←mul_sub,←Finset.mul_sum,HH,mul_zero]) (by
      intro i ns nt
      have HH : (∑ j∈R.outs i,((Q j:ℝ)-(Q i:ℝ)))=0 := by exact_mod_cast harm i ns nt
      simp_rw [←mul_sub,←Finset.mul_sum,HH,mul_zero])
  intro i
  exact_mod_cast congrFun h i

end TriLower.OrderedAxisRow
