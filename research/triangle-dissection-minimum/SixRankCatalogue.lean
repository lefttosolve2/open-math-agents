import AxisCatalogueData
import AxisRowDegrees
namespace TriLower
set_option maxRecDepth 20000 in
private theorem low_row_data : (axisCatalog 14).all (fun r=>
    decide (6<r.base.toFinset.card) || decide (2<(r.width.filter (fun x=>decide (-x∉r.width))).length))=true := by
  decide +kernel

theorem low_row_many_unpaired {x : AxisRow} (mem : x∈axisCatalog 14) (low : x.base.toFinset.card≤6) :
    2<(x.width.filter (fun u=>decide (-u∉x.width))).length := by
  have h := List.all_eq_true.mp low_row_data x mem
  simpa [not_lt_of_ge low] using h

theorem base_count_le {n D d : ℕ} {w a : Fin n→ℤ} (R : OrderedAxisRow D w)
    (pos : 0<D) (base : ∀ v,(d:ℤ)*R.height (R.tail v)=(D:ℤ)*a v) :
    (List.ofFn a).toFinset.card≤R.r+1 := by
  classical
  let U := Finset.univ.erase R.sink
  let f (u : Fin (R.r+2)) := ((d:ℤ)*R.height u) / (D:ℤ)
  have pD : (D:ℤ)≠0 := by exact_mod_cast pos.ne'
  have val (v) : f (R.tail v)=a v := by
    change ((d:ℤ)*R.height (R.tail v))/(D:ℤ)=a v
    rw [base]
    exact Int.mul_ediv_cancel_left _ pD
  have inc : (List.ofFn a).toFinset ⊆ U.image f := by
    intro x hx
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_image.mpr ⟨R.tail v,Finset.mem_erase.mpr ⟨R.sinkOut v,Finset.mem_univ _⟩,val v⟩
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (by simp [U]))

end TriLower
