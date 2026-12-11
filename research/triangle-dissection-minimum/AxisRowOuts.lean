import AxisRowPaths
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

def outs (R : OrderedAxisRow D w) (u : Fin (R.r+2)) : Finset (Fin (R.r+2)) :=
  (Finset.univ.filter (fun e=>R.tail e=u)).image R.head

def fullRows (R : OrderedAxisRow D w) : List (List ℕ) :=
  List.ofFn (fun i => ((R.outs i).image Fin.val).sort)

theorem mem_outs (R : OrderedAxisRow D w) (u v : Fin (R.r+2)) : v ∈ R.outs u ↔ R.Arrow u v := by
  simp [outs,Arrow]

private theorem heads_inj (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    Set.InjOn R.head (Finset.univ.filter (fun e=>R.tail e=u)) := by
  intro a ha b hb eq
  exact R.simple (Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm) eq)

theorem outs_card (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    (R.outs u).card=(Finset.univ.filter (fun e=>R.tail e=u)).card := Finset.card_image_of_injOn (R.heads_inj u)

theorem neighbor_balance (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    ∑ v∈R.outs u,(R.height v-R.height u)=if u=R.source then (D:ℤ) else 0 := by
  rw [outs,Finset.sum_image (R.heads_inj u)]
  calc
    _ = ∑ e∈Finset.univ.filter (fun e=>R.tail e=u),w e := Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2 ▸ R.width e)
    _ = _ := by simpa [Finset.sum_filter] using R.edge u

end TriLower.OrderedAxisRow
