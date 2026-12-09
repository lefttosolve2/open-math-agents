import AxisRowDegrees
import CompatibleRows
namespace TriLower.OrderedAxisRow
variable {D : ℕ} {w : Fin 14 → ℤ}

private theorem min_out (R : OrderedAxisRow D w) (pd : 0<D) {u} (ns : u≠R.sink) :
    2≤(Finset.univ.filter (fun v=>R.tail v=u)).card := by
  by_cases hs : u=R.source
  · exact hs ▸ R.sourceOut
  obtain ⟨a,⟨x,xt,xh⟩,lt⟩ := R.ascend pd ns
  obtain ⟨b,⟨y,yt,yh⟩,gt⟩ := R.descend hs ns
  have ne : x≠y := by intro eq; subst y; omega
  have inc : {x,y} ⊆ Finset.univ.filter (fun v=>R.tail v=u) := by
    simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro xt yt
  simpa [ne] using Finset.card_le_card inc

theorem six_two_out (R : OrderedAxisRow D w) (pd : 0<D) (six : R.r=6) {u} (ns : u≠R.sink) :
    (Finset.univ.filter (fun v=>R.tail v=u)).card=2 := by
  let U := Finset.univ.erase R.sink
  let d (x : Fin (R.r+2)) := (Finset.univ.filter (fun v=>R.tail v=x)).card
  have lb (x) (hx : x∈U) : 2≤d x := R.min_out pd (Finset.mem_erase.mp hx).1
  have min := R.min_out pd ns
  by_contra bad
  have strict : 2<d u := by dsimp [d]; omega
  have H := Finset.sum_lt_sum lb ⟨u,Finset.mem_erase.mpr ⟨ns,Finset.mem_univ _⟩,strict⟩
  have c : U.card=7 := by simp [U,six]
  have total := Finset.card_le_univ (Finset.univ.filter (fun v=>R.tail v∈U))
  simp only [Fintype.card_fin] at total
  simp only [d,Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_const,smul_eq_mul,c] at H
  omega

theorem six_pair (R : OrderedAxisRow D w) (pd : 0<D) (six : R.r=6) {v} (ns : R.tail v≠R.source) :
    ∃ y,R.tail y=R.tail v ∧ w y= -w v := by
  let U := Finset.univ.filter (fun e=>R.tail e=R.tail v)
  obtain ⟨a,b,ne,h⟩ := Finset.card_eq_two.mp (R.six_two_out pd six (R.sinkOut v))
  have sum : ∑ e∈U,w e=0 := by simpa only [U,Finset.sum_filter,if_neg ns] using R.edge (R.tail v)
  change U={a,b} at h
  rw [h,Finset.sum_pair ne] at sum
  have vm : v∈U := by simp [U]
  have ins : ∀ e∈({a,b}:Finset _), R.tail e=R.tail v := fun e he=>(Finset.mem_filter.mp (h ▸ he : e∈U)).2
  rw [h,Finset.mem_insert,Finset.mem_singleton] at vm
  rcases vm with rfl|rfl
  · exact ⟨b,ins b (by simp),by omega⟩
  · exact ⟨a,ins a (by simp),by omega⟩

theorem source_positive (R : OrderedAxisRow D w) {v} (hs : R.tail v=R.source) : 0<w v := by
  have lt := lt_of_le_of_ne (R.lowest (R.head v)) (fun e=>R.loopless v (hs.trans e))
  have hh := R.height.strictMono lt
  rw [←hs] at hh
  have := R.width v
  omega

theorem six_unpaired (R : OrderedAxisRow D w) (pd : 0<D) (six : R.r=6) (inj : Function.Injective w) (v) :
    (¬∃ y,w y= -w v) ↔ R.tail v=R.source := by
  constructor
  · exact fun hp => by by_contra ns; obtain ⟨_,_,ye⟩ := R.six_pair pd six ns; exact hp ⟨_,ye⟩
  · rintro hs ⟨y,hy⟩
    have pos := R.source_positive hs
    have ns : R.tail y≠R.source := by intro he; have := R.source_positive he; omega
    obtain ⟨z,ht,eq⟩ := R.six_pair pd six ns
    have e : z=v := inj (by omega)
    exact ns ((e ▸ ht).symm.trans hs)

end TriLower.OrderedAxisRow
