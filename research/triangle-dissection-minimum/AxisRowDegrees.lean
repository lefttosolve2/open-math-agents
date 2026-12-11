import AxisRowOuts
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

@[simp] theorem source_zero (R : OrderedAxisRow D w) : R.source=0 := le_antisymm (R.lowest 0) (Fin.zero_le _)
@[simp] theorem sink_last (R : OrderedAxisRow D w) : R.sink=Fin.last (R.r+1) :=
  Fin.le_antisymm (Fin.le_last _) (R.highest _)

theorem bounds_card (R : OrderedAxisRow D w) (pos : 0<D) : 2*R.r+2≤n := by
  classical
  let U := Finset.univ.erase R.sink
  have deg (u) (hu : u∈U) : 2≤(R.outs u).card := by
    have ns := (Finset.mem_erase.mp hu).1
    by_cases src : u=R.source
    · rw [src,R.outs_card]; exact R.sourceOut
    obtain ⟨a,ha,lt⟩ := R.ascend pos ns
    obtain ⟨c,hc,gt⟩ := R.descend src ns
    have ac : a≠c := by omega
    have inc : {a,c}⊆R.outs u := Finset.insert_subset ((R.mem_outs _ _).2 ha) (Finset.singleton_subset_iff.mpr ((R.mem_outs _ _).2 hc))
    have H := Finset.card_le_card inc
    simpa [ac] using H
  have H := Finset.sum_le_sum deg
  simp_rw [R.outs_card] at H
  rw [Finset.sum_card_fiberwise_eq_card_filter] at H
  have card : U.card=R.r+1 := by simp [U]
  have total := Finset.card_le_univ (Finset.univ.filter (fun e=>R.tail e∈U))
  simp only [Fintype.card_fin] at total
  simp [card] at H
  omega

theorem sink_from_top (R : OrderedAxisRow D w) (pos : 0<D) (u : Fin (R.r+2)) :
    R.sink∈R.outs u ↔ u.val=R.r := by
  obtain ⟨v,e,te,he,vs,vtop⟩ := R.last_incoming pos
  let top : Fin (R.r+2) := ⟨R.r,by omega⟩
  have ts : top≠R.sink := by rw [R.sink_last]; change ¬ (⟨R.r,_⟩:Fin (R.r+2))=Fin.last (R.r+1); intro H; have := congrArg Fin.val H; simp at this
  have vt : top≤v := vtop top ts
  have vt' : v=top := by
    apply Fin.ext
    change R.r≤v.val at vt
    have vv := v.isLt
    have non : v.val≠R.r+1 := by intro eq; apply vs; rw [R.sink_last]; exact Fin.ext eq
    change v.val=R.r
    omega
  constructor
  · intro hu
    obtain ⟨d,dt,dh⟩ := (R.mem_outs _ _).1 hu
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (R.sink_degree pos)
    have de : d=e := by
      have dm : d∈Finset.univ.filter (fun q=>R.head q=R.sink) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dh⟩
      have em : e∈Finset.univ.filter (fun q=>R.head q=R.sink) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [ha] at dm em
      exact (Finset.mem_singleton.mp dm).trans (Finset.mem_singleton.mp em).symm
    exact congrArg Fin.val (dt.symm.trans ((congrArg R.tail de).trans (te.trans vt')))
  · intro h
    have uv : u=v := by rw [vt']; exact Fin.ext h
    exact (R.mem_outs _ _).2 ⟨e,te.trans uv.symm,he⟩

theorem two_interior (R : OrderedAxisRow D w) (pos : 0<D) : 2≤R.r := by
  classical
  have inc : R.outs R.source ⊆ Finset.univ.erase R.source := by
    intro u h
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    obtain ⟨e,te,he⟩ := (R.mem_outs _ _).1 h
    exact R.loopless e (te.trans he.symm)
  have size := Finset.card_le_card inc
  have lower := R.sourceOut
  rw [←R.outs_card] at lower
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at size
  have rpos : 0<R.r := by omega
  have nos : R.sink∉R.outs R.source := by
    intro h
    have hv := (R.sink_from_top pos R.source).1 h
    rw [R.source_zero] at hv
    simp at hv
    omega
  have inc' : R.outs R.source ⊆ (Finset.univ.erase R.source).erase R.sink := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => nos (e ▸ ha),inc ha⟩
  have sz := Finset.card_le_card inc'
  have sz' : ((Finset.univ.erase R.source).erase R.sink).card=R.r := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm (R.endpoints_ne pos),Finset.mem_univ _⟩)]
    simp
  rw [sz'] at sz
  omega

end TriLower.OrderedAxisRow
