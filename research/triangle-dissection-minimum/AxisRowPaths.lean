import OrderedAxisRow

namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

def Arrow (R : OrderedAxisRow D w) (a b : Fin (R.r+2)) : Prop := ∃ e,R.tail e=a ∧ R.head e=b

theorem endpoints_ne (R : OrderedAxisRow D w) (pos : 0<D) : R.source≠R.sink := by
  intro h
  have e := congrArg R.height h
  rw [R.atSource,R.atSink] at e
  omega

theorem ascend (R : OrderedAxisRow D w) (pos : 0<D) {u : Fin (R.r+2)} (us : u≠R.sink) :
    ∃ z, R.Arrow u z ∧ u<z := by
  obtain ⟨v,vt⟩ := (R.incidence u).resolve_left us
  by_contra! bad
  have neg (e) (te : R.tail e=u) : w e<0 := by
    have le := bad (R.head e) ⟨e,te,rfl⟩
    have ne := R.loopless e
    have lt : R.head e<R.tail e := by rw [te] at ne ⊢; omega
    have eq := R.width e
    have e' := R.height.strictMono lt
    omega
  have all (e) : (if R.tail e=u then w e else 0)≤0 := by
    split_ifs with h
    · exact (neg e h).le
    · rfl
  have sum := Finset.sum_neg' (fun x _ => all x) (show ∃ x∈Finset.univ, (if R.tail x=u then w x else 0)<0 from
    ⟨v,Finset.mem_univ _,by simpa [vt] using neg v vt⟩)
  rw [R.edge] at sum
  split_ifs at sum <;> omega

theorem descend (R : OrderedAxisRow D w) {u : Fin (R.r+2)} (un : u≠R.source) (us : u≠R.sink) :
    ∃ z, R.Arrow u z ∧ z<u := by
  obtain ⟨v,vt⟩ := (R.incidence u).resolve_left us
  by_contra! bad
  have pos (e) (te : R.tail e=u) : 0<w e := by
    have le := bad (R.head e) ⟨e,te,rfl⟩
    have ne := R.loopless e
    have lt : R.tail e<R.head e := by rw [te] at ne ⊢; omega
    have eq := R.width e
    have e' := R.height.strictMono lt
    omega
  have all (e) : 0≤(if R.tail e=u then w e else 0) := by
    split_ifs with h
    · exact (pos e h).le
    · rfl
  have sum := Finset.sum_pos' (fun x _ => all x) (show ∃ x∈Finset.univ, 0<(if R.tail x=u then w x else 0) from
    ⟨v,Finset.mem_univ _,by simpa [vt] using pos v vt⟩)
  rw [R.edge,if_neg un] at sum
  omega

theorem reaches_sink (R : OrderedAxisRow D w) (pos : 0<D) (u : Fin (R.r+2)) :
    Relation.ReflTransGen R.Arrow u R.sink := by
  classical
  by_contra bad
  let F := Finset.univ.filter (fun a => ¬Relation.ReflTransGen R.Arrow a R.sink)
  obtain ⟨v,vm,high⟩ := F.exists_max_image id ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  have nv := (Finset.mem_filter.mp vm).2
  have ns : v≠R.sink := fun eq => nv (eq ▸ Relation.ReflTransGen.refl)
  obtain ⟨z,e,lt⟩ := R.ascend pos ns
  have nz : z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p => nv (p.head e)⟩
  exact lt.not_ge (high z nz)

theorem sink_degree (R : OrderedAxisRow D w) (pos : 0<D) : (Finset.univ.filter (fun e=>R.head e=R.sink)).card=1 := by
  have H := R.degree R.sink
  simp [R.sinkOut,Ne.symm (R.endpoints_ne pos)] at H
  exact_mod_cast H

theorem last_incoming (R : OrderedAxisRow D w) (pos : 0<D) :
    ∃ u e, R.tail e=u ∧ R.head e=R.sink ∧ u≠R.sink ∧ ∀ v, v≠R.sink → v≤u := by
  classical
  let F := Finset.univ.erase R.sink
  obtain ⟨u,um,high⟩ := F.exists_max_image id
    ⟨R.source,Finset.mem_erase.mpr ⟨R.endpoints_ne pos,Finset.mem_univ _⟩⟩
  have us : u≠R.sink := (Finset.mem_erase.mp um).1
  obtain ⟨v,⟨e,he,ee⟩,lt⟩ := R.ascend pos us
  have vs : v=R.sink := by
    by_contra nv
    exact lt.not_ge (high v (Finset.mem_erase.mpr ⟨nv,Finset.mem_univ _⟩))
  exact ⟨u,e,he,ee.trans vs,us,fun v nv => high v (Finset.mem_erase.mpr ⟨nv,Finset.mem_univ _⟩)⟩

end TriLower.OrderedAxisRow
