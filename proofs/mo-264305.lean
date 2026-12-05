import OMAStatements.S_mo_264305

open OMA.S_mo_264305

theorem OMA.solution : type_of% @OMA.S_mo_264305.main := by
  intro I _ _ _ tree L M _ C stage φ
  let Good (i : I) (a : {j : I // j ≤ i} → M) :=
    ∀ c : C, ∀ h : stage c ≤ i, (φ c).Realize (fun j => a ⟨j.1, j.2.trans h⟩)
  change (∀ i, ∃ a, Good i a) → (∀ i, Cardinal.mk {a // Good i a} < Cardinal.mk I) → _
  intro hex hsize
  let T := Σ i : I, {a // Good i a}
  let R (s t : T) := ∃ h : s.1 ≤ t.1, ∀ j : {k // k ≤ s.1},
    s.2.val j = t.2.val ⟨j.1, j.2.trans h⟩
  have hrefl (t : T) : R t t := ⟨le_rfl, fun _ => rfl⟩
  have htrans {s t r : T} (hst : R s t) (htr : R t r) : R s r := by
    obtain ⟨h, e⟩ := hst
    obtain ⟨k, d⟩ := htr
    exact ⟨h.trans k, fun j => (e j).trans (d ⟨j.1, j.2.trans h⟩)⟩
  have hsame {s t : T} (hst : R s t) (he : s.1 = t.1) : s = t := by
    obtain ⟨i, a⟩ := s
    obtain ⟨k, b⟩ := t
    change i = k at he
    subst k
    obtain ⟨_, e⟩ := hst
    exact congrArg (Sigma.mk i) (Subtype.ext (funext e))
  have hpred (t : T) (i : I) (h : i ≤ t.1) : ∃ s : T, s.1 = i ∧ R s t := by
    let a (j : {k // k ≤ i}) := t.2.val ⟨j.1, j.2.trans h⟩
    have ha : Good i a := fun c k => t.2.property c (k.trans h)
    exact ⟨⟨i, a, ha⟩, rfl, h, fun _ => rfl⟩
  have huniq {s t r : T} (hs : R s r) (ht : R t r) (he : s.1 = t.1) : s = t := by
    apply hsame _ he
    obtain ⟨h, e⟩ := hs
    obtain ⟨k, d⟩ := ht
    refine ⟨he.le, fun j => (e j).trans ?_⟩
    exact (d ⟨j.1, j.2.trans he.le⟩).symm
  have nonemptyLevel (i : I) : Nonempty {t : T // t.1 = i} := by
    obtain ⟨a, ha⟩ := hex i
    exact ⟨⟨⟨i, a, ha⟩, rfl⟩⟩
  have smallLevel (i : I) : Cardinal.mk {t : T // t.1 = i} < Cardinal.mk I := by
    let e : {a // Good i a} ≃ {t : T // t.1 = i} :=
      { toFun := fun a => ⟨⟨i, a⟩, rfl⟩
        invFun := fun t => t.property ▸ t.val.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨k, a⟩, h⟩
          change k = i at h
          subst k
          rfl }
    rw [← Cardinal.mk_congr e]
    exact hsize i
  obtain ⟨b, hb, hR⟩ := tree T Sigma.fst R hrefl htrans (fun h => h.choose) hsame
    hpred huniq nonemptyLevel smallLevel
  let a (i : I) := (b i).2.val ⟨i, (hb i).symm.le⟩
  refine ⟨a, fun c => ?_⟩
  have e (j : {k // k ≤ stage c}) :
      a j.val = (b (stage c)).2.val ⟨j.val, j.property.trans (hb (stage c)).symm.le⟩ := by
    have hr := hR j.val (stage c) j.property
    obtain ⟨_, eq⟩ := hr
    exact eq ⟨j.val, (hb j.val).symm.le⟩
  rw [funext e]
  exact (b (stage c)).2.property c (hb (stage c)).symm.le
