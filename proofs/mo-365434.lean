import OMAStatements.S_mo_365434

open OMA.S_mo_365434

private abbrev Bool3 := Fin 3 → Bool

private def IsFDL3 (f : Bool3 → Bool) : Prop :=
  Monotone f ∧ f (fun _ => false) = false ∧ f (fun _ => true) = true

private abbrev FDL3 := {f : Bool3 → Bool // IsFDL3 f}

private def fdl3Sup (a b : FDL3) : FDL3 :=
  ⟨fun v => a.1 v || b.1 v,
    ⟨fun _ _ h => sup_le_sup (a.2.1 h) (b.2.1 h),
      by simp [a.2.2.1, b.2.2.1],
      by simp [a.2.2.2, b.2.2.2]⟩⟩

private def fdl3Inf (a b : FDL3) : FDL3 :=
  ⟨fun v => a.1 v && b.1 v,
    ⟨fun _ _ h => inf_le_inf (a.2.1 h) (b.2.1 h),
      by simp [a.2.2.1, b.2.2.1],
      by simp [a.2.2.2, b.2.2.2]⟩⟩

private instance : DistribLattice FDL3 where
  sup := fdl3Sup
  inf := fdl3Inf
  le_sup_left a b v := by
    change a.1 v ≤ (a.1 v || b.1 v)
    cases a.1 v <;> cases b.1 v <;> decide
  le_sup_right a b v := by
    change b.1 v ≤ (a.1 v || b.1 v)
    cases a.1 v <;> cases b.1 v <;> decide
  sup_le a b c hac hbc v := by
    change (a.1 v || b.1 v) ≤ c.1 v
    have h1 := hac v
    have h2 := hbc v
    cases ha : a.1 v <;> cases hb : b.1 v <;> cases hc : c.1 v <;> simp_all
  inf_le_left a b v := by
    change (a.1 v && b.1 v) ≤ a.1 v
    cases a.1 v <;> cases b.1 v <;> decide
  inf_le_right a b v := by
    change (a.1 v && b.1 v) ≤ b.1 v
    cases a.1 v <;> cases b.1 v <;> decide
  le_inf a b c hab hac v := by
    change a.1 v ≤ (b.1 v && c.1 v)
    have h1 := hab v
    have h2 := hac v
    cases ha : a.1 v <;> cases hb : b.1 v <;> cases hc : c.1 v <;> simp_all
  le_sup_inf a b c v := by
    change ((a.1 v || b.1 v) && (a.1 v || c.1 v)) ≤ (a.1 v || (b.1 v && c.1 v))
    cases a.1 v <;> cases b.1 v <;> cases c.1 v <;> decide

private def gen3 (i : Fin 3) : FDL3 :=
  ⟨fun v => v i, ⟨fun _ _ h => h i, rfl, rfl⟩⟩

private def swap3 : FDL3 ≃o FDL3 where
  toFun a := ⟨fun v => a.1 (v ∘ Equiv.swap (1 : Fin 3) 2),
    ⟨fun _ _ h => a.2.1 (fun i => h (Equiv.swap (1 : Fin 3) 2 i)),
      by simpa using a.2.2.1,
      by simpa using a.2.2.2⟩⟩
  invFun a := ⟨fun v => a.1 (v ∘ Equiv.swap (1 : Fin 3) 2),
    ⟨fun _ _ h => a.2.1 (fun i => h (Equiv.swap (1 : Fin 3) 2 i)),
      by simpa using a.2.2.1,
      by simpa using a.2.2.2⟩⟩
  left_inv a := by
    ext v
    change a.1 ((v ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2) = a.1 v
    have h : (v ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2 = v := by
      funext i
      simp
    rw [h]
  right_inv a := by
    ext v
    change a.1 ((v ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2) = a.1 v
    have h : (v ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2 = v := by
      funext i
      simp
    rw [h]
  map_rel_iff' := by
    intro a b
    constructor
    · intro h v
      have hv := h (v ∘ Equiv.swap (1 : Fin 3) 2)
      have hcomp : (v ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2 = v := by
        funext i
        simp
      simpa [hcomp] using hv
    · intro h v
      exact h (v ∘ Equiv.swap (1 : Fin 3) 2)

private lemma trueSet_nonempty (a : FDL3) :
    (Finset.univ.filter fun v : Bool3 => a.1 v = true).Nonempty :=
  ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2.2⟩⟩

private lemma coordSet_nonempty {a : FDL3} {v : Bool3} (hv : a.1 v = true) :
    (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hv0 : v = fun _ => false := by
    funext i
    have hi : i ∉ Finset.univ.filter (fun j : Fin 3 => v j = true) := by simp [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hvi : v i
    · rfl
    · exact absurd hvi hi
  rw [hv0, a.2.2.1] at hv
  contradiction

private def dnfTerm {M : Type} [DistribLattice M] (f : Fin 3 → M) (v : Bool3)
    (hv : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty) : M :=
  (Finset.univ.filter fun i : Fin 3 => v i = true).inf' hv f

private def dnfEval {M : Type} [DistribLattice M] (f : Fin 3 → M) (a : FDL3) : M :=
  (Finset.univ.filter fun v : Bool3 => a.1 v = true).sup' (trueSet_nonempty a) fun v =>
    if h : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty then
      dnfTerm f v h
    else
      f 0

private lemma dnfEval_eq {M : Type} [DistribLattice M] (f : Fin 3 → M) (a : FDL3) :
    dnfEval f a =
      (Finset.univ.filter fun v : Bool3 => a.1 v = true).sup' (trueSet_nonempty a) fun v =>
        if h : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty then
          dnfTerm f v h
        else
          f 0 := rfl

private lemma dnfTerm_sup {M : Type} [DistribLattice M] (f : Fin 3 → M)
    (u v : Bool3)
    (hu : (Finset.univ.filter fun i : Fin 3 => u i = true).Nonempty)
    (hv : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty) :
    let w : Bool3 := fun i => u i || v i
    have hw : (Finset.univ.filter fun i : Fin 3 => w i = true).Nonempty := by
      obtain ⟨i, hi⟩ := hu
      rw [Finset.mem_filter] at hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, hi.2]⟩⟩
    dnfTerm f u hu ⊓ dnfTerm f v hv = dnfTerm f w hw := by
  intro w hw
  dsimp only [dnfTerm]
  have hunion :
      (Finset.univ.filter fun i : Fin 3 => w i = true) =
        (Finset.univ.filter fun i : Fin 3 => u i = true) ∪
          (Finset.univ.filter fun i : Fin 3 => v i = true) := by
    ext i
    simp [w, Bool.or_eq_true]
  calc
    (Finset.univ.filter fun i : Fin 3 => u i = true).inf' hu f ⊓
        (Finset.univ.filter fun i : Fin 3 => v i = true).inf' hv f
        = ((Finset.univ.filter fun i : Fin 3 => u i = true) ∪
            (Finset.univ.filter fun i : Fin 3 => v i = true)).inf' (hu.mono Finset.subset_union_left) f :=
          (Finset.inf'_union hu hv f).symm
    _ = (Finset.univ.filter fun i : Fin 3 => w i = true).inf' hw f :=
          Finset.inf'_congr _ hunion.symm fun _ _ => rfl

private def dnfHom {M : Type} [DistribLattice M] (f : Fin 3 → M) : LatticeHom FDL3 M where
  toFun := dnfEval f
  map_sup' a b := by
    dsimp only [dnfEval]
    have hunion :
        (Finset.univ.filter fun v : Bool3 => (a ⊔ b).1 v = true) =
          (Finset.univ.filter fun v : Bool3 => a.1 v = true) ∪
            (Finset.univ.filter fun v : Bool3 => b.1 v = true) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      change (a.1 v || b.1 v) = true ↔ a.1 v = true ∨ b.1 v = true
      cases a.1 v <;> cases b.1 v <;> simp
    let F : Bool3 → M := fun v =>
      if h : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty then
        dnfTerm f v h
      else
        f 0
    change (Finset.univ.filter fun v : Bool3 => (a ⊔ b).1 v = true).sup' (trueSet_nonempty (a ⊔ b)) F =
      (Finset.univ.filter fun v : Bool3 => a.1 v = true).sup' (trueSet_nonempty a) F ⊔
        (Finset.univ.filter fun v : Bool3 => b.1 v = true).sup' (trueSet_nonempty b) F
    rw [← Finset.sup'_union (trueSet_nonempty a) (trueSet_nonempty b) F]
    exact Finset.sup'_congr _ hunion fun _ _ => rfl
  map_inf' a b := by
    let F : Bool3 → M := fun v =>
      if h : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty then
        dnfTerm f v h
      else
        f 0
    let Sa := Finset.univ.filter fun v : Bool3 => a.1 v = true
    let Sb := Finset.univ.filter fun v : Bool3 => b.1 v = true
    let Sab := Finset.univ.filter fun v : Bool3 => (a ⊓ b).1 v = true
    have hSa := trueSet_nonempty a
    have hSb := trueSet_nonempty b
    have hSab := trueSet_nonempty (a ⊓ b)
    change Sab.sup' hSab F = Sa.sup' hSa F ⊓ Sb.sup' hSb F
    apply le_antisymm
    · refine Finset.sup'_le hSab F fun w hw => ?_
      rw [Finset.mem_filter] at hw
      have hwa : a.1 w = true ∧ b.1 w = true := by
        have hw2 : (a.1 w && b.1 w) = true := hw.2
        exact (Bool.and_eq_true _ _).mp hw2
      have h1 : F w ≤ Sa.sup' hSa F :=
        Finset.le_sup' F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.1⟩)
      have h2 : F w ≤ Sb.sup' hSb F :=
        Finset.le_sup' F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.2⟩)
      exact le_inf h1 h2
    · rw [Finset.sup'_inf_distrib_right]
      refine Finset.sup'_le hSa _ fun u hu => ?_
      rw [inf_comm, Finset.sup'_inf_distrib_right]
      refine Finset.sup'_le hSb _ fun v hv => ?_
      rw [inf_comm]
      rw [Finset.mem_filter] at hu hv
      have hu_ne := coordSet_nonempty hu.2
      have hv_ne := coordSet_nonempty hv.2
      let w : Bool3 := fun i => u i || v i
      have hw_a : a.1 w = true := by
        have hle : u ≤ w := fun i => by
          change u i ≤ (u i || v i)
          cases u i <;> cases v i <;> decide
        have := a.2.1 hle
        rw [hu.2] at this
        exact Bool.eq_true_of_true_le this
      have hw_b : b.1 w = true := by
        have hle : v ≤ w := fun i => by
          change v i ≤ (u i || v i)
          cases u i <;> cases v i <;> decide
        have := b.2.1 hle
        rw [hv.2] at this
        exact Bool.eq_true_of_true_le this
      have hw_mem : w ∈ Sab := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (a.1 w && b.1 w) = true
        simp [hw_a, hw_b]⟩
      have hw_ne := coordSet_nonempty hw_a
      have hFu : F u = dnfTerm f u hu_ne := dif_pos hu_ne
      have hFv : F v = dnfTerm f v hv_ne := dif_pos hv_ne
      have hFw : F w = dnfTerm f w hw_ne := dif_pos hw_ne
      rw [hFu, hFv, dnfTerm_sup f u v hu_ne hv_ne, ← hFw]
      exact Finset.le_sup' F hw_mem

private lemma dnfHom_gen3 {M : Type} [DistribLattice M] (f : Fin 3 → M) (i : Fin 3) :
    dnfHom f (gen3 i) = f i := by
  dsimp only [dnfHom, LatticeHom.coe_mk, SupHom.coe_mk, dnfEval]
  let S := Finset.univ.filter fun v : Bool3 => (gen3 i).1 v = true
  have hS := trueSet_nonempty (gen3 i)
  let F : Bool3 → M := fun v =>
    if h : (Finset.univ.filter fun j : Fin 3 => v j = true).Nonempty then
      dnfTerm f v h
    else
      f 0
  change S.sup' hS F = f i
  apply le_antisymm
  · refine Finset.sup'_le hS F fun v hv => ?_
    rw [Finset.mem_filter] at hv
    have hvi : v i = true := hv.2
    have hne : (Finset.univ.filter fun j : Fin 3 => v j = true).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩⟩
    have hFv : F v = dnfTerm f v hne := dif_pos hne
    rw [hFv]
    exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
  · let u0 : Bool3 := fun j => decide (j = i)
    have hu0_mem : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gen3, u0]⟩
    have hu0_set : (Finset.univ.filter fun j : Fin 3 => u0 j = true) = {i} := by
      ext j
      simp [u0]
    have hu0_ne : (Finset.univ.filter fun j : Fin 3 => u0 j = true).Nonempty := by
      rw [hu0_set]
      exact Finset.singleton_nonempty i
    have hFu0 : F u0 = f i := by
      change (if h : (Finset.univ.filter fun j : Fin 3 => u0 j = true).Nonempty then
        dnfTerm f u0 h else f 0) = f i
      rw [dif_pos hu0_ne]
      dsimp only [dnfTerm]
      have : (Finset.univ.filter fun j : Fin 3 => u0 j = true).inf' hu0_ne f =
          ({i} : Finset (Fin 3)).inf' (Finset.singleton_nonempty i) f := by
        congr 1
      rw [this, Finset.inf'_singleton]
    rw [← hFu0]
    exact Finset.le_sup' F hu0_mem

private lemma dnfHom_gen3_id (a : FDL3) : dnfHom gen3 a = a := by
  ext v
  change (dnfHom gen3 a).1 v = a.1 v
  -- Evaluate both sides by composing with eval_v : FDL3 → Bool
  let ev : LatticeHom FDL3 Bool :=
    { toFun := fun b => b.1 v
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  have h1 : ev (dnfHom gen3 a) = dnfHom (fun i => v i) a := by
    dsimp only [dnfHom, LatticeHom.coe_mk, SupHom.coe_mk, dnfEval]
    rw [map_finset_sup' ev]
    refine Finset.sup'_congr _ rfl fun u hu => ?_
    have hne := coordSet_nonempty (Finset.mem_filter.mp hu).2
    dsimp only [Function.comp_apply]
    rw [dif_pos hne, dif_pos hne]
    dsimp only [dnfTerm]
    rw [map_finset_inf' ev]
    rfl
  change ev (dnfHom gen3 a) = a.1 v
  rw [h1]
  cases ha : a.1 v
  · -- a.1 v = false: for every u with a.1 u = true, some i has u i = true and v i = false
    dsimp only [dnfHom, LatticeHom.coe_mk, SupHom.coe_mk, dnfEval]
    have hle : (Finset.univ.filter fun u : Bool3 => a.1 u = true).sup' (trueSet_nonempty a)
        (fun u => if h : (Finset.univ.filter fun i : Fin 3 => u i = true).Nonempty then
          dnfTerm (fun i => v i) u h else v 0) ≤ false := by
      refine Finset.sup'_le (trueSet_nonempty a) _ fun u hu => ?_
      rw [Finset.mem_filter] at hu
      have hne := coordSet_nonempty hu.2
      rw [dif_pos hne]
      have hnotle : ¬ u ≤ v := by
        intro hle
        have := a.2.1 hle
        rw [hu.2, ha] at this
        contradiction
      have hex : ∃ i : Fin 3, u i = true ∧ v i = false := by
        by_contra hall
        push_neg at hall
        apply hnotle
        intro i
        cases hui : u i
        · exact Bool.false_le _
        · have hvi := hall i hui
          cases hvi' : v i
          · exact absurd hvi' hvi
          · exact le_rfl
      obtain ⟨i, hui, hvi⟩ := hex
      calc
        dnfTerm (fun j => v j) u hne ≤ v i :=
          Finset.inf'_le (f := fun j : Fin 3 => v j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩)
        _ = false := hvi
    exact Bool.eq_false_of_le_false hle
  · -- a.1 v = true: term for v itself has all coords true in v, so = true
    dsimp only [dnfHom, LatticeHom.coe_mk, SupHom.coe_mk, dnfEval]
    have hv_mem : v ∈ Finset.univ.filter fun u : Bool3 => a.1 u = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hne := coordSet_nonempty ha
    have hge : true ≤ (Finset.univ.filter fun u : Bool3 => a.1 u = true).sup' (trueSet_nonempty a)
        (fun u => if h : (Finset.univ.filter fun i : Fin 3 => u i = true).Nonempty then
          dnfTerm (fun i => v i) u h else v 0) := by
      have hterm : true ≤ dnfTerm (fun j => v j) v hne := by
        refine Finset.le_inf' hne _ fun i hi => ?_
        rw [Finset.mem_filter] at hi
        rw [hi.2]
      calc
        true ≤ dnfTerm (fun j => v j) v hne := hterm
        _ = (if h : (Finset.univ.filter fun i : Fin 3 => v i = true).Nonempty then
              dnfTerm (fun i => v i) v h else v 0) := (dif_pos hne).symm
        _ ≤ _ := Finset.le_sup' (f := fun u => if h : (Finset.univ.filter fun i : Fin 3 => u i = true).Nonempty then
              dnfTerm (fun i => v i) u h else v 0) hv_mem
    exact Bool.eq_true_of_true_le hge

private abbrev FixedFDL3 := ↥(fixedSublattice swap3)

private abbrev SixTriples := {t : Bool × Bool × Bool // t.2.1 ≤ t.2.2}

private lemma card_sixTriples : Fintype.card SixTriples = 6 := by
  decide

private def elemA : FixedFDL3 :=
  ⟨gen3 0, by ext v; rfl⟩

private def elemB : FixedFDL3 :=
  ⟨gen3 1 ⊓ gen3 2, by
    ext v
    change (v 2 && v 1) = (v 1 && v 2)
    exact Bool.and_comm _ _⟩

private def elemC : FixedFDL3 :=
  ⟨gen3 1 ⊔ gen3 2, by
    ext v
    change (v 2 || v 1) = (v 1 || v 2)
    exact Bool.or_comm _ _⟩

private lemma elemB_le_elemC : elemB ≤ elemC := by
  intro v
  change (v 1 && v 2) ≤ (v 1 || v 2)
  cases v 1 <;> cases v 2 <;> decide

private lemma fixedFDL3_eq_generated (a : FixedFDL3) :
    a = elemA ⊓ elemB ∨ a = elemB ∨ a = elemA ⊓ elemC ∨ a = (elemA ⊓ elemC) ⊔ elemB ∨
    a = elemA ∨ a = elemC ∨ a = elemA ⊔ elemB ∨ a = elemA ⊔ elemC := by
  have h1 : ∀ v : Bool3, a.1.1 v = a.1.1 (v ∘ Equiv.swap (1 : Fin 3) 2) := fun v => by
    have := congrArg (fun f : FDL3 => f.1 v) a.2.symm
    exact this
  let c00 : Bool := a.1.1 ![false, false, false]
  let c01 : Bool := a.1.1 ![false, false, true]
  let c02 : Bool := a.1.1 ![false, true, true]
  let c10 : Bool := a.1.1 ![true, false, false]
  let c11 : Bool := a.1.1 ![true, false, true]
  let c12 : Bool := a.1.1 ![true, true, true]
  have hc00 : c00 = false := by
    change a.1.1 ![false, false, false] = false
    have : (![false, false, false] : Bool3) = fun _ => false := by
      funext i; fin_cases i <;> rfl
    rw [this]; exact a.1.2.2.1
  have hc12 : c12 = true := by
    change a.1.1 ![true, true, true] = true
    have : (![true, true, true] : Bool3) = fun _ => true := by
      funext i; fin_cases i <;> rfl
    rw [this]; exact a.1.2.2.2
  have hmono : ∀ u v : Bool3, u ≤ v → a.1.1 u ≤ a.1.1 v := a.1.2.1
  have h_le1 : c01 ≤ c02 := hmono ![false, false, true] ![false, true, true] (fun i => by fin_cases i <;> decide)
  have h_le2 : c01 ≤ c11 := hmono ![false, false, true] ![true, false, true] (fun i => by fin_cases i <;> decide)
  have h_le3 : c10 ≤ c11 := hmono ![true, false, false] ![true, false, true] (fun i => by fin_cases i <;> decide)
  have h_all : ∀ v : Bool3, a.1.1 v =
      match v 0, v 1, v 2 with
      | false, false, false => false
      | false, false, true => c01
      | false, true, false => c01
      | false, true, true => c02
      | true, false, false => c10
      | true, false, true => c11
      | true, true, false => c11
      | true, true, true => true := by
    intro v
    cases h0 : v 0 <;> cases h1' : v 1 <;> cases h2 : v 2
    · have hv : v = ![false, false, false] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]; exact hc00
    · have hv : v = ![false, false, true] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]
    · have hv : v ∘ Equiv.swap (1 : Fin 3) 2 = ![false, false, true] := by
        funext i
        have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        fin_cases i <;> simp [hs0, h0, h1', h2]
      rw [h1 v, hv]
    · have hv : v = ![false, true, true] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]
    · have hv : v = ![true, false, false] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]
    · have hv : v = ![true, false, true] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]
    · have hv : v ∘ Equiv.swap (1 : Fin 3) 2 = ![true, false, true] := by
        funext i
        have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
        fin_cases i <;> simp [hs0, h0, h1', h2]
      rw [h1 v, hv]
    · have hv : v = ![true, true, true] := by funext i; fin_cases i <;> simp [h0, h1', h2]
      rw [hv]; exact hc12
  cases h01 : c01 <;> cases h02 : c02 <;> cases h10 : c10 <;> cases h11 : c11
  all_goals
    try (rw [h01, h02] at h_le1; contradiction)
    try (rw [h01, h11] at h_le2; contradiction)
    try (rw [h10, h11] at h_le3; contradiction)
  · left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 0 && (v 1 && v 2)); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 0 && (v 1 || v 2)); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; right; right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = v 0; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 1 && v 2); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = ((v 0 && (v 1 || v 2)) || (v 1 && v 2)); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; right; right; right; right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 0 || (v 1 && v 2)); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; right; right; right; left; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 1 || v 2); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · right; right; right; right; right; right; right; apply Subtype.ext; apply Subtype.ext; funext v; rw [h_all v, h01, h02, h10, h11]
    change _ = (v 0 || (v 1 || v 2)); cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private lemma latticeHom_fixedFDL3_ext {ρ₁ ρ₂ : LatticeHom FixedFDL3 Bool}
    (ha : ρ₁ elemA = ρ₂ elemA) (hb : ρ₁ elemB = ρ₂ elemB) (hc : ρ₁ elemC = ρ₂ elemC) :
    ρ₁ = ρ₂ := by
  ext x
  rcases fixedFDL3_eq_generated x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ha, hb, hc]

private def evalTriple (t : SixTriples) : LatticeHom FixedFDL3 Bool where
  toFun a := a.1.1 ![t.1.1, t.1.2.1, t.1.2.2]
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

private noncomputable def homEquivSixTriples : LatticeHom FixedFDL3 Bool ≃ SixTriples where
  toFun ρ := ⟨(ρ elemA, ρ elemB, ρ elemC), OrderHomClass.monotone ρ elemB_le_elemC⟩
  invFun t := evalTriple t
  left_inv ρ := by
    apply latticeHom_fixedFDL3_ext
    · change (elemA.1.1 ![ρ elemA, ρ elemB, ρ elemC]) = ρ elemA; rfl
    · change (ρ elemB && ρ elemC) = ρ elemB
      have hbc : ρ elemB ≤ ρ elemC := OrderHomClass.monotone ρ elemB_le_elemC
      cases hb : ρ elemB <;> cases hc : ρ elemC <;> simp_all
      exact absurd hbc (by decide)
    · change (ρ elemB || ρ elemC) = ρ elemC
      have hbc : ρ elemB ≤ ρ elemC := OrderHomClass.monotone ρ elemB_le_elemC
      cases hb : ρ elemB <;> cases hc : ρ elemC <;> simp_all
      exact absurd hbc (by decide)
  right_inv t := by
    apply Subtype.ext
    have hle := t.2
    cases h1 : t.1.1 <;> cases h2 : t.1.2.1 <;> cases h3 : t.1.2.2
    all_goals
      try (rw [h2, h3] at hle; contradiction)
    all_goals
      change (t.1.1, t.1.2.1 && t.1.2.2, t.1.2.1 || t.1.2.2) = (t.1.1, t.1.2.1, t.1.2.2)
      simp [h1, h2, h3]

private lemma two_pow_ne_six (n : ℕ) : 2 ^ n ≠ 6 := by
  by_cases h : n ≤ 2
  · interval_cases n <;> decide
  · have h3 : 3 ≤ n := by omega
    have hpow : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h3
    omega

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by
  intro L _ g hfree α hα
  rintro ⟨X, h, hfreeX⟩
  obtain ⟨φ, hφ_gen, _⟩ := hfree FDL3 gen3
  let ψ : LatticeHom FDL3 L := dnfHom g
  have hψ_gen : ∀ i, ψ (gen3 i) = g i := dnfHom_gen3 g
  have hψφ : ψ.comp φ = LatticeHom.id L := by
    obtain ⟨_, _, huniq⟩ := hfree L g
    have h1 := huniq (ψ.comp φ) (fun i => by simp [hφ_gen i, hψ_gen i])
    have h2 := huniq (LatticeHom.id L) (fun i => rfl)
    exact h1.trans h2.symm
  have hφψ : ∀ a : FDL3, φ (ψ a) = a := by
    intro a
    -- φ ∘ ψ is a LatticeHom FDL3 → FDL3 sending gen3 i ↦ gen3 i
    -- Wait: show φ (dnfHom g a) = dnfHom gen3 a directly!
    have hcomp : φ (dnfHom g a) = dnfHom gen3 a := by
      dsimp only [dnfHom, LatticeHom.coe_mk, SupHom.coe_mk, dnfEval]
      rw [map_finset_sup' φ]
      refine Finset.sup'_congr _ rfl fun u hu => ?_
      have hne := coordSet_nonempty (Finset.mem_filter.mp hu).2
      dsimp only [Function.comp_apply]
      rw [dif_pos hne, dif_pos hne]
      dsimp only [dnfTerm]
      rw [map_finset_inf' φ]
      refine Finset.inf'_congr _ rfl fun i _ => hφ_gen i
    exact hcomp.trans (dnfHom_gen3_id a)
  have hφ_swap : ∀ x : L, φ (α x) = swap3 (φ x) := by
    let αHom : LatticeHom L L :=
      { toFun := α
        map_sup' := α.map_sup
        map_inf' := α.map_inf }
    let swHom : LatticeHom FDL3 FDL3 :=
      { toFun := swap3
        map_sup' := swap3.map_sup
        map_inf' := swap3.map_inf }
    obtain ⟨_, _, huniq⟩ := hfree FDL3 (fun i => swap3 (gen3 i))
    have h1 : φ.comp αHom = swHom.comp φ := by
      have ha := huniq (φ.comp αHom) (fun i => by
        change φ (α (g i)) = swap3 (gen3 i)
        rw [hα i, hφ_gen]
        ext v
        rfl)
      have hb := huniq (swHom.comp φ) (fun i => by
        change swap3 (φ (g i)) = swap3 (gen3 i)
        rw [hφ_gen i])
      exact ha.trans hb.symm
    intro x
    exact congrArg (fun f : LatticeHom L FDL3 => f x) h1
  have hψ_swap : ∀ a : FDL3, α (ψ a) = ψ (swap3 a) := by
    intro a
    have h1 : φ (α (ψ a)) = φ (ψ (swap3 a)) := by
      rw [hφ_swap, hφψ, hφψ]
    have h2 := congrArg ψ h1
    have hleft : ψ (φ (α (ψ a))) = α (ψ a) :=
      congrArg (fun f : LatticeHom L L => f (α (ψ a))) hψφ
    have hright : ψ (φ (ψ (swap3 a))) = ψ (swap3 a) :=
      congrArg (fun f : LatticeHom L L => f (ψ (swap3 a))) hψφ
    rw [hleft, hright] at h2
    exact h2
  let e : ↥(fixedSublattice α) ≃o FixedFDL3 :=
    { toFun := fun x => ⟨φ x.1, by
        change swap3 (φ x.1) = φ x.1
        rw [← hφ_swap x.1, x.2]⟩
      invFun := fun a => ⟨ψ a.1, by
        change α (ψ a.1) = ψ a.1
        rw [hψ_swap a.1, a.2]⟩
      left_inv := fun x => by
        ext
        exact congrArg (fun f : LatticeHom L L => f x.1) hψφ
      right_inv := fun a => Subtype.ext (hφψ a.1)
      map_rel_iff' := by
        intro x y
        constructor
        · intro hle
          have h1 : ψ (φ x.1) ≤ ψ (φ y.1) := OrderHomClass.monotone ψ hle
          have hx : ψ (φ x.1) = x.1 := congrArg (fun f : LatticeHom L L => f x.1) hψφ
          have hy : ψ (φ y.1) = y.1 := congrArg (fun f : LatticeHom L L => f y.1) hψφ
          rw [hx, hy] at h1
          exact h1
        · intro hle
          exact OrderHomClass.monotone φ hle }
  let eHom : LatticeHom (↥(fixedSublattice α)) FixedFDL3 :=
    { toFun := e
      map_sup' := e.map_sup
      map_inf' := e.map_inf }
  let eSymmHom : LatticeHom FixedFDL3 (↥(fixedSublattice α)) :=
    { toFun := e.symm
      map_sup' := e.symm.map_sup
      map_inf' := e.symm.map_inf }
  -- Build equivalence (X → Bool) ≃ SixTriples via LatticeHom FixedFDL3 Bool
  let toHom : (X → Bool) → LatticeHom FixedFDL3 Bool := fun f =>
    let ρ : LatticeHom (↥(fixedSublattice α)) Bool := Classical.choose (hfreeX Bool f)
    ρ.comp eSymmHom
  let ofHom : LatticeHom FixedFDL3 Bool → (X → Bool) := fun ρ x => ρ (e (h x))
  have h_equiv_hom : (X → Bool) ≃ LatticeHom FixedFDL3 Bool :=
    { toFun := toHom
      invFun := ofHom
      left_inv := fun f => by
        funext x
        dsimp only [toHom, ofHom]
        change (Classical.choose (hfreeX Bool f)) (e.symm (e (h x))) = f x
        rw [e.symm_apply_apply]
        exact (Classical.choose_spec (hfreeX Bool f)).1 x
      right_inv := fun ρ => by
        ext a
        dsimp only [toHom, ofHom]
        let ρ' : LatticeHom (↥(fixedSublattice α)) Bool := ρ.comp eHom
        have hspec := Classical.choose_spec (hfreeX Bool (fun x => ρ (e (h x))))
        have huniq : ρ' = Classical.choose (hfreeX Bool (fun x => ρ (e (h x)))) :=
          hspec.2 ρ' (fun x => rfl)
        have happ := congrArg (fun τ : LatticeHom (↥(fixedSublattice α)) Bool => τ (e.symm a)) huniq
        simpa [ρ', eHom, eSymmHom] using happ.symm }
  have h_equiv : (X → Bool) ≃ SixTriples := h_equiv_hom.trans homEquivSixTriples
  have hfin_fun : Finite (X → Bool) := Finite.of_equiv _ h_equiv.symm
  have hinj : Function.Injective (fun x : X => fun y : X => by classical exact decide (x = y)) := by
    intro x1 x2 hx
    have h1 := congrFun hx x1
    simp at h1
    exact h1.symm
  have hfin_X : Finite X := Finite.of_injective _ hinj
  classical
  haveI : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card (X → Bool) = 6 := by
    rw [Fintype.card_congr h_equiv, card_sixTriples]
  rw [Fintype.card_fun, Fintype.card_bool] at hcard
  exact two_pow_ne_six (Fintype.card X) hcard
