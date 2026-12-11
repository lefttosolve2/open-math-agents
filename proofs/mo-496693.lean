import OMAStatements.S_mo_496693

namespace OMA.S_mo_496693

universe u

/-! ### Preadditive category helpers -/

private theorem add_zero (C : PreaddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem add_neg_cancel (C : PreaddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.neg_add_cancel]

private theorem add_left_cancel (C : PreaddCat.{u}) {X Y : C.Obj} {a b c : C.Hom X Y}
    (h : C.add a b = C.add a c) : b = c := by
  calc
    b = C.add (C.zero X Y) b := (C.zero_add b).symm
    _ = C.add (C.add (C.neg a) a) b := by rw [C.neg_add_cancel]
    _ = C.add (C.neg a) (C.add a b) := C.add_assoc _ _ _
    _ = C.add (C.neg a) (C.add a c) := by rw [h]
    _ = C.add (C.add (C.neg a) a) c := (C.add_assoc _ _ _).symm
    _ = C.add (C.zero X Y) c := by rw [C.neg_add_cancel]
    _ = c := C.zero_add c

private theorem sub_eq_zero_iff (C : PreaddCat.{u}) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero X Y) : f = g := by
  calc
    f = C.add f (C.zero X Y) := (add_zero C f).symm
    _ = C.add f (C.add (C.neg g) g) := by rw [C.neg_add_cancel]
    _ = C.add (C.add f (C.neg g)) g := (C.add_assoc _ _ _).symm
    _ = C.add (C.zero X Y) g := by rw [h]
    _ = g := C.zero_add g

private theorem neg_zero (C : PreaddCat.{u}) (X Y : C.Obj) :
    C.neg (C.zero X Y) = C.zero X Y := by
  have h : C.add (C.zero X Y) (C.neg (C.zero X Y)) = C.add (C.zero X Y) (C.zero X Y) := by
    rw [add_neg_cancel, C.zero_add]
  exact add_left_cancel C h

private theorem neg_neg (C : PreaddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.neg (C.neg f) = f := by
  have h : C.add (C.neg f) (C.neg (C.neg f)) = C.add (C.neg f) f := by
    rw [add_neg_cancel, C.neg_add_cancel]
  exact add_left_cancel C h

private theorem neg_add (C : PreaddCat.{u}) {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  have h : C.add (C.add f g) (C.neg (C.add f g)) =
      C.add (C.add f g) (C.add (C.neg f) (C.neg g)) := by
    rw [add_neg_cancel]
    calc
      C.zero X Y = C.add (C.zero X Y) (C.zero X Y) := (C.zero_add _).symm
      _ = C.add (C.add f (C.neg f)) (C.add g (C.neg g)) := by
            rw [add_neg_cancel, add_neg_cancel]
      _ = C.add f (C.add (C.neg f) (C.add g (C.neg g))) := C.add_assoc _ _ _
      _ = C.add f (C.add (C.add (C.neg f) g) (C.neg g)) := by rw [← C.add_assoc (C.neg f) g]
      _ = C.add f (C.add (C.add g (C.neg f)) (C.neg g)) := by rw [C.add_comm (C.neg f) g]
      _ = C.add f (C.add g (C.add (C.neg f) (C.neg g))) := by rw [C.add_assoc g (C.neg f)]
      _ = C.add (C.add f g) (C.add (C.neg f) (C.neg g)) := (C.add_assoc _ _ _).symm
  exact add_left_cancel C h

private theorem comp_zero (C : PreaddCat.{u}) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zero Y Z) = C.zero X Z := by
  have h : C.add (C.comp f (C.zero Y Z)) (C.comp f (C.zero Y Z)) =
      C.add (C.comp f (C.zero Y Z)) (C.zero X Z) := by
    rw [← C.comp_add, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem zero_comp (C : PreaddCat.{u}) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zero X Y) g = C.zero X Z := by
  have h : C.add (C.comp (C.zero X Y) g) (C.comp (C.zero X Y) g) =
      C.add (C.comp (C.zero X Y) g) (C.zero X Z) := by
    rw [← C.add_comp, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem comp_neg (C : PreaddCat.{u}) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  have h : C.add (C.comp f g) (C.comp f (C.neg g)) =
      C.add (C.comp f g) (C.neg (C.comp f g)) := by
    rw [← C.comp_add, add_neg_cancel, comp_zero, add_neg_cancel]
  exact add_left_cancel C h

private theorem neg_comp (C : PreaddCat.{u}) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := by
  have h : C.add (C.comp f g) (C.comp (C.neg f) g) =
      C.add (C.comp f g) (C.neg (C.comp f g)) := by
    rw [← C.add_comp, add_neg_cancel, zero_comp, add_neg_cancel]
  exact add_left_cancel C h

private theorem map_zero {C D : PreaddCat.{u}} (F : AddFunctor C D) (X Y : C.Obj) :
    F.map (C.zero X Y) = D.zero (F.obj X) (F.obj Y) := by
  have h : D.add (F.map (C.zero X Y)) (F.map (C.zero X Y)) =
      D.add (F.map (C.zero X Y)) (D.zero (F.obj X) (F.obj Y)) := by
    rw [← F.map_add, C.zero_add, add_zero]
  exact add_left_cancel D h

private theorem sub_add_cancel (C : PreaddCat.{u}) {X Y : C.Obj} (a b : C.Hom X Y) :
    C.add (C.add a (C.neg b)) b = a := by
  rw [C.add_assoc, C.neg_add_cancel, add_zero]

private theorem neg_eq_sub_of_add_eq (C : PreaddCat.{u}) {X Y : C.Obj} {a b c : C.Hom X Y}
    (h : C.add a b = c) : C.neg b = C.add a (C.neg c) := by
  have h1 : C.add b (C.neg b) = C.add b (C.add a (C.neg c)) := by
    rw [add_neg_cancel, ← C.add_assoc, C.add_comm b a, h, add_neg_cancel]
  exact add_left_cancel C h1

private theorem biprod_ext {C : PreaddCat.{u}} {A B M Z : C.Obj}
    (bp : Biproduct C A B M) {u v : C.Hom M Z}
    (h1 : C.comp bp.inl u = C.comp bp.inl v)
    (h2 : C.comp bp.inr u = C.comp bp.inr v) : u = v := by
  calc
    u = C.comp (C.id M) u := (C.id_comp u).symm
    _ = C.comp (C.add (C.comp bp.fst bp.inl) (C.comp bp.snd bp.inr)) u := by rw [bp.total]
    _ = C.add (C.comp bp.fst (C.comp bp.inl u)) (C.comp bp.snd (C.comp bp.inr u)) := by
          rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.add (C.comp bp.fst (C.comp bp.inl v)) (C.comp bp.snd (C.comp bp.inr v)) := by
          rw [h1, h2]
    _ = C.comp (C.add (C.comp bp.fst bp.inl) (C.comp bp.snd bp.inr)) v := by
          rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.id M) v := by rw [bp.total]
    _ = v := C.id_comp v

/-! ### Part 1: Semi-projective complexes are K-projective -/

private theorem proj_lift_acyclic {C : PreaddCat.{u}} {Q : C.Obj} (hQ : IsProjective C Q)
    {A : CochainComplex C} (hA : IsAcyclic C A)
    {i j k : Int} (hij : i + 1 = j) (hjk : j + 1 = k)
    (g : C.Hom Q (A.obj j)) (hg : C.comp g (A.d hjk) = C.zero Q (A.obj k)) :
    ∃ s : C.Hom Q (A.obj i), C.comp s (A.d hij) = g := by
  rcases hA hij hjk with ⟨Z, ι, p, hker, hepi, hpι⟩
  rcases hker.2 g hg with ⟨u, hu, _⟩
  rcases hQ p hepi u with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [← hpι, ← C.comp_assoc, hs, hu]

private structure LiftStep {C : PreaddCat.{u}} {P A : CochainComplex C}
    (fil : SemiProjFiltration C P) (f : ChainMap P A) (n : Nat) where
  h : ∀ {i j : Int}, i + 1 = j → C.Hom ((fil.F n).obj j) (A.obj i)
  eq : ∀ {i j k : Int} (hij : i + 1 = j) (hjk : j + 1 = k),
    C.add (C.comp (h hij) (A.d hij)) (C.comp ((fil.F n).d hjk) (h hjk)) =
      C.comp ((fil.toP n).f j) (f.f j)

private def liftStepZero {C : PreaddCat.{u}} {P A : CochainComplex C}
    (fil : SemiProjFiltration C P) (f : ChainMap P A) : LiftStep fil f 0 where
  h {i j} _ := C.zero ((fil.F 0).obj j) (A.obj i)
  eq {i j k} hij hjk := by
    have hzero_out : ∀ {Z : C.Obj} (u : C.Hom ((fil.F 0).obj j) Z),
        u = C.zero ((fil.F 0).obj j) Z := by
      intro Z u
      calc
        u = C.comp (C.id ((fil.F 0).obj j)) u := (C.id_comp u).symm
        _ = C.comp (C.zero ((fil.F 0).obj j) ((fil.F 0).obj j)) u := by rw [fil.base_zero j]
        _ = C.zero ((fil.F 0).obj j) Z := zero_comp C u
    rw [hzero_out (C.comp ((fil.toP 0).f j) (f.f j)),
        hzero_out (C.add _ _)]

private theorem diff_inr_factors {C : PreaddCat.{u}} {P : CochainComplex C}
    (fil : SemiProjFiltration C P) (n : Nat) {j k : Int} (hjk : j + 1 = k) :
    C.comp (C.comp (fil.split n j).inr (C.comp ((fil.F (n + 1)).d hjk) (fil.split n k).fst))
      ((fil.step n).f k) =
      C.comp (fil.split n j).inr ((fil.F (n + 1)).d hjk) := by
  let sp_j := fil.split n j
  let sp_k := fil.split n k
  have h1 : C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) (C.comp sp_k.snd sp_k.inr)) =
      C.zero (fil.Q n j) ((fil.F (n + 1)).obj k) := by
    rw [← C.comp_assoc ((fil.F (n + 1)).d hjk) sp_k.snd sp_k.inr,
        ← C.comp_assoc sp_j.inr _ sp_k.inr,
        fil.diff_quot_zero n hjk, zero_comp]
  calc
    C.comp (C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) sp_k.fst)) ((fil.step n).f k)
        = C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) (C.comp sp_k.fst sp_k.inl)) := by
            rw [← fil.split_inl n k, C.comp_assoc, C.comp_assoc]
    _ = C.add (C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) (C.comp sp_k.fst sp_k.inl)))
          (C.zero (fil.Q n j) ((fil.F (n + 1)).obj k)) := (add_zero C _).symm
    _ = C.add (C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) (C.comp sp_k.fst sp_k.inl)))
          (C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk) (C.comp sp_k.snd sp_k.inr))) := by
            rw [h1]
    _ = C.comp sp_j.inr (C.comp ((fil.F (n + 1)).d hjk)
          (C.add (C.comp sp_k.fst sp_k.inl) (C.comp sp_k.snd sp_k.inr))) := by
            rw [← C.comp_add, ← C.comp_add]
    _ = C.comp sp_j.inr ((fil.F (n + 1)).d hjk) := by rw [sp_k.total, C.comp_id]

private noncomputable def liftStepSucc {C : PreaddCat.{u}} {P A : CochainComplex C}
    (fil : SemiProjFiltration C P) (hA : IsAcyclic C A) (f : ChainMap P A)
    (n : Nat) (L : LiftStep fil f n) :
    { L' : LiftStep fil f (n + 1) //
      ∀ {i j : Int} (hij : i + 1 = j), C.comp ((fil.step n).f j) (L'.h hij) = L.h hij } := by
  have hex : ∀ {i j : Int} (hij : i + 1 = j),
      ∃ s : C.Hom (fil.Q n j) (A.obj i),
        C.comp s (A.d hij) =
          C.add
            (C.comp (fil.split n j).inr (C.comp ((fil.toP (n + 1)).f j) (f.f j)))
            (C.neg (C.comp
              (C.comp (fil.split n j).inr
                (C.comp ((fil.F (n + 1)).d (j := j + 1) rfl) (fil.split n (j + 1)).fst))
              (L.h (j := j + 1) rfl))) := by
    intro i j hij
    let k : Int := j + 1
    let l : Int := k + 1
    let hjk : j + 1 = k := rfl
    let hkl : k + 1 = l := rfl
    let δ : C.Hom (fil.Q n j) ((fil.F n).obj k) :=
      C.comp (fil.split n j).inr (C.comp ((fil.F (n + 1)).d hjk) (fil.split n k).fst)
    have hδ_step : C.comp δ ((fil.step n).f k) =
        C.comp (fil.split n j).inr ((fil.F (n + 1)).d hjk) :=
      diff_inr_factors fil n hjk
    have hδ_d : C.comp δ ((fil.F n).d hkl) = C.zero (fil.Q n j) ((fil.F n).obj l) := by
      have hcomp_step : C.comp (C.comp δ ((fil.F n).d hkl)) ((fil.step n).f l) =
          C.zero (fil.Q n j) ((fil.F (n + 1)).obj l) := by
        calc
          C.comp (C.comp δ ((fil.F n).d hkl)) ((fil.step n).f l)
              = C.comp δ (C.comp ((fil.F n).d hkl) ((fil.step n).f l)) := C.comp_assoc _ _ _
          _ = C.comp δ (C.comp ((fil.step n).f k) ((fil.F (n + 1)).d hkl)) := by
                rw [(fil.step n).comm hkl]
          _ = C.comp (C.comp δ ((fil.step n).f k)) ((fil.F (n + 1)).d hkl) :=
                (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp (fil.split n j).inr ((fil.F (n + 1)).d hjk))
                ((fil.F (n + 1)).d hkl) := by rw [hδ_step]
          _ = C.comp (fil.split n j).inr
                (C.comp ((fil.F (n + 1)).d hjk) ((fil.F (n + 1)).d hkl)) := C.comp_assoc _ _ _
          _ = C.comp (fil.split n j).inr
                (C.zero ((fil.F (n + 1)).obj j) ((fil.F (n + 1)).obj l)) := by
                rw [(fil.F (n + 1)).d_comp_d hjk hkl]
          _ = C.zero (fil.Q n j) ((fil.F (n + 1)).obj l) := comp_zero C _
      calc
        C.comp δ ((fil.F n).d hkl)
            = C.comp (C.comp δ ((fil.F n).d hkl)) (C.id ((fil.F n).obj l)) := (C.comp_id _).symm
        _ = C.comp (C.comp δ ((fil.F n).d hkl))
              (C.comp ((fil.step n).f l) (fil.split n l).fst) := by
              rw [← fil.split_inl n l, (fil.split n l).inl_fst]
        _ = C.comp (C.comp (C.comp δ ((fil.F n).d hkl)) ((fil.step n).f l))
              (fil.split n l).fst := (C.comp_assoc _ _ _).symm
        _ = C.comp (C.zero (fil.Q n j) ((fil.F (n + 1)).obj l)) (fil.split n l).fst := by
              rw [hcomp_step]
        _ = C.zero (fil.Q n j) ((fil.F n).obj l) := zero_comp C _
    have h1 : C.comp (C.comp (fil.split n j).inr (C.comp ((fil.toP (n + 1)).f j) (f.f j)))
        (A.d hjk) = C.comp δ (C.comp ((fil.toP n).f k) (f.f k)) := by
      calc
        C.comp (C.comp (fil.split n j).inr (C.comp ((fil.toP (n + 1)).f j) (f.f j))) (A.d hjk)
            = C.comp (fil.split n j).inr
                (C.comp ((fil.toP (n + 1)).f j) (C.comp (f.f j) (A.d hjk))) := by
                rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp (fil.split n j).inr
              (C.comp ((fil.toP (n + 1)).f j) (C.comp (P.d hjk) (f.f k))) := by
              rw [f.comm hjk]
        _ = C.comp (fil.split n j).inr
              (C.comp (C.comp ((fil.toP (n + 1)).f j) (P.d hjk)) (f.f k)) := by
              rw [← C.comp_assoc ((fil.toP (n + 1)).f j)]
        _ = C.comp (fil.split n j).inr
              (C.comp (C.comp ((fil.F (n + 1)).d hjk) ((fil.toP (n + 1)).f k)) (f.f k)) := by
              rw [(fil.toP (n + 1)).comm hjk]
        _ = C.comp (C.comp (fil.split n j).inr ((fil.F (n + 1)).d hjk))
              (C.comp ((fil.toP (n + 1)).f k) (f.f k)) := by
              rw [C.comp_assoc ((fil.F (n + 1)).d hjk), ← C.comp_assoc (fil.split n j).inr]
        _ = C.comp (C.comp δ ((fil.step n).f k))
              (C.comp ((fil.toP (n + 1)).f k) (f.f k)) := by rw [← hδ_step]
        _ = C.comp δ (C.comp (C.comp ((fil.step n).f k) ((fil.toP (n + 1)).f k)) (f.f k)) := by
              rw [C.comp_assoc δ, ← C.comp_assoc ((fil.step n).f k)]
        _ = C.comp δ (C.comp ((fil.toP n).f k) (f.f k)) := by
              rw [(fil.exhaustive k).comm n]
    have h2 : C.comp (C.comp δ (L.h hjk)) (A.d hjk) =
        C.comp δ (C.comp ((fil.toP n).f k) (f.f k)) := by
      calc
        C.comp (C.comp δ (L.h hjk)) (A.d hjk)
            = C.comp δ (C.comp (L.h hjk) (A.d hjk)) := C.comp_assoc _ _ _
        _ = C.add (C.comp δ (C.comp (L.h hjk) (A.d hjk)))
              (C.zero (fil.Q n j) (A.obj k)) := (add_zero C _).symm
        _ = C.add (C.comp δ (C.comp (L.h hjk) (A.d hjk)))
              (C.comp (C.comp δ ((fil.F n).d hkl)) (L.h hkl)) := by
              rw [hδ_d, zero_comp]
        _ = C.comp δ (C.add (C.comp (L.h hjk) (A.d hjk))
              (C.comp ((fil.F n).d hkl) (L.h hkl))) := by
              rw [C.comp_assoc δ ((fil.F n).d hkl), ← C.comp_add]
        _ = C.comp δ (C.comp ((fil.toP n).f k) (f.f k)) := by rw [L.eq hjk hkl]
    have hcocyc :
        C.comp
          (C.add (C.comp (fil.split n j).inr (C.comp ((fil.toP (n + 1)).f j) (f.f j)))
            (C.neg (C.comp δ (L.h hjk))))
          (A.d hjk) = C.zero (fil.Q n j) (A.obj k) := by
      rw [C.add_comp, neg_comp, h1, h2, add_neg_cancel]
    exact proj_lift_acyclic (fil.Q_proj n j) hA hij hjk _ hcocyc
  let s : ∀ {i j : Int}, i + 1 = j → C.Hom (fil.Q n j) (A.obj i) :=
    fun hij => Classical.choose (hex hij)
  have hs : ∀ {i j : Int} (hij : i + 1 = j),
      C.comp (s hij) (A.d hij) =
        C.add
          (C.comp (fil.split n j).inr (C.comp ((fil.toP (n + 1)).f j) (f.f j)))
          (C.neg (C.comp
            (C.comp (fil.split n j).inr
              (C.comp ((fil.F (n + 1)).d (j := j + 1) rfl) (fil.split n (j + 1)).fst))
            (L.h (j := j + 1) rfl))) :=
    fun hij => Classical.choose_spec (hex hij)
  let h' : ∀ {i j : Int}, i + 1 = j → C.Hom ((fil.F (n + 1)).obj j) (A.obj i) :=
    fun {i j} hij =>
      C.add (C.comp (fil.split n j).fst (L.h hij)) (C.comp (fil.split n j).snd (s hij))
  have hcompat : ∀ {i j : Int} (hij : i + 1 = j),
      C.comp ((fil.step n).f j) (h' hij) = L.h hij := by
    intro i j hij
    dsimp [h']
    rw [← fil.split_inl n j, C.comp_add, ← C.comp_assoc, ← C.comp_assoc,
        (fil.split n j).inl_fst, (fil.split n j).inl_snd, C.id_comp, zero_comp, add_zero]
  have hinr : ∀ {i j : Int} (hij : i + 1 = j),
      C.comp (fil.split n j).inr (h' hij) = s hij := by
    intro i j hij
    dsimp [h']
    rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc,
        (fil.split n j).inr_fst, (fil.split n j).inr_snd, zero_comp, C.id_comp, C.zero_add]
  refine ⟨⟨h', ?_⟩, hcompat⟩
  intro i j k hij hjk
  cases hjk
  apply biprod_ext (fil.split n j)
  · rw [fil.split_inl n j, C.comp_add, ← C.comp_assoc, hcompat hij,
        ← C.comp_assoc, (fil.step n).comm rfl, C.comp_assoc, hcompat rfl,
        L.eq hij rfl, ← C.comp_assoc, (fil.exhaustive j).comm n]
  · have hterm : C.comp (fil.split n j).inr (C.comp ((fil.F (n + 1)).d (j := j + 1) rfl) (h' (j := j + 1) rfl)) =
        C.comp (C.comp (fil.split n j).inr (C.comp ((fil.F (n + 1)).d (j := j + 1) rfl) (fil.split n (j + 1)).fst))
          (L.h (j := j + 1) rfl) := by
      rw [← C.comp_assoc, ← diff_inr_factors fil n rfl, C.comp_assoc, hcompat rfl]
    rw [C.comp_add, ← C.comp_assoc (fil.split n j).inr (h' hij), hinr hij, hs hij, hterm, sub_add_cancel]

private noncomputable def buildLiftSeq {C : PreaddCat.{u}} {P A : CochainComplex C}
    (fil : SemiProjFiltration C P) (hA : IsAcyclic C A) (f : ChainMap P A) :
    (n : Nat) → LiftStep fil f n
  | 0 => liftStepZero fil f
  | n + 1 => (liftStepSucc fil hA f n (buildLiftSeq fil hA f n)).1

private theorem buildLiftSeq_compat {C : PreaddCat.{u}} {P A : CochainComplex C}
    (fil : SemiProjFiltration C P) (hA : IsAcyclic C A) (f : ChainMap P A)
    (n : Nat) {i j : Int} (hij : i + 1 = j) :
    C.comp ((fil.step n).f j) ((buildLiftSeq fil hA f (n + 1)).h hij) =
      (buildLiftSeq fil hA f n).h hij :=
  (liftStepSucc fil hA f n (buildLiftSeq fil hA f n)).2 hij

private theorem semiProj_isKProj (C : PreaddCat.{u}) (P : CochainComplex C)
    (hP : IsSemiProjective C P) : IsKProjective C P := by
  rcases hP with ⟨fil⟩
  intro A hA f
  let L := buildLiftSeq fil hA f
  have hex : ∀ {i j : Int} (hij : i + 1 = j),
      ∃ u : C.Hom (P.obj j) (A.obj i),
        ∀ n, C.comp ((fil.toP n).f j) u = (L n).h hij := by
    intro i j hij
    exact (fil.exhaustive j).exists_desc
      (fun n => (L n).h hij)
      (fun n => buildLiftSeq_compat fil hA f n hij)
  refine ⟨⟨fun hij => Classical.choose (hex hij), ?_⟩⟩
  intro i j k hij hjk
  have hfac_ij : ∀ n, C.comp ((fil.toP n).f j) (Classical.choose (hex hij)) = (L n).h hij :=
    Classical.choose_spec (hex hij)
  have hfac_jk : ∀ n, C.comp ((fil.toP n).f k) (Classical.choose (hex hjk)) = (L n).h hjk :=
    Classical.choose_spec (hex hjk)
  apply (fil.exhaustive j).uniq
  intro n
  dsimp [zeroChainMap]
  rw [neg_zero, add_zero, C.comp_add, ← C.comp_assoc, hfac_ij n,
      ← C.comp_assoc, (fil.toP n).comm hjk, C.comp_assoc, hfac_jk n, (L n).eq hij hjk]

/-! ### Part 2: Stability of semi-projectivity and K-projectivity under enlargement -/

private def mapChainMap {C D : PreaddCat.{u}} (F : AddFunctor C D)
    {X Y : CochainComplex C} (u : ChainMap X Y) : ChainMap (mapComplex F X) (mapComplex F Y) where
  f k := F.map (u.f k)
  comm {i j} h := by
    dsimp [mapComplex]
    rw [← F.map_comp, u.comm h, F.map_comp]

private def mapBiproduct {C D : PreaddCat.{u}} (F : AddFunctor C D)
    {A B M : C.Obj} (bp : Biproduct C A B M) : Biproduct D (F.obj A) (F.obj B) (F.obj M) where
  inl := F.map bp.inl
  inr := F.map bp.inr
  fst := F.map bp.fst
  snd := F.map bp.snd
  inl_fst := by rw [← F.map_comp, bp.inl_fst, F.map_id]
  inr_snd := by rw [← F.map_comp, bp.inr_snd, F.map_id]
  inl_snd := by rw [← F.map_comp, bp.inl_snd, map_zero]
  inr_fst := by rw [← F.map_comp, bp.inr_fst, map_zero]
  total := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, bp.total, F.map_id]

private theorem mapComplex_semiProj {C C' : PreaddCat.{u}} (i : AddFunctor C C')
    (hcol : PreservesSeqColimits i)
    (hproj : ∀ Q : C.Obj, IsProjective C Q → IsProjective C' (i.obj Q))
    (P : CochainComplex C) (hP : IsSemiProjective C P) :
    IsSemiProjective C' (mapComplex i P) := by
  rcases hP with ⟨fil⟩
  refine ⟨{
    F := fun n => mapComplex i (fil.F n)
    step := fun n => mapChainMap i (fil.step n)
    toP := fun n => mapChainMap i (fil.toP n)
    base_zero := fun k => by
      dsimp [mapComplex]
      rw [← i.map_id, fil.base_zero k, map_zero]
    exhaustive := fun k => hcol _ _ _ (fil.exhaustive k)
    Q := fun n k => i.obj (fil.Q n k)
    Q_proj := fun n k => hproj _ (fil.Q_proj n k)
    split := fun n k => mapBiproduct i (fil.split n k)
    split_inl := fun n k => by
      dsimp [mapBiproduct, mapChainMap]
      rw [fil.split_inl n k]
    diff_quot_zero := fun n {a b} h => by
      dsimp [mapBiproduct, mapComplex]
      rw [← i.map_comp, ← i.map_comp, fil.diff_quot_zero n h, map_zero]
  }⟩

/-! ### Part 3: K-projective complexes compute Hom in D(C) via K(C) -/

private def eqHom {C : PreaddCat.{u}} (X : CochainComplex C) {a b : Int} (e : a = b) :
    C.Hom (X.obj a) (X.obj b) :=
  e ▸ C.id (X.obj a)

private theorem eqHom_rfl {C : PreaddCat.{u}} (X : CochainComplex C) (a : Int) :
    eqHom X (rfl : a = a) = C.id (X.obj a) := rfl

private theorem eqHom_d {C : PreaddCat.{u}} (X : CochainComplex C)
    {a b c d : Int} (e1 : a = b) (e2 : c = d) (h1 : a + 1 = c) (h2 : b + 1 = d) :
    C.comp (eqHom X e1) (X.d h2) = C.comp (X.d h1) (eqHom X e2) := by
  cases e1; cases e2
  rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

private theorem eqHom_trans {C : PreaddCat.{u}} (X : CochainComplex C)
    {a b c : Int} (e1 : a = b) (e2 : b = c) :
    C.comp (eqHom X e1) (eqHom X e2) = eqHom X (e1.trans e2) := by
  cases e1; cases e2
  exact C.id_comp _

private theorem idx_eq_fst {C : PreaddCat.{u}} {P X Y M : CochainComplex C}
    {s : ChainMap X Y} (mc : IsMappingCone s M) {u v : ChainMap P M}
    (H : ChainHomotopy u v) {a b c : Int} (hab : a = b) (ha : a + 1 = c) (hb : b + 1 = c) :
    C.comp (H.h ha) (C.comp (mc.biprod a).fst (eqHom X ha)) =
      C.comp (H.h hb) (C.comp (mc.biprod b).fst (eqHom X hb)) := by
  cases hab; rfl

private theorem eqHom_s {C : PreaddCat.{u}} {X Y : CochainComplex C}
    (s : ChainMap X Y) {a b c : Int} (hab : a = b) (hac : a = c) (hbc : c = b) :
    C.comp (eqHom X hac.symm) (hab ▸ s.f a) = C.comp (s.f c) (eqHom Y hbc) := by
  cases hab; cases hac; rw [eqHom_rfl, eqHom_rfl, C.id_comp, C.comp_id]

private theorem idx_eq_inr {C : PreaddCat.{u}} {P X Y M : CochainComplex C}
    {s : ChainMap X Y} (mc : IsMappingCone s M) {u v : ChainMap P Y}
    (H : ChainHomotopy u v) {a b c : Int} (hab : a = b) (ha : a + 1 = c) (hb : b + 1 = c) :
    C.comp (C.neg (H.h ha)) (C.comp (eqHom Y hab) (mc.biprod b).inr) =
      C.comp (C.neg (H.h hb)) (mc.biprod b).inr := by
  cases hab; rw [eqHom_rfl, C.id_comp]

private theorem cone_d_fst {C : PreaddCat.{u}} {X Y M : CochainComplex C}
    {s : ChainMap X Y} (mc : IsMappingCone s M) {i j : Int} (h : i + 1 = j) :
    C.comp (M.d h) (mc.biprod j).fst =
      C.comp (mc.biprod i).fst (C.neg (X.d (congrArg (· + 1) h))) := by
  apply biprod_ext (mc.biprod i)
  · rw [← C.comp_assoc, mc.d_inl h, C.add_comp, C.comp_assoc, C.comp_assoc,
        (mc.biprod j).inl_fst, (mc.biprod j).inr_fst, C.comp_id, comp_zero, add_zero,
        ← C.comp_assoc, (mc.biprod i).inl_fst, C.id_comp]
  · rw [← C.comp_assoc, mc.d_inr h, C.comp_assoc, (mc.biprod j).inr_fst, comp_zero,
        ← C.comp_assoc, (mc.biprod i).inr_fst, zero_comp]

private theorem cone_d_snd {C : PreaddCat.{u}} {X Y M : CochainComplex C}
    {s : ChainMap X Y} (mc : IsMappingCone s M) {i j : Int} (h : i + 1 = j) :
    C.comp (M.d h) (mc.biprod j).snd =
      C.add
        (C.comp (mc.biprod i).fst (h ▸ s.f (i + 1)))
        (C.comp (mc.biprod i).snd (Y.d h)) := by
  apply biprod_ext (mc.biprod i)
  · rw [← C.comp_assoc, mc.d_inl h, C.add_comp, C.comp_assoc, C.comp_assoc,
        (mc.biprod j).inl_snd, (mc.biprod j).inr_snd, comp_zero, C.comp_id, C.zero_add,
        C.comp_add, ← C.comp_assoc, ← C.comp_assoc, (mc.biprod i).inl_fst,
        (mc.biprod i).inl_snd, C.id_comp, zero_comp, add_zero]
  · rw [← C.comp_assoc, mc.d_inr h, C.comp_assoc, (mc.biprod j).inr_snd, C.comp_id,
        C.comp_add, ← C.comp_assoc, ← C.comp_assoc, (mc.biprod i).inr_fst,
        (mc.biprod i).inr_snd, zero_comp, C.id_comp, C.zero_add]

private def unshiftComplex {C : PreaddCat.{u}} (M : CochainComplex C) : CochainComplex C where
  obj k := M.obj (k - 1)
  d {i j} h := C.neg (M.d (show (i - 1) + 1 = j - 1 by omega))
  d_comp_d {i j k} hij hjk := by
    rw [neg_comp, comp_neg, neg_neg, M.d_comp_d]

private theorem isAcyclic_unshift {C : PreaddCat.{u}} {M : CochainComplex C}
    (hM : IsAcyclic C M) : IsAcyclic C (unshiftComplex M) := by
  intro i j k hij hjk
  have hij' : (i - 1) + 1 = j - 1 := by omega
  have hjk' : (j - 1) + 1 = k - 1 := by omega
  rcases hM hij' hjk' with ⟨Z, ι, p, hker, hepi, hpι⟩
  refine ⟨Z, ι, C.neg p, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · dsimp [unshiftComplex]
      rw [comp_neg, hker.1, neg_zero]
    · intro W g hg
      dsimp [unshiftComplex] at g hg
      have hg' : C.comp g (M.d hjk') = C.zero W (M.obj (k - 1)) := by
        rw [comp_neg] at hg
        calc
          C.comp g (M.d hjk') = C.neg (C.neg (C.comp g (M.d hjk'))) := (neg_neg C _).symm
          _ = C.neg (C.zero W (M.obj (k - 1))) := by rw [hg]
          _ = C.zero W (M.obj (k - 1)) := neg_zero C _ _
      exact hker.2 g hg'
  · intro W u v huv
    change C.comp (C.neg p) u = C.comp (C.neg p) v at huv
    rw [neg_comp, neg_comp] at huv
    have huv' : C.comp p u = C.comp p v := by
      calc
        C.comp p u = C.neg (C.neg (C.comp p u)) := (neg_neg C _).symm
        _ = C.neg (C.neg (C.comp p v)) := by rw [huv]
        _ = C.comp p v := neg_neg C _
    exact hepi u v huv'
  · dsimp [unshiftComplex]
    rw [neg_comp, hpι]

private theorem cone_postcomp_inj {C : PreaddCat.{u}} {P X Y M : CochainComplex C}
    {s : ChainMap X Y} (hP : IsKProjective C P) (mc : IsMappingCone s M) (hM : IsAcyclic C M)
    (f g : ChainMap P X)
    (hH : Nonempty (ChainHomotopy (compChainMap f s) (compChainMap g s))) :
    Nonempty (ChainHomotopy f g) := by
  rcases hH with ⟨H⟩
  let δf : (k : Int) → C.Hom (P.obj k) (X.obj k) := fun k => C.add (f.f k) (C.neg (g.f k))
  have hδ_comm : ∀ {i j : Int} (h : i + 1 = j),
      C.comp (δf i) (X.d h) = C.comp (P.d h) (δf j) := by
    intro i j h
    dsimp [δf]
    rw [C.add_comp, neg_comp, f.comm h, g.comm h, C.comp_add, comp_neg]
  let ψ : ChainMap P (unshiftComplex M) := {
    f := fun k =>
      let ek : (k - 1) + 1 = k := Int.sub_add_cancel k 1
      C.add
        (C.comp (δf k) (C.comp (eqHom X ek.symm) (mc.biprod (k - 1)).inl))
        (C.comp (C.neg (H.h ek)) (mc.biprod (k - 1)).inr)
    comm := fun {i j} h => by
      cases h
      dsimp [unshiftComplex]
      have ei : (i - 1) + 1 = i := Int.sub_add_cancel i 1
      have ej : ((i + 1) - 1) + 1 = i + 1 := Int.sub_add_cancel (i + 1) 1
      have hstep : (i - 1) + 1 = (i + 1) - 1 := by omega
      have h1 : C.comp (C.comp (δf i) (C.comp (eqHom X ei.symm) (mc.biprod (i - 1)).inl))
          (C.neg (M.d hstep)) =
          C.add
            (C.comp (P.d (j := i + 1) rfl)
              (C.comp (δf (i + 1)) (C.comp (eqHom X ej.symm) (mc.biprod ((i + 1) - 1)).inl)))
            (C.neg (C.comp (δf i) (C.comp (s.f i)
              (C.comp (eqHom Y (show i = (i + 1) - 1 by omega)) (mc.biprod ((i + 1) - 1)).inr)))) := by
        rw [comp_neg, C.comp_assoc (δf i), C.comp_assoc (eqHom X ei.symm),
            mc.d_inl hstep, C.comp_add, C.comp_add, neg_add]
        have ha : C.neg (C.comp (δf i) (C.comp (eqHom X ei.symm)
            (C.comp (C.neg (X.d (congrArg (· + 1) hstep))) (mc.biprod ((i + 1) - 1)).inl))) =
            C.comp (P.d (j := i + 1) rfl)
              (C.comp (δf (i + 1)) (C.comp (eqHom X ej.symm) (mc.biprod ((i + 1) - 1)).inl)) := by
          rw [neg_comp, comp_neg, comp_neg, neg_neg,
              ← C.comp_assoc (eqHom X ei.symm),
              eqHom_d X ei.symm ej.symm (show i + 1 = i + 1 from rfl) (congrArg (· + 1) hstep),
              ← C.comp_assoc (δf i), ← C.comp_assoc (δf i) (X.d rfl),
              hδ_comm rfl, C.comp_assoc (P.d rfl), C.comp_assoc (P.d rfl),
              C.comp_assoc (δf (i + 1))]
        have hb : C.comp (δf i) (C.comp (eqHom X ei.symm)
            (C.comp (hstep ▸ s.f ((i - 1) + 1)) (mc.biprod ((i + 1) - 1)).inr)) =
            C.comp (δf i) (C.comp (s.f i)
              (C.comp (eqHom Y (show i = (i + 1) - 1 by omega)) (mc.biprod ((i + 1) - 1)).inr)) := by
          rw [← C.comp_assoc (eqHom X ei.symm),
              eqHom_s s hstep ei (show i = (i + 1) - 1 by omega),
              C.comp_assoc (s.f i)]
        rw [ha, hb]
      have h2 : C.comp (C.comp (C.neg (H.h ei)) (mc.biprod (i - 1)).inr) (C.neg (M.d hstep)) =
          C.comp (C.comp (H.h ei) (Y.d ei))
            (C.comp (eqHom Y (show i = (i + 1) - 1 by omega)) (mc.biprod ((i + 1) - 1)).inr) := by
        rw [comp_neg, neg_comp, neg_comp, neg_neg, C.comp_assoc (H.h ei), mc.d_inr hstep,
            ← C.comp_assoc (H.h ei)]
        have hY : Y.d hstep = C.comp (Y.d ei) (eqHom Y (show i = (i + 1) - 1 by omega)) := by
          have := eqHom_d Y (rfl : i - 1 = i - 1) (show i = (i + 1) - 1 by omega) ei hstep
          rw [eqHom_rfl, C.id_comp] at this
          exact this
        rw [hY, ← C.comp_assoc (H.h ei), C.comp_assoc]
      have hhom : C.add (C.comp (H.h ei) (Y.d ei)) (C.comp (P.d (j := i + 1) rfl) (H.h (j := i + 1) rfl)) =
          C.comp (δf i) (s.f i) := by
        have := H.homotopy ei (show i + 1 = i + 1 from rfl)
        dsimp [compChainMap, δf] at this ⊢
        rw [C.add_comp, neg_comp]
        exact this
      have hcomb : C.add (C.neg (C.comp (δf i) (s.f i))) (C.comp (H.h ei) (Y.d ei)) =
          C.neg (C.comp (P.d (j := i + 1) rfl) (H.h (j := i + 1) rfl)) := by
        have hsum : C.add (C.comp (δf i) (s.f i))
            (C.add (C.neg (C.comp (δf i) (s.f i))) (C.comp (H.h ei) (Y.d ei))) =
            C.add (C.comp (δf i) (s.f i))
              (C.neg (C.comp (P.d (j := i + 1) rfl) (H.h (j := i + 1) rfl))) := by
          rw [← C.add_assoc, add_neg_cancel, C.zero_add, ← hhom,
              C.add_assoc, add_neg_cancel, add_zero]
        exact add_left_cancel C hsum
      have hH_ej : C.comp (C.neg (H.h (j := i + 1) rfl))
          (C.comp (eqHom Y (show i = (i + 1) - 1 by omega)) (mc.biprod ((i + 1) - 1)).inr) =
          C.comp (C.neg (H.h ej)) (mc.biprod ((i + 1) - 1)).inr :=
        idx_eq_inr mc H (show i = (i + 1) - 1 by omega) rfl ej
      rw [C.add_comp, h1, h2, C.add_assoc, ← C.comp_assoc (δf i) (s.f i), ← neg_comp,
          ← C.add_comp, hcomb, ← comp_neg, C.comp_assoc (P.d rfl), hH_ej, ← C.comp_add]
  }
  rcases hP (unshiftComplex M) (isAcyclic_unshift hM) ψ with ⟨K⟩
  refine ⟨⟨fun {i j} hij =>
      C.comp (K.h hij) (C.comp (mc.biprod (i - 1)).fst (eqHom X (Int.sub_add_cancel i 1))),
    ?_⟩⟩
  intro i j k hij hjk
  cases hij; cases hjk
  have hk := K.homotopy (i := i) (j := i + 1) (k := i + 1 + 1) rfl rfl
  dsimp [zeroChainMap, unshiftComplex, ψ] at hk
  rw [neg_zero, add_zero] at hk
  have e_i : (i - 1) + 1 = i := Int.sub_add_cancel i 1
  have e_j : ((i + 1) - 1) + 1 = i + 1 := Int.sub_add_cancel (i + 1) 1
  have hstep : (i - 1) + 1 = (i + 1) - 1 := by omega
  have hfst := congrArg (fun u => C.comp u (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j))) hk
  have hrhs : C.comp
      (C.add
        (C.comp (δf (i + 1)) (C.comp (eqHom X e_j.symm) (mc.biprod ((i + 1) - 1)).inl))
        (C.comp (C.neg (H.h e_j)) (mc.biprod ((i + 1) - 1)).inr))
      (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) = δf (i + 1) := by
    rw [C.add_comp,
        C.comp_assoc (δf (i + 1)), C.comp_assoc (eqHom X e_j.symm),
        ← C.comp_assoc (mc.biprod ((i + 1) - 1)).inl,
        (mc.biprod ((i + 1) - 1)).inl_fst, C.id_comp,
        eqHom_trans, eqHom_rfl, C.comp_id,
        C.comp_assoc (C.neg (H.h e_j)), ← C.comp_assoc (mc.biprod ((i + 1) - 1)).inr,
        (mc.biprod ((i + 1) - 1)).inr_fst, zero_comp, comp_zero, add_zero]
  have hmid : C.comp (C.neg (M.d hstep)) (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) =
      C.comp (C.comp (mc.biprod (i - 1)).fst (eqHom X e_i)) (X.d (i := i) (j := i + 1) rfl) := by
    rw [← C.comp_assoc (C.neg (M.d hstep)), neg_comp, cone_d_fst mc hstep, comp_neg, neg_neg,
        C.comp_assoc (mc.biprod (i - 1)).fst,
        ← eqHom_d X e_i e_j (congrArg (· + 1) hstep) (show i + 1 = i + 1 from rfl),
        ← C.comp_assoc (mc.biprod (i - 1)).fst]
  have hlhs1 : C.comp (C.comp (K.h (i := i) (j := i + 1) rfl) (C.neg (M.d hstep)))
      (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) =
      C.comp (C.comp (K.h (i := i) (j := i + 1) rfl)
        (C.comp (mc.biprod (i - 1)).fst (eqHom X e_i))) (X.d (i := i) (j := i + 1) rfl) := by
    let kh : C.Hom (P.obj (i + 1)) (M.obj (i - 1)) := K.h (i := i) (j := i + 1) rfl
    change C.comp (C.comp kh (C.neg (M.d hstep)))
        (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) =
      C.comp (C.comp kh (C.comp (mc.biprod (i - 1)).fst (eqHom X e_i)))
        (X.d (i := i) (j := i + 1) rfl)
    rw [C.comp_assoc kh, hmid, ← C.comp_assoc kh]
  calc
    C.add
      (C.comp (C.comp (K.h (i := i) (j := i + 1) rfl)
        (C.comp (mc.biprod (i - 1)).fst (eqHom X e_i))) (X.d (i := i) (j := i + 1) rfl))
      (C.comp (P.d (i := i + 1) (j := i + 1 + 1) rfl)
        (C.comp (K.h (i := i + 1) (j := i + 1 + 1) rfl)
          (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j))))
        = C.add
            (C.comp (C.comp (K.h (i := i) (j := i + 1) rfl) (C.neg (M.d hstep)))
              (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)))
            (C.comp (C.comp (P.d (i := i + 1) (j := i + 1 + 1) rfl)
              (K.h (i := i + 1) (j := i + 1 + 1) rfl))
              (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j))) := by
              rw [hlhs1, C.comp_assoc (P.d rfl)]
    _ = C.comp
          (C.add
            (C.comp (K.h (i := i) (j := i + 1) rfl) (C.neg (M.d hstep)))
            (C.comp (P.d (i := i + 1) (j := i + 1 + 1) rfl)
              (K.h (i := i + 1) (j := i + 1 + 1) rfl)))
          (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) := (C.add_comp _ _ _).symm
    _ = C.comp
          (C.add
            (C.comp (δf (i + 1)) (C.comp (eqHom X e_j.symm) (mc.biprod ((i + 1) - 1)).inl))
            (C.comp (C.neg (H.h e_j)) (mc.biprod ((i + 1) - 1)).inr))
          (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X e_j)) := hfst
    _ = δf (i + 1) := hrhs

private theorem cone_postcomp_surj {C : PreaddCat.{u}} {P X Y M : CochainComplex C}
    {s : ChainMap X Y} (hP : IsKProjective C P) (mc : IsMappingCone s M) (hM : IsAcyclic C M)
    (g : ChainMap P Y) :
    ∃ f : ChainMap P X, Nonempty (ChainHomotopy (compChainMap f s) g) := by
  let ιg : ChainMap P M := {
    f := fun k => C.comp (g.f k) (mc.biprod k).inr
    comm := fun {i j} h => by
      rw [C.comp_assoc, mc.d_inr h, ← C.comp_assoc, g.comm h, C.comp_assoc]
  }
  rcases hP M hM ιg with ⟨H⟩
  let f : ChainMap P X := {
    f := fun k =>
      let ek : (k - 1) + 1 = k := Int.sub_add_cancel k 1
      C.comp (H.h ek) (C.comp (mc.biprod (k - 1)).fst (eqHom X ek))
    comm := fun {i j} h => by
      cases h
      have ei : (i - 1) + 1 = i := Int.sub_add_cancel i 1
      have ej : ((i + 1) - 1) + 1 = i + 1 := Int.sub_add_cancel (i + 1) 1
      have hh := H.homotopy ei (show i + 1 = i + 1 from rfl)
      dsimp [zeroChainMap, ιg] at hh
      rw [neg_zero, add_zero] at hh
      have hfst := congrArg (fun u => C.comp u (mc.biprod i).fst) hh
      rw [C.add_comp, C.comp_assoc (g.f i), (mc.biprod i).inr_fst, comp_zero,
          C.comp_assoc (H.h ei), cone_d_fst mc ei, comp_neg, comp_neg,
          C.comp_assoc (P.d rfl)] at hfst
      have h1 : C.comp (P.d (j := i + 1) rfl) (C.comp (H.h (j := i + 1) rfl) (mc.biprod i).fst) =
          C.comp (H.h ei) (C.comp (mc.biprod (i - 1)).fst (X.d (congrArg (· + 1) ei))) := by
        rw [C.add_comm] at hfst
        exact sub_eq_zero_iff C hfst
      have h2 := congrArg (fun u => C.comp u (eqHom X (show i + 1 = i + 1 from rfl))) h1
      have hleft : C.comp (C.comp (H.h ei) (C.comp (mc.biprod (i - 1)).fst (eqHom X ei)))
          (X.d (j := i + 1) rfl) =
          C.comp (C.comp (H.h ei) (C.comp (mc.biprod (i - 1)).fst (X.d (congrArg (· + 1) ei))))
            (eqHom X (show i + 1 = i + 1 from rfl)) := by
        rw [C.comp_assoc (H.h ei), C.comp_assoc (mc.biprod (i - 1)).fst,
            eqHom_d X ei (rfl : i + 1 = i + 1) (congrArg (· + 1) ei) rfl,
            ← C.comp_assoc (mc.biprod (i - 1)).fst, ← C.comp_assoc (H.h ei)]
      have hright : C.comp (P.d (j := i + 1) rfl)
          (C.comp (H.h ej) (C.comp (mc.biprod ((i + 1) - 1)).fst (eqHom X ej))) =
          C.comp (C.comp (P.d (j := i + 1) rfl) (C.comp (H.h (j := i + 1) rfl) (mc.biprod i).fst))
            (eqHom X (show i + 1 = i + 1 from rfl)) := by
        rw [idx_eq_fst mc H (show (i + 1) - 1 = i by omega) ej rfl,
            eqHom_rfl, C.comp_id, C.comp_id]
      dsimp only
      rw [hleft, hright]
      exact h2.symm
  }
  refine ⟨f, ⟨⟨fun {i j} hij => C.comp (C.neg (H.h hij)) (mc.biprod i).snd, ?_⟩⟩⟩
  intro i j k hij hjk
  cases hij; cases hjk
  have hh := H.homotopy (i := i) (j := i + 1) (k := i + 1 + 1) rfl rfl
  dsimp [zeroChainMap, ιg] at hh
  rw [neg_zero, add_zero] at hh
  have hsnd := congrArg (fun u => C.comp u (mc.biprod (i + 1)).snd) hh
  rw [C.add_comp, C.comp_assoc (g.f (i + 1)), (mc.biprod (i + 1)).inr_snd, C.comp_id,
      C.comp_assoc (H.h rfl), cone_d_snd mc rfl, C.comp_add,
      C.comp_assoc (P.d rfl)] at hsnd
  have hf_eq : C.comp (f.f (i + 1)) (s.f (i + 1)) =
      C.comp (H.h (i := i) (j := i + 1) rfl) (C.comp (mc.biprod i).fst (s.f (i + 1))) := by
    dsimp [f]
    rw [idx_eq_fst mc H (show (i + 1) - 1 = i by omega) (Int.sub_add_cancel (i + 1) 1) rfl,
        eqHom_rfl, C.comp_id, C.comp_assoc]
  dsimp [compChainMap]
  rw [hf_eq]
  have hsum : C.add (C.comp (H.h (i := i) (j := i + 1) rfl) (C.comp (mc.biprod i).fst (s.f (i + 1))))
      (C.add (C.comp (C.comp (H.h (i := i) (j := i + 1) rfl) (mc.biprod i).snd) (Y.d rfl))
        (C.comp (P.d rfl) (C.comp (H.h (i := i + 1) (j := i + 1 + 1) rfl) (mc.biprod (i + 1)).snd))) =
      g.f (i + 1) := by
    rw [← C.add_assoc, C.comp_assoc (H.h rfl)]
    exact hsnd
  have hneg : C.add
      (C.comp (C.comp (C.neg (H.h (i := i) (j := i + 1) rfl)) (mc.biprod i).snd) (Y.d rfl))
      (C.comp (P.d rfl) (C.comp (C.neg (H.h (i := i + 1) (j := i + 1 + 1) rfl)) (mc.biprod (i + 1)).snd)) =
      C.neg (C.add (C.comp (C.comp (H.h (i := i) (j := i + 1) rfl) (mc.biprod i).snd) (Y.d rfl))
        (C.comp (P.d rfl) (C.comp (H.h (i := i + 1) (j := i + 1 + 1) rfl) (mc.biprod (i + 1)).snd))) := by
    rw [neg_add, neg_comp, neg_comp, neg_comp, comp_neg]
  rw [hneg]
  exact neg_eq_sub_of_add_eq C hsum

end OMA.S_mo_496693

theorem OMA.solution : type_of% @OMA.S_mo_496693.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_496693.semiProj_isKProj
  · intro C C' i hcol hproj P hP
    have hsemi := OMA.S_mo_496693.mapComplex_semiProj i hcol hproj P hP
    exact ⟨hsemi, OMA.S_mo_496693.semiProj_isKProj C' (OMA.S_mo_496693.mapComplex i P) hsemi⟩
  · intro C P X Y M s hP hmc hM
    rcases hmc with ⟨mc⟩
    exact ⟨OMA.S_mo_496693.cone_postcomp_inj hP mc hM,
           OMA.S_mo_496693.cone_postcomp_surj hP mc hM⟩
