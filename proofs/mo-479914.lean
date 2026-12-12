import OMAStatements.S_mo_479914

open OMA.S_mo_479914

namespace OMA.P_mo_479914

/-! ### Group & Action Basic Lemmas -/

private theorem grp_mul_left_cancel (G : FinGroup) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_eq_inv_of_mul_eq_one (G : FinGroup) {a b : G.carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply grp_mul_left_cancel G (a := a)
  rw [h, G.mul_inv]

private theorem grp_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  symm
  exact grp_eq_inv_of_mul_eq_one G (G.one_mul G.one)

private theorem grp_inv_inv (G : FinGroup) (a : G.carrier) : G.inv (G.inv a) = a := by
  symm
  exact grp_eq_inv_of_mul_eq_one G (G.inv_mul a)

private theorem grp_inv_mul (G : FinGroup) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply grp_eq_inv_of_mul_eq_one G
  rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a), G.mul_inv, G.one_mul, G.mul_inv]

private theorem act_inv_act {G : FinGroup} {X : Type} (A : GAction G X) (g : G.carrier) (x : X) :
    A.act (G.inv g) (A.act g x) = x := by
  rw [← A.mul_act, G.inv_mul, A.one_act]

private theorem act_act_inv {G : FinGroup} {X : Type} (A : GAction G X) (g : G.carrier) (x : X) :
    A.act g (A.act (G.inv g) x) = x := by
  rw [← A.mul_act, G.mul_inv, A.one_act]

/-! ### Part 1a: Exact Right-Adjoint Universal Property of `CoindH` -/

private def coindHAction (G : FinGroup) (H : Subgroup G) {T : Type}
    (B : SubgroupAction G H T) : GAction G (CoindH G H B) where
  act := fun g f =>
    ⟨fun x => f.val (G.mul (G.inv g) x),
     fun x h hh =>
       (congrArg f.val (G.mul_assoc (G.inv g) x h).symm).trans
         (f.property (G.mul (G.inv g) x) h hh)⟩
  one_act := fun f => by
    apply Subtype.ext
    funext x
    change f.val (G.mul (G.inv G.one) x) = f.val x
    rw [grp_inv_one, G.one_mul]
  mul_act := fun g1 g2 f => by
    apply Subtype.ext
    funext x
    change f.val (G.mul (G.inv (G.mul g1 g2)) x) =
      f.val (G.mul (G.inv g2) (G.mul (G.inv g1) x))
    rw [grp_inv_mul, G.mul_assoc]

private theorem coind_adjunction (G : FinGroup) (H : Subgroup G) (S T : Type)
    (A : GAction G S) (B : SubgroupAction G H T) :
    ∃ (C : GAction G (CoindH G H B))
      (toH : GMap A C → HMap (resHAction G H A) B)
      (ofH : HMap (resHAction G H A) B → GMap A C),
      IsCoindHAction G H B C ∧
      (∀ φ, ofH (toH φ) = φ) ∧
      (∀ ψ, toH (ofH ψ) = ψ) := by
  let C := coindHAction G H B
  let toH : GMap A C → HMap (resHAction G H A) B := fun φ =>
    { toFun := fun s => (φ.toFun s).val G.one
      map_act := fun {h} hh s => by
        change (φ.toFun (A.act h s)).val G.one = B.act h hh ((φ.toFun s).val G.one)
        rw [φ.map_act h s]
        change (φ.toFun s).val (G.mul (G.inv h) G.one) = B.act h hh ((φ.toFun s).val G.one)
        rw [G.mul_one, ← G.one_mul (G.inv h)]
        have hEq := (φ.toFun s).property G.one (G.inv h) (H.inv_mem hh)
        rw [hEq]
        have hSub : ∀ {h1 h2 : G.carrier} (heq : h1 = h2) (hh1 : H.mem h1) (hh2 : H.mem h2) (t : T),
            B.act h1 hh1 t = B.act h2 hh2 t := fun heq _ _ _ => by subst heq; rfl
        exact hSub (grp_inv_inv G h) (H.inv_mem (H.inv_mem hh)) hh ((φ.toFun s).val G.one) }
  let ofH : HMap (resHAction G H A) B → GMap A C := fun ψ =>
    { toFun := fun s =>
        ⟨fun g => ψ.toFun (A.act (G.inv g) s),
         fun g h hh => by
           dsimp only
           rw [grp_inv_mul, A.mul_act]
           exact ψ.map_act (H.inv_mem hh) (A.act (G.inv g) s)⟩
      map_act := fun g1 s => by
        apply Subtype.ext
        funext g2
        change ψ.toFun (A.act (G.inv g2) (A.act g1 s)) =
          ψ.toFun (A.act (G.inv (G.mul (G.inv g1) g2)) s)
        rw [grp_inv_mul, grp_inv_inv, A.mul_act] }
  refine ⟨C, toH, ofH, fun _ _ _ => rfl, ?_, ?_⟩
  · intro φ
    cases φ with | mk f hf =>
    dsimp only [toH, ofH]
    congr 1
    funext s
    apply Subtype.ext
    funext g
    change (f (A.act (G.inv g) s)).val G.one = (f s).val g
    rw [hf (G.inv g) s]
    change (f s).val (G.mul (G.inv (G.inv g)) G.one) = (f s).val g
    rw [grp_inv_inv, G.mul_one]
  · intro ψ
    cases ψ with | mk f hf =>
    dsimp only [toH, ofH]
    congr 1
    funext s
    rw [grp_inv_one, A.one_act]

/-! ### Part 1b: Left Coset Action, Exponential Action, and Orbit-Stabilizer Equivalence -/

private def leftCosetAction (G : FinGroup) (H : Subgroup G) : GAction G (LeftCoset G H) where
  act := fun g1 =>
    Quot.lift (fun g2 => mkCoset G H (G.mul g1 g2))
      (fun a b hab => Quot.sound (by
        change H.mem (G.mul (G.inv (G.mul g1 b)) (G.mul g1 a))
        rw [grp_inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv g1) g1 a, G.inv_mul, G.one_mul]
        exact hab))
  one_act := fun q => by
    induction q using Quot.ind with | _ g =>
    exact congrArg (mkCoset G H) (G.one_mul g)
  mul_act := fun g1 g2 q => by
    induction q using Quot.ind with | _ g =>
    exact congrArg (mkCoset G H) (G.mul_assoc g1 g2 g)

private def expAction (G : FinGroup) {Emb : Type} (actE : GAction G Emb) (I : Type) :
    GAction G (Emb → I) where
  act := fun g f σ => f (actE.act (G.inv g) σ)
  one_act := fun f => by
    funext σ
    rw [grp_inv_one, actE.one_act]
  mul_act := fun g1 g2 f => by
    funext σ
    rw [grp_inv_mul, actE.mul_act]

private theorem coind_triv_equiv_exp (G : FinGroup) (H : Subgroup G) (I : Type) :
    ∃ (C : GAction G (CoindH G H (trivHAction G H I)))
      (L : GAction G (LeftCoset G H))
      (E : GAction G (LeftCoset G H → I))
      (e : GEquiv C E),
      IsCoindHAction G H (trivHAction G H I) C ∧
      IsLeftCosetAction G H L ∧
      IsExpAction G L I E ∧
      ∀ f g, e.toMap.toFun f (mkCoset G H g) = f.val g := by
  let C := coindHAction G H (trivHAction G H I)
  let L := leftCosetAction G H
  let E := expAction G L I
  let toMap : GMap C E :=
    { toFun := fun f =>
        Quot.lift f.val (fun a b hab => by
          have hEq : a = G.mul b (G.mul (G.inv b) a) := by
            rw [← G.mul_assoc, G.mul_inv, G.one_mul]
          rw [hEq]
          exact f.property b (G.mul (G.inv b) a) hab)
      map_act := fun g f => by
        funext q
        induction q using Quot.ind with | _ x =>
        rfl }
  let invMap : GMap E C :=
    { toFun := fun ψ =>
        ⟨fun g => ψ (mkCoset G H g),
         fun g h hh => by
           apply congrArg ψ
           apply Quot.sound
           change H.mem (G.mul (G.inv g) (G.mul g h))
           rw [← G.mul_assoc, G.inv_mul, G.one_mul]
           exact hh⟩
      map_act := fun g ψ => by
        apply Subtype.ext
        funext x
        rfl }
  refine ⟨C, L, E, ⟨toMap, invMap, ?_, ?_⟩,
          fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro f
    apply Subtype.ext
    funext g
    rfl
  · intro ψ
    funext q
    induction q using Quot.ind with | _ g =>
    rfl

private def stabSubgroup {G : FinGroup} {X : Type} (A : GAction G X) (x : X) : Subgroup G where
  mem := fun g => A.act g x = x
  one_mem := A.one_act x
  mul_mem := fun {a b} ha hb => by rw [A.mul_act, hb, ha]
  inv_mem := fun {a} ha => by
    have h1 := congrArg (A.act (G.inv a)) ha
    rw [act_inv_act] at h1
    exact h1.symm

private def orbitAction {G : FinGroup} {X : Type} (A : GAction G X) (x : X) :
    GAction G (OrbitSub A x) where
  act := fun g y => ⟨A.act g y.val, by
    rcases y.property with ⟨k, hk⟩
    exact ⟨G.mul g k, by rw [A.mul_act, hk]⟩⟩
  one_act := fun y => Subtype.ext (A.one_act y.val)
  mul_act := fun g1 g2 y => Subtype.ext (A.mul_act g1 g2 y.val)

private theorem orbit_stabilizer_bijection (G : FinGroup) (X : Type) (A : GAction G X) (x : X) :
    ∃ (Stab : Subgroup G)
      (L : GAction G (LeftCoset G Stab))
      (O : GAction G (OrbitSub A x))
      (φ : GMap L O),
      (∀ g, Stab.mem g ↔ A.act g x = x) ∧
      IsLeftCosetAction G Stab L ∧
      IsOrbitAction A x O ∧
      (∀ u v, φ.toFun u = φ.toFun v → u = v) ∧
      (∀ y, ∃ u, φ.toFun u = y) ∧
      ∀ g, (φ.toFun (mkCoset G Stab g)).val = A.act g x := by
  let Stab := stabSubgroup A x
  let L := leftCosetAction G Stab
  let O := orbitAction A x
  let φ : GMap L O :=
    { toFun := Quot.lift (fun g => ⟨A.act g x, ⟨g, rfl⟩⟩)
        (fun a b hab => by
          apply Subtype.ext
          have h1 : A.act (G.mul (G.inv b) a) x = x := hab
          have h2 := congrArg (A.act b) h1
          rw [← A.mul_act, ← G.mul_assoc, G.mul_inv, G.one_mul] at h2
          exact h2)
      map_act := fun g q => by
        induction q using Quot.ind with | _ k =>
        apply Subtype.ext
        exact A.mul_act g k x }
  refine ⟨Stab, L, O, φ, fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ => rfl⟩
  · intro u v huv
    induction u using Quot.ind with | _ a =>
    induction v using Quot.ind with | _ b =>
    apply Quot.sound
    change A.act (G.mul (G.inv b) a) x = x
    have hVal : A.act a x = A.act b x := congrArg Subtype.val huv
    rw [A.mul_act, hVal, act_inv_act]
  · intro y
    rcases y with ⟨yv, ⟨g, hg⟩⟩
    exact ⟨mkCoset G Stab g, Subtype.ext hg⟩

/-! ### Part 2a: Concrete Quadratic `C_2` Decomposition -/

private theorem c2_quadratic_decomp :
    ∃ E : GAction c2Group (Bool → Fin 2),
      IsExpAction c2Group c2RegAction (Fin 2) E ∧
      (∀ f : Bool → Fin 2, ∃ k : Fin 3, InSameOrbit E (c2OrbitRep k) f) ∧
      (∀ k1 k2 : Fin 3, InSameOrbit E (c2OrbitRep k1) (c2OrbitRep k2) → k1 = k2) ∧
      (∀ g : Bool, E.act g (c2OrbitRep ⟨0, by decide⟩) = c2OrbitRep ⟨0, by decide⟩) ∧
      (∀ g : Bool, E.act g (c2OrbitRep ⟨1, by decide⟩) = c2OrbitRep ⟨1, by decide⟩) ∧
      (∀ g : Bool, E.act g (c2OrbitRep ⟨2, by decide⟩) = c2OrbitRep ⟨2, by decide⟩ ↔ g = false) := by
  let E := expAction c2Group c2RegAction (Fin 2)
  refine ⟨E, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rcases h0 : f false with ⟨v0, hv0⟩
    rcases h1 : f true with ⟨v1, hv1⟩
    match v0, v1 with
    | 0, 0 =>
      refine ⟨⟨0, by decide⟩, false, ?_⟩
      funext b; cases b
      · exact h0.symm
      · exact h1.symm
    | 1, 1 =>
      refine ⟨⟨1, by decide⟩, false, ?_⟩
      funext b; cases b
      · exact h0.symm
      · exact h1.symm
    | 0, 1 =>
      refine ⟨⟨2, by decide⟩, false, ?_⟩
      funext b; cases b
      · exact h0.symm
      · exact h1.symm
    | 1, 0 =>
      refine ⟨⟨2, by decide⟩, true, ?_⟩
      funext b; cases b
      · exact h0.symm
      · exact h1.symm
    | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv0)))
    | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv1)))
  · intro k1 k2 ⟨g, hg⟩
    have hF := congrFun hg false
    have hT := congrFun hg true
    have hDec : ∀ a b : Fin 3, ∀ c : Bool,
        (c2OrbitRep a (xor c false) = c2OrbitRep b false ∧
         c2OrbitRep a (xor c true) = c2OrbitRep b true) → a = b := by decide
    exact hDec k1 k2 g ⟨hF, hT⟩
  · intro g; funext b; cases b <;> cases g <;> rfl
  · intro g; funext b; cases b <;> cases g <;> rfl
  · intro g
    constructor
    · intro h
      have hF := congrFun h false
      cases g with
      | false => rfl
      | true => exact False.elim (by exact absurd hF (by decide))
    · intro h; subst h; funext b; cases b <;> rfl

/-! ### Part 2b: Concrete Cubic `S_3` Decomposition (27 = 3·1 + 6·3 + 1·6) -/

private def s3Group : FinGroup where
  carrier := Fin 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

private theorem s3Apply_one : ∀ x : Fin 3, s3Apply ⟨0, by decide⟩ x = x := by decide
private theorem s3Apply_mul : ∀ g1 g2 : Fin 6, ∀ x : Fin 3,
    s3Apply (s3Mul g1 g2) x = s3Apply g1 (s3Apply g2 x) := by decide

private def s3NatAction : GAction s3Group (Fin 3) where
  act := s3Apply
  one_act := s3Apply_one
  mul_act := s3Apply_mul

private def s3Triple (a b c : Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

private theorem s3_triple_ext (f : Fin 3 → Fin 3) :
    s3Triple (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) = f := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem s3_triple_hits_orbit :
    ∀ a b c : Fin 3, ∃ k : Fin 10, ∃ g : Fin 6,
      ∀ i : Fin 3, s3OrbitRep k (s3Apply (s3Inv g) i) = s3Triple a b c i := by
  decide

private theorem s3_orbits_disjoint_dec :
    ∀ k1 k2 : Fin 10, ∀ g : Fin 6,
      (∀ i : Fin 3, s3OrbitRep k1 (s3Apply (s3Inv g) i) = s3OrbitRep k2 i) → k1 = k2 := by
  decide

private theorem s3_stab_counts_dec :
    ∀ k : Fin 10,
      countFin 6 (fun g =>
        decide (∀ i : Fin 3, s3OrbitRep k (s3Apply (s3Inv g) i) = s3OrbitRep k i)) =
        s3ExpectedStabOrder k ∧
      s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6 := by
  decide

private theorem s3_orbit_sum_dec : sumFin 10 s3ExpectedOrbitSize = 27 := by
  decide

private theorem s3_cubic_decomp :
    ∃ (G : FinGroup) (act3 : GAction G (Fin 3)) (E : GAction G (Fin 3 → Fin 3))
      (eG : G.carrier = Fin 6),
      IsS3Group G ∧
      (∀ g i, act3.act (eG.symm ▸ g) i = s3Apply g i) ∧
      IsExpAction G act3 (Fin 3) E ∧
      (∀ f : Fin 3 → Fin 3, ∃ k : Fin 10, InSameOrbit E (s3OrbitRep k) f) ∧
      (∀ k1 k2 : Fin 10, InSameOrbit E (s3OrbitRep k1) (s3OrbitRep k2) → k1 = k2) ∧
      (∀ k : Fin 10,
        countFin 6 (fun g =>
          decide (∀ i : Fin 3, E.act (eG.symm ▸ g) (s3OrbitRep k) i = s3OrbitRep k i)) =
          s3ExpectedStabOrder k ∧
        s3ExpectedStabOrder k * s3ExpectedOrbitSize k = 6) ∧
      sumFin 10 s3ExpectedOrbitSize = 27 := by
  let E := expAction s3Group s3NatAction (Fin 3)
  refine ⟨s3Group, s3NatAction, E, rfl, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_, s3_orbit_sum_dec⟩
  · exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  · intro g i; rfl
  · intro f
    rcases s3_triple_hits_orbit (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) with ⟨k, g, hg⟩
    refine ⟨k, g, ?_⟩
    funext i
    exact (hg i).trans (congrFun (s3_triple_ext f) i)
  · intro k1 k2 ⟨g, hg⟩
    exact s3_orbits_disjoint_dec k1 k2 g (fun i => congrFun hg i)
  · intro k
    exact s3_stab_counts_dec k

/-! ### Part 3: Affine-Space Weil Restriction & Permutation Invariance of `sumFin` -/

private theorem affine_weil_bijection (n d : Nat) :
    ∃ (toFlat : ∀ (B : Type), (Fin d → Fin n → B) → (Fin (n * d) → B))
      (ofFlat : ∀ (B : Type), (Fin (n * d) → B) → (Fin d → Fin n → B)),
      (∀ B v, ofFlat B (toFlat B v) = v) ∧
      (∀ B w, toFlat B (ofFlat B w) = w) ∧
      (∀ (B B' : Type) (φ : B → B') (v : Fin d → Fin n → B),
        toFlat B' (fun j i => φ (v j i)) = fun idx => φ (toFlat B v idx)) := by
  cases n with
  | zero =>
    refine ⟨fun _ _ idx => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt (Nat.zero_mul d))),
            fun _ _ _ i => False.elim (Nat.not_lt_zero _ i.isLt), ?_, ?_, ?_⟩
    · intro B v; funext j i; exact False.elim (Nat.not_lt_zero _ i.isLt)
    · intro B w; funext idx; exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt (Nat.zero_mul d)))
    · intro B B' φ v; funext idx; exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq idx.isLt (Nat.zero_mul d)))
  | succ m =>
    let k := m + 1
    have hkPos : 0 < k := Nat.succ_pos m
    have hBound : ∀ (j : Fin d) (i : Fin k), j.val * k + i.val < k * d := fun j i => by
      have h1 : j.val * k + i.val < (j.val + 1) * k := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left i.isLt (j.val * k)
      have h2 : (j.val + 1) * k ≤ d * k := Nat.mul_le_mul_right k j.isLt
      rw [Nat.mul_comm k d]
      exact Nat.lt_of_lt_of_le h1 h2
    let toFlat : ∀ (B : Type), (Fin d → Fin k → B) → (Fin (k * d) → B) :=
      fun _ v idx =>
        v ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % k, Nat.mod_lt idx.val hkPos⟩
    let ofFlat : ∀ (B : Type), (Fin (k * d) → B) → (Fin d → Fin k → B) :=
      fun _ w j i => w ⟨j.val * k + i.val, hBound j i⟩
    refine ⟨toFlat, ofFlat, ?_, ?_, fun _ _ _ _ => rfl⟩
    · intro B v
      funext j i
      have hDiv : (j.val * k + i.val) / k = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hkPos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hMod : (j.val * k + i.val) % k = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hj : (⟨(j.val * k + i.val) / k,
          Nat.div_lt_of_lt_mul (hBound j i)⟩ : Fin d) = j := Fin.ext hDiv
      have hi : (⟨(j.val * k + i.val) % k, Nat.mod_lt _ hkPos⟩ : Fin k) = i := Fin.ext hMod
      change v _ _ = v j i
      rw [hj, hi]
    · intro B w
      funext idx
      have hEq : (idx.val / k) * k + idx.val % k = idx.val := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx.val k
      change w _ = w idx
      exact congrArg w (Fin.ext hEq)

private theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ =
      sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    rw [ih (fun i => h _), h _]

private theorem sumFin_update (n : Nat) (f : Fin n → Nat) (k : Fin n) (v : Nat) :
    sumFin n (fun i => if i.val = k.val then v else f i) + f k = sumFin n f + v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ k.isLt)
  | succ n ih =>
    change (sumFin n (fun i => if i.val = k.val then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        (if n = k.val then v else f ⟨n, Nat.lt_succ_self n⟩)) + f k =
      (sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) + v
    match Nat.decEq k.val n with
    | isTrue hkn =>
      have hkEq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      have hnk : n = k.val := hkn.symm
      rw [if_pos hnk, hkEq]
      have hRest : sumFin n (fun i => if i.val = n then v else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply sumFin_congr
        intro i
        have hne : i.val ≠ n := Nat.ne_of_lt i.isLt
        rw [if_neg hne]
      rw [hRest]
      exact Nat.add_right_comm _ _ _
    | isFalse hkn =>
      have hLt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkn
      have hnk : ¬ (n = k.val) := fun h => hkn h.symm
      rw [if_neg hnk]
      have hIH := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hLt⟩
      dsimp only at hIH
      have hkEq : f ⟨k.val, Nat.lt_succ_of_lt hLt⟩ = f k := rfl
      rw [hkEq] at hIH
      rw [Nat.add_right_comm _ _ (f k), hIH, Nat.add_right_comm]

private def swapLast {n : Nat} (k : Fin (n + 1)) (x : Fin (n + 1)) : Fin (n + 1) :=
  if x.val = k.val then ⟨n, Nat.lt_succ_self n⟩
  else if x.val = n then k
  else x

private theorem swapLast_invol {n : Nat} (k x : Fin (n + 1)) :
    swapLast k (swapLast k x) = x := by
  unfold swapLast
  match Nat.decEq x.val k.val with
  | isTrue hxk =>
    rw [if_pos hxk]
    match Nat.decEq n k.val with
    | isTrue hnk => rw [if_pos hnk]; exact Fin.ext (hxk.trans hnk.symm).symm
    | isFalse hnk => rw [if_neg hnk, if_pos rfl]; exact Fin.ext hxk.symm
  | isFalse hxk =>
    rw [if_neg hxk]
    match Nat.decEq x.val n with
    | isTrue hxn => rw [if_pos hxn, if_pos rfl]; exact Fin.ext hxn.symm
    | isFalse hxn => rw [if_neg hxn, if_neg hxk, if_neg hxn]

private theorem sumFin_swapLast (n : Nat) (g : Fin (n + 1) → Nat) (k : Fin (n + 1)) :
    sumFin (n + 1) (fun i => g (swapLast k i)) = sumFin (n + 1) g := by
  match Nat.decEq k.val n with
  | isTrue hkn =>
    apply sumFin_congr
    intro i
    apply congrArg g
    unfold swapLast
    match Nat.decEq i.val k.val with
    | isTrue hi => rw [if_pos hi]; exact Fin.ext (hi.trans hkn).symm
    | isFalse hi =>
      rw [if_neg hi]
      have hin : i.val ≠ n := fun h => hi (h.trans hkn.symm)
      rw [if_neg hin]
  | isFalse hkn =>
    have hLt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hkn
    change sumFin n (fun i => g (swapLast k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
        g (swapLast k ⟨n, Nat.lt_succ_self n⟩) =
      sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    have hLast : swapLast k ⟨n, Nat.lt_succ_self n⟩ = k := by
      unfold swapLast
      rw [if_neg (fun h => hkn h.symm), if_pos rfl]
    rw [hLast]
    have hPrefix : sumFin n (fun i => g (swapLast k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        sumFin n (fun i => if i.val = k.val then g ⟨n, Nat.lt_succ_self n⟩
                           else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      apply sumFin_congr
      intro i
      unfold swapLast
      match Nat.decEq i.val k.val with
      | isTrue hi => rw [if_pos hi, if_pos hi]
      | isFalse hi => rw [if_neg hi, if_neg hi, if_neg (Nat.ne_of_lt i.isLt)]
    rw [hPrefix]
    exact sumFin_update n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hLt⟩
      (g ⟨n, Nat.lt_succ_self n⟩)

private theorem sumFin_bijection (n : Nat) :
    ∀ (h : Fin n → Nat) (σ τ : Fin n → Fin n),
      (∀ i, τ (σ i) = i) → (∀ i, σ (τ i) = i) →
      sumFin n (fun i => h (σ i)) = sumFin n h := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro h σ τ hτσ hστ
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let k : Fin (n + 1) := τ last
    let σ1 : Fin (n + 1) → Fin (n + 1) := fun i => σ (swapLast k i)
    let τ1 : Fin (n + 1) → Fin (n + 1) := fun j => swapLast k (τ j)
    have hσ1Last : σ1 last = last := by
      change σ (swapLast k last) = last
      have hSL : swapLast k last = k := by
        unfold swapLast
        match Nat.decEq n k.val with
        | isTrue hnk => rw [if_pos hnk]; exact Fin.ext hnk
        | isFalse hnk => rw [if_neg hnk, if_pos rfl]
      rw [hSL]
      exact hστ last
    have hτ1σ1 : ∀ i, τ1 (σ1 i) = i := fun i => by
      change swapLast k (τ (σ (swapLast k i))) = i
      rw [hτσ, swapLast_invol]
    have hσ1τ1 : ∀ j, σ1 (τ1 j) = j := fun j => by
      change σ (swapLast k (swapLast k (τ j))) = j
      rw [swapLast_invol, hστ]
    have hσ1Lt : ∀ i : Fin n, (σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
      intro i
      have hNe : (σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := by
        intro hEq
        have hEqFin : σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = last := Fin.ext hEq
        have hInj := congrArg τ1 (hEqFin.trans hσ1Last.symm)
        rw [hτ1σ1, hτ1σ1] at hInj
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hInj)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ1 _).isLt) hNe
    have hτ1Lt : ∀ j : Fin n, (τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < n := by
      intro j
      have hNe : (τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ n := by
        intro hEq
        have hEqFin : τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = last := Fin.ext hEq
        have hApp := congrArg σ1 hEqFin
        rw [hσ1τ1, hσ1Last] at hApp
        exact Nat.ne_of_lt j.isLt (congrArg Fin.val hApp)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (τ1 _).isLt) hNe
    let σ' : Fin n → Fin n := fun i => ⟨(σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hσ1Lt i⟩
    let τ' : Fin n → Fin n := fun j => ⟨(τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val, hτ1Lt j⟩
    have hStep1 : sumFin (n + 1) (fun i => h (σ1 i)) = sumFin (n + 1) (fun i => h (σ i)) :=
      sumFin_swapLast n (fun i => h (σ i)) k
    have hStep2 : sumFin (n + 1) (fun i => h (σ1 i)) = sumFin (n + 1) h := by
      change sumFin n (fun i => h (σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) + h (σ1 last) =
        sumFin n (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + h last
      rw [hσ1Last]
      have hPref := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) σ' τ'
        (fun i => Fin.ext (by
          change (τ1 ⟨(σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, Nat.lt_succ_of_lt (hσ1Lt i)⟩).val = i.val
          exact congrArg Fin.val (hτ1σ1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (fun j => Fin.ext (by
          change (σ1 ⟨(τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val, Nat.lt_succ_of_lt (hτ1Lt j)⟩).val = j.val
          exact congrArg Fin.val (hσ1τ1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)))
      exact congrArg (· + h last) hPref
    exact hStep1.symm.trans hStep2

private theorem fiberDim_invariant (G : FinGroup) (n r : Nat) (actE : GAction G (Fin n))
    (d : Fin r → Nat) (f : Fin n → Fin r) (g : G.carrier) :
    fiberDim n r d (fun i => f (actE.act (G.inv g) i)) = fiberDim n r d f := by
  exact sumFin_bijection n (fun i => d (f i))
    (fun i => actE.act (G.inv g) i)
    (fun i => actE.act g i)
    (fun i => act_act_inv actE g i)
    (fun i => act_inv_act actE g i)

private theorem s3_affine_dims (d : Fin 3 → Nat) :
    fiberDim 3 3 d (s3OrbitRep ⟨0, by decide⟩) = 3 * d ⟨0, by decide⟩ ∧
    fiberDim 3 3 d (s3OrbitRep ⟨3, by decide⟩) = 2 * d ⟨0, by decide⟩ + d ⟨1, by decide⟩ ∧
    fiberDim 3 3 d (s3OrbitRep ⟨9, by decide⟩) =
      d ⟨0, by decide⟩ + d ⟨1, by decide⟩ + d ⟨2, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change ((0 + d ⟨0, by decide⟩) + d ⟨0, by decide⟩) + d ⟨0, by decide⟩ = 3 * d ⟨0, by decide⟩
    rw [Nat.zero_add, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  · change ((0 + d ⟨0, by decide⟩) + d ⟨0, by decide⟩) + d ⟨1, by decide⟩ =
      2 * d ⟨0, by decide⟩ + d ⟨1, by decide⟩
    rw [Nat.zero_add, Nat.succ_mul, Nat.one_mul]
  · change ((0 + d ⟨0, by decide⟩) + d ⟨1, by decide⟩) + d ⟨2, by decide⟩ =
      d ⟨0, by decide⟩ + d ⟨1, by decide⟩ + d ⟨2, by decide⟩
    rw [Nat.zero_add]

end OMA.P_mo_479914

theorem OMA.solution : type_of% @OMA.S_mo_479914.main := by
  refine ⟨OMA.P_mo_479914.coind_adjunction,
          OMA.P_mo_479914.coind_triv_equiv_exp,
          OMA.P_mo_479914.orbit_stabilizer_bijection,
          OMA.P_mo_479914.c2_quadratic_decomp,
          OMA.P_mo_479914.s3_cubic_decomp,
          OMA.P_mo_479914.affine_weil_bijection,
          OMA.P_mo_479914.fiberDim_invariant,
          OMA.P_mo_479914.s3_affine_dims⟩
