import OMAStatements.S_mo_304248

namespace OMA.P_mo_304248

open OMA.S_mo_304248

/-! ### Abelian Group and Koszul Sign Lemmas (Pure Constructive) -/

private lemma ab_add_zero {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add x G.zero = x := by
  rw [hG.add_comm, hG.zero_add]

private lemma ab_neg_add {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.add (G.neg x) x = G.zero := by
  rw [hG.add_comm, hG.add_neg]

private lemma ab_add_left_cancel {G : RawAbGrp} (hG : IsAbGrp G) {a b c : G.car}
    (h : G.add a b = G.add a c) : b = c := by
  calc
    b = G.add G.zero b := (hG.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [ab_neg_add hG]
    _ = G.add (G.neg a) (G.add a b) := hG.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (hG.add_assoc _ _ _).symm
    _ = G.add G.zero c := by rw [ab_neg_add hG]
    _ = c := hG.zero_add c

private lemma ab_eq_neg_of_add_eq_zero {G : RawAbGrp} (hG : IsAbGrp G) {a b : G.car}
    (h : G.add a b = G.zero) : b = G.neg a := by
  apply ab_add_left_cancel hG (a := a)
  rw [h, hG.add_neg]

private lemma ab_neg_zero {G : RawAbGrp} (hG : IsAbGrp G) :
    G.neg G.zero = G.zero := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  exact hG.zero_add G.zero

private lemma ab_neg_neg {G : RawAbGrp} (hG : IsAbGrp G) (x : G.car) :
    G.neg (G.neg x) = x := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  exact ab_neg_add hG x

private lemma ab_add_four {G : RawAbGrp} (hG : IsAbGrp G) (a b c d : G.car) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  calc
    G.add (G.add a b) (G.add c d)
      = G.add a (G.add b (G.add c d)) := hG.add_assoc _ _ _
    _ = G.add a (G.add (G.add b c) d) := by rw [hG.add_assoc]
    _ = G.add a (G.add (G.add c b) d) := by rw [hG.add_comm b c]
    _ = G.add a (G.add c (G.add b d)) := by rw [hG.add_assoc]
    _ = G.add (G.add a c) (G.add b d) := (hG.add_assoc _ _ _).symm

private lemma ab_neg_add_distrib {G : RawAbGrp} (hG : IsAbGrp G) (x y : G.car) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply ab_eq_neg_of_add_eq_zero hG
  rw [ab_add_four hG, hG.add_neg, hG.add_neg, hG.zero_add]

private lemma ab_eq_of_add_neg_eq_zero {G : RawAbGrp} (hG : IsAbGrp G) {a b : G.car}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 : G.neg b = G.neg a := ab_eq_neg_of_add_eq_zero hG h
  calc
    a = G.neg (G.neg a) := (ab_neg_neg hG a).symm
    _ = G.neg (G.neg b) := by rw [h1]
    _ = b := ab_neg_neg hG b

private lemma hom_map_zero {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) : f.fn G.zero = H.zero := by
  have h1 : H.add (f.fn G.zero) (f.fn G.zero) = H.add (f.fn G.zero) H.zero := by
    rw [← hf G.zero G.zero, hG.zero_add, ab_add_zero hH]
  exact ab_add_left_cancel hH h1

private lemma hom_map_neg {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) (x : G.car) : f.fn (G.neg x) = H.neg (f.fn x) := by
  apply ab_eq_neg_of_add_eq_zero hH
  rw [← hf x (G.neg x), hG.add_neg, hom_map_zero hG hH hf]

private lemma mod_two_cases (p : Nat) : p % 2 = 0 ∨ p % 2 = 1 := by
  induction p with
  | zero => exact Or.inl rfl
  | succ p ih =>
    cases ih with
    | inl h =>
      right
      rw [Nat.add_mod, h]
    | inr h =>
      left
      rw [Nat.add_mod, h]

private lemma signedApply_zero {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) :
    signedApply G p G.zero = G.zero := by
  unfold signedApply
  split
  · rfl
  · exact ab_neg_zero hG

private lemma signedApply_add {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) (x y : G.car) :
    signedApply G p (G.add x y) = G.add (signedApply G p x) (signedApply G p y) := by
  unfold signedApply
  split
  · rfl
  · exact ab_neg_add_distrib hG x y

private lemma signedApply_hom {G H : RawAbGrp} (hG : IsAbGrp G) (hH : IsAbGrp H)
    {f : AbHom G H} (hf : IsAbHom f) (p : Nat) (x : G.car) :
    f.fn (signedApply G p x) = signedApply H p (f.fn x) := by
  unfold signedApply
  split
  · rfl
  · exact hom_map_neg hG hH hf x

private lemma signedApply_succ {G : RawAbGrp} (hG : IsAbGrp G) (p : Nat) (x : G.car) :
    signedApply G (p + 1) x = G.neg (signedApply G p x) := by
  unfold signedApply
  cases mod_two_cases p with
  | inl hp =>
    have hp1 : (p + 1) % 2 = 1 := by rw [Nat.add_mod, hp]
    simp [hp, hp1]
  | inr hp =>
    have hp1 : (p + 1) % 2 = 0 := by rw [Nat.add_mod, hp]
    simp [hp, hp1, ab_neg_neg hG]

/-! ### Total Complex Construction and Leray Filtration Functoriality -/

private lemma totGrp_isAb (K : DoubleCpx) (n : Nat) : IsAbGrp (totGrp K n) where
  add_assoc x y z := by
    funext p q h
    exact (K.isAb p q).add_assoc _ _ _
  zero_add x := by
    funext p q h
    exact (K.isAb p q).zero_add _
  add_neg x := by
    funext p q h
    exact (K.isAb p q).add_neg _
  add_comm x y := by
    funext p q h
    exact (K.isAb p q).add_comm _ _

private lemma totDiff_isAbHom (K : DoubleCpx) (n : Nat) : IsAbHom (totDiff K n) := by
  intro x y
  funext p q h
  change totDiffFn K n ((totGrp K n).add x y) p q h =
    (K.obj p q).add (totDiffFn K n x p q h) (totDiffFn K n y p q h)
  unfold totDiffFn
  dsimp only
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb 0 (q' + 1)), (K.isAb 0 (q' + 1)).zero_add,
        (K.isAb 0 (q' + 1)).zero_add, (K.isAb 0 (q' + 1)).zero_add,
        K.dv_hom 0 q', signedApply_add (K.isAb 0 (q' + 1))]
  | succ p' =>
    cases q with
    | zero =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb (p' + 1) 0), (K.isAb (p' + 1) 0).zero_add,
        ab_add_zero (K.isAb (p' + 1) 0), ab_add_zero (K.isAb (p' + 1) 0), K.dh_hom p' 0]
    | succ q' =>
      simp only [totGrp]
      rw [ab_add_four (K.isAb (p' + 1) (q' + 1)), K.dh_hom p' (q' + 1),
        K.dv_hom (p' + 1) q', signedApply_add (K.isAb (p' + 1) (q' + 1))]

private lemma totDiff_sq (K : DoubleCpx) (n : Nat) (x : (totGrp K n).car) :
    (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero := by
  funext p q h
  change totDiffFn K (n + 1) (totDiffFn K n x) p q h = (K.obj p q).zero
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      cases q' with
      | zero => cases h
      | succ q'' =>
        unfold totDiffFn
        dsimp only
        rw [(K.isAb 0 (q'' + 2)).zero_add, (K.isAb 0 (q'' + 1)).zero_add]
        simp only [signedApply, Nat.zero_mod, ↓reduceIte]
        exact K.dv_sq 0 q'' _
  | succ p' =>
    cases q with
    | zero =>
      cases p' with
      | zero => cases h
      | succ p'' =>
        unfold totDiffFn
        dsimp only
        rw [ab_add_zero (K.isAb (p'' + 2) 0), ab_add_zero (K.isAb (p'' + 1) 0)]
        exact K.dh_sq p'' 0 _
    | succ q' =>
      cases p' with
      | zero =>
        cases q' with
        | zero =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom 0 1, hom_map_zero (K.isAb 0 1) (K.isAb 1 1) (K.dh_hom 0 1),
            (K.isAb 1 1).zero_add, K.dv_hom 1 0, signedApply_add (K.isAb 1 1),
            hom_map_zero (K.isAb 1 0) (K.isAb 1 1) (K.dv_hom 1 0),
            signedApply_zero (K.isAb 1 1), ab_add_zero (K.isAb 1 1),
            signedApply_hom (K.isAb 0 1) (K.isAb 1 1) (K.dh_hom 0 1),
            K.comm 0 0, signedApply_succ (K.isAb 1 1)]
          exact (K.isAb 1 1).add_neg _
        | succ q'' =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom 0 (q'' + 2), hom_map_zero (K.isAb 0 (q'' + 2)) (K.isAb 1 (q'' + 2)) (K.dh_hom 0 (q'' + 2)),
            (K.isAb 1 (q'' + 2)).zero_add, K.dv_hom 1 (q'' + 1), signedApply_add (K.isAb 1 (q'' + 2)),
            signedApply_hom (K.isAb 1 (q'' + 1)) (K.isAb 1 (q'' + 2)) (K.dv_hom 1 (q'' + 1)),
            K.dv_sq 1 q'', signedApply_zero (K.isAb 1 (q'' + 2)), signedApply_zero (K.isAb 1 (q'' + 2)),
            ab_add_zero (K.isAb 1 (q'' + 2)),
            signedApply_hom (K.isAb 0 (q'' + 2)) (K.isAb 1 (q'' + 2)) (K.dh_hom 0 (q'' + 2)),
            K.comm 0 (q'' + 1), signedApply_succ (K.isAb 1 (q'' + 2))]
          exact (K.isAb 1 (q'' + 2)).add_neg _
      | succ p'' =>
        cases q' with
        | zero =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom (p'' + 1) 1, K.dh_sq p'' 1, (K.isAb (p'' + 2) 1).zero_add,
            K.dv_hom (p'' + 2) 0, signedApply_add (K.isAb (p'' + 2) 1),
            hom_map_zero (K.isAb (p'' + 2) 0) (K.isAb (p'' + 2) 1) (K.dv_hom (p'' + 2) 0),
            signedApply_zero (K.isAb (p'' + 2) 1), ab_add_zero (K.isAb (p'' + 2) 1),
            signedApply_hom (K.isAb (p'' + 1) 1) (K.isAb (p'' + 2) 1) (K.dh_hom (p'' + 1) 1),
            K.comm (p'' + 1) 0, signedApply_succ (K.isAb (p'' + 2) 1) (p'' + 1)]
          exact (K.isAb (p'' + 2) 1).add_neg _
        | succ q'' =>
          unfold totDiffFn
          dsimp only
          rw [K.dh_hom (p'' + 1) (q'' + 2), K.dh_sq p'' (q'' + 2),
            (K.isAb (p'' + 2) (q'' + 2)).zero_add,
            K.dv_hom (p'' + 2) (q'' + 1), signedApply_add (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_hom (K.isAb (p'' + 2) (q'' + 1)) (K.isAb (p'' + 2) (q'' + 2)) (K.dv_hom (p'' + 2) (q'' + 1)),
            K.dv_sq (p'' + 2) q'', signedApply_zero (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_zero (K.isAb (p'' + 2) (q'' + 2)),
            ab_add_zero (K.isAb (p'' + 2) (q'' + 2)),
            signedApply_hom (K.isAb (p'' + 1) (q'' + 2)) (K.isAb (p'' + 2) (q'' + 2)) (K.dh_hom (p'' + 1) (q'' + 2)),
            K.comm (p'' + 1) (q'' + 1), signedApply_succ (K.isAb (p'' + 2) (q'' + 2)) (p'' + 1)]
          exact (K.isAb (p'' + 2) (q'' + 2)).add_neg _

private lemma doubleMap_preserves_leray_filt
    (K L : DoubleCpx) (Φ : DoubleCpxMap K L)
    (hAbK : ∀ n : Nat, IsAbGrp (totGrp K n))
    (hHomK : ∀ n : Nat, IsAbHom (totDiff K n))
    (hSqK : ∀ (n : Nat) (x : (totGrp K n).car),
      (totDiff K (n + 1)).fn ((totDiff K n).fn x) = (totGrp K (n + 2)).zero)
    (hAbL : ∀ n : Nat, IsAbGrp (totGrp L n))
    (hHomL : ∀ n : Nat, IsAbHom (totDiff L n))
    (hSqL : ∀ (n : Nat) (x : (totGrp L n).car),
      (totDiff L (n + 1)).fn ((totDiff L n).fn x) = (totGrp L (n + 2)).zero)
    (n : Nat)
    (β : Cohom (mkTotCpx K hAbK hHomK hSqK) n → Cohom (mkTotCpx L hAbL hHomL hSqL) n)
    (hInd : InducesOnCohom Φ hAbK hHomK hSqK hAbL hHomL hSqL n β)
    (p : Nat) (c : Cohom (mkTotCpx K hAbK hHomK hSqK) n)
    (hc : InLerayFilt K hAbK hHomK hSqK p n c) :
    InLerayFilt L hAbL hHomL hSqL p n (β c) := by
  rcases hc with ⟨x, hxFilt, hxc⟩
  rcases hInd x with ⟨hcL, hbeta⟩
  refine ⟨⟨fun i j h => (Φ.f i j).fn (x.1 i j h), hcL⟩, ?_, ?_⟩
  · intro i j h hip
    change (Φ.f i j).fn (x.1 i j h) = (L.obj i j).zero
    rw [hxFilt i j h hip]
    exact hom_map_zero (K.isAb i j) (L.isAb i j) (Φ.f_hom i j)
  · rw [← hxc, hbeta]

private theorem prove_part1 : part1_leray_filtration_and_functoriality := by
  refine ⟨?_, ?_, ?_⟩
  · intro X1 Y1 X2 Y2 f1 f2 gX gY hcomm
    refine ⟨fun U => ⟨fun s x => s ⟨gX.fn x.1, Eq.subst (motive := U.1) (hcomm x.1).symm x.2⟩⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro K
    refine ⟨totGrp_isAb K, totDiff_isAbHom K, totDiff_sq K, ?_, ?_⟩
    · intro n c
      induction c using Quot.ind with
      | _ x =>
        exact ⟨x, fun i _ _ hi => False.elim (Nat.not_lt_zero i hi), rfl⟩
    · intro p n c hc
      rcases hc with ⟨x, hxFilt, hxc⟩
      exact ⟨x, fun i j h hi => hxFilt i j h (Nat.lt_succ_of_lt hi), hxc⟩
  · intro K L Φ hAbK hHomK hSqK hAbL hHomL hSqL n β hInd p c hc
    exact doubleMap_preserves_leray_filt K L Φ hAbK hHomK hSqK hAbL hHomL hSqL n β hInd p c hc

/-! ### Zero-Differential Double Complex Helpers for Part 2 -/

private lemma zeroIsAb : IsAbGrp zeroAbGrp where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl

private lemma intIsAb : IsAbGrp intAbGrp where
  add_assoc x y z := Int.add_assoc x y z
  zero_add x := Int.zero_add x
  add_neg x := Int.add_right_neg x
  add_comm x y := Int.add_comm x y

private def zeroDiffDouble (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) : DoubleCpx where
  obj := obj
  isAb := isAb
  dh p q := ⟨fun _ => (obj (p + 1) q).zero⟩
  dv p q := ⟨fun _ => (obj p (q + 1)).zero⟩
  dh_hom p q _ _ := ((isAb (p + 1) q).zero_add (obj (p + 1) q).zero).symm
  dv_hom p q _ _ := ((isAb p (q + 1)).zero_add (obj p (q + 1)).zero).symm
  dh_sq _ _ _ := rfl
  dv_sq _ _ _ := rfl
  comm _ _ _ := rfl

private lemma zeroDiffDouble_totDiff_eq_zero (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) (n : Nat)
    (x : (totGrp (zeroDiffDouble obj isAb) n).car) :
    totDiffFn (zeroDiffDouble obj isAb) n x = (totGrp (zeroDiffDouble obj isAb) (n + 1)).zero := by
  funext p q h
  unfold totDiffFn
  dsimp only
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      dsimp only [zeroDiffDouble]
      rw [(isAb 0 (q' + 1)).zero_add, signedApply_zero (isAb 0 (q' + 1))]; rfl
  | succ p' =>
    cases q with
    | zero =>
      dsimp only [zeroDiffDouble]
      exact (isAb (p' + 1) 0).zero_add _
    | succ q' =>
      dsimp only [zeroDiffDouble]
      rw [(isAb (p' + 1) (q' + 1)).zero_add, signedApply_zero (isAb (p' + 1) (q' + 1))]; rfl

private def zeroDiff_totCohomEquiv (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) (n : Nat) :
    Cohom (mkTotCpx (zeroDiffDouble obj isAb)
            (totGrp_isAb (zeroDiffDouble obj isAb))
            (totDiff_isAbHom (zeroDiffDouble obj isAb))
            (totDiff_sq (zeroDiffDouble obj isAb))) n ≃
      (totGrp (zeroDiffDouble obj isAb) n).car where
  toFun :=
    Quot.lift (fun c => c.1)
      (by
        intro x y hrel
        cases hrel with
        | coboundary x y b hb =>
          change (totGrp (zeroDiffDouble obj isAb) _).add x.1
              ((totGrp (zeroDiffDouble obj isAb) _).neg y.1) =
            (totDiff (zeroDiffDouble obj isAb) _).fn b at hb
          have h0 : (totDiff (zeroDiffDouble obj isAb) _).fn b = (totGrp (zeroDiffDouble obj isAb) _).zero :=
            zeroDiffDouble_totDiff_eq_zero obj isAb _ b
          rw [h0] at hb
          exact ab_eq_of_add_neg_eq_zero (totGrp_isAb (zeroDiffDouble obj isAb) _) hb)
  invFun x :=
    cohomClass _ n ⟨x, zeroDiffDouble_totDiff_eq_zero obj isAb n x⟩
  left_inv c := by
    induction c using Quot.ind with
    | _ x => rfl
  right_inv _ := rfl

private def zeroDiff_row0CohomEquiv (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) (n : Nat) :
    Cohom (row0Cpx (zeroDiffDouble obj isAb)) n ≃ (obj n 0).car where
  toFun :=
    Quot.lift (fun c => c.1)
      (by
        intro x y hrel
        cases hrel with
        | coboundary x y b hb =>
          exact ab_eq_of_add_neg_eq_zero (isAb _ 0) hb)
  invFun x := cohomClass _ n ⟨x, rfl⟩
  left_inv c := by
    induction c using Quot.ind with
    | _ x => rfl
  right_inv _ := rfl

private def zeroDiff_horizElem (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) (n : Nat) (z : (obj n 0).car) :
    (totGrp (zeroDiffDouble obj isAb) n).car :=
  fun p q h =>
    match q, h with
    | 0, h => Eq.rec (motive := fun r _ => (obj r 0).car) z (Eq.trans (Nat.add_zero p).symm h).symm
    | _ + 1, _ => (obj p _).zero

private def zeroDiff_fStar (obj : Nat → Nat → RawAbGrp)
    (isAb : ∀ p q, IsAbGrp (obj p q)) (n : Nat) :
    Cohom (row0Cpx (zeroDiffDouble obj isAb)) n →
      Cohom (mkTotCpx (zeroDiffDouble obj isAb)
              (totGrp_isAb (zeroDiffDouble obj isAb))
              (totDiff_isAbHom (zeroDiffDouble obj isAb))
              (totDiff_sq (zeroDiffDouble obj isAb))) n :=
  fun y =>
    (zeroDiff_totCohomEquiv obj isAb n).symm
      (zeroDiff_horizElem obj isAb n (zeroDiff_row0CohomEquiv obj isAb n y))

/-! ### Part 2A: Same-Map Filtration-Breaking Automorphism Counterexample -/

private def obj2A (p q : Nat) : RawAbGrp :=
  match p, q with
  | 0, 0 => intAbGrp
  | 1, 0 => intAbGrp
  | 0, 1 => intAbGrp
  | 1, 1 => intAbGrp
  | 0, 2 => intAbGrp
  | _, _ => zeroAbGrp

private lemma isAb2A (p q : Nat) : IsAbGrp (obj2A p q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact intIsAb
    | succ q' =>
      cases q' with
      | zero => exact intIsAb
      | succ q'' =>
        cases q'' with
        | zero => exact intIsAb
        | succ _ => exact zeroIsAb
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => exact intIsAb
      | succ q' =>
        cases q' with
        | zero => exact intIsAb
        | succ _ => exact zeroIsAb
    | succ _ => exact zeroIsAb

private def K2A : DoubleCpx := zeroDiffDouble obj2A isAb2A

private def swap2A (x : (totGrp K2A 2).car) : (totGrp K2A 2).car :=
  fun p q h =>
    match p, q, h with
    | 0, 2, _ => x 1 1 rfl
    | 1, 1, _ => x 0 2 rfl
    | 2, 0, _ => PUnit.unit
    | 0, 0, h => False.elim (Nat.noConfusion h)
    | 0, 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 0, _ + 3, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))
    | 1, 0, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 1, q'' + 2, h =>
      have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | 2, q' + 1, h =>
      have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
    | p'' + 3, q, h =>
      have h1 : (p'' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 2) q).symm h)
      have h2 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h1)
      False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h2))

private lemma swap2A_invol (x : (totGrp K2A 2).car) : swap2A (swap2A x) = x := by
  funext p q h
  cases p with
  | zero =>
    cases q with
    | zero => cases h
    | succ q' =>
      cases q' with
      | zero => cases h
      | succ q'' =>
        cases q'' with
        | zero => rfl
        | succ _ => cases h
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => cases h
      | succ q' =>
        cases q' with
        | zero => rfl
        | succ q'' =>
          have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
          exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | succ p'' =>
      cases p'' with
      | zero =>
        cases q with
        | zero => rfl
        | succ q' =>
          have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
          exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
      | succ p''' =>
        have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
        have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
        exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))

private def beta2A (n : Nat) :
    Cohom (mkTotCpx K2A (totGrp_isAb K2A) (totDiff_isAbHom K2A) (totDiff_sq K2A)) n ≃
      Cohom (mkTotCpx K2A (totGrp_isAb K2A) (totDiff_isAbHom K2A) (totDiff_sq K2A)) n :=
  match n with
  | 2 =>
    (zeroDiff_totCohomEquiv obj2A isAb2A 2).trans
      ((⟨swap2A, swap2A, swap2A_invol, swap2A_invol⟩ : (totGrp K2A 2).car ≃ (totGrp K2A 2).car).trans
        (zeroDiff_totCohomEquiv obj2A isAb2A 2).symm)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | _ + 3 => Equiv.refl _

private def elem2A_11 : (totGrp K2A 2).car :=
  fun p q h =>
    match p, q, h with
    | 0, 2, _ => (0 : Int)
    | 1, 1, _ => (1 : Int)
    | 2, 0, _ => PUnit.unit
    | 0, 0, h => False.elim (Nat.noConfusion h)
    | 0, 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 0, _ + 3, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))
    | 1, 0, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 1, q'' + 2, h =>
      have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | 2, q' + 1, h =>
      have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
    | p'' + 3, q, h =>
      have h1 : (p'' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 2) q).symm h)
      have h2 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h1)
      False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h2))

/-! ### Part 2B: Distinct-Maps Identity-Cohomology Obstruction -/

private def obj1B (p q : Nat) : RawAbGrp :=
  match p, q with
  | 0, 0 => intAbGrp
  | 1, 0 => intAbGrp
  | 1, 1 => intAbGrp
  | _, _ => zeroAbGrp

private lemma isAb1B (p q : Nat) : IsAbGrp (obj1B p q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact intIsAb
    | succ _ => exact zeroIsAb
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => exact intIsAb
      | succ q' =>
        cases q' with
        | zero => exact intIsAb
        | succ _ => exact zeroIsAb
    | succ _ => exact zeroIsAb

private def obj2B (p q : Nat) : RawAbGrp :=
  match p, q with
  | 0, 0 => intAbGrp
  | 1, 0 => intAbGrp
  | 0, 2 => intAbGrp
  | _, _ => zeroAbGrp

private lemma isAb2B (p q : Nat) : IsAbGrp (obj2B p q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact intIsAb
    | succ q' =>
      cases q' with
      | zero => exact zeroIsAb
      | succ q'' =>
        cases q'' with
        | zero => exact intIsAb
        | succ _ => exact zeroIsAb
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => exact intIsAb
      | succ _ => exact zeroIsAb
    | succ _ => exact zeroIsAb

private def K1B : DoubleCpx := zeroDiffDouble obj1B isAb1B
private def K2B : DoubleCpx := zeroDiffDouble obj2B isAb2B

private def row0Equiv12 (n : Nat) :
    Cohom (row0Cpx K1B) n ≃ Cohom (row0Cpx K2B) n :=
  match n with
  | 0 => (zeroDiff_row0CohomEquiv obj1B isAb1B 0).trans (zeroDiff_row0CohomEquiv obj2B isAb2B 0).symm
  | 1 => (zeroDiff_row0CohomEquiv obj1B isAb1B 1).trans (zeroDiff_row0CohomEquiv obj2B isAb2B 1).symm
  | n' + 2 =>
    (zeroDiff_row0CohomEquiv obj1B isAb1B (n' + 2)).trans
      (zeroDiff_row0CohomEquiv obj2B isAb2B (n' + 2)).symm

private def tot12_deg2_to (x : (totGrp K1B 2).car) : (totGrp K2B 2).car :=
  fun p q h =>
    match p, q, h with
    | 0, 2, _ => x 1 1 rfl
    | 1, 1, _ => PUnit.unit
    | 2, 0, _ => PUnit.unit
    | 0, 0, h => False.elim (Nat.noConfusion h)
    | 0, 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 0, _ + 3, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))
    | 1, 0, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 1, q'' + 2, h =>
      have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | 2, q' + 1, h =>
      have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
    | p'' + 3, q, h =>
      have h1 : (p'' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 2) q).symm h)
      have h2 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h1)
      False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h2))

private def tot12_deg2_inv (y : (totGrp K2B 2).car) : (totGrp K1B 2).car :=
  fun p q h =>
    match p, q, h with
    | 0, 2, _ => PUnit.unit
    | 1, 1, _ => y 0 2 rfl
    | 2, 0, _ => PUnit.unit
    | 0, 0, h => False.elim (Nat.noConfusion h)
    | 0, 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 0, _ + 3, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))
    | 1, 0, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 1, q'' + 2, h =>
      have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | 2, q' + 1, h =>
      have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
    | p'' + 3, q, h =>
      have h1 : (p'' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 2) q).symm h)
      have h2 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h1)
      False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h2))

private lemma obj1B_eq_obj2B_of_ne_two {p q n : Nat} (h : p + q = n) (hn : n ≠ 2) :
    obj1B p q = obj2B p q := by
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | succ q' =>
      cases q' with
      | zero => rfl
      | succ q'' =>
        cases q'' with
        | zero => exact False.elim (hn h.symm)
        | succ _ => rfl
  | succ p' =>
    cases p' with
    | zero =>
      cases q with
      | zero => rfl
      | succ q' =>
        cases q' with
        | zero => exact False.elim (hn h.symm)
        | succ _ => rfl
    | succ _ => rfl

private lemma rawAb_eq_rec_symm {G H : RawAbGrp} (heq : G = H) (x : G.car) :
    Eq.rec (motive := fun A _ => A.car) (Eq.rec (motive := fun A _ => A.car) x heq) heq.symm = x := by
  cases heq
  rfl

private def totEquiv12_ne2 (n : Nat) (hn : n ≠ 2) :
    (totGrp K1B n).car ≃ (totGrp K2B n).car where
  toFun x p q h := Eq.rec (motive := fun G _ => G.car) (x p q h) (obj1B_eq_obj2B_of_ne_two h hn)
  invFun y p q h := Eq.rec (motive := fun G _ => G.car) (y p q h) (obj1B_eq_obj2B_of_ne_two h hn).symm
  left_inv x := by
    funext p q h
    exact rawAb_eq_rec_symm (obj1B_eq_obj2B_of_ne_two h hn) (x p q h)
  right_inv y := by
    funext p q h
    exact rawAb_eq_rec_symm (obj1B_eq_obj2B_of_ne_two h hn).symm (y p q h)

private def totEquiv12_deg2 : (totGrp K1B 2).car ≃ (totGrp K2B 2).car where
  toFun := tot12_deg2_to
  invFun := tot12_deg2_inv
  left_inv x := by
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => cases h
      | succ q' =>
        cases q' with
        | zero => cases h
        | succ q'' =>
          cases q'' with
          | zero => rfl
          | succ _ => cases h
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => cases h
        | succ q' =>
          cases q' with
          | zero => rfl
          | succ q'' =>
            have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
            exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
      | succ p'' =>
        cases p'' with
        | zero =>
          cases q with
          | zero => rfl
          | succ q' =>
            have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
            exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
        | succ p''' =>
          have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
          have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
          exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))
  right_inv y := by
    funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => cases h
      | succ q' =>
        cases q' with
        | zero => cases h
        | succ q'' =>
          cases q'' with
          | zero => rfl
          | succ _ => cases h
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => cases h
        | succ q' =>
          cases q' with
          | zero => rfl
          | succ q'' =>
            have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
            exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
      | succ p'' =>
        cases p'' with
        | zero =>
          cases q with
          | zero => rfl
          | succ q' =>
            have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
            exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
        | succ p''' =>
          have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
          have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
          exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))

private def beta12 (n : Nat) :
    Cohom (mkTotCpx K1B (totGrp_isAb K1B) (totDiff_isAbHom K1B) (totDiff_sq K1B)) n ≃
      Cohom (mkTotCpx K2B (totGrp_isAb K2B) (totDiff_isAbHom K2B) (totDiff_sq K2B)) n :=
  match n with
  | 0 =>
    (zeroDiff_totCohomEquiv obj1B isAb1B 0).trans
      ((totEquiv12_ne2 0 (by decide)).trans (zeroDiff_totCohomEquiv obj2B isAb2B 0).symm)
  | 1 =>
    (zeroDiff_totCohomEquiv obj1B isAb1B 1).trans
      ((totEquiv12_ne2 1 (by decide)).trans (zeroDiff_totCohomEquiv obj2B isAb2B 1).symm)
  | 2 =>
    (zeroDiff_totCohomEquiv obj1B isAb1B 2).trans
      (totEquiv12_deg2.trans (zeroDiff_totCohomEquiv obj2B isAb2B 2).symm)
  | n' + 3 =>
    (zeroDiff_totCohomEquiv obj1B isAb1B (n' + 3)).trans
      ((totEquiv12_ne2 (n' + 3) (fun h => Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))).trans
        (zeroDiff_totCohomEquiv obj2B isAb2B (n' + 3)).symm)

private def elem1B_11 : (totGrp K1B 2).car :=
  fun p q h =>
    match p, q, h with
    | 0, 2, _ => PUnit.unit
    | 1, 1, _ => (1 : Int)
    | 2, 0, _ => PUnit.unit
    | 0, 0, h => False.elim (Nat.noConfusion h)
    | 0, 1, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 0, _ + 3, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h)))
    | 1, 0, h => False.elim (Nat.noConfusion (Nat.succ_inj.mp h))
    | 1, q'' + 2, h =>
      have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
    | 2, q' + 1, h =>
      have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
      False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
    | p'' + 3, q, h =>
      have h1 : (p'' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 2) q).symm h)
      have h2 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h1)
      False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h2))

private theorem prove_part2 : part2_global_cohomology_does_not_preserve_leray_filtration := by
  constructor
  · -- (2A) Same-map counterexample on K2A
    refine ⟨K2A, totGrp_isAb K2A, totDiff_isAbHom K2A, totDiff_sq K2A,
      zeroDiff_fStar obj2A isAb2A, fun _ => Equiv.refl _, beta2A, ?_, ?_, ?_, ?_⟩
    · intro n z
      exact ⟨zeroDiffDouble_totDiff_eq_zero obj2A isAb2A n (zeroDiff_horizElem obj2A isAb2A n z.1), rfl⟩
    · intro n y
      cases n with
      | zero => rfl
      | succ n' =>
        cases n' with
        | zero => rfl
        | succ n'' =>
          cases n'' with
          | zero =>
            change (zeroDiff_totCohomEquiv obj2A isAb2A 2).symm
              (swap2A (zeroDiff_horizElem obj2A isAb2A 2 (zeroDiff_row0CohomEquiv obj2A isAb2A 2 y))) =
              (zeroDiff_totCohomEquiv obj2A isAb2A 2).symm
                (zeroDiff_horizElem obj2A isAb2A 2 (zeroDiff_row0CohomEquiv obj2A isAb2A 2 y))
            congr 1
            funext p q h
            cases p with
            | zero =>
              cases q with
              | zero => cases h
              | succ q' =>
                cases q' with
                | zero => cases h
                | succ q'' =>
                  cases q'' with
                  | zero => rfl
                  | succ _ => cases h
            | succ p' =>
              cases p' with
              | zero =>
                cases q with
                | zero => cases h
                | succ q' =>
                  cases q' with
                  | zero => rfl
                  | succ q'' =>
                    have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
                    exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
              | succ p'' =>
                cases p'' with
                | zero =>
                  cases q with
                  | zero => rfl
                  | succ q' =>
                    have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
                    exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
                | succ p''' =>
                  have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
                  have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
                  exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))
          | succ _ => rfl
    · let c0 := (zeroDiff_totCohomEquiv obj2A isAb2A 2).symm elem2A_11
      refine ⟨c0, ?_, ?_⟩
      · refine ⟨⟨elem2A_11, zeroDiffDouble_totDiff_eq_zero obj2A isAb2A 2 elem2A_11⟩, ?_, rfl⟩
        intro i j h hi
        cases i with
        | zero =>
          cases j with
          | zero => cases h
          | succ j' =>
            cases j' with
            | zero => cases h
            | succ j'' =>
              cases j'' with
              | zero => rfl
              | succ _ => cases h
        | succ i' => exact False.elim (Nat.not_lt_zero i' (Nat.lt_of_succ_lt_succ hi))
      · intro hfilt
        rcases hfilt with ⟨x, hxFilt, hxc⟩
        have heq := congrArg (zeroDiff_totCohomEquiv obj2A isAb2A 2) hxc
        have h02 : x.1 0 2 rfl = (1 : Int) := congrFun (congrFun (congrFun heq 0) 2) rfl
        have hzero : x.1 0 2 rfl = (0 : Int) := hxFilt 0 2 rfl (Nat.zero_lt_one)
        rw [hzero] at h02
        exact absurd h02 (by decide : ¬((0 : Int) = (1 : Int)))
    · intro Φ hInd
      let c0 := (zeroDiff_totCohomEquiv obj2A isAb2A 2).symm elem2A_11
      have hc0 : InLerayFilt K2A (totGrp_isAb K2A) (totDiff_isAbHom K2A) (totDiff_sq K2A) 1 2 c0 := by
        refine ⟨⟨elem2A_11, zeroDiffDouble_totDiff_eq_zero obj2A isAb2A 2 elem2A_11⟩, ?_, rfl⟩
        intro i j h hi
        cases i with
        | zero =>
          cases j with
          | zero => cases h
          | succ j' =>
            cases j' with
            | zero => cases h
            | succ j'' =>
              cases j'' with
              | zero => rfl
              | succ _ => cases h
        | succ i' => exact False.elim (Nat.not_lt_zero i' (Nat.lt_of_succ_lt_succ hi))
      have hfilt := doubleMap_preserves_leray_filt K2A K2A Φ
        (totGrp_isAb K2A) (totDiff_isAbHom K2A) (totDiff_sq K2A)
        (totGrp_isAb K2A) (totDiff_isAbHom K2A) (totDiff_sq K2A) 2 (beta2A 2) hInd 1 c0 hc0
      rcases hfilt with ⟨x, hxFilt, hxc⟩
      have heq := congrArg (zeroDiff_totCohomEquiv obj2A isAb2A 2) hxc
      have h02 : x.1 0 2 rfl = (1 : Int) := congrFun (congrFun (congrFun heq 0) 2) rfl
      have hzero : x.1 0 2 rfl = (0 : Int) := hxFilt 0 2 rfl (Nat.zero_lt_one)
      rw [hzero] at h02
      exact absurd h02 (by decide : ¬((0 : Int) = (1 : Int)))
  · -- (2B) Distinct-maps counterexample on K1B and K2B
    have hz2 : IsCocycle (mkTotCpx K2B (totGrp_isAb K2B) (totDiff_isAbHom K2B) (totDiff_sq K2B))
        2 ((totGrp K2B 2).zero) :=
      zeroDiffDouble_totDiff_eq_zero obj2B isAb2B 2 _
    refine ⟨K1B, K2B,
      totGrp_isAb K1B, totDiff_isAbHom K1B, totDiff_sq K1B,
      totGrp_isAb K2B, totDiff_isAbHom K2B, totDiff_sq K2B,
      zeroDiff_fStar obj1B isAb1B, zeroDiff_fStar obj2B isAb2B,
      row0Equiv12, beta12, hz2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n z
      exact ⟨zeroDiffDouble_totDiff_eq_zero obj1B isAb1B n (zeroDiff_horizElem obj1B isAb1B n z.1), rfl⟩
    · intro n z
      exact ⟨zeroDiffDouble_totDiff_eq_zero obj2B isAb2B n (zeroDiff_horizElem obj2B isAb2B n z.1), rfl⟩
    · intro n y
      cases n with
      | zero =>
        change (zeroDiff_totCohomEquiv obj2B isAb2B 0).symm _ =
          (zeroDiff_totCohomEquiv obj2B isAb2B 0).symm _
        congr 1
        funext p q h
        cases p with
        | zero =>
          cases q with
          | zero => rfl
          | succ _ => cases h
        | succ _ =>
          exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add _ _).symm h))
      | succ n' =>
        cases n' with
        | zero =>
          change (zeroDiff_totCohomEquiv obj2B isAb2B 1).symm _ =
            (zeroDiff_totCohomEquiv obj2B isAb2B 1).symm _
          congr 1
          funext p q h
          cases p with
          | zero =>
            cases q with
            | zero => cases h
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ _ => cases h
          | succ p' =>
            cases p' with
            | zero =>
              cases q with
              | zero => rfl
              | succ q' =>
                have h1 : 0 + (q' + 1) = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h)
                cases h1
            | succ p'' =>
              have h1 : (p'' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p'' + 1) q).symm h)
              exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p'' q).symm h1))
        | succ n'' =>
          cases n'' with
          | zero =>
            change (zeroDiff_totCohomEquiv obj2B isAb2B 2).symm _ =
              (zeroDiff_totCohomEquiv obj2B isAb2B 2).symm _
            congr 1
            funext p q h
            cases p with
            | zero =>
              cases q with
              | zero => cases h
              | succ q' =>
                cases q' with
                | zero => cases h
                | succ q'' =>
                  cases q'' with
                  | zero => rfl
                  | succ _ => cases h
            | succ p' =>
              cases p' with
              | zero =>
                cases q with
                | zero => cases h
                | succ q' =>
                  cases q' with
                  | zero => rfl
                  | succ q'' =>
                    have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
                    exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
              | succ p'' =>
                cases p'' with
                | zero =>
                  cases q with
                  | zero => rfl
                  | succ q' =>
                    have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
                    exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
                | succ p''' =>
                  have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
                  have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
                  exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))
          | succ n''' =>
            change (zeroDiff_totCohomEquiv obj2B isAb2B (n''' + 3)).symm _ =
              (zeroDiff_totCohomEquiv obj2B isAb2B (n''' + 3)).symm _
            congr 1
            funext p q h
            cases p with
            | zero =>
              cases q with
              | zero => cases h
              | succ q' =>
                cases q' with
                | zero => cases h
                | succ q'' =>
                  cases q'' with
                  | zero => cases h
                  | succ _ => rfl
            | succ p' =>
              cases p' with
              | zero =>
                cases q with
                | zero => cases h
                | succ q' =>
                  cases q' with
                  | zero => cases h
                  | succ _ => rfl
              | succ p'' =>
                cases q with
                | zero => rfl
                | succ _ => rfl
    · intro c hc
      rcases hc with ⟨x, hxFilt, hxc⟩
      rw [← hxc]
      have hxeq : x.1 = (totGrp K2B 2).zero := by
        funext p q h
        cases p with
        | zero =>
          exact hxFilt 0 q h Nat.zero_lt_one
        | succ p' =>
          cases p' with
          | zero =>
            cases q with
            | zero => cases h
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ q'' =>
                have h1 : (q'' + 1) + 2 = 2 := by rw [Nat.add_comm] at h; exact h
                exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Nat.succ_inj.mp h1)))
          | succ p'' =>
            cases p'' with
            | zero =>
              cases q with
              | zero => rfl
              | succ q' =>
                have h1 : 1 + (q' + 1) = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add 1 (q' + 1)).symm h)
                exact False.elim (Nat.noConfusion (Nat.succ_inj.mp (Eq.trans (Nat.succ_add 0 (q' + 1)).symm h1)))
            | succ p''' =>
              have h1 : (p''' + 2) + q = 1 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 2) q).symm h)
              have h2 : (p''' + 1) + q = 0 := Nat.succ_inj.mp (Eq.trans (Nat.succ_add (p''' + 1) q).symm h1)
              exact False.elim (Nat.noConfusion (Eq.trans (Nat.succ_add p''' q).symm h2))
      change cohomClass _ 2 x = cohomClass _ 2 ⟨(totGrp K2B 2).zero, hz2⟩
      congr 1
      exact Subtype.ext hxeq
    · let c1 := (zeroDiff_totCohomEquiv obj1B isAb1B 2).symm elem1B_11
      refine ⟨c1, ?_, ?_⟩
      · refine ⟨⟨elem1B_11, zeroDiffDouble_totDiff_eq_zero obj1B isAb1B 2 elem1B_11⟩, ?_, rfl⟩
        intro i j h hi
        cases i with
        | zero =>
          cases j with
          | zero => cases h
          | succ j' =>
            cases j' with
            | zero => cases h
            | succ j'' =>
              cases j'' with
              | zero => rfl
              | succ _ => cases h
        | succ i' => exact False.elim (Nat.not_lt_zero i' (Nat.lt_of_succ_lt_succ hi))
      · intro heq
        have hv := congrArg (zeroDiff_totCohomEquiv obj2B isAb2B 2) heq
        have h02 : (1 : Int) = (0 : Int) := congrFun (congrFun (congrFun hv 0) 2) rfl
        exact absurd h02 (by decide : ¬((1 : Int) = (0 : Int)))
    · intro Φ hInd
      let c1 := (zeroDiff_totCohomEquiv obj1B isAb1B 2).symm elem1B_11
      have hc1 : InLerayFilt K1B (totGrp_isAb K1B) (totDiff_isAbHom K1B) (totDiff_sq K1B) 1 2 c1 := by
        refine ⟨⟨elem1B_11, zeroDiffDouble_totDiff_eq_zero obj1B isAb1B 2 elem1B_11⟩, ?_, rfl⟩
        intro i j h hi
        cases i with
        | zero =>
          cases j with
          | zero => cases h
          | succ j' =>
            cases j' with
            | zero => cases h
            | succ j'' =>
              cases j'' with
              | zero => rfl
              | succ _ => cases h
        | succ i' => exact False.elim (Nat.not_lt_zero i' (Nat.lt_of_succ_lt_succ hi))
      have hfilt := doubleMap_preserves_leray_filt K1B K2B Φ
        (totGrp_isAb K1B) (totDiff_isAbHom K1B) (totDiff_sq K1B)
        (totGrp_isAb K2B) (totDiff_isAbHom K2B) (totDiff_sq K2B) 2 (beta12 2) hInd 1 c1 hc1
      rcases hfilt with ⟨x, hxFilt, hxc⟩
      have hv := congrArg (zeroDiff_totCohomEquiv obj2B isAb2B 2) hxc
      have h02 : x.1 0 2 rfl = (1 : Int) := congrFun (congrFun (congrFun hv 0) 2) rfl
      have hzero : x.1 0 2 rfl = (0 : Int) := hxFilt 0 2 rfl Nat.zero_lt_one
      rw [hzero] at h02
      exact absurd h02 (by decide : ¬((0 : Int) = (1 : Int)))

/-! ### Part 3: Concrete Topological Leray Presheaf Counterexample -/

private def f1Top : ContMap (discreteTop (Fin 3)) (discreteTop Bool) where
  fn i := match i with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
  cont _ _ := trivial

private def f2Top : ContMap (discreteTop (Fin 3)) (discreteTop Bool) where
  fn i := match i with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => true
  cont _ _ := trivial

private def alphaTop : AbIso (globalH0 (discreteTop Bool)) (globalH0 (discreteTop Bool)) where
  toHom := ⟨fun s => s⟩
  invHom := ⟨fun s => s⟩
  to_isHom _ _ := rfl
  inv_isHom _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def betaTopFn (s : Fin 3 → Int) : Fin 3 → Int
  | ⟨0, _⟩ => s ⟨0, by decide⟩
  | ⟨1, _⟩ => Int.add (s ⟨0, by decide⟩) (Int.add (Int.neg (s ⟨1, by decide⟩)) (s ⟨2, by decide⟩))
  | ⟨2, _⟩ => s ⟨2, by decide⟩

private lemma int_add_four (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + (b + (c + d)) := Int.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [Int.add_assoc]
    _ = a + ((c + b) + d) := by rw [Int.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Int.add_assoc]
    _ = (a + c) + (b + d) := (Int.add_assoc _ _ _).symm

private lemma int_beta_add (a1 b1 c1 a2 b2 c2 : Int) :
    Int.add (Int.add a1 a2) (Int.add (Int.neg (Int.add b1 b2)) (Int.add c1 c2)) =
      Int.add (Int.add a1 (Int.add (Int.neg b1) c1)) (Int.add a2 (Int.add (Int.neg b2) c2)) := by
  change (a1 + a2) + (-(b1 + b2) + (c1 + c2)) = (a1 + (-b1 + c1)) + (a2 + (-b2 + c2))
  rw [Int.neg_add, int_add_four (-b1) (-b2) c1 c2, int_add_four a1 a2]

private lemma int_beta_invol (a b c : Int) :
    Int.add a (Int.add (Int.neg (Int.add a (Int.add (Int.neg b) c))) c) = b := by
  change a + (-(a + (-b + c)) + c) = b
  rw [Int.neg_add, Int.neg_add, Int.neg_neg]
  calc
    a + (-a + (b + -c) + c) = (a + -a) + ((b + -c) + c) := by
      rw [Int.add_assoc (-a), ← Int.add_assoc a (-a)]
    _ = 0 + (b + (-c + c)) := by
      rw [Int.add_right_neg, Int.add_assoc b (-c) c]
    _ = b := by
      rw [Int.zero_add, Int.add_left_neg, Int.add_zero]

private def betaTop : AbIso (globalH0 (discreteTop (Fin 3))) (globalH0 (discreteTop (Fin 3))) where
  toHom := ⟨betaTopFn⟩
  invHom := ⟨betaTopFn⟩
  to_isHom s1 s2 := by
    funext i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => exact int_beta_add _ _ _ _ _ _
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))
  inv_isHom s1 s2 := by
    funext i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => exact int_beta_add _ _ _ _ _ _
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))
  left_inv s := by
    funext i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => exact int_beta_invol _ _ _
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))
  right_inv s := by
    funext i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero => exact int_beta_invol _ _ _
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private lemma fnAbGrp_isAb (X : Type) : IsAbGrp (fnAbGrp X) where
  add_assoc f g h := by funext x; exact Int.add_assoc _ _ _
  zero_add f := by funext x; exact Int.zero_add _
  add_neg f := by funext x; exact Int.add_right_neg _
  add_comm f g := by funext x; exact Int.add_comm _ _

private lemma fnHom_scale_nat {A B : Type} (φ : AbHom (fnAbGrp A) (fnAbGrp B))
    (hφ : IsAbHom φ) (s : (fnAbGrp A).car) (y : B) (n : Nat) :
    φ.fn (fun x => (Int.ofNat n) * (s x)) y = (Int.ofNat n) * (φ.fn s y) := by
  induction n with
  | zero =>
    have hz : (fun x => (Int.ofNat 0) * (s x)) = (fnAbGrp A).zero := by
      funext x
      exact Int.zero_mul (s x)
    rw [hz, hom_map_zero (fnAbGrp_isAb A) (fnAbGrp_isAb B) hφ]
    exact (Int.zero_mul _).symm
  | succ k ih =>
    let sk : (fnAbGrp A).car := fun x => (Int.ofNat k) * (s x)
    have hsplit : (fun x => (Int.ofNat (k + 1)) * (s x)) = (fnAbGrp A).add sk s := by
      funext x
      change (Int.ofNat k + 1) * (s x) = (Int.ofNat k) * (s x) + s x
      rw [Int.add_mul, Int.one_mul]
    rw [hsplit, hφ sk s]
    change φ.fn sk y + φ.fn s y = (Int.ofNat k + 1) * (φ.fn s y)
    rw [ih, Int.add_mul, Int.one_mul]

private lemma fnHom_scale_int {A B : Type} (φ : AbHom (fnAbGrp A) (fnAbGrp B))
    (hφ : IsAbHom φ) (s : (fnAbGrp A).car) (y : B) (k : Int) :
    φ.fn (fun x => k * (s x)) y = k * (φ.fn s y) := by
  cases k with
  | ofNat n => exact fnHom_scale_nat φ hφ s y n
  | negSucc n =>
    let sn : (fnAbGrp A).car := fun x => (Int.ofNat (n + 1)) * (s x)
    have hneg : (fun x => (Int.negSucc n) * (s x)) = (fnAbGrp A).neg sn := by
      funext x
      change (-(Int.ofNat (n + 1))) * (s x) = -((Int.ofNat (n + 1)) * (s x))
      exact Int.neg_mul (Int.ofNat (n + 1)) (s x)
    rw [hneg, hom_map_neg (fnAbGrp_isAb A) (fnAbGrp_isAb B) hφ sn]
    change -(φ.fn sn y) = (-(Int.ofNat (n + 1))) * (φ.fn s y)
    rw [fnHom_scale_nat φ hφ s y (n + 1), Int.neg_mul]

private def UFalse : OpenSet (discreteTop Bool) :=
  ⟨fun b => b = false, trivial⟩

private lemma preimage_f2_unique (x : preimageType f2Top UFalse) :
    x = ⟨⟨0, by decide⟩, rfl⟩ := by
  rcases x with ⟨⟨v, hv⟩, hfx⟩
  cases v with
  | zero => rfl
  | succ v' =>
    cases v' with
    | zero => exact False.elim (Bool.noConfusion hfx)
    | succ v'' =>
      cases v'' with
      | zero => exact False.elim (Bool.noConfusion hfx)
      | succ _ =>
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem prove_part3 : part3_topological_leray_presheaf_counterexample := by
  refine ⟨f1Top, f2Top, alphaTop, betaTop, UFalse, fun _ => rfl, ?_, ?_⟩
  · intro s
    funext i
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ v' =>
      cases v' with
      | zero =>
        change s false + (-(s false) + s true) = s true
        rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      | succ v'' =>
        cases v'' with
        | zero => rfl
        | succ _ =>
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))
  · refine ⟨fun e => ?_⟩
    let x0 : preimageType f2Top UFalse := ⟨⟨0, by decide⟩, rfl⟩
    let p0 : preimageType f1Top UFalse := ⟨⟨0, by decide⟩, rfl⟩
    let p1 : preimageType f1Top UFalse := ⟨⟨1, by decide⟩, rfl⟩
    let e1 : (lerayPresheaf0 f1Top UFalse).car := fun x => if x.1.val = 0 then 1 else 0
    let e2 : (lerayPresheaf0 f1Top UFalse).car := fun x => if x.1.val = 1 then 1 else 0
    let a : Int := e.toHom.fn e1 x0
    let b : Int := e.toHom.fn e2 x0
    if ha : a = 0 then
      have hzero : e.toHom.fn e1 = (lerayPresheaf0 f2Top UFalse).zero := by
        funext y
        rw [preimage_f2_unique y]
        exact ha
      have he1 : e1 = (lerayPresheaf0 f1Top UFalse).zero := by
        calc
          e1 = e.invHom.fn (e.toHom.fn e1) := (e.left_inv e1).symm
          _ = e.invHom.fn (lerayPresheaf0 f2Top UFalse).zero := by rw [hzero]
          _ = (lerayPresheaf0 f1Top UFalse).zero :=
            hom_map_zero (fnAbGrp_isAb _) (fnAbGrp_isAb _) e.inv_isHom
      have h10 : (1 : Int) = (0 : Int) := congrFun he1 p0
      exact absurd h10 (by decide)
    else
      let v1 : (lerayPresheaf0 f1Top UFalse).car := fun x => b * (e1 x)
      let v2 : (lerayPresheaf0 f1Top UFalse).car := fun x => a * (e2 x)
      let v : (lerayPresheaf0 f1Top UFalse).car :=
        (lerayPresheaf0 f1Top UFalse).add v1 ((lerayPresheaf0 f1Top UFalse).neg v2)
      have hv0 : e.toHom.fn v = (lerayPresheaf0 f2Top UFalse).zero := by
        funext y
        rw [preimage_f2_unique y]
        have h1 := e.to_isHom v1 ((lerayPresheaf0 f1Top UFalse).neg v2)
        have h2 : e.toHom.fn ((lerayPresheaf0 f1Top UFalse).neg v2) =
            (lerayPresheaf0 f2Top UFalse).neg (e.toHom.fn v2) :=
          hom_map_neg (fnAbGrp_isAb _) (fnAbGrp_isAb _) e.to_isHom v2
        have h3 : e.toHom.fn v = (lerayPresheaf0 f2Top UFalse).add (e.toHom.fn v1)
            ((lerayPresheaf0 f2Top UFalse).neg (e.toHom.fn v2)) := by
          rw [h1, h2]
        rw [h3]
        change e.toHom.fn (fun x => b * (e1 x)) x0 + -(e.toHom.fn (fun x => a * (e2 x)) x0) = 0
        rw [fnHom_scale_int e.toHom e.to_isHom e1 x0 b,
          fnHom_scale_int e.toHom e.to_isHom e2 x0 a]
        change b * a + -(a * b) = 0
        rw [Int.mul_comm b a, Int.add_right_neg]
      have hv_eq : v = (lerayPresheaf0 f1Top UFalse).zero := by
        calc
          v = e.invHom.fn (e.toHom.fn v) := (e.left_inv v).symm
          _ = e.invHom.fn (lerayPresheaf0 f2Top UFalse).zero := by rw [hv0]
          _ = (lerayPresheaf0 f1Top UFalse).zero :=
            hom_map_zero (fnAbGrp_isAb _) (fnAbGrp_isAb _) e.inv_isHom
      have hp1 : v p1 = 0 := congrFun hv_eq p1
      have hna : -a = 0 := by
        change b * 0 + -(a * 1) = 0 at hp1
        rw [Int.mul_zero, Int.zero_add, Int.mul_one] at hp1
        exact hp1
      have ha0 : a = 0 := by
        calc
          a = -(-a) := (Int.neg_neg a).symm
          _ = -0 := by rw [hna]
          _ = 0 := rfl
      exact ha ha0

end OMA.P_mo_304248

theorem OMA.solution : type_of% @OMA.S_mo_304248.main :=
  ⟨OMA.P_mo_304248.prove_part1, OMA.P_mo_304248.prove_part2, OMA.P_mo_304248.prove_part3⟩
