import OMAStatements.S_mo_285640

namespace OMA.P_mo_285640

open OMA.S_mo_285640

/-! ### Part 1: Exact fiber criterion for `(L, ε)`-uniqueness -/

private def swapElem {α : Type} (dec : ∀ x y : α, Decidable (x = y)) (a b x : α) : α :=
  match dec x a with
  | isTrue _ => b
  | isFalse _ =>
    match dec x b with
    | isTrue _ => a
    | isFalse _ => x

private theorem swapElem_left {α : Type} (dec : ∀ x y : α, Decidable (x = y)) (a b : α) :
    swapElem dec a b a = b := by
  unfold swapElem
  cases dec a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

private theorem swapElem_invol {α : Type} (dec : ∀ x y : α, Decidable (x = y)) (a b x : α) :
    swapElem dec a b (swapElem dec a b x) = x := by
  unfold swapElem
  cases hx1 : dec x a with
  | isTrue hxa =>
    subst hxa
    cases dec b x with
    | isTrue hbx => exact hbx
    | isFalse _ =>
      cases dec b b with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
  | isFalse hxa =>
    cases hx2 : dec x b with
    | isTrue hxb =>
      subst hxb
      cases dec a a with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
    | isFalse hxb =>
      rw [hx1, hx2]

private theorem swapElem_preserves {α β : Type} (dec : ∀ x y : α, Decidable (x = y))
    (f : α → β) {a b : α} (hab : f a = f b) (x : α) :
    f (swapElem dec a b x) = f x := by
  unfold swapElem
  cases dec x a with
  | isTrue hxa => subst hxa; exact hab.symm
  | isFalse _ =>
    cases dec x b with
    | isTrue hxb => subst hxb; exact hab
    | isFalse _ => rfl

theorem part1_fiber_criterion
    (W A : AbelianCharGroup) (dec : ∀ x y : A.Carrier, Decidable (x = y))
    (ψ : CharGroupIso W A) (I : LocalInvData A) :
    (∀ η : W.Carrier → A.Carrier,
      (IsBijective η ∧ PreservesInv I ψ η) ↔
        ∃ σ : A.Carrier → A.Carrier,
          IsBijective σ ∧ (∀ a : A.Carrier, I.eval (σ a) = I.eval a) ∧
          η = fun ρ => σ (ψ.toFun ρ)) ∧
    ((∀ η : W.Carrier → A.Carrier,
        IsBijective η → PreservesInv I ψ η → η = ψ.toFun) ↔
      (∀ a b : A.Carrier, I.eval a = I.eval b → a = b)) := by
  constructor
  · intro η
    constructor
    · intro ⟨⟨η_inv, hleft, hright⟩, hpres⟩
      refine ⟨fun a => η (ψ.invFun a), ?_, ?_, ?_⟩
      · refine ⟨fun b => ψ.toFun (η_inv b), ?_, ?_⟩
        · intro a
          dsimp only
          rw [hleft, ψ.right_inv]
        · intro b
          dsimp only
          rw [ψ.left_inv, hright]
      · intro a
        dsimp only
        have h := hpres (ψ.invFun a)
        rw [ψ.right_inv] at h
        exact h
      · funext ρ
        dsimp only
        rw [ψ.left_inv]
    · intro ⟨σ, ⟨σ_inv, hsleft, hsright⟩, hspres, hη⟩
      subst hη
      constructor
      · refine ⟨fun b => ψ.invFun (σ_inv b), ?_, ?_⟩
        · intro ρ
          dsimp only
          rw [hsleft, ψ.left_inv]
        · intro b
          dsimp only
          rw [ψ.right_inv, hsright]
      · intro ρ
        exact hspres (ψ.toFun ρ)
  · constructor
    · intro huniq a b hab
      cases dec a b with
      | isTrue heq => exact heq
      | isFalse hne =>
        let η : W.Carrier → A.Carrier := fun ρ => swapElem dec a b (ψ.toFun ρ)
        have hη_bij : IsBijective η := by
          refine ⟨fun y => ψ.invFun (swapElem dec a b y), ?_, ?_⟩
          · intro ρ
            dsimp only [η]
            rw [swapElem_invol dec a b (ψ.toFun ρ), ψ.left_inv]
          · intro y
            dsimp only [η]
            rw [ψ.right_inv, swapElem_invol dec a b y]
        have hη_pres : PreservesInv I ψ η :=
          fun ρ => swapElem_preserves dec I.eval hab (ψ.toFun ρ)
        have hη_eq : η = ψ.toFun := huniq η hη_bij hη_pres
        have hval := congrFun hη_eq (ψ.invFun a)
        dsimp only [η] at hval
        rw [ψ.right_inv] at hval
        have hba : b = a := (swapElem_left dec a b).symm.trans hval
        exact absurd hba.symm hne
    · intro hinj η _ hpres
      funext ρ
      exact hinj (η ρ) (ψ.toFun ρ) (hpres ρ)

/-! ### Part 2: Archimedean non-uniqueness and orientation normalization -/

private def archConjIso : CharGroupIso archWeightGroup archWeightGroup where
  toFun := Int.neg
  invFun := Int.neg
  left_inv := Int.neg_neg
  right_inv := Int.neg_neg
  map_mul := fun _ _ => Int.neg_add

private theorem archConjIso_preserves :
    PreservesInv archLEInv (idCharGroupIso archWeightGroup) archConjIso.toFun :=
  fun n => Int.natAbs_neg (n : Int)

private theorem neg_one_ne_one : (-1 : Int) ≠ (1 : Int) := by
  intro h
  exact Int.noConfusion h

private theorem archConjIso_ne_id : archConjIso.toFun ≠ fun x => x := by
  intro h
  have h1 := congrFun h (1 : Int)
  exact neg_one_ne_one h1

private theorem arch_iso_map_zero (η : CharGroupIso archWeightGroup archWeightGroup)
    (hpres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun) :
    (η.toFun (0 : Int) : Int) = (0 : Int) := by
  have h0 : (η.toFun (0 : Int) : Int).natAbs = 0 := hpres (0 : Int)
  exact Int.natAbs_eq_zero.mp h0

private theorem arch_iso_map_neg (η : CharGroupIso archWeightGroup archWeightGroup)
    (hpres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun)
    (n : Int) :
    (η.toFun (-n) : Int) = Int.neg (η.toFun n) := by
  let f : Int → Int := η.toFun
  have hadd : f (-n) + f n = (0 : Int) := by
    have hm : f (-n + n) = f (-n) + f n := η.map_mul (-n) n
    rw [← hm, Int.add_left_neg]
    exact arch_iso_map_zero η hpres
  have h1 : (f (-n) + f n) + -(f n) = (0 : Int) + -(f n) :=
    congrArg (· + -(f n)) hadd
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h1
  exact h1

private theorem arch_iso_ofNat_id (η : CharGroupIso archWeightGroup archWeightGroup)
    (hpres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun)
    (h1 : (η.toFun (1 : Int) : Int) = (1 : Int)) :
    ∀ m : Nat, (η.toFun (Int.ofNat m) : Int) = Int.ofNat m
  | 0 => arch_iso_map_zero η hpres
  | m + 1 => by
    let f : Int → Int := η.toFun
    have hsplit : Int.ofNat (m + 1) = Int.ofNat m + (1 : Int) := rfl
    have hm : f (Int.ofNat m + (1 : Int)) = f (Int.ofNat m) + f (1 : Int) :=
      η.map_mul (Int.ofNat m) (1 : Int)
    have ih : f (Int.ofNat m) = Int.ofNat m := arch_iso_ofNat_id η hpres h1 m
    have h1' : f (1 : Int) = (1 : Int) := h1
    change f (Int.ofNat (m + 1)) = Int.ofNat (m + 1)
    rw [hsplit, hm, ih, h1']

private theorem arch_iso_ofNat_neg (η : CharGroupIso archWeightGroup archWeightGroup)
    (hpres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun)
    (h1 : (η.toFun (1 : Int) : Int) = (-1 : Int)) :
    ∀ m : Nat, (η.toFun (Int.ofNat m) : Int) = -(Int.ofNat m)
  | 0 => arch_iso_map_zero η hpres
  | m + 1 => by
    let f : Int → Int := η.toFun
    have hsplit : Int.ofNat (m + 1) = Int.ofNat m + (1 : Int) := rfl
    have hm : f (Int.ofNat m + (1 : Int)) = f (Int.ofNat m) + f (1 : Int) :=
      η.map_mul (Int.ofNat m) (1 : Int)
    have ih : f (Int.ofNat m) = -(Int.ofNat m) := arch_iso_ofNat_neg η hpres h1 m
    have h1' : f (1 : Int) = (-1 : Int) := h1
    change f (Int.ofNat (m + 1)) = -(Int.ofNat (m + 1))
    rw [hsplit, hm, ih, h1', Int.neg_add]

private theorem arch_iso_classify (η : CharGroupIso archWeightGroup archWeightGroup)
    (hpres : PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun) :
    (η.toFun = fun x => x) ∨ (η.toFun = Int.neg) := by
  have habs : (η.toFun (1 : Int) : Int).natAbs = 1 := hpres (1 : Int)
  cases hv : (η.toFun (1 : Int) : Int) with
  | ofNat k =>
    rw [hv] at habs
    have hk : k = 1 := habs
    subst hk
    left
    funext n
    cases n with
    | ofNat m => exact arch_iso_ofNat_id η hpres hv m
    | negSucc m =>
      have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hneg, arch_iso_map_neg η hpres (Int.ofNat (m + 1)),
        arch_iso_ofNat_id η hpres hv (m + 1)]
      rfl
  | negSucc k =>
    rw [hv] at habs
    have hk : k + 1 = 1 := habs
    have hk0 : k = 0 := Nat.succ.inj hk
    subst hk0
    right
    funext n
    cases n with
    | ofNat m => exact arch_iso_ofNat_neg η hpres hv m
    | negSucc m =>
      have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
      rw [hneg, arch_iso_map_neg η hpres (Int.ofNat (m + 1)),
        arch_iso_ofNat_neg η hpres hv (m + 1)]

theorem part2_archimedean :
    (∃ η : CharGroupIso archWeightGroup archWeightGroup,
      PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun ∧
      η.toFun ≠ fun x => x) ∧
    (∀ η : CharGroupIso archWeightGroup archWeightGroup,
      PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun →
      (η.toFun = fun x => x) ∨ (η.toFun = Int.neg)) ∧
    (∀ η : CharGroupIso archWeightGroup archWeightGroup,
      PreservesInv archLEInv (idCharGroupIso archWeightGroup) η.toFun →
      η.toFun (1 : Int) = (1 : Int) → η.toFun = fun x => x) := by
  refine ⟨⟨archConjIso, archConjIso_preserves, archConjIso_ne_id⟩,
    fun η hpres => arch_iso_classify η hpres, ?_⟩
  intro η hpres h1
  cases arch_iso_classify η hpres with
  | inl hid => exact hid
  | inr hneg =>
    have hcontra : (-1 : Int) = (1 : Int) := by
      have h := congrFun hneg (1 : Int)
      exact h.symm.trans h1
    exact absurd hcontra neg_one_ne_one

/-! ### Part 3: Twist-equivariant uniqueness -/

theorem part3_twist_uniqueness
    (W A : AbelianCharGroup) (ψ : CharGroupIso W A) (I : LocalInvData A)
    (T : A.Carrier → Prop)
    (hsep : ∀ a b : A.Carrier,
      (∀ t : A.Carrier, T t → I.eval (A.mul t a) = I.eval (A.mul t b)) → a = b) :
    (∀ η : W.Carrier → A.Carrier,
      PreservesInv I ψ η →
      (∀ (t : A.Carrier) (ρ : W.Carrier), T t →
        η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) →
      η = ψ.toFun) ∧
    (∀ η : W.Carrier → A.Carrier,
      PreservesInv I ψ η →
      (∀ x y : W.Carrier, η (W.mul x y) = A.mul (η x) (η y)) →
      (∀ t : A.Carrier, T t → η (ψ.invFun t) = t) →
      η = ψ.toFun) := by
  have hmain : ∀ η : W.Carrier → A.Carrier,
      PreservesInv I ψ η →
      (∀ (t : A.Carrier) (ρ : W.Carrier), T t →
        η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) →
      η = ψ.toFun := by
    intro η hpres hequiv
    funext ρ
    apply hsep (η ρ) (ψ.toFun ρ)
    intro t ht
    rw [← hequiv t ρ ht, hpres (W.mul (ψ.invFun t) ρ), ψ.map_mul, ψ.right_inv]
  refine ⟨hmain, ?_⟩
  intro η hpres hmul hagree
  apply hmain η hpres
  intro t ρ ht
  rw [hmul (ψ.invFun t) ρ, hagree t ht]

/-! ### Part 4: Global-local rigidity and simultaneous symmetry obstruction -/

theorem part4_global_local :
    (∀ (S : GlobalLocalSystem),
      (∀ a b : S.A_glob.Carrier, (∀ v : S.Place, S.resA v a = S.resA v b) → a = b) →
      ∀ η_glob : S.W_glob.Carrier → S.A_glob.Carrier,
        (∀ (v : S.Place) (ρ : S.W_glob.Carrier),
          S.resA v (η_glob ρ) = (S.ψ_loc v).toFun (S.resW v ρ)) →
        η_glob = S.ψ_glob.toFun) ∧
    (∃ (η_glob : CharGroupIso archGlobalSystem.W_glob archGlobalSystem.A_glob)
      (η_loc : ∀ v : archGlobalSystem.Place,
        CharGroupIso (archGlobalSystem.W_loc v) (archGlobalSystem.A_loc v)),
      η_glob.toFun ≠ archGlobalSystem.ψ_glob.toFun ∧
      (∀ v : archGlobalSystem.Place,
        PreservesInv archLEInv (archGlobalSystem.ψ_loc v) (η_loc v).toFun) ∧
      (∀ (v : archGlobalSystem.Place) (ρ : archGlobalSystem.W_glob.Carrier),
        archGlobalSystem.resA v (η_glob.toFun ρ) =
          (η_loc v).toFun (archGlobalSystem.resW v ρ))) := by
  constructor
  · intro S hinj η_glob hcompat
    funext ρ
    apply hinj (η_glob ρ) (S.ψ_glob.toFun ρ)
    intro v
    rw [hcompat v ρ, S.compat v ρ]
  · refine ⟨archConjIso, fun _ => archConjIso, archConjIso_ne_id,
      fun _ => archConjIso_preserves, fun _ _ => rfl⟩

end OMA.P_mo_285640

theorem OMA.solution : type_of% @OMA.S_mo_285640.main :=
  ⟨OMA.P_mo_285640.part1_fiber_criterion,
   OMA.P_mo_285640.part2_archimedean,
   OMA.P_mo_285640.part3_twist_uniqueness,
   OMA.P_mo_285640.part4_global_local⟩
