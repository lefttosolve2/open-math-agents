import OMAStatements.S_mo_513076

/-!
# Proof of MO 513076 (Locally separated algebraic spaces)

Self-contained proof (zero extra imports beyond `OMAStatements.S_mo_513076`) of
all five conjuncts of `OMA.S_mo_513076.main`:
- `part1`: Topological characterizations of locally closed subsets (closed ->
  locally closed, open-neighborhood criterion, Zariski-local open-cover
  criterion, and continuous pullback permanence).
- `part2`: Structural consequences for locally separated algebraic-space
  presentations (locally closed fibers, locally closed coincidence loci, and
  upgrade to separatedness when `C <= W`).
- `part3a`: Nontrivial separated presentation (`discretePres` on `Bool`).
- `part3b`: Locally separated but non-separated presentation (`twoOriginsPres`,
  3-point line-with-two-origins model).
- `part3c`: Non-locally-separated presentation (`sierpProdPres`, exact
  `Sierp x Sierp` product topology).
-/

namespace OMA.S_mo_513076

/-! ## Helper Lemmas for Part 1 -/

private theorem isOpen_congr (X : TopSpace) {U V : X.carrier → Prop}
    (hEq : ∀ x, U x ↔ V x) (hU : X.IsOpen U) : X.IsOpen V := by
  have hFun : U = V := funext (fun x => propext (hEq x))
  rw [← hFun]
  exact hU

private theorem part1 (X : TopSpace) (S : X.carrier → Prop) :
    (IsClosed X S → IsLocallyClosed X S) ∧
    (IsLocallyClosed X S ↔
      ∃ W : X.carrier → Prop,
        X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x)) ∧
    (∀ (ι : Type) (W : ι → X.carrier → Prop),
      (∀ i, X.IsOpen (W i)) →
      (∀ x, S x → ∃ i, W i x) →
      (∀ i, X.IsOpen (fun x => W i x ∧ ¬ S x)) →
      IsLocallyClosed X S) ∧
    (∀ (Y : TopSpace) (f : ContMap X Y) (T : Y.carrier → Prop),
      IsLocallyClosed Y T → IsLocallyClosed X (fun x => T (f.fn x))) := by
  have hClosedLC : IsClosed X S → IsLocallyClosed X S := by
    intro hC
    exact ⟨fun _ => True, S, X.isOpen_univ, hC, fun x => ⟨fun hs => ⟨trivial, hs⟩, fun h => h.2⟩⟩
  have hOpenNbhd : IsLocallyClosed X S ↔
      ∃ W : X.carrier → Prop,
        X.IsOpen W ∧ (∀ x, S x → W x) ∧ X.IsOpen (fun x => W x ∧ ¬ S x) := by
    constructor
    · rintro ⟨U, C, hU, hC, hEq⟩
      refine ⟨U, hU, fun x hx => (hEq x).mp hx |>.1, ?_⟩
      have hInter : X.IsOpen (fun x => U x ∧ ¬ C x) := X.isOpen_inter U (fun x => ¬ C x) hU hC
      refine isOpen_congr X ?_ hInter
      intro x
      constructor
      · rintro ⟨hu, hnc⟩
        exact ⟨hu, fun hs => hnc ((hEq x).mp hs).2⟩
      · rintro ⟨hu, hns⟩
        exact ⟨hu, fun hc => hns ((hEq x).mpr ⟨hu, hc⟩)⟩
    · rintro ⟨W, hW, hSW, hDiff⟩
      let C : X.carrier → Prop := fun x => ¬ (W x ∧ ¬ S x)
      have hC : IsClosed X C := by
        refine isOpen_congr X ?_ hDiff
        intro x
        exact ⟨fun h hNot => hNot h, fun hNN => Classical.byContradiction hNN⟩
      refine ⟨W, C, hW, hC, ?_⟩
      intro x
      constructor
      · intro hs
        exact ⟨hSW x hs, fun h => h.2 hs⟩
      · rintro ⟨hw, hnc⟩
        exact Classical.byContradiction (fun hns => hnc ⟨hw, hns⟩)
  have hCover : ∀ (ι : Type) (W : ι → X.carrier → Prop),
      (∀ i, X.IsOpen (W i)) →
      (∀ x, S x → ∃ i, W i x) →
      (∀ i, X.IsOpen (fun x => W i x ∧ ¬ S x)) →
      IsLocallyClosed X S := by
    intro ι W hOpen hCov hDiff
    let Wtot : X.carrier → Prop := fun x => ∃ U, (∃ i, U = W i) ∧ U x
    have hWtot : X.IsOpen Wtot := by
      apply X.isOpen_sUnion
      rintro U ⟨i, rfl⟩
      exact hOpen i
    let Dtot : X.carrier → Prop := fun x => ∃ U, (∃ i, U = (fun y => W i y ∧ ¬ S y)) ∧ U x
    have hDtot : X.IsOpen Dtot := by
      apply X.isOpen_sUnion
      rintro U ⟨i, rfl⟩
      exact hDiff i
    apply hOpenNbhd.mpr
    refine ⟨Wtot, hWtot, ?_, ?_⟩
    · intro x hs
      rcases hCov x hs with ⟨i, hi⟩
      exact ⟨W i, ⟨i, rfl⟩, hi⟩
    · refine isOpen_congr X ?_ hDtot
      intro x
      constructor
      · rintro ⟨U, ⟨i, rfl⟩, hi, hns⟩
        exact ⟨⟨W i, ⟨i, rfl⟩, hi⟩, hns⟩
      · rintro ⟨⟨U, ⟨i, rfl⟩, hi⟩, hns⟩
        exact ⟨fun y => W i y ∧ ¬ S y, ⟨i, rfl⟩, hi, hns⟩
  have hPull : ∀ (Y : TopSpace) (f : ContMap X Y) (T : Y.carrier → Prop),
      IsLocallyClosed Y T → IsLocallyClosed X (fun x => T (f.fn x)) := by
    rintro Y f T ⟨U, C, hU, hC, hEq⟩
    exact ⟨fun x => U (f.fn x), fun x => C (f.fn x),
      f.isOpen_preimage U hU, f.isOpen_preimage (fun y => ¬ C y) hC,
      fun x => hEq (f.fn x)⟩
  exact ⟨hClosedLC, hOpenNbhd, hCover, hPull⟩

/-! ## Part 2: Structural Consequences for Locally Separated Algebraic Spaces -/

private theorem part2 (P : AlgSpacePres) :
    (IsLocallySeparated P →
      ∀ x : P.U.carrier, IsLocallyClosed P.U (fun y => P.rel (P.carrier_eq.mpr (x, y)))) ∧
    (IsLocallySeparated P →
      ∀ (T : TopSpace) (fg : ContMap T P.UxU),
        IsLocallyClosed T (fun t => P.rel (fg.fn t))) ∧
    (∀ (W C : P.UxU.carrier → Prop),
      P.UxU.IsOpen W → IsClosed P.UxU C →
      (∀ p, P.rel p ↔ (W p ∧ C p)) →
      (∀ p, C p → W p) →
      IsSeparated P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hLS x
    let slice : ContMap P.U P.UxU := {
      fn := fun y => P.carrier_eq.mpr (x, y)
      isOpen_preimage := fun W hW => P.slice_open x W hW
    }
    exact (part1 P.U (fun _ => True)).2.2.2 P.UxU slice P.rel hLS
  · intro hLS T fg
    exact (part1 T (fun _ => True)).2.2.2 P.UxU fg P.rel hLS
  · intro W C _ hC hEq hCW
    refine isOpen_congr P.UxU ?_ hC
    intro p
    constructor
    · intro hnc hrel
      exact hnc ((hEq p).mp hrel).2
    · intro hnrel hc
      exact hnrel ((hEq p).mpr ⟨hCW p hc, hc⟩)

/-! ## Part 3: Strict 3-Tier Separation Hierarchy Witnesses -/

private def discreteSpace (α : Type) : TopSpace where
  carrier := α
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_empty := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

private def discretePres : AlgSpacePres where
  U := discreteSpace Bool
  UxU := discreteSpace (Bool × Bool)
  carrier_eq := rfl
  rel p := p.1 = p.2
  rel_refl _ := rfl
  rel_symm _ _ h := h.symm
  rel_trans _ _ _ h1 h2 := h1.trans h2
  slice_open _ _ _ := trivial

private theorem part3a :
    ∃ P : AlgSpacePres,
      IsSeparated P ∧ IsLocallySeparated P ∧
      ∃ x y : P.U.carrier, x ≠ y ∧ ¬ P.rel (P.carrier_eq.mpr (x, y)) := by
  have hSep : IsSeparated discretePres := trivial
  have hLS : IsLocallySeparated discretePres :=
    (part1 discretePres.UxU discretePres.rel).1 hSep
  exact ⟨discretePres, hSep, hLS, false, true, (by intro h; cases h), (by intro h; cases h)⟩

private def f3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def f3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def f3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def twoOriginsUxU : TopSpace where
  carrier := Fin 3 × Fin 3
  IsOpen W := (W (f3_1, f3_2) → W (f3_0, f3_0)) ∧ (W (f3_2, f3_1) → W (f3_0, f3_0))
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial⟩
  isOpen_empty := ⟨fun h => False.elim h, fun h => False.elim h⟩
  isOpen_inter _ _ hU hV :=
    ⟨fun h => ⟨hU.1 h.1, hV.1 h.2⟩, fun h => ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion _ hF :=
    ⟨fun ⟨U, hFU, hU⟩ => ⟨U, hFU, (hF U hFU).1 hU⟩,
     fun ⟨U, hFU, hU⟩ => ⟨U, hFU, (hF U hFU).2 hU⟩⟩

private def twoOriginsPres : AlgSpacePres where
  U := discreteSpace (Fin 3)
  UxU := twoOriginsUxU
  carrier_eq := rfl
  rel p := p.1 = p.2
  rel_refl _ := rfl
  rel_symm _ _ h := h.symm
  rel_trans _ _ _ h1 h2 := h1.trans h2
  slice_open _ _ _ := trivial

private theorem part3b :
    ∃ P : AlgSpacePres,
      IsLocallySeparated P ∧ ¬ IsSeparated P := by
  refine ⟨twoOriginsPres, ?_, ?_⟩
  · apply (part1 twoOriginsPres.UxU twoOriginsPres.rel).2.1.mpr
    let W : Fin 3 × Fin 3 → Prop := fun p => p ≠ (f3_1, f3_2) ∧ p ≠ (f3_2, f3_1)
    refine ⟨W, ⟨fun h => False.elim (h.1 rfl), fun h => False.elim (h.2 rfl)⟩, ?_, ?_⟩
    · intro p hp
      constructor
      · intro hEq
        subst hEq
        cases (congrArg Fin.val hp)
      · intro hEq
        subst hEq
        cases (congrArg Fin.val hp)
    · exact ⟨fun h => False.elim (h.1.1 rfl), fun h => False.elim (h.1.2 rfl)⟩
  · intro hSep
    have h12 : f3_1 ≠ f3_2 := by
      intro h
      cases (congrArg Fin.val h)
    have h00 : f3_0 ≠ f3_0 := hSep.1 h12
    exact h00 rfl

private def sierpSpace : TopSpace where
  carrier := Bool
  IsOpen S := S true → S false
  isOpen_univ _ := trivial
  isOpen_empty h := False.elim h
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hF := fun ⟨U, hFU, hU⟩ => ⟨U, hFU, hF U hFU hU⟩

private def sierpProdSpace : TopSpace where
  carrier := Bool × Bool
  IsOpen W :=
    (W (true, false) → W (false, false)) ∧
    (W (false, true) → W (false, false)) ∧
    (W (true, true) → W (true, false) ∧ W (false, true) ∧ W (false, false))
  isOpen_univ := ⟨fun _ => trivial, fun _ => trivial, fun _ => ⟨trivial, trivial, trivial⟩⟩
  isOpen_empty := ⟨fun h => False.elim h, fun h => False.elim h, fun h => False.elim h⟩
  isOpen_inter _ _ hU hV :=
    ⟨fun h => ⟨hU.1 h.1, hV.1 h.2⟩,
     fun h => ⟨hU.2.1 h.1, hV.2.1 h.2⟩,
     fun h => ⟨⟨(hU.2.2 h.1).1, (hV.2.2 h.2).1⟩,
               ⟨(hU.2.2 h.1).2.1, (hV.2.2 h.2).2.1⟩,
               ⟨(hU.2.2 h.1).2.2, (hV.2.2 h.2).2.2⟩⟩⟩
  isOpen_sUnion _ hF :=
    ⟨fun ⟨U, hFU, hU⟩ => ⟨U, hFU, (hF U hFU).1 hU⟩,
     fun ⟨U, hFU, hU⟩ => ⟨U, hFU, (hF U hFU).2.1 hU⟩,
     fun ⟨U, hFU, hU⟩ =>
       ⟨⟨U, hFU, ((hF U hFU).2.2 hU).1⟩,
        ⟨U, hFU, ((hF U hFU).2.2 hU).2.1⟩,
        ⟨U, hFU, ((hF U hFU).2.2 hU).2.2⟩⟩⟩

private def sierpProdPres : AlgSpacePres where
  U := sierpSpace
  UxU := sierpProdSpace
  carrier_eq := rfl
  rel p := p.1 = p.2
  rel_refl _ := rfl
  rel_symm _ _ h := h.symm
  rel_trans _ _ _ h1 h2 := h1.trans h2
  slice_open x W hW := by
    cases x with
    | false => exact hW.2.1
    | true => exact fun h => (hW.2.2 h).1

private theorem part3c :
    ∃ P : AlgSpacePres, ¬ IsLocallySeparated P := by
  refine ⟨sierpProdPres, ?_⟩
  rintro ⟨W, C, hW, hC, hEq⟩
  have hTT : W (true, true) := ((hEq (true, true)).mp rfl).1
  have hTF_W : W (true, false) := (hW.2.2 hTT).1
  have hTF_notC : ¬ C (true, false) := by
    intro hTF_C
    have hRel : true = false := (hEq (true, false)).mpr ⟨hTF_W, hTF_C⟩
    cases hRel
  have hFF_notC : ¬ C (false, false) := hC.1 hTF_notC
  have hFF_C : C (false, false) := ((hEq (false, false)).mp rfl).2
  exact hFF_notC hFF_C

end OMA.S_mo_513076

theorem OMA.solution : type_of% @OMA.S_mo_513076.main :=
  ⟨fun X S => OMA.S_mo_513076.part1 X S,
   fun P => OMA.S_mo_513076.part2 P,
   OMA.S_mo_513076.part3a,
   OMA.S_mo_513076.part3b,
   OMA.S_mo_513076.part3c⟩
