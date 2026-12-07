import OMAStatements.S_mo_71893

/-!
# Counterexample to MO 71893 (cohomological dimension under coarser vs. finer topologies)

We refute `OMA.S_mo_71893.main` using a 13-object finite meet-semilattice poset `Obj`
with two subcanonical Grothendieck topologies `J₁ ≤ J₂` and an explicit `J₂`-sheaf `F`
of abelian groups whose cohomology vanishes above degree `1` on `(Obj, J₂)` while
`H²(Top, F)` is nonzero on `(Obj, J₁)`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_71893

/-- A 13-object meet-subsemilattice of subsets of `Fin 6`. -/
inductive Obj : Type
  | Bot | W1 | W2 | W12 | V1 | V2 | E | D | C | F1 | F2 | G | Top
  deriving DecidableEq

/-- Bitmask representation of each object as a subset of `Fin 6`. -/
def toBits : Obj → Fin 6 → Bool
  | .Bot, _ => false
  | .W1, i => i == 0
  | .W2, i => i == 1
  | .W12, i => i == 0 || i == 1
  | .V1, i => i == 0 || i == 1 || i == 2
  | .V2, i => i == 0 || i == 1 || i == 3
  | .E, i => i == 0 || i == 1 || i == 2 || i == 3
  | .D, i => i == 4
  | .C, i => i == 5
  | .F1, i => i == 0 || i == 1 || i == 2 || i == 3 || i == 4
  | .F2, i => i == 0 || i == 1 || i == 2 || i == 3 || i == 5
  | .G, i => i == 4 || i == 5
  | .Top, _ => true

/-- Equivalence between `Obj` and `Fin 13` for finite decidability. -/
def objEquivFin13 : Obj ≃ Fin 13 where
  toFun
    | .Bot => 0 | .W1 => 1 | .W2 => 2 | .W12 => 3 | .V1 => 4 | .V2 => 5 | .E => 6
    | .D => 7 | .C => 8 | .F1 => 9 | .F2 => 10 | .G => 11 | .Top => 12
  invFun
    | 0 => .Bot | 1 => .W1 | 2 => .W2 | 3 => .W12 | 4 => .V1 | 5 => .V2 | 6 => .E
    | 7 => .D | 8 => .C | 9 => .F1 | 10 => .F2 | 11 => .G | 12 => .Top
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Obj := Fintype.ofEquiv (Fin 13) objEquivFin13.symm

/-- Decode a 6-bit indicator back into `Obj` for meets of objects in `Obj`. -/
def fromBits (b : Bool × Bool × Bool × Bool × Bool × Bool) : Obj :=
  match b with
  | (false, false, false, false, false, false) => .Bot
  | (true,  false, false, false, false, false) => .W1
  | (false, true,  false, false, false, false) => .W2
  | (true,  true,  false, false, false, false) => .W12
  | (true,  true,  true,  false, false, false) => .V1
  | (true,  true,  false, true,  false, false) => .V2
  | (true,  true,  true,  true,  false, false) => .E
  | (false, false, false, false, true,  false) => .D
  | (false, false, false, false, false, true)  => .C
  | (true,  true,  true,  true,  true,  false) => .F1
  | (true,  true,  true,  true,  false, true)  => .F2
  | (false, false, false, false, true,  true)  => .G
  | (true,  true,  true,  true,  true,  true)  => .Top
  | _ => .Bot

/-- Meet operation on `Obj`. -/
def infObj (a b : Obj) : Obj :=
  fromBits
    ( toBits a 0 && toBits b 0,
      toBits a 1 && toBits b 1,
      toBits a 2 && toBits b 2,
      toBits a 3 && toBits b 3,
      toBits a 4 && toBits b 4,
      toBits a 5 && toBits b 5 )

lemma toBits_infObj (a b : Obj) (i : Fin 6) :
    toBits (infObj a b) i = (toBits a i && toBits b i) := by
  revert a b i
  decide

instance : PartialOrder Obj where
  le a b := ∀ i : Fin 6, toBits a i = true → toBits b i = true
  le_refl _ _ h := h
  le_trans _ _ _ hab hbc i ha := hbc i (hab i ha)
  le_antisymm := by decide

instance decidableLEObj : DecidableRel ((· ≤ ·) : Obj → Obj → Prop) :=
  fun _ _ => Fintype.decidableForallFintype

instance : OrderTop Obj where
  top := .Top
  le_top _ _ _ := rfl

instance : SemilatticeInf Obj where
  inf := infObj
  inf_le_left a b i hi := by
    rw [toBits_infObj, Bool.and_eq_true] at hi
    exact hi.1
  inf_le_right a b i hi := by
    rw [toBits_infObj, Bool.and_eq_true] at hi
    exact hi.2
  le_inf a b c hab hac i ha := by
    rw [toBits_infObj, Bool.and_eq_true]
    exact ⟨hab i ha, hac i ha⟩

lemma le_bot_iff {X : Obj} : X ≤ .Bot ↔ X = .Bot := by
  revert X
  decide

/-! ## Poset category and Mayer-Vietoris squares -/

instance instMonoHomObj {X Y : Obj} (f : X ⟶ Y) : Mono f where
  right_cancellation _ _ _ := Subsingleton.elim _ _

/-- Build an `IsPullback` square in `Obj` from an infimum relation `X₂ ⊓ X₃ = X₁`. -/
def posetSquare {X₁ X₂ X₃ X₄ : Obj}
    (h₁₂ : X₁ ≤ X₂) (h₁₃ : X₁ ≤ X₃) (h₂₄ : X₂ ≤ X₄) (h₃₄ : X₃ ≤ X₄) : Square Obj where
  X₁ := X₁
  X₂ := X₂
  X₃ := X₃
  X₄ := X₄
  f₁₂ := homOfLE h₁₂
  f₁₃ := homOfLE h₁₃
  f₂₄ := homOfLE h₂₄
  f₃₄ := homOfLE h₃₄
  fac := Subsingleton.elim _ _

lemma posetSquare_isPullback {X₁ X₂ X₃ X₄ : Obj}
    (h₁₂ : X₁ ≤ X₂) (h₁₃ : X₁ ≤ X₃) (h₂₄ : X₂ ≤ X₄) (h₃₄ : X₃ ≤ X₄)
    (hinf : X₂ ⊓ X₃ = X₁) :
    (posetSquare h₁₂ h₁₃ h₂₄ h₃₄).IsPullback := by
  subst hinf
  refine ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_⟩⟩
  · exact homOfLE (le_inf s.fst.le s.snd.le)
  · intro _; exact Subsingleton.elim _ _
  · intro _; exact Subsingleton.elim _ _
  · intro _ _ _ _; exact Subsingleton.elim _ _

/-! ## Sieves and the two subcanonical topologies `J₁ ≤ J₂` -/

/-- Convenience predicate: a sieve on `X` contains the unique morphism from `Y`. -/
def hasObj {X : Obj} (S : Sieve X) (Y : Obj) : Prop :=
  ∃ f : Y ⟶ X, S.arrows f

lemma hasObj_mono {X Z Y : Obj} {S : Sieve X} (hZY : Z ≤ Y) (h : hasObj S Y) :
    hasObj S Z := by
  rcases h with ⟨f, hf⟩
  exact ⟨homOfLE hZY ≫ f, S.downward_closed hf _⟩

lemma hasObj_pullback {X Y Z : Obj} {S : Sieve X} (f : Y ⟶ X) (hZ : Z ≤ Y)
    (h : hasObj S Z) : hasObj (S.pullback f) Z := by
  rcases h with ⟨g, hg⟩
  refine ⟨homOfLE hZ, ?_⟩
  have hEq : homOfLE hZ ≫ f = g := Subsingleton.elim _ _
  change S.arrows (homOfLE hZ ≫ f)
  simpa [hEq] using hg

lemma hasObj_of_pullback_id {X Y : Obj} {S : Sieve X} (f : Y ⟶ X)
    (h : hasObj (S.pullback f) Y) : hasObj S Y := by
  rcases h with ⟨g, hg⟩
  exact ⟨g ≫ f, hg⟩

lemma hasObj_top {X Y : Obj} (h : Y ≤ X) : hasObj (⊤ : Sieve X) Y :=
  ⟨homOfLE h, trivial⟩

/-- Covering generators for the coarser topology `J₁`. -/
def isGen1 (X Y : Obj) : Bool :=
  match X with
  | .Bot => false
  | .W12 => Y == .W1 || Y == .W2
  | .E   => Y == .V1 || Y == .V2
  | .G   => Y == .D  || Y == .C
  | .Top => Y == .F1 || Y == .F2
  | _    => Y == X

/-- Covering generators for the finer topology `J₂`. -/
def isGen2 (X Y : Obj) : Bool :=
  match X with
  | .Bot => false
  | .W12 => Y == .W1 || Y == .W2
  | .E   => Y == .V1 || Y == .V2
  | .G   => Y == .D  || Y == .C
  | .F2  => Y == .V1 || Y == .V2 || Y == .C
  | .Top => Y == .F1 || Y == .C
  | _    => Y == X

lemma isGen1_le {X Y : Obj} (h : isGen1 X Y = true) : Y ≤ X := by
  revert X Y h; decide

lemma isGen2_le {X Y : Obj} (h : isGen2 X Y = true) : Y ≤ X := by
  revert X Y h; decide

lemma isGen1_pullback :
    ∀ X Y Z : Obj, Y ≤ X → isGen1 Y Z = true → ∃ W, isGen1 X W = true ∧ Z ≤ W := by
  decide

lemma isGen2_pullback :
    ∀ X Y Z : Obj, Y ≤ X → isGen2 Y Z = true → ∃ W, isGen2 X W = true ∧ Z ≤ W := by
  decide

lemma isGen1_idem : ∀ X Z : Obj, isGen1 X Z = true → isGen1 Z Z = true := by
  decide

lemma isGen2_idem : ∀ X Z : Obj, isGen2 X Z = true → isGen2 Z Z = true := by
  decide

lemma isGen2_refines_isGen1 :
    ∀ X Y : Obj, isGen2 X Y = true → ∃ W, isGen1 X W = true ∧ Y ≤ W := by
  decide

/-- The coarser Grothendieck topology `J₁` on `Obj`. -/
def J₁ : GrothendieckTopology Obj where
  sieves X S := ∀ Y : Obj, isGen1 X Y = true → hasObj S Y
  top_mem' _ Y hY := hasObj_top (isGen1_le hY)
  pullback_stable' X Y S f hS Z hZ := by
    rcases isGen1_pullback X Y Z f.le hZ with ⟨W, hW, hZW⟩
    exact hasObj_pullback f (isGen1_le hZ) (hasObj_mono hZW (hS W hW))
  transitive' X S hS R hR Z hZ := by
    obtain ⟨f, hf⟩ := hS Z hZ
    exact hasObj_of_pullback_id f (hR hf Z (isGen1_idem X Z hZ))

/-- The finer Grothendieck topology `J₂` on `Obj`. -/
def J₂ : GrothendieckTopology Obj where
  sieves X S := ∀ Y : Obj, isGen2 X Y = true → hasObj S Y
  top_mem' _ Y hY := hasObj_top (isGen2_le hY)
  pullback_stable' X Y S f hS Z hZ := by
    rcases isGen2_pullback X Y Z f.le hZ with ⟨W, hW, hZW⟩
    exact hasObj_pullback f (isGen2_le hZ) (hasObj_mono hZW (hS W hW))
  transitive' X S hS R hR Z hZ := by
    obtain ⟨f, hf⟩ := hS Z hZ
    exact hasObj_of_pullback_id f (hR hf Z (isGen2_idem X Z hZ))

lemma J₁_le_J₂ : J₁ ≤ J₂ := by
  intro X S hS Y hY
  rcases isGen2_refines_isGen1 X Y hY with ⟨W, hW, hYW⟩
  exact hasObj_mono hYW (hS W hW)

lemma toBits_covered_by_gen2 :
    ∀ X : Obj, ∀ i : Fin 6, toBits X i = true →
      ∃ Y : Obj, isGen2 X Y = true ∧ toBits Y i = true := by
  decide

/-- Both `J₂` and the coarser `J₁` are subcanonical. -/
instance instSubcanonicalJ₂ : J₂.Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro Z X S hS x _
  have hXZ : X ≤ Z := by
    intro i hi
    rcases toBits_covered_by_gen2 X i hi with ⟨Y, hY, hYi⟩
    obtain ⟨f, hf⟩ := hS Y hY
    exact (x f hf).le i hYi
  refine ⟨homOfLE hXZ, fun {Y} f hf => ?_, fun t _ => ?_⟩
  · have hEq : f ≫ homOfLE hXZ = x f hf := @Subsingleton.elim (Y ⟶ Z) _ _ _
    simpa [yoneda] using hEq
  · exact @Subsingleton.elim (X ⟶ Z) _ _ _

instance instSubcanonicalJ₁ : J₁.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_le J₁_le_J₂

/-! ## Explicit `J₂`-sheaf `F` of abelian groups -/

/-- Seven structural classes of `Obj` determining values and restriction maps of `F`. -/
def cls7 : Obj → Fin 7
  | .Bot => 0
  | .W1  => 1
  | .W2  => 2
  | .V1 | .V2 | .E | .D | .F1 => 3
  | .C   => 4
  | .W12 => 5
  | .G | .F2 | .Top => 6

/-- Abelian group attached to each structural class. -/
abbrev val7 : Fin 7 → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of PUnit
  | 1 | 2 | 3 | 4 => AddCommGrpCat.of ℤ
  | 5 | 6 => AddCommGrpCat.of (ℤ × ℤ)

/-- Restriction morphism along `cls7 Y ← cls7 X` when `Y ≤ X`. -/
def res7 : ∀ k₁ k₂ : Fin 7, val7 k₁ ⟶ val7 k₂
  | 0, 0 => 𝟙 _
  | _, 0 => 0
  | 1, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 𝟙 _
  | 3, 5 => AddCommGrpCat.ofHom ⟨⟨fun z => (z, z), rfl⟩, fun _ _ => rfl⟩
  | 5, 1 => AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)
  | 5, 2 => AddCommGrpCat.ofHom (AddMonoidHom.snd ℤ ℤ)
  | 6, 1 | 6, 2 | 6, 3 => AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)
  | 6, 4 => AddCommGrpCat.ofHom (AddMonoidHom.snd ℤ ℤ)
  | 6, 5 => AddCommGrpCat.ofHom ⟨⟨fun p => (p.1, p.1), rfl⟩, fun _ _ => rfl⟩
  | _, _ => 0

def validEdge7 (k₂ k₁ : Fin 7) : Bool :=
  (List.finRange 13).any fun a =>
    (List.finRange 13).any fun b =>
      let xa := objEquivFin13.symm a
      let xb := objEquivFin13.symm b
      decide (xb ≤ xa) && (cls7 xa == k₁) && (cls7 xb == k₂)

lemma validEdge7_of_le {X Y : Obj} (h : Y ≤ X) : validEdge7 (cls7 Y) (cls7 X) = true := by
  have hall : ∀ a b : Obj, b ≤ a → validEdge7 (cls7 b) (cls7 a) = true := by decide
  exact hall X Y h

lemma res7_id (k : Fin 7) : res7 k k = 𝟙 (val7 k) := by
  fin_cases k <;> simp [res7]

lemma res7_comp {k₁ k₂ k₃ : Fin 7} (h₂₃ : validEdge7 k₃ k₂ = true)
    (h₁₂ : validEdge7 k₂ k₁ = true) :
    res7 k₁ k₂ ≫ res7 k₂ k₃ = res7 k₁ k₃ := by
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃
  all_goals
    first
    | exact absurd h₁₂ (by decide)
    | exact absurd h₂₃ (by decide)
    | (ext <;> simp [res7])

/-- Explicit presheaf `F₀ : Objᵒᵖ ⥤ AddCommGrpCat.{0}`. -/
def F₀ : Objᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := val7 (cls7 X.unop)
  map {X Y} _ := res7 (cls7 X.unop) (cls7 Y.unop)
  map_id X := res7_id (cls7 X.unop)
  map_comp f g := (res7_comp (validEdge7_of_le g.unop.le) (validEdge7_of_le f.unop.le)).symm

/-- `F₀` viewed as a presheaf of types satisfies the `J₂`-sheaf condition. -/
lemma F₀_isSheaf_types (U : Obj) (S : Sieve U) (hS : S ∈ J₂ U) :
    S.arrows.IsSheafFor (F₀ ⋙ forget AddCommGrpCat.{0}) := by
  intro x hx
  have compat {A B : Obj} (f : A ⟶ U) (hf : S.arrows f) (g : B ⟶ A) :
      F₀.map g.op (x f hf) = x (g ≫ f) (S.downward_closed hf g) := by
    have := hx g (𝟙 B) hf (S.downward_closed hf g) (by simp)
    simpa using this
  have x_eq {Y : Obj} {f₁ f₂ : Y ⟶ U} (hf₁ : S.arrows f₁) (hf₂ : S.arrows f₂) :
      x f₁ hf₁ = x f₂ hf₂ := by
    cases Subsingleton.elim f₁ f₂
    rfl
  have map_apply_eq {Y : Obj} (f₁ f₂ : Y ⟶ U) (v : (F₀ ⋙ forget AddCommGrpCat.{0}).obj (op U)) :
      (F₀ ⋙ forget AddCommGrpCat.{0}).map f₁.op v =
        (F₀ ⋙ forget AddCommGrpCat.{0}).map f₂.op v := by
    cases Subsingleton.elim f₁ f₂
    rfl
  have pull {A B : Obj} (f₀ : A ⟶ U) (hf₀ : S.arrows f₀) (g : B ⟶ A)
      {f : B ⟶ U} (hf : S.arrows f) :
      F₀.map g.op (x f₀ hf₀) = x f hf :=
    (compat f₀ hf₀ g).trans (x_eq _ hf)
  cases U
  · refine ⟨PUnit.unit, fun {Y} f _ => ?_, fun _ _ => rfl⟩
    cases Y
    · rfl
    all_goals exact absurd f.le (by decide)
  · obtain ⟨f0, hf0⟩ := hS .W1 rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f0, hf0⟩ := hS .W2 rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f1, hf1⟩ := hS .W1 (by decide)
    obtain ⟨f2, hf2⟩ := hS .W2 (by decide)
    refine ⟨(x f1 hf1, x f2 hf2), fun {Y} f hf => ?_, fun g hg => ?_⟩
    · cases Y
      · rfl
      · exact x_eq hf1 hf
      · exact x_eq hf2 hf
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.W1 ≤ Obj.W12))).trans (x_eq _ hf1)
        have hc2 : (x f hf).2 = x f2 hf2 :=
          (compat f hf (homOfLE (by decide : Obj.W2 ≤ Obj.W12))).trans (x_eq _ hf2)
        exact Prod.ext hc1.symm hc2.symm
      all_goals exact absurd f.le (by decide)
    · have h1 : g.1 = x f1 hf1 := hg f1 hf1
      have h2 : g.2 = x f2 hf2 := hg f2 hf2
      exact Prod.ext h1 h2
  · obtain ⟨f0, hf0⟩ := hS .V1 rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f0, hf0⟩ := hS .V2 rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f1, hf1⟩ := hS .V1 (by decide)
    obtain ⟨f2, hf2⟩ := hS .V2 (by decide)
    have hEq12 : x f1 hf1 = x f2 hf2 := by
      have c1 : ((x f1 hf1, x f1 hf1) : ℤ × ℤ) =
          x (homOfLE (by decide : Obj.W12 ≤ Obj.V1) ≫ f1) (S.downward_closed hf1 _) :=
        compat f1 hf1 (homOfLE (by decide : Obj.W12 ≤ Obj.V1))
      have c2 : ((x f2 hf2, x f2 hf2) : ℤ × ℤ) =
          x (homOfLE (by decide : Obj.W12 ≤ Obj.V2) ≫ f2) (S.downward_closed hf2 _) :=
        compat f2 hf2 (homOfLE (by decide : Obj.W12 ≤ Obj.V2))
      exact congrArg Prod.fst (c1.trans ((x_eq _ _).trans c2.symm))
    let g0 : ℤ := @x Obj.V1 f1 hf1
    refine ⟨g0, fun {Y} f hf => ?_, fun g hg => ?_⟩
    · change (F₀ ⋙ forget AddCommGrpCat.{0}).map f.op (@x Obj.V1 f1 hf1) = x f hf
      cases Y
      · rfl
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W1 ≤ Obj.V1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W2 ≤ Obj.V1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W12 ≤ Obj.V1)) hf
      · exact x_eq hf1 hf
      · exact hEq12.trans (x_eq hf2 hf)
      · exact (x_eq hf1 _).trans (compat f hf (homOfLE (by decide : Obj.V1 ≤ Obj.E))).symm
      all_goals exact absurd f.le (by decide)
    · have h1 : g = @x Obj.V1 f1 hf1 := hg f1 hf1
      exact h1
  · obtain ⟨f0, hf0⟩ := hS .D rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f0, hf0⟩ := hS .C rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f0, hf0⟩ := hS .F1 rfl
    refine ⟨x f0 hf0, fun {Y} f hf => pull f0 hf0 f hf, fun g hg => ?_⟩
    have h0 := hg f0 hf0
    rw [map_apply_eq f0 (𝟙 _)] at h0
    simpa using h0
  · obtain ⟨f1, hf1⟩ := hS .V1 (by decide)
    obtain ⟨f2, hf2⟩ := hS .V2 (by decide)
    obtain ⟨f3, hf3⟩ := hS .C (by decide)
    have hEq12 : x f1 hf1 = x f2 hf2 := by
      have c1 : ((x f1 hf1, x f1 hf1) : ℤ × ℤ) =
          x (homOfLE (by decide : Obj.W12 ≤ Obj.V1) ≫ f1) (S.downward_closed hf1 _) :=
        compat f1 hf1 (homOfLE (by decide : Obj.W12 ≤ Obj.V1))
      have c2 : ((x f2 hf2, x f2 hf2) : ℤ × ℤ) =
          x (homOfLE (by decide : Obj.W12 ≤ Obj.V2) ≫ f2) (S.downward_closed hf2 _) :=
        compat f2 hf2 (homOfLE (by decide : Obj.W12 ≤ Obj.V2))
      exact congrArg Prod.fst (c1.trans ((x_eq _ _).trans c2.symm))
    refine ⟨(x f1 hf1, x f3 hf3), fun {Y} f hf => ?_, fun g hg => ?_⟩
    · cases Y
      · rfl
      all_goals try exact absurd f.le (by decide)
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W1 ≤ Obj.V1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W2 ≤ Obj.V1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W12 ≤ Obj.V1)) hf
      · exact x_eq hf1 hf
      · exact hEq12.trans (x_eq hf2 hf)
      · exact (x_eq hf1 _).trans (compat f hf (homOfLE (by decide : Obj.V1 ≤ Obj.E))).symm
      · exact x_eq hf3 hf
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.V1 ≤ Obj.F2))).trans (x_eq _ hf1)
        have hc2 : (x f hf).2 = x f3 hf3 :=
          (compat f hf (homOfLE (by decide : Obj.C ≤ Obj.F2))).trans (x_eq _ hf3)
        exact Prod.ext hc1.symm hc2.symm
    · have h1 : g.1 = x f1 hf1 := hg f1 hf1
      have h3 : g.2 = x f3 hf3 := hg f3 hf3
      exact Prod.ext h1 h3
  · obtain ⟨f1, hf1⟩ := hS .D (by decide)
    obtain ⟨f2, hf2⟩ := hS .C (by decide)
    refine ⟨(x f1 hf1, x f2 hf2), fun {Y} f hf => ?_, fun g hg => ?_⟩
    · cases Y
      · rfl
      all_goals try exact absurd f.le (by decide)
      · exact x_eq hf1 hf
      · exact x_eq hf2 hf
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.D ≤ Obj.G))).trans (x_eq _ hf1)
        have hc2 : (x f hf).2 = x f2 hf2 :=
          (compat f hf (homOfLE (by decide : Obj.C ≤ Obj.G))).trans (x_eq _ hf2)
        exact Prod.ext hc1.symm hc2.symm
    · have h1 : g.1 = x f1 hf1 := hg f1 hf1
      have h2 : g.2 = x f2 hf2 := hg f2 hf2
      exact Prod.ext h1 h2
  · obtain ⟨f1, hf1⟩ := hS .F1 (by decide)
    obtain ⟨f2, hf2⟩ := hS .C (by decide)
    refine ⟨(x f1 hf1, x f2 hf2), fun {Y} f hf => ?_, fun g hg => ?_⟩
    · cases Y
      · rfl
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W1 ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W2 ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.W12 ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.V1 ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.V2 ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.E ≤ Obj.F1)) hf
      · exact pull f1 hf1 (homOfLE (by decide : Obj.D ≤ Obj.F1)) hf
      · exact x_eq hf2 hf
      · exact x_eq hf1 hf
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.E ≤ Obj.F2))).trans
            (pull f1 hf1 (homOfLE (by decide : Obj.E ≤ Obj.F1))
              (S.downward_closed hf (homOfLE (by decide : Obj.E ≤ Obj.F2)))).symm
        have hc2 : (x f hf).2 = x f2 hf2 :=
          (compat f hf (homOfLE (by decide : Obj.C ≤ Obj.F2))).trans (x_eq _ hf2)
        exact Prod.ext hc1.symm hc2.symm
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.D ≤ Obj.G))).trans
            (pull f1 hf1 (homOfLE (by decide : Obj.D ≤ Obj.F1))
              (S.downward_closed hf (homOfLE (by decide : Obj.D ≤ Obj.G)))).symm
        have hc2 : (x f hf).2 = x f2 hf2 :=
          (compat f hf (homOfLE (by decide : Obj.C ≤ Obj.G))).trans (x_eq _ hf2)
        exact Prod.ext hc1.symm hc2.symm
      · have hc1 : (x f hf).1 = x f1 hf1 :=
          (compat f hf (homOfLE (by decide : Obj.F1 ≤ Obj.Top))).trans (x_eq _ hf1)
        have hc2 : (x f hf).2 = x f2 hf2 :=
          (compat f hf (homOfLE (by decide : Obj.C ≤ Obj.Top))).trans (x_eq _ hf2)
        exact Prod.ext hc1.symm hc2.symm
    · have h1 : g.1 = x f1 hf1 := hg f1 hf1
      have h2 : g.2 = x f2 hf2 := hg f2 hf2
      exact Prod.ext h1 h2

/-- `F₀` satisfies the `J₂`-sheaf condition in `AddCommGrpCat.{0}`. -/
lemma F₀_isSheaf : Presheaf.IsSheaf J₂ F₀ := by
  intro E U S hS z hz
  have hT := F₀_isSheaf_types U S hS
  let zHom {Y : Obj} (f : Y ⟶ U) (hf : S.arrows f) : E ⟶ F₀.obj (op Y) := z f hf
  let xFam (e : E) : Presieve.FamilyOfElements (F₀ ⋙ forget AddCommGrpCat.{0}) S.arrows :=
    fun _ f hf => (zHom f hf) e
  have hzpt (e : E) : (xFam e).Compatible := by
    intro Y₁ Y₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
    exact ConcreteCategory.congr_hom (hz g₁ g₂ hf₁ hf₂ h) e
  let gFun (e : E) : F₀.obj (op U) := hT.amalgamate (xFam e) (hzpt e)
  have hgGlue (e : E) {Y : Obj} (f : Y ⟶ U) (hf : S.arrows f) :
      (F₀ ⋙ forget AddCommGrpCat.{0}).map f.op (gFun e) = (zHom f hf) e :=
    hT.valid_glue (hzpt e) f hf
  have hgZero : gFun 0 = 0 := by
    apply hT.isSeparatedFor.ext
    intro Y f hf
    rw [hgGlue 0 f hf, map_zero]
    change (0 : F₀.obj (op Y)) = F₀.map f.op 0
    rw [map_zero]
  have hgAdd (e₁ e₂ : E) : gFun (e₁ + e₂) = gFun e₁ + gFun e₂ := by
    apply hT.isSeparatedFor.ext
    intro Y f hf
    rw [hgGlue (e₁ + e₂) f hf, map_add]
    change (zHom f hf) e₁ + (zHom f hf) e₂ = F₀.map f.op (gFun e₁ + gFun e₂)
    rw [map_add, ← hgGlue e₁ f hf, ← hgGlue e₂ f hf]
    rfl
  let g : E ⟶ F₀.obj (op U) := AddCommGrpCat.ofHom ⟨⟨gFun, hgZero⟩, hgAdd⟩
  refine ⟨g, fun {Y} f hf => ?_, fun g' hg' => ?_⟩
  · apply ConcreteCategory.hom_ext
    intro e
    exact hgGlue e f hf
  · apply ConcreteCategory.hom_ext
    intro e
    apply hT.isSeparatedFor.ext
    intro Y f hf
    let g'Hom : E ⟶ F₀.obj (op U) := g'
    change (F₀ ⋙ forget AddCommGrpCat.{0}).map f.op (g'Hom e) =
      (F₀ ⋙ forget AddCommGrpCat.{0}).map f.op (gFun e)
    rw [hgGlue e f hf]
    exact ConcreteCategory.congr_hom (hg' f hf) e

/-- `F` as a `J₂`-sheaf of abelian groups. -/
def Fsheaf : Sheaf J₂ AddCommGrpCat.{0} :=
  ⟨F₀, F₀_isSheaf⟩

/-! ## Cohomology helpers: Yoneda free sheaves, projectivity, and `H⁰` -/

/-- Natural additive equivalence `((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ P) ≃+ P.obj (op U)`. -/
def freeYonedaPresheafEquiv {U : Obj} (P : Objᵒᵖ ⥤ AddCommGrpCat.{0}) :
    ((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ P) ≃+ P.obj (op U) where
  toFun α := α.app (op U) (FreeAbelianGroup.of (𝟙 U))
  invFun x :=
    { app V := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun φ : V.unop ⟶ U => P.map φ.op x))
      naturality {V W} g := by
        apply AddCommGrpCat.hom_ext
        apply FreeAbelianGroup.lift_ext
        intro φ
        change (AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun ψ : W.unop ⟶ U => P.map ψ.op x))
          (FreeAbelianGroup.map (fun ψ : V.unop ⟶ U => g.unop ≫ ψ) (FreeAbelianGroup.of φ)) =
          P.map g ((AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun ψ : V.unop ⟶ U =>
            P.map ψ.op x)) (FreeAbelianGroup.of φ))
        rw [FreeAbelianGroup.map_of_apply, ConcreteCategory.hom_ofHom,
          ConcreteCategory.hom_ofHom, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of]
        change P.map (g.unop ≫ φ).op x = P.map g (P.map φ.op x)
        rw [op_comp, Functor.map_comp]
        rfl }
  left_inv α := by
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro φ
    change (AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun ψ : V.unop ⟶ U =>
      P.map ψ.op (α.app (op U) (FreeAbelianGroup.of (𝟙 U))))) (FreeAbelianGroup.of φ) =
      α.app V (FreeAbelianGroup.of φ)
    rw [ConcreteCategory.hom_ofHom, FreeAbelianGroup.lift_apply_of]
    have nat := ConcreteCategory.congr_hom (α.naturality φ.op) (FreeAbelianGroup.of (𝟙 U))
    change α.app V (FreeAbelianGroup.map (fun ψ => φ ≫ ψ) (FreeAbelianGroup.of (𝟙 U))) =
      P.map φ.op (α.app (op U) (FreeAbelianGroup.of (𝟙 U))) at nat
    rw [FreeAbelianGroup.map_of_apply, Category.comp_id] at nat
    exact nat.symm
  right_inv x := by
    change (FreeAbelianGroup.lift fun φ : U ⟶ U => P.map φ.op x) (FreeAbelianGroup.of (𝟙 U)) = x
    rw [FreeAbelianGroup.lift_apply_of]
    simp
  map_add' α β := rfl

/-- Additive equivalence `F.H' 0 U ≃+ F.obj.obj (op U)`. -/
noncomputable def H0Equiv (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0}) (U : Obj) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    F.H' 0 U ≃+ F.obj.obj (op U) := by
  letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  let e1 : F.H' 0 U ≃+
      ((presheafToSheaf J AddCommGrpCat.{0}).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) :=
    Abelian.Ext.addEquiv₀
  let adjEquiv : ((presheafToSheaf J AddCommGrpCat.{0}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F) ≃+
      ((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F.obj) :=
    { toEquiv := (sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _
      map_add' f g := by
        change ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _) (f + g) =
          ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _) f +
            ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _) g
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        change (sheafificationAdjunction J AddCommGrpCat.{0}).unit.app _ ≫ (f.hom + g.hom) = _
        rw [Preadditive.comp_add]
        rfl }
  exact e1.trans (adjEquiv.trans (freeYonedaPresheafEquiv F.obj))

/-- Naturality of `H0Equiv` with respect to morphisms `f : V ⟶ U` in `Obj`. -/
lemma H0Equiv_map_op (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0})
    {V U : Obj} (f : V ⟶ U)
    (φ : letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); F.H' 0 U) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    H0Equiv J F V ((F.cohomologyPresheaf 0).map f.op φ) =
      F.obj.map f.op (H0Equiv J F U φ) := by
  let := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  dsimp [H0Equiv, Sheaf.cohomologyPresheaf, Sheaf.cohomologyPresheafFunctor]
  change (((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _)
    (Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ ((presheafToSheaf J _).map
      (Functor.whiskerRight (yoneda.map f) _))).comp φ (zero_add 0)))).app (op V)
        (FreeAbelianGroup.of (𝟙 V)) = _
  have hmk : Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀ ((presheafToSheaf J _).map
      (Functor.whiskerRight (yoneda.map f) _))).comp φ (zero_add 0)) =
      (presheafToSheaf J _).map (Functor.whiskerRight (yoneda.map f) _) ≫
        Abelian.Ext.addEquiv₀ φ := by
    have hφ : φ = Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ φ) :=
      (Abelian.Ext.mk₀_addEquiv₀_apply φ).symm
    conv_lhs => rw [hφ, Abelian.Ext.mk₀_comp_mk₀]
    exact Abelian.Ext.addEquiv₀.apply_symm_apply _
  rw [hmk, Adjunction.homEquiv_naturality_left]
  set ψ := ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ _)
    (Abelian.Ext.addEquiv₀ φ)
  have hnat := ConcreteCategory.congr_hom (ψ.naturality f.op) (FreeAbelianGroup.of (𝟙 U))
  change ψ.app (op V) (FreeAbelianGroup.map (fun g => g ≫ f) (FreeAbelianGroup.of (𝟙 V))) =
    F.obj.map f.op (ψ.app (op U) (FreeAbelianGroup.of (𝟙 U)))
  change ψ.app (op V) (FreeAbelianGroup.map (fun g => f ≫ g) (FreeAbelianGroup.of (𝟙 U))) =
    F.obj.map f.op (ψ.app (op U) (FreeAbelianGroup.of (𝟙 U))) at hnat
  rw [FreeAbelianGroup.map_of_apply, Category.comp_id] at hnat
  rw [FreeAbelianGroup.map_of_apply, Category.id_comp]
  exact hnat

/-- Any `J`-sheaf whose topology contains `⊥` on `Bot` has subsingleton sections over `Bot`. -/
lemma subsingleton_sheaf_bot (J : GrothendieckTopology Obj)
    (hbot : (⊥ : Sieve Obj.Bot) ∈ J .Bot) (G : Sheaf J AddCommGrpCat.{0}) :
    Subsingleton (G.obj.obj (op .Bot)) := by
  refine ⟨fun a b => ?_⟩
  exact Sheaf.isSeparated G .Bot (⊥ : Sieve Obj.Bot) hbot a b (fun _ _ h => False.elim h)

/-- When `⊥ ∈ J .Bot`, the free Yoneda sheaf on `Bot` is a zero object. -/
lemma isZero_freeYoneda_bot (J : GrothendieckTopology Obj)
    [HasWeakSheafify J AddCommGrpCat.{0}]
    (hbot : (⊥ : Sieve Obj.Bot) ∈ J .Bot) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{0}).obj (yoneda.obj .Bot ⋙ AddCommGrpCat.free)) := by
  rw [IsZero.iff_id_eq_zero]
  set P := (presheafToSheaf J AddCommGrpCat.{0}).obj (yoneda.obj .Bot ⋙ AddCommGrpCat.free)
  have hsub := subsingleton_sheaf_bot J hbot P
  apply ((sheafificationAdjunction J AddCommGrpCat.{0}).homEquiv _ P).injective
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  intro φ
  have hV : V = op Obj.Bot := congrArg op (le_bot_iff.1 φ.le)
  subst hV
  have hφ : φ = 𝟙 Obj.Bot := @Subsingleton.elim (Obj.Bot ⟶ Obj.Bot) _ _ _
  subst hφ
  exact hsub.elim _ _

/-- If every `J`-covering sieve on `U` is `⊤`, then the free Yoneda sheaf on `U` is projective. -/
lemma projective_freeYoneda_of_top_only (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (U : Obj) (hU : ∀ S ∈ J U, S = ⊤) :
    Projective ((presheafToSheaf J AddCommGrpCat.{0}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free)) := by
  refine ⟨fun {E X} f e he => ?_⟩
  let adj := sheafificationAdjunction J AddCommGrpCat.{0}
  let f₀ : (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ X.obj := adj.homEquiv _ _ f
  let x₀ : X.obj.obj (op U) := f₀.app (op U) (FreeAbelianGroup.of (𝟙 U))
  have hls : Presheaf.IsLocallySurjective J e.hom := by
    have : Sheaf.IsLocallySurjective (φ := e) :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := e)).2 he
    exact (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff (φ := e)).1 this
  have himg : Presheaf.imageSieve e.hom x₀ ∈ J U := hls.imageSieve_mem x₀
  have htop : Presheaf.imageSieve e.hom x₀ = ⊤ := hU _ himg
  have h1 : Presheaf.imageSieve e.hom x₀ (𝟙 U) := by
    rw [htop]
    trivial
  obtain ⟨y, hy⟩ := h1
  let g₀ : (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ E.obj :=
    (freeYonedaPresheafEquiv E.obj).symm y
  refine ⟨(adj.homEquiv _ _).symm g₀, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  apply (freeYonedaPresheafEquiv X.obj).injective
  change e.hom.app (op U) ((AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun φ : U ⟶ U =>
    E.obj.map φ.op y)) (FreeAbelianGroup.of (𝟙 U))) = x₀
  rw [ConcreteCategory.hom_ofHom, FreeAbelianGroup.lift_apply_of, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply]
  rw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hy
  exact hy

lemma subsingleton_H_of_top_only (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0})
    (U : Obj) (hU : ∀ S ∈ J U, S = ⊤) (k : ℕ) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (F.H' (k + 1) U) := by
  let := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have hP : Projective ((presheafToSheaf J AddCommGrpCat.{0}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free)) :=
    projective_freeYoneda_of_top_only J U hU
  exact @Abelian.Ext.subsingleton_of_projective (Sheaf J AddCommGrpCat.{0}) _ _
    (HasExt.standard _) _ F hP k

lemma subsingleton_H_bot (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0})
    (hbot : (⊥ : Sieve Obj.Bot) ∈ J .Bot) (k : ℕ) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (F.H' k .Bot) := by
  let := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have hz := isZero_freeYoneda_bot J hbot
  cases k with
  | zero =>
    refine ⟨fun a b => ?_⟩
    apply Abelian.Ext.addEquiv₀.injective
    exact hz.eq_of_src _ _
  | succ m =>
    have hP : Projective ((presheafToSheaf J AddCommGrpCat.{0}).obj
        (yoneda.obj .Bot ⋙ AddCommGrpCat.free)) :=
      { factors := fun f _ => ⟨0, by simp [hz.eq_of_src f 0]⟩ }
    exact @Abelian.Ext.subsingleton_of_projective (Sheaf J AddCommGrpCat.{0}) _ _
      (HasExt.standard _) _ F hP m

lemma subsingleton_biprod {A B : AddCommGrpCat.{1}}
    [Subsingleton A] [Subsingleton B] :
    Subsingleton (A ⊞ B : AddCommGrpCat.{1}) := by
  refine ⟨fun x y => (ConcreteCategory.bijective_of_isIso (AddCommGrpCat.biprodIsoProd A B).hom).1 ?_⟩
  ext <;> exact Subsingleton.elim _ _

lemma subsingleton_X4_of_mv (J : GrothendieckTopology Obj)
    [HasSheafify J AddCommGrpCat.{0}] (S : J.MayerVietorisSquare)
    (F : Sheaf J AddCommGrpCat.{0}) (n : ℕ)
    (h1 : Subsingleton (letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); F.H' n S.X₁))
    (h2 : Subsingleton (letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); F.H' (n + 1) S.X₂))
    (h3 : Subsingleton (letI := HasExt.standard (Sheaf J AddCommGrpCat.{0}); F.H' (n + 1) S.X₃)) :
    letI := HasExt.standard (Sheaf J AddCommGrpCat.{0})
    Subsingleton (F.H' (n + 1) S.X₄) := by
  let := HasExt.standard (Sheaf J AddCommGrpCat.{0})
  have hex := S.sequence_exact F n (n + 1) rfl
  have hsc : ∀ y : F.H' (n + 1) S.X₄, S.toBiprod F (n + 1) y = 0 →
      ∃ x : F.H' n S.X₁, S.δ F n (n + 1) rfl x = y := by
    have h := hex.exact 2 (by lia)
    rw [ShortComplex.ab_exact_iff] at h
    exact h
  have hbip : Subsingleton (F.H' (n + 1) S.X₂ ⊞ F.H' (n + 1) S.X₃ : AddCommGrpCat.{1}) :=
    subsingleton_biprod
  refine ⟨fun a b => ?_⟩
  have hker : ∀ y : F.H' (n + 1) S.X₄, y = 0 := by
    intro y
    have hy0 : S.toBiprod F (n + 1) y = 0 := hbip.elim _ _
    obtain ⟨x, hx⟩ := hsc y hy0
    have hx0 : x = 0 := h1.elim x 0
    rw [hx0, map_zero] at hx
    exact hx.symm
  exact (hker a).trans (hker b).symm

/-- Helper: `Sieve.ofTwoArrows` contains both component arrows. -/
lemma mem_ofTwoArrows_left {C : Type*} [Category C] {X₂ X₃ X₄ : C}
    (f₂₄ : X₂ ⟶ X₄) (f₃₄ : X₃ ⟶ X₄) :
    (Sieve.ofTwoArrows f₂₄ f₃₄).arrows f₂₄ :=
  ⟨X₂, 𝟙 X₂, f₂₄, ⟨WalkingPair.left⟩, Category.id_comp f₂₄⟩

lemma mem_ofTwoArrows_right {C : Type*} [Category C] {X₂ X₃ X₄ : C}
    (f₂₄ : X₂ ⟶ X₄) (f₃₄ : X₃ ⟶ X₄) :
    (Sieve.ofTwoArrows f₂₄ f₃₄).arrows f₃₄ :=
  ⟨X₃, 𝟙 X₃, f₃₄, ⟨WalkingPair.right⟩, Category.id_comp f₃₄⟩

/-! ## Cohomological dimension `≤ 1` on `(Obj, J₂)` -/

lemma vanishing_J2_top_only (U : Obj) (hU : ∀ S ∈ J₂ U, S = ⊤) (k : ℕ) :
    letI := HasExt.standard (Sheaf J₂ AddCommGrpCat.{0})
    Subsingleton (Fsheaf.H' (k + 1) U) :=
  subsingleton_H_of_top_only J₂ Fsheaf U hU k

lemma J2_eq_top_of_simple {U : Obj}
    (h : U = .W1 ∨ U = .W2 ∨ U = .V1 ∨ U = .V2 ∨ U = .D ∨ U = .C ∨ U = .F1)
    {S : Sieve U} (hS : S ∈ J₂ U) : S = ⊤ := by
  ext Y f
  simp only [Sieve.top_apply, iff_true]
  obtain ⟨g, hg⟩ := hS U (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have h1 : S.arrows (𝟙 U) := (Subsingleton.elim g (𝟙 U)) ▸ hg
  simpa using S.downward_closed h1 f

lemma vanishesAbove_J2 : OMA.S_mo_71893.VanishesAbove J₂ Fsheaf 1 := by
  let := HasExt.standard (Sheaf J₂ AddCommGrpCat.{0})
  have hBot : ∀ k, Subsingleton (Fsheaf.H' k .Bot) :=
    fun k => subsingleton_H_bot J₂ Fsheaf (fun _ h => by cases h) k
  have hW1 : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .W1) :=
    vanishing_J2_top_only .W1 (fun _ h => J2_eq_top_of_simple (Or.inl rfl) h)
  have hW2 : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .W2) :=
    vanishing_J2_top_only .W2 (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inl rfl)) h)
  have hV1 : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .V1) :=
    vanishing_J2_top_only .V1 (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inr (Or.inl rfl))) h)
  have hV2 : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .V2) :=
    vanishing_J2_top_only .V2
      (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h)
  have hD : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .D) :=
    vanishing_J2_top_only .D
      (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h)
  have hC : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .C) :=
    vanishing_J2_top_only .C
      (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h)
  have hF1 : ∀ k, Subsingleton (Fsheaf.H' (k + 1) .F1) :=
    vanishing_J2_top_only .F1
      (fun _ h => J2_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) h)
  have hW12 : ∀ n, Subsingleton (Fsheaf.H' (n + 1) .W12) := by
    intro n
    let sq := posetSquare (by decide : Obj.Bot ≤ Obj.W1) (by decide : Obj.Bot ≤ Obj.W2)
      (by decide : Obj.W1 ≤ Obj.W12) (by decide : Obj.W2 ≤ Obj.W12)
    have hpb := posetSquare_isPullback (by decide : Obj.Bot ≤ Obj.W1) (by decide : Obj.Bot ≤ Obj.W2)
      (by decide : Obj.W1 ≤ Obj.W12) (by decide : Obj.W2 ≤ Obj.W12) rfl
    have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J₂ .W12 := by
      intro Y hY
      cases Y
      all_goals try cases hY
      · exact ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
      · exact ⟨_, mem_ofTwoArrows_right sq.f₂₄ sq.f₃₄⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov
    exact subsingleton_X4_of_mv J₂ mv Fsheaf n (hBot n) (hW1 n) (hW2 n)
  have hG : ∀ n, Subsingleton (Fsheaf.H' (n + 1) .G) := by
    intro n
    let sq := posetSquare (by decide : Obj.Bot ≤ Obj.D) (by decide : Obj.Bot ≤ Obj.C)
      (by decide : Obj.D ≤ Obj.G) (by decide : Obj.C ≤ Obj.G)
    have hpb := posetSquare_isPullback (by decide : Obj.Bot ≤ Obj.D) (by decide : Obj.Bot ≤ Obj.C)
      (by decide : Obj.D ≤ Obj.G) (by decide : Obj.C ≤ Obj.G) rfl
    have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J₂ .G := by
      intro Y hY
      cases Y
      all_goals try cases hY
      · exact ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
      · exact ⟨_, mem_ofTwoArrows_right sq.f₂₄ sq.f₃₄⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov
    exact subsingleton_X4_of_mv J₂ mv Fsheaf n (hBot n) (hD n) (hC n)
  have hE : ∀ m, Subsingleton (Fsheaf.H' (m + 2) .E) := by
    intro m
    let sq := posetSquare (by decide : Obj.W12 ≤ Obj.V1) (by decide : Obj.W12 ≤ Obj.V2)
      (by decide : Obj.V1 ≤ Obj.E) (by decide : Obj.V2 ≤ Obj.E)
    have hpb := posetSquare_isPullback (by decide : Obj.W12 ≤ Obj.V1) (by decide : Obj.W12 ≤ Obj.V2)
      (by decide : Obj.V1 ≤ Obj.E) (by decide : Obj.V2 ≤ Obj.E) rfl
    have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J₂ .E := by
      intro Y hY
      cases Y
      all_goals try cases hY
      · exact ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
      · exact ⟨_, mem_ofTwoArrows_right sq.f₂₄ sq.f₃₄⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov
    exact subsingleton_X4_of_mv J₂ mv Fsheaf (m + 1) (hW12 m) (hV1 (m + 1)) (hV2 (m + 1))
  have hF2 : ∀ m, Subsingleton (Fsheaf.H' (m + 2) .F2) := by
    intro m
    let sq := posetSquare (by decide : Obj.Bot ≤ Obj.E) (by decide : Obj.Bot ≤ Obj.C)
      (by decide : Obj.E ≤ Obj.F2) (by decide : Obj.C ≤ Obj.F2)
    have hpb := posetSquare_isPullback (by decide : Obj.Bot ≤ Obj.E) (by decide : Obj.Bot ≤ Obj.C)
      (by decide : Obj.E ≤ Obj.F2) (by decide : Obj.C ≤ Obj.F2) rfl
    have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J₂ .F2 := by
      intro Y hY
      cases Y
      all_goals try cases hY
      · exact hasObj_mono (by decide : Obj.V1 ≤ Obj.E) ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
      · exact hasObj_mono (by decide : Obj.V2 ≤ Obj.E) ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
      · exact ⟨_, mem_ofTwoArrows_right sq.f₂₄ sq.f₃₄⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov
    exact subsingleton_X4_of_mv J₂ mv Fsheaf (m + 1) (hBot (m + 1)) (hE m) (hC (m + 1))
  have hTop : ∀ m, Subsingleton (Fsheaf.H' (m + 2) .Top) := by
    intro m
    let sq := posetSquare (by decide : Obj.D ≤ Obj.F1) (by decide : Obj.D ≤ Obj.G)
      (by decide : Obj.F1 ≤ Obj.Top) (by decide : Obj.G ≤ Obj.Top)
    have hpb := posetSquare_isPullback (by decide : Obj.D ≤ Obj.F1) (by decide : Obj.D ≤ Obj.G)
      (by decide : Obj.F1 ≤ Obj.Top) (by decide : Obj.G ≤ Obj.Top) rfl
    have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J₂ .Top := by
      intro Y hY
      cases Y
      all_goals try cases hY
      · exact hasObj_mono (by decide : Obj.C ≤ Obj.G) ⟨_, mem_ofTwoArrows_right sq.f₂₄ sq.f₃₄⟩
      · exact ⟨_, mem_ofTwoArrows_left sq.f₂₄ sq.f₃₄⟩
    let mv := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov
    exact subsingleton_X4_of_mv J₂ mv Fsheaf (m + 1) (hD m) (hF1 (m + 1)) (hG (m + 1))
  intro U k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  cases U
  · exact hBot (m + 2)
  · exact hW1 (m + 1)
  · exact hW2 (m + 1)
  · exact hW12 (m + 1)
  · exact hV1 (m + 1)
  · exact hV2 (m + 1)
  · exact hE m
  · exact hD (m + 1)
  · exact hC (m + 1)
  · exact hF1 (m + 1)
  · exact hF2 m
  · exact hG (m + 1)
  · exact hTop m

/-! ## Nonvanishing `H²(Top, F) ≠ 0` on `(Obj, J₁)` -/

lemma J1_eq_top_of_simple {U : Obj}
    (h : U = .W1 ∨ U = .W2 ∨ U = .V1 ∨ U = .V2 ∨ U = .D ∨ U = .C ∨ U = .F1 ∨ U = .F2)
    {S : Sieve U} (hS : S ∈ J₁ U) : S = ⊤ := by
  ext Y f
  simp only [Sieve.top_apply, iff_true]
  obtain ⟨g, hg⟩ := hS U (by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have h1 : S.arrows (𝟙 U) := (Subsingleton.elim g (𝟙 U)) ▸ hg
  simpa using S.downward_closed h1 f

lemma not_vanishesAbove_J1 :
    ¬ OMA.S_mo_71893.VanishesAbove J₁ (OMA.S_mo_71893.toCoarserSheaf J₁_le_J₂ Fsheaf) 1 := by
  let := HasExt.standard (Sheaf J₁ AddCommGrpCat.{0})
  let F₁ := OMA.S_mo_71893.toCoarserSheaf J₁_le_J₂ Fsheaf
  -- Step 1: Build Mayer-Vietoris square for `E = V1 ∪ V2` over `W12` in `J₁`.
  let sqE := posetSquare (by decide : Obj.W12 ≤ Obj.V1) (by decide : Obj.W12 ≤ Obj.V2)
    (by decide : Obj.V1 ≤ Obj.E) (by decide : Obj.V2 ≤ Obj.E)
  have hpbE := posetSquare_isPullback (by decide : Obj.W12 ≤ Obj.V1) (by decide : Obj.W12 ≤ Obj.V2)
    (by decide : Obj.V1 ≤ Obj.E) (by decide : Obj.V2 ≤ Obj.E) rfl
  have hcovE : Sieve.ofTwoArrows sqE.f₂₄ sqE.f₃₄ ∈ J₁ .E := by
    intro Y hY
    cases Y
    all_goals try cases hY
    · exact ⟨_, mem_ofTwoArrows_left sqE.f₂₄ sqE.f₃₄⟩
    · exact ⟨_, mem_ofTwoArrows_right sqE.f₂₄ sqE.f₃₄⟩
  let mvE := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sqE hpbE hcovE
  let x : F₁.H' 0 .W12 := (H0Equiv J₁ F₁ .W12).symm ((1, 0) : ℤ × ℤ)
  let y₁ : F₁.H' 1 .E := mvE.δ F₁ 0 1 rfl x
  have hy₁_ne : y₁ ≠ 0 := by
    intro hy0
    have hexE := mvE.sequence_exact F₁ 0 1 rfl
    have hscE : ∀ z : F₁.H' 0 mvE.X₁, mvE.δ F₁ 0 1 rfl z = 0 →
        ∃ w : (F₁.H' 0 mvE.X₂ ⊞ F₁.H' 0 mvE.X₃ : AddCommGrpCat.{1}),
          mvE.fromBiprod F₁ 0 w = z := by
      have h := hexE.exact 1 (by lia)
      rw [ShortComplex.ab_exact_iff] at h
      exact h
    obtain ⟨w, hw⟩ := hscE x hy0
    let ab := (AddCommGrpCat.biprodIsoProd (F₁.H' 0 mvE.X₂) (F₁.H' 0 mvE.X₃)).hom w
    have hab : (AddCommGrpCat.biprodIsoProd (F₁.H' 0 mvE.X₂) (F₁.H' 0 mvE.X₃)).inv ab = w :=
      ConcreteCategory.congr_hom
        ((AddCommGrpCat.biprodIsoProd (F₁.H' 0 mvE.X₂) (F₁.H' 0 mvE.X₃)).hom_inv_id) w
    rw [← hab, mvE.fromBiprod_biprodIsoProd_inv_apply] at hw
    have heval := congrArg (H0Equiv J₁ F₁ mvE.X₁) hw
    rw [map_sub, H0Equiv_map_op, H0Equiv_map_op] at heval
    have hx_val : H0Equiv J₁ F₁ mvE.X₁ x = (1, 0) :=
      (H0Equiv J₁ F₁ .W12).apply_symm_apply _
    rw [hx_val] at heval
    let val1 : ℤ := H0Equiv J₁ F₁ mvE.X₂ ab.1
    let val2 : ℤ := H0Equiv J₁ F₁ mvE.X₃ ab.2
    change ((val1, val1) : ℤ × ℤ) - ((val2, val2) : ℤ × ℤ) = (1, 0) at heval
    have h1 := congrArg Prod.fst heval
    have h2 := congrArg Prod.snd heval
    dsimp at h1 h2
    omega
  -- Step 2: Push `y₁ ≠ 0` along `δ : H¹(E) ⟶ H²(Top)` via `Top = F1 ∪ F2` over `E`.
  let sqTop := posetSquare (by decide : Obj.E ≤ Obj.F1) (by decide : Obj.E ≤ Obj.F2)
    (by decide : Obj.F1 ≤ Obj.Top) (by decide : Obj.F2 ≤ Obj.Top)
  have hpbTop := posetSquare_isPullback (by decide : Obj.E ≤ Obj.F1) (by decide : Obj.E ≤ Obj.F2)
    (by decide : Obj.F1 ≤ Obj.Top) (by decide : Obj.F2 ≤ Obj.Top) rfl
  have hcovTop : Sieve.ofTwoArrows sqTop.f₂₄ sqTop.f₃₄ ∈ J₁ .Top := by
    intro Y hY
    cases Y
    all_goals try cases hY
    · exact ⟨_, mem_ofTwoArrows_left sqTop.f₂₄ sqTop.f₃₄⟩
    · exact ⟨_, mem_ofTwoArrows_right sqTop.f₂₄ sqTop.f₃₄⟩
  let mvTop := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sqTop hpbTop hcovTop
  let y₂ : F₁.H' 2 .Top := mvTop.δ F₁ 1 2 rfl y₁
  have hy₂_ne : y₂ ≠ 0 := by
    intro hy0
    have hexTop := mvTop.sequence_exact F₁ 1 2 rfl
    have hscTop : ∀ z : F₁.H' 1 mvTop.X₁, mvTop.δ F₁ 1 2 rfl z = 0 →
        ∃ w : (F₁.H' 1 mvTop.X₂ ⊞ F₁.H' 1 mvTop.X₃ : AddCommGrpCat.{1}),
          mvTop.fromBiprod F₁ 1 w = z := by
      have h := hexTop.exact 1 (by lia)
      rw [ShortComplex.ab_exact_iff] at h
      exact h
    obtain ⟨w, hw⟩ := hscTop y₁ hy0
    have hF1_sub : Subsingleton (F₁.H' 1 mvTop.X₂) :=
      subsingleton_H_of_top_only J₁ F₁ .F1
        (fun _ h => J1_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h) 0
    have hF2_sub : Subsingleton (F₁.H' 1 mvTop.X₃) :=
      subsingleton_H_of_top_only J₁ F₁ .F2
        (fun _ h => J1_eq_top_of_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) h) 0
    have hbip : Subsingleton (F₁.H' 1 mvTop.X₂ ⊞ F₁.H' 1 mvTop.X₃ : AddCommGrpCat.{1}) :=
      @subsingleton_biprod _ _ hF1_sub hF2_sub
    have hw0 : w = 0 := hbip.elim _ _
    rw [hw0, map_zero] at hw
    exact hy₁_ne hw.symm
  intro hVan
  have hsub : Subsingleton (F₁.H' 2 .Top) := hVan .Top 2 (by decide)
  exact hy₂_ne (hsub.elim _ _)

end OMA.P_mo_71893

/-- Disproof of `OMA.S_mo_71893.main`: sheaf cohomological dimension can increase
strictly when passing from a finer subcanonical topology to a coarser one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71893.main) := by
  intro hMain
  have hBad := hMain OMA.P_mo_71893.Obj OMA.P_mo_71893.J₁ OMA.P_mo_71893.J₂
    OMA.P_mo_71893.J₁_le_J₂ OMA.P_mo_71893.Fsheaf 1 OMA.P_mo_71893.vanishesAbove_J2
  exact OMA.P_mo_71893.not_vanishesAbove_J1 hBad
