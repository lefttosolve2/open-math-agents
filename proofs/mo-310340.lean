import OMAStatements.S_mo_310340
import Mathlib

/-!
# Disproof of MathOverflow 310340: About a zig-zag of Quillen adjunctions

Counterexample via three presheaf categories over `Type 0` (all combinatorial, tractable,
all-objects-fibrant, discrete-simplicial, with `K₃` left proper):
* `K₃ = Type 0` (`W = Iso`, `Cof = Fib = All`),
* `K₁ = (Discrete (Fin 2))ᵒᵖ ⥤ Type 0` (`(X, Y)`, `W` = `X`-iso, `Cof` = `Y`-iso, `Fib = All`),
* `K₂ = J2ᵒᵖ ⥤ Type 0` (`((B ⇉ A), D)`, `W` = `A`-iso, `Cof` = `B,D`-iso, `Fib = All`).

With `L₂((B ⇉ A), D) = coeq(B ⇉ A) ⊕ D ⊣ R₂(C) = ((C ⇉ C), C) ⊣ G₂((B ⇉ A), D) = eq(B ⇉ A) × D`
and `L₁((B ⇉ A), D) = (coeq(B ⇉ A) ⊕ A, D ⊕ D) ⊣ R₁(X, Y) = ((X³ ⇉ X²), Y²)`, every hypothesis
of MO 310340 holds (`F = R₁ ⋙ L₂` sends `(X, Y) ↦ X ⊕ Y²`, failing to preserve terminal objects
and binary coproducts, while `Q₁ ⋙ F ≅ ev₀` induces `Ho(K₁) ≃ Ho(K₃)`), yet `L₁ ⊣ R₁` is not a
Quillen equivalence (on cofibrant `Q = ((∅ ⇉ *), ∅)` and fibrant `Z = (Bool, ∅)`).
-/

namespace MO310340Proof

open CategoryTheory Limits Opposite HomotopicalAlgebra MonoidalCategory Simplicial TypeCat
open OMA.S_mo_310340

/-! ### Section 1: Discrete simplicial model category machinery -/

/-- Constant simplicial set functor `Type 0 ⥤ SSet.{0}`. -/
def constSSet : Type 0 ⥤ SSet.{0} where
  obj S := (Functor.const _).obj S
  map f := (Functor.const _).map f

/-- Any two vertices `0` and `j` of `⦋n⦌` are connected by an edge in `K`. -/
lemma pi0_mk_const_eq_zero (K : SSet.{0}) {n : ℕ} (j : Fin (n + 1)) (x : K _⦋n⦌) :
    SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) =
      SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x) := by
  let β : ⦋1⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.Hom.mk ⟨fun t => if t = 0 then 0 else j, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have h1 : SimplexCategory.δ (1 : Fin 2) ≫ β = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    ext i; fin_cases i; rfl
  have h0 : SimplexCategory.δ (0 : Fin 2) ≫ β = SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
    ext i; fin_cases i; rfl
  have he : SSet.Edge (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)
      (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x) :=
    { edge := K.map β.op x
      src_eq := by
        show K.map (SimplexCategory.δ (1 : Fin 2)).op (K.map β.op x) = _
        rw [← Functor.map_comp_apply, ← op_comp, h1]
      tgt_eq := by
        show K.map (SimplexCategory.δ (0 : Fin 2)).op (K.map β.op x) = _
        rw [← Functor.map_comp_apply, ← op_comp, h0] }
  exact (SSet.π₀.sound he).symm

/-- Sending `x : K _⦋n⦌` to `π₀.mk (K.map c₀ x)` is invariant under all simplicial maps. -/
lemma pi0_mk_map (K : SSet.{0}) {Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (α : Δ₁ ⟶ Δ₂) (x : K.obj Δ₁) :
    SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ₂.unop 0).op (K.map α x)) =
      SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ₁.unop 0).op x) := by
  rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop α, ← op_comp]
  have h : SimplexCategory.const ⦋0⦌ Δ₂.unop 0 ≫ α.unop =
      SimplexCategory.const ⦋0⦌ Δ₁.unop (α.unop.toOrderHom 0) := by
    ext i; fin_cases i; rfl
  rw [h]
  exact pi0_mk_const_eq_zero K (α.unop.toOrderHom 0) x

/-- Adjunction `SSet.π₀Functor ⊣ constSSet`. -/
def pi0Adj : SSet.π₀Functor.{0} ⊣ constSSet :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K S =>
        { toFun := fun g =>
            { app := fun Δ =>
                ↾fun x => g (SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x))
              naturality := fun Δ₁ Δ₂ α => by
                ext x
                exact congrArg (fun c => g c) (pi0_mk_map K α x) }
          invFun := fun φ =>
            ↾SSet.π₀.lift (fun x => φ.app (op ⦋0⦌) x) (fun x₀ x₁ e => by
              have h0 := ConcreteCategory.congr_hom
                (φ.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
              have h1 := ConcreteCategory.congr_hom
                (φ.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
              have h0' : φ.app (op ⦋0⦌) x₁ = φ.app (op ⦋1⦌) e.edge :=
                (congrArg (fun z => φ.app (op ⦋0⦌) z) e.tgt_eq.symm).trans h0
              have h1' : φ.app (op ⦋0⦌) x₀ = φ.app (op ⦋1⦌) e.edge :=
                (congrArg (fun z => φ.app (op ⦋0⦌) z) e.src_eq.symm).trans h1
              exact h1'.trans h0'.symm)
          left_inv := fun g => by
            ext c
            obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
            have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
              ext i; fin_cases i; rfl
            show g (SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = g (SSet.π₀.mk x)
            rw [hc, op_id, K.map_id]
            rfl
          right_inv := fun φ => by
            ext Δ x
            have h := ConcreteCategory.congr_hom
              (φ.naturality (SimplexCategory.const ⦋0⦌ Δ.unop 0).op) x
            exact h }
      homEquiv_naturality_left_symm := fun f φ => by
        ext c
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
        rfl
      homEquiv_naturality_right := fun g h => by
        ext Δ x
        rfl }

/-- Every horn `Λ[n + 1, i]` is connected: `π₀(Λ[n + 1, i])` is a singleton. -/
lemma horn_pi0_unique (n : ℕ) (i : Fin (n + 2)) :
    Nonempty (Unique (SSet.π₀ ((Λ[n + 1, i] : SSet.{0})))) := by
  have hi_mem : (SSet.stdSimplex.obj₀Equiv.symm i) ∈
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    have hne : ∃ j : Fin (n + 2), j ≠ i := by
      by_cases h0 : (0 : Fin (n + 2)) = i
      · exact ⟨1, fun h1 => Fin.zero_ne_one (h0.trans h1.symm)⟩
      · exact ⟨0, h0⟩
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, hj, ?_⟩
    rintro ⟨t, ht⟩
    fin_cases t
    exact hj ht.symm
  let v₀ : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.{0}.symm i, hi_mem⟩
  have hv₀ : SSet.stdSimplex.obj₀Equiv.{0} v₀.1 = i :=
    Equiv.apply_symm_apply SSet.stdSimplex.obj₀Equiv.{0} i
  refine ⟨{ default := SSet.π₀.mk v₀, uniq := fun c => ?_ }⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  let j : Fin (n + 2) := SSet.stdSimplex.obj₀Equiv v.1
  by_cases hji : j = i
  · have hv : v = v₀ := by
      apply Subtype.ext
      apply SSet.stdSimplex.obj₀Equiv.injective
      exact hji.trans hv₀.symm
    rw [hv]
  · cases n with
    | zero =>
      have hmem := v.2
      rw [SSet.mem_horn_iff_notMem_range] at hmem
      obtain ⟨k, hki, hk⟩ := hmem
      exfalso
      apply hk
      refine ⟨0, ?_⟩
      have hkj : k = j := by
        apply Fin.ext
        have hi2 := i.isLt
        have hj2 := j.isLt
        have hk2 := k.isLt
        have h1 : j.val ≠ i.val := fun h => hji (Fin.ext h)
        have h2 : k.val ≠ i.val := fun h => hki (Fin.ext h)
        omega
      exact hkj.symm
    | succ m =>
      have hex : ∃ k : Fin (m + 3), k ≠ i ∧ k ≠ j := by
        let S : Finset (Fin (m + 3)) := {i, j}
        have hcard : S.card < (Finset.univ : Finset (Fin (m + 3))).card := by
          have hle : S.card ≤ 2 := Finset.card_le_two
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        exact ⟨k, fun h => hk.2 (by simp [S, h]), fun h => hk.2 (by simp [S, h])⟩
      obtain ⟨k, hki, hkj⟩ := hex
      by_cases hle : j ≤ i
      · let s : (Δ[m + 2] : SSet.{0}) _⦋1⦌ :=
          SSet.stdSimplex.objMk ⟨fun t => if t = 0 then j else i, by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        have hs_mem : s ∈ (Λ[m + 2, i] : (Δ[m + 2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨k, hki, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · exact hkj ht.symm
          · exact hki ht.symm
        have he : SSet.Edge v v₀ :=
          { edge := ⟨s, hs_mem⟩
            src_eq := by
              apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; rfl
            tgt_eq := by
              apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective
              exact hv₀.symm }
        exact SSet.π₀.sound he
      · have hle' : i ≤ j := le_of_not_ge hle
        let s : (Δ[m + 2] : SSet.{0}) _⦋1⦌ :=
          SSet.stdSimplex.objMk ⟨fun t => if t = 0 then i else j, by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        have hs_mem : s ∈ (Λ[m + 2, i] : (Δ[m + 2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
          rw [SSet.mem_horn_iff_notMem_range]
          refine ⟨k, hki, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · exact hki ht.symm
          · exact hkj ht.symm
        have he : SSet.Edge v₀ v :=
          { edge := ⟨s, hs_mem⟩
            src_eq := by
              apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective
              exact hv₀.symm
            tgt_eq := by
              apply Subtype.ext; apply SSet.stdSimplex.obj₀Equiv.injective; rfl }
        exact (SSet.π₀.sound he).symm

/-- Every standard simplex `Δ[n]` has a unique connected component. -/
lemma stdSimplex_pi0_unique (n : ℕ) :
    Nonempty (Unique (SSet.π₀ (Δ[n] : SSet.{0}))) := by
  let v₀ : (Δ[n] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.{0}.symm 0
  have hv₀ : SSet.stdSimplex.obj₀Equiv.{0} v₀ = 0 :=
    Equiv.apply_symm_apply SSet.stdSimplex.obj₀Equiv.{0} 0
  refine ⟨{ default := SSet.π₀.mk v₀, uniq := fun c => ?_ }⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  let j : Fin (n + 1) := SSet.stdSimplex.obj₀Equiv v
  let s : (Δ[n] : SSet.{0}) _⦋1⦌ :=
    SSet.stdSimplex.objMk ⟨fun t => if t = 0 then 0 else j, by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  have he : SSet.Edge v₀ v :=
    { edge := s
      src_eq := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        exact hv₀.symm
      tgt_eq := by
        apply SSet.stdSimplex.obj₀Equiv.injective; rfl }
  exact (SSet.π₀.sound he).symm

/-- Every morphism `constSSet.map f` is a Kan fibration (`J.rlp`). -/
lemma constSSet_map_kan_fib {S T : Type 0} (f : S ⟶ T) :
    SSet.modelCategoryQuillen.J.rlp (constSSet.map f) := by
  intro A B g hg
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  obtain ⟨uH⟩ := horn_pi0_unique n i
  obtain ⟨uD⟩ := stdSimplex_pi0_unique (n + 1)
  have : IsIso (SSet.π₀Functor.map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι) := by
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (uH.uniq a).trans (uH.uniq b).symm,
      fun b => ⟨uH.default, (uD.uniq _).trans (uD.uniq b).symm⟩⟩
  rw [← pi0Adj.hasLiftingProperty_iff]
  infer_instance

/-- Helper: degenerate 1-simplex at `x` has both faces equal to `x`. -/
lemma sset_d_const10 (K : SSet.{0}) (i : Fin 2) (x : K _⦋0⦌) :
    K.map (SimplexCategory.δ i).op (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp]
  have h : SimplexCategory.δ i ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext t; fin_cases t; rfl
  rw [h, op_id, K.map_id]; rfl

/-- Helper: any `HomObj` from `K` to `constSSet S` at `Δ` ignores the arrow `α : Δ ⟶ op ⦋0⦌`. -/
lemma homObj_const_eq (K : SSet.{0}) (S : Type 0) {Δ : SimplexCategoryᵒᵖ}
    (h : K.HomObj (constSSet.obj S) (coyoneda.obj (op Δ))) (α : Δ ⟶ op ⦋0⦌) (x : K _⦋0⦌) :
    h.app (op ⦋0⦌) α x = h.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x := by
  let j : Fin (Δ.unop.len + 1) := α.unop.toOrderHom 0
  let γ : ⦋1⦌ ⟶ Δ.unop :=
    SimplexCategory.Hom.mk ⟨fun t => if t = 0 then 0 else j, by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  have hc1 : γ.op ≫ (SimplexCategory.δ (1 : Fin 2)).op =
      (SimplexCategory.const ⦋0⦌ Δ.unop 0).op := by
    rw [← op_comp]; congr 1; ext t; fin_cases t; rfl
  have hc0 : γ.op ≫ (SimplexCategory.δ (0 : Fin 2)).op = α := by
    rw [← Quiver.Hom.op_unop α, ← op_comp]; congr 1; ext t; fin_cases t; rfl
  let s0x : K _⦋1⦌ := K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  have hn1 := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (1 : Fin 2)).op γ.op) s0x
  have hn0 := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ (0 : Fin 2)).op γ.op) s0x
  have eq1 : h.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x =
      h.app (op ⦋1⦌) γ.op s0x := by
    have := hn1
    change h.app (op ⦋0⦌) (γ.op ≫ (SimplexCategory.δ (1 : Fin 2)).op)
      (K.map (SimplexCategory.δ (1 : Fin 2)).op s0x) = h.app (op ⦋1⦌) γ.op s0x at this
    rw [hc1, sset_d_const10] at this
    exact this
  have eq0 : h.app (op ⦋0⦌) α x = h.app (op ⦋1⦌) γ.op s0x := by
    have := hn0
    change h.app (op ⦋0⦌) (γ.op ≫ (SimplexCategory.δ (0 : Fin 2)).op)
      (K.map (SimplexCategory.δ (0 : Fin 2)).op s0x) = h.app (op ⦋1⦌) γ.op s0x at this
    rw [hc0, sset_d_const10] at this
    exact this
  exact eq0.trans eq1.symm

/-- Natural isomorphism `constSSet(π₀ K → S) ≅ (ihom K).obj (constSSet S)`. -/
def constIhomIso (K : SSet.{0}) (S : Type 0) :
    constSSet.obj (SSet.π₀ K → S) ≅ (ihom K).obj (constSSet.obj S) where
  hom :=
    { app := fun Δ =>
        ↾fun g =>
          { app := fun Δ' _ =>
              ↾fun x => g (SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ Δ'.unop 0).op x))
            naturality := fun {Δ₁ Δ₂} β α => by
              ext x
              exact congrArg g (pi0_mk_map K β x) }
      naturality := fun Δ₁ Δ₂ α => by
        ext g; apply Functor.HomObj.ext; funext Δ' γ; ext x; rfl }
  inv :=
    { app := fun Δ =>
        ↾fun h =>
          SSet.π₀.lift
            (fun x => h.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)
            (fun x₀ x₁ e => by
              have h0 := ConcreteCategory.congr_hom
                (h.naturality (SimplexCategory.δ (0 : Fin 2)).op
                  (SimplexCategory.const ⦋1⦌ Δ.unop 0).op) e.edge
              have h1 := ConcreteCategory.congr_hom
                (h.naturality (SimplexCategory.δ (1 : Fin 2)).op
                  (SimplexCategory.const ⦋1⦌ Δ.unop 0).op) e.edge
              have c0 : (SimplexCategory.const ⦋1⦌ Δ.unop 0).op ≫
                  (SimplexCategory.δ (0 : Fin 2)).op = (SimplexCategory.const ⦋0⦌ Δ.unop 0).op := by
                rw [← op_comp]; congr 1
              have c1 : (SimplexCategory.const ⦋1⦌ Δ.unop 0).op ≫
                  (SimplexCategory.δ (1 : Fin 2)).op = (SimplexCategory.const ⦋0⦌ Δ.unop 0).op := by
                rw [← op_comp]; congr 1
              have h0' : h.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x₁ =
                  h.app (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ Δ.unop 0).op e.edge := by
                change h.app (op ⦋0⦌) ((SimplexCategory.const ⦋1⦌ Δ.unop 0).op ≫
                  (SimplexCategory.δ (0 : Fin 2)).op)
                  (K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge) = _ at h0
                rw [c0] at h0
                exact (congrArg (fun z => h.app (op ⦋0⦌)
                  (SimplexCategory.const ⦋0⦌ Δ.unop 0).op z) e.tgt_eq.symm).trans h0
              have h1' : h.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x₀ =
                  h.app (op ⦋1⦌) (SimplexCategory.const ⦋1⦌ Δ.unop 0).op e.edge := by
                change h.app (op ⦋0⦌) ((SimplexCategory.const ⦋1⦌ Δ.unop 0).op ≫
                  (SimplexCategory.δ (1 : Fin 2)).op)
                  (K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge) = _ at h1
                rw [c1] at h1
                exact (congrArg (fun z => h.app (op ⦋0⦌)
                  (SimplexCategory.const ⦋0⦌ Δ.unop 0).op z) e.src_eq.symm).trans h1
              exact h1'.trans h0'.symm)
      naturality := fun Δ₁ Δ₂ α => by
        ext h
        funext c
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
        exact homObj_const_eq K S h (α ≫ (SimplexCategory.const ⦋0⦌ Δ₂.unop 0).op) x }
  hom_inv_id := by
    ext Δ g
    funext c
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    show g (SSet.π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) = g (SSet.π₀.mk x)
    rw [hc, op_id, K.map_id]; rfl
  inv_hom_id := by
    ext Δ h
    apply Functor.HomObj.ext
    funext Δ' α
    ext x
    let c0 : Δ' ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ Δ'.unop 0).op
    have hnat := ConcreteCategory.congr_hom (h.naturality c0 α) x
    change h.app (op ⦋0⦌) (α ≫ c0) (K.map c0 x) = h.app Δ' α x at hnat
    exact (homObj_const_eq K S h (α ≫ c0) (K.map c0 x)).symm.trans hnat

lemma constIhomIso_nat_S {K₁ K₂ : SSet.{0}} (u : K₁ ⟶ K₂) (S : Type 0) :
    constSSet.map (↾fun (g : SSet.π₀ K₂ → S) => g ∘ SSet.mapπ₀ u) ≫ (constIhomIso K₁ S).hom =
      (constIhomIso K₂ S).hom ≫ (MonoidalClosed.pre u).app (constSSet.obj S) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_eq (g := (constIhomIso K₂ S).hom ≫
      (MonoidalClosed.pre u).app (constSSet.obj S)),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    MonoidalCategory.whisker_exchange_assoc]
  ext Δ ⟨x, g⟩
  change g (SSet.mapπ₀ u (SSet.π₀.mk (K₁.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x))) =
    g (SSet.π₀.mk (K₂.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op (u.app Δ x)))
  rw [SSet.mapπ₀_mk]
  exact congrArg (fun z => g (SSet.π₀.mk z))
    (ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ Δ.unop 0).op) x)

lemma constIhomIso_nat_T (K : SSet.{0}) {S₁ S₂ : Type 0} (f : S₁ ⟶ S₂) :
    constSSet.map (↾fun (g : SSet.π₀ K → S₁) => (fun c => f (g c))) ≫ (constIhomIso K S₂).hom =
      (constIhomIso K S₁).hom ≫ (ihom K).map (constSSet.map f) := by
  ext Δ g; apply Functor.HomObj.ext; funext Δ' α; ext x; rfl

/-- Generic discrete simplicial model structure on any complete and cocomplete model category
whose lifting problems `(Cof, AFib)` and `(ACof, Fib)` admit unique lifts. -/
noncomputable def mkDiscreteSimplicialModelStructure
    (K : Type 1) [Category.{0} K] [ModelCategory K]
    [HasLimitsOfSize.{0, 0} K] [HasColimitsOfSize.{0, 0} K]
    (huniq_triv : ∀ ⦃A B X Y : K⦄ (i : A ⟶ B) (p : X ⟶ Y) [Cofibration i] [Fibration p],
      (WeakEquivalence i ∨ WeakEquivalence p) →
      ∀ (f : A ⟶ X) (g : B ⟶ Y), i ≫ g = f ≫ p →
      ∃! l : B ⟶ X, i ≫ l = f ∧ l ≫ p = g) :
    SimplicialModelStructure K := by
  let mapF : Kᵒᵖ ⥤ K ⥤ SSet.{0} :=
    { obj := fun X =>
        { obj := fun Y => constSSet.obj (X.unop ⟶ Y)
          map := fun g => constSSet.map (↾fun h => h ≫ g)
          map_id := fun Y => by ext Δ h; exact Category.comp_id h
          map_comp := fun g₁ g₂ => by ext Δ h; exact (Category.assoc h g₁ g₂).symm }
      map := fun f =>
        { app := fun Y => constSSet.map (↾fun h => f.unop ≫ h)
          naturality := fun Y₁ Y₂ g => by ext Δ h; exact (Category.assoc f.unop h g).symm }
      map_id := fun X => by ext Y Δ h; exact Category.id_comp h
      map_comp := fun f₁ f₂ => by ext Y Δ h; exact Category.assoc f₂.unop f₁.unop h }
  let tensorF : SSet.{0} ⥤ K ⥤ K :=
    { obj := fun S =>
        { obj := fun X => ∐ (fun _ : SSet.π₀ S => X)
          map := fun f => Limits.Sigma.map (fun _ => f)
          map_id := fun X => by ext c; simp
          map_comp := fun f g => by ext c; simp }
      map := fun u =>
        { app := fun X => Limits.Sigma.desc (fun c => Limits.Sigma.ι (fun _ => X) (SSet.mapπ₀ u c))
          naturality := fun X Y f => by ext c; simp }
      map_id := fun S => by ext X c; simp
      map_comp := fun u v => by ext X c; simp }
  let cotensorF : SSet.{0}ᵒᵖ ⥤ K ⥤ K :=
    { obj := fun S =>
        { obj := fun Y => ∏ᶜ (fun _ : SSet.π₀ S.unop => Y)
          map := fun g => Limits.Pi.map (fun _ => g)
          map_id := fun Y => by ext c; simp
          map_comp := fun g₁ g₂ => by ext c; simp }
      map := fun u =>
        { app := fun Y => Limits.Pi.lift (fun c => Limits.Pi.π (fun _ => Y) (SSet.mapπ₀ u.unop c))
          naturality := fun Y₁ Y₂ g => by ext c; simp }
      map_id := fun S => by ext Y c; simp
      map_comp := fun u v => by ext Y c; simp }
  let tIso (S : SSet.{0}) (X Y : K) :
      constSSet.obj ((tensorF.obj S).obj X ⟶ Y) ≅ constSSet.obj (SSet.π₀ S → (X ⟶ Y)) :=
    constSSet.mapIso (Equiv.toIso
      { toFun := fun h c => Limits.Sigma.ι (fun _ => X) c ≫ h
        invFun := fun k => Limits.Sigma.desc k
        left_inv := fun h => by ext c; simp
        right_inv := fun k => by funext c; simp })
  let cIso (S : SSet.{0}) (X Y : K) :
      constSSet.obj (X ⟶ (cotensorF.obj (op S)).obj Y) ≅ constSSet.obj (SSet.π₀ S → (X ⟶ Y)) :=
    constSSet.mapIso (Equiv.toIso
      { toFun := fun h c => h ≫ Limits.Pi.π (fun _ => Y) c
        invFun := fun k => Limits.Pi.lift k
        left_inv := fun h => by ext c; simp
        right_inv := fun k => by funext c; simp })
  have hpb_iso : ∀ {A B X Y : K} (i : A ⟶ B) (p : X ⟶ Y),
      ∃ (P : Type 0) (f : (B ⟶ X) ⟶ P) (e : pullback ((mapF.obj (op A)).map p)
        ((mapF.map i.op).app Y) ≅ constSSet.obj P),
        pullback.lift ((mapF.map i.op).app X) ((mapF.obj (op B)).map p)
          ((mapF.map i.op).naturality p).symm ≫ e.hom = constSSet.map f ∧
        (∀ h : B ⟶ X, (∀ h' : B ⟶ X, f h' = f h ↔ i ≫ h' = i ≫ h ∧ h' ≫ p = h ≫ p)) ∧
        (∀ q : P, ∃ (u : A ⟶ X) (v : B ⟶ Y), i ≫ v = u ≫ p ∧
          ∀ h : B ⟶ X, f h = q ↔ i ≫ h = u ∧ h ≫ p = v) := by
    intro A B X Y i p
    let P : Type 0 := { pair : (A ⟶ X) × (B ⟶ Y) // i ≫ pair.2 = pair.1 ≫ p }
    let f : (B ⟶ X) ⟶ P := ↾fun h => ⟨(i ≫ h, h ≫ p), (Category.assoc i h p).symm⟩
    have hcond : constSSet.map (↾fun (q : P) => q.1.1) ≫ (mapF.obj (op A)).map p =
        constSSet.map (↾fun (q : P) => q.1.2) ≫ (mapF.map i.op).app Y := by
      change constSSet.map _ ≫ constSSet.map _ = constSSet.map _ ≫ constSSet.map _
      rw [← constSSet.map_comp, ← constSSet.map_comp]
      exact congrArg constSSet.map (by ext q; exact q.2.symm)
    let cone : PullbackCone ((mapF.obj (op A)).map p) ((mapF.map i.op).app Y) :=
      PullbackCone.mk (constSSet.map (↾fun (q : P) => q.1.1))
        (constSSet.map (↾fun (q : P) => q.1.2)) hcond
    have hlim : IsLimit cone := by
      refine PullbackCone.IsLimit.mk _ (fun s =>
        { app := fun Δ =>
            ↾fun z => ⟨(s.fst.app Δ z, s.snd.app Δ z),
              (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) z).symm⟩
          naturality := fun Δ₁ Δ₂ α => by
            ext z; apply Subtype.ext; apply Prod.ext
            · exact ConcreteCategory.congr_hom (s.fst.naturality α) z
            · exact ConcreteCategory.congr_hom (s.snd.naturality α) z })
        (fun s => by ext Δ z; rfl) (fun s => by ext Δ z; rfl)
        (fun s m hm1 hm2 => by
          ext Δ z; apply Subtype.ext; apply Prod.ext
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm1 Δ) z
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm2 Δ) z)
    let e := IsLimit.conePointUniqueUpToIso (limit.isLimit _) hlim
    refine ⟨P, f, e, ?_, ?_, ?_⟩
    · apply PullbackCone.IsLimit.hom_ext hlim
      · exact (Category.assoc _ e.hom cone.fst).trans
          ((congrArg (pullback.lift _ _ _ ≫ ·)
            (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) hlim
              WalkingCospan.left)).trans (pullback.lift_fst _ _ _))
      · exact (Category.assoc _ e.hom cone.snd).trans
          ((congrArg (pullback.lift _ _ _ ≫ ·)
            (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) hlim
              WalkingCospan.right)).trans (pullback.lift_snd _ _ _))
    · intro h h'
      constructor
      · intro heq
        have := congrArg Subtype.val heq
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)
    · intro q
      refine ⟨q.1.1, q.1.2, q.2, fun h => ?_⟩
      constructor
      · intro heq
        have := congrArg Subtype.val heq
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)
  exact
    { map := mapF
      map₀Equiv := fun X Y => Equiv.refl (X ⟶ Y)
      map₀Equiv_precomp := fun _ _ => rfl
      map₀Equiv_postcomp := fun _ _ => rfl
      id := fun X => { app := fun _ => ↾fun _ => 𝟙 X }
      id_zero := fun _ => rfl
      comp := fun X Y Z => { app := fun _ => ↾fun gf => gf.2 ≫ gf.1 }
      comp_zero := fun _ _ _ _ _ => rfl
      id_comp := fun X Y => by ext Δ h; exact Category.comp_id h
      comp_id := fun X Y => by ext Δ h; exact Category.id_comp h
      assoc := fun W X Y Z => by ext Δ ⟨⟨h3, h2⟩, h1⟩; exact Category.assoc h1 h2 h3
      tensor := tensorF
      cotensor := cotensorF
      tensorAdj := fun S X Y => tIso S X Y ≪≫ constIhomIso S (X ⟶ Y)
      tensorAdj_nat_S := fun u X Y => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_S u (X ⟶ Y), ← Category.assoc, ← Category.assoc]
        congr 1; ext Δ h; funext c
        dsimp only [mapF, tensorF, constSSet, Functor.const_obj_obj] at h
        change Limits.Sigma.ι (fun _ => X) c ≫
          (Limits.Sigma.desc (fun d => Limits.Sigma.ι (fun _ => X) (SSet.mapπ₀ u d)) ≫ h) =
          Limits.Sigma.ι (fun _ => X) (SSet.mapπ₀ u c) ≫ h
        rw [← Category.assoc, Limits.colimit.ι_desc]; rfl
      tensorAdj_nat_X := fun S {X₁ X₂} f Y => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_T S (↾fun h => f ≫ h), ← Category.assoc,
          ← Category.assoc]
        congr 1; ext Δ h; funext c
        dsimp only [mapF, tensorF, constSSet, Functor.const_obj_obj] at h
        change Limits.Sigma.ι (fun _ => X₁) c ≫ (Limits.Sigma.map (fun _ => f) ≫ h) =
          f ≫ Limits.Sigma.ι (fun _ => X₂) c ≫ h
        rw [← Category.assoc]; simp
      tensorAdj_nat_Y := fun S X {Y₁ Y₂} g => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_T S (↾fun h => h ≫ g), ← Category.assoc,
          ← Category.assoc]
        congr 1; ext Δ h; funext c
        exact (Category.assoc _ h g).symm
      cotensorAdj := fun S X Y => cIso S X Y ≪≫ constIhomIso S (X ⟶ Y)
      cotensorAdj_nat_S := fun u X Y => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_S u (X ⟶ Y), ← Category.assoc, ← Category.assoc]
        congr 1; ext Δ h; funext c
        dsimp only [mapF, cotensorF, constSSet, Functor.const_obj_obj] at h
        change (h ≫ Limits.Pi.lift (fun d => Limits.Pi.π (fun _ => Y) (SSet.mapπ₀ u d))) ≫
          Limits.Pi.π (fun _ => Y) c = h ≫ Limits.Pi.π (fun _ => Y) (SSet.mapπ₀ u c)
        rw [Category.assoc, Limits.limit.lift_π]; rfl
      cotensorAdj_nat_X := fun S {X₁ X₂} f Y => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_T S (↾fun h => f ≫ h), ← Category.assoc,
          ← Category.assoc]
        congr 1; ext Δ h; funext c
        exact Category.assoc f h _
      cotensorAdj_nat_Y := fun S X {Y₁ Y₂} g => by
        dsimp only [Iso.trans_hom]
        rw [Category.assoc, ← constIhomIso_nat_T S (↾fun h => h ≫ g), ← Category.assoc,
          ← Category.assoc]
        congr 1; ext Δ h; funext c
        dsimp only [mapF, cotensorF, constSSet, Functor.const_obj_obj] at h
        change (h ≫ Limits.Pi.map (fun _ => g)) ≫ Limits.Pi.π (fun _ => Y₂) c =
          (h ≫ Limits.Pi.π (fun _ => Y₁) c) ≫ g
        rw [Category.assoc]; simp
      sm7_fib := fun {A B X Y} i p _ _ => by
        obtain ⟨P, f, e, hfac, _, _⟩ := hpb_iso i p
        have hkan : SSet.modelCategoryQuillen.J.rlp (constSSet.map f) := constSSet_map_kan_fib f
        have hcomp : pullback.lift ((mapF.map i.op).app X) ((mapF.obj (op B)).map p)
            ((mapF.map i.op).naturality p).symm = constSSet.map f ≫ e.inv := by
          rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]
        rw [hcomp]
        exact MorphismProperty.comp_mem _ _ _ hkan (MorphismProperty.rlp_of_isIso _ e.inv)
      sm7_trivFib := fun {A B X Y} i p _ _ hwe => by
        obtain ⟨P, f, e, hfac, hinj, hsurj⟩ := hpb_iso i p
        have hbij : Function.Bijective f := by
          constructor
          · intro h₁ h₂ heq
            obtain ⟨h1, h2⟩ := (hinj h₂ h₁).mp heq
            obtain ⟨l, ⟨_, _⟩, hluniq⟩ := huniq_triv i p hwe (i ≫ h₂) (h₂ ≫ p)
              (Category.assoc i h₂ p).symm
            exact (hluniq h₁ ⟨h1, h2⟩).trans (hluniq h₂ ⟨rfl, rfl⟩).symm
          · intro q
            obtain ⟨u, v, hcomm, hq⟩ := hsurj q
            obtain ⟨l, ⟨hl1, hl2⟩, _⟩ := huniq_triv i p hwe u v hcomm
            exact ⟨l, (hq l).mpr ⟨hl1, hl2⟩⟩
        have : IsIso f := (isIso_iff_bijective f).mpr hbij
        have hcomp : pullback.lift ((mapF.map i.op).app X) ((mapF.obj (op B)).map p)
            ((mapF.map i.op).naturality p).symm = constSSet.map f ≫ e.inv := by
          rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]
        rw [hcomp]
        exact MorphismProperty.rlp_of_isIso _ _ }

/-! ### Section 2: `K₃ = Type 0`, `K₁`, and `K₂` -/

abbrev K3 : Type 1 := Type 0

scoped instance instModelK3 : ModelCategory K3 :=
  letI : CategoryWithFibrations K3 := ⟨⊤⟩
  letI : CategoryWithCofibrations K3 := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences K3 := ⟨MorphismProperty.isomorphisms K3⟩
  { categoryWithFibrations := inferInstance
    categoryWithCofibrations := inferInstance
    categoryWithWeakEquivalences := inferInstance
    cm2 := (inferInstance : (MorphismProperty.isomorphisms K3).HasTwoOutOfThreeProperty)
    cm3a := (inferInstance : (MorphismProperty.isomorphisms K3).IsStableUnderRetracts)
    cm3b := ⟨fun _ _ => trivial⟩
    cm3c := ⟨fun _ _ => trivial⟩
    cm4a := fun i p _ hi _ => by
      have : IsIso i := (weakEquivalence_iff i).mp hi
      infer_instance
    cm4b := fun i p _ _ hp => by
      have : IsIso p := (weakEquivalence_iff p).mp hp
      infer_instance
    cm5a := ⟨fun f => ⟨{
      Z := _, i := 𝟙 _, p := f, fac := Category.id_comp f,
      hi := ⟨trivial, IsIso.id _⟩, hp := trivial }⟩⟩
    cm5b := ⟨fun f => ⟨{
      Z := _, i := f, p := 𝟙 _, fac := Category.comp_id f,
      hi := trivial, hp := ⟨trivial, IsIso.id _⟩ }⟩⟩ }

lemma K3_fib {X Y : K3} (f : X ⟶ Y) : fibrations K3 f := trivial
lemma K3_cof {X Y : K3} (f : X ⟶ Y) : cofibrations K3 f := trivial
lemma K3_we_iff {X Y : K3} (f : X ⟶ Y) : weakEquivalences K3 f ↔ IsIso f := Iff.rfl

/-- Right lifting property against `∅ → PUnit` and `Bool → PUnit` in `Type 0` characterizes
bijections. -/
lemma type_rlp_pair_iff {X Y : Type 0} (f : X ⟶ Y) :
    (HasLiftingProperty (↾fun (e : PEmpty) => e.elim : PEmpty ⟶ PUnit) f ∧
      HasLiftingProperty (↾fun (_ : Bool) => PUnit.unit : Bool ⟶ PUnit) f) ↔ IsIso f := by
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨hsurj, hinj⟩
    constructor
    · intro x₁ x₂ hfx
      have sq : CommSq (↾fun b : Bool => if b then x₁ else x₂)
          (↾fun (_ : Bool) => PUnit.unit : Bool ⟶ PUnit) f (↾fun _ => f x₁) :=
        ⟨by ext b; cases b <;> simp [hfx]⟩
      have hl1 := ConcreteCategory.congr_hom sq.fac_left true
      have hl2 := ConcreteCategory.congr_hom sq.fac_left false
      exact hl1.symm.trans hl2
    · intro y
      have sq : CommSq (↾fun (e : PEmpty) => e.elim : PEmpty ⟶ X)
          (↾fun (e : PEmpty) => e.elim : PEmpty ⟶ PUnit) f (↾fun (_ : PUnit) => y) :=
        ⟨by ext e; exact e.elim⟩
      exact ⟨sq.lift PUnit.unit, ConcreteCategory.congr_hom sq.fac_right PUnit.unit⟩
  · intro hbij
    have : IsIso f := (isIso_iff_bijective f).mpr hbij
    exact ⟨MorphismProperty.rlp_of_isIso ⊤ f _ trivial,
      MorphismProperty.rlp_of_isIso ⊤ f _ trivial⟩

lemma bot_isSmall {C : Type 1} [Category.{0} C] :
    MorphismProperty.IsSmall.{0} (⊥ : MorphismProperty C) := by
  have h : (⊥ : MorphismProperty C) =
      MorphismProperty.ofHoms (X := fun e : PEmpty.{1} => e.elim)
        (Y := fun e : PEmpty.{1} => e.elim) (fun e => e.elim) := by
    ext A B f; constructor
    · exact False.elim
    · rintro ⟨e⟩; exact e.elim
  rw [h]; infer_instance

lemma K3_tractable : IsTractableModelCategory K3 := by
  refine ⟨inferInstance, ?_⟩
  let I3 : MorphismProperty K3 :=
    MorphismProperty.ofHoms (X := fun b : Bool => if b then PEmpty else Bool)
      (Y := fun _ => PUnit) (fun b => match b with
        | true => (↾fun (e : PEmpty) => e.elim : PEmpty ⟶ PUnit)
        | false => (↾fun (_ : Bool) => PUnit.unit : Bool ⟶ PUnit))
  refine ⟨I3, ⊥, inferInstance, bot_isSmall, ?_, ?_, ?_, ?_⟩
  · ext X Y f
    constructor
    · intro hf
      refine ⟨K3_fib f, (K3_we_iff f).mpr ((type_rlp_pair_iff f).mp ⟨?_, ?_⟩)⟩
      · exact hf _ ⟨true⟩
      · exact hf _ ⟨false⟩
    · rintro ⟨_, hwe⟩ A B g hg
      have : IsIso f := (K3_we_iff f).mp hwe
      exact MorphismProperty.rlp_of_isIso ⊤ f g trivial
  · ext X Y f
    exact ⟨fun _ => K3_fib f, fun _ _ _ _ h => False.elim h⟩
  · intro A B f _
    exact (cofibration_iff _).mpr (K3_cof _)
  · intro A B f hf; exact False.elim hf

lemma K3_combinatorial : IsCombinatorialModelCategory K3 :=
  let ⟨hlp, I, J, hI, hJ, hIr, hJr, _, _⟩ := K3_tractable
  ⟨hlp, I, J, hI, hJ, hIr, hJr⟩

lemma K3_allFibrant : AllObjectsFibrant K3 := fun _ => (fibration_iff _).mpr (K3_fib _)

lemma K3_leftProper : IsLeftProper K3 := by
  intro A B C D i f g j _ hf hpo
  have : IsIso f := (K3_we_iff f).mp ((weakEquivalence_iff f).mp hf)
  have h : IsIso g := hpo.flip.isIso_inr_of_isIso
  exact (weakEquivalence_iff g).mpr ((K3_we_iff g).mpr h)

noncomputable def K3_simplicial : SimplicialModelStructure K3 :=
  mkDiscreteSimplicialModelStructure K3 (fun {A B X Y} i p _ _ hwe f g hcomm => by
    rcases hwe with hi | hp
    · have : IsIso i := (K3_we_iff i).mp ((weakEquivalence_iff i).mp hi)
      refine ⟨inv i ≫ f, ⟨by simp, ?_⟩, fun l ⟨hl1, _⟩ => by rw [← hl1, IsIso.inv_hom_id_assoc]⟩
      rw [Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
    · have : IsIso p := (K3_we_iff p).mp ((weakEquivalence_iff p).mp hp)
      refine ⟨g ≫ inv p, ⟨?_, by simp⟩, fun l ⟨_, hl2⟩ => by rw [← hl2, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]⟩
      rw [← Category.assoc, hcomm, Category.assoc, IsIso.hom_inv_id, Category.comp_id])

/-- `K₁ = (Discrete (Fin 2))ᵒᵖ ⥤ Type 0`. -/
abbrev K1 : Type 1 := (Discrete (Fin 2))ᵒᵖ ⥤ Type 0

def K1.mk (X Y : Type 0) : K1 where
  obj i := match i.unop.as with
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => Y
  map {i j} f := by
    have h : i = j := by
      cases i with | op i => cases j with | op j =>
        congr 1; exact Discrete.ext (Discrete.eq_of_hom f.unop).symm
    subst h
    exact 𝟙 _
  map_id _ := rfl
  map_comp {i j k} f g := by
    have h1 : i = j := by
      cases i with | op i => cases j with | op j =>
        congr 1; exact Discrete.ext (Discrete.eq_of_hom f.unop).symm
    have h2 : j = k := by
      cases j with | op j => cases k with | op k =>
        congr 1; exact Discrete.ext (Discrete.eq_of_hom g.unop).symm
    subst h1; subst h2
    exact (Category.id_comp _).symm

def K1.homMk {Z₁ Z₂ : K1} (f₀ : Z₁.obj (op ⟨0⟩) ⟶ Z₂.obj (op ⟨0⟩))
    (f₁ : Z₁.obj (op ⟨1⟩) ⟶ Z₂.obj (op ⟨1⟩)) : Z₁ ⟶ Z₂ where
  app i := match i with
    | ⟨⟨⟨0, _⟩⟩⟩ => f₀
    | ⟨⟨⟨1, _⟩⟩⟩ => f₁
  naturality i j u := by
    have h : i = j := by
      cases i with | op i => cases j with | op j =>
        congr 1; exact Discrete.ext (Discrete.eq_of_hom u.unop).symm
    subst h
    have hu : u = 𝟙 i := Subsingleton.elim _ _
    subst hu
    simp

@[simp] lemma K1.homMk_app0 {Z₁ Z₂ : K1} (f₀ : Z₁.obj (op ⟨0⟩) ⟶ Z₂.obj (op ⟨0⟩))
    (f₁ : Z₁.obj (op ⟨1⟩) ⟶ Z₂.obj (op ⟨1⟩)) : (K1.homMk f₀ f₁).app (op ⟨0⟩) = f₀ := rfl

@[simp] lemma K1.homMk_app1 {Z₁ Z₂ : K1} (f₀ : Z₁.obj (op ⟨0⟩) ⟶ Z₂.obj (op ⟨0⟩))
    (f₁ : Z₁.obj (op ⟨1⟩) ⟶ Z₂.obj (op ⟨1⟩)) : (K1.homMk f₀ f₁).app (op ⟨1⟩) = f₁ := rfl

lemma K1.hom_ext {Z₁ Z₂ : K1} {f g : Z₁ ⟶ Z₂}
    (h0 : f.app (op ⟨0⟩) = g.app (op ⟨0⟩)) (h1 : f.app (op ⟨1⟩) = g.app (op ⟨1⟩)) : f = g := by
  ext i x
  rcases i with ⟨⟨⟨_ | _ | k, hk⟩⟩⟩
  · exact ConcreteCategory.congr_hom h0 x
  · exact ConcreteCategory.congr_hom h1 x
  · omega

lemma K1_isIso_iff {Z₁ Z₂ : K1} (f : Z₁ ⟶ Z₂) :
    IsIso f ↔ IsIso (f.app (op ⟨0⟩)) ∧ IsIso (f.app (op ⟨1⟩)) := by
  constructor
  · intro _; exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨_, _⟩
    refine ⟨⟨K1.homMk (inv (f.app (op ⟨0⟩))) (inv (f.app (op ⟨1⟩))), ?_, ?_⟩⟩
    · apply K1.hom_ext <;> simp
    · apply K1.hom_ext <;> simp

noncomputable def K1_lift {A B X Y : K1} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : IsIso (i.app (op ⟨1⟩))) (hp : IsIso (p.app (op ⟨0⟩)))
    (f : A ⟶ X) (g : B ⟶ Y) : B ⟶ X :=
  K1.homMk (g.app (op ⟨0⟩) ≫ inv (p.app (op ⟨0⟩)))
    (inv (i.app (op ⟨1⟩)) ≫ f.app (op ⟨1⟩))

lemma K1_lift_uniq {A B X Y : K1} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : IsIso (i.app (op ⟨1⟩))) (hp : IsIso (p.app (op ⟨0⟩)))
    (f : A ⟶ X) (g : B ⟶ Y) (hcomm : i ≫ g = f ≫ p) :
    (i ≫ K1_lift i p hi hp f g = f ∧ K1_lift i p hi hp f g ≫ p = g) ∧
    ∀ l' : B ⟶ X, i ≫ l' = f ∧ l' ≫ p = g → l' = K1_lift i p hi hp f g := by
  have hc0 : i.app (op ⟨0⟩) ≫ g.app (op ⟨0⟩) = f.app (op ⟨0⟩) ≫ p.app (op ⟨0⟩) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op ⟨0⟩)) hcomm
  have hc1 : i.app (op ⟨1⟩) ≫ g.app (op ⟨1⟩) = f.app (op ⟨1⟩) ≫ p.app (op ⟨1⟩) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op ⟨1⟩)) hcomm
  refine ⟨⟨?_, ?_⟩, fun l' ⟨hl1, hl2⟩ => ?_⟩
  · apply K1.hom_ext
    · simp only [NatTrans.comp_app, K1_lift, K1.homMk_app0, ← Category.assoc, hc0]; simp
    · simp [K1_lift]
  · apply K1.hom_ext
    · simp [K1_lift]
    · simp only [NatTrans.comp_app, K1_lift, K1.homMk_app1, Category.assoc, ← hc1]; simp
  · apply K1.hom_ext
    · have h0 := congrArg (fun φ : B ⟶ Y => φ.app (op ⟨0⟩)) hl2
      simp only [NatTrans.comp_app] at h0
      dsimp [K1_lift]
      rw [← h0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · have h1 := congrArg (fun φ : A ⟶ X => φ.app (op ⟨1⟩)) hl1
      simp only [NatTrans.comp_app] at h1
      dsimp [K1_lift]
      rw [← h1, IsIso.inv_hom_id_assoc]

scoped instance instModelK1 : ModelCategory K1 :=
  let W1 : MorphismProperty K1 :=
    (MorphismProperty.isomorphisms (Type 0)).inverseImage ((evaluation _ _).obj (op ⟨0⟩))
  let C1 : MorphismProperty K1 :=
    (MorphismProperty.isomorphisms (Type 0)).inverseImage ((evaluation _ _).obj (op ⟨1⟩))
  letI : CategoryWithFibrations K1 := ⟨⊤⟩
  letI : CategoryWithCofibrations K1 := ⟨C1⟩
  letI : CategoryWithWeakEquivalences K1 := ⟨W1⟩
  { categoryWithFibrations := inferInstance
    categoryWithCofibrations := inferInstance
    categoryWithWeakEquivalences := inferInstance
    cm2 := (inferInstance : W1.HasTwoOutOfThreeProperty)
    cm3a := (inferInstance : W1.IsStableUnderRetracts)
    cm3b := ⟨fun _ _ => trivial⟩
    cm3c := (inferInstance : C1.IsStableUnderRetracts)
    cm4a := fun i p hi hw _ => by
      have : IsIso i := (K1_isIso_iff i).mpr ⟨(weakEquivalence_iff i).mp hw,
        (cofibration_iff i).mp hi⟩
      infer_instance
    cm4b := fun i p hi _ hp =>
      ⟨fun {f g} sq =>
        let hi' : IsIso (i.app (op ⟨1⟩)) := (cofibration_iff i).mp hi
        let hp' : IsIso (p.app (op ⟨0⟩)) := (weakEquivalence_iff p).mp hp
        let h := (K1_lift_uniq i p hi' hp' f g sq.w.symm).1
        ⟨⟨{ l := K1_lift i p hi' hp' f g, fac_left := h.1, fac_right := h.2 }⟩⟩⟩
    cm5a := ⟨fun f => ⟨{
      Z := _, i := 𝟙 _, p := f, fac := Category.id_comp f,
      hi := ⟨IsIso.id _, IsIso.id _⟩, hp := trivial }⟩⟩
    cm5b := ⟨fun {X Y} f => ⟨{
      Z := K1.mk (Y.obj (op ⟨0⟩)) (X.obj (op ⟨1⟩))
      i := K1.homMk (f.app (op ⟨0⟩)) (𝟙 _)
      p := K1.homMk (𝟙 _) (f.app (op ⟨1⟩))
      fac := by apply K1.hom_ext; exact Category.comp_id _; exact Category.id_comp _
      hi := IsIso.id _
      hp := ⟨trivial, IsIso.id _⟩ }⟩⟩ }

lemma K1_fib {X Y : K1} (f : X ⟶ Y) : fibrations K1 f := trivial
lemma K1_cof_iff {X Y : K1} (f : X ⟶ Y) : cofibrations K1 f ↔ IsIso (f.app (op ⟨1⟩)) := Iff.rfl
lemma K1_we_iff {X Y : K1} (f : X ⟶ Y) : weakEquivalences K1 f ↔ IsIso (f.app (op ⟨0⟩)) := Iff.rfl

def K1_empty (A : Type 0) : K1 := K1.mk A PEmpty

def K1_emptyMap {A B : Type 0} (g : A ⟶ B) : K1_empty A ⟶ K1_empty B :=
  K1.homMk g (𝟙 PEmpty)

def K1_isInitial : IsInitial (K1_empty PEmpty) :=
  IsInitial.ofUniqueHom
    (fun Z => K1.homMk (↾PEmpty.elim) (↾PEmpty.elim))
    (fun Z m => by apply K1.hom_ext <;> (ext e; exact e.elim))

lemma K1_isCofibrant_iff (Z : K1) : IsCofibrant Z ↔ IsEmpty (Z.obj (op ⟨1⟩)) := by
  have hri : (cofibrations K1).RespectsIso := by
    rw [← MorphismProperty.llp_eq_of_wfs (cofibrations K1) (trivialFibrations K1)]
    infer_instance
  rw [isCofibrant_iff_of_isInitial (K1_isInitial.to Z) K1_isInitial, cofibration_iff, K1_cof_iff]
  change IsIso (↾PEmpty.elim : PEmpty ⟶ Z.obj (op ⟨1⟩)) ↔ IsEmpty (Z.obj (op ⟨1⟩))
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨_, hsurj⟩; exact ⟨fun y => (hsurj y).choose.elim⟩
  · intro he; exact ⟨fun a => a.elim, fun y => (he.false y).elim⟩

lemma K1_hasLiftingProperty_iff {A B : Type 0} (g : A ⟶ B) {X Y : K1} (f : X ⟶ Y) :
    HasLiftingProperty (K1_emptyMap g) f ↔ HasLiftingProperty g (f.app (op ⟨0⟩)) := by
  constructor
  · intro h
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have sq' : CommSq (K1.homMk (Z₁ := K1_empty A) u (↾PEmpty.elim))
        (K1_emptyMap g) f (K1.homMk (Z₁ := K1_empty B) v (↾PEmpty.elim)) :=
      ⟨by apply K1.hom_ext; exact sq.w; ext e; exact e.elim⟩
    exact
      { l := sq'.lift.app (op ⟨0⟩)
        fac_left := congrArg (fun φ : K1_empty A ⟶ X => φ.app (op ⟨0⟩)) sq'.fac_left
        fac_right := congrArg (fun φ : K1_empty B ⟶ Y => φ.app (op ⟨0⟩)) sq'.fac_right }
  · intro h
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have sq' : CommSq (show A ⟶ X.obj (op ⟨0⟩) from u.app (op ⟨0⟩)) g (f.app (op ⟨0⟩))
        (show B ⟶ Y.obj (op ⟨0⟩) from v.app (op ⟨0⟩)) :=
      ⟨congrArg (fun φ : K1_empty A ⟶ Y => φ.app (op ⟨0⟩)) sq.w⟩
    exact
      { l := K1.homMk sq'.lift (↾PEmpty.elim)
        fac_left := by apply K1.hom_ext; exact sq'.fac_left; ext e; exact e.elim
        fac_right := by apply K1.hom_ext; exact sq'.fac_right; ext e; exact e.elim }

lemma K1_tractable : IsTractableModelCategory K1 := by
  refine ⟨inferInstance, ?_⟩
  let I1 : MorphismProperty K1 :=
    MorphismProperty.ofHoms
      (X := fun b : Bool => if b then K1_empty PEmpty else K1_empty Bool)
      (Y := fun _ => K1_empty PUnit)
      (fun b => match b with
        | true => K1_emptyMap (↾PEmpty.elim : PEmpty ⟶ PUnit)
        | false => K1_emptyMap (↾fun (_ : Bool) => PUnit.unit : Bool ⟶ PUnit))
  refine ⟨I1, ⊥, inferInstance, bot_isSmall, ?_, ?_, ?_, ?_⟩
  · ext X Y f
    constructor
    · intro hf
      refine ⟨K1_fib f, (K1_we_iff f).mpr ((type_rlp_pair_iff (f.app (op ⟨0⟩))).mp ⟨?_, ?_⟩)⟩
      · exact (K1_hasLiftingProperty_iff (↾PEmpty.elim : PEmpty ⟶ PUnit) f).mp (hf _ ⟨true⟩)
      · exact (K1_hasLiftingProperty_iff (↾fun (_ : Bool) => PUnit.unit) f).mp (hf _ ⟨false⟩)
    · rintro ⟨_, hwe⟩ A B g hg
      have : IsIso (f.app (op ⟨0⟩)) := (K1_we_iff f).mp hwe
      rcases hg with ⟨b⟩
      cases b
      · change HasLiftingProperty (K1_emptyMap (↾fun (_ : Bool) => PUnit.unit)) f
        rw [K1_hasLiftingProperty_iff]
        exact MorphismProperty.rlp_of_isIso ⊤ (f.app (op ⟨0⟩)) _ trivial
      · change HasLiftingProperty (K1_emptyMap (↾PEmpty.elim : PEmpty ⟶ PUnit)) f
        rw [K1_hasLiftingProperty_iff]
        exact MorphismProperty.rlp_of_isIso ⊤ (f.app (op ⟨0⟩)) _ trivial
  · ext X Y f
    exact ⟨fun _ => K1_fib f, fun _ _ _ _ h => False.elim h⟩
  · intro A B f hf
    rcases hf with ⟨b⟩
    cases b <;> (rw [K1_isCofibrant_iff]; exact (inferInstance : IsEmpty PEmpty))
  · intro A B f hf; exact False.elim hf

lemma K1_combinatorial : IsCombinatorialModelCategory K1 :=
  let ⟨hlp, I, J, hI, hJ, hIr, hJr, _, _⟩ := K1_tractable
  ⟨hlp, I, J, hI, hJ, hIr, hJr⟩

lemma K1_allFibrant : AllObjectsFibrant K1 := fun _ => (fibration_iff _).mpr (K1_fib _)

noncomputable def K1_simplicial : SimplicialModelStructure K1 :=
  mkDiscreteSimplicialModelStructure K1 (fun {A B X Y} i p hi _ hwe f g hcomm => by
    rcases hwe with hiw | hpw
    · have : IsIso i := (K1_isIso_iff i).mpr ⟨(K1_we_iff i).mp ((weakEquivalence_iff i).mp hiw),
        (K1_cof_iff i).mp ((cofibration_iff i).mp hi)⟩
      refine ⟨inv i ≫ f, ⟨by simp, ?_⟩, fun l ⟨hl1, _⟩ => by rw [← hl1, IsIso.inv_hom_id_assoc]⟩
      rw [Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
    · have hi' : IsIso (i.app (op ⟨1⟩)) := (K1_cof_iff i).mp ((cofibration_iff i).mp hi)
      have hp' : IsIso (p.app (op ⟨0⟩)) := (K1_we_iff p).mp ((weakEquivalence_iff p).mp hpw)
      have hu := K1_lift_uniq i p hi' hp' f g hcomm
      exact ⟨K1_lift i p hi' hp' f g, hu.1, hu.2⟩)

/-- Small 3-object index category `J2` whose presheaves `J2ᵒᵖ ⥤ Type 0` are triples
`((B ⇉ A), D)`. -/
inductive J2Obj : Type 0 where | b | a | d deriving DecidableEq

def J2Hom (x y : J2Obj) : Type 0 :=
  match x, y with
  | J2Obj.b, J2Obj.b => PUnit
  | J2Obj.a, J2Obj.a => PUnit
  | J2Obj.d, J2Obj.d => PUnit
  | J2Obj.a, J2Obj.b => Bool
  | _, _ => PEmpty

def J2Comp {x y z : J2Obj} (f : J2Hom x y) (g : J2Hom y z) : J2Hom x z :=
  match x, y, z, f, g with
  | J2Obj.b, J2Obj.b, J2Obj.b, _, _ => PUnit.unit
  | J2Obj.a, J2Obj.a, J2Obj.a, _, _ => PUnit.unit
  | J2Obj.d, J2Obj.d, J2Obj.d, _, _ => PUnit.unit
  | J2Obj.a, J2Obj.a, J2Obj.b, _, g => g
  | J2Obj.a, J2Obj.b, J2Obj.b, f, _ => f

instance instCategoryJ2 : Category.{0} J2Obj where
  Hom := J2Hom
  id x := match x with
    | J2Obj.b => PUnit.unit
    | J2Obj.a => PUnit.unit
    | J2Obj.d => PUnit.unit
  comp := J2Comp
  id_comp {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  comp_id {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

abbrev K2 : Type 1 := J2Objᵒᵖ ⥤ Type 0

/-- The two non-identity morphisms `s, t : B ⟶ A` in `J2Objᵒᵖ`. -/
def j2S : op J2Obj.b ⟶ op J2Obj.a := Quiver.Hom.op (show J2Obj.a ⟶ J2Obj.b from false)
def j2T : op J2Obj.b ⟶ op J2Obj.a := Quiver.Hom.op (show J2Obj.a ⟶ J2Obj.b from true)

def K2.mk (B A D : Type 0) (s t : B ⟶ A) : K2 where
  obj x := match x.unop with
    | J2Obj.b => B
    | J2Obj.a => A
    | J2Obj.d => D
  map {x y} f := match x, y, f with
    | ⟨J2Obj.b⟩, ⟨J2Obj.b⟩, _ => 𝟙 B
    | ⟨J2Obj.a⟩, ⟨J2Obj.a⟩, _ => 𝟙 A
    | ⟨J2Obj.d⟩, ⟨J2Obj.d⟩, _ => 𝟙 D
    | ⟨J2Obj.b⟩, ⟨J2Obj.a⟩, ⟨false⟩ => s
    | ⟨J2Obj.b⟩, ⟨J2Obj.a⟩, ⟨true⟩ => t
    | ⟨J2Obj.b⟩, ⟨J2Obj.d⟩, ⟨e⟩ => e.elim
    | ⟨J2Obj.a⟩, ⟨J2Obj.b⟩, ⟨e⟩ => e.elim
    | ⟨J2Obj.a⟩, ⟨J2Obj.d⟩, ⟨e⟩ => e.elim
    | ⟨J2Obj.d⟩, ⟨J2Obj.b⟩, ⟨e⟩ => e.elim
    | ⟨J2Obj.d⟩, ⟨J2Obj.a⟩, ⟨e⟩ => e.elim
  map_id x := by rcases x with ⟨_ | _ | _⟩ <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    rcases f with ⟨f⟩; rcases g with ⟨g⟩
    cases x <;> cases y <;> cases z <;>
      (dsimp only [unop_op] at f g; change J2Hom _ _ at f g; dsimp only [J2Hom] at f g;
       cases f <;> cases g <;> simp [Category.id_comp, Category.comp_id] <;> rfl)

@[simp] lemma K2.mk_map_s (B A D : Type 0) (s t : B ⟶ A) : (K2.mk B A D s t).map j2S = s := rfl
@[simp] lemma K2.mk_map_t (B A D : Type 0) (s t : B ⟶ A) : (K2.mk B A D s t).map j2T = t := rfl

def K2.homMk {X Y : K2}
    (fb : X.obj (op J2Obj.b) ⟶ Y.obj (op J2Obj.b))
    (fa : X.obj (op J2Obj.a) ⟶ Y.obj (op J2Obj.a))
    (fd : X.obj (op J2Obj.d) ⟶ Y.obj (op J2Obj.d))
    (hs : X.map j2S ≫ fa = fb ≫ Y.map j2S)
    (ht : X.map j2T ≫ fa = fb ≫ Y.map j2T) : X ⟶ Y where
  app x := match x with
    | ⟨J2Obj.b⟩ => fb
    | ⟨J2Obj.a⟩ => fa
    | ⟨J2Obj.d⟩ => fd
  naturality x y f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases f with ⟨f⟩
    cases x <;> cases y <;>
      (dsimp only [unop_op] at f; change J2Hom _ _ at f; dsimp only [J2Hom] at f; cases f)
    · change X.map (𝟙 _) ≫ fb = fb ≫ Y.map (𝟙 _); simp
    · exact hs
    · exact ht
    · change X.map (𝟙 _) ≫ fa = fa ≫ Y.map (𝟙 _); simp
    · change X.map (𝟙 _) ≫ fd = fd ≫ Y.map (𝟙 _); simp

@[simp] lemma K2.homMk_b {X Y : K2} (fb fa fd hs ht) :
    (K2.homMk (X := X) (Y := Y) fb fa fd hs ht).app (op J2Obj.b) = fb := rfl
@[simp] lemma K2.homMk_a {X Y : K2} (fb fa fd hs ht) :
    (K2.homMk (X := X) (Y := Y) fb fa fd hs ht).app (op J2Obj.a) = fa := rfl
@[simp] lemma K2.homMk_d {X Y : K2} (fb fa fd hs ht) :
    (K2.homMk (X := X) (Y := Y) fb fa fd hs ht).app (op J2Obj.d) = fd := rfl

lemma K2.hom_ext {X Y : K2} {f g : X ⟶ Y}
    (hb : f.app (op J2Obj.b) = g.app (op J2Obj.b))
    (ha : f.app (op J2Obj.a) = g.app (op J2Obj.a))
    (hd : f.app (op J2Obj.d) = g.app (op J2Obj.d)) : f = g := by
  ext x z
  rcases x with ⟨_ | _ | _⟩
  · exact ConcreteCategory.congr_hom hb z
  · exact ConcreteCategory.congr_hom ha z
  · exact ConcreteCategory.congr_hom hd z

lemma K2_isIso_iff {X Y : K2} (f : X ⟶ Y) :
    IsIso f ↔ IsIso (f.app (op J2Obj.b)) ∧ IsIso (f.app (op J2Obj.a)) ∧
      IsIso (f.app (op J2Obj.d)) := by
  constructor
  · intro _; exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨hb, ha, hd⟩
    refine ⟨⟨K2.homMk (inv (f.app (op J2Obj.b))) (inv (f.app (op J2Obj.a)))
      (inv (f.app (op J2Obj.d))) ?_ ?_, ?_, ?_⟩⟩
    · rw [IsIso.comp_inv_eq, Category.assoc, f.naturality j2S, IsIso.inv_hom_id_assoc]
    · rw [IsIso.comp_inv_eq, Category.assoc, f.naturality j2T, IsIso.inv_hom_id_assoc]
    · apply K2.hom_ext <;> simp
    · apply K2.hom_ext <;> simp

noncomputable def K2_lift {A B X Y : K2} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : IsIso (i.app (op J2Obj.b)) ∧ IsIso (i.app (op J2Obj.d)))
    (hp : IsIso (p.app (op J2Obj.a)))
    (f : A ⟶ X) (g : B ⟶ Y) (hcomm : i ≫ g = f ≫ p) : B ⟶ X :=
  haveI : IsIso (i.app (op J2Obj.b)) := hi.1
  haveI : IsIso (i.app (op J2Obj.d)) := hi.2
  let lb := inv (i.app (op J2Obj.b)) ≫ f.app (op J2Obj.b)
  let la := g.app (op J2Obj.a) ≫ inv (p.app (op J2Obj.a))
  let ld := inv (i.app (op J2Obj.d)) ≫ f.app (op J2Obj.d)
  have hcb : i.app (op J2Obj.b) ≫ g.app (op J2Obj.b) = f.app (op J2Obj.b) ≫ p.app (op J2Obj.b) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op J2Obj.b)) hcomm
  have hnat : ∀ (u : op J2Obj.b ⟶ op J2Obj.a), B.map u ≫ la = lb ≫ X.map u := fun u => by
    rw [← cancel_mono (p.app (op J2Obj.a))]
    calc (B.map u ≫ la) ≫ p.app (op J2Obj.a)
        = B.map u ≫ g.app (op J2Obj.a) := by simp [la]
      _ = g.app (op J2Obj.b) ≫ Y.map u := g.naturality u
      _ = inv (i.app (op J2Obj.b)) ≫ (i.app (op J2Obj.b) ≫ g.app (op J2Obj.b)) ≫ Y.map u := by simp
      _ = inv (i.app (op J2Obj.b)) ≫ (f.app (op J2Obj.b) ≫ p.app (op J2Obj.b)) ≫ Y.map u := by
            rw [hcb]
      _ = lb ≫ p.app (op J2Obj.b) ≫ Y.map u := by simp [lb]
      _ = lb ≫ X.map u ≫ p.app (op J2Obj.a) := by rw [← p.naturality u]
      _ = (lb ≫ X.map u) ≫ p.app (op J2Obj.a) := by simp [lb, Category.assoc]
  K2.homMk lb la ld (hnat j2S) (hnat j2T)

lemma K2_lift_uniq {A B X Y : K2} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : IsIso (i.app (op J2Obj.b)) ∧ IsIso (i.app (op J2Obj.d)))
    (hp : IsIso (p.app (op J2Obj.a)))
    (f : A ⟶ X) (g : B ⟶ Y) (hcomm : i ≫ g = f ≫ p) :
    (i ≫ K2_lift i p hi hp f g hcomm = f ∧ K2_lift i p hi hp f g hcomm ≫ p = g) ∧
    ∀ l' : B ⟶ X, i ≫ l' = f ∧ l' ≫ p = g → l' = K2_lift i p hi hp f g hcomm := by
  have : IsIso (i.app (op J2Obj.b)) := hi.1
  have : IsIso (i.app (op J2Obj.d)) := hi.2
  have hcb : i.app (op J2Obj.b) ≫ g.app (op J2Obj.b) = f.app (op J2Obj.b) ≫ p.app (op J2Obj.b) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op J2Obj.b)) hcomm
  have hca : i.app (op J2Obj.a) ≫ g.app (op J2Obj.a) = f.app (op J2Obj.a) ≫ p.app (op J2Obj.a) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op J2Obj.a)) hcomm
  have hcd : i.app (op J2Obj.d) ≫ g.app (op J2Obj.d) = f.app (op J2Obj.d) ≫ p.app (op J2Obj.d) :=
    congrArg (fun φ : A ⟶ Y => φ.app (op J2Obj.d)) hcomm
  refine ⟨⟨?_, ?_⟩, fun l' ⟨hl1, hl2⟩ => ?_⟩
  · apply K2.hom_ext
    · simp [K2_lift]
    · simp only [NatTrans.comp_app, K2_lift, K2.homMk_a, ← Category.assoc, hca]; simp
    · simp [K2_lift]
  · apply K2.hom_ext
    · simp only [NatTrans.comp_app, K2_lift, K2.homMk_b, Category.assoc, ← hcb]; simp
    · simp [K2_lift]
    · simp only [NatTrans.comp_app, K2_lift, K2.homMk_d, Category.assoc, ← hcd]; simp
  · apply K2.hom_ext
    · have h0 := congrArg (fun φ : A ⟶ X => φ.app (op J2Obj.b)) hl1
      simp only [NatTrans.comp_app] at h0
      dsimp [K2_lift]
      rw [← h0, IsIso.inv_hom_id_assoc]
    · have h0 := congrArg (fun φ : B ⟶ Y => φ.app (op J2Obj.a)) hl2
      simp only [NatTrans.comp_app] at h0
      dsimp [K2_lift]
      rw [← h0, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · have h0 := congrArg (fun φ : A ⟶ X => φ.app (op J2Obj.d)) hl1
      simp only [NatTrans.comp_app] at h0
      dsimp [K2_lift]
      rw [← h0, IsIso.inv_hom_id_assoc]

scoped instance instModelK2 : ModelCategory K2 :=
  let W2 : MorphismProperty K2 :=
    (MorphismProperty.isomorphisms (Type 0)).inverseImage ((evaluation _ _).obj (op J2Obj.a))
  let C2 : MorphismProperty K2 :=
    (MorphismProperty.isomorphisms (Type 0)).inverseImage ((evaluation _ _).obj (op J2Obj.b)) ⊓
    (MorphismProperty.isomorphisms (Type 0)).inverseImage ((evaluation _ _).obj (op J2Obj.d))
  letI : CategoryWithFibrations K2 := ⟨⊤⟩
  letI : CategoryWithCofibrations K2 := ⟨C2⟩
  letI : CategoryWithWeakEquivalences K2 := ⟨W2⟩
  { categoryWithFibrations := inferInstance
    categoryWithCofibrations := inferInstance
    categoryWithWeakEquivalences := inferInstance
    cm2 := (inferInstance : W2.HasTwoOutOfThreeProperty)
    cm3a := (inferInstance : W2.IsStableUnderRetracts)
    cm3b := ⟨fun _ _ => trivial⟩
    cm3c := (inferInstance : C2.IsStableUnderRetracts)
    cm4a := fun i p hi hw _ => by
      have hic := (cofibration_iff i).mp hi
      have : IsIso i := (K2_isIso_iff i).mpr ⟨hic.1, (weakEquivalence_iff i).mp hw, hic.2⟩
      infer_instance
    cm4b := fun i p hi _ hp =>
      ⟨fun {f g} sq =>
        let hi' : IsIso (i.app (op J2Obj.b)) ∧ IsIso (i.app (op J2Obj.d)) :=
          (cofibration_iff i).mp hi
        let hp' : IsIso (p.app (op J2Obj.a)) := (weakEquivalence_iff p).mp hp
        let h := (K2_lift_uniq i p hi' hp' f g sq.w.symm).1
        ⟨⟨{ l := K2_lift i p hi' hp' f g sq.w.symm, fac_left := h.1, fac_right := h.2 }⟩⟩⟩
    cm5a := ⟨fun f => ⟨{
      Z := _, i := 𝟙 _, p := f, fac := Category.id_comp f,
      hi := ⟨⟨IsIso.id _, IsIso.id _⟩, IsIso.id _⟩, hp := trivial }⟩⟩
    cm5b := ⟨fun {X Y} f => ⟨{
      Z := K2.mk (X.obj (op J2Obj.b)) (Y.obj (op J2Obj.a)) (X.obj (op J2Obj.d))
        (X.map j2S ≫ f.app (op J2Obj.a)) (X.map j2T ≫ f.app (op J2Obj.a))
      i := K2.homMk (𝟙 _) (f.app (op J2Obj.a)) (𝟙 _)
        (Category.id_comp (X.map j2S ≫ f.app (op J2Obj.a))).symm
        (Category.id_comp (X.map j2T ≫ f.app (op J2Obj.a))).symm
      p := K2.homMk (f.app (op J2Obj.b)) (𝟙 _) (f.app (op J2Obj.d))
        ((Category.comp_id (X.map j2S ≫ f.app (op J2Obj.a))).trans (f.naturality j2S))
        ((Category.comp_id (X.map j2T ≫ f.app (op J2Obj.a))).trans (f.naturality j2T))
      fac := by
        apply K2.hom_ext
        · exact Category.id_comp _
        · exact Category.comp_id _
        · exact Category.id_comp _
      hi := ⟨IsIso.id _, IsIso.id _⟩
      hp := ⟨trivial, IsIso.id _⟩ }⟩⟩ }

lemma K2_fib {X Y : K2} (f : X ⟶ Y) : fibrations K2 f := trivial
lemma K2_cof_iff {X Y : K2} (f : X ⟶ Y) :
    cofibrations K2 f ↔ IsIso (f.app (op J2Obj.b)) ∧ IsIso (f.app (op J2Obj.d)) := Iff.rfl
lemma K2_we_iff {X Y : K2} (f : X ⟶ Y) :
    weakEquivalences K2 f ↔ IsIso (f.app (op J2Obj.a)) := Iff.rfl

def K2_empty (A : Type 0) : K2 := K2.mk PEmpty A PEmpty (↾PEmpty.elim) (↾PEmpty.elim)

def K2_isInitial : IsInitial (K2_empty PEmpty) :=
  IsInitial.ofUniqueHom
    (fun Z => K2.homMk (↾PEmpty.elim) (↾PEmpty.elim) (↾PEmpty.elim)
      (by ext e; exact e.elim) (by ext e; exact e.elim))
    (fun Z m => by apply K2.hom_ext <;> (ext e; exact e.elim))

lemma K2_isCofibrant_iff (Z : K2) :
    IsCofibrant Z ↔ IsEmpty (Z.obj (op J2Obj.b)) ∧ IsEmpty (Z.obj (op J2Obj.d)) := by
  have hri : (cofibrations K2).RespectsIso := by
    rw [← MorphismProperty.llp_eq_of_wfs (cofibrations K2) (trivialFibrations K2)]
    infer_instance
  rw [isCofibrant_iff_of_isInitial (K2_isInitial.to Z) K2_isInitial, cofibration_iff, K2_cof_iff]
  change (IsIso (↾PEmpty.elim : PEmpty ⟶ Z.obj (op J2Obj.b)) ∧
    IsIso (↾PEmpty.elim : PEmpty ⟶ Z.obj (op J2Obj.d))) ↔ _
  simp only [isIso_iff_bijective]
  constructor
  · rintro ⟨⟨_, hb⟩, ⟨_, hd⟩⟩
    exact ⟨⟨fun y => (hb y).choose.elim⟩, ⟨fun y => (hd y).choose.elim⟩⟩
  · rintro ⟨hb, hd⟩
    exact ⟨⟨fun a => a.elim, fun y => (hb.false y).elim⟩,
      ⟨fun a => a.elim, fun y => (hd.false y).elim⟩⟩

def K2_emptyMap {A B : Type 0} (g : A ⟶ B) : K2_empty A ⟶ K2_empty B :=
  K2.homMk (𝟙 PEmpty) g (𝟙 PEmpty) (by ext e; exact e.elim) (by ext e; exact e.elim)

lemma K2_hasLiftingProperty_iff {A B : Type 0} (g : A ⟶ B) {X Y : K2} (f : X ⟶ Y) :
    HasLiftingProperty (K2_emptyMap g) f ↔ HasLiftingProperty g (f.app (op J2Obj.a)) := by
  constructor
  · intro h
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have sq' : CommSq
        (K2.homMk (X := K2_empty A) (↾PEmpty.elim) u (↾PEmpty.elim)
          (by ext e; exact e.elim) (by ext e; exact e.elim))
        (K2_emptyMap g) f
        (K2.homMk (X := K2_empty B) (↾PEmpty.elim) v (↾PEmpty.elim)
          (by ext e; exact e.elim) (by ext e; exact e.elim)) :=
      ⟨by apply K2.hom_ext; (ext e; exact e.elim); exact sq.w; (ext e; exact e.elim)⟩
    exact
      { l := sq'.lift.app (op J2Obj.a)
        fac_left := congrArg (fun φ : K2_empty A ⟶ X => φ.app (op J2Obj.a)) sq'.fac_left
        fac_right := congrArg (fun φ : K2_empty B ⟶ Y => φ.app (op J2Obj.a)) sq'.fac_right }
  · intro h
    refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
    have sq' : CommSq (show A ⟶ X.obj (op J2Obj.a) from u.app (op J2Obj.a)) g
        (f.app (op J2Obj.a)) (show B ⟶ Y.obj (op J2Obj.a) from v.app (op J2Obj.a)) :=
      ⟨congrArg (fun φ : K2_empty A ⟶ Y => φ.app (op J2Obj.a)) sq.w⟩
    exact
      { l := K2.homMk (↾PEmpty.elim) sq'.lift (↾PEmpty.elim)
          (by ext e; exact e.elim) (by ext e; exact e.elim)
        fac_left := by
          apply K2.hom_ext; (ext e; exact e.elim); exact sq'.fac_left; (ext e; exact e.elim)
        fac_right := by
          apply K2.hom_ext; (ext e; exact e.elim); exact sq'.fac_right; (ext e; exact e.elim) }

lemma K2_tractable : IsTractableModelCategory K2 := by
  refine ⟨inferInstance, ?_⟩
  let I2 : MorphismProperty K2 :=
    MorphismProperty.ofHoms
      (X := fun b : Bool => if b then K2_empty PEmpty else K2_empty Bool)
      (Y := fun _ => K2_empty PUnit)
      (fun b => match b with
        | true => K2_emptyMap (↾PEmpty.elim : PEmpty ⟶ PUnit)
        | false => K2_emptyMap (↾fun (_ : Bool) => PUnit.unit : Bool ⟶ PUnit))
  refine ⟨I2, ⊥, inferInstance, bot_isSmall, ?_, ?_, ?_, ?_⟩
  · ext X Y f
    constructor
    · intro hf
      refine ⟨K2_fib f, (K2_we_iff f).mpr ((type_rlp_pair_iff (f.app (op J2Obj.a))).mp ⟨?_, ?_⟩)⟩
      · exact (K2_hasLiftingProperty_iff (↾PEmpty.elim : PEmpty ⟶ PUnit) f).mp (hf _ ⟨true⟩)
      · exact (K2_hasLiftingProperty_iff (↾fun (_ : Bool) => PUnit.unit) f).mp (hf _ ⟨false⟩)
    · rintro ⟨_, hwe⟩ A B g hg
      have : IsIso (f.app (op J2Obj.a)) := (K2_we_iff f).mp hwe
      rcases hg with ⟨b⟩
      cases b
      · change HasLiftingProperty (K2_emptyMap (↾fun (_ : Bool) => PUnit.unit)) f
        rw [K2_hasLiftingProperty_iff]
        exact MorphismProperty.rlp_of_isIso ⊤ (f.app (op J2Obj.a)) _ trivial
      · change HasLiftingProperty (K2_emptyMap (↾PEmpty.elim : PEmpty ⟶ PUnit)) f
        rw [K2_hasLiftingProperty_iff]
        exact MorphismProperty.rlp_of_isIso ⊤ (f.app (op J2Obj.a)) _ trivial
  · ext X Y f
    exact ⟨fun _ => K2_fib f, fun _ _ _ _ h => False.elim h⟩
  · intro A B f hf
    rcases hf with ⟨b⟩
    cases b
    · rw [K2_isCofibrant_iff]
      exact ⟨(inferInstance : IsEmpty PEmpty), (inferInstance : IsEmpty PEmpty)⟩
    · rw [K2_isCofibrant_iff]
      exact ⟨(inferInstance : IsEmpty PEmpty), (inferInstance : IsEmpty PEmpty)⟩
  · intro A B f hf; exact False.elim hf

lemma K2_combinatorial : IsCombinatorialModelCategory K2 :=
  let ⟨hlp, I, J, hI, hJ, hIr, hJr, _, _⟩ := K2_tractable
  ⟨hlp, I, J, hI, hJ, hIr, hJr⟩

lemma K2_allFibrant : AllObjectsFibrant K2 := fun _ => (fibration_iff _).mpr (K2_fib _)

noncomputable def K2_simplicial : SimplicialModelStructure K2 :=
  mkDiscreteSimplicialModelStructure K2 (fun {A B X Y} i p hi _ hwe f g hcomm => by
    rcases hwe with hiw | hpw
    · have hic := (K2_cof_iff i).mp ((cofibration_iff i).mp hi)
      have : IsIso i := (K2_isIso_iff i).mpr ⟨hic.1,
        (K2_we_iff i).mp ((weakEquivalence_iff i).mp hiw), hic.2⟩
      refine ⟨inv i ≫ f, ⟨by simp, ?_⟩, fun l ⟨hl1, _⟩ => by rw [← hl1, IsIso.inv_hom_id_assoc]⟩
      rw [Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
    · have hi' := (K2_cof_iff i).mp ((cofibration_iff i).mp hi)
      have hp' := (K2_we_iff p).mp ((weakEquivalence_iff p).mp hpw)
      have hu := K2_lift_uniq i p hi' hp' f g hcomm
      exact ⟨K2_lift i p hi' hp' f g hcomm, hu.1, hu.2⟩)

/-! ### Section 3: The zig-zag functors `L₁ ⊣ R₁`, `L₂ ⊣ R₂ ⊣ G₂`, and `F = R₁ ⋙ L₂` -/

/-- Coequalizer of the parallel pair `(s, t) : B ⇉ A` in an object of `K2`. -/
def coeqRel (X : K2) (a₁ a₂ : X.obj (op .a)) : Prop :=
  ∃ b : X.obj (op .b), X.map j2S b = a₁ ∧ X.map j2T b = a₂

def coeqType (X : K2) : Type 0 := Quot (coeqRel X)

def coeqMap {X Y : K2} (f : X ⟶ Y) : coeqType X → coeqType Y :=
  Quot.lift (fun a => Quot.mk _ (f.app (op .a) a)) (by
    rintro a₁ a₂ ⟨b, rfl, rfl⟩
    apply Quot.sound
    exact ⟨f.app (op .b) b,
      (ConcreteCategory.congr_hom (f.naturality j2S) b).symm,
      (ConcreteCategory.congr_hom (f.naturality j2T) b).symm⟩)

def L2 : K2 ⥤ K3 where
  obj X := coeqType X ⊕ X.obj (op .d)
  map f := ↾Sum.map (coeqMap f) (f.app (op .d))
  map_id X := by
    ext x; rcases x with c | d
    · obtain ⟨a, rfl⟩ := Quot.exists_rep c; rfl
    · rfl
  map_comp f g := by
    ext x; rcases x with c | d
    · obtain ⟨a, rfl⟩ := Quot.exists_rep c; rfl
    · rfl

def R2 : K3 ⥤ K2 where
  obj C := K2.mk C C C (𝟙 C) (𝟙 C)
  map h := K2.homMk h h h
    (by change 𝟙 _ ≫ h = h ≫ 𝟙 _; simp) (by change 𝟙 _ ≫ h = h ≫ 𝟙 _; simp)
  map_id C := by apply K2.hom_ext <;> rfl
  map_comp f g := by apply K2.hom_ext <;> rfl

def G2 : K2 ⥤ K3 where
  obj X := { b : X.obj (op .b) // X.map j2S b = X.map j2T b } × X.obj (op .d)
  map f := ↾fun p =>
    (⟨f.app (op .b) p.1.1, by
      have hs := ConcreteCategory.congr_hom (f.naturality j2S) p.1.1
      have ht := ConcreteCategory.congr_hom (f.naturality j2T) p.1.1
      exact hs.symm.trans ((congrArg (f.app (op .a)) p.1.2).trans ht)⟩,
     f.app (op .d) p.2)
  map_id X := by ext p <;> rfl
  map_comp f g := by ext p <;> rfl

def adj2 : L2 ⊣ R2 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X C =>
        { toFun := fun φ =>
            K2.homMk
              (↾fun b => φ (Sum.inl (Quot.mk _ (X.map j2S b))))
              (↾fun a => φ (Sum.inl (Quot.mk _ a)))
              (↾fun d => φ (Sum.inr d))
              (by ext b; rfl)
              (by
                ext b
                change φ (Sum.inl (Quot.mk _ (X.map j2T b))) =
                  φ (Sum.inl (Quot.mk _ (X.map j2S b)))
                exact congrArg (fun q => φ (Sum.inl q)) (Quot.sound ⟨b, rfl, rfl⟩).symm)
          invFun := fun ψ =>
            ↾fun s => match s with
              | Sum.inl c =>
                  Quot.lift (fun a => ψ.app (op .a) a) (by
                    rintro a₁ a₂ ⟨b, rfl, rfl⟩
                    have hs := ConcreteCategory.congr_hom (ψ.naturality j2S) b
                    have ht := ConcreteCategory.congr_hom (ψ.naturality j2T) b
                    exact hs.trans ht.symm) c
              | Sum.inr d => ψ.app (op .d) d
          left_inv := fun φ => by
            ext s; rcases s with c | d
            · obtain ⟨a, rfl⟩ := Quot.exists_rep c; rfl
            · rfl
          right_inv := fun ψ => by
            apply K2.hom_ext
            · ext b; exact ConcreteCategory.congr_hom (ψ.naturality j2S) b
            · rfl
            · rfl }
      homEquiv_naturality_left_symm := fun f ψ => by
        ext s; rcases s with c | d
        · obtain ⟨a, rfl⟩ := Quot.exists_rep c; rfl
        · rfl
      homEquiv_naturality_right := fun φ g => by
        apply K2.hom_ext <;> rfl }

def adjR2 : R2 ⊣ G2 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C X =>
        { toFun := fun φ =>
            ↾fun c =>
              (⟨φ.app (op .b) c, by
                have hs := ConcreteCategory.congr_hom (φ.naturality j2S) c
                have ht := ConcreteCategory.congr_hom (φ.naturality j2T) c
                exact hs.symm.trans ht⟩,
               φ.app (op .d) c)
          invFun := fun ψ =>
            K2.homMk
              (↾fun c => (ψ c).1.1)
              (↾fun c => X.map j2S (ψ c).1.1)
              (↾fun c => (ψ c).2)
              (by ext c; rfl)
              (by ext c; exact (ψ c).1.2)
          left_inv := fun φ => by
            apply K2.hom_ext
            · rfl
            · ext c; exact (ConcreteCategory.congr_hom (φ.naturality j2S) c).symm
            · rfl
          right_inv := fun ψ => by ext c; rfl }
      homEquiv_naturality_left_symm := fun f ψ => by apply K2.hom_ext <;> rfl
      homEquiv_naturality_right := fun φ g => by ext c; rfl }

def R1 : K1 ⥤ K2 where
  obj Z :=
    let X := Z.obj (op ⟨0⟩)
    let Y := Z.obj (op ⟨1⟩)
    K2.mk (X × X × X) (X × X) (Y × Y)
      (↾fun t => (t.1, t.2.1))
      (↾fun t => (t.1, t.2.2))
  map f :=
    let f0 := f.app (op ⟨0⟩)
    let f1 := f.app (op ⟨1⟩)
    K2.homMk
      (↾fun t => (f0 t.1, f0 t.2.1, f0 t.2.2))
      (↾fun p => (f0 p.1, f0 p.2))
      (↾fun q => (f1 q.1, f1 q.2))
      (by ext t; rfl)
      (by ext t; rfl)
  map_id Z := by apply K2.hom_ext <;> rfl
  map_comp f g := by apply K2.hom_ext <;> rfl

def L1 : K2 ⥤ K1 where
  obj W := K1.mk (coeqType W ⊕ W.obj (op .a)) (W.obj (op .d) ⊕ W.obj (op .d))
  map f := K1.homMk
    (↾Sum.map (coeqMap f) (f.app (op .a)))
    (↾Sum.map (f.app (op .d)) (f.app (op .d)))
  map_id W := by
    apply K1.hom_ext
    · ext x; rcases x with c | a
      · obtain ⟨a', rfl⟩ := Quot.exists_rep c; rfl
      · rfl
    · ext x; rcases x with d | d <;> rfl
  map_comp f g := by
    apply K1.hom_ext
    · ext x; rcases x with c | a
      · obtain ⟨a', rfl⟩ := Quot.exists_rep c; rfl
      · rfl
    · ext x; rcases x with d | d <;> rfl

def adj1 : L1 ⊣ R1 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W Z =>
        { toFun := fun φ =>
            let φ0 := φ.app (op ⟨0⟩)
            let φ1 := φ.app (op ⟨1⟩)
            K2.homMk
              (↾fun b => (φ0 (Sum.inl (Quot.mk _ (W.map j2S b))),
                φ0 (Sum.inr (W.map j2S b)), φ0 (Sum.inr (W.map j2T b))))
              (↾fun a => (φ0 (Sum.inl (Quot.mk _ a)), φ0 (Sum.inr a)))
              (↾fun d => (φ1 (Sum.inl d), φ1 (Sum.inr d)))
              (by ext b; rfl)
              (by
                ext b
                apply Prod.ext
                · exact congrArg (fun q => φ0 (Sum.inl q)) (Quot.sound ⟨b, rfl, rfl⟩).symm
                · rfl)
          invFun := fun ψ =>
            K1.homMk
              (↾fun s => match s with
                | Sum.inl c =>
                    Quot.lift (fun a => (ψ.app (op .a) a).1) (by
                      rintro a₁ a₂ ⟨b, rfl, rfl⟩
                      have hs := congrArg Prod.fst
                        (ConcreteCategory.congr_hom (ψ.naturality j2S) b)
                      have ht := congrArg Prod.fst
                        (ConcreteCategory.congr_hom (ψ.naturality j2T) b)
                      exact hs.trans ht.symm) c
                | Sum.inr a => (ψ.app (op .a) a).2)
              (↾fun s => match s with
                | Sum.inl d => (ψ.app (op .d) d).1
                | Sum.inr d => (ψ.app (op .d) d).2)
          left_inv := fun φ => by
            apply K1.hom_ext
            · ext s; rcases s with c | a
              · obtain ⟨a', rfl⟩ := Quot.exists_rep c; rfl
              · rfl
            · ext s; rcases s with d | d <;> rfl
          right_inv := fun ψ => by
            apply K2.hom_ext
            · ext b
              have hs : ψ.app (op .a) (W.map j2S b) =
                  ((ψ.app (op .b) b).1, (ψ.app (op .b) b).2.1) :=
                ConcreteCategory.congr_hom (ψ.naturality j2S) b
              have ht : ψ.app (op .a) (W.map j2T b) =
                  ((ψ.app (op .b) b).1, (ψ.app (op .b) b).2.2) :=
                ConcreteCategory.congr_hom (ψ.naturality j2T) b
              change ((ψ.app (op .a) (W.map j2S b)).1, (ψ.app (op .a) (W.map j2S b)).2,
                (ψ.app (op .a) (W.map j2T b)).2) = ψ.app (op .b) b
              have hs1 := congrArg Prod.fst hs
              have hs2 := congrArg Prod.snd hs
              have ht2 := congrArg Prod.snd ht
              exact Prod.ext hs1 (Prod.ext hs2 ht2)
            · ext a; rfl
            · ext d; rfl }
      homEquiv_naturality_left_symm := fun f ψ => by
        apply K1.hom_ext
        · ext s; rcases s with c | a
          · obtain ⟨a', rfl⟩ := Quot.exists_rep c; rfl
          · rfl
        · ext s; rcases s with d | d <;> rfl
      homEquiv_naturality_right := fun φ g => by
        apply K2.hom_ext <;> rfl }

def F : K1 ⥤ K3 := R1 ⋙ L2

/-! ### Section 4: Verifying every hypothesis of MO 310340 and refuting the conclusion -/

lemma L2_R2_quillenAdj : IsQuillenAdjunction adj2 := by
  refine ⟨fun A B i _ => (cofibration_iff _).mpr (K3_cof _),
    fun A B i hi => ?_,
    fun X Y p _ => (fibration_iff _).mpr (K2_fib _),
    fun X Y p hp => ?_⟩
  · have hic := (K2_cof_iff i).mp hi.1
    have : IsIso i := (K2_isIso_iff i).mpr ⟨hic.1, (K2_we_iff i).mp hi.2, hic.2⟩
    exact ⟨K3_cof _, (K3_we_iff _).mpr inferInstance⟩
  · have : IsIso p := (K3_we_iff p).mp hp.2
    exact ⟨K2_fib _, (K2_we_iff _).mpr (show IsIso p from inferInstance)⟩

lemma L2_R2_quillenEquiv : IsQuillenEquivalence adj2 := by
  refine ⟨L2_R2_quillenAdj, fun {X Y} hXc _ f => ?_⟩
  obtain ⟨hXb, hXd⟩ := (K2_isCofibrant_iff X).mp hXc
  let e : X.obj (op .a) ≃ L2.obj X :=
    { toFun := fun a => Sum.inl (Quot.mk _ a)
      invFun := fun s => match s with
        | Sum.inl c =>
            Quot.lift id (by rintro a₁ a₂ ⟨b, _, _⟩; exact (hXb.false b).elim) c
        | Sum.inr d => (hXd.false d).elim
      left_inv := fun _ => rfl
      right_inv := fun s => by
        rcases s with c | d
        · obtain ⟨a, rfl⟩ := Quot.exists_rep c; rfl
        · exact (hXd.false d).elim }
  have hcomp :
      ((adj2.homEquiv X Y f).app (op .a) : X.obj (op .a) → Y) = (f : L2.obj X → Y) ∘ e := by
    funext a; simp [adj2, e]; rfl
  rw [weakEquivalence_iff, weakEquivalence_iff, K3_we_iff, K2_we_iff,
    isIso_iff_bijective, isIso_iff_bijective, hcomp]
  exact ⟨fun hf => hf.comp e.bijective, fun hfe => by
    have : (f : L2.obj X → Y) = ((f : L2.obj X → Y) ∘ e) ∘ e.symm := by
      funext s; simp
    rw [this]
    exact hfe.comp e.symm.bijective⟩

lemma R2_isLeftAdjoint : R2.IsLeftAdjoint := ⟨G2, ⟨adjR2⟩⟩

lemma R2_reflects_we : ReflectsWeakEquivalences R2 := fun _ _ f hf =>
  (weakEquivalence_iff f).mpr ((K3_we_iff f).mpr ((K2_we_iff (R2.map f)).mp
    ((weakEquivalence_iff _).mp hf)))

lemma prod_self_bijective_iff {X Y : Type 0} (f : X → Y) :
    Function.Bijective (fun p : X × X => (f p.1, f p.2)) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x₁ x₂ hfx
      have := @hinj (x₁, x₁) (x₂, x₂) (by simp [hfx])
      exact congrArg Prod.fst this
    · intro y
      obtain ⟨⟨x₁, x₂⟩, h⟩ := hsurj (y, y)
      exact ⟨x₁, congrArg Prod.fst h⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun p₁ p₂ h => Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h)),
      fun q => ?_⟩
    obtain ⟨x₁, hx₁⟩ := hsurj q.1
    obtain ⟨x₂, hx₂⟩ := hsurj q.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

lemma R1_reflects_we : ReflectsWeakEquivalences R1 := by
  intro X Y f hf
  rw [weakEquivalence_iff, K1_we_iff]
  have hf' : IsIso ((R1.map f).app (op J2Obj.a)) := (K2_we_iff _).mp ((weakEquivalence_iff _).mp hf)
  rw [isIso_iff_bijective] at hf' ⊢
  exact (prod_self_bijective_iff (f.app (op ⟨0⟩))).mp hf'

lemma L1_R1_quillenAdj : IsQuillenAdjunction adj1 := by
  refine ⟨fun A B i hi => ?_, fun A B i hi => ?_,
    fun X Y p _ => (fibration_iff _).mpr (K2_fib _), fun X Y p hp => ?_⟩
  · have : IsIso (i.app (op J2Obj.d)) := ((K2_cof_iff i).mp ((cofibration_iff i).mp hi)).2
    rw [cofibration_iff, K1_cof_iff, isIso_iff_bijective]
    have hd : Function.Bijective (i.app (op J2Obj.d)) := (isIso_iff_bijective _).mp inferInstance
    exact ⟨fun s₁ s₂ h => by
      change Sum.map (i.app (op J2Obj.d)) (i.app (op J2Obj.d)) s₁ =
        Sum.map (i.app (op J2Obj.d)) (i.app (op J2Obj.d)) s₂ at h
      rcases s₁ with d₁ | d₁ <;> rcases s₂ with d₂ | d₂
      · exact congrArg Sum.inl (hd.1 (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (hd.1 (Sum.inr.inj h)),
      fun s => by
        rcases s with d | d
        · obtain ⟨x, rfl⟩ := hd.2 d; exact ⟨Sum.inl x, rfl⟩
        · obtain ⟨x, rfl⟩ := hd.2 d; exact ⟨Sum.inr x, rfl⟩⟩
  · have hic := (K2_cof_iff i).mp hi.1
    have : IsIso i := (K2_isIso_iff i).mpr ⟨hic.1, (K2_we_iff i).mp hi.2, hic.2⟩
    have : IsIso (L1.map i) := inferInstance
    exact ⟨(K1_cof_iff _).mpr inferInstance, (K1_we_iff _).mpr inferInstance⟩
  · have hp0 : Function.Bijective (p.app (op ⟨0⟩)) :=
      (isIso_iff_bijective _).mp ((K1_we_iff p).mp hp.2)
    refine ⟨K2_fib _, (K2_we_iff _).mpr ?_⟩
    rw [isIso_iff_bijective]
    exact (prod_self_bijective_iff _).mpr hp0

lemma F_not_rightAdjoint : ¬ F.IsRightAdjoint := by
  intro hR
  let Ztop : K1 := K1.mk PUnit PUnit
  have hterm : IsTerminal Ztop :=
    IsTerminal.ofUniqueHom
      (fun Z => K1.homMk (↾fun _ => PUnit.unit) (↾fun _ => PUnit.unit))
      (fun Z m => by
        apply K1.hom_ext
        · ext x; cases m.app (op ⟨0⟩) x; rfl
        · ext x; cases m.app (op ⟨1⟩) x; rfl)
  have hFterm : IsTerminal (F.obj Ztop) := hterm.isTerminalObj F
  have hsub : Subsingleton (F.obj Ztop) := by
    refine ⟨fun a b => ?_⟩
    have h1 : (↾fun _ : PUnit => a : PUnit ⟶ F.obj Ztop) = (↾fun _ : PUnit => b) :=
      hFterm.hom_ext _ _
    exact ConcreteCategory.congr_hom h1 PUnit.unit
  have hne : (Sum.inl (Quot.mk _ (PUnit.unit, PUnit.unit)) : F.obj Ztop) ≠
      Sum.inr (PUnit.unit, PUnit.unit) := by
    intro h; cases h
  exact hne (hsub.elim _ _)

lemma F_not_leftAdjoint : ¬ F.IsLeftAdjoint := by
  intro hL
  let Z0 : K1 := K1.mk PEmpty PUnit
  let Z00 : K1 := K1.mk PEmpty Bool
  let inl0 : Z0 ⟶ Z00 := K1.homMk (↾PEmpty.elim) (↾fun _ => false)
  let inr0 : Z0 ⟶ Z00 := K1.homMk (↾PEmpty.elim) (↾fun _ => true)
  have hcop : IsColimit (BinaryCofan.mk inl0 inr0) :=
    BinaryCofan.IsColimit.mk _
      (fun f g => K1.homMk (↾PEmpty.elim)
        (↾fun (b : Bool) => if b then g.app (op ⟨1⟩) PUnit.unit else f.app (op ⟨1⟩) PUnit.unit))
      (fun f g => by apply K1.hom_ext; (ext e; exact e.elim); (ext ⟨⟩; rfl))
      (fun f g => by apply K1.hom_ext; (ext e; exact e.elim); (ext ⟨⟩; rfl))
      (fun f g m hm1 hm2 => by
        apply K1.hom_ext
        · ext e; exact e.elim
        · ext (b : Bool); cases b
          · exact ConcreteCategory.congr_hom (congrArg (fun φ : Z0 ⟶ _ => φ.app (op ⟨1⟩)) hm1)
              PUnit.unit
          · exact ConcreteCategory.congr_hom (congrArg (fun φ : Z0 ⟶ _ => φ.app (op ⟨1⟩)) hm2)
              PUnit.unit)
  have hFcop : IsColimit (BinaryCofan.mk (F.map inl0) (F.map inr0)) :=
    isColimitMapCoconeBinaryCofanEquiv F inl0 inr0 (isColimitOfPreserves F hcop)
  have hsum : IsColimit (BinaryCofan.mk (↾Sum.inl : F.obj Z0 ⟶ F.obj Z0 ⊕ F.obj Z0)
      (↾Sum.inr : F.obj Z0 ⟶ F.obj Z0 ⊕ F.obj Z0)) :=
    BinaryCofan.IsColimit.mk _
      (fun f g => ↾Sum.elim f g)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun f g m hm1 hm2 => by
        ext s; rcases s with x | x
        · exact ConcreteCategory.congr_hom hm1 x
        · exact ConcreteCategory.congr_hom hm2 x)
  let eIso : F.obj Z0 ⊕ F.obj Z0 ≅ F.obj Z00 :=
    IsColimit.coconePointUniqueUpToIso hsum hFcop
  have e0 : F.obj Z0 ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Sum.inr (PUnit.unit, PUnit.unit)
      left_inv := fun s => by
        rcases s with c | ⟨⟨⟩, ⟨⟩⟩
        · obtain ⟨p, rfl⟩ := Quot.exists_rep c; exact p.1.elim
        · rfl
      right_inv := fun ⟨⟩ => rfl }
  have e00 : F.obj Z00 ≃ Bool × Bool :=
    { toFun := fun s => match s with
        | Sum.inl c => Quot.lift (fun p : PEmpty × PEmpty => p.1.elim)
            (fun p _ _ => p.1.elim) c
        | Sum.inr q => q
      invFun := fun q => Sum.inr q
      left_inv := fun s => by
        rcases s with c | q
        · obtain ⟨p, rfl⟩ := Quot.exists_rep c; exact p.1.elim
        · rfl
      right_inv := fun _ => rfl }
  let eFin : PUnit.{1} ⊕ PUnit.{1} ≃ Bool × Bool :=
    (Equiv.sumCongr e0.symm e0.symm).trans ((Iso.toEquiv eIso).trans e00)
  have hcard : Fintype.card (PUnit.{1} ⊕ PUnit.{1}) = Fintype.card (Bool × Bool) :=
    Fintype.card_congr eFin
  norm_num at hcard

/-- Evaluation at `0` on `K1`, `π₁(X, Y) = X`, and cofibrant inclusion `ι₁(X) = (X, ∅)`. -/
def pi1 : K1 ⥤ K3 where
  obj Z := Z.obj (op ⟨0⟩)
  map f := f.app (op ⟨0⟩)

def iota1 : K3 ⥤ K1 where
  obj X := K1.mk X PEmpty
  map f := K1.homMk f (𝟙 PEmpty)
  map_id _ := by apply K1.hom_ext <;> rfl
  map_comp _ _ := by apply K1.hom_ext <;> rfl

/-- For any cofibrant replacement `Q₁` of `K1`, `Q₁.functor ⋙ F` is naturally isomorphic to `π₁`. -/
noncomputable def cofCompFIsoPi1 (Q₁ : CofibrantReplacement K1) :
    Q₁.functor ⋙ F ≅ pi1 := by
  refine NatIso.ofComponents (fun Z => ?_) (fun {Z₁ Z₂} f => ?_)
  · have hQ1_empty : IsEmpty ((Q₁.functor.obj Z).obj (op ⟨1⟩)) :=
      (K1_isCofibrant_iff _).mp (Q₁.isCofibrant Z)
    have hq0 : IsIso ((Q₁.natTrans.app Z).app (op ⟨0⟩)) :=
      (K1_we_iff _).mp (Q₁.isTrivialFibration Z).2
    let eQ : F.obj (Q₁.functor.obj Z) ≃ (Q₁.functor.obj Z).obj (op ⟨0⟩) :=
      { toFun := fun s => match s with
          | Sum.inl c => Quot.lift Prod.fst (by rintro a₁ a₂ ⟨t, rfl, rfl⟩; rfl) c
          | Sum.inr q => (hQ1_empty.false q.1).elim
        invFun := fun x => Sum.inl (Quot.mk _ (x, x))
        left_inv := fun s => by
          rcases s with c | q
          · obtain ⟨p, rfl⟩ := Quot.exists_rep c
            exact congrArg Sum.inl (Quot.sound ⟨(p.1, p.1, p.2), rfl, rfl⟩)
          · exact (hQ1_empty.false q.1).elim
        right_inv := fun _ => rfl }
    exact Equiv.toIso eQ ≪≫ @asIso _ _ _ _ ((Q₁.natTrans.app Z).app (op ⟨0⟩)) hq0
  · ext s
    have hQ1_empty : IsEmpty ((Q₁.functor.obj Z₁).obj (op ⟨1⟩)) :=
      (K1_isCofibrant_iff _).mp (Q₁.isCofibrant Z₁)
    rcases s with c | q
    · obtain ⟨p, rfl⟩ := Quot.exists_rep c
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ : Q₁.functor.obj Z₁ ⟶ Z₂ => φ.app (op ⟨0⟩)) (Q₁.natTrans.naturality f))
        p.1
    · exact (hQ1_empty.false q.1).elim

lemma F_cof_hoEquiv (Q₁ : CofibrantReplacement K1) :
    InducesHoEquivalence (Q₁.functor ⋙ F) := by
  let W₁ := weakEquivalences K1
  let W₃ := weakEquivalences K3
  have hpi1 : W₁.IsInvertedBy (pi1 ⋙ W₃.Q) := fun X Y f hf => by
    have h0 : IsIso (pi1.map f) := (K1_we_iff f).mp hf
    exact Localization.inverts W₃.Q W₃ (pi1.map f) ((K3_we_iff _).mpr h0)
  have hGF : W₁.IsInvertedBy ((Q₁.functor ⋙ F) ⋙ W₃.Q) := fun X Y f hf => by
    have : IsIso ((pi1 ⋙ W₃.Q).map f) := hpi1 f hf
    let e := Functor.isoWhiskerRight (cofCompFIsoPi1 Q₁) W₃.Q
    have hnat : ((Q₁.functor ⋙ F) ⋙ W₃.Q).map f ≫ (e.app Y).hom =
        (e.app X).hom ≫ (pi1 ⋙ W₃.Q).map f := e.hom.naturality f
    have h : ((Q₁.functor ⋙ F) ⋙ W₃.Q).map f =
        (e.app X).hom ≫ (pi1 ⋙ W₃.Q).map f ≫ (e.app Y).inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h]; infer_instance
  have hiota : W₃.IsInvertedBy (iota1 ⋙ W₁.Q) := fun X Y f hf => by
    have : IsIso f := (K3_we_iff f).mp hf
    have : IsIso (iota1.map f) := inferInstance
    exact Localization.inverts W₁.Q W₁ (iota1.map f) ((K1_we_iff _).mpr inferInstance)
  let H : W₁.Localization ⥤ W₃.Localization :=
    Localization.lift ((Q₁.functor ⋙ F) ⋙ W₃.Q) hGF W₁.Q
  let Hinv : W₃.Localization ⥤ W₁.Localization :=
    Localization.lift (iota1 ⋙ W₁.Q) hiota W₃.Q
  have hα : ((Q₁.functor ⋙ F) ⋙ W₃.Q) ⋙ Hinv ≅ W₁.Q := by
    have hcomp1 : ((Q₁.functor ⋙ F) ⋙ W₃.Q) ⋙ Hinv ≅ (Q₁.functor ⋙ F) ⋙ (iota1 ⋙ W₁.Q) :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Q₁.functor ⋙ F) (Localization.fac (iota1 ⋙ W₁.Q) hiota W₃.Q)
    have hcomp2 : (Q₁.functor ⋙ F) ⋙ (iota1 ⋙ W₁.Q) ≅ (pi1 ⋙ iota1) ⋙ W₁.Q :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerRight (cofCompFIsoPi1 Q₁) iota1) W₁.Q
    have hcomp3 : (pi1 ⋙ iota1) ⋙ W₁.Q ≅ W₁.Q := by
      let η : pi1 ⋙ iota1 ⟶ 𝟭 K1 :=
        { app := fun Z => K1.homMk (𝟙 _) (↾PEmpty.elim)
          naturality := fun Z₁ Z₂ f => by
            apply K1.hom_ext
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · ext e; exact e.elim }
      exact NatIso.ofComponents
        (fun Z => @asIso _ _ _ _ (W₁.Q.map (η.app Z))
          (Localization.inverts W₁.Q W₁ (η.app Z) ((K1_we_iff _).mpr (IsIso.id _))))
        (fun f => (Functor.whiskerRight η W₁.Q).naturality f)
    exact hcomp1 ≪≫ hcomp2 ≪≫ hcomp3
  have hβ : (iota1 ⋙ W₁.Q) ⋙ H ≅ W₃.Q := by
    have hcomp1 : (iota1 ⋙ W₁.Q) ⋙ H ≅ iota1 ⋙ ((Q₁.functor ⋙ F) ⋙ W₃.Q) :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft iota1 (Localization.fac ((Q₁.functor ⋙ F) ⋙ W₃.Q) hGF W₁.Q)
    have hcomp2 : iota1 ⋙ ((Q₁.functor ⋙ F) ⋙ W₃.Q) ≅ (iota1 ⋙ pi1) ⋙ W₃.Q :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft iota1 (cofCompFIsoPi1 Q₁)) W₃.Q
    have hcomp3 : (iota1 ⋙ pi1) ⋙ W₃.Q ≅ W₃.Q :=
      Functor.isoWhiskerRight
        (NatIso.ofComponents (fun X => Iso.refl X)
          (fun f => by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp) : iota1 ⋙ pi1 ≅ 𝟭 K3)
        W₃.Q ≪≫ Functor.leftUnitor _
    exact hcomp1 ≪≫ hcomp2 ≪≫ hcomp3
  refine ⟨H, ⟨Localization.fac ((Q₁.functor ⋙ F) ⋙ W₃.Q) hGF W₁.Q⟩, ?_⟩
  exact Localization.isEquivalence W₁.Q W₁ W₃.Q W₃
    ((Q₁.functor ⋙ F) ⋙ W₃.Q) H (iota1 ⋙ W₁.Q) Hinv hα hβ

lemma not_L1_R1_quillenEquiv : ¬ IsQuillenEquivalence adj1 := by
  intro hQE
  let Q : K2 := K2_empty PUnit
  let Z : K1 := K1.mk Bool PEmpty
  have hQcof : IsCofibrant Q := (K2_isCofibrant_iff Q).mpr
    ⟨(inferInstance : IsEmpty PEmpty), (inferInstance : IsEmpty PEmpty)⟩
  have hZfib : IsFibrant Z := K1_allFibrant Z
  let f : L1.obj Q ⟶ Z :=
    K1.homMk
      (↾Sum.elim (fun _ => false) (fun _ => true))
      (↾Sum.elim PEmpty.elim PEmpty.elim)
  have hf_we : WeakEquivalence f := by
    rw [weakEquivalence_iff, K1_we_iff, isIso_iff_bijective]
    constructor
    · intro s₁ s₂ h
      rcases s₁ with c₁ | ⟨⟩ <;> rcases s₂ with c₂ | ⟨⟩
      · obtain ⟨x₁, rfl⟩ := Quot.exists_rep c₁
        obtain ⟨x₂, rfl⟩ := Quot.exists_rep c₂
        cases x₁; cases x₂; rfl
      · change false = true at h; cases h
      · change true = false at h; cases h
      · rfl
    · intro b
      cases b
      · exact ⟨Sum.inl (Quot.mk _ PUnit.unit), rfl⟩
      · exact ⟨Sum.inr PUnit.unit, rfl⟩
  have hadj_we : WeakEquivalence (adj1.homEquiv Q Z f) := (hQE.2 f).mp hf_we
  have hbij : Function.Bijective ((adj1.homEquiv Q Z f).app (op J2Obj.a) : PUnit → Bool × Bool) :=
    (isIso_iff_bijective _).mp ((K2_we_iff _).mp ((weakEquivalence_iff _).mp hadj_we))
  have hcard : Fintype.card PUnit = Fintype.card (Bool × Bool) :=
    Fintype.card_congr (Equiv.ofBijective _ hbij)
  norm_num at hcard

end MO310340Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310340.main) := by
  intro hmain
  open MO310340Proof in
  exact not_L1_R1_quillenEquiv
    (hmain K1 K2 K3 L1 R1 adj1 L2 R2 adj2 F
      K1_combinatorial K2_combinatorial K3_combinatorial
      K1_allFibrant K2_allFibrant K3_allFibrant
      L1_R1_quillenAdj L2_R2_quillenEquiv R2_isLeftAdjoint
      F_not_leftAdjoint F_not_rightAdjoint F_cof_hoEquiv rfl
      R1_reflects_we R2_reflects_we K3_leftProper
      ⟨K1_simplicial⟩ ⟨K2_simplicial⟩ ⟨K3_simplicial⟩
      K1_tractable K2_tractable K3_tractable)
