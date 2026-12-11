import OMAStatements.S_mo_224882
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.Data.Finset.Card

open CategoryTheory

namespace OMA.P_mo_224882

open OMA.S_mo_224882

section BasicHelpers

private lemma atomCtxHom_ext {S : Type} {c d : AtomCtx S} {f g : c ⟶ d}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  subst hfun
  rfl

private lemma nominalHom_ext {S : Type} {X Y : NominalSet S} {f g : X ⟶ Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  subst hfun
  rfl

private lemma nsmul_one {S : Type} (X : NominalSet S) (x : X.carrier) :
    X.action.smul 1 x = x :=
  X.action.one_smul x

private lemma nsmul_mul {S : Type} (X : NominalSet S) (π σ : AtomPerm S) (x : X.carrier) :
    X.action.smul (π * σ) x = X.action.smul π (X.action.smul σ x) :=
  X.action.mul_smul π σ x

private lemma nsmul_inv_smul {S : Type} (X : NominalSet S) (π : AtomPerm S) (x : X.carrier) :
    X.action.smul π⁻¹ (X.action.smul π x) = x := by
  rw [← nsmul_mul, inv_mul_cancel, nsmul_one]

private lemma nsmul_smul_inv {S : Type} (X : NominalSet S) (π : AtomPerm S) (x : X.carrier) :
    X.action.smul π (X.action.smul π⁻¹ x) = x := by
  rw [← nsmul_mul, mul_inv_cancel, nsmul_one]

private lemma nsmul_injective {S : Type} (X : NominalSet S) (π : AtomPerm S) :
    Function.Injective (X.action.smul π) := by
  intro x y h
  calc
    x = X.action.smul π⁻¹ (X.action.smul π x) := (nsmul_inv_smul X π x).symm
    _ = X.action.smul π⁻¹ (X.action.smul π y) := congrArg (X.action.smul π⁻¹) h
    _ = y := nsmul_inv_smul X π y

end BasicHelpers

section AtomicTopology

/-- Right-Ore / pushout-completion property in `AtomCtx S`: any span of sort-preserving
injections completes to a commutative square. -/
private lemma pushout_completion {S : Type} {c d e : AtomCtx S} (f : c ⟶ d) (g : c ⟶ e) :
    ∃ (w : AtomCtx S) (h : d ⟶ w) (k : e ⟶ w), f ≫ h = g ≫ k := by
  classical
  let rem : Finset (Fin e.len) := Finset.univ.filter (fun z => z ∉ Set.range g.toFun)
  let eRem : ↥rem ≃ Fin rem.card := Finset.equivFin rem
  let w : AtomCtx S :=
    ⟨d.len + rem.card,
      fun i => Fin.addCases d.sort (fun j => e.sort (eRem.symm j).1) i⟩
  let h : d ⟶ w :=
    { toFun := Fin.castAdd rem.card
      injective := Fin.castAdd_injective d.len rem.card
      map_sort := fun i => by
        dsimp only [w]
        exact Fin.addCases_left i }
  let kFun : Fin e.len → Fin (d.len + rem.card) := fun z =>
    if hz : z ∈ Set.range g.toFun then
      Fin.castAdd rem.card (f.toFun (Classical.choose hz))
    else
      Fin.natAdd d.len (eRem ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩)
  have hk_inj : Function.Injective kFun := by
    intro z₁ z₂ heq
    dsimp only [kFun] at heq
    split_ifs at heq with h₁ h₂ h₃
    · have hf := Fin.castAdd_injective d.len rem.card heq
      have hc := f.injective hf
      calc
        z₁ = g.toFun (Classical.choose h₁) := (Classical.choose_spec h₁).symm
        _ = g.toFun (Classical.choose h₂) := congrArg g.toFun hc
        _ = z₂ := Classical.choose_spec h₂
    · exfalso
      have hlt : (Fin.castAdd rem.card (f.toFun (Classical.choose h₁))).val < d.len :=
        (f.toFun (Classical.choose h₁)).isLt
      have hge : d.len ≤ (Fin.natAdd d.len
          (eRem ⟨z₂, Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, h₂⟩⟩)).val :=
        Nat.le_add_right d.len _
      have hval := congrArg Fin.val heq
      omega
    · exfalso
      have hge : d.len ≤ (Fin.natAdd d.len
          (eRem ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, h₁⟩⟩)).val :=
        Nat.le_add_right d.len _
      have hlt : (Fin.castAdd rem.card (f.toFun (Classical.choose h₃))).val < d.len :=
        (f.toFun (Classical.choose h₃)).isLt
      have hval := congrArg Fin.val heq
      omega
    · have hn : eRem ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, h₁⟩⟩ =
          eRem ⟨z₂, Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, h₃⟩⟩ :=
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
      have he := eRem.injective hn
      exact congrArg Subtype.val he
  have hk_sort : ∀ z : Fin e.len, w.sort (kFun z) = e.sort z := by
    intro z
    dsimp only [kFun, w]
    split_ifs with hz
    · rw [Fin.addCases_left, f.map_sort, ← g.map_sort, Classical.choose_spec hz]
    · rw [Fin.addCases_right, Equiv.symm_apply_apply]
  let k : e ⟶ w := ⟨kFun, hk_inj, hk_sort⟩
  refine ⟨w, h, k, atomCtxHom_ext fun i => ?_⟩
  change Fin.castAdd rem.card (f.toFun i) = kFun (g.toFun i)
  have hmem : g.toFun i ∈ Set.range g.toFun := ⟨i, rfl⟩
  dsimp only [kFun]
  rw [dif_pos hmem]
  have hi : Classical.choose hmem = i := g.injective (Classical.choose_spec hmem)
  rw [hi]

/-- The atomic Grothendieck topology on `(AtomCtx S)ᵒᵖ`, whose covering sieves are precisely
the nonempty sieves. -/
private def atomicTopology (S : Type) : GrothendieckTopology (AtomCtx S)ᵒᵖ where
  sieves X := {R | ∃ (Y : (AtomCtx S)ᵒᵖ) (f : Y ⟶ X), R.arrows f}
  top_mem' X := ⟨X, 𝟙 X, trivial⟩
  pullback_stable' X Y R f hR := by
    rcases hR with ⟨Z, g, hg⟩
    rcases pushout_completion f.unop g.unop with ⟨w, h, k, hsq⟩
    refine ⟨Opposite.op w, h.op, ?_⟩
    change R.arrows (h.op ≫ f)
    have hsq_op : h.op ≫ f = k.op ≫ g := by
      have : (f.unop ≫ h).op = (g.unop ≫ k).op := congrArg Quiver.Hom.op hsq
      simpa using this
    rw [hsq_op]
    exact R.downward_closed hg k.op
  transitive' X R hR T hT := by
    rcases hR with ⟨Y, f, hf⟩
    rcases hT hf with ⟨Z, g, hg⟩
    exact ⟨Z, g ≫ f, hg⟩

private lemma mem_atomicTopology_iff (S : Type) (X : (AtomCtx S)ᵒᵖ) (R : Sieve X) :
    R ∈ atomicTopology S X ↔ ∃ (Y : (AtomCtx S)ᵒᵖ) (f : Y ⟶ X), R f :=
  Iff.rfl

end AtomicTopology

section EmbeddingsAndPerms

/-- A sort-preserving injection from a finite atom context `c` into the atoms `S × ℕ`. -/
private structure Emb {S : Type} (c : AtomCtx S) where
  toFun : Fin c.len → S × ℕ
  injective : Function.Injective toFun
  map_sort : ∀ i : Fin c.len, (toFun i).1 = c.sort i

private lemma emb_ext {S : Type} {c : AtomCtx S} {α β : Emb c}
    (h : ∀ i, α.toFun i = β.toFun i) : α = β := by
  cases α
  cases β
  have hfun : _ = _ := funext h
  subst hfun
  rfl

/-- Canonical embedding `i ↦ (c.sort i, i.val)` of a context into `S × ℕ`. -/
private def canonEmb {S : Type} (c : AtomCtx S) : Emb c where
  toFun i := (c.sort i, i.val)
  injective _ _ h := Fin.ext (congrArg Prod.snd h)
  map_sort _ := rfl

private def permEmb {S : Type} {c : AtomCtx S} (π : AtomPerm S) (α : Emb c) : Emb c where
  toFun i := (π : Equiv.Perm (S × ℕ)) (α.toFun i)
  injective := π.1.injective.comp α.injective
  map_sort i := (π.2.1 (α.toFun i)).trans (α.map_sort i)

private def compEmb {S : Type} {c d : AtomCtx S} (α : Emb d) (f : c ⟶ d) : Emb c where
  toFun i := α.toFun (f.toFun i)
  injective := α.injective.comp f.injective
  map_sort i := (α.map_sort (f.toFun i)).trans (f.map_sort i)

private lemma permEmb_one {S : Type} {c : AtomCtx S} (α : Emb c) :
    permEmb (1 : AtomPerm S) α = α :=
  emb_ext fun _ => rfl

private lemma permEmb_mul {S : Type} {c : AtomCtx S} (π σ : AtomPerm S) (α : Emb c) :
    permEmb (π * σ) α = permEmb π (permEmb σ α) :=
  emb_ext fun _ => rfl

private lemma permEmb_compEmb {S : Type} {c d : AtomCtx S} (π : AtomPerm S)
    (α : Emb d) (f : c ⟶ d) :
    permEmb π (compEmb α f) = compEmb (permEmb π α) f :=
  emb_ext fun _ => rfl

private lemma compEmb_id {S : Type} {c : AtomCtx S} (α : Emb c) :
    compEmb α (𝟙 c) = α :=
  emb_ext fun _ => rfl

private lemma compEmb_comp {S : Type} {c d e : AtomCtx S} (α : Emb e)
    (f : c ⟶ d) (g : d ⟶ e) :
    compEmb α (f ≫ g) = compEmb (compEmb α g) f :=
  emb_ext fun _ => rfl

/-- Sort-preserving transposition of two atoms of the same sort. -/
private noncomputable def swapPerm {S : Type} (a b : S × ℕ) (h : a.1 = b.1) : AtomPerm S := by
  classical
  refine ⟨Equiv.swap a b, ?_, ?_⟩
  · intro x
    rw [Equiv.swap_apply_def]
    split_ifs with hxa hxb
    · rw [hxa, ← h]
    · rw [hxb, h]
    · rfl
  · refine ((Set.finite_singleton b).insert a).subset fun x hx => ?_
    by_contra hmem
    have hxa : x ≠ a := fun heq => hmem (Or.inl heq)
    have hxb : x ≠ b := fun heq => hmem (Or.inr heq)
    exact hx (Equiv.swap_apply_of_ne_of_ne hxa hxb)

/-- Any two sort-preserving injections `Fin n → S × ℕ` with the same sort profile are related
by a finitely supported sort-preserving permutation. -/
private lemma exists_atomPerm_fin {S : Type} :
    ∀ (n : ℕ) (α β : Fin n → S × ℕ),
      Function.Injective α → Function.Injective β →
      (∀ i, (α i).1 = (β i).1) →
      ∃ π : AtomPerm S, ∀ i, (π : Equiv.Perm (S × ℕ)) (α i) = β i
  | 0, _, _, _, _, _ => ⟨1, fun i => Fin.elim0 i⟩
  | n + 1, α, β, hα, hβ, hsort => by
    classical
    rcases exists_atomPerm_fin n (α ∘ Fin.castSucc) (β ∘ Fin.castSucc)
        (hα.comp (Fin.castSucc_injective n))
        (hβ.comp (Fin.castSucc_injective n))
        (fun j => hsort j.castSucc) with ⟨σ, hσ⟩
    let a : S × ℕ := (σ : Equiv.Perm (S × ℕ)) (α (Fin.last n))
    let b : S × ℕ := β (Fin.last n)
    have hab : a.1 = b.1 := (σ.2.1 (α (Fin.last n))).trans (hsort (Fin.last n))
    refine ⟨swapPerm a b hab * σ, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · change (swapPerm a b hab : Equiv.Perm (S × ℕ)) a = b
      dsimp only [swapPerm]
      exact Equiv.swap_apply_left a b
    · intro j
      change (swapPerm a b hab : Equiv.Perm (S × ℕ))
          ((σ : Equiv.Perm (S × ℕ)) (α j.castSucc)) = β j.castSucc
      have hσj : (σ : Equiv.Perm (S × ℕ)) (α j.castSucc) = β j.castSucc := hσ j
      rw [hσj]
      have hne_a : β j.castSucc ≠ a := by
        intro heq
        have h1 : (σ : Equiv.Perm (S × ℕ)) (α j.castSucc) =
            (σ : Equiv.Perm (S × ℕ)) (α (Fin.last n)) := hσj.trans heq
        exact (Fin.castSucc_ne_last j) (hα (σ.1.injective h1))
      have hne_b : β j.castSucc ≠ b := fun heq =>
        (Fin.castSucc_ne_last j) (hβ heq)
      dsimp only [swapPerm]
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b

private lemma exists_atomPerm_emb {S : Type} {c : AtomCtx S} (α β : Emb c) :
    ∃ π : AtomPerm S, permEmb π α = β := by
  rcases exists_atomPerm_fin c.len α.toFun β.toFun α.injective β.injective
      (fun i => (α.map_sort i).trans (β.map_sort i).symm) with ⟨π, hπ⟩
  exact ⟨π, emb_ext hπ⟩

private noncomputable def finsetCtx {S : Type} (A : Finset (S × ℕ)) : AtomCtx S where
  len := A.card
  sort i := ((Finset.equivFin A).symm i).1.1

private noncomputable def finsetEmb {S : Type} (A : Finset (S × ℕ)) : Emb (finsetCtx A) where
  toFun i := ((Finset.equivFin A).symm i).1
  injective := Subtype.val_injective.comp (Finset.equivFin A).symm.injective
  map_sort _ := rfl

private lemma mem_range_finsetEmb {S : Type} {A : Finset (S × ℕ)} {a : S × ℕ} (ha : a ∈ A) :
    a ∈ Set.range (finsetEmb A).toFun := by
  refine ⟨Finset.equivFin A ⟨a, ha⟩, ?_⟩
  change ((Finset.equivFin A).symm (Finset.equivFin A ⟨a, ha⟩)).1 = a
  rw [Equiv.symm_apply_apply]

private lemma factor_of_range_subset {S : Type} {c d : AtomCtx S} (α : Emb c) (β : Emb d)
    (h : ∀ i, α.toFun i ∈ Set.range β.toFun) :
    ∃ f : c ⟶ d, compEmb β f = α := by
  classical
  let fFun : Fin c.len → Fin d.len := fun i => Classical.choose (h i)
  have hf_spec : ∀ i, β.toFun (fFun i) = α.toFun i := fun i => Classical.choose_spec (h i)
  refine ⟨⟨fFun, ?_, ?_⟩, emb_ext hf_spec⟩
  · intro i j hij
    exact α.injective ((hf_spec i).symm.trans ((congrArg β.toFun hij).trans (hf_spec j)))
  · intro i
    calc
      d.sort (fFun i) = (β.toFun (fFun i)).1 := (β.map_sort (fFun i)).symm
      _ = (α.toFun i).1 := congrArg Prod.fst (hf_spec i)
      _ = c.sort i := α.map_sort i

private lemma common_emb {S : Type} {c₁ c₂ : AtomCtx S} (α₁ : Emb c₁) (α₂ : Emb c₂) :
    ∃ (d : AtomCtx S) (β : Emb d) (f₁ : c₁ ⟶ d) (f₂ : c₂ ⟶ d),
      compEmb β f₁ = α₁ ∧ compEmb β f₂ = α₂ := by
  classical
  let A : Finset (S × ℕ) :=
    Finset.image α₁.toFun Finset.univ ∪ Finset.image α₂.toFun Finset.univ
  have h₁ : ∀ i, α₁.toFun i ∈ Set.range (finsetEmb A).toFun := fun i =>
    mem_range_finsetEmb (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have h₂ : ∀ i, α₂.toFun i ∈ Set.range (finsetEmb A).toFun := fun i =>
    mem_range_finsetEmb (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  rcases factor_of_range_subset α₁ (finsetEmb A) h₁ with ⟨f₁, hf₁⟩
  rcases factor_of_range_subset α₂ (finsetEmb A) h₂ with ⟨f₂, hf₂⟩
  exact ⟨finsetCtx A, finsetEmb A, f₁, f₂, hf₁, hf₂⟩

end EmbeddingsAndPerms

section PresheafHelpers

private abbrev evalP {S : Type} (P : ((AtomCtx S)ᵒᵖ)ᵒᵖ ⥤ Type) (c : AtomCtx S) : Type :=
  P.obj (Opposite.op (Opposite.op c))

private def mapP {S : Type} (P : ((AtomCtx S)ᵒᵖ)ᵒᵖ ⥤ Type) {c d : AtomCtx S} (f : c ⟶ d)
    (x : evalP P c) : evalP P d :=
  P.map f.op.op x

private lemma mapP_id {S : Type} (P : ((AtomCtx S)ᵒᵖ)ᵒᵖ ⥤ Type) (c : AtomCtx S)
    (x : evalP P c) :
    mapP P (𝟙 c) x = x := by
  change P.map (𝟙 (Opposite.op (Opposite.op c))) x = x
  rw [P.map_id]
  rfl

private lemma mapP_comp {S : Type} (P : ((AtomCtx S)ᵒᵖ)ᵒᵖ ⥤ Type) {c d e : AtomCtx S}
    (f : c ⟶ d) (g : d ⟶ e) (x : evalP P c) :
    mapP P (f ≫ g) x = mapP P g (mapP P f x) := by
  change P.map (f.op.op ≫ g.op.op) x = P.map g.op.op (P.map f.op.op x)
  rw [P.map_comp]
  rfl

end PresheafHelpers

section ToSheaf

/-- Element `x` of an `S`-sorted nominal set `X` is supported by the canonical embedding
of context `c`. -/
private def SupportedBy {S : Type} (X : NominalSet S) (c : AtomCtx S) (x : X.carrier) : Prop :=
  ∀ π : AtomPerm S, permEmb π (canonEmb c) = canonEmb c → X.action.smul π x = x

private lemma supportedBy_map {S : Type} (X : NominalSet S) {c d : AtomCtx S} (f : c ⟶ d)
    (π : AtomPerm S) (hπ : permEmb π (canonEmb c) = compEmb (canonEmb d) f)
    {x : X.carrier} (hx : SupportedBy X c x) :
    SupportedBy X d (X.action.smul π x) := by
  intro τ hτ
  have hconj : permEmb (π⁻¹ * τ * π) (canonEmb c) = canonEmb c := by
    rw [permEmb_mul, permEmb_mul, hπ, permEmb_compEmb, hτ, ← hπ, ← permEmb_mul,
      inv_mul_cancel, permEmb_one]
  have hfix := hx (π⁻¹ * τ * π) hconj
  calc
    X.action.smul τ (X.action.smul π x)
        = X.action.smul (π * (π⁻¹ * τ * π)) x := by
          rw [← nsmul_mul]
          congr 1
          simp [mul_assoc]
    _ = X.action.smul π (X.action.smul (π⁻¹ * τ * π) x) := nsmul_mul X _ _ _
    _ = X.action.smul π x := by rw [hfix]

private lemma supportedBy_smul_eq {S : Type} (X : NominalSet S) {c : AtomCtx S}
    {x : X.carrier} (hx : SupportedBy X c x) {π σ : AtomPerm S}
    (h : permEmb π (canonEmb c) = permEmb σ (canonEmb c)) :
    X.action.smul π x = X.action.smul σ x := by
  have hinv : permEmb (σ⁻¹ * π) (canonEmb c) = canonEmb c := by
    rw [permEmb_mul, h, ← permEmb_mul, inv_mul_cancel, permEmb_one]
  have hfix := hx (σ⁻¹ * π) hinv
  calc
    X.action.smul π x = X.action.smul (σ * (σ⁻¹ * π)) x := by
      congr 1
      simp
    _ = X.action.smul σ (X.action.smul (σ⁻¹ * π) x) := nsmul_mul X _ _ _
    _ = X.action.smul σ x := by rw [hfix]

private noncomputable def toPresheaf {S : Type} (X : NominalSet S) :
    ((AtomCtx S)ᵒᵖ)ᵒᵖ ⥤ Type where
  obj A := {x : X.carrier // SupportedBy X A.unop.unop x}
  map {A B} f :=
    TypeCat.ofHom fun x =>
      let h := exists_atomPerm_emb (canonEmb A.unop.unop)
        (compEmb (canonEmb B.unop.unop) f.unop.unop)
      ⟨X.action.smul (Classical.choose h) x.1,
        supportedBy_map X f.unop.unop (Classical.choose h) (Classical.choose_spec h) x.2⟩
  map_id A := by
    ext x
    dsimp only [TypeCat.ofHom]
    have h := exists_atomPerm_emb (canonEmb A.unop.unop)
      (compEmb (canonEmb A.unop.unop) (𝟙 A.unop.unop))
    have hspec : permEmb (Classical.choose h) (canonEmb A.unop.unop) =
        permEmb (1 : AtomPerm S) (canonEmb A.unop.unop) :=
      (Classical.choose_spec h).trans ((compEmb_id _).trans (permEmb_one _).symm)
    exact (supportedBy_smul_eq X x.2 hspec).trans (nsmul_one X x.1)
  map_comp {A B C} f g := by
    ext x
    dsimp only [TypeCat.ofHom]
    have hfg := exists_atomPerm_emb (canonEmb A.unop.unop)
      (compEmb (canonEmb C.unop.unop) (f ≫ g).unop.unop)
    have hf := exists_atomPerm_emb (canonEmb A.unop.unop)
      (compEmb (canonEmb B.unop.unop) f.unop.unop)
    have hg := exists_atomPerm_emb (canonEmb B.unop.unop)
      (compEmb (canonEmb C.unop.unop) g.unop.unop)
    have hcomp : permEmb (Classical.choose hfg) (canonEmb A.unop.unop) =
        permEmb (Classical.choose hg * Classical.choose hf) (canonEmb A.unop.unop) := by
      rw [Classical.choose_spec hfg, permEmb_mul, Classical.choose_spec hf,
        permEmb_compEmb, Classical.choose_spec hg, ← compEmb_comp]
      rfl
    exact (supportedBy_smul_eq X x.2 hcomp).trans (nsmul_mul X _ _ _)

private lemma toPresheaf_map_val {S : Type} (X : NominalSet S) {c d : AtomCtx S} (f : c ⟶ d)
    (π : AtomPerm S) (hπ : permEmb π (canonEmb c) = compEmb (canonEmb d) f)
    (x : evalP (toPresheaf X) c) :
    (mapP (toPresheaf X) f x).1 = X.action.smul π x.1 := by
  have h := exists_atomPerm_emb (canonEmb c) (compEmb (canonEmb d) f)
  exact supportedBy_smul_eq X x.2 ((Classical.choose_spec h).trans hπ.symm)

private lemma toPresheaf_map_injective {S : Type} (X : NominalSet S) {c d : AtomCtx S}
    (f : c ⟶ d) : Function.Injective (mapP (toPresheaf X) f) := by
  rcases exists_atomPerm_emb (canonEmb c) (compEmb (canonEmb d) f) with ⟨π, hπ⟩
  intro x y hxy
  apply Subtype.ext
  have hval := congrArg Subtype.val hxy
  rw [toPresheaf_map_val X f π hπ x, toPresheaf_map_val X f π hπ y] at hval
  exact nsmul_injective X π hval

private lemma toPresheaf_isSheaf {S : Type} (X : NominalSet S) :
    Presheaf.IsSheaf (atomicTopology S) (toPresheaf X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro A R hR s hs
  rcases hR with ⟨B, g, hg⟩
  let c : AtomCtx S := A.unop
  let d : AtomCtx S := B.unop
  rcases exists_atomPerm_emb (canonEmb c) (compEmb (canonEmb d) g.unop) with ⟨π, hπ⟩
  let y : evalP (toPresheaf X) d := s g hg
  let x₀ : X.carrier := X.action.smul π⁻¹ y.1
  have hx₀ : SupportedBy X c x₀ := by
    intro τ hτ
    let σ : AtomPerm S := π * τ * π⁻¹
    have hσ_fix : permEmb σ (compEmb (canonEmb d) g.unop) = compEmb (canonEmb d) g.unop := by
      rw [← hπ, ← permEmb_mul]
      have hmul : σ * π = π * τ := by
        dsimp only [σ]
        simp [mul_assoc]
      rw [hmul, permEmb_mul, hτ]
    rcases common_emb (canonEmb d) (permEmb σ (canonEmb d)) with ⟨e, γ, u₁, u₂, hu₁, hu₂⟩
    have hgu : g.unop ≫ u₁ = g.unop ≫ u₂ := by
      apply atomCtxHom_ext
      intro i
      apply γ.injective
      have h1 : γ.toFun (u₁.toFun (g.unop.toFun i)) = (canonEmb d).toFun (g.unop.toFun i) :=
        congrArg (fun E => E.toFun (g.unop.toFun i)) hu₁
      have h2 : γ.toFun (u₂.toFun (g.unop.toFun i)) =
          (permEmb σ (canonEmb d)).toFun (g.unop.toFun i) :=
        congrArg (fun E => E.toFun (g.unop.toFun i)) hu₂
      have h3 : (permEmb σ (canonEmb d)).toFun (g.unop.toFun i) =
          (canonEmb d).toFun (g.unop.toFun i) :=
        congrArg (fun E => E.toFun i) hσ_fix
      exact h1.trans (h3.symm.trans h2.symm)
    have hgu_op : u₁.op ≫ g = u₂.op ≫ g := by
      have := congrArg Quiver.Hom.op hgu
      simpa using this
    have hcompat : mapP (toPresheaf X) u₁ y = mapP (toPresheaf X) u₂ y :=
      hs u₁.op u₂.op hg hg hgu_op
    rcases exists_atomPerm_emb γ (canonEmb e) with ⟨ρ, hρ⟩
    have hρ₁ : permEmb ρ (canonEmb d) = compEmb (canonEmb e) u₁ := by
      rw [← hu₁, permEmb_compEmb, hρ]
    have hρ₂ : permEmb (ρ * σ) (canonEmb d) = compEmb (canonEmb e) u₂ := by
      rw [permEmb_mul, ← hu₂, permEmb_compEmb, hρ]
    have hval := congrArg Subtype.val hcompat
    rw [toPresheaf_map_val X u₁ ρ hρ₁ y, toPresheaf_map_val X u₂ (ρ * σ) hρ₂ y,
      nsmul_mul] at hval
    have hσy : X.action.smul σ y.1 = y.1 := (nsmul_injective X ρ hval).symm
    calc
      X.action.smul τ x₀ = X.action.smul (π⁻¹ * σ) y.1 := by
        dsimp only [x₀, σ]
        rw [← nsmul_mul]
        congr 1
        simp [mul_assoc]
      _ = X.action.smul π⁻¹ (X.action.smul σ y.1) := nsmul_mul X _ _ _
      _ = x₀ := by rw [hσy]
  let t : evalP (toPresheaf X) c := ⟨x₀, hx₀⟩
  have htg : mapP (toPresheaf X) g.unop t = y := by
    apply Subtype.ext
    rw [toPresheaf_map_val X g.unop π hπ t]
    exact nsmul_smul_inv X π y.1
  refine ⟨t, ?_, ?_⟩
  · intro C h hh
    rcases pushout_completion g.unop h.unop with ⟨w, u, v, hsq⟩
    have hsq_op : u.op ≫ g = v.op ≫ h := by
      have := congrArg Quiver.Hom.op hsq
      simpa using this
    have hcompat : mapP (toPresheaf X) u y = mapP (toPresheaf X) v (s h hh) :=
      hs u.op v.op hg hh hsq_op
    apply toPresheaf_map_injective X v
    calc
      mapP (toPresheaf X) v (mapP (toPresheaf X) h.unop t)
          = mapP (toPresheaf X) (h.unop ≫ v) t := (mapP_comp _ _ _ _).symm
      _ = mapP (toPresheaf X) (g.unop ≫ u) t := by rw [hsq]
      _ = mapP (toPresheaf X) u (mapP (toPresheaf X) g.unop t) := mapP_comp _ _ _ _
      _ = mapP (toPresheaf X) u y := by rw [htg]
      _ = mapP (toPresheaf X) v (s h hh) := hcompat
  · intro t' ht'
    apply toPresheaf_map_injective X g.unop
    exact (ht' g hg).trans htg.symm

private noncomputable def toSheaf (S : Type) :
    NominalSet S ⥤ Sheaf (atomicTopology S) Type where
  obj X := ⟨toPresheaf X, toPresheaf_isSheaf X⟩
  map {X Y} φ :=
    ⟨{ app := fun A => TypeCat.ofHom fun x =>
         ⟨φ.toFun x.1, fun π hπ => by
           rw [← φ.map_smul', x.2 π hπ]⟩
       naturality := fun {A B} f => by
         ext x
         apply Subtype.ext
         rcases exists_atomPerm_emb (canonEmb A.unop.unop)
           (compEmb (canonEmb B.unop.unop) f.unop.unop) with ⟨π, hπ⟩
         let y' : evalP (toPresheaf Y) A.unop.unop :=
           ⟨φ.toFun x.1, fun σ hσ => by rw [← φ.map_smul', x.2 σ hσ]⟩
         change φ.toFun (mapP (toPresheaf X) f.unop.unop x).1 =
           (mapP (toPresheaf Y) f.unop.unop y').1
         exact (congrArg φ.toFun (toPresheaf_map_val X f.unop.unop π hπ x)).trans
           ((φ.map_smul' π x.1).trans (toPresheaf_map_val Y f.unop.unop π hπ y').symm) }⟩
  map_id X := by
    apply Sheaf.hom_ext
    ext A x
    rfl
  map_comp f g := by
    apply Sheaf.hom_ext
    ext A x
    rfl

end ToSheaf

section ToNominal

/-- Every restriction map of a sheaf for the atomic topology is injective. -/
private lemma atomicSheaf_map_injective {S : Type} (F : Sheaf (atomicTopology S) Type)
    {c d : AtomCtx S} (f : c ⟶ d) : Function.Injective (mapP F.obj f) := by
  intro x₁ x₂ h
  let R : Sieve (Opposite.op c) := Sieve.generate (Presieve.singleton f.op)
  have hfR : R.arrows f.op :=
    ⟨Opposite.op d, 𝟙 _, f.op, Presieve.singleton.mk, Category.id_comp _⟩
  have hR : R ∈ atomicTopology S (Opposite.op c) := ⟨Opposite.op d, f.op, hfR⟩
  have hsh : Presieve.IsSheafFor F.obj R.arrows :=
    ((isSheaf_iff_isSheaf_of_type (atomicTopology S) F.obj).mp F.property) R hR
  let s : Presieve.FamilyOfElements F.obj R.arrows := fun _ g _ => F.obj.map g.op x₁
  have hs_compat : s.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ h₁ h₂ _ _ hsq
    dsimp only [s]
    have h1 : F.obj.map g₁.op (F.obj.map h₁.op x₁) = F.obj.map (g₁ ≫ h₁).op x₁ := by
      rw [op_comp, F.obj.map_comp]
      rfl
    have h2 : F.obj.map g₂.op (F.obj.map h₂.op x₁) = F.obj.map (g₂ ≫ h₂).op x₁ := by
      rw [op_comp, F.obj.map_comp]
      rfl
    rw [h1, h2, hsq]
  have ham₁ : s.IsAmalgamation x₁ := fun _ _ _ => rfl
  have ham₂ : s.IsAmalgamation x₂ := by
    intro Z g hg
    rcases hg with ⟨W, k, h₀, hh₀, rfl⟩
    cases hh₀
    dsimp only [s]
    have h1 : F.obj.map (k ≫ f.op).op x₂ = F.obj.map k.op (mapP F.obj f x₂) := by
      rw [op_comp, F.obj.map_comp]
      rfl
    have h2 : F.obj.map (k ≫ f.op).op x₁ = F.obj.map k.op (mapP F.obj f x₁) := by
      rw [op_comp, F.obj.map_comp]
      rfl
    rw [h1, h2, h]
  rcases hsh s hs_compat with ⟨t, _, huniq⟩
  exact (huniq x₁ ham₁).trans (huniq x₂ ham₂).symm

private structure NomRaw {S : Type} (F : Sheaf (atomicTopology S) Type) where
  ctx : AtomCtx S
  emb : Emb ctx
  val : evalP F.obj ctx

private def nomRel {S : Type} (F : Sheaf (atomicTopology S) Type) (a b : NomRaw F) : Prop :=
  ∃ (d : AtomCtx S) (β : Emb d) (f₁ : a.ctx ⟶ d) (f₂ : b.ctx ⟶ d),
    compEmb β f₁ = a.emb ∧ compEmb β f₂ = b.emb ∧ mapP F.obj f₁ a.val = mapP F.obj f₂ b.val

private lemma nomRel_equiv {S : Type} (F : Sheaf (atomicTopology S) Type) :
    Equivalence (nomRel F) where
  refl a := ⟨a.ctx, a.emb, 𝟙 _, 𝟙 _, compEmb_id _, compEmb_id _, rfl⟩
  symm := by
    rintro a b ⟨d, β, f₁, f₂, h₁, h₂, hval⟩
    exact ⟨d, β, f₂, f₁, h₂, h₁, hval.symm⟩
  trans := by
    rintro a b c ⟨d, β, f₁, f₂, hf₁, hf₂, hval₁⟩ ⟨d', β', g₁, g₂, hg₁, hg₂, hval₂⟩
    rcases common_emb β β' with ⟨w, γ, h, h', hh, hh'⟩
    have hmid : f₂ ≫ h = g₁ ≫ h' := by
      apply atomCtxHom_ext
      intro i
      apply γ.injective
      have e1 : γ.toFun (h.toFun (f₂.toFun i)) = b.emb.toFun i := by
        have := congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh, hf₂] :
          compEmb γ (f₂ ≫ h) = b.emb)
        exact this
      have e2 : γ.toFun (h'.toFun (g₁.toFun i)) = b.emb.toFun i := by
        have := congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh', hg₁] :
          compEmb γ (g₁ ≫ h') = b.emb)
        exact this
      exact e1.trans e2.symm
    refine ⟨w, γ, f₁ ≫ h, g₂ ≫ h', ?_, ?_, ?_⟩
    · rw [compEmb_comp, hh, hf₁]
    · rw [compEmb_comp, hh', hg₂]
    · calc
        mapP F.obj (f₁ ≫ h) a.val = mapP F.obj h (mapP F.obj f₁ a.val) := mapP_comp _ _ _ _
        _ = mapP F.obj h (mapP F.obj f₂ b.val) := by rw [hval₁]
        _ = mapP F.obj (f₂ ≫ h) b.val := (mapP_comp _ _ _ _).symm
        _ = mapP F.obj (g₁ ≫ h') b.val := by rw [hmid]
        _ = mapP F.obj h' (mapP F.obj g₁ b.val) := mapP_comp _ _ _ _
        _ = mapP F.obj h' (mapP F.obj g₂ c.val) := by rw [hval₂]
        _ = mapP F.obj (g₂ ≫ h') c.val := (mapP_comp _ _ _ _).symm

private def nomSetoid {S : Type} (F : Sheaf (atomicTopology S) Type) : Setoid (NomRaw F) :=
  ⟨nomRel F, nomRel_equiv F⟩

private abbrev NomCarrier {S : Type} (F : Sheaf (atomicTopology S) Type) : Type :=
  Quotient (nomSetoid F)

private lemma nomRel_iff_of_common {S : Type} (F : Sheaf (atomicTopology S) Type)
    {a b : NomRaw F} {d : AtomCtx S} {β : Emb d} {f₁ : a.ctx ⟶ d} {f₂ : b.ctx ⟶ d}
    (hf₁ : compEmb β f₁ = a.emb) (hf₂ : compEmb β f₂ = b.emb) :
    nomRel F a b ↔ mapP F.obj f₁ a.val = mapP F.obj f₂ b.val := by
  constructor
  · rintro ⟨d', β', g₁, g₂, hg₁, hg₂, hval⟩
    rcases common_emb β β' with ⟨w, γ, h, h', hh, hh'⟩
    have heq₁ : f₁ ≫ h = g₁ ≫ h' := by
      apply atomCtxHom_ext
      intro i
      apply γ.injective
      have e1 : γ.toFun (h.toFun (f₁.toFun i)) = a.emb.toFun i :=
        congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh, hf₁] :
          compEmb γ (f₁ ≫ h) = a.emb)
      have e2 : γ.toFun (h'.toFun (g₁.toFun i)) = a.emb.toFun i :=
        congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh', hg₁] :
          compEmb γ (g₁ ≫ h') = a.emb)
      exact e1.trans e2.symm
    have heq₂ : f₂ ≫ h = g₂ ≫ h' := by
      apply atomCtxHom_ext
      intro i
      apply γ.injective
      have e1 : γ.toFun (h.toFun (f₂.toFun i)) = b.emb.toFun i :=
        congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh, hf₂] :
          compEmb γ (f₂ ≫ h) = b.emb)
      have e2 : γ.toFun (h'.toFun (g₂.toFun i)) = b.emb.toFun i :=
        congrArg (fun E => E.toFun i) (by rw [compEmb_comp, hh', hg₂] :
          compEmb γ (g₂ ≫ h') = b.emb)
      exact e1.trans e2.symm
    apply atomicSheaf_map_injective F h
    calc
      mapP F.obj h (mapP F.obj f₁ a.val) = mapP F.obj (f₁ ≫ h) a.val := (mapP_comp _ _ _ _).symm
      _ = mapP F.obj (g₁ ≫ h') a.val := by rw [heq₁]
      _ = mapP F.obj h' (mapP F.obj g₁ a.val) := mapP_comp _ _ _ _
      _ = mapP F.obj h' (mapP F.obj g₂ b.val) := by rw [hval]
      _ = mapP F.obj (g₂ ≫ h') b.val := (mapP_comp _ _ _ _).symm
      _ = mapP F.obj (f₂ ≫ h) b.val := by rw [heq₂]
      _ = mapP F.obj h (mapP F.obj f₂ b.val) := mapP_comp _ _ _ _
  · intro h
    exact ⟨d, β, f₁, f₂, hf₁, hf₂, h⟩

private def nomSmul {S : Type} (F : Sheaf (atomicTopology S) Type)
    (π : AtomPerm S) : NomCarrier F → NomCarrier F :=
  Quotient.lift (fun a => Quotient.mk (nomSetoid F) ⟨a.ctx, permEmb π a.emb, a.val⟩)
    (by
      rintro a b ⟨d, β, f₁, f₂, hf₁, hf₂, hval⟩
      apply Quotient.sound
      exact ⟨d, permEmb π β, f₁, f₂,
        by rw [← permEmb_compEmb, hf₁],
        by rw [← permEmb_compEmb, hf₂], hval⟩)

private def toNominalObj {S : Type} (F : Sheaf (atomicTopology S) Type) : NominalSet S where
  carrier := NomCarrier F
  action :=
    { smul := nomSmul F
      one_smul := fun q => Quotient.inductionOn q fun a => by
        change Quotient.mk (nomSetoid F) ⟨a.ctx, permEmb 1 a.emb, a.val⟩ =
          Quotient.mk (nomSetoid F) a
        rw [permEmb_one]
      mul_smul := fun π σ q => Quotient.inductionOn q fun a => by
        change Quotient.mk (nomSetoid F) ⟨a.ctx, permEmb (π * σ) a.emb, a.val⟩ =
          Quotient.mk (nomSetoid F) ⟨a.ctx, permEmb π (permEmb σ a.emb), a.val⟩
        rw [permEmb_mul] }
  finitely_supported := fun q => Quotient.inductionOn q fun a => by
    classical
    refine ⟨Finset.image a.emb.toFun Finset.univ, fun π hπ => ?_⟩
    change Quotient.mk (nomSetoid F) ⟨a.ctx, permEmb π a.emb, a.val⟩ =
      Quotient.mk (nomSetoid F) a
    have hemp : permEmb π a.emb = a.emb :=
      emb_ext fun i => hπ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [hemp]

private def toNominalMap {S : Type} {F G : Sheaf (atomicTopology S) Type} (η : F ⟶ G) :
    toNominalObj F ⟶ toNominalObj G where
  toFun := Quotient.lift
    (fun a => Quotient.mk (nomSetoid G)
      ⟨a.ctx, a.emb, η.hom.app (Opposite.op (Opposite.op a.ctx)) a.val⟩)
    (by
      rintro a b ⟨d, β, f₁, f₂, hf₁, hf₂, hval⟩
      apply Quotient.sound
      refine ⟨d, β, f₁, f₂, hf₁, hf₂, ?_⟩
      have hn₁ : mapP G.obj f₁ (η.hom.app (Opposite.op (Opposite.op a.ctx)) a.val) =
          η.hom.app (Opposite.op (Opposite.op d)) (mapP F.obj f₁ a.val) :=
        (congrArg (fun k => (ConcreteCategory.hom k).toFun a.val)
          (η.hom.naturality f₁.op.op)).symm
      have hn₂ : mapP G.obj f₂ (η.hom.app (Opposite.op (Opposite.op b.ctx)) b.val) =
          η.hom.app (Opposite.op (Opposite.op d)) (mapP F.obj f₂ b.val) :=
        (congrArg (fun k => (ConcreteCategory.hom k).toFun b.val)
          (η.hom.naturality f₂.op.op)).symm
      rw [hn₁, hn₂, hval])
  map_smul' := fun _ q => Quotient.inductionOn q fun _ => rfl

private def toNominal (S : Type) : Sheaf (atomicTopology S) Type ⥤ NominalSet S where
  obj := toNominalObj
  map := toNominalMap
  map_id _ := nominalHom_ext fun q => Quotient.inductionOn q fun _ => rfl
  map_comp _ _ := nominalHom_ext fun q => Quotient.inductionOn q fun _ => rfl

end ToNominal

section UnitIso

private noncomputable def unitInvRaw {S : Type} (X : NominalSet S)
    (a : NomRaw ((toSheaf S).obj X)) : X.carrier :=
  X.action.smul (Classical.choose (exists_atomPerm_emb (canonEmb a.ctx) a.emb)) a.val.1

private lemma unitInvRaw_eq {S : Type} (X : NominalSet S)
    (a : NomRaw ((toSheaf S).obj X)) (π : AtomPerm S) (hπ : permEmb π (canonEmb a.ctx) = a.emb) :
    unitInvRaw X a = X.action.smul π a.val.1 := by
  have h := exists_atomPerm_emb (canonEmb a.ctx) a.emb
  exact supportedBy_smul_eq X a.val.2 ((Classical.choose_spec h).trans hπ.symm)

private noncomputable def unitInvHom {S : Type} (X : NominalSet S) :
    (toSheaf S ⋙ toNominal S).obj X ⟶ X where
  toFun := Quotient.lift (unitInvRaw X) (by
    rintro a b ⟨d, β, f₁, f₂, hf₁, hf₂, hval⟩
    rcases exists_atomPerm_emb (canonEmb d) β with ⟨ρ, hρ⟩
    rcases exists_atomPerm_emb (canonEmb a.ctx) (compEmb (canonEmb d) f₁) with ⟨σ₁, hσ₁⟩
    rcases exists_atomPerm_emb (canonEmb b.ctx) (compEmb (canonEmb d) f₂) with ⟨σ₂, hσ₂⟩
    have h₁ : permEmb (ρ * σ₁) (canonEmb a.ctx) = a.emb := by
      rw [permEmb_mul, hσ₁, permEmb_compEmb, hρ, hf₁]
    have h₂ : permEmb (ρ * σ₂) (canonEmb b.ctx) = b.emb := by
      rw [permEmb_mul, hσ₂, permEmb_compEmb, hρ, hf₂]
    rw [unitInvRaw_eq X a (ρ * σ₁) h₁, unitInvRaw_eq X b (ρ * σ₂) h₂,
      nsmul_mul, nsmul_mul]
    have hm : (mapP (toPresheaf X) f₁ a.val).1 = (mapP (toPresheaf X) f₂ b.val).1 :=
      congrArg Subtype.val hval
    rw [toPresheaf_map_val X f₁ σ₁ hσ₁ a.val, toPresheaf_map_val X f₂ σ₂ hσ₂ b.val] at hm
    rw [hm])
  map_smul' := fun τ q => Quotient.inductionOn q fun a => by
    rcases exists_atomPerm_emb (canonEmb a.ctx) a.emb with ⟨π, hπ⟩
    have hτπ : permEmb (τ * π) (canonEmb a.ctx) = permEmb τ a.emb := by
      rw [permEmb_mul, hπ]
    change unitInvRaw X ⟨a.ctx, permEmb τ a.emb, a.val⟩ =
      X.action.smul τ (unitInvRaw X a)
    rw [unitInvRaw_eq X ⟨a.ctx, permEmb τ a.emb, a.val⟩ (τ * π) hτπ,
      unitInvRaw_eq X a π hπ, nsmul_mul]

private lemma unitInvHom_injective {S : Type} (X : NominalSet S) :
    Function.Injective (unitInvHom X).toFun := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun a b heq => ?_
  apply Quotient.sound
  rcases common_emb a.emb b.emb with ⟨d, β, f₁, f₂, hf₁, hf₂⟩
  rcases exists_atomPerm_emb (canonEmb d) β with ⟨ρ, hρ⟩
  rcases exists_atomPerm_emb (canonEmb a.ctx) (compEmb (canonEmb d) f₁) with ⟨σ₁, hσ₁⟩
  rcases exists_atomPerm_emb (canonEmb b.ctx) (compEmb (canonEmb d) f₂) with ⟨σ₂, hσ₂⟩
  have h₁ : permEmb (ρ * σ₁) (canonEmb a.ctx) = a.emb := by
    rw [permEmb_mul, hσ₁, permEmb_compEmb, hρ, hf₁]
  have h₂ : permEmb (ρ * σ₂) (canonEmb b.ctx) = b.emb := by
    rw [permEmb_mul, hσ₂, permEmb_compEmb, hρ, hf₂]
  change unitInvRaw X a = unitInvRaw X b at heq
  rw [unitInvRaw_eq X a (ρ * σ₁) h₁, unitInvRaw_eq X b (ρ * σ₂) h₂,
    nsmul_mul, nsmul_mul] at heq
  have hσ := nsmul_injective X ρ heq
  refine ⟨d, β, f₁, f₂, hf₁, hf₂, Subtype.ext ?_⟩
  change (mapP (toPresheaf X) f₁ a.val).1 = (mapP (toPresheaf X) f₂ b.val).1
  rw [toPresheaf_map_val X f₁ σ₁ hσ₁ a.val, toPresheaf_map_val X f₂ σ₂ hσ₂ b.val]
  exact hσ

private noncomputable def unitFwdFun {S : Type} (X : NominalSet S) (x : X.carrier) :
    ((toSheaf S ⋙ toNominal S).obj X).carrier := by
  let hA := X.finitely_supported x
  let A : Finset (S × ℕ) := Classical.choose hA
  let c : AtomCtx S := finsetCtx A
  let α : Emb c := finsetEmb A
  let hπ := exists_atomPerm_emb α (canonEmb c)
  let π : AtomPerm S := Classical.choose hπ
  have hsupp : SupportedBy X c (X.action.smul π x) := by
    intro τ hτ
    have hfixA : ∀ a ∈ A, ((π⁻¹ * τ * π : AtomPerm S) : Equiv.Perm (S × ℕ)) a = a := by
      intro a ha
      rcases mem_range_finsetEmb ha with ⟨i, hi⟩
      rw [← hi]
      have he : permEmb (π⁻¹ * τ * π) α = α := by
        rw [permEmb_mul, permEmb_mul, Classical.choose_spec hπ, hτ,
          ← Classical.choose_spec hπ, ← permEmb_mul, inv_mul_cancel, permEmb_one]
      exact congrArg (fun E => E.toFun i) he
    have hfix := Classical.choose_spec hA (π⁻¹ * τ * π) hfixA
    calc
      X.action.smul τ (X.action.smul π x) = X.action.smul (π * (π⁻¹ * τ * π)) x := by
        rw [← nsmul_mul]
        congr 1
        simp [mul_assoc]
      _ = X.action.smul π (X.action.smul (π⁻¹ * τ * π) x) := nsmul_mul X _ _ _
      _ = X.action.smul π x := by rw [hfix]
  exact Quotient.mk (nomSetoid ((toSheaf S).obj X)) ⟨c, α, ⟨X.action.smul π x, hsupp⟩⟩

private lemma unitInv_fwd {S : Type} (X : NominalSet S) (x : X.carrier) :
    (unitInvHom X).toFun (unitFwdFun X x) = x := by
  dsimp only [unitFwdFun, unitInvHom]
  let hA := X.finitely_supported x
  let A := Classical.choose hA
  let c := finsetCtx A
  let α := finsetEmb A
  let hπ := exists_atomPerm_emb α (canonEmb c)
  let π := Classical.choose hπ
  have hπ_inv : permEmb π⁻¹ (canonEmb c) = α := by
    rw [← Classical.choose_spec hπ, ← permEmb_mul, inv_mul_cancel, permEmb_one]
  change unitInvRaw X ⟨c, α, ⟨X.action.smul π x, _⟩⟩ = x
  rw [unitInvRaw_eq X _ π⁻¹ hπ_inv, nsmul_inv_smul]

private noncomputable def unitFwdHom {S : Type} (X : NominalSet S) :
    X ⟶ (toSheaf S ⋙ toNominal S).obj X where
  toFun := unitFwdFun X
  map_smul' π x := by
    apply unitInvHom_injective X
    rw [unitInv_fwd, (unitInvHom X).map_smul', unitInv_fwd]

private noncomputable def unitInvIso (S : Type) :
    toSheaf S ⋙ toNominal S ≅ 𝟭 (NominalSet S) :=
  NatIso.ofComponents
    (fun X =>
      { hom := unitInvHom X
        inv := unitFwdHom X
        hom_inv_id := nominalHom_ext fun q => by
          apply unitInvHom_injective X
          exact unitInv_fwd X ((unitInvHom X).toFun q)
        inv_hom_id := nominalHom_ext fun x => unitInv_fwd X x })
    (fun {X Y} φ => nominalHom_ext fun q => Quotient.inductionOn q fun a => by
      rcases exists_atomPerm_emb (canonEmb a.ctx) a.emb with ⟨π, hπ⟩
      change unitInvRaw Y ⟨a.ctx, a.emb, ⟨φ.toFun a.val.1, _⟩⟩ =
        φ.toFun (unitInvRaw X a)
      rw [unitInvRaw_eq Y _ π hπ, unitInvRaw_eq X a π hπ, φ.map_smul'])

private noncomputable def unitIso (S : Type) :
    𝟭 (NominalSet S) ≅ toSheaf S ⋙ toNominal S :=
  (unitInvIso S).symm

end UnitIso

section CounitIso

private noncomputable def counitInvApp {S : Type} (F : Sheaf (atomicTopology S) Type)
    (c : AtomCtx S) (x : evalP F.obj c) :
    evalP (toPresheaf ((toNominal S).obj F)) c :=
  ⟨Quotient.mk (nomSetoid F) ⟨c, canonEmb c, x⟩, fun π hπ => by
    change Quotient.mk (nomSetoid F) ⟨c, permEmb π (canonEmb c), x⟩ =
      Quotient.mk (nomSetoid F) ⟨c, canonEmb c, x⟩
    rw [hπ]⟩

private noncomputable def counitInvHom {S : Type} (F : Sheaf (atomicTopology S) Type) :
    F ⟶ (toNominal S ⋙ toSheaf S).obj F :=
  ⟨{ app := fun A => TypeCat.ofHom (counitInvApp F A.unop.unop)
     naturality := fun {A B} f => by
       ext x
       apply Subtype.ext
       rcases exists_atomPerm_emb (canonEmb A.unop.unop)
         (compEmb (canonEmb B.unop.unop) f.unop.unop) with ⟨π, hπ⟩
       change Quotient.mk (nomSetoid F) ⟨B.unop.unop, canonEmb B.unop.unop,
           mapP F.obj f.unop.unop x⟩ =
         (mapP (toPresheaf ((toNominal S).obj F)) f.unop.unop
           (counitInvApp F A.unop.unop x)).1
       rw [toPresheaf_map_val ((toNominal S).obj F) f.unop.unop π hπ]
       change Quotient.mk (nomSetoid F) ⟨B.unop.unop, canonEmb B.unop.unop,
           mapP F.obj f.unop.unop x⟩ =
         Quotient.mk (nomSetoid F) ⟨A.unop.unop, permEmb π (canonEmb A.unop.unop), x⟩
       apply Quotient.sound
       refine ⟨B.unop.unop, canonEmb B.unop.unop, 𝟙 _, f.unop.unop,
         compEmb_id _, hπ.symm, mapP_id _ _ _⟩ }⟩

private lemma counitInvApp_injective {S : Type} (F : Sheaf (atomicTopology S) Type)
    (c : AtomCtx S) : Function.Injective (counitInvApp F c) := by
  intro x₁ x₂ h
  have hq : Quotient.mk (nomSetoid F) ⟨c, canonEmb c, x₁⟩ =
      Quotient.mk (nomSetoid F) ⟨c, canonEmb c, x₂⟩ := congrArg Subtype.val h
  have hrel : nomRel F ⟨c, canonEmb c, x₁⟩ ⟨c, canonEmb c, x₂⟩ := Quotient.exact hq
  have hm := (nomRel_iff_of_common F (compEmb_id (canonEmb c)) (compEmb_id (canonEmb c))).mp hrel
  simpa [mapP_id] using hm

private lemma counitInvApp_surjective {S : Type} (F : Sheaf (atomicTopology S) Type)
    (c : AtomCtx S) : Function.Surjective (counitInvApp F c) := by
  classical
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn q (fun a hq => ?_) hq
  rcases common_emb (canonEmb c) a.emb with ⟨d, β, f, g, hf, hg⟩
  let z : evalP F.obj d := mapP F.obj g a.val
  have hqa : Quotient.mk (nomSetoid F) a = Quotient.mk (nomSetoid F) ⟨d, β, z⟩ := by
    apply Quotient.sound
    exact ⟨d, β, g, 𝟙 d, hg, compEmb_id β, (mapP_id F.obj d z).symm⟩
  have hq_d : SupportedBy ((toNominal S).obj F) c (Quotient.mk (nomSetoid F) ⟨d, β, z⟩) := by
    rw [← hqa]
    exact hq
  have hdesc : ∀ {e : AtomCtx S} (u₁ u₂ : d ⟶ e), f ≫ u₁ = f ≫ u₂ →
      mapP F.obj u₁ z = mapP F.obj u₂ z := by
    intro e u₁ u₂ hfu
    rcases exists_atomPerm_emb β (compEmb (canonEmb e) u₁) with ⟨π₁, hπ₁⟩
    rcases exists_atomPerm_emb β (compEmb (canonEmb e) u₂) with ⟨π₂, hπ₂⟩
    have hτ : permEmb (π₁⁻¹ * π₂) (canonEmb c) = canonEmb c := by
      rw [← hf, permEmb_mul, permEmb_compEmb, hπ₂, ← compEmb_comp, ← hfu,
        compEmb_comp, ← hπ₁, ← permEmb_compEmb, ← permEmb_mul, inv_mul_cancel, permEmb_one]
    have hfix := hq_d (π₁⁻¹ * π₂) hτ
    have hsm : ((toNominal S).obj F).action.smul π₂ (Quotient.mk (nomSetoid F) ⟨d, β, z⟩) =
        ((toNominal S).obj F).action.smul π₁ (Quotient.mk (nomSetoid F) ⟨d, β, z⟩) := by
      calc
        ((toNominal S).obj F).action.smul π₂ (Quotient.mk (nomSetoid F) ⟨d, β, z⟩)
            = ((toNominal S).obj F).action.smul (π₁ * (π₁⁻¹ * π₂))
                (Quotient.mk (nomSetoid F) ⟨d, β, z⟩) := by
              congr 1
              simp
        _ = ((toNominal S).obj F).action.smul π₁
              (((toNominal S).obj F).action.smul (π₁⁻¹ * π₂)
                (Quotient.mk (nomSetoid F) ⟨d, β, z⟩)) :=
              nsmul_mul ((toNominal S).obj F) _ _ _
        _ = ((toNominal S).obj F).action.smul π₁ (Quotient.mk (nomSetoid F) ⟨d, β, z⟩) := by
          rw [hfix]
    change Quotient.mk (nomSetoid F) ⟨d, permEmb π₂ β, z⟩ =
      Quotient.mk (nomSetoid F) ⟨d, permEmb π₁ β, z⟩ at hsm
    rw [hπ₁, hπ₂] at hsm
    have hrel := Quotient.exact hsm
    exact ((nomRel_iff_of_common F (d := e) (β := canonEmb e) (f₁ := u₂) (f₂ := u₁)
      rfl rfl).mp hrel).symm
  let R : Sieve (Opposite.op c) := Sieve.generate (Presieve.singleton f.op)
  have hfR : R.arrows f.op :=
    ⟨Opposite.op d, 𝟙 _, f.op, Presieve.singleton.mk, Category.id_comp _⟩
  have hR : R ∈ atomicTopology S (Opposite.op c) := ⟨Opposite.op d, f.op, hfR⟩
  have hfactor : ∀ {B : (AtomCtx S)ᵒᵖ} (h : B ⟶ Opposite.op c),
      R.arrows h → ∃ u : d ⟶ B.unop, f ≫ u = h.unop := by
    intro B h hh
    rcases hh with ⟨W, k, h₀, hh₀, rfl⟩
    cases hh₀
    exact ⟨k.unop, rfl⟩
  let s : Presieve.FamilyOfElements F.obj R.arrows := fun _ h hh =>
    mapP F.obj (Classical.choose (hfactor h hh)) z
  have hs_val : ∀ {B : (AtomCtx S)ᵒᵖ} (h : B ⟶ Opposite.op c) (hh : R.arrows h)
      (u : d ⟶ B.unop), f ≫ u = h.unop → s h hh = mapP F.obj u z := by
    intro B h hh u hu
    exact hdesc _ u ((Classical.choose_spec (hfactor h hh)).trans hu.symm)
  have hs_compat : s.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ h₁ h₂ hh₁ hh₂ hsq
    let u₁ := Classical.choose (hfactor h₁ hh₁)
    let u₂ := Classical.choose (hfactor h₂ hh₂)
    have hu₁ : f ≫ u₁ = h₁.unop := Classical.choose_spec (hfactor h₁ hh₁)
    have hu₂ : f ≫ u₂ = h₂.unop := Classical.choose_spec (hfactor h₂ hh₂)
    have h1 : F.obj.map g₁.op (s h₁ hh₁) = mapP F.obj (u₁ ≫ g₁.unop) z :=
      (mapP_comp F.obj u₁ g₁.unop z).symm
    have h2 : F.obj.map g₂.op (s h₂ hh₂) = mapP F.obj (u₂ ≫ g₂.unop) z :=
      (mapP_comp F.obj u₂ g₂.unop z).symm
    rw [h1, h2]
    apply hdesc
    calc
      f ≫ (u₁ ≫ g₁.unop) = (f ≫ u₁) ≫ g₁.unop := (Category.assoc _ _ _).symm
      _ = h₁.unop ≫ g₁.unop := by rw [hu₁]
      _ = (g₁ ≫ h₁).unop := rfl
      _ = (g₂ ≫ h₂).unop := congrArg Quiver.Hom.unop hsq
      _ = h₂.unop ≫ g₂.unop := rfl
      _ = (f ≫ u₂) ≫ g₂.unop := by rw [hu₂]
      _ = f ≫ (u₂ ≫ g₂.unop) := Category.assoc _ _ _
  have hsh : Presieve.IsSheafFor F.obj R.arrows :=
    ((isSheaf_iff_isSheaf_of_type (atomicTopology S) F.obj).mp F.property) R hR
  rcases hsh s hs_compat with ⟨x, hx, _⟩
  have hfx : mapP F.obj f x = z := by
    calc
      mapP F.obj f x = s f.op hfR := hx f.op hfR
      _ = mapP F.obj (𝟙 d) z := hs_val f.op hfR (𝟙 d) (Category.comp_id f)
      _ = z := mapP_id F.obj d z
  refine ⟨x, Subtype.ext ?_⟩
  change Quotient.mk (nomSetoid F) ⟨c, canonEmb c, x⟩ = Quotient.mk (nomSetoid F) a
  rw [hqa]
  apply Quotient.sound
  exact ⟨d, β, f, 𝟙 d, hf, compEmb_id β, hfx.trans (mapP_id F.obj d z).symm⟩

private noncomputable def counitFwdHom {S : Type} (F : Sheaf (atomicTopology S) Type) :
    (toNominal S ⋙ toSheaf S).obj F ⟶ F :=
  let eqv := fun (A : ((AtomCtx S)ᵒᵖ)ᵒᵖ) =>
    Equiv.ofBijective (counitInvApp F A.unop.unop)
      ⟨counitInvApp_injective F A.unop.unop, counitInvApp_surjective F A.unop.unop⟩
  ⟨{ app := fun A => TypeCat.ofHom (eqv A).symm
     naturality := fun {A B} f => by
       ext y
       apply counitInvApp_injective F B.unop.unop
       have hnat : counitInvApp F B.unop.unop (F.obj.map f ((eqv A).symm y)) =
           ((toNominal S ⋙ toSheaf S).obj F).obj.map f
             (counitInvApp F A.unop.unop ((eqv A).symm y)) :=
         congrArg (fun k => (ConcreteCategory.hom k).toFun ((eqv A).symm y))
           ((counitInvHom F).hom.naturality f)
       have h1 : counitInvApp F B.unop.unop
           ((eqv B).symm (((toNominal S ⋙ toSheaf S).obj F).obj.map f y)) =
           ((toNominal S ⋙ toSheaf S).obj F).obj.map f y :=
         (eqv B).apply_symm_apply _
       have h2 : counitInvApp F A.unop.unop ((eqv A).symm y) = y :=
         (eqv A).apply_symm_apply y
       change counitInvApp F B.unop.unop
           ((eqv B).symm (((toNominal S ⋙ toSheaf S).obj F).obj.map f y)) =
         counitInvApp F B.unop.unop (F.obj.map f ((eqv A).symm y))
       exact h1.trans
         ((congrArg (((toNominal S ⋙ toSheaf S).obj F).obj.map f) h2.symm).trans hnat.symm) }⟩

private noncomputable def counitInvIso (S : Type) :
    𝟭 (Sheaf (atomicTopology S) Type) ≅ toNominal S ⋙ toSheaf S :=
  NatIso.ofComponents
    (fun F =>
      { hom := counitInvHom F
        inv := counitFwdHom F
        hom_inv_id := by
          apply Sheaf.hom_ext
          ext A x
          exact (Equiv.ofBijective (counitInvApp F A.unop.unop)
            ⟨counitInvApp_injective F A.unop.unop,
              counitInvApp_surjective F A.unop.unop⟩).symm_apply_apply x
        inv_hom_id := by
          apply Sheaf.hom_ext
          ext A y
          exact (Equiv.ofBijective (counitInvApp F A.unop.unop)
            ⟨counitInvApp_injective F A.unop.unop,
              counitInvApp_surjective F A.unop.unop⟩).apply_symm_apply y })
    (fun {F G} η => by
      apply Sheaf.hom_ext
      ext A x
      rfl)

private noncomputable def counitIso (S : Type) :
    toNominal S ⋙ toSheaf S ≅ 𝟭 (Sheaf (atomicTopology S) Type) :=
  (counitInvIso S).symm

end CounitIso

theorem solution :
    ∀ (S : Type),
      ∃ (J : GrothendieckTopology (AtomCtx S)ᵒᵖ),
        (∀ (X : (AtomCtx S)ᵒᵖ) (R : Sieve X),
          R ∈ J X ↔ ∃ (Y : (AtomCtx S)ᵒᵖ) (f : Y ⟶ X), R f) ∧
        Nonempty (NominalSet S ≌ Sheaf J Type) :=
  fun S =>
    ⟨atomicTopology S, mem_atomicTopology_iff S,
      ⟨CategoryTheory.Equivalence.mk (toSheaf S) (toNominal S) (unitIso S) (counitIso S)⟩⟩

end OMA.P_mo_224882

theorem OMA.solution : type_of% @OMA.S_mo_224882.main :=
  OMA.P_mo_224882.solution
