import OMAStatements.S_mo_315566
import Mathlib.LinearAlgebra.Pi

-- Credit: @para1lel

namespace OMA.R_mo_315566_R1

open OMA.S_mo_315566

private lemma summand_trans {A X Y Z : Type} [Ring A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z]
    (hXY : IsDirectSummand A X Y) (hYZ : IsDirectSummand A Y Z) :
    IsDirectSummand A X Z := by
  obtain ⟨i, p, hp⟩ := hXY
  obtain ⟨j, q, hq⟩ := hYZ
  refine ⟨j.comp i, p.comp q, LinearMap.ext fun x => ?_⟩
  change p (q (j (i x))) = x
  rw [show q (j (i x)) = i x from DFunLike.congr_fun hq (i x)]
  exact DFunLike.congr_fun hp x

private lemma summand_of_equiv {A X Y : Type} [Ring A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) :
    IsDirectSummand A X Y :=
  ⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.symm_apply_apply⟩

private lemma summand_pi {A ι : Type} [Ring A] {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)]
    (h : ∀ i, IsDirectSummand A (X i) (Y i)) :
    IsDirectSummand A (∀ i, X i) (∀ i, Y i) := by
  classical
  choose emb ret retraction using h
  refine ⟨LinearMap.pi (fun i => (emb i).comp (LinearMap.proj i)),
    LinearMap.pi (fun i => (ret i).comp (LinearMap.proj i)), LinearMap.ext fun x => ?_⟩
  funext i
  exact DFunLike.congr_fun (retraction i) (x i)

private lemma summand_coordinate {A ι : Type} [Ring A] [DecidableEq ι] (X : ι → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Module A (X i)] (i : ι) :
    IsDirectSummand A (X i) (∀ j, X j) :=
  ⟨LinearMap.single A X i, LinearMap.proj i, LinearMap.proj_comp_single_same A X i⟩

private lemma inAdd_trans {A X Y Z : Type} [Ring A]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] (hXY : InAdd A Y X) (hYZ : InAdd A Z Y) :
    InAdd A Z X := by
  obtain ⟨m, hm⟩ := hXY
  obtain ⟨n, hn⟩ := hYZ
  have hpi : IsDirectSummand A (Fin m → Y) (Fin m → Fin n → Z) :=
    summand_pi (fun _ : Fin m => hn)
  let e : (Fin m → Fin n → Z) ≃ₗ[A] (Fin (Fintype.card (Fin m × Fin n)) → Z) :=
    (LinearEquiv.piCurry (R := A) (fun (_ : Fin m) (_ : Fin n) => Z)).symm.trans
      ((LinearEquiv.funCongrLeft A Z (Equiv.sigmaEquivProd (Fin m) (Fin n))).symm.trans
        (LinearEquiv.funCongrLeft A Z (Fintype.equivFin (Fin m × Fin n)).symm))
  exact ⟨_, summand_trans (summand_trans hm hpi) (summand_of_equiv e)⟩

private lemma coresolution_descends {A T Q : Type} [Ring A]
    [AddCommGroup T] [Module A T] [AddCommGroup Q] [Module A Q]
    (hQ : HasAddCoresolution A Q) (hQT : InAdd A T Q) : HasAddCoresolution A T := by
  obtain ⟨r, K, hK₁, hK₂, U, hU₁, hU₂, i, p, h₀, hlast, hs⟩ := hQ
  exact ⟨r, K, hK₁, hK₂, U, hU₁, hU₂, i, p, h₀, hlast, fun j =>
    ⟨inAdd_trans (hs j).1 hQT, (hs j).2⟩⟩

private lemma match_classes {A : Type} [Ring A] {n m : ℕ} {U : Fin n → Type} {V : Fin m → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    (distinct : ∀ i j, i ≠ j → IsEmpty (U i ≃ₗ[A] U j))
    (complete : ∀ i, ∃ j, Nonempty (U i ≃ₗ[A] V j)) :
    ∃ f : Fin n ↪ Fin m, ∀ i, Nonempty (U i ≃ₗ[A] V (f i)) := by
  classical
  choose f hf using complete
  refine ⟨⟨f, fun {i j} hij => ?_⟩, hf⟩
  by_contra hne
  obtain ⟨ei⟩ := hf i
  obtain ⟨ej⟩ := hf j
  have ej' : U j ≃ₗ[A] V (f i) := hij.symm ▸ ej
  exact (distinct i j hne).false (ei.trans ej'.symm)

private lemma simple_count_unique {A : Type} [Ring A] {n m : ℕ}
    (hn : HasNumSimpleModules A n) (hm : HasNumSimpleModules A m) : n = m := by
  obtain ⟨U, _, _, hU, dU, allU⟩ := hn
  obtain ⟨V, _, _, hV, dV, allV⟩ := hm
  obtain ⟨f, _⟩ := match_classes dU (fun i => allV (U i) (hU i))
  obtain ⟨g, _⟩ := match_classes dV (fun i => allU (V i) (hV i))
  exact le_antisymm (by simpa using Fintype.card_le_of_embedding f)
    (by simpa using Fintype.card_le_of_embedding g)

private lemma equal_count_covers_summands {A T Q : Type} [Ring A]
    [AddCommGroup T] [Module A T] [AddCommGroup Q] [Module A Q] {n : ℕ}
    (hT : HasNumIndecSummands A T n) (hQ : HasNumIndecSummands A Q n)
    (hTQ : IsDirectSummand A T Q) (X : Type) [AddCommGroup X] [Module A X]
    (hX : IsIndecomposable A X) (hXQ : IsDirectSummand A X Q) : IsDirectSummand A X T := by
  obtain ⟨U, _, _, hU, dU, _⟩ := hT
  obtain ⟨V, _, _, _, _, allV⟩ := hQ
  obtain ⟨f, hf⟩ := match_classes dU (fun i => allV (U i) (hU i).1 (summand_trans (hU i).2 hTQ))
  obtain ⟨j, ⟨e⟩⟩ := allV X hX hXQ
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective f.injective j
  obtain ⟨ei⟩ := hf i
  exact summand_trans (summand_of_equiv (e.trans ei.symm)) (hU i).2

private lemma inAdd_of_decomposition {A T Q : Type} [Ring A] [AddCommGroup T] [Module A T]
    [AddCommGroup Q] [Module A Q] {n d : ℕ} {V : Fin d → Type}
    [∀ j, AddCommGroup (V j)] [∀ j, Module A (V j)]
    (hT : HasNumIndecSummands A T n) (hQ : HasNumIndecSummands A Q n)
    (hTQ : IsDirectSummand A T Q) (hV : ∀ j, IsIndecomposable A (V j))
    (e : Q ≃ₗ[A] (∀ j, V j)) : InAdd A T Q := by
  have h : ∀ j, IsDirectSummand A (V j) T := fun j =>
    equal_count_covers_summands hT hQ hTQ (V j) (hV j)
      (summand_trans (summand_coordinate V j) (summand_of_equiv e.symm))
  exact ⟨d, summand_trans (summand_of_equiv e) (summand_pi h)⟩

/-- A finitely generated partial tilting module is a summand of a finitely generated
partial tilting module with an add-coresolution of the regular module. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
    leftGlobalDim A < ⊤ → ∀ (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T],
    IsPartialTilting A T → ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module A Q) (_ : Module.Finite A Q),
      IsDirectSummand A T Q ∧ IsPartialTilting A Q ∧ HasAddCoresolution A Q

/-- The simple-module count equals the indecomposable-summand count for tilting modules. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
    leftGlobalDim A < ⊤ → ∀ (T : Type) [AddCommGroup T] [Module A T] [Module.Finite A T],
    IsPartialTilting A T → HasAddCoresolution A T →
    ∃ n : ℕ, HasNumSimpleModules A n ∧ HasNumIndecSummands A T n

/-- A finitely generated module over a finite-dimensional algebra decomposes as a
finite product of indecomposable modules, with multiplicities. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    (Q : Type) [AddCommGroup Q] [Module A Q] [Module.Finite A Q],
    ∃ (d : ℕ) (V : Fin d → Type) (_ : ∀ j, AddCommGroup (V j)) (_ : ∀ j, Module A (V j)),
      (∀ j, IsIndecomposable A (V j)) ∧ Nonempty (Q ≃ₗ[A] (∀ j, V j))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_315566.main := by
  intro h₁ h₂ h₃ K _ A _ _ _ hdim T _ _ _ hT
  refine ⟨h₂ K A hdim T hT, ?_⟩
  rintro ⟨n, hSimple, hCount⟩
  obtain ⟨Q, _, _, _, hTQ, hPartial, hCoresolution⟩ := h₁ K A hdim T hT
  obtain ⟨m, hSimple', hCount'⟩ := h₂ K A hdim Q hPartial hCoresolution
  have hnm := simple_count_unique hSimple hSimple'
  subst m
  obtain ⟨d, V, _, _, hV, ⟨e⟩⟩ := h₃ K A Q
  exact coresolution_descends hCoresolution (inAdd_of_decomposition hCount hCount' hTQ hV e)

end OMA.R_mo_315566_R1
