import OMAStatements.S_mo_331904
import Mathlib
-- Credit: @pankajarm
-- Freyd-style cardinality argument (Cantor) as in the statement docstring.
open CategoryTheory CategoryTheory.Limits

namespace OMA.X331904

open OMA.S_mo_331904

universe uu vv ww

theorem sub_of_emb {C : Type vv} [Category.{uu} C] [HasCoproducts.{uu} C] (T : Type uu)
    (emb : ∀ X Y : C, (X ⟶ Y) → T) (hemb : ∀ X Y, Function.Injective (emb X Y))
    (X Y : C) : Subsingleton (X ⟶ Y) := by
  classical
  refine ⟨fun f g => ?_⟩
  by_contra hfg
  let Sg : C := ∐ (fun _ : Set T => X)
  let Φ : (Set T → Bool) → T := fun c =>
    emb Sg Y (Sigma.desc (fun j => if c j then f else g))
  have hΦ : Function.Injective Φ := by
    intro c c' h
    have h2 := hemb _ _ h
    funext j
    have h3 := congrArg (fun q => Sigma.ι (fun _ : Set T => X) j ≫ q) h2
    simp only [Sigma.ι_desc] at h3
    cases hc : c j <;> cases hc' : c' j <;> simp_all
  let ψ : Set T → (Set T → Bool) := fun s j => decide (j = s)
  have hψ : Function.Injective ψ := by
    intro s s' h
    have := congrFun h s
    simpa [ψ] using this
  exact Function.cantor_injective (Φ ∘ ψ) (hΦ.comp hψ)

theorem isZero_all {C : Type vv} [Category.{uu} C] [Preadditive C]
    (hs : ∀ X Y : C, Subsingleton (X ⟶ Y)) (X : C) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (Subsingleton.elim _ _)

theorem classif_of (C : Type vv) [Category.{uu} C] [Preadditive C] (T : Type uu)
    (emb : ∀ X Y : C, (X ⟶ Y) → T) (hemb : ∀ X Y, Function.Injective (emb X Y)) :
    Classification C := by
  have key : HasCoproducts.{uu} C → Nonempty C ∧ ∀ X : C, IsZero X := by
    intro hC
    refine ⟨⟨∐ (PEmpty.elim : PEmpty.{uu+1} → C)⟩, ?_⟩
    exact isZero_all (fun X Y => sub_of_emb T emb hemb X Y)
  refine ⟨⟨key, ?_⟩, fun hC => ?_⟩
  · rintro ⟨⟨Z⟩, hz⟩
    intro J
    refine ⟨fun K => ?_⟩
    exact HasColimit.mk
      ⟨⟨Z, { app := fun j => (hz _).to_ _, naturality := fun _ _ _ => (hz _).eq_of_tgt _ _ }⟩,
        { desc := fun s => (hz Z).to_ _,
          fac := fun s j => (hz _).eq_of_src _ _,
          uniq := fun s m _ => (hz Z).eq_of_src _ _ }⟩
  · obtain ⟨_, hz⟩ := key hC
    have hs : ∀ X Y : C, Subsingleton (X ⟶ Y) := fun X Y => ⟨fun a b => (hz X).eq_of_src a b⟩
    refine ⟨fun X I A s _ => ?_, fun G P _ hP => ?_⟩
    · constructor
      · intro p q _
        ext i
        exact Subsingleton.elim _ _
      · intro y
        exact ⟨0, Subsingleton.elim _ _⟩
    · ext X
      simp only [Set.mem_univ, iff_true]
      let A : PEmpty.{uu+1} → C := PEmpty.elim
      refine hP PEmpty A (Cofan.mk X (fun i => i.elim))
        (Cofan.IsColimit.mk _ (fun t => (hz X).to_ _) (fun t i => i.elim)
          (fun t m _ => (hz X).eq_of_src _ _)) (fun i => i.elim)

theorem part1 (C : Type vv) [Category.{uu} C] [Preadditive C] (D : Type ww) [Category.{uu} D]
    (F : C ⥤ D) [F.Faithful] (I : Type uu) (r : I → D)
    (hr : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) : Classification C := by
  choose idx e using hr
  let emb : ∀ X Y : C, (X ⟶ Y) → (Σ i j : I, r i ⟶ r j) := fun X Y f =>
    ⟨idx X, idx Y, (e X).some.hom ≫ F.map f ≫ (e Y).some.inv⟩
  refine classif_of C _ emb (fun X Y f g h => ?_)
  have h1 := sigma_mk_injective h
  have h2 := sigma_mk_injective h1
  simp only [cancel_epi, cancel_mono] at h2
  exact F.map_injective h2

theorem thm (C : Type vv) [Category.{uu} C] [Preadditive C] :
    ∀ (D : Type ww) [Category.{uu} D] (F : C ⥤ D) [F.Faithful],
    (∀ (I : Type uu) (r : I → D),
      (∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) → Classification C) ∧
    (∀ (R : Type uu) [Ring R] (Q : ModuleCat.{uu} R ⥤ D),
      (∀ X : C, ∃ M : ModuleCat.{uu} R, Module.Finite R M ∧
        Nonempty (Q.obj M ≅ F.obj X)) → Classification C) := by
  intro D _ F _
  refine ⟨fun I r hr => part1 C D F I r hr, fun R _ Q hQ => ?_⟩
  refine part1 C D F (Σ n : ℕ, Submodule R (Fin n → R))
    (fun x => Q.obj (ModuleCat.of R ((Fin x.1 → R) ⧸ x.2))) (fun X => ?_)
  obtain ⟨M, hfin, ⟨iso⟩⟩ := hQ X
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact ⟨⟨n, LinearMap.ker f⟩,
    ⟨Q.mapIso (f.quotKerEquivOfSurjective hf).toModuleIso ≪≫ iso⟩⟩

end OMA.X331904

theorem OMA.solution : type_of% @OMA.S_mo_331904.main := OMA.X331904.thm
