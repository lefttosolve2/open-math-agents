import OMAStatements.S_arxiv_2208_12762
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2208.12762`: Transport of fusion centralizers and their Weyl groups

Let `φ : MulAut S` be an automorphism of `S` fixing `T` (`φ.mapSubgroup T = T`) and preserving
the fusion-graph family `F` under coordinatewise transport `φ.prodCongr φ`.

1. Because `φ.mapSubgroup` is an order isomorphism sending `Subgroup.closure {s}` to
   `Subgroup.closure {φ s}`, it preserves joins `P ⊔ Subgroup.closure {s}`; similarly
   `(φ.prodCongr φ).mapSubgroup` preserves meets `⊓`, products `P.prod Q`, and membership of
   diagonal pairs `(s, s) ↦ (φ s, φ s)`. Bijecting the witness subgroup `E` with
   `(φ.prodCongr φ).mapSubgroup E` yields the equivalence for `centralizerGraph`.
2. For `weylStabilizerGraph`, the second-projection image commutes with transport:
   `((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) = φ.mapSubgroup (R.map (MonoidHom.snd S S))`.
   Combining this with `φ.mapSubgroup T = T`, injectivity of `φ.mapSubgroup`, `F`-invariance,
   and `(φ s, φ s) ∈ (φ.prodCongr φ).mapSubgroup R ↔ (s, s) ∈ R` yields the Weyl-stabilizer
   equivalence.
-/

namespace OMA.S_arxiv_2208_12762.ProofAux

private lemma mapSubgroup_closure_singleton {S : Type} [Group S] (φ : MulAut S) (x : S) :
    φ.mapSubgroup (Subgroup.closure {x}) = Subgroup.closure {φ x} := by
  apply le_antisymm
  · rw [MulEquiv.coe_mapSubgroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Subgroup.subset_closure rfl
  · rw [Subgroup.closure_le]
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    rw [SetLike.mem_coe, MulEquiv.coe_mapSubgroup, Subgroup.mem_map]
    exact ⟨x, Subgroup.subset_closure rfl, rfl⟩

private lemma mapSubgroup_sup_closure {S : Type} [Group S] (φ : MulAut S)
    (P : Subgroup S) (x : S) :
    φ.mapSubgroup (P ⊔ Subgroup.closure {x}) = φ.mapSubgroup P ⊔ Subgroup.closure {φ x} :=
  (φ.mapSubgroup.map_sup P (Subgroup.closure {x})).trans
    (congrArg (φ.mapSubgroup P ⊔ ·) (mapSubgroup_closure_singleton φ x))

private lemma prodCongr_mapSubgroup_prod {S : Type} [Group S] (φ : MulAut S)
    (P Q : Subgroup S) :
    (φ.prodCongr φ).mapSubgroup (P.prod Q) = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
  ext ⟨a, b⟩
  constructor
  · intro h
    rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map] at h
    rcases h with ⟨⟨x, y⟩, hxy, heq⟩
    have hx : x ∈ P := hxy.1
    have hy : y ∈ Q := hxy.2
    have ha : φ x = a := congrArg Prod.fst heq
    have hb : φ y = b := congrArg Prod.snd heq
    exact ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
  · rintro ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
    rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map]
    exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext ha hb⟩

private lemma mem_prodCongr_mapSubgroup_iff {S : Type} [Group S] (φ : MulAut S)
    (E : Subgroup (S × S)) (x y : S) :
    (φ x, φ y) ∈ (φ.prodCongr φ).mapSubgroup E ↔ (x, y) ∈ E := by
  constructor
  · intro h
    rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map] at h
    rcases h with ⟨⟨a, b⟩, hab, heq⟩
    have ha : φ a = φ x := congrArg Prod.fst heq
    have hb : φ b = φ y := congrArg Prod.snd heq
    rw [φ.injective ha, φ.injective hb] at hab
    exact hab
  · intro h
    rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map]
    exact ⟨(x, y), h, rfl⟩

private lemma map_snd_prodCongr {S : Type} [Group S] (φ : MulAut S) (R : Subgroup (S × S)) :
    ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) =
      φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
  have hcomp : (MonoidHom.snd S S).comp (φ.prodCongr φ).toMonoidHom =
      φ.toMonoidHom.comp (MonoidHom.snd S S) :=
    MonoidHom.ext fun _ => rfl
  change (R.map (φ.prodCongr φ).toMonoidHom).map (MonoidHom.snd S S) =
    (R.map (MonoidHom.snd S S)).map φ.toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map, hcomp]

private lemma main_proof : ∀ (S : Type) [Group S] (F : FusionGraphs S)
    (T : Subgroup S) (s : Subgroup.center S) (φ : MulAut S),
    φ.mapSubgroup T = T →
    (∀ (P Q : Subgroup S) (R : Subgroup (S × S)),
      (φ.prodCongr φ).mapSubgroup R ∈ F (φ.mapSubgroup P) (φ.mapSubgroup Q) ↔ R ∈ F P Q) →
    (∀ (P Q : Subgroup S) (R : Subgroup (S × S)),
      centralizerGraph F (φ s) (φ.mapSubgroup P) (φ.mapSubgroup Q)
        ((φ.prodCongr φ).mapSubgroup R) ↔ centralizerGraph F s P Q R) ∧
    (∀ R : Subgroup (S × S),
      weylStabilizerGraph F T (φ s) ((φ.prodCongr φ).mapSubgroup R) ↔
        weylStabilizerGraph F T s R) := by
  intro S _ F T s φ hT hF
  constructor
  · intro P Q R
    unfold centralizerGraph
    refine and_congr (hF P Q R) ?_
    rw [← mapSubgroup_sup_closure φ P s, ← mapSubgroup_sup_closure φ Q s,
      ← prodCongr_mapSubgroup_prod φ P Q]
    constructor
    · rintro ⟨E', hE'F, hE's, hR⟩
      let E := (φ.prodCongr φ).mapSubgroup.symm E'
      have hE : (φ.prodCongr φ).mapSubgroup E = E' :=
        (φ.prodCongr φ).mapSubgroup.apply_symm_apply E'
      refine ⟨E, (hF _ _ E).1 (hE.symm ▸ hE'F),
        (mem_prodCongr_mapSubgroup_iff φ E s s).1 (hE.symm ▸ hE's), ?_⟩
      apply (φ.prodCongr φ).mapSubgroup.injective
      rw [hR, (φ.prodCongr φ).mapSubgroup.map_inf, hE]
    · rintro ⟨E, hEF, hEs, hR⟩
      refine ⟨(φ.prodCongr φ).mapSubgroup E, (hF _ _ E).2 hEF,
        (mem_prodCongr_mapSubgroup_iff φ E s s).2 hEs, ?_⟩
      rw [hR, (φ.prodCongr φ).mapSubgroup.map_inf]
  · intro R
    unfold weylStabilizerGraph
    have h1 : (φ.prodCongr φ).mapSubgroup R ∈ F T T ↔ R ∈ F T T := by
      have h := hF T T R
      rw [hT] at h
      exact h
    have h2 : ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) = T ↔
        R.map (MonoidHom.snd S S) = T := by
      calc ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) = T
          ↔ φ.mapSubgroup (R.map (MonoidHom.snd S S)) = φ.mapSubgroup T := by
            rw [map_snd_prodCongr, hT]
        _ ↔ R.map (MonoidHom.snd S S) = T := φ.mapSubgroup.injective.eq_iff
    exact and_congr h1 (and_congr h2 (mem_prodCongr_mapSubgroup_iff φ R s s))

end OMA.S_arxiv_2208_12762.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main :=
  OMA.S_arxiv_2208_12762.ProofAux.main_proof
