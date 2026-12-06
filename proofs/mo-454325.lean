import OMAStatements.S_mo_454325
import Mathlib

/-!
# Proof of MathOverflow 454325: Spatiality of locales of G-topologies with finite coverings

Given closed sieves `S ⊄ T` for a G-topology `G` whose admissible coverings are all finite,
we pick `U₀ ∈ S \ T` and apply Zorn's lemma to the collection of admissible filters containing
`U₀` and disjoint from `T`. A maximal such filter `F` is a point of `X_loc` separating `S`
from `T`: if `U ∈ F` had a finite admissible covering `C` missing `F`, downward closure of `T`
and finiteness of `C` would produce `A ∈ F` with `A ⊆ U` and `A ∩ W ∈ T` for all `W ∈ C`, so
pullback along `A ⊆ U` would force `A ∈ T`, contradicting `Disjoint F T`.
-/

namespace OMA.P_mo_454325

open OMA.S_mo_454325

private lemma cover_prime_of_maximal {X : Type} (G : GTop X)
    (hfin : ∀ U C, G.cov U C → C.Finite)
    {T : Set (Set X)} (hT : G.IsClosedSieve T)
    {F : Set (Set X)}
    (hFadm : F ⊆ G.adm)
    (_hFup : ∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F)
    (hFinter : ∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F)
    (hFdisj : Disjoint F T)
    (hmax : ∀ F' : Set (Set X),
      F' ⊆ G.adm →
      (∀ U ∈ F', ∀ W ∈ G.adm, U ⊆ W → W ∈ F') →
      (∀ U ∈ F', ∀ V ∈ F', U ∩ V ∈ F') →
      Disjoint F' T → F ⊆ F' → F' = F)
    {U : Set X} {C : Set (Set X)} (hUF : U ∈ F) (hcov : G.cov U C) :
    ∃ W ∈ C, W ∈ F := by
  by_contra hno
  push Not at hno
  have hex : ∀ W ∈ C, ∃ A ∈ F, A ∩ W ∈ T := by
    intro W hWC
    have hWadm : W ∈ G.adm := G.cov_sub U C hcov hWC
    let FW : Set (Set X) := {Z ∈ G.adm | ∃ A ∈ F, A ∩ W ⊆ Z}
    have hFWadm : FW ⊆ G.adm := fun _ hZ => hZ.1
    have hFWup : ∀ Z₁ ∈ FW, ∀ Z₂ ∈ G.adm, Z₁ ⊆ Z₂ → Z₂ ∈ FW := by
      rintro Z₁ ⟨_, A, hAF, hAW⟩ Z₂ hZ₂ hsub
      exact ⟨hZ₂, A, hAF, hAW.trans hsub⟩
    have hFWinter : ∀ Z₁ ∈ FW, ∀ Z₂ ∈ FW, Z₁ ∩ Z₂ ∈ FW := by
      rintro Z₁ ⟨hZ₁, A₁, hA₁F, hA₁W⟩ Z₂ ⟨hZ₂, A₂, hA₂F, hA₂W⟩
      refine ⟨G.inter_mem Z₁ Z₂ hZ₁ hZ₂, A₁ ∩ A₂, hFinter A₁ hA₁F A₂ hA₂F, ?_⟩
      intro x ⟨⟨hx₁, hx₂⟩, hxW⟩
      exact ⟨hA₁W ⟨hx₁, hxW⟩, hA₂W ⟨hx₂, hxW⟩⟩
    have hFsubFW : F ⊆ FW := by
      intro A hAF
      exact ⟨hFadm hAF, A, hAF, Set.inter_subset_left⟩
    have hWmemFW : W ∈ FW :=
      ⟨hWadm, U, hUF, Set.inter_subset_right⟩
    have hne : FW ≠ F := by
      intro heq
      apply hno W hWC
      rw [← heq]
      exact hWmemFW
    have hnotdisj : ¬ Disjoint FW T := by
      intro hdisj
      exact hne (hmax FW hFWadm hFWup hFWinter hdisj hFsubFW)
    rw [Set.not_disjoint_iff] at hnotdisj
    obtain ⟨Z, hZFW, hZT⟩ := hnotdisj
    obtain ⟨_, A, hAF, hAWZ⟩ := hZFW
    have hAWadm : A ∩ W ∈ G.adm := G.inter_mem A W (hFadm hAF) hWadm
    exact ⟨A, hAF, hT.2.1 Z hZT (A ∩ W) hAWadm hAWZ⟩
  classical
  have hfinC : C.Finite := hfin U C hcov
  have hsubC : ∀ s : Finset (Set X), (↑s : Set (Set X)) ⊆ C →
      ∃ A ∈ F, A ⊆ U ∧ ∀ W ∈ s, A ∩ W ∈ T := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      exact ⟨U, hUF, le_rfl, fun _ h => by simp at h⟩
    | @insert W s _hWs ih =>
      have hWC : W ∈ C := hs (Finset.mem_coe.mpr (Finset.mem_insert_self W s))
      have hsC : (↑s : Set (Set X)) ⊆ C := fun Z hZ =>
        hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hZ))
      obtain ⟨A₁, hA₁F, hA₁U, hA₁s⟩ := ih hsC
      obtain ⟨A₂, hA₂F, hA₂T⟩ := hex W hWC
      refine ⟨A₁ ∩ A₂, hFinter A₁ hA₁F A₂ hA₂F, Set.inter_subset_left.trans hA₁U, ?_⟩
      intro Z hZ
      rw [Finset.mem_insert] at hZ
      have hZadm : Z ∈ G.adm := G.cov_sub U C hcov (hs (Finset.mem_coe.mpr (by simpa [Finset.mem_insert] using hZ)))
      have hAadm : A₁ ∩ A₂ ∈ G.adm := hFadm (hFinter A₁ hA₁F A₂ hA₂F)
      rcases hZ with rfl | hZs
      · exact hT.2.1 (A₂ ∩ Z) hA₂T ((A₁ ∩ A₂) ∩ Z) (G.inter_mem _ _ hAadm hZadm)
          (fun x ⟨⟨_, hx₂⟩, hxZ⟩ => ⟨hx₂, hxZ⟩)
      · exact hT.2.1 (A₁ ∩ Z) (hA₁s Z hZs) ((A₁ ∩ A₂) ∩ Z) (G.inter_mem _ _ hAadm hZadm)
          (fun x ⟨⟨hx₁, _⟩, hxZ⟩ => ⟨hx₁, hxZ⟩)
  obtain ⟨A, hAF, hAU, hAT⟩ := hsubC hfinC.toFinset (by simp)
  have hcovA : G.cov A ((A ∩ ·) '' C) := G.cov_pullback U A C hcov (hFadm hAF) hAU
  have himgT : ((A ∩ ·) '' C) ⊆ T := by
    rintro _ ⟨W, hWC, rfl⟩
    exact hAT W (hfinC.mem_toFinset.mpr hWC)
  have hATmem : A ∈ T := hT.2.2 A ((A ∩ ·) '' C) hcovA himgT
  exact (Set.disjoint_left.mp hFdisj) hAF hATmem

theorem proof_main : ∀ (X : Type) (G : GTop X), (∀ U C, G.cov U C → C.Finite) →
    ∀ S T : Set (Set X), G.IsClosedSieve S → G.IsClosedSieve T → ¬ S ⊆ T →
      ∃ F : Set (Set X), G.IsPoint F ∧ (S ∩ F).Nonempty ∧ Disjoint F T := by
  intro X G hfin S T hS hT hnST
  rw [Set.not_subset] at hnST
  obtain ⟨U₀, hU₀S, hU₀nT⟩ := hnST
  have hU₀adm : U₀ ∈ G.adm := hS.1 hU₀S
  let Good (F : Set (Set X)) : Prop :=
    U₀ ∈ F ∧ F ⊆ G.adm ∧
    (∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧
    Disjoint F T
  let F₀ : Set (Set X) := {W ∈ G.adm | U₀ ⊆ W}
  have hF₀good : Good F₀ := by
    refine ⟨⟨hU₀adm, le_rfl⟩, fun _ hW => hW.1, ?_, ?_, ?_⟩
    · rintro U ⟨_, hU⟩ W hWadm hUW
      exact ⟨hWadm, hU.trans hUW⟩
    · rintro U ⟨hUadm, hU⟩ V ⟨hVadm, hV⟩
      exact ⟨G.inter_mem U V hUadm hVadm, Set.subset_inter hU hV⟩
    · rw [Set.disjoint_left]
      rintro W ⟨_, hUW⟩ hWT
      exact hU₀nT (hT.2.1 W hWT U₀ hU₀adm hUW)
  have hzorn := zorn_subset_nonempty {F | Good F} (fun c hcS hcchain hcne => by
    refine ⟨⋃₀ c, ?_, fun F hFc => Set.subset_sUnion_of_mem hFc⟩
    obtain ⟨F₁, hF₁c⟩ := hcne
    have hF₁ := hcS hF₁c
    refine ⟨Set.mem_sUnion_of_mem hF₁.1 hF₁c, ?_, ?_, ?_, ?_⟩
    · intro U hU
      rw [Set.mem_sUnion] at hU
      obtain ⟨F, hFc, hUF⟩ := hU
      exact (hcS hFc).2.1 hUF
    · intro U hU W hWadm hUW
      rw [Set.mem_sUnion] at hU ⊢
      obtain ⟨F, hFc, hUF⟩ := hU
      exact ⟨F, hFc, (hcS hFc).2.2.1 U hUF W hWadm hUW⟩
    · intro U hU V hV
      rw [Set.mem_sUnion] at hU hV
      obtain ⟨F₁', hF₁'c, hUF₁⟩ := hU
      obtain ⟨F₂', hF₂'c, hVF₂⟩ := hV
      rcases hcchain.total hF₁'c hF₂'c with hsub | hsub
      · exact Set.mem_sUnion_of_mem ((hcS hF₂'c).2.2.2.1 U (hsub hUF₁) V hVF₂) hF₂'c
      · exact Set.mem_sUnion_of_mem ((hcS hF₁'c).2.2.2.1 U hUF₁ V (hsub hVF₂)) hF₁'c
    · rw [Set.disjoint_left]
      intro U hU hUT
      rw [Set.mem_sUnion] at hU
      obtain ⟨F, hFc, hUF⟩ := hU
      exact (Set.disjoint_left.mp (hcS hFc).2.2.2.2) hUF hUT) F₀ hF₀good
  obtain ⟨F, _, hFmax⟩ := hzorn
  have hFgood : Good F := hFmax.prop
  have hFprim : ∀ U C, U ∈ F → G.cov U C → ∃ W ∈ C, W ∈ F := by
    intro U C hUF hcov
    refine cover_prime_of_maximal G hfin hT hFgood.2.1 hFgood.2.2.1 hFgood.2.2.2.1 hFgood.2.2.2.2
      (fun F' hF'adm hF'up hF'inter hF'disj hFF' => ?_) hUF hcov
    have hF'good : Good F' := ⟨hFF' hFgood.1, hF'adm, hF'up, hF'inter, hF'disj⟩
    exact (hFmax.eq_of_le hF'good hFF').symm
  refine ⟨F, ⟨hFgood.2.1, ⟨U₀, hFgood.1⟩, hFgood.2.2.1, hFgood.2.2.2.1, hFprim⟩,
    ⟨U₀, hU₀S, hFgood.1⟩, hFgood.2.2.2.2⟩

end OMA.P_mo_454325

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := @OMA.P_mo_454325.proof_main
