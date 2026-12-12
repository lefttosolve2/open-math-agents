import OMAStatements.S_mo_232009
import Mathlib

/-!
# Graph cores and two-bag decompositions

A homomorphism pulls a tree-decomposition back without increasing any bag's
chromatic number. Passing to the image of a noninjective endomorphism strictly
reduces the graph and preserves exclusion of a clique minor. On a core of
chromatic number t+1, two nonadjacent vertices whose deletions are t-colorable
already give a two-bag decomposition. This includes every noncomplete
vertex-critical graph of that chromatic number.

Credit: @sknowledge1
-/

namespace OMA.R_mo_232009_R2

open SimpleGraph OMA.S_mo_232009

private def decomposes {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
    IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

/-- Pull back every bag. Its induced graph maps to the original induced graph. -/
theorem pullback {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V} (f : G →g H)
    {t : ℕ} (h : decomposes H t) : decomposes G t := by
  obtain ⟨I,fi,T,W,⟨ht,cov,edges,paths⟩,color⟩ := h
  refine ⟨I,fi,T,fun i => f ⁻¹' W i,⟨ht,fun v => cov (f v),?_,?_⟩,?_⟩
  · intro u v e
    exact edges _ _ (f.map_adj e)
  · intro i j k p hk x hx
    exact paths i j k p hk hx
  · intro i
    let g : G.induce (f ⁻¹' W i) →g H.induce (W i) :=
      ⟨fun x => ⟨f x.val,x.property⟩,fun e => f.map_adj e⟩
    exact (chromaticNumber_mono_of_hom g).trans (color i)

/-- Injective homomorphisms transport all branch sets of a clique minor. -/
theorem minor_map {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G →g H) (hf : Function.Injective f) {k : ℕ} (h : HasCliqueMinor G k) :
    HasCliqueMinor H k := by
  obtain ⟨B,dis,con,edge⟩ := h
  refine ⟨fun i => f '' B i,?_,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact Set.disjoint_left.mp (dis i j hij) hu (hf he ▸ hv)
  · intro i
    let g : G.induce (B i) →g H.induce (f '' B i) :=
      ⟨fun x => ⟨f x.val,⟨x.val,x.property,rfl⟩⟩,fun e => f.map_adj e⟩
    apply (con i).map g
    rintro ⟨_,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  · intro i j h
    obtain ⟨u,hu,v,hv,he⟩ := edge i j h
    exact ⟨f u,⟨u,hu,rfl⟩,f v,⟨v,hv,rfl⟩,f.map_adj he⟩

theorem two_bags {V : Type} (G : SimpleGraph V) (a b : Set V) {t : ℕ}
    (cov : ∀ x, x ∈ a ∨ x ∈ b)
    (edge : ∀ x y, G.Adj x y → (x ∈ a ∧ y ∈ a) ∨ (x ∈ b ∧ y ∈ b))
    (ca : (G.induce a).chromaticNumber ≤ t) (cb : (G.induce b).chromaticNumber ≤ t) :
    decomposes G t := by
  classical
  let T : SimpleGraph Bool := ⊤
  let W : Bool → Set V := fun i => if i then b else a
  have tree : T.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨connected_top,?_⟩
    rw [Nat.card_eq_fintype_card,← edgeFinset_card]
    change (⊤ : SimpleGraph Bool).edgeFinset.card + 1 = Nat.card Bool
    rw [card_edgeFinset_top_eq_card_choose_two,Nat.card_eq_fintype_card]
    decide
  refine ⟨Bool,inferInstance,T,W,⟨tree,?_,?_,?_⟩,?_⟩
  · intro v
    rcases cov v with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro u v e
    rcases edge u v e with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro i j k p hk x hx
    by_cases h : i=j
    · subst j
      have e := Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp p.property)
      rw [e] at hk
      have : k=i := by simpa using hk
      exact this ▸ hx.1
    · have : k=i ∨ k=j := by cases k <;> cases i <;> cases j <;> simp_all
      rcases this with rfl|rfl
      · exact hx.1
      · exact hx.2
  · intro i; cases i
    · exact ca
    · exact cb

theorem two_deletions {V : Type} {G : SimpleGraph V} {t : ℕ} {u v : V}
    (huv : u ≠ v) (hn : ¬G.Adj u v)
    (hu : (G.induce ({u}ᶜ : Set V)).chromaticNumber ≤ t)
    (hv : (G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ t) : decomposes G t := by
  classical
  apply two_bags G _ _ _ _ hu hv
  · intro x
    simpa using (show x ≠ u ∨ x ≠ v by grind)
  · intro x y he
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    by_cases hx : x=u
    · subst x
      exact Or.inr ⟨huv,fun hy => hn (hy ▸ he)⟩
    by_cases hy : y=u
    · subst y
      exact Or.inr ⟨fun hxv => hn (hxv ▸ he.symm),huv⟩
    exact Or.inl ⟨hx,hy⟩

theorem single_bag {V : Type} (G : SimpleGraph V) {t : ℕ}
    (h : G.chromaticNumber ≤ t) : decomposes G t := by
  have c : (G.induce Set.univ).chromaticNumber ≤ t :=
    (chromaticNumber_mono_of_hom G.induceUnivIso.toHom).trans h
  exact two_bags G _ _ (fun _ => Or.inl trivial) (fun _ _ _ => Or.inl ⟨trivial,trivial⟩) c c

private theorem reduce_to_cores (onCore : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    ¬HasCliqueMinor G (t+1) → (∀ f : G →g G, Function.Injective f) → decomposes G t)
    (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ) (hn : ¬HasCliqueMinor G (t+1)) :
    decomposes G t := by
  classical
  generalize he : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases core : ∀ f : G →g G, Function.Injective f
    · exact onCore V G t hn core
    push Not at core
    obtain ⟨f,hf⟩ := core
    let S : Set V := Set.range (fun x => f x)
    let g : G →g G.induce S := ⟨fun x => ⟨f x,⟨x,rfl⟩⟩,fun e => f.map_adj e⟩
    have sur : Function.Surjective g := by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    have ninj : ¬Function.Injective g := by
      intro inj
      exact hf (fun x y e => inj (Subtype.ext e))
    have smaller := Fintype.card_lt_of_surjective_not_injective g sur ninj
    let inc : G.induce S →g G := ⟨Subtype.val,fun e => e⟩
    have noMinor : ¬HasCliqueMinor (G.induce S) (t+1) := fun h => hn (minor_map inc Subtype.val_injective h)
    exact pullback g (ih _ (smaller.trans_le he.le) S (G.induce S) noMinor rfl)

theorem complete_minor {V : Type} [Fintype V] {G : SimpleGraph V} (t : ℕ)
    (hall : ∀ u v : V, u ≠ v → G.Adj u v) (hcard : t ≤ Fintype.card V) : HasCliqueMinor G t := by
  classical
  let e : Fin t ↪ V := (Fin.castLEEmb hcard).trans (Fintype.equivFin V).symm.toEmbedding
  refine ⟨fun i => {e i},?_,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_singleton_right.mpr
    change e j ≠ e i
    exact e.injective.ne hij.symm
  · intro i
    have : Nonempty ({e i} : Set V) := ⟨⟨e i,rfl⟩⟩
    exact ⟨Preconnected.of_subsingleton⟩
  · intro i j hij
    exact ⟨e i,rfl,e j,rfl,hall _ _ (e.injective.ne hij)⟩

theorem all_deletions {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hn : ¬HasCliqueMinor G (t+1))
    (h : ∀ v, (G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ t) : decomposes G t := by
  classical
  by_cases full : ∀ u v : V, u ≠ v → G.Adj u v
  · apply single_bag
    have bound : Fintype.card V ≤ t := by
      by_contra! large
      exact hn (complete_minor _ full (by omega))
    exact G.chromaticNumber_le_card.trans (by exact_mod_cast bound)
  · push Not at full
    obtain ⟨u,v,huv,ha⟩ := full
    exact two_deletions huv ha (h u) (h v)

/-- Cores within one color of the desired bound, where the vertices whose
deletion suffices to reach that bound all lie in one clique. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
  ¬HasCliqueMinor G (t+1) → (∀ f : G →g G, Function.Injective f) →
  ¬G.chromaticNumber ≤ t → G.chromaticNumber ≤ (t+1 : ℕ) →
  G.IsClique {v | (G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ t} →
  (∃ v : V, ¬(G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ t) →
  ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
    IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

/-- Cores whose chromatic number exceeds the desired bound by at least two. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
  ¬HasCliqueMinor G (t+1) → (∀ f : G →g G, Function.Injective f) →
  ¬G.chromaticNumber ≤ (t+1 : ℕ) →
  ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
    IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t

theorem finish (h1 : H1) (h2 : H2) (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hn : ¬HasCliqueMinor G (t+1)) : decomposes G t := by
  classical
  apply reduce_to_cores _ V G t hn
  intro U _ H k noMinor core
  by_cases low : H.chromaticNumber ≤ k
  · exact single_bag _ low
  by_cases near : H.chromaticNumber ≤ (k+1 : ℕ)
  · by_cases all : ∀ v, (H.induce ({v}ᶜ : Set U)).chromaticNumber ≤ k
    · exact all_deletions _ _ noMinor all
    push Not at all
    by_cases clique : H.IsClique {v | (H.induce ({v}ᶜ : Set U)).chromaticNumber ≤ k}
    · exact h1 U H k noMinor core low near clique (by simpa only [not_le] using all)
    change ¬∀ x ∈ {v | (H.induce ({v}ᶜ : Set U)).chromaticNumber ≤ k},
      ∀ y ∈ {v | (H.induce ({v}ᶜ : Set U)).chromaticNumber ≤ k}, x ≠ y → H.Adj x y at clique
    push Not at clique
    obtain ⟨x,hx,y,hy,ne,nadj⟩ := clique
    exact two_deletions ne nadj hx hy
  · exact h2 U H k noMinor core near



theorem main : H1 → H2 → type_of% @OMA.S_mo_232009.main := by
  intro h1 h2 V _ G t hn
  exact finish h1 h2 V G t hn

end OMA.R_mo_232009_R2
