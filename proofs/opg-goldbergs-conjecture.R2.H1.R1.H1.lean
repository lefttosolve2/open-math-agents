import OMAReductions.R_opg_goldbergs_conjecture_R2_H1_R1

-- Credit: @longvvy

namespace OMA.P_opg_goldbergs_conjecture_R2_H1_R1_H1

open scoped Sym2
open SimpleGraph

private lemma walk_fromEdgeSet_insert {W : Type} {E : Set (Sym2 W)} {u v x y : W}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) E)).Walk x y) :
    (SimpleGraph.fromEdgeSet E).Reachable x y ∨
      (((SimpleGraph.fromEdgeSet E).Reachable x u ∨ (SimpleGraph.fromEdgeSet E).Reachable x v) ∧
       ((SimpleGraph.fromEdgeSet E).Reachable y u ∨ (SimpleGraph.fromEdgeSet E).Reachable y v)) := by
  let G0 := SimpleGraph.fromEdgeSet E
  induction w with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons a b c hab _ ih =>
    have hab' : G0.Adj a b ∨ s(a, b) = s(u, v) := by
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff] at hab
      rcases hab with ⟨h1 | h1, h2⟩
      · exact Or.inr h1
      · exact Or.inl ⟨h1, h2⟩
    rcases hab' with hG0 | heq
    · rcases ih with hbc | ⟨hb, hc⟩
      · exact Or.inl (hG0.reachable.trans hbc)
      · exact Or.inr ⟨hb.elim (fun h => Or.inl (hG0.reachable.trans h))
          (fun h => Or.inr (hG0.reachable.trans h)), hc⟩
    · rw [Sym2.eq_iff] at heq
      have ha : G0.Reachable a u ∨ G0.Reachable a v := by
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Reachable.refl _)
        · exact Or.inr (Reachable.refl _)
      have hb : G0.Reachable b u ∨ G0.Reachable b v := by
        rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Reachable.refl _)
        · exact Or.inl (Reachable.refl _)
      rcases ih with hbc | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb.elim (fun h => Or.inl (hbc.symm.trans h)) (fun h => Or.inr (hbc.symm.trans h))⟩
      · exact Or.inr ⟨ha, hc⟩

private lemma card_le_edgeFinset_succ_of_connected {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hHc : H.Connected) :
    Fintype.card W ≤ H.edgeFinset.card + 1 := by
  classical
  have key : ∀ (E : Finset (Sym2 W)),
      Fintype.card W ≤ Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).ConnectedComponent + E.card := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Finset.card_empty, add_zero]
      have hbij : Function.Bijective (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 W))).connectedComponentMk := by
        constructor
        · intro a b hab
          rw [ConnectedComponent.eq] at hab
          obtain ⟨w⟩ := hab
          cases w with
          | nil => rfl
          | @cons _ y _ hadj _ => simp [SimpleGraph.fromEdgeSet] at hadj
        · intro c
          exact ⟨c.exists_rep.choose, c.exists_rep.choose_spec⟩
      exact le_of_eq (Fintype.card_of_bijective hbij)
    | @insert e E he ih =>
      simp only [Finset.coe_insert, Finset.card_insert_of_notMem he]
      refine le_trans ih ?_
      have hsub : ∀ u v : W,
          Fintype.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 W))).ConnectedComponent ≤
          Fintype.card (SimpleGraph.fromEdgeSet (insert s(u, v) (E : Set (Sym2 W)))).ConnectedComponent + 1 := by
        intro u v
        let G0 := SimpleGraph.fromEdgeSet (E : Set (Sym2 W))
        let G1 := SimpleGraph.fromEdgeSet (insert s(u, v) (E : Set (Sym2 W)))
        have hle : G0 ≤ G1 := SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)
        let f : G0.ConnectedComponent → G1.ConnectedComponent :=
          ConnectedComponent.map ⟨id, fun h => hle h⟩
        let S : Finset G0.ConnectedComponent := Finset.univ.erase (G0.connectedComponentMk v)
        have hinj : Set.InjOn f S := by
          intro c₁ hc₁ c₂ hc₂ hfeq
          have hc₁v : c₁ ≠ G0.connectedComponentMk v := (Finset.mem_erase.mp hc₁).1
          have hc₂v : c₂ ≠ G0.connectedComponentMk v := (Finset.mem_erase.mp hc₂).1
          obtain ⟨x, rfl⟩ := c₁.exists_rep
          obtain ⟨y, rfl⟩ := c₂.exists_rep
          change G1.connectedComponentMk x = G1.connectedComponentMk y at hfeq
          rw [ConnectedComponent.eq] at hfeq
          obtain ⟨w⟩ := hfeq
          rcases walk_fromEdgeSet_insert w with hxy | ⟨hx, hy⟩
          · exact ConnectedComponent.eq.mpr hxy
          · have hxu : G0.Reachable x u := hx.resolve_right (fun h => hc₁v (ConnectedComponent.eq.mpr h))
            have hyu : G0.Reachable y u := hy.resolve_right (fun h => hc₂v (ConnectedComponent.eq.mpr h))
            exact ConnectedComponent.eq.mpr (hxu.trans hyu.symm)
        have hcardS : S.card ≤ Fintype.card G1.ConnectedComponent :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        have hS_eq : S.card = Fintype.card G0.ConnectedComponent - 1 := by
          simp [S, Finset.card_erase_of_mem (Finset.mem_univ _)]
        dsimp only [G0, G1] at hcardS hS_eq
        omega
      induction e using Sym2.ind with
      | _ u v =>
        have hstep := hsub u v
        omega
  have h1 := key H.edgeFinset
  have heq : SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 W)) = H := by
    ext x y
    simp
  have hcc1 : Fintype.card (SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 W))).ConnectedComponent = 1 := by
    haveI : Unique (SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 W))).ConnectedComponent :=
      ⟨⟨(SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 W))).connectedComponentMk hHc.nonempty.some⟩, fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        apply ConnectedComponent.eq.mpr
        rw [heq]
        exact hHc _ _⟩
    exact Fintype.card_unique
  omega

private def IsProper {V : Type} {k : ℕ} (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) : Prop :=
  ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

private def Miss {V : Type} {k : ℕ} (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) (v : V) (α : Fin k) : Prop :=
  ∀ e ∈ s, v ∈ e → c e ≠ α

private lemma exists_miss {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) (v : V)
    (hdeg : (s.filter (fun e => v ∈ e)).card < k) :
    ∃ α : Fin k, Miss s c v α := by
  let used := (s.filter (fun e => v ∈ e)).image c
  have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le).trans_lt hdeg
  obtain ⟨α, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨α, fun e he hve hce => hnot ?_⟩
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩, hce⟩

private lemma kempe_flip {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (hnd : ∀ e ∈ s, ¬ e.IsDiag)
    (c : Sym2 V → Fin k) (hc : IsProper s c)
    (u : V) (α β : Fin k) (hab : α ≠ β) (hmiss : Miss s c u β) :
    ∃ c' : Sym2 V → Fin k,
      IsProper s c' ∧
      Miss s c' u α ∧
      (∀ e ∈ s, c' e = c e ∨ c' e = α ∨ c' e = β) ∧
      (∀ e ∈ s, c e ≠ α → c e ≠ β → c' e = c e) ∧
      (∀ w : V, w ≠ u → Miss s c w α →
        (Miss s c' w α ∧ ∀ e ∈ s, w ∈ e → c' e = c e) ∨
        (Miss s c' w β ∧ ∀ w' : V, w' ≠ u → w' ≠ w → Miss s c w' α →
          Miss s c' w' α ∧ ∀ e ∈ s, w' ∈ e → c' e = c e)) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ s(x, y) ∈ s ∧ (c s(x, y) = α ∨ c s(x, y) = β)
      symm := ⟨fun x y ⟨hne, hm, hcxy⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
  let C : Set V := {x | H.Reachable u x}
  let c' : Sym2 V → Fin k := fun e =>
    if e ∈ s ∧ (∀ x ∈ e, x ∈ C) ∧ (c e = α ∨ c e = β) then
      if c e = α then β else α
    else c e
  have he_iff : ∀ {x y : V}, s(x, y) ∈ s → (c s(x, y) = α ∨ c s(x, y) = β) → (x ∈ C ↔ y ∈ C) := by
    intro x y hm hcol
    have hne : x ≠ y := fun h => hnd s(x, y) hm (by subst h; simp)
    have hadj : H.Adj x y := ⟨hne, hm, hcol⟩
    exact ⟨fun hx => hx.trans hadj.reachable, fun hy => hy.trans hadj.symm.reachable⟩
  have hprop : IsProper s c' := by
    intro e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩
    dsimp only [c']
    by_cases h1 : c e₁ = α ∨ c e₁ = β <;> by_cases h2 : c e₂ = α ∨ c e₂ = β
    · have hc12 : c e₁ ≠ c e₂ := hc e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩
      have hv_iff₁ : (∀ x ∈ e₁, x ∈ C) ↔ v ∈ C := by
        induction e₁ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hv₁ ⊢
          have hiff := he_iff he₁ h1
          rcases hv₁ with rfl | rfl
          · exact ⟨fun h => h _ (Or.inl rfl), fun hv x hx => hx.elim (fun h => h ▸ hv) (fun h => h ▸ hiff.mp hv)⟩
          · exact ⟨fun h => h _ (Or.inr rfl), fun hv x hx => hx.elim (fun h => h ▸ hiff.mpr hv) (fun h => h ▸ hv)⟩
      have hv_iff₂ : (∀ x ∈ e₂, x ∈ C) ↔ v ∈ C := by
        induction e₂ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hv₂ ⊢
          have hiff := he_iff he₂ h2
          rcases hv₂ with rfl | rfl
          · exact ⟨fun h => h _ (Or.inl rfl), fun hv x hx => hx.elim (fun h => h ▸ hv) (fun h => h ▸ hiff.mp hv)⟩
          · exact ⟨fun h => h _ (Or.inr rfl), fun hv x hx => hx.elim (fun h => h ▸ hiff.mpr hv) (fun h => h ▸ hv)⟩
      simp only [he₁, he₂, h1, h2, true_and, and_true, hv_iff₁, hv_iff₂]
      by_cases hv : v ∈ C
      · simp only [hv, ↓reduceIte]
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) hc12
        · simp [h1a, h2b, hab.symm]
        · simp [h1b, h2a]; exact ⟨hab.symm, hab⟩
        · exact absurd (h1b.trans h2b.symm) hc12
      · simp only [hv, ↓reduceIte]
        exact hc12
    · have hc2 : ¬ (e₂ ∈ s ∧ (∀ x ∈ e₂, x ∈ C) ∧ (c e₂ = α ∨ c e₂ = β)) := by tauto
      simp only [hc2, ↓reduceIte]
      split_ifs with h1' h1a
      · intro h; exact h2 (Or.inr h.symm)
      · intro h; exact h2 (Or.inl h.symm)
      · exact hc e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩
    · have hc1 : ¬ (e₁ ∈ s ∧ (∀ x ∈ e₁, x ∈ C) ∧ (c e₁ = α ∨ c e₁ = β)) := by tauto
      simp only [hc1, ↓reduceIte]
      split_ifs with h2' h2a
      · intro h; exact h1 (Or.inr h)
      · intro h; exact h1 (Or.inl h)
      · exact hc e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩
    · have hc1 : ¬ (e₁ ∈ s ∧ (∀ x ∈ e₁, x ∈ C) ∧ (c e₁ = α ∨ c e₁ = β)) := by tauto
      have hc2 : ¬ (e₂ ∈ s ∧ (∀ x ∈ e₂, x ∈ C) ∧ (c e₂ = α ∨ c e₂ = β)) := by tauto
      simp only [hc1, hc2, ↓reduceIte]
      exact hc e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩
  have hmiss_u : Miss s c' u α := by
    intro e he hue
    dsimp only [c']
    by_cases hcol : c e = α ∨ c e = β
    · have huC : u ∈ C := Reachable.refl u
      have hallC : ∀ x ∈ e, x ∈ C := by
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hue ⊢
          have hiff := he_iff he hcol
          rcases hue with rfl | rfl
          · intro x hx; exact hx.elim (fun h => h ▸ huC) (fun h => h ▸ hiff.mp huC)
          · intro x hx; exact hx.elim (fun h => h ▸ hiff.mpr huC) (fun h => h ▸ huC)
      rw [if_pos ⟨he, hallC, hcol⟩]
      rcases hcol with ha | hb
      · simp [ha, hab.symm]
      · exact absurd hb (hmiss e he hue)
    · have hnot : ¬ (e ∈ s ∧ (∀ x ∈ e, x ∈ C) ∧ (c e = α ∨ c e = β)) := by tauto
      simp only [hnot, ↓reduceIte]
      exact fun h => hcol (Or.inl h)
  have hkeep : ∀ e ∈ s, c e ≠ α → c e ≠ β → c' e = c e := by
    intro e he ha hb
    dsimp only [c']
    have hnot : ¬ (e ∈ s ∧ (∀ x ∈ e, x ∈ C) ∧ (c e = α ∨ c e = β)) := by tauto
    simp [hnot]
  have hdeg_le_two : ∀ x : V, H.degree x ≤ 2 := by
    intro x
    let Nα := (s.filter fun e => x ∈ e ∧ c e = α)
    let Nβ := (s.filter fun e => x ∈ e ∧ c e = β)
    have hNα : Nα.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      by_contra hne
      exact hc e₁ he₁.1 e₂ he₂.1 hne ⟨x, he₁.2.1, he₂.2.1⟩ (he₁.2.2.trans he₂.2.2.symm)
    have hNβ : Nβ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      by_contra hne
      exact hc e₁ he₁.1 e₂ he₂.1 hne ⟨x, he₁.2.1, he₂.2.1⟩ (he₁.2.2.trans he₂.2.2.symm)
    have hmap : (H.neighborFinset x).card ≤ (Nα ∪ Nβ).card := by
      refine Finset.card_le_card_of_injOn (fun y => s(x, y)) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨_, hm, hcol⟩
        rcases hcol with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, by simp, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, by simp, hb⟩)
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hxy1, hxy2⟩
        · rfl
        · exact absurd hxy2.symm hy₁.1
    exact hmap.trans ((Finset.card_union_le Nα Nβ).trans (by omega))
  have hdeg_le_one_of_miss : ∀ x γ, (γ = α ∨ γ = β) → Miss s c x γ → H.degree x ≤ 1 := by
    intro x γ hγ hxmiss
    let δ := if γ = α then β else α
    let Nδ := s.filter fun e => x ∈ e ∧ c e = δ
    have hNδ : Nδ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      by_contra hne
      exact hc e₁ he₁.1 e₂ he₂.1 hne ⟨x, he₁.2.1, he₂.2.1⟩ (he₁.2.2.trans he₂.2.2.symm)
    have hmap : (H.neighborFinset x).card ≤ Nδ.card := by
      refine Finset.card_le_card_of_injOn (fun y => s(x, y)) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨_, hm, hcol⟩
        refine Finset.mem_filter.mpr ⟨hm, by simp, ?_⟩
        have hneγ : c s(x, y) ≠ γ := hxmiss s(x, y) hm (by simp)
        rcases hγ with rfl | rfl
        · rcases hcol with ha | hb
          · exact absurd ha hneγ
          · simp [δ, hb]
        · rcases hcol with ha | hb
          · simp [δ, ha, hab.symm]
          · exact absurd hb hneγ
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hxy1, hxy2⟩
        · rfl
        · exact absurd hxy2.symm hy₁.1
    exact hmap.trans hNδ
  have hmiss_not_C : ∀ x : V, x ∉ C → Miss s c x α → Miss s c' x α ∧ ∀ e ∈ s, x ∈ e → c' e = c e := by
    intro x hxC hxmiss
    have hunch : ∀ e ∈ s, x ∈ e → c' e = c e := by
      intro e he hxe
      dsimp only [c']
      have hnot : ¬ (e ∈ s ∧ (∀ y ∈ e, y ∈ C) ∧ (c e = α ∨ c e = β)) := by
        rintro ⟨_, hall, _⟩
        exact hxC (hall x hxe)
      simp [hnot]
    refine ⟨fun e he hxe => ?_, hunch⟩
    rw [hunch e he hxe]
    exact hxmiss e he hxe
  have hmiss_in_C : ∀ x : V, x ∈ C → Miss s c x α → Miss s c' x β := by
    intro x hxC hxmiss e he hxe
    dsimp only [c']
    by_cases hcol : c e = α ∨ c e = β
    · have hallC : ∀ y ∈ e, y ∈ C := by
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hxe ⊢
          have hiff := he_iff he hcol
          rcases hxe with rfl | rfl
          · intro y hy; exact hy.elim (fun h => h ▸ hxC) (fun h => h ▸ hiff.mp hxC)
          · intro y hy; exact hy.elim (fun h => h ▸ hiff.mpr hxC) (fun h => h ▸ hxC)
      rw [if_pos ⟨he, hallC, hcol⟩]
      rcases hcol with ha | hb
      · exact absurd ha (hxmiss e he hxe)
      · simp [hb]; exact ⟨hab.symm, hab⟩
    · have hnot : ¬ (e ∈ s ∧ (∀ y ∈ e, y ∈ C) ∧ (c e = α ∨ c e = β)) := by tauto
      simp only [hnot, ↓reduceIte]
      exact fun h => hcol (Or.inr h)
  have hat_most_two : ∀ w₁ w₂ : V, w₁ ≠ u → w₂ ≠ u → w₁ ≠ w₂ →
      Miss s c w₁ α → Miss s c w₂ α → ¬ (w₁ ∈ C ∧ w₂ ∈ C) := by
    intro w₁ w₂ hw1u hw2u hw12 hm1 hm2 ⟨hw1C, hw2C⟩
    let CF : Finset V := Finset.univ.filter (· ∈ C)
    have hCFc : (H.induce C).Connected := by
      rw [connected_iff]
      refine ⟨fun a b => ?_, ⟨⟨u, Reachable.refl u⟩⟩⟩
      obtain ⟨p⟩ := a.2.symm.trans b.2
      have lift : ∀ {x z : V} (wxz : H.Walk x z) (hx : x ∈ C),
          (H.induce C).Walk ⟨x, hx⟩ ⟨z, hx.trans wxz.reachable⟩ := by
        intro x z wxz hx
        induction wxz with
        | nil => exact Walk.nil
        | @cons p q r hpq _ ih =>
          have hq : q ∈ C := hx.trans hpq.reachable
          exact Walk.cons (show (H.induce C).Adj ⟨p, hx⟩ ⟨q, hq⟩ from hpq) (ih hq)
      exact ⟨lift p a.2⟩
    have hcard_le := card_le_edgeFinset_succ_of_connected (H.induce C) hCFc
    have hshake : ∑ x : C, (H.induce C).degree x = 2 * (H.induce C).edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges (H.induce C)
    have hdeg_ind : ∀ x : C, (H.induce C).degree x = H.degree x.1 := by
      intro x
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ heq
        exact Subtype.ext heq
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hyC : y ∈ C := x.2.trans hy.reachable
        exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset (G := H.induce C) x ⟨y, hyC⟩).mpr hy, rfl⟩
    have hsum_def : ∑ x : C, (2 - (H.induce C).degree x) ≤ 2 := by
      have hle2 : ∀ x : C, (H.induce C).degree x ≤ 2 := fun x => (hdeg_ind x).symm ▸ hdeg_le_two x.1
      have hsum_add : ∑ x : C, (2 - (H.induce C).degree x) + ∑ x : C, (H.induce C).degree x =
          ∑ _x : C, 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have := hle2 x
        omega
      have h2C : ∑ _x : C, 2 = 2 * Fintype.card C := by simp [mul_comm]
      omega
    have huC : u ∈ C := Reachable.refl u
    let T : Finset C := {⟨u, huC⟩, ⟨w₁, hw1C⟩, ⟨w₂, hw2C⟩}
    have hT3 : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hw12 (congrArg Subtype.val h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        rintro (h | h)
        · exact hw1u h.symm
        · exact hw2u h.symm
    have hTsub : T ⊆ Finset.univ := Finset.subset_univ T
    have h3le : 3 ≤ ∑ x : C, (2 - (H.induce C).degree x) := by
      calc 3 = ∑ _x ∈ T, 1 := by simp [hT3]
        _ ≤ ∑ x ∈ T, (2 - (H.induce C).degree x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hdeg_ind x]
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx_u | hx_w1 | hx_w2
          · rw [hx_u]; dsimp only; have := hdeg_le_one_of_miss u β (Or.inr rfl) hmiss; omega
          · rw [hx_w1]; dsimp only; have := hdeg_le_one_of_miss w₁ α (Or.inl rfl) hm1; omega
          · rw [hx_w2]; dsimp only; have := hdeg_le_one_of_miss w₂ α (Or.inl rfl) hm2; omega
        _ ≤ ∑ x : C, (2 - (H.induce C).degree x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => Nat.zero_le _)
    omega
  have halt : ∀ e ∈ s, c' e = c e ∨ c' e = α ∨ c' e = β := by
    intro e _
    dsimp only [c']
    split_ifs <;> tauto
  refine ⟨c', hprop, hmiss_u, halt, hkeep, fun w hwu hwmiss => ?_⟩
  by_cases hwC : w ∈ C
  · refine Or.inr ⟨hmiss_in_C w hwC hwmiss, fun w' hw'u hw'w hw'miss => ?_⟩
    have hw'C : w' ∉ C := fun h => hat_most_two w w' hwu hw'u hw'w.symm hwmiss hw'miss ⟨hwC, h⟩
    exact hmiss_not_C w' hw'C hw'miss
  · exact Or.inl (hmiss_not_C w hwC hwmiss)

private def IsFan {V : Type} {k : ℕ} (s' : Finset (Sym2 V)) (c : Sym2 V → Fin k)
    (u : V) (L : List (V × Fin k)) : Prop :=
  0 < L.length ∧
  (L.map Prod.fst).Nodup ∧
  (∀ p ∈ L, p.1 ≠ u) ∧
  (∀ p ∈ L, Miss s' c p.1 p.2) ∧
  (∀ i : ℕ, (hi : i + 1 < L.length) → s(u, L[i + 1].1) ∈ s' ∧ c s(u, L[i + 1].1) = L[i].2)

private lemma fan_shift {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s' : Finset (Sym2 V)) (c : Sym2 V → Fin k) (hc : IsProper s' c)
    (u : V) (L : List (V × Fin k)) (hlen : 0 < L.length) (hfan : IsFan s' c u L)
    (he0 : s(u, L[0].1) ∉ s')
    (hmiss_u : Miss s' c u L[L.length - 1].2) :
    ∃ c' : Sym2 V → Fin k, IsProper (insert s(u, L[0].1) s') c' := by
  classical
  obtain ⟨_, hnd, hne_u, hmiss, hadj⟩ := hfan
  let c' : Sym2 V → Fin k := fun e =>
    match L.find? (fun p => decide (s(u, p.1) = e)) with
    | some p => p.2
    | none => c e
  have hfind_idx : ∀ i (hi : i < L.length),
      L.find? (fun p => decide (s(u, p.1) = s(u, L[i].1))) = some L[i] := by
    intro i hi
    have hidx : L.findIdx (fun p => decide (s(u, p.1) = s(u, L[i].1))) = i := by
      rw [List.findIdx_eq hi]
      refine ⟨by simp, fun j hj => ?_⟩
      simp only [decide_eq_false_iff_not, Sym2.eq_iff]
      rintro (⟨_, heq⟩ | ⟨h1, _⟩)
      · have hval := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨i, by simp; exact hi⟩) (by simpa using heq)
        simp at hval
        omega
      · exact hne_u L[i] (List.getElem_mem _) h1.symm
    have := List.find?_eq_getElem?_findIdx (xs := L) (p := fun p => decide (s(u, p.1) = s(u, L[i].1)))
    rw [hidx, List.getElem?_eq_getElem hi] at this
    exact this
  have hc'_at : ∀ i (hi : i < L.length), c' s(u, L[i].1) = L[i].2 := by
    intro i hi
    dsimp [c']
    rw [hfind_idx i hi]
  have hc'_other : ∀ e ∈ s', (∀ p ∈ L, s(u, p.1) ≠ e) → c' e = c e := by
    intro e _ hnot
    dsimp [c']
    have hnone : L.find? (fun p => decide (s(u, p.1) = e)) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp [hnot p hp]
    rw [hnone]
  have hcolors_distinct : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i].2 ≠ L[j].2 := by
    intro i j hi hj hij heq
    have hi1 : i + 1 < L.length := by omega
    obtain ⟨hmem_i, hcol_i⟩ := hadj i hi1
    by_cases hj1 : j + 1 < L.length
    · obtain ⟨hmem_j, hcol_j⟩ := hadj j hj1
      have hne_e : s(u, L[i + 1].1) ≠ s(u, L[j + 1].1) := by
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨_, he⟩ | ⟨h1, _⟩
        · have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i + 1, by simp; exact hi1⟩) (a₂ := ⟨j + 1, by simp; exact hj1⟩) (by simpa using he)
          simp at this
          omega
        · exact hne_u L[j + 1] (List.getElem_mem _) h1.symm
      exact hc _ hmem_i _ hmem_j hne_e ⟨u, by simp, by simp⟩ (hcol_i.trans (heq.trans hcol_j.symm))
    · have hj_last : j = L.length - 1 := by omega
      subst hj_last
      exact hmiss_u _ hmem_i (by simp) (hcol_i.trans heq)
  refine ⟨c', fun e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ => ?_⟩
  have hcase : ∀ e ∈ insert s(u, L[0].1) s',
      (∃ i, ∃ (hi : i < L.length), e = s(u, L[i].1)) ∨ (e ∈ s' ∧ ∀ p ∈ L, s(u, p.1) ≠ e) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | hes
    · exact Or.inl ⟨0, hlen, rfl⟩
    · by_cases hex : ∃ p ∈ L, s(u, p.1) = e
      · obtain ⟨p, hp, rfl⟩ := hex
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        exact Or.inl ⟨i, hi, rfl⟩
      · push_neg at hex
        exact Or.inr ⟨hes, hex⟩
  rcases hcase e₁ he₁ with ⟨i, hi, rfl⟩ | ⟨hs1, hnot1⟩ <;>
    rcases hcase e₂ he₂ with ⟨j, hj, rfl⟩ | ⟨hs2, hnot2⟩
  · rw [hc'_at i hi, hc'_at j hj]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hcolors_distinct i j hi hj hij
    · exact absurd rfl hne
    · exact (hcolors_distinct j i hj hi hij).symm
  · rw [hc'_at i hi, hc'_other e₂ hs2 hnot2]
    rcases Sym2.mem_iff.mp hw₁ with hw_eq | hw_eq
    · rw [hw_eq] at hw₂
      by_cases hi1 : i + 1 < L.length
      · obtain ⟨hmem_i, hcol_i⟩ := hadj i hi1
        rw [← hcol_i]
        have hne_e : s(u, L[i + 1].1) ≠ e₂ := hnot2 L[i + 1] (List.getElem_mem _)
        exact hc _ hmem_i e₂ hs2 hne_e ⟨u, by simp, hw₂⟩
      · have hi_last : i = L.length - 1 := by omega
        subst hi_last
        exact (hmiss_u e₂ hs2 hw₂).symm
    · rw [hw_eq] at hw₂
      exact (hmiss L[i] (List.getElem_mem _) e₂ hs2 hw₂).symm
  · rw [hc'_other e₁ hs1 hnot1, hc'_at j hj]
    rcases Sym2.mem_iff.mp hw₂ with hw_eq | hw_eq
    · rw [hw_eq] at hw₁
      by_cases hj1 : j + 1 < L.length
      · obtain ⟨hmem_j, hcol_j⟩ := hadj j hj1
        rw [← hcol_j]
        have hne_e : e₁ ≠ s(u, L[j + 1].1) := (hnot1 L[j + 1] (List.getElem_mem _)).symm
        exact hc e₁ hs1 _ hmem_j hne_e ⟨u, hw₁, by simp⟩
      · have hj_last : j = L.length - 1 := by omega
        subst hj_last
        exact hmiss_u e₁ hs1 hw₁
    · rw [hw_eq] at hw₁
      exact hmiss L[j] (List.getElem_mem _) e₁ hs1 hw₁
  · rw [hc'_other e₁ hs1 hnot1, hc'_other e₂ hs2 hnot2]
    exact hc e₁ hs1 e₂ hs2 hne ⟨w, hw₁, hw₂⟩

private lemma fan_extend_aux {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s' : Finset (Sym2 V)) (hnd' : ∀ f ∈ s', ¬ f.IsDiag)
    (hdeg' : ∀ v : V, (s'.filter (fun f => v ∈ f)).card + 1 ≤ k)
    (u : V) :
    ∀ m : ℕ, ∀ (c : Sym2 V → Fin k) (L : List (V × Fin k)) (hlen : 0 < L.length),
      IsProper s' c → IsFan s' c u L → s(u, L[0].1) ∉ s' →
      Fintype.card V - L.length ≤ m →
      ∃ c' : Sym2 V → Fin k, IsProper (insert s(u, L[0].1) s') c' := by
  intro m
  induction m with
  | zero =>
    intro c L hlen hc hfan he0 hm
    exfalso
    have hnodup_u : (u :: L.map Prod.fst).Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => by
        obtain ⟨q, hqL, hqu⟩ := List.mem_map.mp h
        exact hfan.2.2.1 q hqL hqu, hfan.2.1⟩
    have := hnodup_u.length_le_card
    simp only [List.length_cons, List.length_map] at this
    omega
  | succ m ih =>
    intro c L hlen hc hfan he0 hm
    by_cases hmiss_u : Miss s' c u L[L.length - 1].2
    · exact fan_shift s' c hc u L hlen hfan he0 hmiss_u
    · unfold Miss at hmiss_u
      push Not at hmiss_u
      obtain ⟨f, hf, huf, hcf⟩ := hmiss_u
      have hz_ex : ∃ z : V, s(u, z) = f ∧ z ≠ u := by
        rcases Sym2.exists.mp ⟨f, rfl⟩ with ⟨a, b, rfl⟩
        simp only [Sym2.mem_iff] at huf
        rcases huf with rfl | rfl
        · exact ⟨b, rfl, fun h => hnd' s(u, b) hf (by subst h; simp)⟩
        · exact ⟨a, Sym2.eq_swap, fun h => hnd' s(a, u) hf (by subst h; simp)⟩
      obtain ⟨z, rfl, hzu⟩ := hz_ex
      by_cases hz_mem : z ∈ L.map Prod.fst
      · obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hz_mem
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hpL
        have hl0 : l ≠ 0 := by
          intro h0; subst h0; exact he0 hf
        have hllast : l ≠ L.length - 1 := by
          intro hlast; subst hlast
          exact hfan.2.2.2.1 L[L.length - 1] (List.getElem_mem _) s(u, L[L.length - 1].1) hf (by simp) hcf
        have hl1 : 1 ≤ l := by omega
        have hl_lt : l < L.length - 1 := by omega
        obtain ⟨hmem_l0, hcol_l0⟩ := hfan.2.2.2.2 (l - 1) (by omega)
        have hidx_l : l - 1 + 1 = l := by omega
        have hmem_l : s(u, L[l].1) ∈ s' := by simpa [hidx_l] using hmem_l0
        have hcol_l : c s(u, L[l].1) = L[l - 1].2 := by simpa [hidx_l] using hcol_l0
        set α := L[L.length - 1].2
        have hα_eq : L[l - 1].2 = α := hcol_l.symm.trans hcf
        have hdeg_u_lt : (s'.filter (fun g => u ∈ g)).card < k := by
          have := hdeg' u; omega
        obtain ⟨β, hβ_miss⟩ := exists_miss s' c u hdeg_u_lt
        have hαβ : α ≠ β := by
          intro heq
          rw [heq] at hcf
          exact hβ_miss s(u, L[l].1) hf (by simp) hcf
        obtain ⟨c', hc', hmiss_c'u, halt, hkeep, hcases⟩ := kempe_flip s' hnd' c hc u α β hαβ hβ_miss
        have hα_ne_prev : ∀ i (hi : i + 1 < L.length), L[i].2 ≠ α → L[i].2 ≠ β := by
          intro i hi _ hbe
          obtain ⟨hmem_i, hcol_i⟩ := hfan.2.2.2.2 i hi
          rw [← hbe] at hβ_miss
          exact hβ_miss s(u, L[i + 1].1) hmem_i (by simp) hcol_i
        have hne_α_of_ne : ∀ i (hi : i + 1 < L.length), i ≠ l - 1 → L[i].2 ≠ α := by
          intro i hi hne_idx heq
          obtain ⟨hmem_i, hcol_i⟩ := hfan.2.2.2.2 i hi
          have hne_e : s(u, L[i + 1].1) ≠ s(u, L[l].1) := by
            intro he
            rw [Sym2.eq_iff] at he
            rcases he with ⟨_, he⟩ | ⟨h1, _⟩
            · have := (List.nodup_iff_injective_getElem.mp hfan.2.1) (a₁ := ⟨i + 1, by simp; exact hi⟩) (a₂ := ⟨l, by simp; exact hl⟩) (by simpa using he)
              simp at this; omega
            · exact hfan.2.2.1 L[l] (List.getElem_mem _) h1.symm
          exact hc _ hmem_i _ hmem_l hne_e ⟨u, by simp, by simp⟩ (hcol_i.trans (heq.trans (hα_eq.symm.trans hcol_l.symm)))
        let w₁ := L[l - 1].1
        let w₂ := L[L.length - 1].1
        have hw1u : w₁ ≠ u := hfan.2.2.1 L[l - 1] (List.getElem_mem _)
        have hw2u : w₂ ≠ u := hfan.2.2.1 L[L.length - 1] (List.getElem_mem _)
        have hw12 : w₁ ≠ w₂ := by
          intro heq
          have := (List.nodup_iff_injective_getElem.mp hfan.2.1) (a₁ := ⟨l - 1, by simp; omega⟩) (a₂ := ⟨L.length - 1, by simp; omega⟩) (by simpa [w₁, w₂] using heq)
          simp at this
          omega
        have hm1 : Miss s' c w₁ α := hα_eq ▸ hfan.2.2.2.1 L[l - 1] (List.getElem_mem _)
        have hm2 : Miss s' c w₂ α := hfan.2.2.2.1 L[L.length - 1] (List.getElem_mem _)
        rcases hcases w₁ hw1u hm1 with ⟨hm1', _⟩ | ⟨hm1β', hw2_res⟩
        · let L1 := L.take l
          have hL1_len : L1.length = l := List.length_take_of_le (by omega)
          have hL1_fan : IsFan s' c' u L1 := by
            refine ⟨by omega, ?_, ?_, ?_, ?_⟩
            · rw [List.map_take]; exact hfan.2.1.sublist (List.take_sublist _ _)
            · intro q hq; exact hfan.2.2.1 q (List.mem_of_mem_take hq)
            · intro q hq
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
              rw [hL1_len] at hi
              rw [List.getElem_take]
              by_cases hil : i = l - 1
              · subst hil; simpa [w₁, hα_eq] using hm1'
              · have hne_α := hne_α_of_ne i (by omega) hil
                have hne_β := hα_ne_prev i (by omega) hne_α
                intro g hg hqg hcg
                rcases halt g hg with heq | hα | hβ
                · rw [heq] at hcg
                  exact hfan.2.2.2.1 L[i] (List.getElem_mem _) g hg hqg hcg
                · exact hne_α (hcg.symm.trans hα)
                · exact hne_β (hcg.symm.trans hβ)
            · intro i hi
              rw [hL1_len] at hi
              rw [List.getElem_take, List.getElem_take]
              obtain ⟨hmem_i, hcol_i⟩ := hfan.2.2.2.2 i (by omega)
              refine ⟨hmem_i, ?_⟩
              have hne_α := hne_α_of_ne i (by omega) (by omega)
              have hne_β := hα_ne_prev i (by omega) hne_α
              rw [hkeep _ hmem_i (hcol_i.symm ▸ hne_α) (hcol_i.symm ▸ hne_β)]
              exact hcol_i
          have hL1_0 : s(u, L1[0].1) = s(u, L[0].1) := by simp [L1, List.getElem_take]
          have hL1_last : L1[L1.length - 1].2 = α := by
            have helem : L1[L1.length - 1] = L[l - 1] := by
              simp [L1, hL1_len, List.getElem_take]
            rw [helem, hα_eq]
          rw [← hL1_0] at he0 ⊢
          exact fan_shift s' c' hc' u L1 (by omega) hL1_fan he0 (hL1_last.symm ▸ hmiss_c'u)
        · obtain ⟨hm2', _⟩ := hw2_res w₂ hw2u hw12.symm hm2
          let L2 := L.set (l - 1) (w₁, β)
          have hL2_len : L2.length = L.length := List.length_set
          have hL2_fst : L2.map Prod.fst = L.map Prod.fst := by
            apply List.ext_getElem (by simp [hL2_len])
            intro i hi1 hi2
            simp only [List.getElem_map, L2]
            by_cases hil : i = l - 1
            · subst hil; simp [w₁]
            · simp [List.getElem_set_ne (by omega : l - 1 ≠ i)]
          have hL2_fan : IsFan s' c' u L2 := by
            refine ⟨by omega, ?_, ?_, ?_, ?_⟩
            · rw [hL2_fst]; exact hfan.2.1
            · intro q hq
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
              rw [hL2_len] at hi
              by_cases hil : i = l - 1
              · subst hil; simp [L2, w₁, hw1u]
              · simp [L2, List.getElem_set_ne (by omega : l - 1 ≠ i)]
                exact hfan.2.2.1 L[i] (List.getElem_mem _)
            · intro q hq
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
              rw [hL2_len] at hi
              by_cases hil : i = l - 1
              · subst hil; simpa [L2, w₁] using hm1β'
              · simp only [L2, List.getElem_set_ne (by omega : l - 1 ≠ i)]
                by_cases hilast : i = L.length - 1
                · subst hilast; exact hm2'
                · have hne_α := hne_α_of_ne i (by omega) hil
                  have hne_β := hα_ne_prev i (by omega) hne_α
                  intro g hg hqg hcg
                  rcases halt g hg with heq | hα | hβ
                  · rw [heq] at hcg
                    exact hfan.2.2.2.1 L[i] (List.getElem_mem _) g hg hqg hcg
                  · exact hne_α (hcg.symm.trans hα)
                  · exact hne_β (hcg.symm.trans hβ)
            · intro i hi
              rw [hL2_len] at hi
              have hfst_eq : L2[i + 1].1 = L[i + 1].1 := by
                have := congrArg (fun xs => xs[i + 1]?) hL2_fst
                simpa [List.getElem?_eq_getElem (by omega : i + 1 < L2.length),
                  List.getElem?_eq_getElem (by omega : i + 1 < L.length)] using this
              rw [hfst_eq]
              obtain ⟨hmem_i, hcol_i⟩ := hfan.2.2.2.2 i hi
              refine ⟨hmem_i, ?_⟩
              by_cases hil : i = l - 1
              · subst hil
                simp only [L2, List.getElem_set_self]
                have hL_eq : L[l - 1 + 1].1 = L[l].1 := by
                  have : l - 1 + 1 = l := by omega
                  simp [this]
                rw [hL_eq]
                rcases halt s(u, L[l].1) hmem_l with heq | hα | hβ
                · exfalso
                  have hne_u_α : c' s(u, L[l].1) ≠ α := hmiss_c'u s(u, L[l].1) hmem_l (by simp)
                  rw [heq, hcol_l, hα_eq] at hne_u_α
                  exact hne_u_α rfl
                · exfalso
                  exact hmiss_c'u s(u, L[l].1) hmem_l (by simp) hα
                · exact hβ
              · simp only [L2, List.getElem_set_ne (by omega : l - 1 ≠ i)]
                have hne_α := hne_α_of_ne i hi hil
                have hne_β := hα_ne_prev i hi hne_α
                rw [hkeep _ hmem_i (hcol_i.symm ▸ hne_α) (hcol_i.symm ▸ hne_β)]
                exact hcol_i
          have hL2_0 : s(u, L2[0].1) = s(u, L[0].1) := by
            by_cases h0 : l - 1 = 0
            · simp only [L2, h0, List.getElem_set_self, w₁]
            · simp [L2, List.getElem_set_ne h0]
          have hL2_last : L2[L2.length - 1].2 = α := by
            have helem : L2[L2.length - 1] = L[L.length - 1] := by
              simp [L2, hL2_len, List.getElem_set_ne (by omega : l - 1 ≠ L.length - 1)]
            rw [helem]
          rw [← hL2_0] at he0 ⊢
          exact fan_shift s' c' hc' u L2 (by omega) hL2_fan he0 (hL2_last.symm ▸ hmiss_c'u)
      · have hdeg_z_lt : (s'.filter (fun g => z ∈ g)).card < k := by
          have := hdeg' z; omega
        obtain ⟨γ, hγ_miss⟩ := exists_miss s' c z hdeg_z_lt
        let L' := L ++ [(z, γ)]
        have hL'_len : 0 < L'.length := by dsimp [L']; rw [List.length_append]; omega
        have hL'_fan : IsFan s' c u L' := by
          refine ⟨hL'_len, ?_, ?_, ?_, ?_⟩
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hfan.2.1, List.nodup_singleton z, ?_⟩
            intro a ha b hb heq
            rw [List.mem_singleton] at hb
            subst hb
            exact hz_mem (heq ▸ ha)
          · intro q hq
            rw [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hfan.2.2.1 q hq
            · exact hzu
          · intro q hq
            rw [List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hfan.2.2.2.1 q hq
            · exact hγ_miss
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hi_last : i + 1 < L.length
            · simp only [L', List.getElem_append_left (by omega : i < L.length),
                List.getElem_append_left hi_last]
              exact hfan.2.2.2.2 i hi_last
            · have hi_eq : i = L.length - 1 := by omega
              subst hi_eq
              simp only [L', List.getElem_append_left (by omega : L.length - 1 < L.length),
                List.getElem_append_right (by omega : L.length ≤ L.length - 1 + 1)]
              have hidx0 : L.length - 1 + 1 - L.length = 0 := by omega
              simp only [hidx0, List.getElem_singleton]
              exact ⟨hf, hcf⟩
        have hL'_0 : s(u, L'[0].1) = s(u, L[0].1) := by
          dsimp [L']
          rw [List.getElem_append_left hlen]
        rw [← hL'_0] at he0 ⊢
        exact ih c L' hL'_len hc hL'_fan he0 (by simp [L']; omega)

theorem proof : OMA.R_opg_goldbergs_conjecture_R2_H1_R1.H1 := by
  intro V _ _ s k hnd hdeg
  induction s using Finset.induction_on with
  | empty =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun e => False.elim (Sym2.inductionOn e (fun v _ => by have := hdeg v; omega)), ?_⟩
      intro _ h; simp at h
    · refine ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hk0⟩, ?_⟩
      intro _ h; simp at h
  | @insert e s' he ih =>
    have hnd' : ∀ f ∈ s', ¬ f.IsDiag := fun f hf => hnd f (Finset.mem_insert_of_mem hf)
    have hdeg' : ∀ v : V, (s'.filter (fun f => v ∈ f)).card + 1 ≤ k := by
      intro v
      exact (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) 1).trans (hdeg v)
    obtain ⟨c, hc⟩ := ih hnd' hdeg'
    induction e using Sym2.ind with
    | _ u y₀ =>
      have huy0 : u ≠ y₀ := fun h => hnd s(u, y₀) (Finset.mem_insert_self _ _) (by subst h; simp)
      have hdeg_y0 : (s'.filter (fun f => y₀ ∈ f)).card < k := by
        have := hdeg' y₀; omega
      obtain ⟨α₀, hα₀⟩ := exists_miss s' c y₀ hdeg_y0
      have hfan : IsFan s' c u [(y₀, α₀)] := by
        refine ⟨by simp, by simp, by simp [huy0.symm], by simp [hα₀], fun i hi => by simp at hi⟩
      exact fan_extend_aux s' hnd' hdeg' u (Fintype.card V) c [(y₀, α₀)] (by simp) hc hfan he (Nat.sub_le _ _)

end OMA.P_opg_goldbergs_conjecture_R2_H1_R1_H1

theorem OMA.solution : OMA.R_opg_goldbergs_conjecture_R2_H1_R1.H1 :=
  OMA.P_opg_goldbergs_conjecture_R2_H1_R1_H1.proof
