import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1

-- Step Erdos1029.erdos_1029.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R3.H1.R1
-- Credit: @kotovro

open SimpleGraph Finset

namespace RamseyFin

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `G` has a clique of size `k` inside the finset `s`. -/
def HasClique (G : SimpleGraph α) (k : ℕ) (s : Finset α) : Prop :=
  ∃ t : Finset α, t ⊆ s ∧ t.card = k ∧ G.IsClique (t : Set α)

/-- `G` has an independent set of size `k` inside the finset `s`. -/
def HasIndep (G : SimpleGraph α) (k : ℕ) (s : Finset α) : Prop :=
  HasClique Gᶜ k s

lemma hasClique_mono {G : SimpleGraph α} {k : ℕ} {s s' : Finset α}
    (h : s ⊆ s') (H : HasClique G k s) : HasClique G k s' := by
  obtain ⟨t, ht, hcard, hcl⟩ := H
  exact ⟨t, ht.trans h, hcard, hcl⟩

lemma hasIndep_mono {G : SimpleGraph α} {k : ℕ} {s s' : Finset α}
    (h : s ⊆ s') (H : HasIndep G k s) : HasIndep G k s' :=
  hasClique_mono (G := Gᶜ) h H

lemma hasClique_one {G : SimpleGraph α} {s : Finset α} (hs : s.Nonempty) :
    HasClique G 1 s := by
  obtain ⟨v, hv⟩ := hs
  exact ⟨{v}, by simp [hv], by simp, by simp [SimpleGraph.isClique_iff]⟩

lemma hasIndep_one {G : SimpleGraph α} {s : Finset α} (hs : s.Nonempty) :
    HasIndep G 1 s :=
  hasClique_one (G := Gᶜ) hs

lemma isClique_insert_of_adj {G : SimpleGraph α} {t : Finset α} {x : α}
    (hcl : G.IsClique (t : Set α)) (hadj : ∀ y ∈ t, G.Adj x y) :
    G.IsClique (insert x t : Set α) := by
  rw [SimpleGraph.isClique_iff, Set.pairwise_insert]
  refine ⟨?_, ?_⟩
  · rw [← SimpleGraph.isClique_iff]
    exact hcl
  · intro b hb _
    exact ⟨hadj b hb, (G.adj_comm b x).mpr (hadj b hb)⟩

lemma isClique_insert_of_not_adj {G : SimpleGraph α} {t : Finset α} {x : α}
    (hxt : x ∉ t) (hcl : Gᶜ.IsClique (t : Set α)) (hadj : ∀ y ∈ t, ¬ G.Adj x y) :
    Gᶜ.IsClique (insert x t : Set α) := by
  apply isClique_insert_of_adj (G := Gᶜ) hcl
  intro y hy
  rw [SimpleGraph.compl_adj]
  exact ⟨fun hxy => hxt (hxy ▸ hy), hadj y hy⟩

theorem ramsey_aux : ∀ k a b, a + b = k → 1 ≤ a → 1 ≤ b →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (s : Finset α) (G : SimpleGraph α),
      n ≤ s.card → HasClique G a s ∨ HasIndep G b s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hk ha hb
    classical
    rcases Nat.eq_or_lt_of_le ha with ha1 | ha2
    · subst ha1
      exact ⟨1, le_refl 1, fun α _ _ s G hs => Or.inl (hasClique_one (Finset.card_pos.mp (by omega)))⟩
    rcases Nat.eq_or_lt_of_le hb with hb1 | hb2
    · subst hb1
      exact ⟨1, le_refl 1, fun α _ _ s G hs => Or.inr (hasIndep_one (Finset.card_pos.mp (by omega)))⟩
    obtain ⟨n1, hn1, h1⟩ := ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) hb
    obtain ⟨n2, hn2, h2⟩ := ih (a + (b - 1)) (by omega) a (b - 1) rfl ha (by omega)
    refine ⟨n1 + n2, by omega, ?_⟩
    intro α _ _ s G hs
    have hspos : 0 < s.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hspos
    set A : Finset α := s.filter (fun x => G.Adj v x) with hA
    set B : Finset α := (s.erase v).filter (fun x => ¬ G.Adj v x) with hB
    have hAsub : A ⊆ s := hA ▸ Finset.filter_subset _ _
    have hBsub : B ⊆ s.erase v := hB ▸ Finset.filter_subset _ _
    have hBsub' : B ⊆ s := hBsub.trans (Finset.erase_subset _ _)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 : G.Adj v x := (Finset.mem_filter.mp hxA).2
      have h2 : ¬ G.Adj v x := (Finset.mem_filter.mp hxB).2
      exact h2 h1
    have hunion : A ∪ B = s.erase v := by
      ext x
      rw [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (hxA | hxB)
        · rw [hA] at hxA
          obtain ⟨hxs, hadj⟩ := Finset.mem_filter.mp hxA
          exact ⟨fun hxv => G.irrefl (hxv ▸ hadj), hxs⟩
        · rw [hB] at hxB
          obtain ⟨hxe, _⟩ := Finset.mem_filter.mp hxB
          exact Finset.mem_erase.mp hxe
      · rintro ⟨hxv, hxs⟩
        by_cases hadj : G.Adj v x
        · left
          rw [hA]
          exact Finset.mem_filter.mpr ⟨hxs, hadj⟩
        · right
          rw [hB]
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxs⟩, hadj⟩
    have hcard : A.card + B.card = s.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
    have hcases : n1 ≤ A.card ∨ n2 ≤ B.card := by omega
    rcases hcases with hA' | hB'
    · rcases h1 α A G hA' with hcl | hind
      · obtain ⟨t, htA, htcard, htcl⟩ := hcl
        have htsub : t ⊆ s := htA.trans hAsub
        have hvt : v ∉ t := by
          intro hvt
          have hvA : v ∈ A := htA hvt
          rw [hA] at hvA
          exact G.irrefl (Finset.mem_filter.mp hvA).2
        refine Or.inl ⟨insert v t, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact htsub hx
        · rw [Finset.card_insert_of_notMem hvt, htcard]
          omega
        · rw [Finset.coe_insert]
          refine isClique_insert_of_adj htcl ?_
          intro y hy
          exact (Finset.mem_filter.mp (htA hy)).2
      · exact Or.inr (hasIndep_mono hAsub hind)
    · rcases h2 α B G hB' with hcl | hind
      · exact Or.inl (hasClique_mono hBsub' hcl)
      · obtain ⟨t, htB, htcard, htcl⟩ := hind
        have htsub : t ⊆ s := htB.trans hBsub'
        have hvt : v ∉ t := by
          intro hvt
          have h1 : v ∈ s.erase v := hBsub (htB hvt)
          exact (Finset.mem_erase.mp h1).1 rfl
        refine Or.inr ⟨insert v t, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact htsub hx
        · rw [Finset.card_insert_of_notMem hvt, htcard]
          omega
        · rw [Finset.coe_insert]
          refine isClique_insert_of_not_adj hvt htcl ?_
          intro y hy
          exact (Finset.mem_filter.mp (htB hy)).2

end RamseyFin

namespace RamseyFin

theorem ramsey_fin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ G : SimpleGraph (Fin n),
      ¬ G.CliqueFree a ∨ ¬ Gᶜ.CliqueFree b := by
  classical
  obtain ⟨n, hn, h⟩ := ramsey_aux (a + b) a b rfl ha hb
  refine ⟨n, hn, fun G => ?_⟩
  have hcard : n ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  rcases h (Fin n) Finset.univ G hcard with ⟨t, _, htcard, htcl⟩ | ⟨t, _, htcard, htcl⟩
  · left
    intro hcf
    exact hcf t ⟨htcl, htcard⟩
  · right
    intro hcf
    exact hcf t ⟨htcl, htcard⟩

theorem ramsey_contained (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ := by
  classical
  obtain ⟨n, hn, h⟩ := ramsey_fin a b ha hb
  refine ⟨n, hn, fun C => ?_⟩
  rcases h C with h1 | h1
  · left
    rw [SimpleGraph.cliqueFree_iff] at h1
    exact not_isEmpty_iff.mp h1
  · right
    rw [SimpleGraph.cliqueFree_iff] at h1
    exact not_isEmpty_iff.mp h1

end RamseyFin

open SimpleGraph Finset

namespace RamseyAlt

/-- The set of `n` such that every graph on `Fin n` has a red `K_a` or a blue `K_b`. -/
def RamseySet (a b : ℕ) : Set ℕ :=
  { n | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin a)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ }

lemma mem_RamseySet_iff {a b n : ℕ} :
    n ∈ RamseySet a b ↔ ∀ C : SimpleGraph (Fin n), ¬ C.CliqueFree a ∨ ¬ Cᶜ.CliqueFree b := by
  classical
  constructor
  · intro h C
    rcases h C with h1 | h1
    · left
      intro hcf
      rw [SimpleGraph.cliqueFree_iff] at hcf
      exact h1.elim hcf.false
    · right
      intro hcf
      rw [SimpleGraph.cliqueFree_iff] at hcf
      exact h1.elim hcf.false
  · intro h C
    rcases h C with h1 | h1
    · left
      rw [SimpleGraph.cliqueFree_iff] at h1
      exact not_isEmpty_iff.mp h1
    · right
      rw [SimpleGraph.cliqueFree_iff] at h1
      exact not_isEmpty_iff.mp h1

lemma isClique_image {α β : Type*} [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hinj : Function.Injective f)
    (hmap : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    {t : Finset α} (hcl : G.IsClique (t : Set α)) :
    H.IsClique ((t.image f : Finset β) : Set β) := by
  rw [SimpleGraph.isClique_iff] at hcl ⊢
  intro x hx y hy hxy
  simp only [Finset.coe_image, Set.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact hmap a b (hcl ha hb (fun hab => hxy (by rw [hab])))

/-- `RamseySet` is upward closed. -/
lemma mem_RamseySet_of_le {a b n m : ℕ} (hnm : n ≤ m) (hn : n ∈ RamseySet a b) :
    m ∈ RamseySet a b := by
  classical
  rw [mem_RamseySet_iff] at hn ⊢
  intro C
  obtain ⟨s, _, hscard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using hnm)
  let e : Fin n ≃ s := ((Finset.equivFin s).trans (Fin.castOrderIso hscard).toEquiv).symm
  let f : Fin n → Fin m := fun i => (e i).val
  have hinj : Function.Injective f := by
    intro x y hxy
    have h : e x = e y := Subtype.ext hxy
    exact e.injective h
  rcases hn (C.comap f) with h1 | h1
  · left
    intro hcf
    have hex : ∃ t : Finset (Fin n), (C.comap f).IsNClique a t := by
      by_contra hcon
      exact h1 fun t ht => hcon ⟨t, ht⟩
    obtain ⟨t, ht⟩ := hex
    have htcl : (C.comap f).IsClique (t : Set (Fin n)) := ht.isClique
    have htcard : t.card = a := ht.card_eq
    have hmapC : ∀ x y, (C.comap f).Adj x y → C.Adj (f x) (f y) := fun x y hxy => hxy
    have himg := isClique_image hinj hmapC htcl
    have hcard' : (t.image f).card = a := by
      rw [Finset.card_image_of_injective _ hinj, htcard]
    exact hcf _ ⟨himg, hcard'⟩
  · right
    intro hcf
    have hex : ∃ t : Finset (Fin n), (C.comap f)ᶜ.IsNClique b t := by
      by_contra hcon
      exact h1 fun t ht => hcon ⟨t, ht⟩
    obtain ⟨t, ht⟩ := hex
    have htcl : (C.comap f)ᶜ.IsClique (t : Set (Fin n)) := ht.isClique
    have htcard : t.card = b := ht.card_eq
    have hmap' : ∀ x y, (C.comap f)ᶜ.Adj x y → Cᶜ.Adj (f x) (f y) := by
      intro x y hxy
      rw [SimpleGraph.compl_adj] at hxy ⊢
      exact ⟨fun h => hxy.1 (hinj h), hxy.2⟩
    have himg := isClique_image hinj hmap' htcl
    have hcard' : (t.image f).card = b := by
      rw [Finset.card_image_of_injective _ hinj, htcard]
    exact hcf _ ⟨himg, hcard'⟩

end RamseyAlt

open SimpleGraph Finset
open scoped Classical

namespace RamseyAlt

theorem alteration (M B a b : ℕ) (G : SimpleGraph (Fin M)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hB : (((Finset.univ : Finset (Fin M)).powersetCard a).filter
            (fun (S : Finset (Fin M)) => G.IsClique (S : Set (Fin M)))).card
        + (((Finset.univ : Finset (Fin M)).powersetCard b).filter
            (fun (S : Finset (Fin M)) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    M - B < sInf (RamseySet a b) := by
  classical
  set Bad : Finset (Finset (Fin M)) :=
    (((Finset.univ : Finset (Fin M)).powersetCard a).filter
        (fun (S : Finset (Fin M)) => G.IsClique (S : Set (Fin M))))
    ∪ (((Finset.univ : Finset (Fin M)).powersetCard b).filter
        (fun (S : Finset (Fin M)) => Gᶜ.IsClique (S : Set (Fin M)))) with hBad
  have hBadcard : Bad.card ≤ B := by
    rw [hBad]
    have h := Finset.card_union_le
      (((Finset.univ : Finset (Fin M)).powersetCard a).filter
        (fun (S : Finset (Fin M)) => G.IsClique (S : Set (Fin M))))
      (((Finset.univ : Finset (Fin M)).powersetCard b).filter
        (fun (S : Finset (Fin M)) => Gᶜ.IsClique (S : Set (Fin M))))
    omega
  have hne : ∀ S ∈ Bad, S.Nonempty := by
    intro S hS
    rw [hBad, Finset.mem_union] at hS
    rcases hS with hS | hS
    · obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      exact Finset.card_pos.mp (by omega)
    · obtain ⟨-, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      exact Finset.card_pos.mp (by omega)
  set D : Finset (Fin M) := Bad.attach.image (fun p => (hne p.1 p.2).choose) with hD
  have hDcard : D.card ≤ Bad.card := by
    rw [hD]
    calc (Bad.attach.image (fun p => (hne p.1 p.2).choose)).card ≤ Bad.attach.card :=
          Finset.card_image_le
      _ = Bad.card := Finset.card_attach
  have hDhit : ∀ S ∈ Bad, ∃ x ∈ S, x ∈ D := by
    intro S hS
    refine ⟨(hne S hS).choose, (hne S hS).choose_spec, ?_⟩
    rw [hD]
    exact Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩
  set s : Finset (Fin M) := Finset.univ \ D with hs
  have hscard : s.card = M - D.card := by
    rw [hs, Finset.card_sdiff]
    simp
  have hsge : M - B ≤ s.card := by
    rw [hscard]
    omega
  obtain ⟨s', hs'sub, hs'card⟩ := Finset.exists_subset_card_eq hsge
  let e : Fin (M - B) ≃ s' :=
    ((Finset.equivFin s').trans (Fin.castOrderIso hs'card).toEquiv).symm
  let f : Fin (M - B) → Fin M := fun i => (e i).val
  have hinj : Function.Injective f := by
    intro x y hxy
    have h : e x = e y := Subtype.ext hxy
    exact e.injective h
  have hfmem : ∀ i, f i ∈ s' := fun i => (e i).property
  set H : SimpleGraph (Fin (M - B)) := G.comap f with hH
  have hHfree : H.CliqueFree a := by
    intro t ht
    have htcl : H.IsClique (t : Set (Fin (M - B))) := ht.isClique
    have htcard : t.card = a := ht.card_eq
    have himg := isClique_image hinj (fun x y hxy => hxy) htcl
    have himgcard : (t.image f).card = a := by
      rw [Finset.card_image_of_injective _ hinj, htcard]
    have himgsub : t.image f ⊆ s' := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hfmem i
    have hbad : t.image f ∈ Bad := by
      rw [hBad, Finset.mem_union]
      left
      refine Finset.mem_filter.mpr ⟨?_, himg⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, himgcard⟩
    obtain ⟨x, hxS, hxD⟩ := hDhit _ hbad
    have hxs : x ∈ s := hs'sub (himgsub hxS)
    exact (Finset.mem_sdiff.mp hxs).2 hxD
  have hHfree' : Hᶜ.CliqueFree b := by
    intro t ht
    have htcl : Hᶜ.IsClique (t : Set (Fin (M - B))) := ht.isClique
    have htcard : t.card = b := ht.card_eq
    have hmap' : ∀ x y, Hᶜ.Adj x y → Gᶜ.Adj (f x) (f y) := by
      intro x y hxy
      rw [SimpleGraph.compl_adj] at hxy ⊢
      exact ⟨fun h => hxy.1 (hinj h), hxy.2⟩
    have himg := isClique_image hinj hmap' htcl
    have himgcard : (t.image f).card = b := by
      rw [Finset.card_image_of_injective _ hinj, htcard]
    have himgsub : t.image f ⊆ s' := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hfmem i
    have hbad : t.image f ∈ Bad := by
      rw [hBad, Finset.mem_union]
      right
      refine Finset.mem_filter.mpr ⟨?_, himg⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, himgcard⟩
    obtain ⟨x, hxS, hxD⟩ := hDhit _ hbad
    have hxs : x ∈ s := hs'sub (himgsub hxS)
    exact (Finset.mem_sdiff.mp hxs).2 hxD
  have hnotmem : M - B ∉ RamseySet a b := by
    rw [mem_RamseySet_iff]
    push_neg
    exact ⟨H, hHfree, hHfree'⟩
  have hneS : (RamseySet a b).Nonempty := by
    obtain ⟨n, -, hn⟩ := RamseyFin.ramsey_contained a b ha hb
    exact ⟨n, hn⟩
  have hmemS : sInf (RamseySet a b) ∈ RamseySet a b := Nat.sInf_mem hneS
  by_contra hcon
  push_neg at hcon
  exact hnotmem (mem_RamseySet_of_le hcon hmemS)

end RamseyAlt

open SimpleGraph Finset
open scoped Classical

namespace RamseyH1

theorem part1 (a : ℕ) (ha : 1 ≤ a) :
    1 ≤ classicalRamsey a a ∧
    ∃ H : SimpleGraph (Fin (classicalRamsey a a - 1)), H.CliqueFree a ∧ Hᶜ.CliqueFree a := by
  classical
  obtain ⟨n, hn1, hn⟩ := RamseyFin.ramsey_contained a a ha ha
  have hne : (RamseyAlt.RamseySet a a).Nonempty := ⟨n, hn⟩
  have hmem : classicalRamsey a a ∈ RamseyAlt.RamseySet a a := Nat.sInf_mem hne
  have h0 : (0 : ℕ) ∉ RamseyAlt.RamseySet a a := by
    intro h0mem
    have hbot : ¬ ((completeGraph (Fin a)).IsContained (⊥ : SimpleGraph (Fin 0))) := by
      rintro ⟨c⟩
      have hinj : Function.Injective c.toHom := c.injective'
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
    have htop : ¬ ((completeGraph (Fin a)).IsContained (⊥ : SimpleGraph (Fin 0))ᶜ) := by
      rintro ⟨c⟩
      have hinj : Function.Injective c.toHom := c.injective'
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
    exact hbot (h0mem (⊥ : SimpleGraph (Fin 0)) |>.resolve_right htop)
  have hRpos : 0 < classicalRamsey a a := by
    rcases Nat.eq_zero_or_pos (classicalRamsey a a) with h | h
    · exact absurd (h ▸ hmem) h0
    · exact h
  have hnotmem : classicalRamsey a a - 1 ∉ RamseyAlt.RamseySet a a := by
    intro h'
    have hle : sInf (RamseyAlt.RamseySet a a) ≤ classicalRamsey a a - 1 := Nat.sInf_le h'
    have hR : sInf (RamseyAlt.RamseySet a a) = classicalRamsey a a := rfl
    omega
  have hex : ∃ C : SimpleGraph (Fin (classicalRamsey a a - 1)),
      ¬ ((completeGraph (Fin a)).IsContained C) ∧ ¬ ((completeGraph (Fin a)).IsContained Cᶜ) := by
    by_contra hcon
    apply hnotmem
    intro C
    by_contra hC
    exact hcon ⟨C, by tauto⟩
  obtain ⟨C, hC1, hC2⟩ := hex
  refine ⟨hRpos, C, ?_, ?_⟩
  · rw [SimpleGraph.cliqueFree_iff]
    exact not_nonempty_iff.mp hC1
  · rw [SimpleGraph.cliqueFree_iff]
    exact not_nonempty_iff.mp hC2

end RamseyH1


namespace RamseyH1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  constructor
  · exact RamseyH1.part1
  · intro M B a b G ha hb hB
    have h := RamseyAlt.alteration M B a b G ha hb hB
    exact h

end RamseyH1
