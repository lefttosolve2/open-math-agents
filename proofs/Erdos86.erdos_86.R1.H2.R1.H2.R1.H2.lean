import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

-- Step Erdos86.erdos_86.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos86.erdos_86.R1.H2.R1.H2.R1
-- Credit: @josephabickel

open SimpleGraph

namespace Erdos86H2Proof

private def hweight {m : ℕ} (x : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i = true).card

private def side {m : ℕ} (x : Fin m → Bool) : Bool :=
  decide (hweight x % 2 = 1)

private lemma hypercube_adj_side_ne {m : ℕ} {u v : Fin m → Bool}
    (h : (hypercube m).Adj u v) : side u ≠ side v := by
  rw [hypercube_adj] at h
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h
  have hne : u i₀ ≠ v i₀ := by
    have : i₀ ∈ Finset.univ.filter (fun i => u i ≠ v i) := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp this).2
  have heq : ∀ j : Fin m, j ≠ i₀ → u j = v j := by
    intro j hj
    by_contra hne'
    have : j ∈ Finset.univ.filter (fun i => u i ≠ v i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    rw [hi₀, Finset.mem_singleton] at this
    exact hj this
  unfold side hweight
  cases hu : u i₀ <;> cases hv : v i₀
  · exact absurd (hu.trans hv.symm) hne
  · have hset : (Finset.univ.filter fun i : Fin m => v i = true) =
        insert i₀ (Finset.univ.filter fun i : Fin m => u i = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = i₀
      · subst hj; simp [hu, hv]
      · simp [hj, heq j hj]
    have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin m => u i = true) := by
      simp [hu]
    rw [hset, Finset.card_insert_of_notMem hnot]
    intro hdec
    have : ((Finset.univ.filter fun i : Fin m => u i = true).card % 2 = 1) ↔
        (((Finset.univ.filter fun i : Fin m => u i = true).card + 1) % 2 = 1) := by
      simpa using congrArg (· = true) hdec
    omega
  · have hset : (Finset.univ.filter fun i : Fin m => u i = true) =
        insert i₀ (Finset.univ.filter fun i : Fin m => v i = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = i₀
      · subst hj; simp [hu, hv]
      · simp [hj, heq j hj]
    have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin m => v i = true) := by
      simp [hv]
    rw [hset, Finset.card_insert_of_notMem hnot]
    intro hdec
    have : (((Finset.univ.filter fun i : Fin m => v i = true).card + 1) % 2 = 1) ↔
        ((Finset.univ.filter fun i : Fin m => v i = true).card % 2 = 1) := by
      simpa using congrArg (· = true) hdec
    omega
  · exact absurd (hu.trans hv.symm) hne

private lemma hall_one_side {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (hEsym : ∀ u v, E u v → E v u)
    (col : V → Bool) (hEbip : ∀ u v, E u v → col u ≠ col v)
    (C : Finset V) (hCcov : ∀ u v, E u v → u ∈ C ∨ v ∈ C)
    (hCmin : ∀ C' : Finset V, (∀ u v, E u v → u ∈ C' ∨ v ∈ C') → C.card ≤ C'.card)
    (b : Bool) :
    ∃ f : {x // x ∈ C.filter (fun v => col v = b)} → V,
      Function.Injective f ∧
      ∀ a, f a ∉ C ∧ col (f a) = !b ∧ E a.1 (f a) := by
  classical
  let Cb := C.filter (fun v => col v = b)
  let Rest := (Finset.univ \ C).filter (fun v => col v = !b)
  let nbr : {x // x ∈ Cb} → Finset V := fun a => Rest.filter (fun y => E a.1 y)
  have hhall : ∀ X : Finset {x // x ∈ Cb}, X.card ≤ (X.biUnion nbr).card := by
    intro X
    let X' : Finset V := X.image Subtype.val
    let Y : Finset V := X.biUnion nbr
    let C' : Finset V := (C \ X') ∪ Y
    have hXsub : X' ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).1
    have hXcol : ∀ x ∈ X', col x = b := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).2
    have hdir : ∀ u v, E u v → col u = b → col v = !b → u ∈ C' ∨ v ∈ C' := by
      intro u v huv hcu hcv
      by_cases hvC : v ∈ C
      · right
        apply Finset.mem_union_left
        refine Finset.mem_sdiff.mpr ⟨hvC, ?_⟩
        intro hvX
        have := hXcol v hvX
        rw [hcv] at this
        cases b <;> simp at this
      · have huC : u ∈ C := (hCcov u v huv).resolve_right hvC
        by_cases huX : u ∈ X'
        · right
          apply Finset.mem_union_right
          rcases Finset.mem_image.mp huX with ⟨a, haX, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨a, haX, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩, hcv⟩, huv⟩
        · left
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huC, huX⟩)
    have hC'cov : ∀ u v, E u v → u ∈ C' ∨ v ∈ C' := by
      intro u v huv
      have hne := hEbip u v huv
      cases hcu : col u <;> cases hcv : col v <;> cases hb : b
      all_goals try exact absurd (hcu.trans hcv.symm) hne
      · exact hdir u v huv (hcu.trans hb.symm) (by simp [hcv, hb])
      · exact (hdir v u (hEsym u v huv) (hcv.trans hb.symm) (by simp [hcu, hb])).symm
      · exact (hdir v u (hEsym u v huv) (hcv.trans hb.symm) (by simp [hcu, hb])).symm
      · exact hdir u v huv (hcu.trans hb.symm) (by simp [hcv, hb])
    have hmin := hCmin C' hC'cov
    have hcard_le : C'.card ≤ (C \ X').card + Y.card := Finset.card_union_le _ _
    have hcard_sdiff : (C \ X').card + X'.card = C.card := Finset.card_sdiff_add_card_eq_card hXsub
    have hXcard : X'.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    dsimp only [Y] at hcard_le
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
  refine ⟨f, hfinj, fun a => ?_⟩
  have h1 := Finset.mem_filter.mp (hfmem a)
  have h2 := Finset.mem_filter.mp h1.1
  have h3 := Finset.mem_sdiff.mp h2.1
  exact ⟨h3.2, h2.2, h1.2⟩

private lemma konig_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (hEsym : ∀ u v, E u v → E v u)
    (col : V → Bool) (hEbip : ∀ u v, E u v → col u ≠ col v) :
    ∃ (C : Finset V) (M : Finset (V × V)),
      (∀ u v, E u v → u ∈ C ∨ v ∈ C) ∧
      (∀ e ∈ M, E e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set V) ({f.1, f.2} : Set V)) ∧
      M.card = C.card := by
  classical
  let covers : Finset (Finset V) :=
    Finset.univ.filter (fun C : Finset V => ∀ u v, E u v → u ∈ C ∨ v ∈ C)
  have hne : covers.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ _ => Or.inl (Finset.mem_univ u)⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image covers Finset.card hne
  have hCcov : ∀ u v, E u v → u ∈ C ∨ v ∈ C := (Finset.mem_filter.mp hCmem).2
  have hCmin' : ∀ C' : Finset V, (∀ u v, E u v → u ∈ C' ∨ v ∈ C') → C.card ≤ C'.card :=
    fun C' h' => hCmin C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  obtain ⟨f, hfinj, hf⟩ := hall_one_side E hEsym col hEbip C hCcov hCmin' false
  obtain ⟨g, hginj, hg⟩ := hall_one_side E hEsym col hEbip C hCcov hCmin' true
  let C0 := C.filter (fun v => col v = false)
  let C1 := C.filter (fun v => col v = true)
  let M0 : Finset (V × V) := Finset.univ.image (fun a : {x // x ∈ C0} => (a.1, f a))
  let M1 : Finset (V × V) := Finset.univ.image (fun b : {x // x ∈ C1} => (g b, b.1))
  refine ⟨C, M0 ∪ M1, hCcov, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
      exact (hf a).2.2
    · rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
      exact hEsym _ _ (hg b).2.2
  · intro e he e' he' hne_e
    rw [Set.disjoint_left]
    intro x hxe hxe'
    rcases Finset.mem_union.mp he with h0 | h1 <;> rcases Finset.mem_union.mp he' with h0' | h1'
    · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h0' with ⟨a', _, rfl⟩
      have haC : a.1 ∈ C := (Finset.mem_filter.mp a.2).1
      have ha'C : a'.1 ∈ C := (Finset.mem_filter.mp a'.2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hxe'
      rcases hxe with rfl | rfl <;> rcases hxe' with h | h
      · exact hne_e (Prod.ext h (congrArg f (Subtype.ext h)))
      · exact (hf a').1 (h ▸ haC)
      · exact (hf a).1 (h.symm ▸ ha'C)
      · exact hne_e (Prod.ext (congrArg Subtype.val (hfinj h)) h)
    · rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h1' with ⟨b', _, rfl⟩
      have ha0 : col a.1 = false := (Finset.mem_filter.mp a.2).2
      have haC : a.1 ∈ C := (Finset.mem_filter.mp a.2).1
      have hb1 : col b'.1 = true := (Finset.mem_filter.mp b'.2).2
      have hbC : b'.1 ∈ C := (Finset.mem_filter.mp b'.2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hxe'
      rcases hxe with rfl | rfl <;> rcases hxe' with h | h
      · exact (hg b').1 (h ▸ haC)
      · rw [h] at ha0; rw [hb1] at ha0; cases ha0
      · have h1 := (hf a).2.1; have h2 := (hg b').2.1
        rw [h] at h1; rw [h2] at h1; cases h1
      · exact (hf a).1 (h.symm ▸ hbC)
    · rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp h0' with ⟨a', _, rfl⟩
      have hb1 : col b.1 = true := (Finset.mem_filter.mp b.2).2
      have hbC : b.1 ∈ C := (Finset.mem_filter.mp b.2).1
      have ha0 : col a'.1 = false := (Finset.mem_filter.mp a'.2).2
      have haC : a'.1 ∈ C := (Finset.mem_filter.mp a'.2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hxe'
      rcases hxe with rfl | rfl <;> rcases hxe' with h | h
      · exact (hg b).1 (h.symm ▸ haC)
      · have h1 := (hg b).2.1; have h2 := (hf a').2.1
        rw [h] at h1; rw [h2] at h1; cases h1
      · rw [h] at hb1; rw [ha0] at hb1; cases hb1
      · exact (hf a').1 (h ▸ hbC)
    · rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp h1' with ⟨b', _, rfl⟩
      have hbC : b.1 ∈ C := (Finset.mem_filter.mp b.2).1
      have hb'C : b'.1 ∈ C := (Finset.mem_filter.mp b'.2).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hxe'
      rcases hxe with rfl | rfl <;> rcases hxe' with h | h
      · exact hne_e (Prod.ext h (congrArg Subtype.val (hginj h)))
      · exact (hg b).1 (h.symm ▸ hb'C)
      · exact (hg b').1 (h ▸ hbC)
      · exact hne_e (Prod.ext (congrArg g (Subtype.ext h)) h)
  · have hdisj : Disjoint M0 M1 := by
      rw [Finset.disjoint_left]
      intro e h0 h1
      rcases Finset.mem_image.mp h0 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨b, _, h⟩
      have hfst : g b = a.1 := congrArg Prod.fst h
      exact (hg b).1 (hfst ▸ (Finset.mem_filter.mp a.2).1)
    have hM0 : M0.card = C0.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a₁ a₂ h; exact Subtype.ext (congrArg Prod.fst h)
    have hM1 : M1.card = C1.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro b₁ b₂ h; exact Subtype.ext (congrArg Prod.snd h)
    have hCsplit : C0.card + C1.card = C.card := by
      have hdisjC : Disjoint C0 C1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        have h0 := (Finset.mem_filter.mp hx0).2
        have h1 := (Finset.mem_filter.mp hx1).2
        rw [h0] at h1; cases h1
      have hunionC : C0 ∪ C1 = C := by
        ext x
        simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
        cases col x <;> simp
      rw [← Finset.card_union_of_disjoint hdisjC, hunionC]
    rw [Finset.card_union_of_disjoint hdisj, hM0, hM1, hCsplit]

private def bot {m : ℕ} (x : Fin m → Bool) : Fin (m + 1) → Bool := Fin.snoc x false
private def top {m : ℕ} (x : Fin m → Bool) : Fin (m + 1) → Bool := Fin.snoc x true

private lemma snoc_init_last {m : ℕ} (u : Fin (m + 1) → Bool) :
    Fin.snoc (Fin.init u) (u (Fin.last m)) = u :=
  Fin.snoc_init_self u

private lemma bot_injective {m : ℕ} : Function.Injective (@bot m) := by
  intro x y h
  have := congrArg Fin.init h
  simpa [bot] using this

private lemma top_injective {m : ℕ} : Function.Injective (@top m) := by
  intro x y h
  have := congrArg Fin.init h
  simpa [top] using this

private def glued {m : ℕ} (L R : SimpleGraph (Fin m → Bool)) (C : Finset (Fin m → Bool)) :
    SimpleGraph (Fin (m + 1) → Bool) where
  Adj u v :=
    (u (Fin.last m) = false ∧ v (Fin.last m) = false ∧ L.Adj (Fin.init u) (Fin.init v)) ∨
    (u (Fin.last m) = true ∧ v (Fin.last m) = true ∧ R.Adj (Fin.init u) (Fin.init v)) ∨
    (u (Fin.last m) ≠ v (Fin.last m) ∧ Fin.init u = Fin.init v ∧ Fin.init u ∉ C)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, hL⟩ | ⟨hu, hv, hR⟩ | ⟨hne, heq, hnot⟩
    · exact Or.inl ⟨hv, hu, hL.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hR.symm⟩)
    · exact Or.inr (Or.inr ⟨hne.symm, heq.symm, heq ▸ hnot⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hL⟩ | ⟨_, _, hR⟩ | ⟨hne, _, _⟩
    · exact L.loopless.irrefl _ hL
    · exact R.loopless.irrefl _ hR
    · exact hne rfl⟩

private lemma glued_le_hypercube {m : ℕ} {L R : SimpleGraph (Fin m → Bool)}
    {C : Finset (Fin m → Bool)}
    (hL : L ≤ hypercube m) (hR : R ≤ hypercube m) :
    glued L R C ≤ hypercube (m + 1) := by
  intro u v huv
  rw [hypercube_adj]
  have hhoriz : ∀ (hl : u (Fin.last m) = v (Fin.last m)),
      (hypercube m).Adj (Fin.init u) (Fin.init v) →
      (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i).card = 1 := by
    intro hl hadj
    rw [hypercube_adj] at hadj
    have hmap : (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i) =
        (Finset.univ.filter fun j : Fin m => Fin.init u j ≠ Fin.init v j).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ ?_ i
      · simp [hl]
      · intro j
        constructor
        · intro hne
          exact ⟨j, by simpa [Fin.init] using hne, rfl⟩
        · rintro ⟨j', hj', heq⟩
          have hjj' : j' = j := Fin.castSucc_injective m heq
          subst hjj'
          simpa [Fin.init] using hj'
    rw [hmap, Finset.card_map, hadj]
  rcases huv with ⟨hu, hv, hLa⟩ | ⟨hu, hv, hRa⟩ | ⟨hne, heq, _⟩
  · exact hhoriz (hu.trans hv.symm) (hL hLa)
  · exact hhoriz (hu.trans hv.symm) (hR hRa)
  · have hset : (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i) = {Fin.last m} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.lastCases ?_ ?_ i
      · simp [hne]
      · intro j
        have hjeq : u j.castSucc = v j.castSucc := congrFun heq j
        simp [hjeq, Fin.castSucc_ne_last]
    rw [hset, Finset.card_singleton]

private lemma c4_adj_01 : (cycleGraph 4).Adj 0 1 := by decide
private lemma c4_adj_12 : (cycleGraph 4).Adj 1 2 := by decide
private lemma c4_adj_23 : (cycleGraph 4).Adj 2 3 := by decide
private lemma c4_adj_30 : (cycleGraph 4).Adj 3 0 := by decide

private lemma glued_c4_free {m : ℕ} {L R : SimpleGraph (Fin m → Bool)}
    {C : Finset (Fin m → Bool)}
    (hL4 : ¬cycleGraph 4 ⊑ L) (hR4 : ¬cycleGraph 4 ⊑ R)
    (hCcov : ∀ u v, (L.Adj u v ∧ R.Adj u v) → u ∈ C ∨ v ∈ C) :
    ¬cycleGraph 4 ⊑ glued L R C := by
  rintro ⟨φ⟩
  let b : Fin 4 → Bool := fun i => φ i (Fin.last m)
  have h01 : (glued L R C).Adj (φ 0) (φ 1) := φ.toHom.map_rel c4_adj_01
  have h12 : (glued L R C).Adj (φ 1) (φ 2) := φ.toHom.map_rel c4_adj_12
  have h23 : (glued L R C).Adj (φ 2) (φ 3) := φ.toHom.map_rel c4_adj_23
  have h30 : (glued L R C).Adj (φ 3) (φ 0) := φ.toHom.map_rel c4_adj_30
  have hno_adj_vert : ∀ (i j k : Fin 4), i ≠ k →
      (glued L R C).Adj (φ i) (φ j) → (glued L R C).Adj (φ j) (φ k) →
      b i ≠ b j → b j ≠ b k → False := by
    intro i j k hik hij hjk hbij hbjk
    have hij' : Fin.init (φ i) = Fin.init (φ j) := by
      rcases hij with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, heq, _⟩
      · exact absurd (h1.trans h2.symm) hbij
      · exact absurd (h1.trans h2.symm) hbij
      · exact heq
    have hjk' : Fin.init (φ j) = Fin.init (φ k) := by
      rcases hjk with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, heq, _⟩
      · exact absurd (h1.trans h2.symm) hbjk
      · exact absurd (h1.trans h2.symm) hbjk
      · exact heq
    have hbik : φ i (Fin.last m) = φ k (Fin.last m) := by
      dsimp only [b] at hbij hbjk
      cases hi : φ i (Fin.last m) <;> cases hj : φ j (Fin.last m) <;> cases hk : φ k (Fin.last m) <;> simp_all
    have hphi : φ i = φ k := by
      rw [← snoc_init_last (φ i), ← snoc_init_last (φ k), hij'.trans hjk', hbik]
    exact hik (φ.injective hphi)
  have hno_opp : ∀ (u0 u1 u2 u3 : Fin (m + 1) → Bool),
      (glued L R C).Adj u0 u1 → (glued L R C).Adj u1 u2 →
      (glued L R C).Adj u2 u3 → (glued L R C).Adj u3 u0 →
      u0 (Fin.last m) = false → u1 (Fin.last m) = false →
      u2 (Fin.last m) = true → u3 (Fin.last m) = true → False := by
    intro u0 u1 u2 u3 ha hb hc hd h0 h1 h2 h3
    have hLa : L.Adj (Fin.init u0) (Fin.init u1) := by
      rcases ha with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact h
      · rw [h0] at h; cases h
      · exact absurd (h0.trans h1.symm) h
    have hvb : Fin.init u1 = Fin.init u2 ∧ Fin.init u1 ∉ C := by
      rcases hb with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, heq, hnot⟩
      · rw [h2] at h; cases h
      · rw [h1] at h; cases h
      · exact ⟨heq, hnot⟩
    have hRc : R.Adj (Fin.init u2) (Fin.init u3) := by
      rcases hc with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
      · rw [h2] at h; cases h
      · exact h
      · exact absurd (h2.trans h3.symm) h
    have hvd : Fin.init u3 = Fin.init u0 ∧ Fin.init u3 ∉ C := by
      rcases hd with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, heq, hnot⟩
      · rw [h3] at h; cases h
      · rw [h0] at h; cases h
      · exact ⟨heq, hnot⟩
    have hRab : R.Adj (Fin.init u0) (Fin.init u1) := by
      rw [← hvd.1, hvb.1]
      exact hRc.symm
    rcases hCcov (Fin.init u0) (Fin.init u1) ⟨hLa, hRab⟩ with hu0 | hu1
    · exact hvd.2 (hvd.1.symm ▸ hu0)
    · exact hvb.2 hu1
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3
  · -- F F F F -> C4 ⊑ L
    have hall : ∀ i : Fin 4, φ i (Fin.last m) = false := by
      intro i; fin_cases i <;> assumption
    apply hL4
    refine ⟨⟨⟨fun i => Fin.init (φ i), ?_⟩, ?_⟩⟩
    · intro i j hij
      have hG : (glued L R C).Adj (φ i) (φ j) := φ.toHom.map_rel hij
      rcases hG with ⟨_, _, hL⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hL
      · rw [hall i] at h; cases h
      · exact absurd ((hall i).trans (hall j).symm) h
    · intro i j hij
      apply φ.injective
      change φ i = φ j
      change Fin.init (φ i) = Fin.init (φ j) at hij
      rw [← snoc_init_last (φ i), ← snoc_init_last (φ j), hij, hall i, hall j]
  · exact hno_adj_vert 2 3 0 (by decide) h23 h30 (by simp [hb2, hb3]) (by simp [hb3, hb0])
  · exact hno_adj_vert 1 2 3 (by decide) h12 h23 (by simp [hb1, hb2]) (by simp [hb2, hb3])
  · exact hno_opp (φ 0) (φ 1) (φ 2) (φ 3) h01 h12 h23 h30 hb0 hb1 hb2 hb3
  · exact hno_adj_vert 0 1 2 (by decide) h01 h12 (by simp [hb0, hb1]) (by simp [hb1, hb2])
  · exact hno_adj_vert 0 1 2 (by decide) h01 h12 (by simp [hb0, hb1]) (by simp [hb1, hb2])
  · exact hno_opp (φ 3) (φ 0) (φ 1) (φ 2) h30 h01 h12 h23 hb3 hb0 hb1 hb2
  · exact hno_adj_vert 3 0 1 (by decide) h30 h01 (by simp [hb3, hb0]) (by simp [hb0, hb1])
  · exact hno_adj_vert 3 0 1 (by decide) h30 h01 (by simp [hb3, hb0]) (by simp [hb0, hb1])
  · exact hno_opp (φ 1) (φ 2) (φ 3) (φ 0) h12 h23 h30 h01 hb1 hb2 hb3 hb0
  · exact hno_adj_vert 0 1 2 (by decide) h01 h12 (by simp [hb0, hb1]) (by simp [hb1, hb2])
  · exact hno_adj_vert 0 1 2 (by decide) h01 h12 (by simp [hb0, hb1]) (by simp [hb1, hb2])
  · exact hno_opp (φ 2) (φ 3) (φ 0) (φ 1) h23 h30 h01 h12 hb2 hb3 hb0 hb1
  · exact hno_adj_vert 1 2 3 (by decide) h12 h23 (by simp [hb1, hb2]) (by simp [hb2, hb3])
  · exact hno_adj_vert 2 3 0 (by decide) h23 h30 (by simp [hb2, hb3]) (by simp [hb3, hb0])
  · -- T T T T -> C4 ⊑ R
    have hall : ∀ i : Fin 4, φ i (Fin.last m) = true := by
      intro i; fin_cases i <;> assumption
    apply hR4
    refine ⟨⟨⟨fun i => Fin.init (φ i), ?_⟩, ?_⟩⟩
    · intro i j hij
      have hG : (glued L R C).Adj (φ i) (φ j) := φ.toHom.map_rel hij
      rcases hG with ⟨h, _, _⟩ | ⟨_, _, hR⟩ | ⟨h, _, _⟩
      · rw [hall i] at h; cases h
      · exact hR
      · exact absurd ((hall i).trans (hall j).symm) h
    · intro i j hij
      apply φ.injective
      change φ i = φ j
      change Fin.init (φ i) = Fin.init (φ j) at hij
      rw [← snoc_init_last (φ i), ← snoc_init_last (φ j), hij, hall i, hall j]

private lemma glued_edgeSet_ncard {m : ℕ} (L R : SimpleGraph (Fin m → Bool))
    (C : Finset (Fin m → Bool)) :
    (glued L R C).edgeSet.ncard = L.edgeSet.ncard + R.edgeSet.ncard + (2 ^ m - C.card) := by
  let EL : Set (Sym2 (Fin (m + 1) → Bool)) := Sym2.map bot '' L.edgeSet
  let ER : Set (Sym2 (Fin (m + 1) → Bool)) := Sym2.map top '' R.edgeSet
  let EV : Set (Sym2 (Fin (m + 1) → Bool)) := (fun x => s(bot x, top x)) '' {x : Fin m → Bool | x ∉ C}
  have hunion : (glued L R C).edgeSet = (EL ∪ ER) ∪ EV := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, EL, ER, EV, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro huv
      rcases huv with ⟨hu, hv, hL⟩ | ⟨hu, hv, hR⟩ | ⟨hne, heq, hnot⟩
      · left; left
        refine ⟨s(Fin.init u, Fin.init v), hL, ?_⟩
        simp only [Sym2.map_mk, bot]
        have hu' : Fin.snoc (Fin.init u) false = u := by rw [← hu, snoc_init_last u]
        have hv' : Fin.snoc (Fin.init v) false = v := by rw [← hv, snoc_init_last v]
        rw [hu', hv']
      · left; right
        refine ⟨s(Fin.init u, Fin.init v), hR, ?_⟩
        simp only [Sym2.map_mk, top]
        have hu' : Fin.snoc (Fin.init u) true = u := by rw [← hu, snoc_init_last u]
        have hv' : Fin.snoc (Fin.init v) true = v := by rw [← hv, snoc_init_last v]
        rw [hu', hv']
      · right
        refine ⟨Fin.init u, hnot, ?_⟩
        cases hu : u (Fin.last m) <;> cases hv : v (Fin.last m)
        · exact absurd (hu.trans hv.symm) hne
        · simp only [bot, top]
          rw [← hu, snoc_init_last u, heq, ← hv, snoc_init_last v]
        · simp only [bot, top]
          rw [Sym2.eq_swap, ← hu, snoc_init_last u, heq, ← hv, snoc_init_last v]
        · exact absurd (hu.trans hv.symm) hne
    · rintro ((⟨e', he', heq⟩ | ⟨e', he', heq⟩) | ⟨x, hx, heq⟩)
      · refine Sym2.ind (fun a b => ?_) e' he' heq
        intro hab hpair
        simp only [Sym2.map_mk, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨by simp [bot], by simp [bot], by simpa [bot] using hab⟩
        · exact Or.inl ⟨by simp [bot], by simp [bot], by simpa [bot] using hab.symm⟩
      · refine Sym2.ind (fun a b => ?_) e' he' heq
        intro hab hpair
        simp only [Sym2.map_mk, Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨by simp [top], by simp [top], by simpa [top] using hab⟩)
        · exact Or.inr (Or.inl ⟨by simp [top], by simp [top], by simpa [top] using hab.symm⟩)
      · simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨by simp [bot, top], by simp [bot, top], by simpa [bot] using hx⟩)
        · exact Or.inr (Or.inr ⟨by simp [bot, top], by simp [bot, top], by simpa [top] using hx⟩)
  have hdisj_LR : Disjoint EL ER := by
    rw [Set.disjoint_left]
    rintro e ⟨e1, _, rfl⟩ ⟨e2, _, h⟩
    refine Sym2.ind (fun a b => ?_) e1 h
    refine Sym2.ind (fun c d => ?_) e2
    intro hpair
    simp only [Sym2.map_mk, Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrFun h1 (Fin.last m); simp [bot, top] at this
    · have := congrFun h1 (Fin.last m); simp [bot, top] at this
  have hdisj_LR_V : Disjoint (EL ∪ ER) EV := by
    rw [Set.disjoint_left]
    rintro e (⟨e1, _, rfl⟩ | ⟨e1, _, rfl⟩) ⟨x, _, h⟩
    · refine Sym2.ind (fun a b => ?_) e1 h
      intro hpair
      simp only [Sym2.map_mk, Sym2.eq_iff] at hpair
      rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := congrFun h2 (Fin.last m); simp [bot, top] at this
      · have := congrFun h2 (Fin.last m); simp [bot, top] at this
    · refine Sym2.ind (fun a b => ?_) e1 h
      intro hpair
      simp only [Sym2.map_mk, Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrFun h1 (Fin.last m); simp [bot, top] at this
      · have := congrFun h1 (Fin.last m); simp [bot, top] at this
  have hvinj : Function.Injective (fun x : Fin m → Bool => s(bot x, top x)) := by
    intro x y h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact bot_injective h1
    · have := congrFun h1 (Fin.last m); simp [bot, top] at this
  rw [hunion, Set.ncard_union_eq hdisj_LR_V (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_LR (Set.toFinite _) (Set.toFinite _)]
  have hEL : EL.ncard = L.edgeSet.ncard :=
    Set.ncard_image_of_injective L.edgeSet (Sym2.map.injective bot_injective)
  have hER : ER.ncard = R.edgeSet.ncard :=
    Set.ncard_image_of_injective R.edgeSet (Sym2.map.injective top_injective)
  have hEV : EV.ncard = 2 ^ m - C.card := by
    rw [Set.ncard_image_of_injective _ hvinj]
    have hset : ({x : Fin m → Bool | x ∉ C} : Set (Fin m → Bool)) = ((Finset.univ \ C : Finset (Fin m → Bool)) : Set (Fin m → Bool)) := by
      ext x; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_sdiff]
    simp
  rw [hEL, hER, hEV]

theorem erdos86_H2 : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H2 := by
  intro m B L R hL hR hL4 hR4 hB
  let E : (Fin m → Bool) → (Fin m → Bool) → Prop := fun u v => L.Adj u v ∧ R.Adj u v
  have hEsym : ∀ u v, E u v → E v u := fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  have hEbip : ∀ u v, E u v → side u ≠ side v := fun _ _ ⟨h1, _⟩ => hypercube_adj_side_ne (hL h1)
  obtain ⟨C, M, hCcov, hME, hMdisj, hMcard⟩ := konig_bipartite E hEsym side hEbip
  refine ⟨M, hME, hMdisj, ?_⟩
  have hGcap : (glued L R C).edgeSet.ncard ≤ B :=
    hB (glued L R C) (glued_le_hypercube hL hR) (glued_c4_free hL4 hR4 hCcov)
  rw [glued_edgeSet_ncard] at hGcap
  have hCle : C.card ≤ 2 ^ m := by
    calc C.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ C
      _ = 2 ^ m := by simp
  have hnat : L.edgeSet.ncard + R.edgeSet.ncard + 2 ^ m ≤ B + M.card := by
    omega
  exact_mod_cast hnat

end Erdos86H2Proof

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H2 :=
  Erdos86H2Proof.erdos86_H2
