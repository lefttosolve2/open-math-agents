import OMAStatements.S_mo_492094
import Mathlib

/-!
The two conjuncts are the same claim with C and D exchanged. For S = A × C ∪ B × D, each horizontal
row of S is a continuous image of A or of B, hence preconnected, so it lies on one side of any
separation (U, V) of S. The set of heights whose row is on the U side is open (using a point of B in
the closure of A and the density of C) and so is its complement; Y is connected, so all rows are on
one side.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C0 D0 _ _ hCD hdCD hA hpA _ hBA hC hD
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨b0, hb0B, hb0cl⟩ := hBA
  have key : ∀ C D : Set Y, C ∪ D = univ → Disjoint C D → Dense C →
      IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) := by
    intro C D hCD hdisj hCd
    have hcov : ∀ y, y ∈ C ∨ y ∈ D := fun y => by
      have := mem_univ y
      rw [← hCD] at this
      exact this
    have hdj : ∀ y, y ∈ C → y ∈ D → False := fun y h1 h2 => Set.disjoint_left.1 hdisj h1 h2
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hCd.nonempty
      exact ⟨(a0, c), Or.inl ⟨ha0, hc⟩⟩
    rw [isPreconnected_iff_subset_of_disjoint]
    have rowA : ∀ O O' : Set (X × Y), IsOpen O → IsOpen O' → (A ×ˢ C ∪ B ×ˢ D) ⊆ O ∪ O' →
        (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') = ∅ →
        ∀ y ∈ C, ∀ a ∈ A, (a, y) ∈ O → ∀ a' ∈ A, (a', y) ∈ O := by
      intro O O' hO hO' hs he y hy a ha haO
      have hpre : IsPreconnected ((fun x => (x, y)) '' A) :=
        hpA.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hsubR : (fun x => (x, y)) '' A ⊆ (A ×ˢ C ∪ B ×ˢ D) := by
        rintro _ ⟨x, hx, rfl⟩
        exact Or.inl ⟨hx, hy⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 hpre O O' hO hO' (hsubR.trans hs)
        (subset_empty_iff.1 ((inter_subset_inter_left _ hsubR).trans he.subset)) with h | h
      · intro a' ha'
        exact h ⟨a', ha', rfl⟩
      · exfalso
        have : (a, y) ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') := ⟨Or.inl ⟨ha, hy⟩, haO, h ⟨a, ha, rfl⟩⟩
        rw [he] at this
        exact this
    have rowB : ∀ O O' : Set (X × Y), IsOpen O → IsOpen O' → (A ×ˢ C ∪ B ×ˢ D) ⊆ O ∪ O' →
        (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') = ∅ →
        ∀ y ∈ D, ∀ b ∈ B, (b, y) ∈ O → ∀ b' ∈ B, (b', y) ∈ O := by
      intro O O' hO hO' hs he y hy b hb hbO
      have hpre : IsPreconnected ((fun x => (x, y)) '' B) :=
        ‹IsPreconnected B›.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hsubR : (fun x => (x, y)) '' B ⊆ (A ×ˢ C ∪ B ×ˢ D) := by
        rintro _ ⟨x, hx, rfl⟩
        exact Or.inr ⟨hx, hy⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 hpre O O' hO hO' (hsubR.trans hs)
        (subset_empty_iff.1 ((inter_subset_inter_left _ hsubR).trans he.subset)) with h | h
      · intro b' hb'
        exact h ⟨b', hb', rfl⟩
      · exfalso
        have : (b, y) ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') := ⟨Or.inr ⟨hb, hy⟩, hbO, h ⟨b, hb, rfl⟩⟩
        rw [he] at this
        exact this
    have L1 : ∀ O O' : Set (X × Y), IsOpen O → IsOpen O' → (A ×ˢ C ∪ B ×ˢ D) ⊆ O ∪ O' →
        (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') = ∅ → ∀ y ∈ D, (b0, y) ∈ O →
        ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∀ y' ∈ W,
          (y' ∈ C → ∀ a ∈ A, (a, y') ∈ O) ∧ (y' ∈ D → ∀ b ∈ B, (b, y') ∈ O) := by
      intro O O' hO hO' hs he y _ hbO
      obtain ⟨N, W, hN, hW, hbN, hyW, hNW⟩ := isOpen_prod_iff.1 hO b0 y hbO
      obtain ⟨a, haN, haA⟩ := mem_closure_iff.1 hb0cl N hN hbN
      exact ⟨W, hW, hyW, fun y' hy' =>
        ⟨fun hc => rowA O O' hO hO' hs he y' hc a haA (hNW ⟨haN, hy'⟩),
         fun hd => rowB O O' hO hO' hs he y' hd b0 hb0B (hNW ⟨hbN, hy'⟩)⟩⟩
    have L2 : ∀ O O' : Set (X × Y), IsOpen O → IsOpen O' → (A ×ˢ C ∪ B ×ˢ D) ⊆ O ∪ O' →
        (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') = ∅ → ∀ y ∈ C, (a0, y) ∈ O →
        ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∀ y' ∈ W,
          (y' ∈ C → ∀ a ∈ A, (a, y') ∈ O) ∧ (y' ∈ D → ∀ b ∈ B, (b, y') ∈ O) := by
      intro O O' hO hO' hs he y _ haO
      obtain ⟨N, W, hN, hW, haN, hyW, hNW⟩ := isOpen_prod_iff.1 hO a0 y haO
      refine ⟨W, hW, hyW, fun y' hy' =>
        ⟨fun hc => rowA O O' hO hO' hs he y' hc a0 ha0 (hNW ⟨haN, hy'⟩), fun hd => ?_⟩⟩
      have hS : (b0, y') ∈ (A ×ˢ C ∪ B ×ˢ D) := Or.inr ⟨hb0B, hd⟩
      rcases hs hS with h | h
      · exact rowB O O' hO hO' hs he y' hd b0 hb0B h
      · exfalso
        have hs' : (A ×ˢ C ∪ B ×ˢ D) ⊆ O' ∪ O := fun p hp => by
          rcases hs hp with h1 | h1
          exacts [Or.inr h1, Or.inl h1]
        have he' : (A ×ˢ C ∪ B ×ˢ D) ∩ (O' ∩ O) = ∅ := by
          rw [inter_comm O' O]
          exact he
        obtain ⟨W', hW', hyW', hP⟩ := L1 O' O hO' hO hs' he' y' hd h
        obtain ⟨c, hcC, hcW⟩ := hCd.exists_mem_open (hW.inter hW') ⟨y', hy', hyW'⟩
        have h1 : (a0, c) ∈ O := hNW ⟨haN, hcW.1⟩
        have h2 : (a0, c) ∈ O' := (hP c hcW.2).1 hcC a0 ha0
        have : (a0, c) ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') := ⟨Or.inl ⟨ha0, hcC⟩, h1, h2⟩
        rw [he] at this
        exact this
    have opn : ∀ O O' : Set (X × Y), IsOpen O → IsOpen O' → (A ×ˢ C ∪ B ×ˢ D) ⊆ O ∪ O' →
        (A ×ˢ C ∪ B ×ˢ D) ∩ (O ∩ O') = ∅ →
        IsOpen {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ O) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ O)} := by
      intro O O' hO hO' hs he
      refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
      rcases hcov y with hc | hd
      · obtain ⟨W, hW, hyW, hP⟩ := L2 O O' hO hO' hs he y hc (hy.1 hc a0 ha0)
        exact ⟨W, fun y' hy' => hP y' hy', hW, hyW⟩
      · obtain ⟨W, hW, hyW, hP⟩ := L1 O O' hO hO' hs he y hd (hy.2 hd b0 hb0B)
        exact ⟨W, fun y' hy' => hP y' hy', hW, hyW⟩
    intro U V hU hV hsub hempty
    have hsubV : (A ×ˢ C ∪ B ×ˢ D) ⊆ V ∪ U := fun p hp => by
      rcases hsub hp with h1 | h1
      exacts [Or.inr h1, Or.inl h1]
    have hemptyV : (A ×ˢ C ∪ B ×ˢ D) ∩ (V ∩ U) = ∅ := by
      rw [inter_comm V U]
      exact hempty
    have cover : ∀ y, ((y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)) ∨
        ((y ∈ C → ∀ a ∈ A, (a, y) ∈ V) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ V)) := by
      intro y
      rcases hcov y with hc | hd
      · rcases hsub (Or.inl ⟨ha0, hc⟩ : (a0, y) ∈ (A ×ˢ C ∪ B ×ˢ D)) with h | h
        · exact Or.inl ⟨fun _ => rowA U V hU hV hsub hempty y hc a0 ha0 h,
            fun hd => (hdj y hc hd).elim⟩
        · exact Or.inr ⟨fun _ => rowA V U hV hU hsubV hemptyV y hc a0 ha0 h,
            fun hd => (hdj y hc hd).elim⟩
      · rcases hsub (Or.inr ⟨hb0B, hd⟩ : (b0, y) ∈ (A ×ˢ C ∪ B ×ˢ D)) with h | h
        · exact Or.inl ⟨fun hc => (hdj y hc hd).elim,
            fun _ => rowB U V hU hV hsub hempty y hd b0 hb0B h⟩
        · exact Or.inr ⟨fun hc => (hdj y hc hd).elim,
            fun _ => rowB V U hV hU hsubV hemptyV y hd b0 hb0B h⟩
    have disj : ∀ y, ((y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)) →
        ((y ∈ C → ∀ a ∈ A, (a, y) ∈ V) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ V)) → False := by
      intro y hu hv
      rcases hcov y with hc | hd
      · have : (a0, y) ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (U ∩ V) :=
          ⟨Or.inl ⟨ha0, hc⟩, hu.1 hc a0 ha0, hv.1 hc a0 ha0⟩
        rw [hempty] at this
        exact this
      · have : (b0, y) ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (U ∩ V) :=
          ⟨Or.inr ⟨hb0B, hd⟩, hu.2 hd b0 hb0B, hv.2 hd b0 hb0B⟩
        rw [hempty] at this
        exact this
    have hcompl : {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)}ᶜ =
        {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ V) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ V)} := by
      ext y
      constructor
      · intro h
        exact (cover y).resolve_left h
      · intro h h'
        exact disj y h' h
    have hclosed : IsClosed
        {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)} := by
      rw [← isOpen_compl_iff, hcompl]
      exact opn V U hV hU hsubV hemptyV
    rcases isClopen_iff.1 ⟨hclosed, opn U V hU hV hsub hempty⟩ with h | h
    · right
      rintro ⟨x, y⟩ hp
      have hv := (cover y).resolve_left (fun hu :
          y ∈ {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)} => by
        rw [h] at hu
        exact hu)
      rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hv.1 hy x hx
      · exact hv.2 hy x hx
    · left
      rintro ⟨x, y⟩ hp
      have hu : y ∈ {y | (y ∈ C → ∀ a ∈ A, (a, y) ∈ U) ∧ (y ∈ D → ∀ b ∈ B, (b, y) ∈ U)} := by
        rw [h]
        exact mem_univ y
      rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hu.1 hy x hx
      · exact hu.2 hy x hx
  refine ⟨key C0 D0 hCD hdCD hC, key D0 C0 ?_ hdCD.symm hD⟩
  rw [union_comm]
  exact hCD
