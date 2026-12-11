import OMAStatements.S_mo_469151

open OMA.S_mo_469151

theorem OMA.solution : type_of% @OMA.S_mo_469151.main := by
  have hcomp_slide : ∀ m n (p q : Pairs m n), Slide m n p q → composite p = composite q := by
    intro m n p q h
    cases h with
    | move c d f u g =>
      ext i
      rfl
  let toInj : ∀ m n, Coend m n → Inj m n := fun m n =>
    Quot.lift composite (hcomp_slide m n)
  let fromInj : ∀ m n, Inj m n → Coend m n := fun m n h =>
    have hmn : m ≤ n := by
      have hc := Fintype.card_le_of_injective h h.injective
      simp only [Fintype.card_fin] at hc
      omega
    Quot.mk _ ⟨⟨m, le_rfl, hmn⟩, h, RelEmbedding.refl _⟩
  let E : ∀ m n, Coend m n ≃ Inj m n := fun m n =>
    { toFun := toInj m n
      invFun := fromInj m n
      left_inv := by
        intro x
        induction x using Quot.ind with
        | _ p =>
          rcases p with ⟨c, g, f⟩
          have hmn : m ≤ n := le_trans c.2.1 c.2.2
          have hslide : Slide m n ⟨⟨m, le_rfl, hmn⟩, f.trans g, RelEmbedding.refl _⟩
              ⟨c, g, (RelEmbedding.refl _).trans f⟩ :=
            Slide.move ⟨m, le_rfl, hmn⟩ c (RelEmbedding.refl _) f g
          have hrf : (RelEmbedding.refl (· ≤ ·)).trans f = f := by
            ext i
            rfl
          rw [hrf] at hslide
          exact Quot.sound hslide
      right_inv := by
        intro h
        ext i
        rfl }
  refine ⟨⟨E, ?_, ?_⟩, ?_, ?_⟩
  · intro m n p
    rfl
  · refine ⟨fun m => (E m m).symm (RelEmbedding.refl _),
      fun f g => (E _ _).symm ((E _ _ f).trans (E _ _ g)), ?_, ?_, ?_, ?_⟩
    · intro m
      exact (E m m).apply_symm_apply _
    · intro l m n f g
      exact (E l n).apply_symm_apply _
    · intro m n f
      constructor
      · apply (E m n).injective
        rw [(E m n).apply_symm_apply, (E m m).apply_symm_apply]
        ext i
        rfl
      · apply (E m n).injective
        rw [(E m n).apply_symm_apply, (E n n).apply_symm_apply]
        ext i
        rfl
    · intro k l m n f g h
      apply (E k n).injective
      simp only [Equiv.apply_symm_apply]
      ext i
      rfl
  · intro hall
    obtain ⟨e⟩ := hall 0 1 (by omega)
    have hcard_faces : Fintype.card (Faces 0 1) = 2 := by
      have eF : Faces 0 1 ≃ Bool :=
        { toFun := fun ⟨f, _⟩ => (f 0).getD false
          invFun := fun b => ⟨fun _ => some b, by simp⟩
          left_inv := by
            rintro ⟨f, hf⟩
            apply Subtype.ext
            funext i
            have hi : i = 0 := Fin.ext (by omega)
            subst hi
            cases h0 : f 0 with
            | some b => simp [h0]
            | none =>
              have hmem : (0 : Fin 1) ∈ Finset.univ.filter (fun i => f i = none) := by
                simp [h0]
              have hpos := Finset.card_pos.mpr ⟨0, hmem⟩
              omega
          right_inv := fun b => rfl }
      rw [Fintype.card_congr eF, Fintype.card_bool]
    let i0 : Inj 0 1 := ⟨⟨fun _ => 0, fun a b _ => Fin.ext (by omega)⟩,
      by intro a b; simp [show a = b from Fin.ext (by omega)]⟩
    let i1 : Inj 0 1 := ⟨⟨fun _ => 1, fun a b _ => Fin.ext (by omega)⟩,
      by intro a b; simp [show a = b from Fin.ext (by omega)]⟩
    let p1 : Pairs 0 1 := ⟨⟨0, le_rfl, Nat.zero_le 1⟩, i0, RelEmbedding.refl _⟩
    let p2 : Pairs 0 1 := ⟨⟨0, le_rfl, Nat.zero_le 1⟩, i1, RelEmbedding.refl _⟩
    let p3 : Pairs 0 1 := ⟨⟨1, Nat.zero_le 1, le_rfl⟩, RelEmbedding.refl _, i0⟩
    have h12 : p1 ≠ p2 := by
      intro h
      have := congrArg (fun p => p.2.1 0) h
      exact absurd this (by decide)
    have h13 : p1 ≠ p3 := by
      intro h
      have := congrArg (fun p => p.1.val) h
      simp [p1, p3] at this
    have h23 : p2 ≠ p3 := by
      intro h
      have := congrArg (fun p => p.1.val) h
      simp [p2, p3] at this
    have h3 : ({e p1, e p2, e p3} : Finset (Faces 0 1)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [e.injective.ne h23]
      · simp [e.injective.ne h12, e.injective.ne h13]
    have hle : ({e p1, e p2, e p3} : Finset (Faces 0 1)).card ≤ Fintype.card (Faces 0 1) :=
      Finset.card_le_univ _
    omega
  · intro hall
    obtain ⟨e⟩ := hall 0 2 (by omega)
    have eI : Inj 0 2 ≃ Fin 3 :=
      { toFun := fun f => f 0
        invFun := fun k => ⟨⟨fun _ => k, fun a b _ => Fin.ext (by omega)⟩,
          by intro a b; simp [show a = b from Fin.ext (by omega)]⟩
        left_inv := fun f => by ext i; rw [show i = 0 from Fin.ext (by omega)]; rfl
        right_inv := fun k => rfl }
    have eF : Faces 0 2 ≃ (Fin 2 → Bool) :=
      { toFun := fun ⟨f, _⟩ i => (f i).getD false
        invFun := fun g => ⟨fun i => some (g i), by simp⟩
        left_inv := by
          rintro ⟨f, hf⟩
          apply Subtype.ext
          funext i
          cases hi : f i with
          | some b => simp [hi]
          | none =>
            have hmem : i ∈ Finset.univ.filter (fun j => f j = none) := by simp [hi]
            have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
            omega
        right_inv := fun g => rfl }
    have e34 : Fin 3 ≃ (Fin 2 → Bool) := eI.symm.trans ((E 0 2).symm.trans (e.trans eF))
    have hcard := Fintype.card_congr e34
    simp at hcard
