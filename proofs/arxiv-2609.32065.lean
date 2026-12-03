import OMAStatements.S_arxiv_2609_32065

open OMA.S_arxiv_2609_32065

private theorem image_involution_eq_iff {α : Type*} [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) (S : Finset α) :
    S.image f = S ↔ ∀ x, f x ∈ S ↔ x ∈ S := by
  constructor
  · intro hs x
    constructor
    · intro hx
      rw [← hs]
      exact Finset.mem_image.mpr ⟨f x, hx, hf x⟩
    · intro hx
      rw [← hs]
      exact Finset.mem_image_of_mem f hx
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (h y).mpr hy
    · intro hx
      exact Finset.mem_image.mpr ⟨f x, (h x).mpr hx, hf x⟩

private def blockSlice {r : ℕ} (S : Finset (Fin r × Fin 4)) (i : Fin r) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => (i, j) ∈ S)

private theorem mem_blockSlice {r : ℕ} (S : Finset (Fin r × Fin 4)) (i : Fin r) (j : Fin 4) :
    j ∈ blockSlice S i ↔ (i, j) ∈ S := by
  simp [blockSlice]

private theorem image_eq_iff_blocks {r : ℕ} (S : Finset (Fin r × Fin 4))
    (g : Fin 4 → Fin 4) (hg : Function.Involutive g) :
    S.image (fun x => (x.1, g x.2)) = S ↔ ∀ i, (blockSlice S i).image g = blockSlice S i := by
  have h : Function.Involutive (fun x : Fin r × Fin 4 => (x.1, g x.2)) :=
    fun x => Prod.ext rfl (hg x.2)
  rw [image_involution_eq_iff h]
  simp only [image_involution_eq_iff hg, mem_blockSlice]
  exact ⟨fun h i j => h (i, j), fun h x => h x.1 x.2⟩

private theorem count_blocks (r : ℕ) (P : Finset (Fin 4) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun S : Finset (Fin r × Fin 4) => ∀ i, P (blockSlice S i))).card =
    (Finset.univ.filter P).card ^ r := by
  let assemble (blocks : Fin r → {s : Finset (Fin 4) // P s}) : Finset (Fin r × Fin 4) :=
    Finset.univ.filter (fun x => x.2 ∈ (blocks x.1).1)
  have hSlice (blocks : Fin r → {s : Finset (Fin 4) // P s}) (i : Fin r) :
      blockSlice (assemble blocks) i = (blocks i).1 := by
    ext j
    simp [mem_blockSlice, assemble]
  let e : {S : Finset (Fin r × Fin 4) // ∀ i, P (blockSlice S i)} ≃
      (Fin r → {s : Finset (Fin 4) // P s}) :=
    { toFun := fun S i => ⟨blockSlice S.1 i, S.2 i⟩
      invFun := fun blocks => ⟨assemble blocks, fun i => (hSlice blocks i).symm ▸ (blocks i).2⟩
      left_inv := by
        intro S
        apply Subtype.ext
        ext x
        simp [assemble, mem_blockSlice]
      right_inv := by
        intro blocks
        funext i
        exact Subtype.ext (hSlice blocks i) }
  rw [← Fintype.card_subtype (fun S : Finset (Fin r × Fin 4) => ∀ i, P (blockSlice S i)),
    ← Fintype.card_subtype P, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private theorem tPos_involutive : Function.Involutive tPos := by
  change ∀ i, tPos (tPos i) = i
  decide

private theorem rtPos_involutive : Function.Involutive rtPos := by
  change ∀ i, rtPos (rtPos i) = i
  decide

private theorem tBlockCount :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => S.image tPos = S)).card = 4 := by
  decide

private theorem rtBlockCount :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => S.image rtPos = S)).card = 4 := by
  decide

private theorem bothBlockCount :
    ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S =>
      S.image tPos = S ∧ S.image rtPos = S)).card = 2 := by
  decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main := by
  intro r
  let T (S : Finset (Fin r × Fin 4)) := S.image tAct = S
  let R (S : Finset (Fin r × Fin 4)) := S.image rtAct = S
  have hT S : T S ↔ ∀ i, (blockSlice S i).image tPos = blockSlice S i :=
    image_eq_iff_blocks S tPos tPos_involutive
  have hR S : R S ↔ ∀ i, (blockSlice S i).image rtPos = blockSlice S i :=
    image_eq_iff_blocks S rtPos rtPos_involutive
  let U : Finset (Finset (Fin r × Fin 4)) := Finset.univ
  have hTc : (U.filter T).card = 4 ^ r := by
    simp_rw [hT]
    exact (count_blocks r (fun S => S.image tPos = S)).trans (congrArg (· ^ r) tBlockCount)
  have hRc : (U.filter R).card = 4 ^ r := by
    simp_rw [hR]
    exact (count_blocks r (fun S => S.image rtPos = S)).trans (congrArg (· ^ r) rtBlockCount)
  have hBoth : (U.filter (fun S => T S ∧ R S)).card = 2 ^ r := by
    simp_rw [hT, hR, ← forall_and]
    exact (count_blocks r (fun S => S.image tPos = S ∧ S.image rtPos = S)).trans
      (congrArg (· ^ r) bothBlockCount)
  let Stable := U.filter (fun S => T S ∨ R S)
  have hStable : Stable.card + 2 ^ r = 4 ^ r + 4 ^ r := by
    have h := Finset.card_union_add_card_inter (U.filter T) (U.filter R)
    rw [← Finset.filter_or, ← Finset.filter_and, hBoth, hTc, hRc] at h
    exact h
  have hEmpty : ∅ ∈ Stable := by
    simp [Stable, U, T]
  have hNonempty : U.filter (fun S => S.Nonempty ∧ (T S ∨ R S)) = Stable.erase ∅ := by
    ext S
    simp [Stable, U, Finset.nonempty_iff_ne_empty]
  change (U.filter (fun S => S.Nonempty ∧ (T S ∨ R S))).card = _
  rw [hNonempty, Finset.card_erase_of_mem hEmpty]
  omega
