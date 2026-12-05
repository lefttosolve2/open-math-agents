import OMAStatements.S_mo_468146

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_468146 Finset

private theorem column_iff {α : Type*} [DecidableEq α] (S T : Finset α) :
    T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
  simp [columns, Finset.nonempty_iff_ne_empty]

private theorem weights {α : Type*} [DecidableEq α] {S : Finset α}
    {P : Finset (Finset α)} {x : Finset α → Bool}
    (sub : P ⊆ columns S) (inc : ∀ T, x T = true ↔ T ∈ P) (w : Finset α → ℝ) :
    (∑ T ∈ columns S, if x T = true then w T else 0) = ∑ T ∈ P, w T := by
  rw [← Finset.sum_filter]
  congr 1
  ext T
  simp only [mem_filter, inc, and_iff_right_of_imp (fun h => sub h)]

private theorem feasible {α : Type*} [DecidableEq α] {S : Finset α}
    {P : Finset (Finset α)} {x : Finset α → Bool} {g : ℕ} {z : Finset α → ℝ} {D : ℝ}
    (sub : P ⊆ columns S) (inc : ∀ T, x T = true ↔ T ∈ P) :
    PartitionOK S g z D P ↔ BinaryOK S g z D x := by
  have filtered : (columns S).filter (fun T => x T = true) = P := by
    ext T
    simp only [mem_filter, inc, and_iff_right_of_imp (fun h => sub h)]
  have count : (∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0) = P.card := by
    rw [← Finset.sum_filter, filtered]
    simp
  have row (a : α) :
      (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) = 1 ↔
        ∃! T : Finset α, T ∈ P ∧ a ∈ T := by
    have eq : (columns S).filter (fun T => x T = true ∧ a ∈ T) = P.filter (a ∈ ·) := by
      ext T
      simp only [mem_filter, inc]
      exact ⟨fun h => h.2, fun h => ⟨sub h.1, h⟩⟩
    rw [← Finset.sum_filter, eq]
    simp [Finset.card_eq_one_iff_existsUnique]
  unfold PartitionOK BinaryOK
  rw [count, weights sub inc]
  exact ⟨fun h => ⟨fun T hx => sub ((inc T).mp hx), fun a ha => (row a).mpr (h.2.1 a ha),
    h.2.2⟩, fun h => ⟨fun T hT => (column_iff S T).mp (sub hT),
    fun a ha => (row a).mp (h.2.1 a ha), h.2.2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  let encode (P : Finset (Finset α)) (T : Finset α) := decide (T ∈ P)
  let decode (x : Finset α → Bool) := (columns S).filter (fun T => x T = true)
  have henc (P : Finset (Finset α)) (T : Finset α) : encode P T = true ↔ T ∈ P := by
    simp [encode]
  have hsub {P} (hp : PartitionOK S g z D P) : P ⊆ columns S :=
    fun T hT => (column_iff S T).mpr (hp.1 T hT)
  have hdec {x} (hx : BinaryOK S g z D x) (T) : x T = true ↔ T ∈ decode x := by
    simp only [decode, mem_filter]
    exact ⟨fun h => ⟨hx.1 T h, h⟩, And.right⟩
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := fun P => ⟨encode P, (feasible (hsub P.2) (henc P)).mp P.2⟩
      invFun := fun x => ⟨decode x, (feasible (filter_subset _ _) (hdec x.2)).mpr x.2⟩
      left_inv := by
        intro P
        apply Subtype.ext
        ext T
        exact (hdec ((feasible (hsub P.2) (henc P)).mp P.2) T).symm.trans (henc P T)
      right_inv := by
        intro x
        apply Subtype.ext
        funext T
        exact Bool.eq_iff_iff.mpr ((henc (decode x) T).trans (hdec x.2 T).symm) }
  exact ⟨e, fun P => ⟨henc P, weights (hsub P.2) (henc P) z, weights (hsub P.2) (henc P) u⟩⟩
