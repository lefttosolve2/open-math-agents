import OMAStatements.S_mo_98038

open OMA.S_mo_98038

private def descending (r : ℕ) : (k : ℕ) → k ≤ r → List (Edges r)
  | 0, _ => []
  | k+1, h => ⟨k, by omega⟩ :: descending r k (by omega)

private theorem descending_length (r k : ℕ) (hk : k ≤ r) :
    (descending r k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [descending, ih]

private theorem run_descending {r : ℕ} (parent : Parents r)
    (hparent : ∀ i, (parent i).val < i.succ.val) (k : ℕ) (hk : k ≤ r)
    (x : States r) (hx : x.val ≤ k) :
    run parent (descending r k hk) x = 0 := by
  induction k generalizing x with
  | zero =>
    change x = 0
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero hx
  | succ k ih =>
    let i : Edges r := ⟨k, by omega⟩
    change run parent (descending r k _) (letter parent i x) = 0
    apply ih
    by_cases he : x = i.succ
    · rw [letter, if_pos he]
      have h := hparent i
      change (parent i).val < k+1 at h
      omega
    · rw [letter, if_neg he]
      by_contra h
      apply he
      apply Fin.ext
      change x.val = k+1
      omega

private theorem run_fixed {r : ℕ} (parent : Parents r) (w : List (Edges r))
    (x : States r) (hx : ∀ i ∈ w, x ≠ i.succ) :
    run parent w x = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [run, letter, if_neg (hx i (by simp))]
    exact ih (fun j hj => hx j (by simp [hj]))

private theorem member_of_reset {r : ℕ} {parent : Parents r}
    {kept : Finset (Edges r)} {w : List (Edges r)} (hw : resets parent kept w)
    (i : Edges r) : i ∈ w := by
  by_contra hi
  have hroot : run parent w 0 = 0 := run_fixed parent w 0 (fun j _ => (Fin.succ_ne_zero j).symm)
  have hchild : run parent w i.succ = i.succ := by
    apply run_fixed
    intro j hj he
    have hij : i = j := Fin.succ_injective _ he
    exact hi (hij ▸ hj)
  have h := hw.2 i.succ
  rw [hroot, hchild] at h
  exact Fin.succ_ne_zero i h

theorem OMA.solution : type_of% @OMA.S_mo_98038.main := by
  classical
  intro r parent hparent
  let w₀ := descending r r (le_refl r)
  have hw₀ : resets parent Finset.univ w₀ := by
    refine ⟨by simp, fun x => ?_⟩
    rw [run_descending parent hparent r (le_refl _) x (by omega),
      run_descending parent hparent r (le_refl _) 0 (by simp)]
  have full_iff (kept : Finset (Edges r)) :
      (∃ w, resets parent kept w) ↔ kept = Finset.univ := by
    constructor
    · rintro ⟨w, hw⟩
      exact Finset.eq_univ_of_forall fun i => hw.1 i (member_of_reset hw i)
    · rintro rfl
      exact ⟨w₀, hw₀⟩
  have bound {kept : Finset (Edges r)} {w : List (Edges r)} (hw : resets parent kept w) :
      r ≤ w.length := by
    have h : w.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (member_of_reset hw i)
    have hc := List.toFinset_card_le w
    rwa [h, Finset.card_univ, Fintype.card_fin] at hc
  refine ⟨full_iff, ?_, ?_⟩
  · intro kept
    by_cases h : kept = Finset.univ
    · subst kept
      simp only [if_true]
      unfold shortest
      apply le_antisymm
      · apply sInf_le
        exact ⟨w₀, hw₀, by exact_mod_cast descending_length r r (le_refl r)⟩
      · apply le_sInf
        rintro l ⟨w, hw, rfl⟩
        exact_mod_cast bound hw
    · rw [if_neg h]
      have hempty : {l : WithTop ℕ | ∃ w, resets parent kept w ∧
          (w.length : WithTop ℕ) = l} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro l ⟨w, hw, _⟩
        exact h ((full_iff kept).mp ⟨w, hw⟩)
      simp [shortest, hempty]
  · have hs : outcomes parent = {Finset.univ} := by
      ext kept
      simp [outcomes, full_iff]
    rw [probability, hs, Finset.card_singleton, Fintype.card_finset, Fintype.card_fin]
    norm_cast
