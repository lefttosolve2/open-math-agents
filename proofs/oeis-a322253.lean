import OMAStatements.S_oeis_a322253

-- The step labels are the backward differences of the all-interval row.
namespace OMA.A322253
open OMA.S_oeis_a322253

private def RowGood {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) : Prop :=
  row 0 = 0 ∧ Function.Injective (fun i : Fin n => row i.succ - row i.castSucc)

private def backDiff {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (i : Fin n) : Fin (n + 1) :=
  row i.castSucc - row i.succ

private theorem backDiff_injective {n : ℕ} {row : Equiv.Perm (Fin (n + 1))}
    (h : RowGood row) : Function.Injective (backDiff row) := by
  intro i j hij
  apply h.2
  simpa only [backDiff, neg_sub] using congrArg Neg.neg hij

private theorem backDiff_ne_zero {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    backDiff row i ≠ 0 := by
  intro h
  have e := congrArg Fin.val (row.injective (sub_eq_zero.mp h))
  simp at e

private def differences {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 (backDiff row)

private theorem differences_injective {n : ℕ} {row : Equiv.Perm (Fin (n + 1))}
    (h : RowGood row) : Function.Injective (differences row) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (backDiff_ne_zero row _ (by simpa [differences] using hij.symm)).elim
  · exact (backDiff_ne_zero row _ (by simpa [differences] using hij)).elim
  · exact congrArg Fin.succ (backDiff_injective h (by simpa [differences] using hij))

private noncomputable def labels {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (h : RowGood row) :
    Equiv.Perm (Fin (n + 1)) :=
  row.symm.trans (Equiv.ofBijective (differences row)
    (Finite.injective_iff_bijective.mp (differences_injective h)))

private theorem labels_at {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (h : RowGood row)
    (i : Fin (n + 1)) : labels row h (row i) = differences row i := by
  simp [labels]

private theorem labels_zero {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (h : RowGood row) :
    labels row h 0 = 0 := by
  have e := labels_at row h 0
  rw [h.1] at e
  simpa [differences] using e

private theorem labels_step {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (h : RowGood row)
    (i : Fin n) : stepS (labels row h) (row i.succ) = row i.castSucc := by
  rw [stepS, labels_at]
  simp [differences, backDiff]

private theorem follows_row {n : ℕ} (row : Equiv.Perm (Fin (n + 1)))
    (f : Fin (n + 1) → Fin (n + 1)) (h : ∀ i : Fin n, f (row i.succ) = row i.castSucc) :
    ∀ t : Fin (n + 1), f^[t.val] (row (Fin.last n)) = row t.rev := by
  intro t
  induction t using Fin.induction with
  | zero => simp [Fin.rev_zero]
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, Function.iterate_succ_apply', ih, Fin.rev_castSucc, Fin.rev_succ, h]

private theorem complete_of_labels {n : ℕ} (row : Equiv.Perm (Fin (n + 1))) (h : RowGood row) :
    Complete (stepS (labels row h)) := by
  refine ⟨row (Fin.last n), ?_⟩
  intro i j he
  change (stepS (labels row h))^[i.val] (row (Fin.last n)) =
    (stepS (labels row h))^[j.val] (row (Fin.last n)) at he
  rw [follows_row row _ (labels_step row h), follows_row row _ (labels_step row h)] at he
  exact Fin.rev_inj.mp (row.injective he)

private theorem step_injective_away_from_zero {n : ℕ} {σ row : Equiv.Perm (Fin (n + 1))}
    (hzero : row 0 = 0) (hstep : ∀ i : Fin n, stepS σ (row i.succ) = row i.castSucc)
    {x y : Fin (n + 1)} (hx : x ≠ 0) (hy : y ≠ 0) (he : stepS σ x = stepS σ y) : x = y := by
  obtain ⟨i, rfl⟩ := row.surjective x
  obtain ⟨j, rfl⟩ := row.surjective y
  obtain ⟨i, rfl⟩ := (Fin.exists_succ_eq (x := i)).mpr (by rintro rfl; exact hx hzero)
  obtain ⟨j, rfl⟩ := (Fin.exists_succ_eq (x := j)).mpr (by rintro rfl; exact hy hzero)
  rw [hstep, hstep] at he
  exact congrArg (fun i : Fin n => row i.succ) (Fin.castSucc_inj.mp (row.injective he))

private theorem rows_of_same_labels {n : ℕ} {left right : Equiv.Perm (Fin (n + 1))}
    (hl : RowGood left) (hr : RowGood right) (he : labels left hl = labels right hr) : left = right := by
  have hright (i : Fin n) : stepS (labels left hl) (right i.succ) = right i.castSucc := by
    rw [he, labels_step]
  apply Equiv.ext
  intro i
  induction i using Fin.induction with
  | zero => exact hl.1.trans hr.1.symm
  | succ i ih =>
    apply step_injective_away_from_zero hl.1 (labels_step left hl)
    · intro h
      exact Fin.succ_ne_zero i (left.injective (h.trans hl.1.symm))
    · intro h
      exact Fin.succ_ne_zero i (right.injective (h.trans hr.1.symm))
    · simpa only [labels_step, hright] using ih

private theorem row_of_complete {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (hzero : σ 0 = 0)
    (h : Complete (stepS σ)) : ∃ row, ∃ hr : RowGood row, labels row hr = σ := by
  obtain ⟨start, hi⟩ := h
  let orbit := Equiv.ofBijective (fun t : Fin (n + 1) => (stepS σ)^[t.val] start)
    (Finite.injective_iff_bijective.mp hi)
  have orbit_step (i : Fin n) : orbit i.succ = stepS σ (orbit i.castSucc) :=
    Function.iterate_succ_apply' _ _ _
  have step_zero : stepS σ 0 = 0 := by simp [stepS, hzero]
  have orbit_last : orbit (Fin.last n) = 0 := by
    obtain ⟨t, ht⟩ := orbit.surjective 0
    cases t using Fin.lastCases with
    | last => exact ht
    | cast i =>
      have bad : i.succ = i.castSucc := orbit.injective (by rw [orbit_step, ht, step_zero])
      have e := congrArg Fin.val bad
      simp at e
  let row := Fin.revPerm.trans orbit
  have row_zero : row 0 = 0 := by
    change orbit (Fin.rev 0) = 0
    rw [Fin.rev_zero, orbit_last]
  have from_step (i : Fin n) : backDiff row i = σ (row i.succ) := by
    have e : row i.castSucc = stepS σ (row i.succ) := by
      change orbit i.castSucc.rev = stepS σ (orbit i.succ.rev)
      rw [Fin.rev_castSucc, Fin.rev_succ, orbit_step]
    unfold backDiff
    rw [e]
    simp [stepS]
  have row_good : RowGood row := by
    refine ⟨row_zero, ?_⟩
    intro i j hij
    have he : backDiff row i = backDiff row j := by
      simpa only [neg_sub, backDiff] using congrArg Neg.neg hij
    rw [from_step, from_step] at he
    exact Fin.succ_inj.mp (row.injective (σ.injective he))
  refine ⟨row, row_good, ?_⟩
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := row.surjective x
  rw [labels_at]
  cases i using Fin.cases with
  | zero => simp [differences, row_zero, hzero]
  | succ i => simpa [differences] using from_step i

private theorem row_count (n : ℕ) : allInterval n = b n := by
  unfold allInterval b
  refine Finset.card_bij (fun row h => labels row (by simpa [RowGood] using h)) ?_ ?_ ?_
  · intro row h
    have hr : RowGood row := by simpa [RowGood] using h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, labels_zero row hr, complete_of_labels row hr⟩
  · intro row h row' h' he
    exact rows_of_same_labels (by simpa [RowGood] using h) (by simpa [RowGood] using h') he
  · intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨row, hr, he⟩ := row_of_complete σ hσ'.1 hσ'.2
    exact ⟨row, by simpa [RowGood] using hr, he⟩

private def flipOdd {n : ℕ} (x : Fin (n + 1)) : Fin (n + 1) :=
  if Even x.val then x else -x

private theorem neg_even_iff {n : ℕ} (h : Even (n + 1)) (x : Fin (n + 1)) :
    Even (-x).val ↔ Even x.val := by
  rw [Nat.even_iff] at h
  rw [Nat.even_iff, Nat.even_iff, Fin.val_neg']
  by_cases hz : x.val = 0
  · simp [hz]
  · have hlt : n + 1 - x.val < n + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have := x.isLt
    omega

private theorem flipOdd_involutive {n : ℕ} (h : Even (n + 1)) :
    Function.Involutive (@flipOdd n) := by
  intro x
  by_cases hx : Even x.val
  · simp [flipOdd, hx]
  · simp [flipOdd, hx, neg_even_iff h]

private theorem parity_count {n : ℕ} (h : Even (n + 1)) : a n = b n := by
  let e := (flipOdd_involutive h).toPerm
  have e_zero : e 0 = 0 := by change flipOdd 0 = 0; simp [flipOdd]
  have hs (σ : Equiv.Perm (Fin (n + 1))) : stepS (σ.trans e) = stepP σ := by
    funext x
    change x + flipOdd (σ x) = stepP σ x
    by_cases hx : Even (σ x).val <;> simp [stepP, flipOdd, hx, sub_eq_add_neg]
  unfold a b
  refine Finset.card_bij (fun σ _ => σ.trans e) ?_ ?_ ?_
  · intro σ hσ
    have hv := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv.1, e_zero], hs σ ▸ hv.2⟩
  · intro σ _ τ _ he
    apply Equiv.ext
    intro x
    exact e.injective (Equiv.congr_fun he x)
  · intro σ hσ
    have hv := (Finset.mem_filter.mp hσ).2
    let τ := σ.trans e.symm
    have he : τ.trans e = σ := by ext x; simp [τ]
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, he⟩
    · change e.symm (σ 0) = 0
      rw [hv.1, ← e_zero]
      exact e.symm_apply_apply 0
    · rw [← hs, he]
      exact hv.2

end OMA.A322253

theorem OMA.solution : type_of% @OMA.S_oeis_a322253.main := by
  open OMA.S_oeis_a322253 OMA.A322253 in
  constructor
  · intro k hk
    unfold A141599
    rw [parity_count, row_count]
    exact ⟨k, by omega⟩
  · intro n hn
    unfold A141599
    have he : 2 * ((n + 1) / 2) - 1 = n := by
      obtain ⟨m, hm⟩ := hn
      omega
    rw [he, row_count]
