import OMAStatements.S_mo_478459

open OMA.S_mo_478459

namespace OMA.X_mo_478459

private abbrev Walk (K N T : ℕ) (x : Position N) :=
  {f : Fin (T+1) → Position N // f 0 = x ∧
    ∀ i j : Fin (T+1), |(f j : ℤ) - (f i : ℤ)| ≤
      (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|}

private def prepend {K N T : ℕ} {x y : Position N} (h : close K x y)
    (w : Walk K N T y) : Walk K N (T+1) x := by
  refine ⟨Fin.cons x w.val, Fin.cons_zero _ _, ?_⟩
  have h0 (j : Fin (T+1)) :
      |(w.val j : ℤ) - (x : ℤ)| ≤ (K : ℤ) * |(j.succ.val : ℤ) - ((0 : Fin (T+2)).val : ℤ)| := by
    have hf := w.property.2 0 j
    rw [w.property.1] at hf
    have hK : (K : ℤ) = (K : ℤ) * 1 := (mul_one _).symm
    have hj : (0 : ℤ) ≤ (j.val : ℤ) := by positivity
    have hj' : (0 : ℤ) ≤ (j.val : ℤ) + 1 := by omega
    simp only [Fin.val_succ, Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg hj, abs_of_nonneg hj'] at hf ⊢
    have hh : |(w.val j : ℤ) - (x : ℤ)| ≤
        |(w.val j : ℤ) - (y : ℤ)| + |(y : ℤ) - (x : ℤ)| := abs_sub_le _ _ _
    calc
      _ ≤ _ := hh
      _ ≤ (K : ℤ) * (j.val : ℤ) + (K : ℤ) := add_le_add hf h
      _ = _ := by rw [mul_add, mul_one]
  intro i j
  refine Fin.cases ?_ (fun ii => ?_) i
  · refine Fin.cases ?_ (fun jj => ?_) j
    · simp
    · simpa only [Fin.cons_succ, Fin.cons_zero] using h0 jj
  · refine Fin.cases ?_ (fun jj => ?_) j
    · simpa only [Fin.cons_succ, Fin.cons_zero, abs_sub_comm] using h0 ii
    · simpa only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
        using w.property.2 ii jj

private def tail {K N T : ℕ} {x : Position N} (w : Walk K N (T+1) x) :
    Walk K N T (w.val (0 : Fin (T+1)).succ) := by
  refine ⟨Fin.tail w.val, rfl, ?_⟩
  intro i j
  simpa only [Fin.tail, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] using
    w.property.2 i.succ j.succ

private theorem firstClose {K N T : ℕ} {x : Position N} (w : Walk K N (T+1) x) :
    close K x (w.val (0 : Fin (T+1)).succ) := by
  have h := w.property.2 0 (0 : Fin (T+1)).succ
  rw [w.property.1] at h
  simpa [close] using h

private def stepEquiv (K N T : ℕ) (x : Position N) :
    Walk K N (T+1) x ≃ (Σ y : {y : Position N // close K x y}, Walk K N T y.val) where
  toFun w := ⟨⟨_, firstClose w⟩, tail w⟩
  invFun w := prepend w.fst.property w.snd
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [prepend, w.property.1]
    · simp [prepend, tail, Fin.tail]
  right_inv := by
    rintro ⟨⟨y,hy⟩,w⟩
    obtain ⟨f,hf,hf'⟩ := w
    change f 0 = y at hf
    subst y
    apply Sigma.ext
    · apply Subtype.ext
      simp [prepend]
    · apply heq_of_eq
      apply Subtype.ext
      funext i
      simp [prepend, tail, Fin.tail]

end OMA.X_mo_478459

open OMA.X_mo_478459 Finset

theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  classical
  change Nat.card (Walk K N T (zeroPosition N)) = _
  have h (T : ℕ) (x : Position N) : Nat.card (Walk K N T x) = count K N T x := by
    induction T generalizing x with
    | zero =>
      have w : Walk K N 0 x := ⟨fun _ => x, rfl, fun _ _ => by simp⟩
      letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      letI : Unique (Walk K N 0 x) := {
        default := w
        uniq := fun f => Subtype.ext (funext fun i => by
          rw [Subsingleton.elim i 0]
          exact f.property.1.trans w.property.1.symm) }
      simp [Nat.card_eq_fintype_card, count]
    | succ T ih =>
      rw [Nat.card_congr (stepEquiv K N T x), Nat.card_sigma, count]
      simp_rw [ih]
      rw [← Finset.sum_filter]
      exact ((univ.filter (close K x)).sum_subtype (by simp) (count K N T)).symm
  exact h _ _
