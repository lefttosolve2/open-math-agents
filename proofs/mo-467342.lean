import OMAStatements.S_mo_467342
import Mathlib
namespace OMA.S_mo_467342

theorem f_sub {A : Type} [CommRing A] (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b)
    (a b : A) : f (a - b) = f a - f b := by
  have h := hf (a - b) b
  rw [sub_add_cancel] at h
  linear_combination -h

theorem f_zero {A : Type} [CommRing A] (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b) :
    f 0 = 0 := by
  have := f_sub f hf 0 0
  simpa using this

theorem f_one {A : Type} [CommRing A] (f : A → A)
    (hm : ∀ a b, f (a * b) = f a * b + a * f b) : f 1 = 0 := by
  have h := hm 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h

theorem f_sign {A : Type} [CommRing A] (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * b + a * f b) (k : ℕ) : f ((-1 : A) ^ k) = 0 := by
  have hn : f (-1 : A) = 0 := by
    rw [show (-1 : A) = 0 - 1 by ring, f_sub f hf, f_zero f hf, f_one f hm]; ring
  induction k with
  | zero => simpa using f_one f hm
  | succ k ih => rw [pow_succ, hm, ih, hn]; ring

theorem f_smul {A : Type} [CommRing A] (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b)
    (hm : ∀ a b, f (a * b) = f a * b + a * f b) (k : ℕ) (a : A) :
    f ((-1 : A) ^ k * a) = (-1 : A) ^ k * f a := by
  rw [hm, f_sign f hf hm]; ring

theorem f_sum {A : Type} [CommRing A] (f : A → A) (hf : ∀ a b, f (a + b) = f a + f b)
    (g : ℕ → A) (n : ℕ) : f (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, f (g i) := by
  induction n with
  | zero => simpa using f_zero f hf
  | succ n ih => rw [Finset.sum_range_succ, hf, ih, Finset.sum_range_succ]

theorem bc_ge (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (j : ℕ) (h : r ≤ j) :
    boundaryCurrent R r ω j = 0 := by
  simp [boundaryCurrent, not_lt.mpr h]

theorem key (R : DiffRing) (r : ℕ) (ω : ℕ → R.carrier) (hω : HasOrderLe R r ω) (j : ℕ) :
    ω j = sourceForm R (eulerLagrange R r ω) j + horizDiff R (boundaryCurrent R r ω) j := by
  have D0 := f_zero R.D R.D_add
  cases j with
  | zero =>
    simp only [sourceForm, horizDiff]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [eulerLagrange, boundaryCurrent, iterD, D0]
    · rw [boundaryCurrent, if_pos hr, f_sum R.D R.D_add]
      simp only [eulerLagrange, Nat.sub_zero]
      rw [Finset.sum_range_succ']
      simp only [f_smul R.D R.D_add R.D_mul, pow_zero, one_mul, iterD]
      have e : ∀ m, 0 + 1 + m = m + 1 := by intro m; omega
      simp only [e, pow_succ]
      rw [add_assoc, add_comm (ω 0), ← add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero (fun m _ => by ring)]
      ring
  | succ j =>
    simp only [sourceForm, horizDiff, zero_add]
    rcases lt_trichotomy (j + 1) r with h | h | h
    · rw [boundaryCurrent, if_pos h, boundaryCurrent, if_pos (by omega : j < r),
        f_sum R.D R.D_add]
      have hr : r - j = (r - (j + 1)) + 1 := by omega
      rw [hr, Finset.sum_range_succ']
      simp only [f_smul R.D R.D_add R.D_mul, pow_zero, one_mul, iterD, add_zero]
      rw [← add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero (fun m _ => by rw [pow_succ]; ring_nf)]
      ring
    · subst h
      rw [bc_ge R (j + 1) ω (j + 1) le_rfl, D0, boundaryCurrent, if_pos (by omega)]
      simp [iterD]
    · rw [hω (j + 1) h, bc_ge R r ω (j + 1) (by omega), bc_ge R r ω j (by omega), D0]
      simp

theorem uniq (R : DiffRing) (r : ℕ) (e₁ e₂ : R.carrier) (Θ₁ Θ₂ : ℕ → R.carrier)
    (h1 : HasOrderLe R r Θ₁) (h2 : HasOrderLe R r Θ₂)
    (h : ∀ j : ℕ, sourceForm R e₁ j + horizDiff R Θ₁ j = sourceForm R e₂ j + horizDiff R Θ₂ j) :
    e₁ = e₂ ∧ Θ₁ = Θ₂ := by
  have step : ∀ n j, j + n = r + 1 → Θ₁ j = Θ₂ j := by
    intro n
    induction n with
    | zero => intro j hj; rw [h1 j (by omega), h2 j (by omega)]
    | succ n ih =>
      intro j hj
      have := h (j + 1)
      simp only [sourceForm, horizDiff, zero_add] at this
      rw [ih (j + 1) (by omega)] at this
      exact add_left_cancel this
  have hΘ : Θ₁ = Θ₂ := by
    funext j
    by_cases hj : j ≤ r + 1
    · exact step (r + 1 - j) j (by omega)
    · rw [h1 j (by omega), h2 j (by omega)]
  refine ⟨?_, hΘ⟩
  have := h 0
  simp only [sourceForm, horizDiff] at this
  rw [hΘ] at this
  exact add_right_cancel this

end OMA.S_mo_467342

open OMA.S_mo_467342 in
/-- Integration by parts along the jet tower: telescoping sums give the source-form/boundary decomposition, uniqueness by downward induction, and the remaining identities follow from Leibniz and commuting derivations. -/
theorem OMA.solution : type_of% @OMA.S_mo_467342.main := by
  refine ⟨fun R r ω hω => ⟨fun j hj => bc_ge R r ω j hj, key R r ω hω⟩, ?_, ?_,
    fun R r e₁ e₂ Θ₁ Θ₂ h1 h2 h => uniq R r e₁ e₂ Θ₁ Θ₂ h1 h2 h, ?_, ?_⟩
  · intro R r Q ω hω
    have D0 := f_zero R.D R.D_add
    unfold contractEvol
    rw [Finset.sum_congr rfl (fun k _ => by rw [key R r ω hω k])]
    rw [f_sum R.D R.D_add]
    simp only [R.D_mul, iterD]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ r, Finset.sum_range_succ (fun k => boundaryCurrent R r ω k * R.D (iterD R k Q)) r, bc_ge R r ω r le_rfl]
    rw [Finset.sum_range_succ']
    simp only [sourceForm, horizDiff, iterD, add_mul, zero_add, Finset.sum_add_distrib]
    ring
  · intro R r η hη
    have D0 := f_zero R.D R.D_add
    have hω : HasOrderLe R (r + 1) (horizDiff R η) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k => simp only [horizDiff]; rw [hη (k + 1) (by omega), hη k (by omega), D0]; simp
    have hb : HasOrderLe R (r + 1) (boundaryCurrent R (r + 1) (horizDiff R η)) :=
      fun k hk => bc_ge R (r + 1) _ k (by omega)
    have hη' : HasOrderLe R (r + 1) η := fun k hk => hη k (by omega)
    have := uniq R (r + 1) _ 0 _ η hb hη' (fun j => by
      rw [← key R (r + 1) _ hω j]
      cases j <;> simp [sourceForm])
    exact this.1
  · intro R Θ₁ Θ₂ Λ j
    have s1 := f_sub R.D₁ R.D₁_add
    have s2 := f_sub R.D₂ R.D₂_add
    rcases j with _ | _ | k
    · simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, s1, s2, R.D_comm]; ring
    · simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, s1, s2, R.D_comm]; ring
    · simp only [horizDiff1, horizDiff2, R.D₁_add, R.D₂_add, s1, s2, R.D_comm]; ring
  · let R : DiffRing2 :=
      { carrier := ℚ, commRing := inferInstance, D₁ := fun _ => 0, D₂ := fun _ => 0,
        D₁_add := by intros; simp, D₁_mul := by intros; simp,
        D₂_add := by intros; simp, D₂_mul := by intros; simp, D_comm := by intros; rfl }
    refine ⟨R, fun _ => (1 : ℚ), ⟨1, ?_⟩, ?_⟩
    · show (0 : ℚ) + 1 ≠ 0
      norm_num
    · intro j
      rcases j with _ | _ | k
      · show (0 : ℚ) - 0 = 0; ring
      · show ((0 : ℚ) + 0) - (0 + 0) = 0; ring
      · show ((0 : ℚ) + ((0 : ℚ) + 1)) - (0 + (0 + 1)) = 0; ring
