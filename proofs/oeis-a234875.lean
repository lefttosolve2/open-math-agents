import OMAStatements.S_oeis_a234875
import Mathlib

namespace OMA.S_oeis_a234875

section
variable {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

abbrev Walk (m : ℕ) (x : Fin (m + 1) → V) := ∀ i : Fin m, R (x i.castSucc) (x i.succ)
abbrev From (m : ℕ) (v : V) := {x : Fin (m + 1) → V // x 0 = v ∧ Walk R m x}

def cnt : ℕ → V → ℤ
  | 0, _ => 1
  | k + 1, v => ∑ w, if R v w then cnt k w else 0

theorem cnt_card (m : ℕ) : ∀ v, (Fintype.card (From R m v) : ℤ) = cnt R m v := by
  induction m with
  | zero =>
    intro v
    simp only [cnt, Nat.cast_eq_one]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => v, rfl, fun i => i.elim0⟩, ?_⟩
    rintro ⟨x, hx, -⟩
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simpa only [hi] using hx
  | succ m ih =>
    intro v
    let e : From R (m + 1) v ≃ Σ w : {w // R v w}, From R m w.1 :=
      { toFun := fun x => ⟨⟨x.1 1, by
          have h : R (x.1 0) (x.1 1) := x.2.2 0
          rwa [x.2.1] at h⟩,
          ⟨Fin.tail x.1, rfl, fun i => by simpa [Fin.tail] using x.2.2 i.succ⟩⟩
        invFun := fun p => ⟨Fin.cons v p.2.1, by simp, fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [p.2.2.1]; exact p.1.2
          · simpa using p.2.2.2 j⟩
        left_inv := by
          rintro ⟨x, hx, -⟩
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [hx, Fin.tail]
        right_inv := by
          rintro ⟨⟨w, hw⟩, ⟨y, hy, -⟩⟩
          have : (Fin.cons v y : Fin (m + 2) → V) 1 = w := by simpa using hy
          subst this
          simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    push_cast
    simp only [ih]
    rw [cnt, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (cnt R m)).symm

theorem total (m : ℕ) :
    (Fintype.card {x // Walk R m x} : ℤ) = ∑ v, cnt R m v := by
  let e : {x // Walk R m x} ≃ Σ v, From R m v :=
    { toFun := fun x => ⟨x.1 0, ⟨x.1, rfl, x.2⟩⟩
      invFun := fun p => ⟨p.2.1, p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨_, x, rfl, h⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  push_cast
  simp only [cnt_card]
end

abbrev V := Fin 5 × Fin 5
abbrev R (u v : V) := okBlock u.1 u.2 v.1 v.2

theorem a_eq (m : ℕ) (hm : 1 ≤ m) : (a m : ℤ) = ∑ v, cnt R m v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← total, a, ← Fintype.card_subtype]
  congr 1
  let e := finTwoArrowEquiv (Fin 5)
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) ?_)
  intro x
  simp [isValid, Walk, Fin.forall_fin_one, R, e, finTwoArrowEquiv]

theorem cnt_rec (k : ℕ) : ∀ v, cnt R (k + 5) v + 4 * cnt R (k + 1) v = 5 * cnt R (k + 3) v := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    intro v
    have step (j : ℕ) : cnt R (k + 1 + j) v = ∑ w, if R v w then cnt R (k + j) w else 0 := by rw [Nat.succ_add, cnt]
    rw [step 5, step 1, step 3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp [ih]

theorem a_rec (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 5 - 2 = k + 3 by omega, show k + 5 - 4 = k + 1 by omega]
  rw [a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega), eq_sub_iff_add_eq]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
    congrArg (fun f : V → ℤ => ∑ v, f v) (funext (cnt_rec k))

theorem recQ (n : ℕ) (h : 5 ≤ n) : (a n : ℚ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  exact_mod_cast a_rec n h

theorem vals : (a 1 : ℚ) = 32 ∧ (a 2 : ℚ) = 68 ∧ (a 3 : ℚ) = 128 ∧ (a 4 : ℚ) = 268 := by
  suffices (a 1 : ℤ) = 32 ∧ (a 2 : ℤ) = 68 ∧ (a 3 : ℤ) = 128 ∧ (a 4 : ℤ) = 268 by exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [a_eq _ (by omega)] <;> decide +kernel

theorem closed (n : ℕ) : 1 ≤ n →
    (a n : ℚ) = ((if Even n then 4 else 0) + (-2 : ℚ) ^ n + 49 * 2 ^ n) / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 4
    · obtain ⟨h1, h2, h3, h4⟩ := vals
      generalize (a : ℕ → ℕ) = g at h1 h2 h3 h4 ⊢
      interval_cases n <;> norm_num [Nat.even_iff, h1, h2, h3, h4]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ n)
      have hr : (a (k + 4) : ℚ) = 5 * a (k + 2) - 4 * a k := recQ _ (by omega)
      rw [hr, ih (k + 2) (by omega) (by omega), ih k (by omega) (by omega)]
      simp only [Nat.even_add, show Even 4 by decide, show Even 2 by decide, iff_true]
      split_ifs <;> ring

end OMA.S_oeis_a234875

open OMA.S_oeis_a234875 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a234875.main := by
  refine ⟨a_rec, ?_, ?_, ?_⟩
  · let f (n : ℕ) : ℚ := a n
    suffices mk f - 5 • (X ^ 2 * mk f) + 4 • (X ^ 4 * mk f) =
        32 • X + 68 • X ^ 2 - 32 • X ^ 3 - 72 • X ^ 4 by
      change mk f * _ = _
      linear_combination this
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_X, f]
    by_cases h : n < 5
    · obtain ⟨h1, h2, h3, h4⟩ := vals
      have h0 : (a 0 : ℚ) = 0 := rfl
      generalize (a : ℕ → ℕ) = g at *
      interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
    · have hr := recQ n (by omega)
      split_ifs <;> first | omega | simp_all [nsmul_eq_mul]
  · intro n hn he
    simp [closed n hn, he]
  · intro n hn ho
    simp [closed n hn, Nat.not_even_iff_odd.mpr ho]
