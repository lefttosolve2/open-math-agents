import OMAStatements.S_mo_290208
import Mathlib.Tactic

namespace OMA.S_mo_290208.Proof

open Finset

/-! ### Section 0: Integer Division Helpers -/

lemma ediv_add_eq_of_emod_bounds {a d N : ℤ} (hN : 0 < N)
    (h0 : 0 ≤ a % N + d) (h1 : a % N + d < N) :
    (a + d) / N = a / N := by
  have hdiv := Int.emod_add_mul_ediv a N
  have heq : a + d = (a % N + d) + (a / N) * N := by linarith
  rw [heq, Int.add_mul_ediv_right _ _ (ne_of_gt hN), Int.ediv_eq_zero_of_lt h0 h1, zero_add]

lemma ediv_sub_two_of_emod_one {a N : ℤ} (hN : 1 < N) (hm : a % N = 1) :
    (a - 2) / N = a / N - 1 := by
  have hdiv := Int.emod_add_mul_ediv a N
  have heq : a - 2 = (N - 1) + (a / N - 1) * N := by linarith
  rw [heq, Int.add_mul_ediv_right _ _ (by omega : N ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma ediv_add_two_of_emod_pred {a N : ℤ} (hN : 1 < N) (hm : a % N = N - 1) :
    (a + 2) / N = a / N + 1 := by
  have hdiv := Int.emod_add_mul_ediv a N
  have heq : a + 2 = 1 + (a / N + 1) * N := by linarith
  rw [heq, Int.add_mul_ediv_right _ _ (by omega : N ≠ 0),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma ediv_lt_zero_iff {a N : ℤ} (hN : 0 < N) : a / N < 0 ↔ a < 0 := by
  have hdiv := Int.emod_add_mul_ediv a N
  have hm0 := Int.emod_nonneg a (ne_of_gt hN)
  have hmN := Int.emod_lt_of_pos a hN
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma ediv_le_zero_iff {a N : ℤ} (hN : 0 < N) : a / N ≤ 0 ↔ a < N := by
  have hdiv := Int.emod_add_mul_ediv a N
  have hm0 := Int.emod_nonneg a (ne_of_gt hN)
  have hmN := Int.emod_lt_of_pos a hN
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma ediv_abs_add_one {a N : ℤ} (hN : 0 < N) :
    ((a / N + 1).natAbs : ℤ) - ((a / N).natAbs : ℤ) = if a < 0 then -1 else 1 := by
  have h := ediv_lt_zero_iff hN (a := a)
  split_ifs with ha
  · have : a / N < 0 := h.mpr ha; omega
  · have : 0 ≤ a / N := by contrapose! ha; exact h.mp ha
    omega

lemma ediv_abs_sub_one {a N : ℤ} (hN : 0 < N) :
    ((a / N - 1).natAbs : ℤ) - ((a / N).natAbs : ℤ) = if a < N then 1 else -1 := by
  have h := ediv_le_zero_iff hN (a := a)
  split_ifs with ha
  · have : a / N ≤ 0 := h.mpr ha; omega
  · have : 1 ≤ a / N := by contrapose! ha; exact h.mp (by omega)
    omega

lemma ediv_natAbs_eq_one_or_zero {a N : ℤ} (hN : 0 < N) (hne : a % N ≠ 0)
    (hlo : -N < a) (hhi : a < 2 * N) :
    (a / N).natAbs = if a < 0 ∨ N < a then 1 else 0 := by
  have hdiv := Int.emod_add_mul_ediv a N
  have hm0 := Int.emod_nonneg a (ne_of_gt hN)
  have hmN := Int.emod_lt_of_pos a hN
  have hq_lo : -1 ≤ a / N := by nlinarith
  have hq_hi : a / N ≤ 1 := by nlinarith
  split_ifs with h
  · rcases h with h1 | h2
    · have : a / N = -1 := by nlinarith
      rw [this]; rfl
    · have : a / N = 1 := by nlinarith
      rw [this]; rfl
  · have : a / N = 0 := by
      have h1 : 0 ≤ a := by omega
      have h2 : a < N := by
        have hle : a ≤ N := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exfalso; exact hne (Int.emod_self)
        · exact hlt
      nlinarith
    rw [this]; rfl

/-! ### Section 1: Lifts and Affine Inversion Count -/

def IsLift {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (F : ℤ → ℤ) : Prop :=
  (∀ x : ℤ, F (x + (n + 1 : ℤ)) = F x + (n + 1 : ℤ)) ∧
  (∀ i : Fin (n + 1), F (i.val : ℤ) % (n + 1 : ℤ) = ((π i).val : ℤ))

def inv (n : ℕ) (F : ℤ → ℤ) : ℕ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then ((F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0

lemma lift_add_mul {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (x k : ℤ) :
    F (x + k * (n + 1 : ℤ)) = F x + k * (n + 1 : ℤ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x + (↑k + 1) * ((n : ℤ) + 1) = (x + ↑k * ((n : ℤ) + 1)) + ((n : ℤ) + 1) := by ring
    rw [h1, hF.1, ih]; ring
  | pred k ih =>
    have h1 : x + (-(↑k) - 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) = x + (-(↑k)) * ((n : ℤ) + 1) := by ring
    have h2 := hF.1 (x + (-(↑k) - 1) * ((n : ℤ) + 1))
    rw [h1, ih] at h2
    omega

lemma lift_mod_eq {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (x : ℤ) :
    F x % (n + 1 : ℤ) = ((π ⟨(x % (n + 1 : ℤ)).toNat, by
      have hN : (0 : ℤ) < n + 1 := by omega
      have h1 := Int.emod_nonneg x (ne_of_gt hN)
      have h2 := Int.emod_lt_of_pos x hN
      omega⟩).val : ℤ) := by
  have hN : (0 : ℤ) < n + 1 := by omega
  set r : ℤ := x % (n + 1 : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hN)
  have hrN : r < n + 1 := Int.emod_lt_of_pos x hN
  set q : ℤ := x / (n + 1 : ℤ)
  have hx : x = r + q * (n + 1 : ℤ) := by
    have := Int.emod_add_mul_ediv x (n + 1 : ℤ)
    linarith
  have hFx : F x = F r + q * (n + 1 : ℤ) := by rw [hx, lift_add_mul hF]
  rw [hFx, Int.add_mul_emod_self_right]
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hspec := hF.2 ⟨r.toNat, by omega⟩
  rw [hr_eq] at hspec
  exact hspec

lemma lift_injective {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) : Function.Injective F := by
  intro x y hxy
  have hN : (0 : ℤ) < n + 1 := by omega
  have hm := congrArg (fun z : ℤ => z % (n + 1 : ℤ)) hxy
  rw [lift_mod_eq hF x, lift_mod_eq hF y] at hm
  have hπ : π ⟨(x % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg x (ne_of_gt hN); have := Int.emod_lt_of_pos x hN; omega⟩ =
    π ⟨(y % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg y (ne_of_gt hN); have := Int.emod_lt_of_pos y hN; omega⟩ := by
    ext; omega
  have hmod_eq : x % (n + 1 : ℤ) = y % (n + 1 : ℤ) := by
    have hfin := π.injective hπ
    have hval : (x % (n + 1 : ℤ)).toNat = (y % (n + 1 : ℤ)).toNat := congrArg Fin.val hfin
    have hx0 := Int.emod_nonneg x (ne_of_gt hN)
    have hy0 := Int.emod_nonneg y (ne_of_gt hN)
    omega
  have hqx : x = x % (n + 1 : ℤ) + (x / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
    have := Int.emod_add_mul_ediv x (n + 1 : ℤ); linarith
  have hqy : y = y % (n + 1 : ℤ) + (y / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
    have := Int.emod_add_mul_ediv y (n + 1 : ℤ); linarith
  rw [hqx, hqy, hmod_eq, lift_add_mul hF, lift_add_mul hF] at hxy
  have hq : x / (n + 1 : ℤ) = y / (n + 1 : ℤ) := by nlinarith
  rw [hqx, hqy, hmod_eq, hq]

lemma lift_surjective {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) : Function.Surjective F := by
  intro z
  have hN : (0 : ℤ) < n + 1 := by omega
  set r : Fin (n + 1) := ⟨(z % (n + 1 : ℤ)).toNat, by
    have := Int.emod_nonneg z (ne_of_gt hN); have := Int.emod_lt_of_pos z hN; omega⟩
  set i : Fin (n + 1) := π.symm r
  have hFi : F (i.val : ℤ) % (n + 1 : ℤ) = z % (n + 1 : ℤ) := by
    rw [hF.2 i]
    have hπi : π i = r := Equiv.apply_symm_apply π r
    rw [hπi]
    exact Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hN))
  set k : ℤ := (z - F (i.val : ℤ)) / (n + 1 : ℤ)
  refine ⟨(i.val : ℤ) + k * (n + 1 : ℤ), ?_⟩
  rw [lift_add_mul hF]
  have hdiv : (n + 1 : ℤ) ∣ (z - F (i.val : ℤ)) := by
    rw [Int.dvd_iff_emod_eq_zero]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hFi.symm
  have hmul : k * (n + 1 : ℤ) = z - F (i.val : ℤ) := by
    have := Int.ediv_mul_cancel hdiv
    simpa [k] using this
  linarith

lemma lift_diff_mod_ne_zero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) {i j : Fin (n + 1)} (hij : i ≠ j) :
    (F (j.val : ℤ) - F (i.val : ℤ)) % (n + 1 : ℤ) ≠ 0 := by
  intro h0
  have h1 : F (j.val : ℤ) % (n + 1 : ℤ) = F (i.val : ℤ) % (n + 1 : ℤ) := by
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
    exact this
  rw [hF.2 j, hF.2 i] at h1
  have hπ : π j = π i := by ext; omega
  exact hij (π.injective hπ).symm

lemma lift_shift_const {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (_hF : IsLift π F) (c : ℤ) :
    inv n (fun x => F x + c) = inv n F := by
  simp only [inv]
  congr 1; ext i; congr 1; ext j
  ring_nf

/-! ### Section 2: Word–Lift Correspondence -/

def liftMove (n : ℕ) (m : Move) (x : ℤ) : ℤ :=
  match m with
  | .rotate => x + 1
  | .swap =>
    if n = 0 then x
    else if x % (n + 1 : ℤ) = 0 then x + 1
    else if x % (n + 1 : ℤ) = 1 then x - 1
    else x

lemma liftMove_periodic (n : ℕ) (m : Move) (x : ℤ) :
    liftMove n m (x + (n + 1 : ℤ)) = liftMove n m x + (n + 1 : ℤ) := by
  cases m with
  | rotate => simp [liftMove]; ring
  | swap =>
    simp only [liftMove, Int.add_emod_right]
    split_ifs <;> ring

lemma liftMove_mod (n : ℕ) (m : Move) (i : Fin (n + 1)) :
    liftMove n m (i.val : ℤ) % (n + 1 : ℤ) = ((step m i).val : ℤ) := by
  cases m with
  | rotate =>
    simp only [liftMove, step]
    norm_cast
  | swap =>
    simp only [liftMove, step]
    by_cases hn : n = 0
    · subst hn
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simp
    · rw [if_neg hn]
      have hN : (1 : ℤ) < n + 1 := by omega
      have him : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      rw [him]
      have h1val : ((1 : Fin (n + 1)).val : ℕ) = 1 := by
        change 1 % (n + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      have h01 : (0 : Fin (n + 1)) ≠ (1 : Fin (n + 1)) := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_zero, h1val] at this; omega
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Fin.val_zero, Nat.cast_zero, ↓reduceIte, zero_add, Equiv.swap_apply_left, h1val,
          Nat.cast_one]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hi0v : (i.val : ℤ) ≠ 0 := by intro h; apply hi0; ext; simp only [Fin.val_zero]; omega
        rw [if_neg hi0v]
        by_cases hi1 : i = 1
        · subst hi1
          simp only [h1val, Nat.cast_one, ↓reduceIte, sub_self, Int.zero_emod,
            Equiv.swap_apply_right, Fin.val_zero, Nat.cast_zero]
        · have hi1v : (i.val : ℤ) ≠ 1 := by intro h; apply hi1; ext; rw [h1val]; omega
          rw [if_neg hi1v, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
          exact him

def liftWord (n : ℕ) (w : List Move) (x : ℤ) : ℤ :=
  w.foldl (fun z m => liftMove n m z) x

lemma liftWord_periodic (n : ℕ) (w : List Move) (x : ℤ) :
    liftWord n w (x + (n + 1 : ℤ)) = liftWord n w x + (n + 1 : ℤ) := by
  induction w generalizing x with
  | nil => rfl
  | cons m ws ih =>
    simp only [liftWord, List.foldl_cons] at ih ⊢
    rw [liftMove_periodic, ih]

lemma liftWord_mod (n : ℕ) (w : List Move) (i : Fin (n + 1)) :
    liftWord n w (i.val : ℤ) % (n + 1 : ℤ) = ((w.foldl (fun x m => step m x) i).val : ℤ) := by
  induction w generalizing i with
  | nil =>
    simp only [liftWord, List.foldl_nil]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  | cons m ws ih =>
    simp only [liftWord, List.foldl_cons]
    set y := liftMove n m (i.val : ℤ)
    set r := step m i
    have hmod : y % (n + 1 : ℤ) = (r.val : ℤ) := liftMove_mod n m i
    have hy : y = (r.val : ℤ) + (y / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
      have := Int.emod_add_mul_ediv y (n + 1 : ℤ); linarith
    have hper : ∀ k : ℤ, liftWord n ws ((r.val : ℤ) + k * (n + 1 : ℤ)) =
        liftWord n ws (r.val : ℤ) + k * (n + 1 : ℤ) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ihk =>
        have h1 : (r.val : ℤ) + (↑k + 1) * ((n : ℤ) + 1) =
            ((r.val : ℤ) + ↑k * ((n : ℤ) + 1)) + ((n : ℤ) + 1) := by ring
        rw [h1, liftWord_periodic, ihk]; ring
      | pred k ihk =>
        have h1 : (r.val : ℤ) + (-(↑k) - 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) =
            (r.val : ℤ) + (-(↑k)) * ((n : ℤ) + 1) := by ring
        have h2 := liftWord_periodic n ws ((r.val : ℤ) + (-(↑k) - 1) * ((n : ℤ) + 1))
        rw [h1, ihk] at h2; omega
    change liftWord n ws y % (n + 1 : ℤ) = _
    rw [hy, hper, Int.add_mul_emod_self_right, ih r]

lemma isLift_liftWord {n : ℕ} {w : List Move} {π : Equiv.Perm (Fin (n + 1))}
    (hw : realizes w π) : IsLift π (liftWord n w) :=
  ⟨liftWord_periodic n w, fun i => by rw [liftWord_mod, hw i]⟩

/-- Helper: effect of `liftMove n .swap ∘ F` on `inv n F` for `n ≥ 1`. -/
lemma inv_comp_swap_diff {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) :
    let u := π.symm 0
    let v := π.symm ⟨1, by omega⟩
    let F' := fun x => liftMove n .swap (F x)
    (u < v →
      let q := (F (v.val : ℤ) - F (u.val : ℤ)) / (n + 1 : ℤ)
      (inv n F' : ℤ) - (inv n F : ℤ) = ((q - 1).natAbs : ℤ) - (q.natAbs : ℤ)) ∧
    (v < u →
      let q := (F (u.val : ℤ) - F (v.val : ℤ)) / (n + 1 : ℤ)
      (inv n F' : ℤ) - (inv n F : ℤ) = ((q + 1).natAbs : ℤ) - (q.natAbs : ℤ)) := by
  have hn0 : n ≠ 0 := by omega
  have hN : (1 : ℤ) < n + 1 := by omega
  set u := π.symm 0
  set v := π.symm ⟨1, by omega⟩
  set F' := fun x => liftMove n .swap (F x)
  have hFu : F' (u.val : ℤ) = F (u.val : ℤ) + 1 := by
    simp only [F', liftMove, if_neg hn0, hF.2 u, u, Equiv.apply_symm_apply]; simp
  have hFv : F' (v.val : ℤ) = F (v.val : ℤ) - 1 := by
    simp only [F', liftMove, if_neg hn0, hF.2 v, v, Equiv.apply_symm_apply]; simp
  have hFother : ∀ i : Fin (n + 1), i ≠ u → i ≠ v → F' (i.val : ℤ) = F (i.val : ℤ) := by
    intro i hiu hiv
    have h0 : ((π i).val : ℤ) ≠ 0 := by
      intro h; apply hiu; apply π.injective; rw [Equiv.apply_symm_apply]; ext; simp only [Fin.val_zero]; omega
    have h1 : ((π i).val : ℤ) ≠ 1 := by
      intro h; apply hiv; apply π.injective; rw [Equiv.apply_symm_apply]; ext; simp; omega
    simp only [F', liftMove, if_neg hn0, hF.2 i, if_neg h0, if_neg h1]
  have hterm_eq : ∀ i j : Fin (n + 1), i < j → ¬(i = u ∧ j = v) → ¬(i = v ∧ j = u) →
      (F' (j.val : ℤ) - F' (i.val : ℤ)) / (n + 1 : ℤ) =
      (F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ) := by
    intro i j hij hnot1 hnot2
    have hpi := hF.2 i
    have hpj := hF.2 j
    have hpi_lt : ((π i).val : ℤ) < n + 1 := by omega
    have hpj_lt : ((π j).val : ℤ) < n + 1 := by omega
    by_cases hiu : i = u
    · subst hiu
      have hjv : j ≠ v := fun h => hnot1 ⟨rfl, h⟩
      have hju : j ≠ u := ne_of_gt hij
      rw [hFu, hFother j hju hjv]
      have hpj2 : 2 ≤ ((π j).val : ℤ) := by
        have h0 : (π j).val ≠ 0 := fun h => hju (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
        have h1 : (π j).val ≠ 1 := fun h => hjv (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
        omega
      have hpu0 : F (u.val : ℤ) % (n + 1 : ℤ) = 0 := by rw [hF.2 u]; simp [u]
      have hrem : (F (j.val : ℤ) - F (u.val : ℤ)) % (n + 1 : ℤ) = ((π j).val : ℤ) := by
        have h1 : (F (j.val : ℤ) - F (u.val : ℤ)) % (n + 1 : ℤ) =
            (F (j.val : ℤ) % (n + 1 : ℤ) - F (u.val : ℤ) % (n + 1 : ℤ)) % (n + 1 : ℤ) := Int.sub_emod _ _ _
        rw [h1, hpj, hpu0, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      have hsub : F (j.val : ℤ) - (F (u.val : ℤ) + 1) = (F (j.val : ℤ) - F (u.val : ℤ)) + (-1) := by ring
      rw [hsub]
      exact ediv_add_eq_of_emod_bounds (by omega) (by omega) (by omega)
    · by_cases hiv : i = v
      · subst hiv
        have hju : j ≠ u := fun h => hnot2 ⟨rfl, h⟩
        have hjv : j ≠ v := ne_of_gt hij
        rw [hFv, hFother j hju hjv]
        have hpj2 : 2 ≤ ((π j).val : ℤ) := by
          have h0 : (π j).val ≠ 0 := fun h => hju (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
          have h1 : (π j).val ≠ 1 := fun h => hjv (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
          omega
        have hpv1 : F (v.val : ℤ) % (n + 1 : ℤ) = 1 := by rw [hF.2 v]; simp [v]
        have hrem : (F (j.val : ℤ) - F (v.val : ℤ)) % (n + 1 : ℤ) = ((π j).val : ℤ) - 1 := by
          have h1 : (F (j.val : ℤ) - F (v.val : ℤ)) % (n + 1 : ℤ) =
              (F (j.val : ℤ) % (n + 1 : ℤ) - F (v.val : ℤ) % (n + 1 : ℤ)) % (n + 1 : ℤ) := Int.sub_emod _ _ _
          rw [h1, hpj, hpv1, Int.emod_eq_of_lt (by omega) (by omega)]
        have hsub : F (j.val : ℤ) - (F (v.val : ℤ) - 1) = (F (j.val : ℤ) - F (v.val : ℤ)) + 1 := by ring
        rw [hsub]
        exact ediv_add_eq_of_emod_bounds (by omega) (by omega) (by omega)
      · by_cases hju : j = u
        · subst hju
          rw [hFu, hFother i hiu hiv]
          have hpi2 : 2 ≤ ((π i).val : ℤ) := by
            have h0 : (π i).val ≠ 0 := fun h => hiu (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
            have h1 : (π i).val ≠ 1 := fun h => hiv (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
            omega
          have hpu0 : F (u.val : ℤ) % (n + 1 : ℤ) = 0 := by rw [hF.2 u]; simp [u]
          have hrem : (F (u.val : ℤ) - F (i.val : ℤ)) % (n + 1 : ℤ) = (n + 1 : ℤ) - ((π i).val : ℤ) := by
            have h1 : (F (u.val : ℤ) - F (i.val : ℤ)) % (n + 1 : ℤ) =
                (F (u.val : ℤ) % (n + 1 : ℤ) - F (i.val : ℤ) % (n + 1 : ℤ)) % (n + 1 : ℤ) := Int.sub_emod _ _ _
            rw [h1, hpu0, hpi]
            have h2 : (0 - ((π i).val : ℤ)) % (n + 1 : ℤ) =
                ((n + 1 : ℤ) - ((π i).val : ℤ)) % (n + 1 : ℤ) := by
              rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
              have : (0 - ((π i).val : ℤ)) - ((n + 1 : ℤ) - ((π i).val : ℤ)) = -((n + 1 : ℤ)) := by ring
              rw [this, Int.neg_emod_self]
            rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
          have hsub : F (u.val : ℤ) + 1 - F (i.val : ℤ) = (F (u.val : ℤ) - F (i.val : ℤ)) + 1 := by ring
          rw [hsub]
          exact ediv_add_eq_of_emod_bounds (by omega) (by omega) (by omega)
        · by_cases hjv : j = v
          · subst hjv
            rw [hFv, hFother i hiu hiv]
            have hpi2 : 2 ≤ ((π i).val : ℤ) := by
              have h0 : (π i).val ≠ 0 := fun h => hiu (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
              have h1 : (π i).val ≠ 1 := fun h => hiv (π.injective (by rw [Equiv.apply_symm_apply]; ext; exact h))
              omega
            have hpv1 : F (v.val : ℤ) % (n + 1 : ℤ) = 1 := by rw [hF.2 v]; simp [v]
            have hrem : (F (v.val : ℤ) - F (i.val : ℤ)) % (n + 1 : ℤ) = (n + 2 : ℤ) - ((π i).val : ℤ) := by
              have h1 : (F (v.val : ℤ) - F (i.val : ℤ)) % (n + 1 : ℤ) =
                  (F (v.val : ℤ) % (n + 1 : ℤ) - F (i.val : ℤ) % (n + 1 : ℤ)) % (n + 1 : ℤ) := Int.sub_emod _ _ _
              rw [h1, hpv1, hpi]
              have h2 : (1 - ((π i).val : ℤ)) % (n + 1 : ℤ) =
                  ((n + 2 : ℤ) - ((π i).val : ℤ)) % (n + 1 : ℤ) := by
                rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
                have : (1 - ((π i).val : ℤ)) - ((n + 2 : ℤ) - ((π i).val : ℤ)) = -((n + 1 : ℤ)) := by ring
                rw [this, Int.neg_emod_self]
              rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
            have hsub : F (v.val : ℤ) - 1 - F (i.val : ℤ) = (F (v.val : ℤ) - F (i.val : ℤ)) + (-1) := by ring
            rw [hsub]
            exact ediv_add_eq_of_emod_bounds (by omega) (by omega) (by omega)
          · rw [hFother i hiu hiv, hFother j hju hjv]
  have hsum_diff : ∀ (a b : Fin (n + 1)), a < b →
      (∀ i j : Fin (n + 1), i < j → ¬(i = a ∧ j = b) →
        (F' (j.val : ℤ) - F' (i.val : ℤ)) / (n + 1 : ℤ) =
        (F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)) →
      (inv n F' : ℤ) - (inv n F : ℤ) =
        (((F' (b.val : ℤ) - F' (a.val : ℤ)) / (n + 1 : ℤ)).natAbs : ℤ) -
        (((F (b.val : ℤ) - F (a.val : ℤ)) / (n + 1 : ℤ)).natAbs : ℤ) := by
    intro a b hab hsame
    simp only [inv, Nat.cast_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hab]
      · intro j _ hjb
        by_cases haj : a < j
        · rw [if_pos haj, if_pos haj, hsame a j haj (fun h => hjb h.2)]; ring
        · simp [haj]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i < j
      · rw [if_pos hij, if_pos hij, hsame i j hij (fun h => hia h.1)]; ring
      · simp [hij]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  constructor
  · intro huv
    have hsd := hsum_diff u v huv (fun i j hij h1 => hterm_eq i j hij h1 (fun h => by omega))
    rw [hsd, hFu, hFv]
    have hpu0 : F (u.val : ℤ) % (n + 1 : ℤ) = 0 := by rw [hF.2 u]; simp [u]
    have hpv1 : F (v.val : ℤ) % (n + 1 : ℤ) = 1 := by rw [hF.2 v]; simp [v]
    have hrem : (F (v.val : ℤ) - F (u.val : ℤ)) % (n + 1 : ℤ) = 1 := by
      have h1 := Int.sub_emod (F (v.val : ℤ)) (F (u.val : ℤ)) (n + 1 : ℤ)
      rw [h1, hpv1, hpu0, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
    have hq' : (F (v.val : ℤ) - 1 - (F (u.val : ℤ) + 1)) / (n + 1 : ℤ) =
        (F (v.val : ℤ) - F (u.val : ℤ)) / (n + 1 : ℤ) - 1 := by
      have hsub : F (v.val : ℤ) - 1 - (F (u.val : ℤ) + 1) = (F (v.val : ℤ) - F (u.val : ℤ)) - 2 := by ring
      rw [hsub]
      exact ediv_sub_two_of_emod_one (by omega) hrem
    rw [hq']
  · intro hvu
    have hsd := hsum_diff v u hvu (fun i j hij h1 => hterm_eq i j hij (fun h => by omega) h1)
    rw [hsd, hFu, hFv]
    have hpu0 : F (u.val : ℤ) % (n + 1 : ℤ) = 0 := by rw [hF.2 u]; simp [u]
    have hpv1 : F (v.val : ℤ) % (n + 1 : ℤ) = 1 := by rw [hF.2 v]; simp [v]
    have hrem : (F (u.val : ℤ) - F (v.val : ℤ)) % (n + 1 : ℤ) = n := by
      have h1 := Int.sub_emod (F (u.val : ℤ)) (F (v.val : ℤ)) (n + 1 : ℤ)
      rw [h1, hpu0, hpv1]
      have h2 : (0 - 1 : ℤ) % (n + 1 : ℤ) = (n : ℤ) % (n + 1 : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have : (0 - 1 : ℤ) - (n : ℤ) = -((n + 1 : ℤ)) := by ring
        rw [this, Int.neg_emod_self]
      rw [h2, Int.emod_eq_of_lt (by omega) (by omega)]
    have hq' : (F (u.val : ℤ) + 1 - (F (v.val : ℤ) - 1)) / (n + 1 : ℤ) =
        (F (u.val : ℤ) - F (v.val : ℤ)) / (n + 1 : ℤ) + 1 := by
      have hsub : F (u.val : ℤ) + 1 - (F (v.val : ℤ) - 1) = (F (u.val : ℤ) - F (v.val : ℤ)) + 2 := by ring
      rw [hsub]
      exact ediv_add_two_of_emod_pred (by omega) (by omega)
    rw [hq']

lemma inv_liftWord_le_cost {n : ℕ} (w : List Move) :
    inv n (liftWord n w) ≤ cost w := by
  by_cases hn : n = 0
  · subst hn
    have : inv 0 (liftWord 0 w) = 0 := by
      simp only [inv]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      have : i = j := Fin.ext (by omega)
      simp [this]
    omega
  · have hn1 : 1 ≤ n := by omega
    induction w using List.reverseRecOn with
    | nil =>
      have : inv n (liftWord n []) = 0 := by
        simp only [inv, liftWord, List.foldl_nil]
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        split_ifs with hij
        · have : ((j.val : ℤ) - (i.val : ℤ)) / (n + 1 : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by omega) (by omega)
          simp [this]
        · rfl
      omega
    | append_singleton w m ih =>
      have hstep_perm : ∀ m : Move, Function.Bijective (step (n := n) m) := by
        intro m; cases m with
        | rotate =>
          exact (Finite.injective_iff_bijective).mp (fun a b hab => by
            simp only [step, Fin.mk.injEq] at hab
            have ha := a.isLt; have hb := b.isLt
            by_cases ha_eq : a.val = n <;> by_cases hb_eq : b.val = n
            · ext; omega
            · rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
            · rw [hb_eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; ext; omega)
        | swap => exact (Equiv.swap 0 (1 : Fin (n + 1))).bijective
      have hfold_bij : Function.Bijective (fun i : Fin (n + 1) => w.foldl (fun x m => step m x) i) := by
        clear ih
        induction w with
        | nil => exact Function.bijective_id
        | cons m' ws' ih' =>
          have : (fun i : Fin (n + 1) => (m' :: ws').foldl (fun x m => step m x) i) =
              (fun i => ws'.foldl (fun x m => step m x) i) ∘ (step m') := by
            ext i; simp
          rw [this]
          exact Function.Bijective.comp ih' (hstep_perm m')
      let πw : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective _ hfold_bij
      have hFw : IsLift πw (liftWord n w) :=
        ⟨liftWord_periodic n w, fun i => by rw [liftWord_mod]; rfl⟩
      have hcomp : liftWord n (w ++ [m]) = fun x => liftMove n m (liftWord n w x) := by
        ext x; simp [liftWord]
      rw [hcomp]
      cases m with
      | rotate =>
        have hcost : cost (w ++ [.rotate]) = cost w := by
          simp [cost, List.count_append]
        rw [hcost]
        have hinv : inv n (fun x => liftMove n .rotate (liftWord n w x)) = inv n (liftWord n w) :=
          lift_shift_const hFw 1
        omega
      | swap =>
        have hcost : cost (w ++ [.swap]) = cost w + 1 := by
          simp [cost, List.count_append]
        rw [hcost]
        have hdiff := inv_comp_swap_diff hn1 hFw
        set u := πw.symm 0
        set v := πw.symm ⟨1, by omega⟩
        have huv_ne : u ≠ v := by
          intro h; have := congrArg πw h; simp [u, v, Fin.ext_iff] at this
        rcases lt_or_gt_of_ne huv_ne with huv | hvu
        · have h1 := hdiff.1 huv
          omega
        · have h1 := hdiff.2 hvu
          omega

lemma exists_word_of_lift {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) :
    ∃ w : List Move, realizes w π ∧ cost w ≤ inv n F := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨[], fun i => Fin.ext (by omega), Nat.zero_le _⟩
  · have hn1 : 1 ≤ n := by omega
    suffices ∀ k : ℕ, ∀ (π : Equiv.Perm (Fin (n + 1))) (F : ℤ → ℤ),
        IsLift π F → inv n F = k → ∃ w : List Move, realizes w π ∧ cost w ≤ k by
      exact this (inv n F) π F hF rfl
    intro k
    induction k with
    | zero =>
      intro π F hF hinv0
      -- When inv n F = 0, F is strictly increasing on Fin (n+1) with F(j) - F(i) < n+1
      have hq0 : ∀ i j : Fin (n + 1), i < j → (F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ) = 0 := by
        intro i j hij
        have hsum : ∀ i' : Fin (n + 1), (∑ j' : Fin (n + 1),
            if i' < j' then ((F (j'.val : ℤ) - F (i'.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0) = 0 := by
          intro i'
          exact Finset.sum_eq_zero_iff.mp hinv0 i' (Finset.mem_univ i')
        have hterm := Finset.sum_eq_zero_iff.mp (hsum i) j (Finset.mem_univ j)
        rw [if_pos hij] at hterm
        exact Int.natAbs_eq_zero.mp hterm
      have hlt : ∀ i j : Fin (n + 1), i < j → 0 < F (j.val : ℤ) - F (i.val : ℤ) ∧
          F (j.val : ℤ) - F (i.val : ℤ) < n + 1 := by
        intro i j hij
        have hq := hq0 i j hij
        have hne := lift_diff_mod_ne_zero hF (ne_of_lt hij)
        have hdiv := Int.emod_add_mul_ediv (F (j.val : ℤ) - F (i.val : ℤ)) (n + 1 : ℤ)
        rw [hq, mul_zero, add_zero] at hdiv
        have hmod0 := Int.emod_nonneg (F (j.val : ℤ) - F (i.val : ℤ)) (by omega : (n + 1 : ℤ) ≠ 0)
        have hmodN := Int.emod_lt_of_pos (F (j.val : ℤ) - F (i.val : ℤ)) (by omega : (0 : ℤ) < n + 1)
        omega
      -- Therefore F(i) = F(0) + i for all i : Fin (n+1)
      have hlin : ∀ i : Fin (n + 1), F (i.val : ℤ) = F 0 + (i.val : ℤ) := by
        have hstep : ∀ m : ℕ, (hm : m < n + 1) → F 0 + (m : ℤ) ≤ F (m : ℤ) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            have h1 := ih (by omega)
            have h2 := (hlt ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def])).1
            simp only at h2
            omega
        have htop : ∀ m : ℕ, (hm : m < n + 1) → F (m : ℤ) ≤ F 0 + (m : ℤ) := by
          intro m hm
          by_contra hgt
          push Not at hgt
          have hstep_up : ∀ k : ℕ, m ≤ k → k < n + 1 → F 0 + (k : ℤ) + 1 ≤ F (k : ℤ) := by
            intro k hmk hk
            induction k with
            | zero =>
              have hm0 : m = 0 := by omega
              subst hm0; simp at hgt
            | succ k ih =>
              by_cases heq : k + 1 = m
              · subst heq; omega
              · have h1 := ih (by omega) (by omega)
                have h2 := (hlt ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])).1
                simp only at h2
                omega
          have hlast := hstep_up n (by omega) (by omega)
          have hlt_last := (hlt ⟨0, by omega⟩ ⟨n, by omega⟩ (by simp [Fin.lt_def]; omega)).2
          simp only [Nat.cast_zero] at hlt_last
          omega
        intro i
        have h1 := hstep i.val i.isLt
        have h2 := htop i.val i.isLt
        omega
      -- Realize π by r = (π 0).val rotations
      set r := (π 0).val
      refine ⟨List.replicate r Move.rotate, ?_, ?_⟩
      · intro i
        have hfold : ∀ (m : ℕ) (x : Fin (n + 1)),
            ((List.replicate m Move.rotate).foldl (fun z a => step a z) x).val =
            (x.val + m) % (n + 1) := by
          intro m
          induction m with
          | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
          | succ m ih =>
            intro x
            rw [List.replicate_succ, List.foldl_cons, ih]
            simp only [step, Nat.mod_add_mod]
            congr 1; omega
        ext
        rw [hfold r i]
        have hFi := hF.2 i
        have hF0 := hF.2 0
        rw [hlin i] at hFi
        have hF0' : F 0 % (n + 1 : ℤ) = (r : ℤ) := by simpa [r] using hF0
        have hmod_add : (F 0 + (i.val : ℤ)) % (n + 1 : ℤ) = ((r : ℤ) + (i.val : ℤ)) % (n + 1 : ℤ) := by
          have hr_mod : (r : ℤ) % (n + 1 : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
          rw [Int.add_emod, hF0', ← hr_mod, ← Int.add_emod, hr_mod]
        rw [hmod_add] at hFi
        have hcast : (((i.val + r) % (n + 1) : ℕ) : ℤ) = ((r : ℤ) + (i.val : ℤ)) % (n + 1 : ℤ) := by
          push_cast; rw [add_comm]
        omega
      · simp [cost, List.count_replicate]
    | succ k ih =>
      intro π F hF hinv
      -- Since inv n F = k + 1 > 0, F cannot be strictly increasing on ℤ
      have hnot_mono : ¬ (∀ x y : ℤ, x < y → F x < F y) := by
        intro hmono
        have hinv0 : inv n F = 0 := by
          simp only [inv]
          apply Finset.sum_eq_zero; intro i _
          apply Finset.sum_eq_zero; intro j _
          split_ifs with hij
          · have h1 : F (i.val : ℤ) < F (j.val : ℤ) := hmono _ _ (by exact_mod_cast hij)
            have h2 : F (j.val : ℤ) < F ((i.val : ℤ) + (n + 1 : ℤ)) := hmono _ _ (by omega)
            rw [hF.1] at h2
            have : (F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ) = 0 :=
              Int.ediv_eq_zero_of_lt (by omega) (by omega)
            simp [this]
          · rfl
        omega
      -- Hence F⁻¹ is not strictly increasing, so ∃ r : ℤ, F⁻¹(r) > F⁻¹(r+1)
      have hex_r : ∃ x y : ℤ, y < x ∧ F y = F x + 1 := by
        by_contra hall
        push Not at hall
        apply hnot_mono
        -- If for all z, F⁻¹(z) < F⁻¹(z+1), then F⁻¹ is strictly increasing, hence F is too
        have hstep : ∀ z : ℤ, ∀ x y : ℤ, F x = z → F y = z + 1 → x < y := by
          intro z x y hx hy
          have hle : x ≤ y := by
            by_contra hlt
            push Not at hlt
            exact hall x y hlt (by omega)
          have hne : x ≠ y := by intro h; subst h; omega
          omega
        have hinv_mono : ∀ z1 z2 : ℤ, z1 < z2 → ∀ x y : ℤ, F x = z1 → F y = z2 → x < y := by
          intro z1 z2 hz
          obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z2 - z1 - 1)
          have hz2 : z2 = z1 + 1 + (d : ℤ) := by omega
          subst hz2
          clear hz hd
          induction d with
          | zero =>
            intro x y hx hy
            exact hstep z1 x y hx (by omega)
          | succ d ihd =>
            intro x y hx hy
            obtain ⟨w, hw⟩ := lift_surjective hF (z1 + 1 + (d : ℤ))
            have h1 := ihd x w hx hw
            have h2 := hstep (z1 + 1 + (d : ℤ)) w y hw (by omega)
            omega
        intro x y hxy
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact (ne_of_lt hxy) (lift_injective hF heq.symm)
        · exact absurd (hinv_mono (F y) (F x) hlt y x rfl rfl) (by omega)
      obtain ⟨x, y, hyx, hFy⟩ := hex_r
      -- Shift F by c = -F x so F1 x = 0 and F1 y = 1
      set c : ℤ := -F x
      set F1 : ℤ → ℤ := fun z => F z + c
      set r_rot : ℕ := (c % (n + 1 : ℤ)).toNat
      have hr_lt : r_rot < n + 1 := by
        have := Int.emod_lt_of_pos c (by omega : (0 : ℤ) < n + 1); omega
      have hr_cast : (r_rot : ℤ) = c % (n + 1 : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg c (by omega : (n + 1 : ℤ) ≠ 0))
      -- Rotation permutation ρ^{r_rot}
      let rotPerm : Equiv.Perm (Fin (n + 1)) :=
        { toFun := fun i => ⟨(i.val + r_rot) % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
          invFun := fun i => ⟨(i.val + (n + 1 - r_rot)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
          left_inv := fun i => by
            ext; simp only [Nat.mod_add_mod]
            have : i.val + r_rot + (n + 1 - r_rot) = i.val + (n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i => by
            ext; simp only [Nat.mod_add_mod]
            have : i.val + (n + 1 - r_rot) + r_rot = i.val + (n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
      let π1 : Equiv.Perm (Fin (n + 1)) := π.trans rotPerm
      have hF1 : IsLift π1 F1 := by
        refine ⟨fun z => by simp [F1, hF.1]; ring, fun i => ?_⟩
        simp only [F1, π1, Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk]
        have h1 : (F (i.val : ℤ) + c) % (n + 1 : ℤ) =
            (F (i.val : ℤ) % (n + 1 : ℤ) + c % (n + 1 : ℤ)) % (n + 1 : ℤ) := Int.add_emod _ _ _
        rw [h1, hF.2 i, ← hr_cast]
        norm_cast
      have hinv1 : inv n F1 = k + 1 := by rw [lift_shift_const hF c, hinv]
      -- Apply swap to F1 to get F2 with inv n F2 = k
      set F2 : ℤ → ℤ := fun z => liftMove n .swap (F1 z)
      let swapPerm : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (1 : Fin (n + 1))
      let π2 : Equiv.Perm (Fin (n + 1)) := π1.trans swapPerm
      have hF2 : IsLift π2 F2 := by
        refine ⟨fun z => by simp only [F2, hF1.1, liftMove_periodic], fun i => ?_⟩
        simp only [F2, π2, Equiv.trans_apply, swapPerm]
        have hF1i := hF1.2 i
        have hF1_eq : F1 (i.val : ℤ) = ((π1 i).val : ℤ) + (F1 (i.val : ℤ) / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
          have := Int.emod_add_mul_ediv (F1 (i.val : ℤ)) (n + 1 : ℤ); linarith
        have hper : ∀ m : ℤ, liftMove n .swap (((π1 i).val : ℤ) + m * (n + 1 : ℤ)) =
            liftMove n .swap ((π1 i).val : ℤ) + m * (n + 1 : ℤ) := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ m ihm =>
            have h1 : ((π1 i).val : ℤ) + (↑m + 1) * ((n : ℤ) + 1) =
                (((π1 i).val : ℤ) + ↑m * ((n : ℤ) + 1)) + ((n : ℤ) + 1) := by ring
            rw [h1, liftMove_periodic, ihm]; ring
          | pred m ihm =>
            have h1 : ((π1 i).val : ℤ) + (-(↑m) - 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) =
                ((π1 i).val : ℤ) + (-(↑m)) * ((n : ℤ) + 1) := by ring
            have h2 := liftMove_periodic n .swap (((π1 i).val : ℤ) + (-(↑m) - 1) * ((n : ℤ) + 1))
            rw [h1, ihm] at h2; omega
        rw [hF1_eq, hper, Int.add_mul_emod_self_right]
        exact liftMove_mod n .swap (π1 i)
      -- Show inv n F2 = k using inv_comp_swap_diff
      have hinv2 : inv n F2 = k := by
        have hdiff := inv_comp_swap_diff hn1 hF1
        set u := π1.symm 0
        set v := π1.symm ⟨1, by omega⟩
        have hF1x : F1 x = 0 := by simp [F1, c]
        have hF1y : F1 y = 1 := by simp [F1, c, hFy]
        have hx_mod : x % (n + 1 : ℤ) = (u.val : ℤ) := by
          have h := lift_mod_eq hF1 x
          rw [hF1x] at h
          have hπ : π1 ⟨(x % (n + 1 : ℤ)).toNat, by
              have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩ = 0 := by
            ext; simpa using h.symm
          have heq := π1.injective (hπ.trans (Equiv.apply_symm_apply π1 0).symm)
          have hval : (x % (n + 1 : ℤ)).toNat = u.val := congrArg Fin.val heq
          have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
          omega
        have hy_mod : y % (n + 1 : ℤ) = (v.val : ℤ) := by
          have h := lift_mod_eq hF1 y
          rw [hF1y, Int.emod_eq_of_lt (by omega) (by omega)] at h
          have hπ : π1 ⟨(y % (n + 1 : ℤ)).toNat, by
              have := Int.emod_nonneg y (by omega : (n + 1 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos y (by omega : (0 : ℤ) < n + 1); omega⟩ = ⟨1, by omega⟩ := by
            ext; simpa using h.symm
          have heq := π1.injective (hπ.trans (Equiv.apply_symm_apply π1 ⟨1, by omega⟩).symm)
          have hval : (y % (n + 1 : ℤ)).toNat = v.val := congrArg Fin.val heq
          have := Int.emod_nonneg y (by omega : (n + 1 : ℤ) ≠ 0)
          omega
        set qx : ℤ := x / (n + 1 : ℤ)
        set qy : ℤ := y / (n + 1 : ℤ)
        have hx_eq : x = (u.val : ℤ) + qx * (n + 1 : ℤ) := by
          have := Int.emod_add_mul_ediv x (n + 1 : ℤ); linarith
        have hy_eq : y = (v.val : ℤ) + qy * (n + 1 : ℤ) := by
          have := Int.emod_add_mul_ediv y (n + 1 : ℤ); linarith
        have hF1u : F1 (u.val : ℤ) = -qx * (n + 1 : ℤ) := by
          have := lift_add_mul hF1 (u.val : ℤ) qx
          rw [← hx_eq, hF1x] at this; linarith
        have hF1v : F1 (v.val : ℤ) = 1 - qy * (n + 1 : ℤ) := by
          have := lift_add_mul hF1 (v.val : ℤ) qy
          rw [← hy_eq, hF1y] at this; linarith
        have huv_ne : u ≠ v := by
          intro h; have := congrArg π1 h; simp [u, v, Fin.ext_iff] at this
        rcases lt_or_gt_of_ne huv_ne with huv | hvu
        · have huv_val : (u.val : ℤ) < (v.val : ℤ) := by exact_mod_cast huv
          have huN : (u.val : ℤ) < n + 1 := by omega
          have hvN : (v.val : ℤ) < n + 1 := by omega
          have hq_pos : 1 ≤ (F1 (v.val : ℤ) - F1 (u.val : ℤ)) / (n + 1 : ℤ) := by
            have hqxy : qy < qx := by nlinarith
            have hsub : F1 (v.val : ℤ) - F1 (u.val : ℤ) = 1 + (qx - qy) * (n + 1 : ℤ) := by linarith
            rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
            have : (1 : ℤ) / (n + 1 : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
            omega
          have h1 := hdiff.1 huv
          change (inv n F2 : ℤ) - (inv n F1 : ℤ) = _ at h1
          omega
        · have hvu_val : (v.val : ℤ) < (u.val : ℤ) := by exact_mod_cast hvu
          have huN : (u.val : ℤ) < n + 1 := by omega
          have hvN : (v.val : ℤ) < n + 1 := by omega
          have hq_neg : (F1 (u.val : ℤ) - F1 (v.val : ℤ)) / (n + 1 : ℤ) ≤ -1 := by
            have hqxy : qy ≤ qx := by nlinarith
            have hsub : F1 (u.val : ℤ) - F1 (v.val : ℤ) = (n : ℤ) + (-(qx - qy + 1)) * (n + 1 : ℤ) := by linarith
            rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
            have : (n : ℤ) / (n + 1 : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
            omega
          have h1 := hdiff.2 hvu
          change (inv n F2 : ℤ) - (inv n F1 : ℤ) = _ at h1
          omega
      obtain ⟨w2, hw2, hc2⟩ := ih π2 F2 hF2 hinv2
      -- Construct w = w2 ++ [.swap] ++ replicate (n + 1 - r_rot) .rotate
      set r_inv := n + 1 - r_rot
      refine ⟨w2 ++ [.swap] ++ List.replicate r_inv Move.rotate, ?_, ?_⟩
      · intro i
        have hfold_rot : ∀ (m : ℕ) (z : Fin (n + 1)),
            ((List.replicate m Move.rotate).foldl (fun a b => step b a) z).val =
            (z.val + m) % (n + 1) := by
          intro m
          induction m with
          | zero => intro z; simp [Nat.mod_eq_of_lt z.isLt]
          | succ m ihm =>
            intro z
            rw [List.replicate_succ, List.foldl_cons, ihm]
            simp only [step, Nat.mod_add_mod]; congr 1; omega
        rw [List.foldl_append, List.foldl_append, hw2 i]
        have hstep_swap : ([Move.swap]).foldl (fun z a => step a z) (π2 i) = π1 i := by
          simp [step, π2, swapPerm]
        rw [hstep_swap]
        ext
        rw [hfold_rot r_inv]
        simp only [π1, Equiv.trans_apply, rotPerm, Equiv.coe_fn_mk, Nat.mod_add_mod, r_inv]
        have : (π i).val + r_rot + (n + 1 - r_rot) = (π i).val + (n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (π i).isLt]
      · simp only [cost, List.count_append, List.count_singleton, List.count_replicate]
        simp only [beq_self_eq_true, ↓reduceIte]
        have : (Move.rotate == Move.swap) = false := rfl
        rw [this]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.add_le_add_right hc2 1

/-! ### Section 3: Displacement Range Bound at a Minimizer -/

def shiftDown (n : ℕ) (F : ℤ → ℤ) (a : Fin (n + 1)) (x : ℤ) : ℤ :=
  if x % (n + 1 : ℤ) = (a.val : ℤ) then F x - (n + 1 : ℤ) else F x

def shiftUp (n : ℕ) (F : ℤ → ℤ) (b : Fin (n + 1)) (x : ℤ) : ℤ :=
  if x % (n + 1 : ℤ) = (b.val : ℤ) then F x + (n + 1 : ℤ) else F x

lemma isLift_shiftDown {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (a : Fin (n + 1)) : IsLift π (shiftDown n F a) := by
  refine ⟨fun x => ?_, fun i => ?_⟩
  · simp only [shiftDown, Int.add_emod_right, hF.1]; split_ifs <;> ring
  · simp only [shiftDown]
    split_ifs
    · rw [Int.sub_emod_right, hF.2 i]
    · exact hF.2 i

lemma isLift_shiftUp {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (b : Fin (n + 1)) : IsLift π (shiftUp n F b) := by
  refine ⟨fun x => ?_, fun i => ?_⟩
  · simp only [shiftUp, Int.add_emod_right, hF.1]; split_ifs <;> ring
  · simp only [shiftUp]
    split_ifs
    · rw [Int.add_emod_right, hF.2 i]
    · exact hF.2 i

/-- Set `A(a) = {x ∈ (a, a+N) | F x < F a}` as a Finset of ℤ. -/
noncomputable def setA (n : ℕ) (F : ℤ → ℤ) (a : ℤ) : Finset ℤ :=
  (Finset.Ioo a (a + (n + 1 : ℤ))).filter (fun x => F x < F a)

/-- Set `B(b) = {y ∈ (b-N, b) | F y > F b}` as a Finset of ℤ. -/
noncomputable def setB (n : ℕ) (F : ℤ → ℤ) (b : ℤ) : Finset ℤ :=
  (Finset.Ioo (b - (n + 1 : ℤ)) b).filter (fun y => F b < F y)

lemma card_setB_add_N {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (b : ℤ) :
    (setB n F (b + (n + 1 : ℤ))).card = (setB n F b).card := by
  apply Finset.card_bij (fun y _ => y - (n + 1 : ℤ))
  · intro y hy
    simp only [setB, Finset.mem_filter, Finset.mem_Ioo] at hy ⊢
    refine ⟨by omega, ?_⟩
    have h1 := hF.1 (y - (n + 1 : ℤ))
    have h2 := hF.1 b
    rw [sub_add_cancel] at h1
    omega
  · intro y1 _ y2 _ h; omega
  · intro y hy
    simp only [setB, Finset.mem_filter, Finset.mem_Ioo] at hy
    refine ⟨y + (n + 1 : ℤ), ?_, by omega⟩
    simp only [setB, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨by omega, ?_⟩
    rw [hF.1 y, hF.1 b]; omega

lemma inv_shiftDown_eq {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (a : Fin (n + 1)) :
    (inv n (shiftDown n F a) : ℤ) - (inv n F : ℤ) =
      (n : ℤ) - 2 * ((setA n F (a.val : ℤ)).card : ℤ) := by
  have hmod_fin : ∀ i : Fin (n + 1), (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := fun i =>
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hval_a : shiftDown n F a (a.val : ℤ) = F (a.val : ℤ) - (n + 1 : ℤ) := by
    simp [shiftDown, hmod_fin]
  have hval_ne : ∀ i : Fin (n + 1), i ≠ a → shiftDown n F a (i.val : ℤ) = F (i.val : ℤ) := by
    intro i hia
    simp only [shiftDown, hmod_fin]
    rw [if_neg (by intro h; apply hia; ext; omega)]
  -- Compute difference directly on Fin (n+1) × Fin (n+1)
  have hdiff : (inv n (shiftDown n F a) : ℤ) - (inv n F : ℤ) =
      ∑ j : Fin (n + 1),
        if a < j then (if F (j.val : ℤ) < F (a.val : ℤ) then (-1 : ℤ) else 1)
        else if j < a then (if F ((j.val : ℤ) + (n + 1 : ℤ)) < F (a.val : ℤ) then (-1 : ℤ) else 1)
        else 0 := by
    simp only [inv, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1),
          (((if i < j then ((shiftDown n F a (j.val : ℤ) - shiftDown n F a (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ) -
           ((if i < j then ((F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ))) =
        if i = a then
          ∑ j : Fin (n + 1), if a < j then (if F (j.val : ℤ) < F (a.val : ℤ) then (-1 : ℤ) else 1) else 0
        else if i < a then
          if F ((i.val : ℤ) + (n + 1 : ℤ)) < F (a.val : ℤ) then (-1 : ℤ) else 1
        else 0 := by
      intro i
      by_cases hia : i = a
      · subst i; rw [if_pos rfl]
        apply Finset.sum_congr rfl; intro j _
        by_cases haj : a < j
        · rw [if_pos haj, if_pos haj, if_pos haj, hval_a, hval_ne j (ne_of_gt haj)]
          have hsub : F (j.val : ℤ) - (F (a.val : ℤ) - (n + 1 : ℤ)) =
              (F (j.val : ℤ) - F (a.val : ℤ)) + 1 * (n + 1 : ℤ) := by ring
          rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
          rw [ediv_abs_add_one (by omega : (0 : ℤ) < n + 1)]
          by_cases hlt : F (j.val : ℤ) < F (a.val : ℤ)
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
        · simp [haj]
      · rw [if_neg hia]
        rw [Finset.sum_eq_single a]
        · by_cases hia_lt : i < a
          · rw [if_pos hia_lt, if_pos hia_lt, if_pos hia_lt, hval_a, hval_ne i hia]
            have hsub : F (a.val : ℤ) - (n + 1 : ℤ) - F (i.val : ℤ) =
                (F (a.val : ℤ) - F (i.val : ℤ)) + (-1) * (n + 1 : ℤ) := by ring
            rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
            have hne := lift_diff_mod_ne_zero hF hia
            rw [show (F (a.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ) + (-1) =
                (F (a.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ) - 1 by ring]
            rw [ediv_abs_sub_one (by omega : (0 : ℤ) < n + 1), hF.1]
            have hne' : F (i.val : ℤ) + (n + 1 : ℤ) ≠ F (a.val : ℤ) := by
              intro h; apply hne
              have : F (a.val : ℤ) - F (i.val : ℤ) = n + 1 := by omega
              rw [this, Int.emod_self]
            by_cases hlt : F (i.val : ℤ) + (n + 1 : ℤ) < F (a.val : ℤ)
            · rw [if_neg (by omega), if_pos hlt]
            · rw [if_pos (by omega), if_neg hlt]
          · simp [hia_lt]
        · intro j _ hja
          rw [hval_ne i hia, hval_ne j hja]; ring
        · intro ha; exact absurd (Finset.mem_univ a) ha
    calc
      _ = ∑ i : Fin (n + 1),
            if i = a then
              ∑ j : Fin (n + 1), if a < j then (if F (j.val : ℤ) < F (a.val : ℤ) then (-1 : ℤ) else 1) else 0
            else if i < a then
              if F ((i.val : ℤ) + (n + 1 : ℤ)) < F (a.val : ℤ) then (-1 : ℤ) else 1
            else 0 := Finset.sum_congr rfl (fun i _ => hsplit i)
      _ = (∑ j : Fin (n + 1), if a < j then (if F (j.val : ℤ) < F (a.val : ℤ) then (-1 : ℤ) else 1) else 0) +
          (∑ i : Fin (n + 1), if i < a then (if F ((i.val : ℤ) + (n + 1 : ℤ)) < F (a.val : ℤ) then (-1 : ℤ) else 1) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro i hi
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rw [if_neg hia]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases h1 : a < j
        · simp [h1, not_lt_of_gt h1]
        · simp [h1]
  rw [hdiff]
  -- Biject Fin (n+1) \ {a} with Ioo (a.val : ℤ) (a.val + n + 1)
  have hbij : (∑ j : Fin (n + 1),
        if a < j then (if F (j.val : ℤ) < F (a.val : ℤ) then (-1 : ℤ) else 1)
        else if j < a then (if F ((j.val : ℤ) + (n + 1 : ℤ)) < F (a.val : ℤ) then (-1 : ℤ) else 1)
        else 0) =
      ∑ x ∈ Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ)),
        if F x < F (a.val : ℤ) then (-1 : ℤ) else 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    apply Finset.sum_bij (fun j _ => if a < j then (j.val : ℤ) else (j.val : ℤ) + (n + 1 : ℤ))
    · intro j hj
      have hja : j ≠ a := (Finset.mem_erase.mp hj).1
      simp only [Finset.mem_Ioo]
      split_ifs with h1
      · constructor <;> omega
      · have : j < a := lt_of_le_of_ne (not_lt.mp h1) hja
        constructor <;> omega
    · intro j1 hj1 j2 hj2 h
      have h1 : j1 ≠ a := (Finset.mem_erase.mp hj1).1
      have h2 : j2 ≠ a := (Finset.mem_erase.mp hj2).1
      split_ifs at h with ha1 ha2 ha2
      · ext; omega
      · exfalso; have : j2 < a := lt_of_le_of_ne (not_lt.mp ha2) h2; omega
      · exfalso; have : j1 < a := lt_of_le_of_ne (not_lt.mp ha1) h1; omega
      · ext; omega
    · intro x hx
      simp only [Finset.mem_Ioo] at hx
      by_cases hlt : x < (n + 1 : ℤ)
      · refine ⟨⟨x.toNat, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
        have hax : a < ⟨x.toNat, by omega⟩ := by rw [Fin.lt_def]; simp; omega
        rw [if_pos hax]; simp; omega
      · refine ⟨⟨(x - (n + 1 : ℤ)).toNat, by omega⟩,
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
        have hax : ¬ (a < ⟨(x - (n + 1 : ℤ)).toNat, by omega⟩) := by rw [Fin.lt_def]; simp; omega
        rw [if_neg hax]; simp; omega
    · intro j hj
      have hja : j ≠ a := (Finset.mem_erase.mp hj).1
      by_cases h1 : a < j
      · rw [if_pos h1, if_pos h1]
      · have h2 : j < a := lt_of_le_of_ne (not_lt.mp h1) hja
        rw [if_neg h1, if_pos h2, if_neg h1]
  rw [hbij]
  have hsum_filter : (∑ x ∈ Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ)),
        if F x < F (a.val : ℤ) then (-1 : ℤ) else 1) =
      ((Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ))).card : ℤ) -
      2 * ((setA n F (a.val : ℤ)).card : ℤ) := by
    simp only [setA, Finset.card_filter, Nat.cast_sum]
    have hc : ((Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ))).card : ℤ) =
        ∑ _x ∈ Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ)), (1 : ℤ) := by simp
    rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring
  rw [hsum_filter, Int.card_Ioo]
  omega

lemma inv_shiftUp_eq {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F) (b : Fin (n + 1)) :
    (inv n (shiftUp n F b) : ℤ) - (inv n F : ℤ) =
      (n : ℤ) - 2 * ((setB n F (b.val : ℤ)).card : ℤ) := by
  have hmod_fin : ∀ i : Fin (n + 1), (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := fun i =>
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hval_b : shiftUp n F b (b.val : ℤ) = F (b.val : ℤ) + (n + 1 : ℤ) := by
    simp [shiftUp, hmod_fin]
  have hval_ne : ∀ i : Fin (n + 1), i ≠ b → shiftUp n F b (i.val : ℤ) = F (i.val : ℤ) := by
    intro i hib
    simp only [shiftUp, hmod_fin]
    rw [if_neg (by intro h; apply hib; ext; omega)]
  have hdiff : (inv n (shiftUp n F b) : ℤ) - (inv n F : ℤ) =
      ∑ j : Fin (n + 1),
        if j < b then (if F (b.val : ℤ) < F (j.val : ℤ) then (-1 : ℤ) else 1)
        else if b < j then (if F (b.val : ℤ) < F ((j.val : ℤ) - (n + 1 : ℤ)) then (-1 : ℤ) else 1)
        else 0 := by
    simp only [inv, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ i : Fin (n + 1),
        (∑ j : Fin (n + 1),
          (((if i < j then ((shiftUp n F b (j.val : ℤ) - shiftUp n F b (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ) -
           ((if i < j then ((F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ))) =
        if i = b then
          ∑ j : Fin (n + 1), if b < j then (if F (b.val : ℤ) < F ((j.val : ℤ) - (n + 1 : ℤ)) then (-1 : ℤ) else 1) else 0
        else if i < b then
          if F (b.val : ℤ) < F (i.val : ℤ) then (-1 : ℤ) else 1
        else 0 := by
      intro i
      by_cases hib : i = b
      · subst i; rw [if_pos rfl]
        apply Finset.sum_congr rfl; intro j _
        by_cases hbj : b < j
        · rw [if_pos hbj, if_pos hbj, if_pos hbj, hval_b, hval_ne j (ne_of_gt hbj)]
          have hsub : F (j.val : ℤ) - (F (b.val : ℤ) + (n + 1 : ℤ)) =
              (F (j.val : ℤ) - F (b.val : ℤ)) + (-1) * (n + 1 : ℤ) := by ring
          rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
          have hne := lift_diff_mod_ne_zero hF (ne_of_lt hbj)
          have hFjm : F ((j.val : ℤ) - (n + 1 : ℤ)) = F (j.val : ℤ) - (n + 1 : ℤ) := by
            have := hF.1 ((j.val : ℤ) - (n + 1 : ℤ)); rw [sub_add_cancel] at this; omega
          rw [show (F (j.val : ℤ) - F (b.val : ℤ)) / (n + 1 : ℤ) + (-1) =
              (F (j.val : ℤ) - F (b.val : ℤ)) / (n + 1 : ℤ) - 1 by ring]
          rw [ediv_abs_sub_one (by omega : (0 : ℤ) < n + 1), hFjm]
          have hne' : F (j.val : ℤ) - F (b.val : ℤ) ≠ n + 1 := by
            intro h; apply hne; rw [h, Int.emod_self]
          by_cases hlt : F (b.val : ℤ) < F (j.val : ℤ) - (n + 1 : ℤ)
          · rw [if_neg (by omega), if_pos hlt]
          · rw [if_pos (by omega), if_neg hlt]
        · simp [hbj]
      · rw [if_neg hib]
        rw [Finset.sum_eq_single b]
        · by_cases hib_lt : i < b
          · rw [if_pos hib_lt, if_pos hib_lt, if_pos hib_lt, hval_b, hval_ne i hib]
            have hsub : F (b.val : ℤ) + (n + 1 : ℤ) - F (i.val : ℤ) =
                (F (b.val : ℤ) - F (i.val : ℤ)) + 1 * (n + 1 : ℤ) := by ring
            rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
            rw [ediv_abs_add_one (by omega : (0 : ℤ) < n + 1)]
            by_cases hlt : F (b.val : ℤ) < F (i.val : ℤ)
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg hlt]
          · simp [hib_lt]
        · intro j _ hjb
          rw [hval_ne i hib, hval_ne j hjb]; ring
        · intro hb; exact absurd (Finset.mem_univ b) hb
    calc
      _ = ∑ i : Fin (n + 1),
            if i = b then
              ∑ j : Fin (n + 1), if b < j then (if F (b.val : ℤ) < F ((j.val : ℤ) - (n + 1 : ℤ)) then (-1 : ℤ) else 1) else 0
            else if i < b then
              if F (b.val : ℤ) < F (i.val : ℤ) then (-1 : ℤ) else 1
            else 0 := Finset.sum_congr rfl (fun i _ => hsplit i)
      _ = (∑ j : Fin (n + 1), if b < j then (if F (b.val : ℤ) < F ((j.val : ℤ) - (n + 1 : ℤ)) then (-1 : ℤ) else 1) else 0) +
          (∑ i : Fin (n + 1), if i < b then (if F (b.val : ℤ) < F (i.val : ℤ) then (-1 : ℤ) else 1) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        simp only [↓reduceIte]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl; intro i hi
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        rw [if_neg hib]
      _ = _ := by
        rw [add_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        by_cases h1 : j < b
        · simp [h1, not_lt_of_gt h1]
        · simp [h1]
  rw [hdiff]
  have hbij : (∑ j : Fin (n + 1),
        if j < b then (if F (b.val : ℤ) < F (j.val : ℤ) then (-1 : ℤ) else 1)
        else if b < j then (if F (b.val : ℤ) < F ((j.val : ℤ) - (n + 1 : ℤ)) then (-1 : ℤ) else 1)
        else 0) =
      ∑ y ∈ Finset.Ioo ((b.val : ℤ) - (n + 1 : ℤ)) (b.val : ℤ),
        if F (b.val : ℤ) < F y then (-1 : ℤ) else 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    apply Finset.sum_bij (fun j _ => if j < b then (j.val : ℤ) else (j.val : ℤ) - (n + 1 : ℤ))
    · intro j hj
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      simp only [Finset.mem_Ioo]
      split_ifs with h1
      · constructor <;> omega
      · have : b < j := lt_of_le_of_ne (not_lt.mp h1) hjb.symm
        constructor <;> omega
    · intro j1 hj1 j2 hj2 h
      have h1 : j1 ≠ b := (Finset.mem_erase.mp hj1).1
      have h2 : j2 ≠ b := (Finset.mem_erase.mp hj2).1
      split_ifs at h with hb1 hb2 hb2
      · ext; omega
      · exfalso; have : b < j2 := lt_of_le_of_ne (not_lt.mp hb2) h2.symm; omega
      · exfalso; have : b < j1 := lt_of_le_of_ne (not_lt.mp hb1) h1.symm; omega
      · ext; omega
    · intro y hy
      simp only [Finset.mem_Ioo] at hy
      by_cases hge : 0 ≤ y
      · refine ⟨⟨y.toNat, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
        have hjb : (⟨y.toNat, by omega⟩ : Fin (n + 1)) < b := by rw [Fin.lt_def]; simp; omega
        rw [if_pos hjb]; simp; omega
      · refine ⟨⟨(y + (n + 1 : ℤ)).toNat, by omega⟩,
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, ?_⟩
        have hjb : ¬ ((⟨(y + (n + 1 : ℤ)).toNat, by omega⟩ : Fin (n + 1)) < b) := by rw [Fin.lt_def]; simp; omega
        rw [if_neg hjb]; simp; omega
    · intro j hj
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      by_cases h1 : j < b
      · rw [if_pos h1, if_pos h1]
      · have h2 : b < j := lt_of_le_of_ne (not_lt.mp h1) hjb.symm
        rw [if_neg h1, if_pos h2, if_neg h1]
  rw [hbij]
  have hsum_filter : (∑ y ∈ Finset.Ioo ((b.val : ℤ) - (n + 1 : ℤ)) (b.val : ℤ),
        if F (b.val : ℤ) < F y then (-1 : ℤ) else 1) =
      ((Finset.Ioo ((b.val : ℤ) - (n + 1 : ℤ)) (b.val : ℤ)).card : ℤ) -
      2 * ((setB n F (b.val : ℤ)).card : ℤ) := by
    simp only [setB, Finset.card_filter, Nat.cast_sum]
    have hc : ((Finset.Ioo ((b.val : ℤ) - (n + 1 : ℤ)) (b.val : ℤ)).card : ℤ) =
        ∑ _y ∈ Finset.Ioo ((b.val : ℤ) - (n + 1 : ℤ)) (b.val : ℤ), (1 : ℤ) := by simp
    rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    split_ifs <;> ring
  rw [hsum_filter, Int.card_Ioo]
  omega

/-- At a minimizing lift `F`, the displacement range `max d_F - min d_F ≤ n + 1`. -/
lemma minimizer_disp_range_le {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F : ℤ → ℤ}
    (hF : IsLift π F)
    (hmin : ∀ G : ℤ → ℤ, IsLift π G → inv n F ≤ inv n G) :
    ∀ a b : Fin (n + 1), (F (a.val : ℤ) - (a.val : ℤ)) - (F (b.val : ℤ) - (b.val : ℤ)) ≤ n + 1 := by
  have hAB_le : ∀ (a : Fin (n + 1)) (b' : ℤ),
      (setA n F (a.val : ℤ)).card + (setB n F b').card ≤ n := by
    intro a b'
    have hdown := inv_shiftDown_eq hF a
    have hmin_a : inv n F ≤ inv n (shiftDown n F a) := hmin _ (isLift_shiftDown hF a)
    set b : Fin (n + 1) := ⟨(b' % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg b' (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos b' (by omega : (0 : ℤ) < n + 1); omega⟩
    have hb_eq : (setB n F b').card = (setB n F (b.val : ℤ)).card := by
      have hq : b' = (b.val : ℤ) + (b' / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
        have h1 := Int.emod_add_mul_ediv b' (n + 1 : ℤ)
        have h2 : (b.val : ℤ) = b' % (n + 1 : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg b' (by omega : (n + 1 : ℤ) ≠ 0))
        linarith
      rw [hq]
      generalize b' / (n + 1 : ℤ) = k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ihk =>
        have h1 : (b.val : ℤ) + (↑k + 1) * ((n : ℤ) + 1) =
            ((b.val : ℤ) + ↑k * ((n : ℤ) + 1)) + ((n : ℤ) + 1) := by ring
        rw [h1, card_setB_add_N hF, ihk]
      | pred k ihk =>
        have h1 : (b.val : ℤ) + (-(↑k) - 1) * ((n : ℤ) + 1) + ((n : ℤ) + 1) =
            (b.val : ℤ) + (-(↑k)) * ((n : ℤ) + 1) := by ring
        have h2 := card_setB_add_N hF ((b.val : ℤ) + (-(↑k) - 1) * ((n : ℤ) + 1))
        rw [h1, ihk] at h2; exact h2.symm
    have hup := inv_shiftUp_eq hF b
    have hmin_b : inv n F ≤ inv n (shiftUp n F b) := hmin _ (isLift_shiftUp hF b)
    omega
  -- Suppose for contradiction ∃ a b with d(a) - d(b) > n + 1
  by_contra hcontra
  push Not at hcontra
  obtain ⟨a0, b0, hab0⟩ := hcontra
  -- Consider positive gaps g = b' - a ∈ {1, ..., n} with d(a) - d(b') > n + 1
  have hex_gap : ∃ g : ℕ, 1 ≤ g ∧ g ≤ n ∧
      ∃ (a : Fin (n + 1)), (F (a.val : ℤ) - (a.val : ℤ)) - (F ((a.val : ℤ) + (g : ℤ)) - ((a.val : ℤ) + (g : ℤ))) > n + 1 := by
    by_cases hlt : a0 < b0
    · refine ⟨b0.val - a0.val, by omega, by omega, a0, ?_⟩
      have : (a0.val : ℤ) + ((b0.val - a0.val : ℕ) : ℤ) = (b0.val : ℤ) := by omega
      rw [this]; exact hab0
    · have hgt : b0 < a0 := by
        rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | h
        · subst heq; omega
        · exact h
      refine ⟨b0.val + (n + 1) - a0.val, by omega, by omega, a0, ?_⟩
      have : (a0.val : ℤ) + ((b0.val + (n + 1) - a0.val : ℕ) : ℤ) = (b0.val : ℤ) + (n + 1 : ℤ) := by omega
      rw [this, hF.1]; omega
  classical
  set g := Nat.find hex_gap
  have hg_spec := Nat.find_spec hex_gap
  rcases hg_spec with ⟨hg1, hgn, a, hda_db⟩
  set b' : ℤ := (a.val : ℤ) + (g : ℤ)
  have hmin_g : ∀ (a1 : Fin (n + 1)) (g1 : ℕ), 1 ≤ g1 → g1 < g →
      (F (a1.val : ℤ) - (a1.val : ℤ)) - (F ((a1.val : ℤ) + (g1 : ℤ)) - ((a1.val : ℤ) + (g1 : ℤ))) ≤ n + 1 := by
    intro a1 g1 hg1_pos hg1_lt
    by_contra h
    push Not at h
    exact Nat.find_min hex_gap hg1_lt ⟨hg1_pos, by omega, a1, h⟩
  have hmin_disp : ∀ x y : ℤ, x < y → y - x < (g : ℤ) →
      (F x - x) - (F y - y) ≤ n + 1 := by
    intro x y hxy hlt_g
    set a1 : Fin (n + 1) := ⟨(x % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩
    set qx : ℤ := x / (n + 1 : ℤ)
    have hx_eq : x = (a1.val : ℤ) + qx * (n + 1 : ℤ) := by
      have h1 := Int.emod_add_mul_ediv x (n + 1 : ℤ)
      have h2 : (a1.val : ℤ) = x % (n + 1 : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0))
      linarith
    set g1 : ℕ := (y - x).toNat
    have hg1_cast : (g1 : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
    have hy_eq : y = ((a1.val : ℤ) + (g1 : ℤ)) + qx * (n + 1 : ℤ) := by linarith
    have h1 := hmin_g a1 g1 (by omega) (by omega)
    rw [hx_eq, hy_eq, lift_add_mul hF, lift_add_mul hF]
    linarith
  have hFb_lt_Fa : F b' < F (a.val : ℤ) := by omega
  -- Count |setA n F a| + |setB n F b'|
  -- Map x ∈ Ioo a (a+N) to contribution in A(a) and B(b')
  have hB_shift : (setB n F b').card =
      ((Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ))).filter
        (fun x => if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x)).card := by
    apply Finset.card_bij (fun y _ => if (a.val : ℤ) < y then y else if y = (a.val : ℤ) then b' else y + (n + 1 : ℤ))
    · intro y hy
      simp only [setB, Finset.mem_filter, Finset.mem_Ioo] at hy ⊢
      by_cases h1 : (a.val : ℤ) < y
      · simp only [if_pos h1, hy.1.2, ↓reduceIte]
        exact ⟨⟨h1, by omega⟩, hy.2⟩
      · by_cases h2 : y = (a.val : ℤ)
        · simp only [if_neg h1, if_pos h2, lt_irrefl, ↓reduceIte]
          exact ⟨⟨by omega, by omega⟩, trivial⟩
        · have hlt : y < (a.val : ℤ) := lt_of_le_of_ne (not_lt.mp h1) h2
          simp only [if_neg h1, if_neg h2]
          have hn1 : ¬ (y + (n + 1 : ℤ) < b') := by omega
          have hn2 : ¬ (y + (n + 1 : ℤ) = b') := by omega
          simp only [if_neg hn1, if_neg hn2, hF.1]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro y1 hy1 y2 hy2 h
      simp only [setB, Finset.mem_filter, Finset.mem_Ioo] at hy1 hy2
      split_ifs at h with h1 h2 h3 h4 h5 h6 <;> omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hx
      by_cases hxb : x < b'
      · rw [if_pos hxb] at hx
        refine ⟨x, ?_, ?_⟩
        · simp only [setB, Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by omega, hxb⟩, hx.2⟩
        · rw [if_pos hx.1.1]
      · by_cases hxbe : x = b'
        · subst hxbe
          refine ⟨(a.val : ℤ), ?_, ?_⟩
          · simp only [setB, Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by omega, by omega⟩, hFb_lt_Fa⟩
          · rw [if_neg (lt_irrefl _), if_pos rfl]
        · rw [if_neg hxb, if_neg hxbe] at hx
          refine ⟨x - (n + 1 : ℤ), ?_, ?_⟩
          · simp only [setB, Finset.mem_filter, Finset.mem_Ioo]
            have h1 := hF.1 (x - (n + 1 : ℤ)); rw [sub_add_cancel] at h1
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · rw [if_neg (by omega), if_neg (by omega)]; ring
  -- Now compare the two cases: F b' + N ≤ F a vs F a < F b' + N
  have hle_n := hAB_le a b'
  rw [hB_shift] at hle_n
  set I := Finset.Ioo (a.val : ℤ) ((a.val : ℤ) + (n + 1 : ℤ))
  have hI_card : I.card = n := by simp [I, Int.card_Ioo]
  by_cases hcase : F b' + (n + 1 : ℤ) ≤ F (a.val : ℤ)
  · -- Every x ∈ I is in A(a) or in the shifted B(b'), and b' is in BOTH!
    have hsum_ge : n + 1 ≤ (setA n F (a.val : ℤ)).card +
        (I.filter (fun x => if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x)).card := by
      have h1 : (setA n F (a.val : ℤ)).card +
          (I.filter (fun x => if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x)).card =
          ∑ x ∈ I, ((if F x < F (a.val : ℤ) then 1 else 0) +
            (if (if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x) then 1 else 0)) := by
        simp only [setA, Finset.card_filter, I, Finset.sum_add_distrib]
      rw [h1]
      have hb_mem : b' ∈ I := by simp [I, Finset.mem_Ioo]; omega
      have hge1 : ∀ x ∈ I, (if x = b' then 2 else 1) ≤
          (if F x < F (a.val : ℤ) then 1 else 0) +
          (if (if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x) then 1 else 0) := by
        intro x hx
        simp only [I, Finset.mem_Ioo] at hx
        have hne_a : F x ≠ F (a.val : ℤ) := fun h => by have := lift_injective hF h; omega
        have hne_bN : F x ≠ F b' + (n + 1 : ℤ) := by
          intro h; have h1 := hF.1 b'; have h2 := lift_injective hF (h.trans h1.symm); omega
        by_cases hxb : x = b'
        · subst hxb; simp [hFb_lt_Fa]
        · rw [if_neg hxb]
          by_cases hlt : x < b'
          · simp only [if_pos hlt]; split_ifs <;> omega
          · simp only [if_neg hlt, if_neg hxb]; split_ifs <;> omega
      have hsum_lb := Finset.sum_le_sum hge1
      have hconst : (∑ x ∈ I, if x = b' then (2 : ℕ) else 1) = I.card + 1 := by
        rw [← Finset.add_sum_erase _ _ hb_mem]
        simp only [↓reduceIte]
        have : (∑ x ∈ I.erase b', if x = b' then (2 : ℕ) else 1) = (I.erase b').card := by
          trans (∑ _x ∈ I.erase b', (1 : ℕ))
          · apply Finset.sum_congr rfl; intro x hx; rw [if_neg (Finset.mem_erase.mp hx).1]
          · simp
        rw [this, Finset.card_erase_of_mem hb_mem]
        have : 1 ≤ I.card := Finset.one_le_card.mpr ⟨b', hb_mem⟩
        omega
      omega
    omega
  · -- Case 2: F a < F b' + N
    push Not at hcase
    set S1 := (Finset.Ioo (a.val : ℤ) b').filter (fun x => F b' < F x ∧ F x < F (a.val : ℤ))
    set S2 := (Finset.Ioo b' ((a.val : ℤ) + (n + 1 : ℤ))).filter (fun x => F (a.val : ℤ) < F x ∧ F x < F b' + (n + 1 : ℤ))
    -- Exact identity: |A| + |B'| = n + 1 + |S1| - |S2|
    have hcount : ((setA n F (a.val : ℤ)).card : ℤ) +
        ((I.filter (fun x => if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x)).card : ℤ) =
        (n : ℤ) + 1 + (S1.card : ℤ) - (S2.card : ℤ) := by
      have h1 : ((setA n F (a.val : ℤ)).card : ℤ) +
          ((I.filter (fun x => if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x)).card : ℤ) =
          ∑ x ∈ I, ((if F x < F (a.val : ℤ) then (1 : ℤ) else 0) +
            (if (if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x) then (1 : ℤ) else 0)) := by
        simp only [setA, Finset.card_filter, Nat.cast_sum, I, Finset.sum_add_distrib]
        congr 1 <;> (apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl)
      rw [h1]
      have h2 : ∑ x ∈ I, ((if F x < F (a.val : ℤ) then (1 : ℤ) else 0) +
            (if (if x < b' then F b' < F x else if x = b' then True else F b' + (n + 1 : ℤ) < F x) then (1 : ℤ) else 0)) =
          ∑ x ∈ I, ((if x = b' then (2 : ℤ) else 1) +
            (if x < b' ∧ F b' < F x ∧ F x < F (a.val : ℤ) then (1 : ℤ) else 0) -
            (if b' < x ∧ F (a.val : ℤ) < F x ∧ F x < F b' + (n + 1 : ℤ) then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl; intro x hx
        simp only [I, Finset.mem_Ioo] at hx
        have hne_a : F x ≠ F (a.val : ℤ) := fun h => by have := lift_injective hF h; omega
        -- handle x = b' vs x ≠ b' directly
        by_cases hxb : x = b'
        · subst hxb; simp [hFb_lt_Fa]
        · have hFx_ne_b : F x ≠ F b' := fun h => hxb (lift_injective hF h)
          have hFx_ne_bN : F x ≠ F b' + (n + 1 : ℤ) := by
            intro h
            have h1 := hF.1 b'
            have h2 := lift_injective hF (h.trans h1.symm)
            omega
          by_cases hlt : x < b'
          · simp only [if_neg hxb, if_pos hlt]
            split_ifs <;> omega
          · have hgt : b' < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxb)
            simp only [if_neg hxb, if_neg hlt]
            split_ifs <;> omega
      rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hb_mem : b' ∈ I := by simp [I, Finset.mem_Ioo]; omega
      have hterm1 : (∑ x ∈ I, if x = b' then (2 : ℤ) else 1) = (n : ℤ) + 1 := by
        rw [← Finset.add_sum_erase _ _ hb_mem]
        simp only [↓reduceIte]
        have : (∑ x ∈ I.erase b', if x = b' then (2 : ℤ) else 1) = ((I.erase b').card : ℤ) := by
          trans (∑ _x ∈ I.erase b', (1 : ℤ))
          · apply Finset.sum_congr rfl; intro x hx; rw [if_neg (Finset.mem_erase.mp hx).1]
          · simp
        rw [this, Finset.card_erase_of_mem hb_mem, hI_card]
        have : 1 ≤ n := by omega
        omega
      have hterm2 : (∑ x ∈ I, if x < b' ∧ F b' < F x ∧ F x < F (a.val : ℤ) then (1 : ℤ) else 0) = (S1.card : ℤ) := by
        simp only [S1, Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_subset (show Finset.Ioo (a.val : ℤ) b' ⊆ I by
            intro x hx; simp only [I, Finset.mem_Ioo] at hx ⊢; omega)]
        · apply Finset.sum_congr rfl; intro x hx
          simp only [Finset.mem_Ioo] at hx
          simp only [hx.2, true_and]; split_ifs <;> simp
        · intro x hx hnot
          simp only [I, Finset.mem_Ioo] at hx hnot
          rw [if_neg (by intro h; exact hnot ⟨hx.1, h.1⟩)]
      have hterm3 : (∑ x ∈ I, if b' < x ∧ F (a.val : ℤ) < F x ∧ F x < F b' + (n + 1 : ℤ) then (1 : ℤ) else 0) = (S2.card : ℤ) := by
        simp only [S2, Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_subset (show Finset.Ioo b' ((a.val : ℤ) + (n + 1 : ℤ)) ⊆ I by
            intro x hx; simp only [I, Finset.mem_Ioo] at hx ⊢; omega)]
        · apply Finset.sum_congr rfl; intro x hx
          simp only [Finset.mem_Ioo] at hx
          simp only [hx.1, true_and]; split_ifs <;> simp
        · intro x hx hnot
          simp only [I, Finset.mem_Ioo] at hx hnot
          rw [if_neg (by intro h; exact hnot ⟨h.1, hx.2⟩)]
      rw [hterm1, hterm2, hterm3]
    -- Now prove S2.card < S1.card by injecting ((Ioo a b' \ S1) ∪ S2) into R = Ioo (F a) (F b' + N)
    set R := Finset.Ioo (F (a.val : ℤ)) (F b' + (n + 1 : ℤ))
    set D := (Finset.Ioo (a.val : ℤ) b' \ S1) ∪ S2
    have hD_card : D.card = (g - 1) - S1.card + S2.card := by
      have hdisj : Disjoint (Finset.Ioo (a.val : ℤ) b' \ S1) S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_sdiff, Finset.mem_Ioo, S2, Finset.mem_filter] at hx1 hx2
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp only [Int.card_Ioo, b']
      have : ((a.val : ℤ) + (g : ℤ) - (a.val : ℤ) - 1).toNat = g - 1 := by omega
      rw [this]
    have hD_le_R : D.card ≤ R.card := by
      apply Finset.card_le_card_of_injOn (fun x => if F (a.val : ℤ) < F x then F x else F x + (n + 1 : ℤ))
      · intro x hx
        have hx' : (x ∈ Finset.Ioo (a.val : ℤ) b' ∧ x ∉ S1) ∨ x ∈ S2 := by
          simpa only [Finset.mem_coe, D, Finset.mem_union, Finset.mem_sdiff] using hx
        simp only [Finset.mem_coe, R, Finset.mem_Ioo]
        rcases hx' with ⟨hxI, hnotS1⟩ | hxS2
        · simp only [Finset.mem_Ioo] at hxI
          rcases hxI with ⟨hax, hxb⟩
          have h1 := hmin_disp (a.val : ℤ) x hax (by omega)
          have h2 := hmin_disp x b' hxb (by omega)
          have hne_a : F x ≠ F (a.val : ℤ) := fun h => by have := lift_injective hF h; omega
          have hne_b : F x ≠ F b' := fun h => by have := lift_injective hF h; omega
          split_ifs with hgt
          · exact ⟨hgt, by omega⟩
          · have hlt : F x < F b' := by
              by_contra hge
              exact hnotS1 (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hax, hxb⟩, by omega, by omega⟩)
            exact ⟨by omega, by omega⟩
        · simp only [S2, Finset.mem_filter, Finset.mem_Ioo] at hxS2
          rw [if_pos hxS2.2.1]; exact hxS2.2
      · intro x1 hx1 x2 hx2 heq
        -- Both x1, x2 ∈ I, so they are distinct mod N if x1 ≠ x2; hence F x1 ≢ F x2 (mod N)
        have hmemI : ∀ x ∈ D, x ∈ I := by
          intro x hx
          simp only [D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioo, S2, Finset.mem_filter, I] at hx ⊢
          rcases hx with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> omega
        have hx1I := hmemI x1 hx1
        have hx2I := hmemI x2 hx2
        simp only [I, Finset.mem_Ioo] at hx1I hx2I
        have hmod : F x1 % (n + 1 : ℤ) = F x2 % (n + 1 : ℤ) := by
          have h0 : (if F (a.val : ℤ) < F x1 then F x1 else F x1 + (n + 1 : ℤ)) % (n + 1 : ℤ) =
              (if F (a.val : ℤ) < F x2 then F x2 else F x2 + (n + 1 : ℤ)) % (n + 1 : ℤ) :=
            congrArg (fun z : ℤ => z % (n + 1 : ℤ)) heq
          split_ifs at h0 <;> simpa [Int.add_emod_right] using h0
        rw [lift_mod_eq hF x1, lift_mod_eq hF x2] at hmod
        have hπ : π ⟨(x1 % (n + 1 : ℤ)).toNat, by
            have := Int.emod_nonneg x1 (by omega : (n + 1 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos x1 (by omega : (0 : ℤ) < n + 1); omega⟩ =
          π ⟨(x2 % (n + 1 : ℤ)).toNat, by
            have := Int.emod_nonneg x2 (by omega : (n + 1 : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos x2 (by omega : (0 : ℤ) < n + 1); omega⟩ := by
          ext; omega
        have hfin := π.injective hπ
        have hval : (x1 % (n + 1 : ℤ)).toNat = (x2 % (n + 1 : ℤ)).toNat := congrArg Fin.val hfin
        have hx1m := Int.emod_nonneg x1 (by omega : (n + 1 : ℤ) ≠ 0)
        have hx2m := Int.emod_nonneg x2 (by omega : (n + 1 : ℤ) ≠ 0)
        have hxm : x1 % (n + 1 : ℤ) = x2 % (n + 1 : ℤ) := by omega
        have hdiv : (n + 1 : ℤ) ∣ (x1 - x2) := Int.dvd_iff_emod_eq_zero.mpr
          (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hxm)
        obtain ⟨k, hk⟩ := hdiv
        have hk0 : k = 0 := by nlinarith
        subst hk0; linarith
    have hR_card : (R.card : ℤ) ≤ (g : ℤ) - 2 := by
      simp only [R, Int.card_Ioo]
      omega
    have hS1_le : S1.card ≤ g - 1 := by
      calc S1.card ≤ (Finset.Ioo (a.val : ℤ) b').card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = g - 1 := by simp [Int.card_Ioo, b']
    omega

/-! ### Section 4: Flux Invariance, Concavity, and Whole-Cut Optimality -/

/-- Clockwise flux `C(a) = #{x ∈ ℤ | x ≤ a < g x}` for a lift `g` with `0 ≤ g x - x < N`. -/
noncomputable def flux (n : ℕ) (g : ℤ → ℤ) (a : ℤ) : ℕ :=
  ((Finset.Ioc (a - (n + 1 : ℤ)) a).filter (fun x => a < g x)).card

lemma flux_const {n : ℕ} {_π : Equiv.Perm (Fin (n + 1))} {g : ℤ → ℤ}
    (_hg_per : ∀ x : ℤ, g (x + (n + 1 : ℤ)) = g x + (n + 1 : ℤ))
    (hg_bij : Function.Bijective g)
    (hg_bound : ∀ x : ℤ, x ≤ g x ∧ g x < x + (n + 1 : ℤ))
    (a : ℤ) : flux n g a = flux n g (a - 1) := by
  -- Express flux n g a as #{x ∈ Ioc (a-N-1) (a-1) | a < g x} + 1_{a < g a}
  -- and flux n g (a-1) as #{x ∈ Ioc (a-N-1) (a-1) | a < g x} + #{x ∈ Ioc (a-N-1) (a-1) | g x = a}
  set J := Finset.Ioc (a - (n + 1 : ℤ) - 1) (a - 1)
  have h1 : flux n g a = (J.filter (fun x => a < g x)).card + (if a < g a then 1 else 0) := by
    have hIoc : Finset.Ioc (a - (n + 1 : ℤ)) a = insert a (Finset.Ioc (a - (n + 1 : ℤ)) (a - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have ha_not : a ∉ Finset.Ioc (a - (n + 1 : ℤ)) (a - 1) := by simp
    simp only [flux, hIoc, Finset.filter_insert]
    have hlow : J.filter (fun x => a < g x) = (Finset.Ioc (a - (n + 1 : ℤ)) (a - 1)).filter (fun x => a < g x) := by
      ext x; simp only [J, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨hlo, hhi⟩, hgx⟩
        refine ⟨⟨?_, hhi⟩, hgx⟩
        have := (hg_bound x).2; omega
      · intro ⟨⟨hlo, hhi⟩, hgx⟩; exact ⟨⟨by omega, hhi⟩, hgx⟩
    rw [hlow]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by intro hm; exact ha_not (Finset.mem_filter.mp hm).1)]
    · omega
  have h2 : flux n g (a - 1) = (J.filter (fun x => a < g x)).card + (J.filter (fun x => g x = a)).card := by
    have hdisj : Disjoint (J.filter (fun x => a < g x)) (J.filter (fun x => g x = a)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    simp only [flux]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter, J, Finset.mem_Ioc]
    constructor
    · intro ⟨hI, hgt⟩
      by_cases heq : g x = a
      · exact Or.inr ⟨⟨by omega, by omega⟩, heq⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨hI, hgt⟩ | ⟨hI, heq⟩) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [h1, h2]
  congr 1
  obtain ⟨y, hy⟩ := hg_bij.2 a
  have hy_bound := hg_bound y
  have hy_le : y ≤ a := by omega
  by_cases hya : y = a
  · subst hya
    rw [if_neg (by omega)]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hgx
    have := hg_bij.1 (hgx.trans hy.symm)
    simp only [J, Finset.mem_Ioc] at hx; omega
  · have hlt : y < a := lt_of_le_of_ne hy_le hya
    have hga : a < g a := by
      have hne : g a ≠ a := fun h => hya (hg_bij.1 (hy.trans h.symm))
      have := (hg_bound a).1; omega
    rw [if_pos hga]
    have hsing : J.filter (fun x => g x = a) = {y} := by
      ext x; simp only [J, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · intro ⟨_, hgx⟩; exact hg_bij.1 (hgx.trans hy.symm)
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, hy⟩
    rw [hsing, Finset.card_singleton]

lemma flux_eq_const {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {g : ℤ → ℤ}
    (hg_per : ∀ x : ℤ, g (x + (n + 1 : ℤ)) = g x + (n + 1 : ℤ))
    (hg_bij : Function.Bijective g)
    (hg_bound : ∀ x : ℤ, x ≤ g x ∧ g x < x + (n + 1 : ℤ))
    (a : ℤ) : flux n g a = flux n g 0 := by
  induction a using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have h := flux_const (_π := π) hg_per hg_bij hg_bound ((k : ℤ) + 1)
    simp only [add_sub_cancel_right] at h
    exact h.trans ih
  | pred k ih =>
    have h := flux_const (_π := π) hg_per hg_bij hg_bound (-(k : ℤ))
    exact h.symm.trans ih

lemma sum_disp_eq_mul_flux {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {g : ℤ → ℤ}
    (hg_per : ∀ x : ℤ, g (x + (n + 1 : ℤ)) = g x + (n + 1 : ℤ))
    (hg_bij : Function.Bijective g)
    (hg_bound : ∀ x : ℤ, x ≤ g x ∧ g x < x + (n + 1 : ℤ)) :
    (∑ i : Fin (n + 1), (g (i.val : ℤ) - (i.val : ℤ))) = (n + 1 : ℤ) * (flux n g 0 : ℤ) := by
  have hsum_flux : (∑ a : Fin (n + 1), (flux n g (a.val : ℤ) : ℤ)) = (n + 1 : ℤ) * (flux n g 0 : ℤ) := by
    have : ∀ a : Fin (n + 1), (flux n g (a.val : ℤ) : ℤ) = (flux n g 0 : ℤ) := fun a => by
      exact_mod_cast flux_eq_const (π := π) hg_per hg_bij hg_bound (a.val : ℤ)
    simp [this]
  rw [← hsum_flux]
  -- Double count pairs (a, x) with a ∈ Fin (n+1), x ∈ Ioc (a-N) a, a < g x
  -- Map (a, x) to (x mod N, a + (if x < 0 then N else 0)) which lies in [i, g i - 1]!
  have h1 : ∀ a : Fin (n + 1), (flux n g (a.val : ℤ) : ℤ) =
      ∑ i : Fin (n + 1),
        if (i.val : ℤ) ≤ (a.val : ℤ) ∧ (a.val : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else if (a.val : ℤ) < (i.val : ℤ) ∧ (a.val : ℤ) + (n + 1 : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else 0 := by
    intro a
    simp only [flux, Finset.card_filter, Nat.cast_sum]
    symm
    apply Finset.sum_bij (fun i _ => if (i.val : ℤ) ≤ (a.val : ℤ) then (i.val : ℤ) else (i.val : ℤ) - (n + 1 : ℤ))
    · intro i _
      simp only [Finset.mem_Ioc]
      split_ifs with h <;> omega
    · intro i1 _ i2 _ h
      split_ifs at h with h1 h2 h2 <;> (ext; omega)
    · intro x hx
      simp only [Finset.mem_Ioc] at hx
      by_cases h0 : 0 ≤ x
      · refine ⟨⟨x.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [if_pos (by simp; omega)]; simp; omega
      · refine ⟨⟨(x + (n + 1 : ℤ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [if_neg (by simp; omega)]; simp; omega
    · intro i _
      by_cases hle : (i.val : ℤ) ≤ (a.val : ℤ)
      · rw [if_pos hle]
        split_ifs <;> omega
      · rw [if_neg hle]
        have hgm : g ((i.val : ℤ) - (n + 1 : ℤ)) = g (i.val : ℤ) - (n + 1 : ℤ) := by
          have := hg_per ((i.val : ℤ) - (n + 1 : ℤ)); rw [sub_add_cancel] at this; omega
        rw [hgm]
        split_ifs <;> omega
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  have hgi := hg_bound (i.val : ℤ)
  -- Count a ∈ Fin (n+1) satisfying the condition: bijection with Ico (i.val : ℤ) (g i.val)
  have hbij : (∑ a : Fin (n + 1),
        if (i.val : ℤ) ≤ (a.val : ℤ) ∧ (a.val : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else if (a.val : ℤ) < (i.val : ℤ) ∧ (a.val : ℤ) + (n + 1 : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else 0) = ((Finset.Ico (i.val : ℤ) (g (i.val : ℤ))).card : ℤ) := by
    have hcard : ((Finset.Ico (i.val : ℤ) (g (i.val : ℤ))).card : ℤ) =
        ∑ y ∈ Finset.Ico (i.val : ℤ) (g (i.val : ℤ)), (1 : ℤ) := by simp
    rw [hcard]
    have hfilt : (∑ a : Fin (n + 1),
        if (i.val : ℤ) ≤ (a.val : ℤ) ∧ (a.val : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else if (a.val : ℤ) < (i.val : ℤ) ∧ (a.val : ℤ) + (n + 1 : ℤ) < g (i.val : ℤ) then (1 : ℤ)
        else 0) =
      ∑ a ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun a =>
        ((i.val : ℤ) ≤ (a.val : ℤ) ∧ (a.val : ℤ) < g (i.val : ℤ)) ∨
        ((a.val : ℤ) < (i.val : ℤ) ∧ (a.val : ℤ) + (n + 1 : ℤ) < g (i.val : ℤ))), (1 : ℤ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      split_ifs <;> tauto
    rw [hfilt]
    apply Finset.sum_bij (fun a _ => if (i.val : ℤ) ≤ (a.val : ℤ) then (a.val : ℤ) else (a.val : ℤ) + (n + 1 : ℤ))
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_Ico]
      split_ifs with h
      · rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨h, h2⟩
        · omega
      · rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact ⟨by omega, h2⟩
    · intro a1 _ a2 _ h
      split_ifs at h with h1 h2 h2 <;> (ext; omega)
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      by_cases hlt : y < (n + 1 : ℤ)
      · refine ⟨⟨y.toNat, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl ⟨by simp; omega, by simp; omega⟩
        · rw [if_pos (by simp; omega)]; simp; omega
      · have hyn : ((y - (n + 1 : ℤ)).toNat : ℤ) = y - (n + 1 : ℤ) := Int.toNat_of_nonneg (by omega)
        refine ⟨⟨(y - (n + 1 : ℤ)).toNat, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hyn]
          exact Or.inr ⟨by omega, by omega⟩
        · simp only [hyn]; rw [if_neg (by omega)]; ring
    · intro _ _; rfl
  rw [hbij, Int.card_Ico]
  omega

/-- Exact crossing-change identity when shifting a subset `H ⊆ T = {i | d_0(i) = L}` up by `+N`. -/
lemma inv_switch_subset {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {F0 : ℤ → ℤ}
    (hF0 : IsLift π F0) (L : ℤ)
    (hbound : ∀ i : Fin (n + 1), L ≤ F0 (i.val : ℤ) - (i.val : ℤ) ∧
      F0 (i.val : ℤ) - (i.val : ℤ) < L + (n + 1 : ℤ))
    (H : Finset (Fin (n + 1)))
    (hH : ∀ i ∈ H, F0 (i.val : ℤ) - (i.val : ℤ) = L) :
    let F : ℤ → ℤ := fun x =>
      if ∃ i ∈ H, x % (n + 1 : ℤ) = (i.val : ℤ) then F0 x + (n + 1 : ℤ) else F0 x
    let g : ℤ → ℤ := fun x => F0 x - L
    (inv n F : ℤ) - (inv n F0 : ℤ) =
      (H.card : ℤ) * ((n + 1 : ℤ) - 2 * (flux n g 0 : ℤ) - (H.card : ℤ)) := by
  intro F g
  have hg_per : ∀ x : ℤ, g (x + (n + 1 : ℤ)) = g x + (n + 1 : ℤ) := fun x => by
    simp only [g, hF0.1]; ring
  have hg_bij : Function.Bijective g :=
    ⟨fun x y h => lift_injective hF0 (by simp only [g] at h; linarith),
     fun z => by obtain ⟨x, hx⟩ := lift_surjective hF0 (z + L); exact ⟨x, by simp only [g, hx]; ring⟩⟩
  have hg_bound : ∀ x : ℤ, x ≤ g x ∧ g x < x + (n + 1 : ℤ) := by
    intro x
    set i : Fin (n + 1) := ⟨(x % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩
    have hx : x = (i.val : ℤ) + (x / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
      have h1 := Int.emod_add_mul_ediv x (n + 1 : ℤ)
      have h2 : (i.val : ℤ) = x % (n + 1 : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0))
      linarith
    have hbi := hbound i
    simp only [g]
    rw [hx, lift_add_mul hF0]; omega
  have hF_val : ∀ i : Fin (n + 1), F (i.val : ℤ) = if i ∈ H then F0 (i.val : ℤ) + (n + 1 : ℤ) else F0 (i.val : ℤ) := by
    intro i
    simp only [F]
    have hmod : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod]
    by_cases hi : i ∈ H
    · rw [if_pos ⟨i, hi, rfl⟩, if_pos hi]
    · rw [if_neg (by rintro ⟨k, hk, hki⟩; exact hi (by convert hk; ext; omega)), if_neg hi]
  -- Compute pair-by-pair difference
  have hpair : ∀ i j : Fin (n + 1), i < j →
      (((F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)).natAbs : ℤ) -
      (((F0 (j.val : ℤ) - F0 (i.val : ℤ)) / (n + 1 : ℤ)).natAbs : ℤ) =
      if i ∈ H ∧ j ∈ H then 0
      else if i ∈ H ∧ j ∉ H then
        if (i.val : ℤ) + (n + 1 : ℤ) < g (j.val : ℤ) then (-1 : ℤ) else 1
      else if i ∉ H ∧ j ∈ H then
        if (j.val : ℤ) < g (i.val : ℤ) then (-1 : ℤ) else 1
      else 0 := by
    intro i j hij
    rw [hF_val i, hF_val j]
    have hbi := hbound i
    have hbj := hbound j
    have hne := lift_diff_mod_ne_zero hF0 (ne_of_lt hij)
    have hdiv := Int.emod_add_mul_ediv (F0 (j.val : ℤ) - F0 (i.val : ℤ)) (n + 1 : ℤ)
    have hm0 := Int.emod_nonneg (F0 (j.val : ℤ) - F0 (i.val : ℤ)) (by omega : (n + 1 : ℤ) ≠ 0)
    have hmN := Int.emod_lt_of_pos (F0 (j.val : ℤ) - F0 (i.val : ℤ)) (by omega : (0 : ℤ) < n + 1)
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, not_false_eq_true, and_self, and_false]
      have hFi := hH i hi
      have hsub : F0 (j.val : ℤ) - (F0 (i.val : ℤ) + (n + 1 : ℤ)) =
          (F0 (j.val : ℤ) - F0 (i.val : ℤ)) + (-1) * (n + 1 : ℤ) := by ring
      rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
      rw [show (F0 (j.val : ℤ) - F0 (i.val : ℤ)) / (n + 1 : ℤ) + (-1) =
          (F0 (j.val : ℤ) - F0 (i.val : ℤ)) / (n + 1 : ℤ) - 1 by ring]
      rw [ediv_abs_sub_one (by omega : (0 : ℤ) < n + 1)]
      simp only [g]
      have hne' : F0 (j.val : ℤ) - F0 (i.val : ℤ) ≠ n + 1 := by
        intro h; apply hne; rw [h, Int.emod_self]
      by_cases hlt : (i.val : ℤ) + (n + 1 : ℤ) < F0 (j.val : ℤ) - L
      · rw [if_neg (by omega), if_pos hlt]
      · rw [if_pos (by omega), if_neg hlt]
    · simp only [hi, hj, ↓reduceIte, not_false_eq_true, and_self, false_and]
      have hFj := hH j hj
      have hsub : F0 (j.val : ℤ) + (n + 1 : ℤ) - F0 (i.val : ℤ) =
          (F0 (j.val : ℤ) - F0 (i.val : ℤ)) + 1 * (n + 1 : ℤ) := by ring
      rw [hsub, Int.add_mul_ediv_right _ _ (by omega : (n + 1 : ℤ) ≠ 0)]
      rw [ediv_abs_add_one (by omega : (0 : ℤ) < n + 1)]
      simp only [g]
      by_cases hlt : (j.val : ℤ) < F0 (i.val : ℤ) - L
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg hlt]
    · simp [hi, hj]
  -- Rewrite inv F - inv F0 by summing over a ∈ H and x ∉ H
  have hsum : (inv n F : ℤ) - (inv n F0 : ℤ) =
      ∑ a ∈ H, ∑ x ∈ (Finset.univ : Finset (Fin (n + 1))) \ H,
        if a < x then (if (a.val : ℤ) + (n + 1 : ℤ) < g (x.val : ℤ) then (-1 : ℤ) else 1)
        else (if (a.val : ℤ) < g (x.val : ℤ) then (-1 : ℤ) else 1) := by
    simp only [inv, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hrew : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (((if i < j then ((F (j.val : ℤ) - F (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ) -
           ((if i < j then ((F0 (j.val : ℤ) - F0 (i.val : ℤ)) / (n + 1 : ℤ)).natAbs else 0 : ℕ) : ℤ))) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j ∧ i ∈ H ∧ j ∉ H then
            (if (i.val : ℤ) + (n + 1 : ℤ) < g (j.val : ℤ) then (-1 : ℤ) else 1) else 0) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j ∧ i ∉ H ∧ j ∈ H then
            (if (j.val : ℤ) < g (i.val : ℤ) then (-1 : ℤ) else 1) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i < j
      · rw [if_pos hij, if_pos hij, hpair i j hij]
        by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;> simp [hij, hi, hj]
      · simp [hij]
    rw [hrew]
    -- Swap indices in the second sum
    have hswap : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if i < j ∧ i ∉ H ∧ j ∈ H then
            (if (j.val : ℤ) < g (i.val : ℤ) then (-1 : ℤ) else 1) else 0) =
        ∑ a : Fin (n + 1), ∑ x : Fin (n + 1),
          if x < a ∧ a ∈ H ∧ x ∉ H then
            (if (a.val : ℤ) < g (x.val : ℤ) then (-1 : ℤ) else 1) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro x _
      by_cases h1 : x < a <;> by_cases h2 : a ∈ H <;> by_cases h3 : x ∈ H <;> simp [h1, h2, h3]
    rw [hswap, ← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · apply Finset.sum_congr rfl; intro a ha
      rw [← Finset.sum_add_distrib]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ H))]
      · apply Finset.sum_congr rfl; intro x hx
        have hxn : x ∉ H := (Finset.mem_sdiff.mp hx).2
        have hne : a ≠ x := fun h => hxn (h ▸ ha)
        rcases lt_or_gt_of_ne hne with hax | hxa
        · simp [ha, hxn, hax, not_lt_of_gt hax]
        · simp [ha, hxn, hxa, not_lt_of_gt hxa]
      · intro x _ hx
        have hxin : x ∈ H := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hx; exact hx
        simp [hxin]
    · intro a _ ha
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro x _
      simp [ha]
  rw [hsum]
  -- For each a ∈ H, compute inner sum over x ∈ univ \ H = (N - |H|) - 2 * flux n g a
  have hinner : ∀ a ∈ H,
      (∑ x ∈ (Finset.univ : Finset (Fin (n + 1))) \ H,
        if a < x then (if (a.val : ℤ) + (n + 1 : ℤ) < g (x.val : ℤ) then (-1 : ℤ) else 1)
        else (if (a.val : ℤ) < g (x.val : ℤ) then (-1 : ℤ) else 1)) =
      ((n + 1 : ℤ) - (H.card : ℤ)) - 2 * (flux n g 0 : ℤ) := by
    intro a ha
    have hga : g (a.val : ℤ) = (a.val : ℤ) := by simp only [g]; have := hH a ha; omega
    have hfl : flux n g (a.val : ℤ) = flux n g 0 := flux_eq_const (π := π) hg_per hg_bij hg_bound (a.val : ℤ)
    rw [← hfl]
    -- The negative terms in univ \ H are in bijection with flux n g a (since for x ∈ H, g x = x never triggers!)
    have hneg_card : (((Finset.univ : Finset (Fin (n + 1))) \ H).filter (fun x =>
        if a < x then (a.val : ℤ) + (n + 1 : ℤ) < g (x.val : ℤ) else (a.val : ℤ) < g (x.val : ℤ))).card =
        flux n g (a.val : ℤ) := by
      simp only [flux]
      apply Finset.card_bij (fun x _ => if a < x then (x.val : ℤ) - (n + 1 : ℤ) else (x.val : ℤ))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_Ioc] at hx ⊢
        split_ifs with hax
        · rw [if_pos hax] at hx
          have hgm : g ((x.val : ℤ) - (n + 1 : ℤ)) = g (x.val : ℤ) - (n + 1 : ℤ) := by
            have := hg_per ((x.val : ℤ) - (n + 1 : ℤ)); rw [sub_add_cancel] at this; omega
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rw [if_neg hax] at hx
          exact ⟨⟨by omega, by omega⟩, hx.2⟩
      · intro x1 _ x2 _ h
        split_ifs at h with h1 h2 h2 <;> (ext; omega)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hy
        by_cases h0 : 0 ≤ y
        · set x : Fin (n + 1) := ⟨y.toNat, by omega⟩
          have hx_val : (x.val : ℤ) = y := Int.toNat_of_nonneg h0
          have hxn : x ∉ H := by
            intro hxH
            have hgx : g (x.val : ℤ) = (x.val : ℤ) := by simp only [g]; have := hH x hxH; omega
            rw [hx_val] at hgx; omega
          refine ⟨x, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            refine ⟨hxn, ?_⟩
            have hnot : ¬ (a < x) := by rw [Fin.lt_def]; omega
            rw [if_neg hnot, hx_val]; exact hy.2
          · have hnot : ¬ (a < x) := by rw [Fin.lt_def]; omega
            rw [if_neg hnot, hx_val]
        · set x : Fin (n + 1) := ⟨(y + (n + 1 : ℤ)).toNat, by omega⟩
          have hx_val : (x.val : ℤ) = y + (n + 1 : ℤ) := Int.toNat_of_nonneg (by omega)
          have hax : a < x := by rw [Fin.lt_def]; omega
          have hxn : x ∉ H := by
            intro hxH
            have hgx : g (x.val : ℤ) = (x.val : ℤ) := by simp only [g]; have := hH x hxH; omega
            have hgy := hg_per y
            rw [← hx_val, hgx, hx_val] at hgy; omega
          refine ⟨x, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            refine ⟨hxn, ?_⟩
            rw [if_pos hax, hx_val, hg_per y]; omega
          · rw [if_pos hax, hx_val]; ring
    rw [← hneg_card]
    set S := (Finset.univ : Finset (Fin (n + 1))) \ H
    have hS_card : (S.card : ℤ) = (n + 1 : ℤ) - (H.card : ℤ) := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ H)
      simp only [S, Finset.card_univ, Fintype.card_fin] at this ⊢
      have hHle : H.card ≤ n + 1 := by
        calc H.card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_card (Finset.subset_univ H)
          _ = n + 1 := by simp
      omega
    have hSc : (S.card : ℤ) = ∑ _x ∈ S, (1 : ℤ) := by simp
    rw [← hS_card, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, hSc, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const]
  ring

/-- A whole-cut lift `F_L` with `d(i) ∈ [L, L + n]` achieves the global minimum of `inv`. -/
lemma exists_minimizing_whole_cut {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∃ (L : ℤ) (F : ℤ → ℤ), IsLift π F ∧
      (∀ i : Fin (n + 1), L ≤ F (i.val : ℤ) - (i.val : ℤ) ∧
        F (i.val : ℤ) - (i.val : ℤ) ≤ L + n) ∧
      (∀ G : ℤ → ℤ, IsLift π G → inv n F ≤ inv n G) := by
  -- Start with any minimizing lift F_min (via Nat.find)
  have hex : ∃ k : ℕ, ∃ F : ℤ → ℤ, IsLift π F ∧ inv n F = k := by
    refine ⟨inv n (fun x => (π ⟨(x % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩).val + (x / (n + 1 : ℤ)) * (n + 1 : ℤ)), _, ?_, rfl⟩
    refine ⟨fun x => ?_, fun i => ?_⟩
    · simp only [Int.add_emod_right]
      have hq : (x + (n + 1 : ℤ)) / (n + 1 : ℤ) = x / (n + 1 : ℤ) + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
      rw [hq]; ring
    · have hm : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      have hd : (i.val : ℤ) / (n + 1 : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
      simp only [hm, hd, zero_mul, add_zero, Int.toNat_natCast]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  classical
  set kmin := Nat.find hex
  obtain ⟨F, hF, hFk⟩ := Nat.find_spec hex
  have hmin : ∀ G : ℤ → ℤ, IsLift π G → inv n F ≤ inv n G := by
    intro G hG
    rw [hFk]
    exact Nat.find_min' hex ⟨G, hG, rfl⟩
  have hrange := minimizer_disp_range_le hF hmin
  set L : ℤ := (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun i => F (i.val : ℤ) - (i.val : ℤ))
  have hL_le : ∀ i : Fin (n + 1), L ≤ F (i.val : ℤ) - (i.val : ℤ) := fun i =>
    Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin (n + 1) => F (i.val : ℤ) - (i.val : ℤ))
  have hF_le : ∀ i : Fin (n + 1), F (i.val : ℤ) - (i.val : ℤ) ≤ L + (n + 1 : ℤ) := by
    intro i; have := hrange i i0; omega
  -- Define T = {i | d(i) = L ∨ d(i) = L + N}, H = {i | d(i) = L + N}
  set H : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => F (i.val : ℤ) - (i.val : ℤ) = L + (n + 1 : ℤ))
  set T : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => F (i.val : ℤ) - (i.val : ℤ) = L ∨ F (i.val : ℤ) - (i.val : ℤ) = L + (n + 1 : ℤ))
  -- Define F0 by shifting H down by N
  set F0 : ℤ → ℤ := fun x =>
    if ∃ i ∈ H, x % (n + 1 : ℤ) = (i.val : ℤ) then F x - (n + 1 : ℤ) else F x
  have hF0 : IsLift π F0 := by
    refine ⟨fun x => ?_, fun i => ?_⟩
    · simp only [F0, Int.add_emod_right, hF.1]; split_ifs <;> ring
    · simp only [F0]; split_ifs
      · rw [Int.sub_emod_right, hF.2 i]
      · exact hF.2 i
  have hF0_val : ∀ i : Fin (n + 1), F0 (i.val : ℤ) = if i ∈ H then F (i.val : ℤ) - (n + 1 : ℤ) else F (i.val : ℤ) := by
    intro i
    simp only [F0]
    have hmod : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod]
    by_cases hi : i ∈ H
    · rw [if_pos ⟨i, hi, rfl⟩, if_pos hi]
    · rw [if_neg (by rintro ⟨k, hk, hki⟩; exact hi (by convert hk; ext; omega)), if_neg hi]
  have hF0_bound : ∀ i : Fin (n + 1), L ≤ F0 (i.val : ℤ) - (i.val : ℤ) ∧
      F0 (i.val : ℤ) - (i.val : ℤ) < L + (n + 1 : ℤ) := by
    intro i
    rw [hF0_val i]
    have h1 := hL_le i; have h2 := hF_le i
    split_ifs with hi
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
  have hF_rec : ∀ x : ℤ, F x =
      if ∃ i ∈ H, x % (n + 1 : ℤ) = (i.val : ℤ) then F0 x + (n + 1 : ℤ) else F0 x := by
    intro x; simp only [F0]; split_ifs <;> ring
  have hinv_H := inv_switch_subset hF0 L hF0_bound H (fun i hi => by
    rw [hF0_val i, if_pos hi]
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega)
  have hFeq : (fun x => if ∃ i ∈ H, x % (n + 1 : ℤ) = (i.val : ℤ) then F0 x + (n + 1 : ℤ) else F0 x) = F :=
    funext (fun x => (hF_rec x).symm)
  rw [hFeq] at hinv_H
  -- Also compare with F1 obtained by shifting all of T up by N
  set F1 : ℤ → ℤ := fun x =>
    if ∃ i ∈ T, x % (n + 1 : ℤ) = (i.val : ℤ) then F0 x + (n + 1 : ℤ) else F0 x
  have hF1 : IsLift π F1 := by
    refine ⟨fun x => ?_, fun i => ?_⟩
    · simp only [F1, Int.add_emod_right, hF0.1]; split_ifs <;> ring
    · simp only [F1]; split_ifs
      · rw [Int.add_emod_right, hF0.2 i]
      · exact hF0.2 i
  have hinv_T := inv_switch_subset hF0 L hF0_bound T (fun i hi => by
    rw [hF0_val i]
    simp only [T, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    split_ifs with hiH <;> rcases hi with h1 | h2 <;> omega)
  have hH_le_T : H.card ≤ T.card := by
    apply Finset.card_le_card
    intro i hi
    simp only [H, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Or.inr hi
  set K : ℤ := (flux n (fun x => F0 x - L) 0 : ℤ)
  change (inv n F : ℤ) - (inv n F0 : ℤ) = (H.card : ℤ) * ((n + 1 : ℤ) - 2 * K - (H.card : ℤ)) at hinv_H
  change (inv n F1 : ℤ) - (inv n F0 : ℤ) = (T.card : ℤ) * ((n + 1 : ℤ) - 2 * K - (T.card : ℤ)) at hinv_T
  by_cases hsign : (n + 1 : ℤ) - 2 * K - (T.card : ℤ) ≥ 0
  · -- inv n F0 ≤ inv n F
    have hle : inv n F0 ≤ inv n F := by
      have : (0 : ℤ) ≤ (H.card : ℤ) * ((n + 1 : ℤ) - 2 * K - (H.card : ℤ)) := by nlinarith
      omega
    exact ⟨L, F0, hF0, fun i => by have := hF0_bound i; omega, fun G hG => le_trans hle (hmin G hG)⟩
  · -- inv n F1 ≤ inv n F
    have hle : inv n F1 ≤ inv n F := by
      have : (T.card : ℤ) * ((n + 1 : ℤ) - 2 * K - (T.card : ℤ)) ≤
          (H.card : ℤ) * ((n + 1 : ℤ) - 2 * K - (H.card : ℤ)) := by nlinarith
      omega
    refine ⟨L + 1, F1, hF1, fun i => ?_, fun G hG => le_trans hle (hmin G hG)⟩
    have hF1_val : F1 (i.val : ℤ) = if i ∈ T then F0 (i.val : ℤ) + (n + 1 : ℤ) else F0 (i.val : ℤ) := by
      simp only [F1]
      have hmod : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      rw [hmod]
      by_cases hi : i ∈ T
      · rw [if_pos ⟨i, hi, rfl⟩, if_pos hi]
      · rw [if_neg (by rintro ⟨k, hk, hki⟩; exact hi (by convert hk; ext; omega)), if_neg hi]
    rw [hF1_val]
    have hbi := hF0_bound i
    split_ifs with hiT
    · have h0 : F0 (i.val : ℤ) - (i.val : ℤ) = L := by
        rw [hF0_val i]
        simp only [T, H, Finset.mem_filter, Finset.mem_univ, true_and] at hiT ⊢
        split_ifs <;> rcases hiT with h1 | h2 <;> omega
      omega
    · have hneL : F0 (i.val : ℤ) - (i.val : ℤ) ≠ L := by
        intro heq
        apply hiT
        rw [hF0_val i] at heq
        simp only [T, H, Finset.mem_filter, Finset.mem_univ, true_and] at heq ⊢
        split_ifs at heq with hiH
        · exact Or.inr hiH
        · exact Or.inl heq
      omega

/-! ### Section 5: Matching a Minimizing Whole Cut to `shortEnd` and Final Theorem -/

lemma shortEnd_isLift_and_score {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (s : Fin (n + 1)) :
    ∃ F : ℤ → ℤ, IsLift π F ∧ inv n F = score π s := by
  let F : ℤ → ℤ := fun x =>
    let i : Fin (n + 1) := ⟨(x % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩
    shortEnd π s i - (s.val : ℤ) + (x / (n + 1 : ℤ)) * (n + 1 : ℤ)
  have hF_fin : ∀ i : Fin (n + 1), F (i.val : ℤ) = shortEnd π s i - (s.val : ℤ) := by
    intro i
    have hm : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    have hd : (i.val : ℤ) / (n + 1 : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
    simp only [F, hm, hd, zero_mul, add_zero, Int.toNat_natCast, Fin.eta]
  have hF : IsLift π F := by
    refine ⟨fun x => ?_, fun i => ?_⟩
    · simp only [F, Int.add_emod_right]
      have hq : (x + (n + 1 : ℤ)) / (n + 1 : ℤ) = x / (n + 1 : ℤ) + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
      rw [hq]; ring
    · rw [hF_fin i]
      simp only [shortEnd]
      split_ifs
      · rw [show (((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) - (n + 1 : ℤ) - (s.val : ℤ) =
            ((((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) - (s.val : ℤ)) - (n + 1 : ℤ) by ring,
            Int.sub_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        simp only [add_sub_cancel_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      · rw [show (((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) + (n + 1 : ℤ) - (s.val : ℤ) =
            ((((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) - (s.val : ℤ)) + (n + 1 : ℤ) by ring,
            Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        simp only [add_sub_cancel_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
      · rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        simp only [add_sub_cancel_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  refine ⟨F, hF, ?_⟩
  simp only [inv, score]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hF_fin i, hF_fin j]
  by_cases hij : i < j
  · simp only [hij, true_and, ↓reduceIte]
    have hdiff : (shortEnd π s j - (s.val : ℤ)) - (shortEnd π s i - (s.val : ℤ)) =
        shortEnd π s j - shortEnd π s i := by ring
    rw [hdiff]
    have hse_bound : ∀ k : Fin (n + 1),
        -(n + 1 : ℤ) ≤ 2 * (shortEnd π s k - (k.val : ℤ)) ∧
        2 * (shortEnd π s k - (k.val : ℤ)) ≤ n + 1 := by
      intro k
      simp only [shortEnd]
      have h0 : 0 ≤ (((π k).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) :=
        Int.emod_nonneg _ (by omega)
      have hN : (((π k).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) < n + 1 :=
        Int.emod_lt_of_pos _ (by omega)
      split_ifs <;> omega
    have hbi := hse_bound i
    have hbj := hse_bound j
    have hne := lift_diff_mod_ne_zero hF (ne_of_lt hij)
    rw [hF_fin i, hF_fin j, hdiff] at hne
    have hlo : -(n + 1 : ℤ) < shortEnd π s j - shortEnd π s i := by omega
    have hhi : shortEnd π s j - shortEnd π s i < 2 * (n + 1 : ℤ) := by omega
    have hne0 : shortEnd π s j - shortEnd π s i ≠ 0 := fun h => hne (by rw [h, Int.zero_emod])
    have hneN : shortEnd π s j - shortEnd π s i ≠ (n + 1 : ℤ) := fun h => hne (by rw [h, Int.emod_self])
    rw [ediv_natAbs_eq_one_or_zero (by omega) hne hlo hhi]
    have hiff : (shortEnd π s j - shortEnd π s i < 0 ∨ (n + 1 : ℤ) < shortEnd π s j - shortEnd π s i) ↔
        (shortEnd π s j - shortEnd π s i ≤ 0 ∨ (n + 1 : ℤ) ≤ shortEnd π s j - shortEnd π s i) := by omega
    simp only [hiff]
  · simp [hij]

lemma score_le_inv_of_minimizing_whole_cut {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    {L : ℤ} {F : ℤ → ℤ} (hF : IsLift π F)
    (hbound : ∀ i : Fin (n + 1), L ≤ F (i.val : ℤ) - (i.val : ℤ) ∧
      F (i.val : ℤ) - (i.val : ℤ) ≤ L + n)
    (hmin : ∀ G : ℤ → ℤ, IsLift π G → inv n F ≤ inv n G) :
    ∃ s : Fin (n + 1), score π s = inv n F := by
  -- Helper: if ∃ c : ℤ such that |2(F i - c - i)| < n + 1 for all i, then s = (-c) % (n+1) gives score π s = inv n F
  have hmatch : ∀ c : ℤ,
      (∀ i : Fin (n + 1), -(n + 1 : ℤ) < 2 * (F (i.val : ℤ) - c - (i.val : ℤ)) ∧
        2 * (F (i.val : ℤ) - c - (i.val : ℤ)) < n + 1) →
      ∃ s : Fin (n + 1), score π s = inv n F := by
    intro c hc
    set s : Fin (n + 1) := ⟨((-c) % (n + 1 : ℤ)).toNat, by
      have := Int.emod_nonneg (-c) (by omega : (n + 1 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (-c) (by omega : (0 : ℤ) < n + 1); omega⟩
    have hs_cast : (s.val : ℤ) = (-c) % (n + 1 : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (-c) (by omega : (n + 1 : ℤ) ≠ 0))
    have hse_eq : ∀ i : Fin (n + 1), shortEnd π s i = F (i.val : ℤ) - c := by
      intro i
      have hci := hc i
      have hmod_E : (F (i.val : ℤ) - c) % (n + 1 : ℤ) =
          (((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ) := by
        rw [show F (i.val : ℤ) - c = F (i.val : ℤ) + (-c) by ring,
            Int.add_emod, hF.2 i, ← hs_cast,
            Int.add_emod ((π i).val : ℤ),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
      simp only [shortEnd]
      set y : ℤ := (((π i).val : ℤ) + (s.val : ℤ)) % (n + 1 : ℤ)
      have hy0 : 0 ≤ y := Int.emod_nonneg _ (by omega)
      have hyN : y < n + 1 := Int.emod_lt_of_pos _ (by omega)
      have hdiv : (n + 1 : ℤ) ∣ ((F (i.val : ℤ) - c) - y) := by
        rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        rw [hmod_E, Int.emod_emod]
      obtain ⟨k, hk⟩ := hdiv
      have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg _
      have hiN : (i.val : ℤ) < n + 1 := by omega
      split_ifs with h1 h2
      · have hk1 : k = -1 := by nlinarith
        rw [hk1] at hk; linarith
      · have hk1 : k = 1 := by nlinarith
        rw [hk1] at hk; linarith
      · have hk0 : k = 0 := by nlinarith
        rw [hk0] at hk; linarith
    refine ⟨s, ?_⟩
    simp only [score, inv]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases hij : i < j
    · simp only [hij, true_and, ↓reduceIte, hse_eq i, hse_eq j]
      have hsub : F (j.val : ℤ) - c - (F (i.val : ℤ) - c) = F (j.val : ℤ) - F (i.val : ℤ) := by ring
      rw [hsub]
      have hbi := hbound i; have hbj := hbound j
      have hne := lift_diff_mod_ne_zero hF (ne_of_lt hij)
      have hlo : -(n + 1 : ℤ) < F (j.val : ℤ) - F (i.val : ℤ) := by omega
      have hhi : F (j.val : ℤ) - F (i.val : ℤ) < 2 * (n + 1 : ℤ) := by omega
      have hne0 : F (j.val : ℤ) - F (i.val : ℤ) ≠ 0 := fun h => hne (by rw [h, Int.zero_emod])
      have hneN : F (j.val : ℤ) - F (i.val : ℤ) ≠ (n + 1 : ℤ) := fun h => hne (by rw [h, Int.emod_self])
      rw [ediv_natAbs_eq_one_or_zero (by omega) hne hlo hhi]
      have hiff : (F (j.val : ℤ) - F (i.val : ℤ) < 0 ∨ (n + 1 : ℤ) < F (j.val : ℤ) - F (i.val : ℤ)) ↔
          (F (j.val : ℤ) - F (i.val : ℤ) ≤ 0 ∨ (n + 1 : ℤ) ≤ F (j.val : ℤ) - F (i.val : ℤ)) := by omega
      simp only [hiff]
    · simp [hij]
  by_cases hodd : (n + 1) % 2 = 1
  · -- Odd N = 2m + 1: choose c = L + m
    apply hmatch (L + ((n + 1) / 2 : ℤ))
    intro i; have := hbound i; omega
  · -- Even N = 2m: show either t_L = 0 or t_{L-1} = 0
    have heven : (n + 1) % 2 = 0 := by omega
    set TL : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => F (i.val : ℤ) - (i.val : ℤ) = L)
    set TR : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => F (i.val : ℤ) - (i.val : ℤ) = L + n)
    have hor : TL.card = 0 ∨ TR.card = 0 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hTL_pos, hTR_pos⟩ := hboth
      -- Compare F with F_{L+1} (shifting TL up by N)
      have hbound' : ∀ i : Fin (n + 1), L ≤ F (i.val : ℤ) - (i.val : ℤ) ∧
          F (i.val : ℤ) - (i.val : ℤ) < L + (n + 1 : ℤ) := fun i => by have := hbound i; omega
      have hup := inv_switch_subset hF L hbound' TL (fun i hi => (Finset.mem_filter.mp hi).2)
      set F_up : ℤ → ℤ := fun x =>
        if ∃ i ∈ TL, x % (n + 1 : ℤ) = (i.val : ℤ) then F x + (n + 1 : ℤ) else F x
      have hF_up : IsLift π F_up := by
        refine ⟨fun x => ?_, fun i => ?_⟩
        · simp only [F_up, Int.add_emod_right, hF.1]; split_ifs <;> ring
        · simp only [F_up]; split_ifs
          · rw [Int.add_emod_right, hF.2 i]
          · exact hF.2 i
      have hmin_up : inv n F ≤ inv n F_up := hmin F_up hF_up
      set KL : ℤ := (flux n (fun x => F x - L) 0 : ℤ)
      change (inv n F_up : ℤ) - (inv n F : ℤ) = (TL.card : ℤ) * ((n + 1 : ℤ) - 2 * KL - (TL.card : ℤ)) at hup
      have hineq1 : (n + 1 : ℤ) - 2 * KL - (TL.card : ℤ) ≥ 0 := by
        have hpos : (0 : ℤ) < (TL.card : ℤ) := by omega
        have : (0 : ℤ) ≤ (TL.card : ℤ) * ((n + 1 : ℤ) - 2 * KL - (TL.card : ℤ)) := by omega
        nlinarith
      -- Compare F with F_{L-1} (shifting TR down by N)
      set F_dn : ℤ → ℤ := fun x =>
        if ∃ i ∈ TR, x % (n + 1 : ℤ) = (i.val : ℤ) then F x - (n + 1 : ℤ) else F x
      have hF_dn : IsLift π F_dn := by
        refine ⟨fun x => ?_, fun i => ?_⟩
        · simp only [F_dn, Int.add_emod_right, hF.1]; split_ifs <;> ring
        · simp only [F_dn]; split_ifs
          · rw [Int.sub_emod_right, hF.2 i]
          · exact hF.2 i
      have hF_dn_val : ∀ i : Fin (n + 1), F_dn (i.val : ℤ) = if i ∈ TR then F (i.val : ℤ) - (n + 1 : ℤ) else F (i.val : ℤ) := by
        intro i
        simp only [F_dn]
        have hmod : (i.val : ℤ) % (n + 1 : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        rw [hmod]
        by_cases hi : i ∈ TR
        · rw [if_pos ⟨i, hi, rfl⟩, if_pos hi]
        · rw [if_neg (by rintro ⟨k, hk, hki⟩; exact hi (by convert hk; ext; omega)), if_neg hi]
      have hdn_bound : ∀ i : Fin (n + 1), (L - 1) ≤ F_dn (i.val : ℤ) - (i.val : ℤ) ∧
          F_dn (i.val : ℤ) - (i.val : ℤ) < (L - 1) + (n + 1 : ℤ) := by
        intro i
        rw [hF_dn_val i]
        have := hbound i
        split_ifs with hi
        · simp only [TR, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        · simp only [TR, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
      have hdn := inv_switch_subset hF_dn (L - 1) hdn_bound TR (fun i hi => by
        rw [hF_dn_val i, if_pos hi]
        simp only [TR, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega)
      have hF_rec : (fun x => if ∃ i ∈ TR, x % (n + 1 : ℤ) = (i.val : ℤ) then F_dn x + (n + 1 : ℤ) else F_dn x) = F := by
        ext x; simp only [F_dn]; split_ifs <;> ring
      rw [hF_rec] at hdn
      have hmin_dn : inv n F ≤ inv n F_dn := hmin F_dn hF_dn
      set K_dn : ℤ := (flux n (fun x => F_dn x - (L - 1)) 0 : ℤ)
      -- Relate K_dn and KL via sum_disp_eq_mul_flux
      have hK_rel : K_dn = KL + 1 - (TR.card : ℤ) := by
        have hsumL := sum_disp_eq_mul_flux (π := π) (g := fun x => F x - L)
          (fun x => by simp [hF.1]; ring)
          ⟨fun x y h => lift_injective hF (by linarith),
           fun z => by obtain ⟨x, hx⟩ := lift_surjective hF (z + L); exact ⟨x, by linarith⟩⟩
          (fun x => by
            set i : Fin (n + 1) := ⟨(x % (n + 1 : ℤ)).toNat, by
              have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩
            have hx : x = (i.val : ℤ) + (x / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
              have h1 := Int.emod_add_mul_ediv x (n + 1 : ℤ)
              have h2 : (i.val : ℤ) = x % (n + 1 : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0))
              linarith
            have := hbound i; rw [hx, lift_add_mul hF]; omega)
        have hsumD := sum_disp_eq_mul_flux (π := π) (g := fun x => F_dn x - (L - 1))
          (fun x => by simp [hF_dn.1]; ring)
          ⟨fun x y h => lift_injective hF_dn (by linarith),
           fun z => by obtain ⟨x, hx⟩ := lift_surjective hF_dn (z + (L - 1)); exact ⟨x, by linarith⟩⟩
          (fun x => by
            set i : Fin (n + 1) := ⟨(x % (n + 1 : ℤ)).toNat, by
              have := Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0)
              have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n + 1); omega⟩
            have hx : x = (i.val : ℤ) + (x / (n + 1 : ℤ)) * (n + 1 : ℤ) := by
              have h1 := Int.emod_add_mul_ediv x (n + 1 : ℤ)
              have h2 : (i.val : ℤ) = x % (n + 1 : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (n + 1 : ℤ) ≠ 0))
              linarith
            have := hdn_bound i; rw [hx, lift_add_mul hF_dn]; omega)
        have hdiff_sum : (∑ i : Fin (n + 1), (F_dn (i.val : ℤ) - (L - 1) - (i.val : ℤ))) =
            (∑ i : Fin (n + 1), (F (i.val : ℤ) - L - (i.val : ℤ))) + (n + 1 : ℤ) - (TR.card : ℤ) * (n + 1 : ℤ) := by
          have hrew : (∑ i : Fin (n + 1), (F_dn (i.val : ℤ) - (L - 1) - (i.val : ℤ))) =
              ∑ i : Fin (n + 1), ((F (i.val : ℤ) - L - (i.val : ℤ)) + 1 - if i ∈ TR then (n + 1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl; intro i _
            rw [hF_dn_val i]; split_ifs <;> ring
          rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_ite_mem, Finset.univ_inter]
        have hmul : (n + 1 : ℤ) * K_dn = (n + 1 : ℤ) * (KL + 1 - (TR.card : ℤ)) := by
          have : (n + 1 : ℤ) * K_dn = (n + 1 : ℤ) * KL + (n + 1 : ℤ) - (TR.card : ℤ) * (n + 1 : ℤ) := by
            linarith
          linarith
        nlinarith
      change (inv n F : ℤ) - (inv n F_dn : ℤ) = (TR.card : ℤ) * ((n + 1 : ℤ) - 2 * K_dn - (TR.card : ℤ)) at hdn
      have hineq2 : (n + 1 : ℤ) - 2 * K_dn - (TR.card : ℤ) ≤ 0 := by
        have hpos : (0 : ℤ) < (TR.card : ℤ) := by omega
        have : (TR.card : ℤ) * ((n + 1 : ℤ) - 2 * K_dn - (TR.card : ℤ)) ≤ 0 := by omega
        nlinarith
      omega
    rcases hor with hTL0 | hTR0
    · -- TL is empty: all d(i) ∈ [L + 1, L + n], choose c = L + m
      apply hmatch (L + ((n + 1) / 2 : ℤ))
      intro i
      have hbi := hbound i
      have hne : F (i.val : ℤ) - (i.val : ℤ) ≠ L := by
        intro heq
        have : i ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
        have := Finset.card_pos.mpr ⟨i, this⟩
        omega
      omega
    · -- TR is empty: all d(i) ∈ [L, L + n - 1], choose c = L + m - 1
      apply hmatch (L + ((n + 1) / 2 : ℤ) - 1)
      intro i
      have hbi := hbound i
      have hne : F (i.val : ℤ) - (i.val : ℤ) ≠ L + n := by
        intro heq
        have : i ∈ TR := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
        have := Finset.card_pos.mpr ⟨i, this⟩
        omega
      omega

theorem main_proof (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    IsLeast {k : ℕ | ∃ w : List Move, realizes w π ∧ cost w = k} (proposed π) := by
  constructor
  · -- Upper bound: proposed π is achieved by some word w
    obtain ⟨s0, _, hs0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score π)
    change proposed π = score π s0 at hs0
    obtain ⟨F, hF, hinv⟩ := shortEnd_isLift_and_score π s0
    obtain ⟨w, hw, hcost⟩ := exists_word_of_lift hF
    -- Also cost w ≥ inv n (liftWord n w) ≥ proposed π? Wait: we just need cost w = proposed π!
    -- Show proposed π ≤ cost w using the lower bound below
    have hlb : ∀ w' : List Move, realizes w' π → proposed π ≤ cost w' := by
      intro w' hw'
      obtain ⟨L, Fmin, hFmin, hbound, hmin⟩ := exists_minimizing_whole_cut π
      obtain ⟨s, hs⟩ := score_le_inv_of_minimizing_whole_cut hFmin hbound hmin
      have h1 : proposed π ≤ score π s := Finset.inf'_le (score π) (Finset.mem_univ s)
      have h2 : inv n Fmin ≤ inv n (liftWord n w') := hmin _ (isLift_liftWord hw')
      have h3 : inv n (liftWord n w') ≤ cost w' := inv_liftWord_le_cost w'
      omega
    have hge := hlb w hw
    have heq : cost w = proposed π := by omega
    exact ⟨w, hw, heq⟩
  · -- Lower bound: every realizable cost k satisfies proposed π ≤ k
    rintro k ⟨w, hw, rfl⟩
    obtain ⟨L, Fmin, hFmin, hbound, hmin⟩ := exists_minimizing_whole_cut π
    obtain ⟨s, hs⟩ := score_le_inv_of_minimizing_whole_cut hFmin hbound hmin
    have h1 : proposed π ≤ score π s := Finset.inf'_le (score π) (Finset.mem_univ s)
    have h2 : inv n Fmin ≤ inv n (liftWord n w) := hmin _ (isLift_liftWord hw)
    have h3 : inv n (liftWord n w) ≤ cost w := inv_liftWord_le_cost w
    omega

end OMA.S_mo_290208.Proof

theorem OMA.solution : type_of% @OMA.S_mo_290208.main :=
  OMA.S_mo_290208.Proof.main_proof
