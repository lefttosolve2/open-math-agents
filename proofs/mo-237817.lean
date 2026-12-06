import OMAStatements.S_mo_237817
import Mathlib

open OMA.S_mo_237817

theorem OMA.shift_pow (R : Type) [CommRing R] (n k : ℕ) :
    (shift R n) ^ k = Matrix.of fun i j : Fin n => if j.val = i.val + k then (1:R) else 0 := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, shift, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases h : i.val + k < n
    · rw [Finset.sum_eq_single ⟨i.val + k, h⟩]
      · simp [add_assoc]
      · intro b _ hb
        rw [if_neg]; intro hc; exact hb (Fin.ext hc)
      · simp
    · have hj := j.isLt
      rw [Finset.sum_eq_zero, if_neg (by omega)]
      intro b _
      have := b.isLt
      rw [if_neg (by omega)]

theorem OMA.shift_pow_n (R : Type) [CommRing R] (n : ℕ) : (shift R n) ^ n = 0 := by
  rw [OMA.shift_pow]; ext i j
  have := j.isLt
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg (by omega)]

theorem OMA.iter_eq (R : Type) [CommRing R] (n k : ℕ) (e : Matrix (Fin n) (Fin n) R) :
    (ad e)^[k] = ⇑(((LinearMap.mulLeft R e : Module.End R (Matrix (Fin n) (Fin n) R))
      - LinearMap.mulRight R e) ^ k) := by
  have : ad e = ⇑((LinearMap.mulLeft R e : Module.End R (Matrix (Fin n) (Fin n) R))
      - LinearMap.mulRight R e) := by
    funext X; simp [ad]
  rw [this, Module.End.coe_pow]

theorem OMA.hL (R : Type) [CommRing R] (n : ℕ) :
    (LinearMap.mulLeft R (shift R n) : Module.End R (Matrix (Fin n) (Fin n) R)) ^ n = 0 := by
  rw [LinearMap.pow_mulLeft, OMA.shift_pow_n, LinearMap.mulLeft_zero_eq_zero]

theorem OMA.hR (R : Type) [CommRing R] (n : ℕ) :
    (-(LinearMap.mulRight R (shift R n) : Module.End R (Matrix (Fin n) (Fin n) R))) ^ n = 0 := by
  have h := neg_pow (LinearMap.mulRight R (shift R n) : Module.End R (Matrix (Fin n) (Fin n) R)) n
  rw [LinearMap.pow_mulRight, OMA.shift_pow_n, LinearMap.mulRight_zero_eq_zero, mul_zero] at h
  exact h

theorem OMA.comm (R : Type) [CommRing R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R) :
    Commute (LinearMap.mulLeft R e : Module.End R (Matrix (Fin n) (Fin n) R))
      (LinearMap.mulRight R e) := LinearMap.commute_mulLeft_right _ _

theorem OMA.vanish (R : Type) [CommRing R] (n k : ℕ) (hk : 2 * n ≤ k + 1)
    (X : Matrix (Fin n) (Fin n) R) : (ad (shift R n))^[k] X = 0 := by
  rw [OMA.iter_eq, sub_eq_add_neg,
    Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      (OMA.comm R n _).neg_right (OMA.hL R n) (OMA.hR R n) (by omega)]
  rfl

theorem OMA.charp (p n : ℕ) [Fact p.Prime] (hn : n ≤ p) (h2 : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) : (ad (shift (ZMod p) n))^[p] X = 0 := by
  have : NeZero n := ⟨by omega⟩
  have : CharP (Module.End (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  rw [OMA.iter_eq, sub_pow_char_of_commute p (OMA.comm _ n _),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  have : (shift (ZMod p) n) ^ p = 0 := by
    exact pow_eq_zero_of_le hn (OMA.shift_pow_n _ n)
  rw [this]; simp

theorem OMA.ent (n : ℕ) (h2 : 2 ≤ n) (c : ℚ) :
    (shift ℚ n ^ (n-1) * Matrix.single (⟨n-1, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) c
      * shift ℚ n ^ (n-1)) ⟨0, by omega⟩ ⟨n-1, by omega⟩ = c := by
  rw [OMA.shift_pow]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · rw [Finset.sum_eq_single (⟨n-1, by omega⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]; · simp
      intro hc; exact hb (Fin.ext (by simp at hc ⊢; omega))
    · simp
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro hc; exact hb (Fin.ext (by simp at hc ⊢; omega))
  · simp

theorem OMA.top (n : ℕ) (h2 : 2 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ, X.trace = 0 ∧ (ad (shift ℚ n))^[2 * n - 2] X ≠ 0 := by
  refine ⟨Matrix.single (⟨n-1, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1:ℚ), ?_, ?_⟩
  · exact Matrix.trace_single_eq_of_ne _ _ _ (by simp [Fin.ext_iff]; omega)
  · have key : ((LinearMap.mulLeft ℚ (shift ℚ n) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ))
          - LinearMap.mulRight ℚ (shift ℚ n)) ^ (2 * n - 2)
        = (LinearMap.mulLeft ℚ (shift ℚ n) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ)) ^ (n-1)
          * (-(LinearMap.mulRight ℚ (shift ℚ n) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ))) ^ (n-1)
          * (((2 * n - 2).choose (n-1) : ℕ) : Module.End ℚ _) := by
      rw [sub_eq_add_neg, (OMA.comm ℚ n _).neg_right.add_pow, Finset.sum_eq_single (n-1)]
      · have : 2 * n - 2 - (n - 1) = n - 1 := by omega
        rw [this]
      · intro m hm hne
        rw [Finset.mem_range] at hm
        rcases Nat.lt_or_ge m n with h | h
        · rw [pow_eq_zero_of_le (show n ≤ 2 * n - 2 - m by omega) (OMA.hR ℚ n)]; simp
        · rw [pow_eq_zero_of_le h (OMA.hL ℚ n)]; simp
      · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
    have hn' : (-(LinearMap.mulRight ℚ (shift ℚ n) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ))) ^ (n-1)
        = (-1) ^ (n-1) * LinearMap.mulRight ℚ (shift ℚ n ^ (n-1)) := by
      have h := neg_pow (LinearMap.mulRight ℚ (shift ℚ n) : Module.End ℚ (Matrix (Fin n) (Fin n) ℚ)) (n-1)
      rw [LinearMap.pow_mulRight] at h
      exact h
    rw [OMA.iter_eq, key, hn', LinearMap.pow_mulLeft]
    have hC : (((2 * n - 2).choose (n-1) : ℕ) : ℚ) ≠ 0 := by
      have := Nat.choose_pos (show n - 1 ≤ 2 * n - 2 by omega)
      exact_mod_cast this.ne'
    intro h
    rcases neg_one_pow_eq_or (Module.End ℚ (Matrix (Fin n) (Fin n) ℚ)) (n-1) with h1 | h1 <;>
    · rw [h1] at h
      have := congrFun (congrFun h ⟨0, by omega⟩) ⟨n-1, by omega⟩
      simp [Module.End.mul_apply] at this
      rw [← Matrix.mul_assoc, OMA.ent n h2] at this
      exact hC this

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨fun X _ => OMA.vanish ℚ n (2 * n - 1) (by omega) X, OMA.top n hn⟩, ?_⟩
  intro n p hn hp hnp X _
  have : Fact p.Prime := ⟨hp⟩
  exact OMA.charp p n hnp hn X
