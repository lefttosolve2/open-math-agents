import OMAStatements.S_oeis_a396846
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a396846

open OMA.S_oeis_a396846

private lemma sum_four (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 (m - 1), (k : ZMod 8) * 4 = if m % 4 < 2 then 4 else 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp; omega), ih,
      show (m : ZMod 8) * 4 = ((m % 4 : ℕ) : ZMod 8) * 4 from by
        have h : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
        conv_lhs => rw [h]
        push_cast
        have h16 : (16 : ZMod 8) = 0 := by decide
        linear_combination ((m / 4 : ℕ) : ZMod 8) * h16]
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases this with h | h | h | h <;>
      simp [h, show (m + 1) % 4 = (m % 4 + 1) % 4 by omega] <;> decide

private lemma prove_a396846 (a : ℕ → ℤ) (ha1 : a 1 = 1)
    (harec : ∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
        ((a (n - 1) : ℚ) +
          ∑ k ∈ Finset.Icc 2 (n - 1),
            (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ)))
    (n : ℕ) (hn : 1 ≤ n) :
    a n ≡ (if n % 4 = 1 then 1 else if n % 4 = 3 then 5 else 7) [ZMOD 8] := by
  let t : ℕ → ZMod 8 := fun m => if m % 4 = 1 then 1 else if m % 4 = 3 then 5 else 7
  have hodd (k : ℕ) (hk : k % 2 = 1) :
      (k : ZMod 8) * k = 1 ∧ (k : ZMod 8) * 4 = 4 := by
    rw [← ZMod.natCast_mod k 8]
    have : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [h] <;> decide
  have ht4 (r : ℕ) : t r * 4 = 4 := by dsimp [t]; split_ifs <;> decide
  have hprod (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j) :
      (∏ j ∈ s, (4 * j ^ 2 - 1)) % 2 = 1 := by
    induction s using Finset.induction with
    | empty => rfl
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Nat.mul_mod, ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]
      have h1 : 1 ≤ j ^ 2 := by have := hs j (Finset.mem_insert_self j s); nlinarith
      generalize j ^ 2 = x at h1 ⊢; omega
  have hmod8 : ∀ m, 1 ≤ m → (a m : ZMod 8) = t m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp [ha1, t]
      let f : ℕ → ℕ := fun k => 4 * k ^ 2 - 1
      let s := Finset.Icc 2 (m - 1)
      let D := ∏ k ∈ s, f k
      have hq : ((D : ℤ) * a m : ℚ) = ((f m : ℤ) * ((D : ℤ) * a (m - 1) +
          ∑ k ∈ s, a (m - k) * a k * (4 * k) * (∏ j ∈ s.erase k, f j : ℕ)) : ℚ) := by
        have hsum : (D : ℚ) * ∑ k ∈ s, (a (m - k) : ℚ) * a k * (4 * k) / f k =
            ∑ k ∈ s, (a (m - k) : ℚ) * a k * (4 * k) * ∏ j ∈ s.erase k, (f j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hne : (f k : ℚ) ≠ 0 := by
            have := (Finset.mem_Icc.mp hk).1
            exact_mod_cast (show f k ≠ 0 by have : 4 ≤ k ^ 2 := (by nlinarith); dsimp [f]; omega)
          have hD : (D : ℚ) = f k * ∏ j ∈ s.erase k, (f j : ℚ) := by
            exact_mod_cast (Finset.mul_prod_erase s f hk).symm
          rw [hD]; field_simp
        push_cast; rw [harec m hm2]
        rw [show (D : ℚ) * ((f m : ℚ) * ((a (m - 1) : ℚ) +
              ∑ k ∈ s, (a (m - k) : ℚ) * a k * (4 * k) / f k)) =
            (f m : ℚ) * ((D : ℚ) * a (m - 1) +
              (D : ℚ) * ∑ k ∈ s, (a (m - k) : ℚ) * a k * (4 * k) / f k) by ring, hsum]
      have hz : (D : ℤ) * a m = (f m : ℤ) * ((D : ℤ) * a (m - 1) +
          ∑ k ∈ s, a (m - k) * a k * (4 * k) * (∏ j ∈ s.erase k, f j : ℕ)) := by
        exact_mod_cast hq
      have hcast := congrArg (Int.cast (R := ZMod 8)) hz
      push_cast at hcast
      simp only [← Nat.cast_prod] at hcast
      have hDodd := hodd D (hprod s fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
      have hsum8 : ∑ k ∈ s, (a (m - k) : ZMod 8) * a k * (4 * k) *
            ((∏ j ∈ s.erase k, f j : ℕ) : ZMod 8) = if m % 4 < 2 then 4 else 0 := by
        rw [← sum_four m hm2]
        refine Finset.sum_congr rfl fun k hk => ?_
        have ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
        have hDk := (hodd _ (hprod (s.erase k) fun j hj => by
          have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).1; omega)).2
        rw [ih (m - k) (by omega) (by omega), ih k (by omega) (by omega)]
        calc t (m - k) * t k * (4 * (k : ZMod 8)) * ((∏ j ∈ s.erase k, f j : ℕ) : ZMod 8)
            = (k : ZMod 8) * (t (m - k) * (t k * (((∏ j ∈ s.erase k, f j : ℕ) : ZMod 8) * 4))) := by ring
          _ = (k : ZMod 8) * 4 := by rw [hDk, ht4, ht4]
      rw [hsum8, ih (m - 1) (by omega) (by omega)] at hcast
      have hDS : (D : ZMod 8) * (if m % 4 < 2 then 4 else 0) = if m % 4 < 2 then 4 else 0 := by
        split_ifs <;> [exact hDodd.2; ring]
      have hval : (a m : ZMod 8) = (f m : ZMod 8) * (t (m - 1) + if m % 4 < 2 then 4 else 0) := by
        linear_combination (D : ZMod 8) * hcast - (a m : ZMod 8) * hDodd.1 +
          (f m : ZMod 8) * (t (m - 1) * hDodd.1 + hDS)
      rw [hval]
      have hfm : (f m : ZMod 8) = 4 * ((m % 4 : ℕ) : ZMod 8) - 1 := by
        have h1 : 1 ≤ 4 * m ^ 2 := by nlinarith
        dsimp [f]; rw [Nat.cast_sub h1]; push_cast
        have hsq : ∀ x : ZMod 8, 4 * x ^ 2 = 4 * x := by decide
        rw [hsq]
        have h : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
        conv_lhs => rw [h]
        push_cast
        have h16 : (16 : ZMod 8) = 0 := by decide
        linear_combination ((m / 4 : ℕ) : ZMod 8) * h16
      rw [hfm]; dsimp [t]
      have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases this with h | h | h | h <;>
        simp [h, show (m - 1) % 4 = (m % 4 + 3) % 4 by omega] <;> decide
  exact (ZMod.intCast_eq_intCast_iff ..).mp (by rw [hmod8 n hn]; dsimp [t]; split_ifs <;> simp)

end OMA.P_oeis_a396846

theorem OMA.solution : type_of% @OMA.S_oeis_a396846.main :=
  OMA.P_oeis_a396846.prove_a396846
