import OMAStatements.S_oeis_a244713

namespace P

open OMA.S_oeis_a244713

abbrev q (k : ℕ) : Prop := 0 < k ∧ (k % 3 = 1 ∨ k % 27 = 0 ∨ k % 27 = 18)

lemma z : ∀ a b : ZMod 27, (a ^ 2 + a * b - 2 * b ^ 2).val % 3 = 1 ∨
    (a ^ 2 + a * b - 2 * b ^ 2).val = 0 ∨
    (a ^ 2 + a * b - 2 * b ^ 2).val = 18 ∨ (a.val % 3 = 0 ∧ b.val % 3 = 0) := by decide

lemma ic {x y : ℤ} (h : IsCoprime x y) : Int.gcd x y = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp h

lemma pe : primRep = q := by
  ext k
  constructor
  · rintro ⟨hk, x, y, hg, he⟩
    refine ⟨hk, ?_⟩
    have hz := z x y
    have : ((x : ZMod 27) ^ 2 + x * y - 2 * y ^ 2) = k := by
      simpa using congrArg (fun t : ℤ => (t : ZMod 27)) he
    rw [this, ZMod.val_natCast] at hz
    rcases hz with h | h | h | ⟨h1, h2⟩
    · omega
    · omega
    · omega
    have hx : ((x : ZMod 27).val : ℤ) = x % 27 := by rw [ZMod.val_intCast]; norm_cast
    have hy : ((y : ZMod 27).val : ℤ) = y % 27 := by rw [ZMod.val_intCast]; norm_cast
    have := Int.dvd_coe_gcd (show (3 : ℤ) ∣ x by omega) (show (3 : ℤ) ∣ y by omega)
    rw [hg] at this
    norm_num at this
  · rintro ⟨hk, h | h | h⟩ <;> refine ⟨hk, ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3 * t + 1 := ⟨k / 3, by omega⟩
      exact ⟨t + 1, t, ic ⟨1, -1, by ring⟩, by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 2, 3 * t - 1, ic ⟨t, -(t + 1), by ring⟩, by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t + 18 := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 4, 3 * t + 1, ic ⟨-t, t + 1, by ring⟩, by push_cast; ring⟩

lemma qs (k : ℕ) (hk : 1 ≤ k) : q (k + 27) ↔ q k := by omega

lemma cs : ∀ k : ℕ, 1 ≤ k → Nat.count q (k + 27) = Nat.count q k + 11 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 + 27 = k + 27 + 1 by omega, Nat.count_succ q (k + 27), Nat.count_succ q k, ih]
    simp only [qs k hk]
    omega

lemma qi : {k | q k}.Infinite :=
  Set.infinite_of_forall_exists_gt fun m => ⟨3 * m + 1, ⟨by omega, Or.inl (by omega)⟩, by omega⟩

lemma ns (i : ℕ) : Nat.nth q (i + 11) = Nat.nth q i + 27 := by
  have hm := Nat.nth_mem_of_infinite qi i
  rw [← Nat.nth_count ((qs _ hm.1).mpr hm), cs _ hm.1, Nat.count_nth_of_infinite qi]

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a244713.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
  simp only [OMA.S_oeis_a244713.a, P.pe, Nat.add_sub_cancel, Nat.reduceSubDiff]
  rw [P.ns, P.ns]
  push_cast
  ring
