import OMAStatements.S_mo_258252
import Mathlib

theorem OMA.obs_odd_72 (q : ℕ) [NeZero q] (r : ℤ) (d : ℕ) (p : ℤ) (hp : p ≡ r [ZMOD q])
    (hd : q ∣ d) (hr : ∀ a : ZMod q, a ^ 2 ≠ (r : ZMod q)) :
    ∀ x y : ℤ, p ≠ x ^ 2 + (d : ℤ) * y ^ 2 := by
  intro x y h
  apply hr (x : ZMod q)
  have h1 : ((p : ℤ) : ZMod q) = (r : ZMod q) := (ZMod.intCast_eq_intCast_iff _ _ _).2 hp
  have h2 : ((d : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [← h1, h]
  push_cast
  rw [h2]
  ring

theorem OMA.obs_two_72 (d : ℕ) (p : ℤ) (hp : p ≡ 7 [ZMOD 8])
    (hr : ∀ a b : ZMod 8, a ^ 2 + (d : ZMod 8) * b ^ 2 ≠ 7) :
    ∀ x y : ℤ, p ≠ x ^ 2 + (d : ℤ) * y ^ 2 := by
  intro x y h
  apply hr (x : ZMod 8) (y : ZMod 8)
  have h1 : ((p : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := (ZMod.intCast_eq_intCast_iff _ _ _).2 hp
  rw [h] at h1
  push_cast at h1
  exact h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := 128888760)
    (a := 29920607) (by norm_num) (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  have red : ∀ (q : ℕ) (s : ℤ), (q : ℤ) ∣ 128888760 → (29920607 : ℤ) ≡ s [ZMOD q] →
      (p : ℤ) ≡ s [ZMOD q] := fun q s hq hs => (Int.ModEq.of_dvd hq hmod).trans hs
  have h8 := red 8 7 (by norm_num) (by decide)
  have h3 := red 3 2 (by norm_num) (by decide)
  have h5 := red 5 2 (by norm_num) (by decide)
  have h7 := red 7 3 (by norm_num) (by decide)
  have h11 := red 11 2 (by norm_num) (by decide)
  have h13 := red 13 2 (by norm_num) (by decide)
  have h29 := red 29 2 (by norm_num) (by decide)
  have h37 := red 37 2 (by norm_num) (by decide)
  obtain ⟨d, hd, x, y, hxy⟩ := hN p hpp hpN
  revert x y hxy
  show ∀ x y : ℤ, (p : ℤ) ≠ x ^ 2 + (d : ℤ) * y ^ 2
  simp only [OMA.S_mo_258252.idoneal65, List.mem_cons, List.not_mem_nil, or_false] at hd
  repeat' rcases hd with rfl | hd
  all_goals first
    | exact OMA.obs_odd_72 3 2 _ _ h3 (by decide) (by decide)
    | exact OMA.obs_odd_72 5 2 _ _ h5 (by decide) (by decide)
    | exact OMA.obs_odd_72 7 3 _ _ h7 (by decide) (by decide)
    | exact OMA.obs_odd_72 11 2 _ _ h11 (by decide) (by decide)
    | exact OMA.obs_odd_72 13 2 _ _ h13 (by decide) (by decide)
    | exact OMA.obs_odd_72 29 2 _ _ h29 (by decide) (by decide)
    | exact OMA.obs_odd_72 37 2 _ _ h37 (by decide) (by decide)
    | exact OMA.obs_two_72 _ _ h8 (by decide)
