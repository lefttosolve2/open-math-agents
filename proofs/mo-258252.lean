import OMAStatements.S_mo_258252

-- Problem: covering the large primes by the 65 known idoneal forms x^2 + d y^2
-- (MathOverflow 258252); refuted.
-- By Dirichlet there are infinitely many primes p ≡ -1 (mod 35112 = 8·3·7·11·19). For each listed
-- d one of the moduli m ∈ {4, 8, 3, 7, 11, 19} divides 35112 and x^2 + d y^2 ≢ -1 (mod m)
-- (d ≡ 0, 1 mod 4: m = 4; d ≡ 2 mod 8: m = 8; otherwise d has a prime factor q ≡ 3 mod 4,
-- q ∈ {3, 7, 11, 19}, and -1 is not a square mod q). So such p is represented by none of them.

namespace OMA.P258252

theorem bad (m : ℕ) [NeZero m] (hm : m ∣ 35112) (d : ℕ)
    (hd : ∀ a b : ZMod m, a ^ 2 + (d : ZMod m) * b ^ 2 ≠ -1) (p : ℕ)
    (hp : (p : ZMod 35112) = -1) (x y : ℤ) : (p : ℤ) ≠ x ^ 2 + (d : ℤ) * y ^ 2 := by
  intro h
  have h1 : (p : ZMod m) = -1 := by
    have := congrArg (ZMod.castHom hm (ZMod m)) hp
    rwa [map_natCast, map_neg, map_one] at this
  have h2 := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at h2
  exact hd (x : ZMod m) (y : ZMod m) (by rw [← h2, h1])

end OMA.P258252

open OMA.P258252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp, hpm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 35112) (a := -1) isUnit_one.neg N
  obtain ⟨d, hd, x, y, hxy⟩ := hN p hp hpN
  have key : ∀ d ∈ OMA.S_mo_258252.idoneal65, ∀ x y : ℤ, (p : ℤ) ≠ x ^ 2 + (d : ℤ) * y ^ 2 := by
    simp only [OMA.S_mo_258252.idoneal65, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    and_intros
    all_goals first
      | exact bad 4 (by norm_num) _ (by decide) p hpm
      | exact bad 8 (by norm_num) _ (by decide) p hpm
      | exact bad 3 (by norm_num) _ (by decide) p hpm
      | exact bad 7 (by norm_num) _ (by decide) p hpm
      | exact bad 11 (by norm_num) _ (by decide) p hpm
      | exact bad 19 (by norm_num) _ (by decide) p hpm
  exact key d hd x y hxy
