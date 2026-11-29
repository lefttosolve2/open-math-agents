import OMAStatements.S_oeis_a306440

-- Problem: A306440, the number of ways of writing 2n as (p - 1)(q - 1) with primes p < q, is unbounded under Dickson.
-- Credit: @ReSparkOS
-- Take the 2B + 2 forms 2^j x + 1. At x = 0 every form equals 1, so no prime divides their product and Dickson's
-- conjecture gives some x >= 1 with every 2^j x + 1 prime. For n = 4^B x^2 the B pairs
-- (2^(i+1) x + 1, 2^(2B-i) x + 1), i < B, are distinct, increasing, and have (p - 1)(q - 1) = 2^(2B+1) x^2 = 2n.

namespace OMA.A306440Proof

theorem pair_mem (B x i : ℕ) (hx : 1 ≤ x) (hi : i < B)
    (hp : (2 ^ (i + 1) * x + 1).Prime) (hq : (2 ^ (2 * B - i) * x + 1).Prime) :
    (2 ^ (i + 1) * x + 1, 2 ^ (2 * B - i) * x + 1) ∈
      (Finset.range (2 * (2 ^ (2 * B) * x ^ 2) + 2) ×ˢ Finset.range (2 * (2 ^ (2 * B) * x ^ 2) + 2)).filter
        (fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
          (pq.1 - 1) * (pq.2 - 1) = 2 * (2 ^ (2 * B) * x ^ 2)) := by
  have e1 : i + 1 ≤ 2 * B := by omega
  have e2 : 2 * B - i ≤ 2 * B := by omega
  have e3 : i + 1 < 2 * B - i := by omega
  have p1 : 2 ^ (i + 1) ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by norm_num) e1
  have p2 : 2 ^ (2 * B - i) ≤ 2 ^ (2 * B) := Nat.pow_le_pow_right (by norm_num) e2
  have p3 : 2 ^ (i + 1) < 2 ^ (2 * B - i) := Nat.pow_lt_pow_right (by norm_num) e3
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hpos : 0 < 2 ^ (2 * B) := by positivity
  have b1 : 2 ^ (i + 1) * x + 1 < 2 * (2 ^ (2 * B) * x ^ 2) + 2 := by
    have : 2 ^ (i + 1) * x ≤ 2 ^ (2 * B) * x ^ 2 :=
      le_trans (Nat.mul_le_mul_right x p1) (Nat.mul_le_mul_left _ hxx)
    omega
  have b2 : 2 ^ (2 * B - i) * x + 1 < 2 * (2 ^ (2 * B) * x ^ 2) + 2 := by
    have : 2 ^ (2 * B - i) * x ≤ 2 ^ (2 * B) * x ^ 2 :=
      le_trans (Nat.mul_le_mul_right x p2) (Nat.mul_le_mul_left _ hxx)
    omega
  have lt : 2 ^ (i + 1) * x + 1 < 2 ^ (2 * B - i) * x + 1 := by
    have := Nat.mul_lt_mul_of_pos_right p3 (show 0 < x by omega)
    omega
  have prod : (2 ^ (i + 1) * x + 1 - 1) * (2 ^ (2 * B - i) * x + 1 - 1) = 2 * (2 ^ (2 * B) * x ^ 2) := by
    have ee : (i + 1) + (2 * B - i) = 2 * B + 1 := by omega
    simp only [Nat.add_sub_cancel]
    calc 2 ^ (i + 1) * x * (2 ^ (2 * B - i) * x) = 2 ^ ((i + 1) + (2 * B - i)) * x ^ 2 := by
          rw [pow_add]; ring
      _ = 2 * (2 ^ (2 * B) * x ^ 2) := by rw [ee, pow_succ]; ring
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨⟨b1, b2⟩, hp, hq, lt, prod⟩

end OMA.A306440Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306440.main := by
  intro hD B
  have hinf := hD (2 * B + 2) (fun j => 2 ^ (j : ℕ)) (fun _ => 1) (fun j => by positivity)
    (fun p hp => ⟨0, by simp [Nat.dvd_one, hp.ne_one]⟩)
  obtain ⟨x, hx, hx1⟩ := hinf.exists_gt 0
  have hprime : ∀ j : ℕ, j < 2 * B + 2 → (2 ^ j * x + 1).Prime := fun j hj => hx ⟨j, hj⟩
  refine ⟨2 ^ (2 * B) * x ^ 2, ?_⟩
  unfold OMA.S_oeis_a306440.a
  calc B = (Finset.range B).card := (Finset.card_range B).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun i => (2 ^ (i + 1) * x + 1, 2 ^ (2 * B - i) * x + 1))
      · intro i hi
        have hi' : i < B := Finset.mem_range.mp hi
        exact OMA.A306440Proof.pair_mem B x i hx1 hi' (hprime (i + 1) (by omega)) (hprime (2 * B - i) (by omega))
      · intro i hi j hj hij
        have h1 : 2 ^ (i + 1) * x + 1 = 2 ^ (j + 1) * x + 1 := congrArg Prod.fst hij
        have h2 : 2 ^ (i + 1) = 2 ^ (j + 1) := by
          have : 2 ^ (i + 1) * x = 2 ^ (j + 1) * x := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        have := Nat.pow_right_injective (le_refl 2) h2
        omega
