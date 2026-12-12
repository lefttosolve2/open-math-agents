import OMAReductions.R_oeis_a196778_R1

-- Reduction oeis-a196778.R1.H2.R1 of step oeis-a196778.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a196778_R1_H2_R1

-- Repeated-squaring and Lucas certificate approach as in @shayan621993's finite sibling.
private def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let b := pm m a f (e / 2)
      if e % 2 = 1 then (b * b % m) * a % m else b * b % m

private theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst e; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

private def valid (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 130) && (pm p a 130 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 130 ((p - 1) / x.1) != 1)

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private theorem certify (p a : ℕ) (xs : List (ℕ × ℕ)) (h : valid p a xs = true)
    (hprime : ∀ q ∈ xs.map Prod.fst, q.Prime) : p.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 130 _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxprime := hprime _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 130 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
    exact hall x hx

/-- All remaining prime candidates have positive k and at least one negative sign. -/
private def Candidates (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (s = -1 ∨ t = -1) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) = 4 ^ n + s * 4 ^ k + t

private theorem candidate_iff {n : ℕ} (hn : 2 ≤ n) : Candidates n ↔
    (∃ k : ℕ, k < n ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) = 4 ^ n + s * 4 ^ k + t) := by
  constructor
  · rintro ⟨k, _, hk, s, t, hs, ht, _, p, hp, he⟩
    exact ⟨k, hk, s, t, hs, ht, p, hp, he⟩
  · rintro ⟨k, hk, s, t, hs, ht, p, hp, he⟩
    have hn4 : (16 : ℤ) ≤ 4 ^ n := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0 < (4 : ℕ) by decide) hn)
    have hpos : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      have hn0 : (4 : ZMod 2) ^ n = 0 := by
        rw [show (4 : ZMod 2) = 0 by decide, zero_pow (by omega : n ≠ 0)]
      have hz : (p : ZMod 2) = 0 := by
        have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) he
        push_cast at hcast
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
          simpa [hk0, hn0, show (-1 : ZMod 2) = 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide] using hcast
      have hdInt : (2 : ℤ) ∣ (p : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 2).mp (by simpa using hz)
      have hd : 2 ∣ p := by exact_mod_cast hdInt
      have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      rw [hk0, pow_zero] at he
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    have hneg : s = -1 ∨ t = -1 := by
      rcases hs with rfl | h <;> rcases ht with rfl | h'
      · exfalso
        have hcast := congrArg (fun z : ℤ => (z : ZMod 3)) he
        push_cast at hcast
        have hz : (p : ZMod 3) = 0 := by
          simpa [show (4 : ZMod 3) = 1 by decide, show (1 : ZMod 3) + 1 + 1 = 0 by decide] using hcast
        have hdInt : (3 : ℤ) ∣ (p : ℤ) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) 3).mp (by simpa using hz)
        have hd : 3 ∣ p := by exact_mod_cast hdInt
        have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
        have hkpos : (0 : ℤ) < 4 ^ k := by positivity
        omega
      · exact Or.inr h'
      · exact Or.inl h
      · exact Or.inl h
    exact ⟨k, hpos, hk, s, t, hs, ht, hneg, p, hp, he⟩

private theorem prime_33749 : Nat.Prime 33749 := by
  apply certify 33749 2 [(2, 2), (11, 1), (13, 1), (59, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_24809 : Nat.Prime 24809 := by
  apply certify 24809 6 [(2, 3), (7, 1), (443, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2426434371019 : Nat.Prime 2426434371019 := by
  apply certify 2426434371019 3 [(2, 1), (3, 2), (7, 1), (23, 1), (33749, 1), (24809, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_33749
  · exact prime_24809

private theorem prime_4611686018427453439 : Nat.Prime 4611686018427453439 := by
  apply certify 4611686018427453439 3 [(2, 1), (3, 2), (11, 1), (29, 1), (331, 1), (2426434371019, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2426434371019

private theorem prime_1913 : Nat.Prime 1913 := by
  apply certify 1913 3 [(2, 3), (239, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_4817 : Nat.Prime 4817 := by
  apply certify 4817 3 [(2, 4), (7, 1), (43, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_16561424618041 : Nat.Prime 16561424618041 := by
  apply certify 16561424618041 22 [(2, 3), (3, 1), (5, 1), (17, 1), (881, 1), (1913, 1), (4817, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1913
  · exact prime_4817

private theorem prime_18446744073709551359 : Nat.Prime 18446744073709551359 := by
  apply certify 18446744073709551359 7 [(2, 1), (11, 1), (197, 1), (257, 1), (16561424618041, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_16561424618041

private theorem prime_239831 : Nat.Prime 239831 := by
  apply certify 239831 7 [(2, 1), (5, 1), (29, 1), (827, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_6949 : Nat.Prime 6949 := by
  apply certify 6949 2 [(2, 2), (3, 2), (193, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_392503 : Nat.Prime 392503 := by
  apply certify 392503 3 [(2, 1), (3, 1), (11, 1), (19, 1), (313, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_117750901 : Nat.Prime 117750901 := by
  apply certify 117750901 2 [(2, 2), (3, 1), (5, 2), (392503, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_392503

private theorem prime_3273004044197 : Nat.Prime 3273004044197 := by
  apply certify 3273004044197 2 [(2, 2), (6949, 1), (117750901, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact prime_6949
  · exact prime_117750901

private theorem prime_73786976294838206459 : Nat.Prime 73786976294838206459 := by
  apply certify 73786976294838206459 2 [(2, 1), (47, 1), (239831, 1), (3273004044197, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_239831
  · exact prime_3273004044197

private theorem prime_295147905179351777281 : Nat.Prime 295147905179351777281 := by
  apply certify 295147905179351777281 23 [(2, 20), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (241, 1), (257, 1), (673, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_3067 : Nat.Prime 3067 := by
  apply certify 3067 2 [(2, 1), (3, 1), (7, 1), (73, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_177887 : Nat.Prime 177887 := by
  apply certify 177887 5 [(2, 1), (29, 1), (3067, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_3067

private theorem prime_3461 : Nat.Prime 3461 := by
  apply certify 3461 2 [(2, 2), (5, 1), (173, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_46183 : Nat.Prime 46183 := by
  apply certify 46183 3 [(2, 1), (3, 1), (43, 1), (179, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_184733 : Nat.Prime 184733 := by
  apply certify 184733 2 [(2, 2), (46183, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_46183

private theorem prime_317123012849 : Nat.Prime 317123012849 := by
  apply certify 317123012849 3 [(2, 4), (31, 1), (3461, 1), (184733, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_3461
  · exact prime_184733

private theorem prime_3318375206451937 : Nat.Prime 3318375206451937 := by
  apply certify 3318375206451937 10 [(2, 5), (3, 1), (109, 1), (317123012849, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_317123012849

private theorem prime_1180591620700231434239 : Nat.Prime 1180591620700231434239 := by
  apply certify 1180591620700231434239 23 [(2, 1), (177887, 1), (3318375206451937, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact prime_177887
  · exact prime_3318375206451937

private theorem prime_60594931 : Nat.Prime 60594931 := by
  apply certify 60594931 10 [(2, 1), (3, 2), (5, 1), (11, 1), (97, 1), (631, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2399 : Nat.Prime 2399 := by
  apply certify 2399 11 [(2, 1), (11, 1), (109, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_4799 : Nat.Prime 4799 := by
  apply certify 4799 7 [(2, 1), (2399, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_2399

private theorem prime_156089 : Nat.Prime 156089 := by
  apply certify 156089 3 [(2, 3), (109, 1), (179, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_541316653 : Nat.Prime 541316653 := by
  apply certify 541316653 2 [(2, 2), (3, 1), (17, 2), (156089, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_156089

private theorem prime_4722366482869645213711 : Nat.Prime 4722366482869645213711 := by
  apply certify 4722366482869645213711 6 [(2, 1), (3, 1), (5, 1), (60594931, 1), (4799, 1), (541316653, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_60594931
  · exact prime_4799
  · exact prime_541316653

private theorem prime_34763 : Nat.Prime 34763 := by
  apply certify 34763 2 [(2, 1), (7, 1), (13, 1), (191, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2699 : Nat.Prime 2699 := by
  apply certify 2699 2 [(2, 1), (19, 1), (71, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5399 : Nat.Prime 5399 := by
  apply certify 5399 7 [(2, 1), (2699, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_2699

private theorem prime_3378337867 : Nat.Prime 3378337867 := by
  apply certify 3378337867 3 [(2, 1), (3, 2), (34763, 1), (5399, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_34763
  · exact prime_5399

private theorem prime_8006660744791 : Nat.Prime 8006660744791 := by
  apply certify 8006660744791 6 [(2, 1), (3, 1), (5, 1), (79, 1), (3378337867, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_3378337867

private theorem prime_5428515984968299 : Nat.Prime 5428515984968299 := by
  apply certify 5428515984968299 2 [(2, 1), (3, 1), (113, 1), (8006660744791, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_8006660744791

private theorem prime_18889465931478580854527 : Nat.Prime 18889465931478580854527 := by
  apply certify 18889465931478580854527 5 [(2, 1), (11, 1), (277, 1), (571, 1), (5428515984968299, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5428515984968299

private theorem prime_1087 : Nat.Prime 1087 := by
  apply certify 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_19919 : Nat.Prime 19919 := by
  apply certify 19919 7 [(2, 1), (23, 1), (433, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_956113 : Nat.Prime 956113 := by
  apply certify 956113 5 [(2, 4), (3, 1), (19919, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_19919

private theorem prime_214974359147 : Nat.Prime 214974359147 := by
  apply certify 214974359147 2 [(2, 1), (17, 2), (389, 1), (956113, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_956113

private theorem prime_15908102576879 : Nat.Prime 15908102576879 := by
  apply certify 15908102576879 7 [(2, 1), (37, 1), (214974359147, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_214974359147

private theorem prime_518763225032024191 : Nat.Prime 518763225032024191 := by
  apply certify 518763225032024191 3 [(2, 1), (3, 1), (5, 1), (1087, 1), (15908102576879, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1087
  · exact prime_15908102576879

private theorem prime_75557863725914323419151 : Nat.Prime 75557863725914323419151 := by
  apply certify 75557863725914323419151 3 [(2, 1), (3, 1), (5, 2), (971, 1), (518763225032024191, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_518763225032024191

private theorem prime_5419 : Nat.Prime 5419 := by
  apply certify 5419 3 [(2, 1), (3, 2), (7, 1), (43, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5338721 : Nat.Prime 5338721 := by
  apply certify 5338721 3 [(2, 5), (5, 1), (61, 1), (547, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_8353 : Nat.Prime 8353 := by
  apply certify 8353 5 [(2, 5), (3, 2), (29, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_33413 : Nat.Prime 33413 := by
  apply certify 33413 2 [(2, 2), (8353, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_8353

private theorem prime_6553 : Nat.Prime 6553 := by
  apply certify 6553 10 [(2, 3), (3, 2), (7, 1), (13, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_26054729 : Nat.Prime 26054729 := by
  apply certify 26054729 3 [(2, 3), (7, 1), (71, 1), (6553, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_6553

private theorem prime_52109459 : Nat.Prime 52109459 := by
  apply certify 52109459 2 [(2, 1), (26054729, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_26054729

private theorem prime_302231454903657293676799 : Nat.Prime 302231454903657293676799 := by
  apply certify 302231454903657293676799 7 [(2, 1), (3, 1), (5419, 1), (5338721, 1), (33413, 1), (52109459, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5419
  · exact prime_5338721
  · exact prime_33413
  · exact prime_52109459

private theorem prime_65537 : Nat.Prime 65537 := by
  apply certify 65537 3 [(2, 16)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst q
  exact (by decide +kernel)

private theorem prime_1208925819333154197995521 : Nat.Prime 1208925819333154197995521 := by
  apply certify 1208925819333154197995521 11 [(2, 48), (3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_65537

private theorem prime_4835703278457417187196929 : Nat.Prime 4835703278457417187196929 := by
  apply certify 4835703278457417187196929 13 [(2, 40), (3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5419

private theorem prime_7351 : Nat.Prime 7351 := by
  apply certify 7351 6 [(2, 1), (3, 1), (5, 2), (7, 2)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5557 : Nat.Prime 5557 := by
  apply certify 5557 2 [(2, 2), (3, 1), (463, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_23971 : Nat.Prime 23971 := by
  apply certify 23971 10 [(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_431479 : Nat.Prime 431479 := by
  apply certify 431479 3 [(2, 1), (3, 2), (23971, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_23971

private theorem prime_4019 : Nat.Prime 4019 := by
  apply certify 4019 2 [(2, 1), (7, 2), (41, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_11430037 : Nat.Prime 11430037 := by
  apply certify 11430037 2 [(2, 2), (3, 2), (79, 1), (4019, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_4019

private theorem prime_20883470247902851783 : Nat.Prime 20883470247902851783 := by
  apply certify 20883470247902851783 3 [(2, 1), (3, 1), (127, 1), (5557, 1), (431479, 1), (11430037, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5557
  · exact prime_431479
  · exact prime_11430037

private theorem prime_19342813113834066795560959 : Nat.Prime 19342813113834066795560959 := by
  apply certify 19342813113834066795560959 3 [(2, 1), (3, 2), (7, 1), (7351, 1), (20883470247902851783, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_7351
  · exact prime_20883470247902851783

private theorem prime_171251 : Nat.Prime 171251 := by
  apply certify 171251 2 [(2, 1), (5, 4), (137, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_12601 : Nat.Prime 12601 := by
  apply certify 12601 11 [(2, 3), (3, 2), (5, 2), (7, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_4233937 : Nat.Prime 4233937 := by
  apply certify 4233937 5 [(2, 4), (3, 1), (7, 1), (12601, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_12601

private theorem prime_60427 : Nat.Prime 60427 := by
  apply certify 60427 3 [(2, 1), (3, 4), (373, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2175373 : Nat.Prime 2175373 := by
  apply certify 2175373 2 [(2, 2), (3, 2), (60427, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_60427

private theorem prime_8701493 : Nat.Prime 8701493 := by
  apply certify 8701493 2 [(2, 2), (2175373, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_2175373

private theorem prime_404201752837 : Nat.Prime 404201752837 := by
  apply certify 404201752837 14 [(2, 2), (3, 1), (7, 2), (79, 1), (8701493, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_8701493

private theorem prime_1616807011349 : Nat.Prime 1616807011349 := by
  apply certify 1616807011349 2 [(2, 2), (404201752837, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_404201752837

private theorem prime_77371252455336267181199359 : Nat.Prime 77371252455336267181199359 := by
  apply certify 77371252455336267181199359 7 [(2, 1), (3, 1), (11, 1), (171251, 1), (4233937, 1), (1616807011349, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_171251
  · exact prime_4233937
  · exact prime_1616807011349

private theorem prime_309484936034368773886574593 : Nat.Prime 309484936034368773886574593 := by
  apply certify 309484936034368773886574593 10 [(2, 66), (3, 1), (23, 1), (89, 1), (683, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1103 : Nat.Prime 1103 := by
  apply certify 1103 5 [(2, 1), (19, 1), (29, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2089 : Nat.Prime 2089 := by
  apply certify 2089 7 [(2, 3), (3, 2), (29, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2179 : Nat.Prime 2179 := by
  apply certify 2179 7 [(2, 1), (3, 2), (11, 2)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_3033169 : Nat.Prime 3033169 := by
  apply certify 3033169 7 [(2, 4), (3, 1), (29, 1), (2179, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2179

private theorem prime_1237940039285380270604156929 : Nat.Prime 1237940039285380270604156929 := by
  apply certify 1237940039285380270604156929 19 [(2, 32), (3, 1), (59, 1), (233, 1), (1103, 1), (2089, 1), (3033169, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1103
  · exact prime_2089
  · exact prime_3033169

private theorem prime_8731 : Nat.Prime 8731 := by
  apply certify 8731 2 [(2, 1), (3, 2), (5, 1), (97, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5081 : Nat.Prime 5081 := by
  apply certify 5081 3 [(2, 3), (5, 1), (127, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_335347 : Nat.Prime 335347 := by
  apply certify 335347 2 [(2, 1), (3, 1), (11, 1), (5081, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5081

private theorem prime_4447 : Nat.Prime 4447 := by
  apply certify 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2707 : Nat.Prime 2707 := by
  apply certify 2707 2 [(2, 1), (3, 1), (11, 1), (41, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_3353675231 : Nat.Prime 3353675231 := by
  apply certify 3353675231 7 [(2, 1), (5, 1), (229, 1), (541, 1), (2707, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2707

private theorem prime_24160345878656341 : Nat.Prime 24160345878656341 := by
  apply certify 24160345878656341 2 [(2, 2), (3, 4), (5, 1), (4447, 1), (3353675231, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_4447
  · exact prime_3353675231

private theorem prime_4951760157141521099592302591 : Nat.Prime 4951760157141521099592302591 := by
  apply certify 4951760157141521099592302591 13 [(2, 1), (5, 1), (7, 1), (8731, 1), (335347, 1), (24160345878656341, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_8731
  · exact prime_335347
  · exact prime_24160345878656341

private theorem prime_2593 : Nat.Prime 2593 := by
  apply certify 2593 7 [(2, 5), (3, 4)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_155581 : Nat.Prime 155581 := by
  apply certify 155581 6 [(2, 2), (3, 1), (5, 1), (2593, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2593

private theorem prime_1483 : Nat.Prime 1483 := by
  apply certify 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_413141 : Nat.Prime 413141 := by
  apply certify 413141 3 [(2, 2), (5, 1), (7, 1), (13, 1), (227, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_148730761 : Nat.Prime 148730761 := by
  apply certify 148730761 31 [(2, 3), (3, 2), (5, 1), (413141, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_413141

private theorem prime_6246691963 : Nat.Prime 6246691963 := by
  apply certify 6246691963 7 [(2, 1), (3, 1), (7, 1), (148730761, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_148730761

private theorem prime_264957899748706583 : Nat.Prime 264957899748706583 := by
  apply certify 264957899748706583 5 [(2, 1), (11, 1), (17, 1), (19, 1), (47, 1), (127, 1), (6246691963, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_6246691963

private theorem prime_785865130654663725179 : Nat.Prime 785865130654663725179 := by
  apply certify 785865130654663725179 2 [(2, 1), (1483, 1), (264957899748706583, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact prime_1483
  · exact prime_264957899748706583

private theorem prime_19807040628566084398385987839 : Nat.Prime 19807040628566084398385987839 := by
  apply certify 19807040628566084398385987839 3 [(2, 1), (3, 4), (155581, 1), (785865130654663725179, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_155581
  · exact prime_785865130654663725179

private theorem prime_12459749 : Nat.Prime 12459749 := by
  apply certify 12459749 2 [(2, 2), (7, 1), (479, 1), (929, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_23473 : Nat.Prime 23473 := by
  apply certify 23473 5 [(2, 4), (3, 2), (163, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_492083 : Nat.Prime 492083 := by
  apply certify 492083 2 [(2, 1), (17, 1), (41, 1), (353, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_9841661 : Nat.Prime 9841661 := by
  apply certify 9841661 2 [(2, 2), (5, 1), (492083, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_492083

private theorem prime_2614146600717349 : Nat.Prime 2614146600717349 := by
  apply certify 2614146600717349 2 [(2, 2), (3, 1), (23, 1), (41, 1), (23473, 1), (9841661, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_23473
  · exact prime_9841661

private theorem prime_79228162514264337593543954431 : Nat.Prime 79228162514264337593543954431 := by
  apply certify 79228162514264337593543954431 3 [(2, 1), (3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (12459749, 1), (2614146600717349, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_12459749
  · exact prime_2614146600717349

private theorem prime_106331 : Nat.Prime 106331 := by
  apply certify 106331 7 [(2, 1), (5, 1), (7, 3), (31, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1913959 : Nat.Prime 1913959 := by
  apply certify 1913959 6 [(2, 1), (3, 2), (106331, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_106331

private theorem prime_99525869 : Nat.Prime 99525869 := by
  apply certify 99525869 2 [(2, 2), (13, 1), (1913959, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1913959

private theorem prime_70729 : Nat.Prime 70729 := by
  apply certify 70729 22 [(2, 3), (3, 1), (7, 1), (421, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_111893279 : Nat.Prime 111893279 := by
  apply certify 111893279 7 [(2, 1), (7, 1), (113, 1), (70729, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_70729

private theorem prime_267197793453631 : Nat.Prime 267197793453631 := by
  apply certify 267197793453631 3 [(2, 1), (3, 2), (5, 1), (13, 2), (157, 1), (111893279, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_111893279

private theorem prime_83795365609406310649 : Nat.Prime 83795365609406310649 := by
  apply certify 83795365609406310649 7 [(2, 3), (3, 1), (73, 1), (179, 1), (267197793453631, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_267197793453631

private theorem prime_316912650057057350374175801279 : Nat.Prime 316912650057057350374175801279 := by
  apply certify 316912650057057350374175801279 7 [(2, 1), (19, 1), (99525869, 1), (83795365609406310649, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_99525869
  · exact prime_83795365609406310649

private theorem prime_1321 : Nat.Prime 1321 := by
  apply certify 1321 13 [(2, 3), (3, 1), (5, 1), (11, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1267650600228229400397191577601 : Nat.Prime 1267650600228229400397191577601 := by
  apply certify 1267650600228229400397191577601 57 [(2, 40), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1321

private theorem prime_11257 : Nat.Prime 11257 := by
  apply certify 11257 10 [(2, 3), (3, 1), (7, 1), (67, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5591 : Nat.Prime 5591 := by
  apply certify 5591 11 [(2, 1), (5, 1), (13, 1), (43, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_131071 : Nat.Prime 131071 := by
  apply certify 131071 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_43691 : Nat.Prime 43691 := by
  apply certify 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5070602400617769700807459995649 : Nat.Prime 5070602400617769700807459995649 := by
  apply certify 5070602400617769700807459995649 7 [(2, 68), (3, 1), (131071, 1), (43691, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_131071
  · exact prime_43691

private theorem prime_20282409603651670406355065241601 : Nat.Prime 20282409603651670406355065241601 := by
  apply certify 20282409603651670406355065241601 47 [(2, 44), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1321

private theorem prime_2113 : Nat.Prime 2113 := by
  apply certify 2113 5 [(2, 6), (3, 1), (11, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1451 : Nat.Prime 1451 := by
  apply certify 1451 2 [(2, 1), (5, 2), (29, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_8707 : Nat.Prime 8707 := by
  apply certify 8707 5 [(2, 1), (3, 1), (1451, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1451

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply certify 2931542417 3 [(2, 4), (11, 1), (1913, 1), (8707, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1913
  · exact prime_8707

private theorem prime_81129638414606681695789004881921 : Nat.Prime 81129638414606681695789004881921 := by
  apply certify 81129638414606681695789004881921 11 [(2, 18), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2113
  · exact prime_2931542417

private theorem prime_324518553658426725657256113733633 : Nat.Prime 324518553658426725657256113733633 := by
  apply certify 324518553658426725657256113733633 10 [(2, 50), (3, 1), (59, 1), (233, 1), (1103, 1), (2089, 1), (3033169, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1103
  · exact prime_2089
  · exact prime_3033169

private theorem prime_5021 : Nat.Prime 5021 := by
  apply certify 5021 3 [(2, 2), (5, 1), (251, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_391639 : Nat.Prime 391639 := by
  apply certify 391639 6 [(2, 1), (3, 1), (13, 1), (5021, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5021

private theorem prime_3821 : Nat.Prime 3821 := by
  apply certify 3821 3 [(2, 2), (5, 1), (191, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_6361 : Nat.Prime 6361 := by
  apply certify 6361 19 [(2, 3), (3, 1), (5, 1), (53, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_63611 : Nat.Prime 63611 := by
  apply certify 63611 2 [(2, 1), (5, 1), (6361, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_6361

private theorem prime_1559 : Nat.Prime 1559 := by
  apply certify 1559 19 [(2, 1), (19, 1), (41, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2851 : Nat.Prime 2851 := by
  apply certify 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_17107 : Nat.Prime 17107 := by
  apply certify 17107 3 [(2, 1), (3, 1), (2851, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2851

private theorem prime_22907 : Nat.Prime 22907 := by
  apply certify 22907 5 [(2, 1), (13, 1), (881, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_9613 : Nat.Prime 9613 := by
  apply certify 9613 2 [(2, 2), (3, 3), (89, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_38453 : Nat.Prime 38453 := by
  apply certify 38453 2 [(2, 2), (9613, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_9613

private theorem prime_76907 : Nat.Prime 76907 := by
  apply certify 76907 2 [(2, 1), (38453, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_38453

private theorem prime_72101 : Nat.Prime 72101 := by
  apply certify 72101 2 [(2, 2), (5, 2), (7, 1), (103, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_15718019 : Nat.Prime 15718019 := by
  apply certify 15718019 2 [(2, 1), (109, 1), (72101, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_72101

private theorem prime_498430260314033959 : Nat.Prime 498430260314033959 := by
  apply certify 498430260314033959 6 [(2, 1), (3, 2), (22907, 1), (76907, 1), (15718019, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_22907
  · exact prime_76907
  · exact prime_15718019

private theorem prime_100682912583434859719 : Nat.Prime 100682912583434859719 := by
  apply certify 100682912583434859719 13 [(2, 1), (101, 1), (498430260314033959, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_498430260314033959

private theorem prime_201365825166869719439 : Nat.Prime 201365825166869719439 := by
  apply certify 201365825166869719439 13 [(2, 1), (100682912583434859719, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_100682912583434859719

private theorem prime_402731650333739438879 : Nat.Prime 402731650333739438879 := by
  apply certify 402731650333739438879 13 [(2, 1), (201365825166869719439, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_201365825166869719439

private theorem prime_1281492111361958894512979 : Nat.Prime 1281492111361958894512979 := by
  apply certify 1281492111361958894512979 2 [(2, 1), (37, 1), (43, 1), (402731650333739438879, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_402731650333739438879

private theorem prime_2562984222723917789025959 : Nat.Prime 2562984222723917789025959 := by
  apply certify 2562984222723917789025959 7 [(2, 1), (1281492111361958894512979, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_1281492111361958894512979

private theorem prime_1298074214331475452228966788628479 : Nat.Prime 1298074214331475452228966788628479 := by
  apply certify 1298074214331475452228966788628479 7 [(2, 1), (113, 1), (131, 1), (17107, 1), (2562984222723917789025959, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_17107
  · exact prime_2562984222723917789025959

private theorem prime_49559 : Nat.Prime 49559 := by
  apply certify 49559 11 [(2, 1), (71, 1), (349, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_678731 : Nat.Prime 678731 := by
  apply certify 678731 2 [(2, 1), (5, 1), (13, 1), (23, 1), (227, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1289 : Nat.Prime 1289 := by
  apply certify 1289 6 [(2, 3), (7, 1), (23, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_932081 : Nat.Prime 932081 := by
  apply certify 932081 3 [(2, 4), (5, 1), (61, 1), (191, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_5592487 : Nat.Prime 5592487 := by
  apply certify 5592487 3 [(2, 1), (3, 1), (932081, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_932081

private theorem prime_14417431487 : Nat.Prime 14417431487 := by
  apply certify 14417431487 5 [(2, 1), (1289, 1), (5592487, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact prime_1289
  · exact prime_5592487

private theorem prime_27157897400961259986089 : Nat.Prime 27157897400961259986089 := by
  apply certify 27157897400961259986089 3 [(2, 3), (7, 1), (49559, 1), (678731, 1), (14417431487, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_49559
  · exact prime_678731
  · exact prime_14417431487

private theorem prime_1852385865924765621131158513 : Nat.Prime 1852385865924765621131158513 := by
  apply certify 1852385865924765621131158513 5 [(2, 4), (3, 1), (7, 2), (29, 1), (27157897400961259986089, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_27157897400961259986089

private theorem prime_66685891173291562360721706469 : Nat.Prime 66685891173291562360721706469 := by
  apply certify 66685891173291562360721706469 2 [(2, 2), (3, 2), (1852385865924765621131158513, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1852385865924765621131158513

private theorem prime_5192296858534827628530513509089279 : Nat.Prime 5192296858534827628530513509089279 := by
  apply certify 5192296858534827628530513509089279 6 [(2, 1), (3, 1), (19, 1), (683, 1), (66685891173291562360721706469, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_66685891173291562360721706469

private theorem prime_67409 : Nat.Prime 67409 := by
  apply certify 67409 3 [(2, 4), (11, 1), (383, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_26029 : Nat.Prime 26029 := by
  apply certify 26029 6 [(2, 2), (3, 3), (241, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_22291 : Nat.Prime 22291 := by
  apply certify 22291 3 [(2, 1), (3, 1), (5, 1), (743, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2674921 : Nat.Prime 2674921 := by
  apply certify 2674921 11 [(2, 3), (3, 1), (5, 1), (22291, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_22291

private theorem prime_24391 : Nat.Prime 24391 := by
  apply certify 24391 3 [(2, 1), (3, 2), (5, 1), (271, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_262657 : Nat.Prime 262657 := by
  apply certify 262657 5 [(2, 9), (3, 3), (19, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_87211 : Nat.Prime 87211 := by
  apply certify 87211 13 [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_20769187434139309361200480710033409 : Nat.Prime 20769187434139309361200480710033409 := by
  apply certify 20769187434139309361200480710033409 34 [(2, 60), (3, 4), (7, 1), (19, 1), (73, 1), (262657, 1), (87211, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_262657
  · exact prime_87211

private theorem prime_83056467326953590386063994016235521 : Nat.Prime 83056467326953590386063994016235521 := by
  apply certify 83056467326953590386063994016235521 23 [(2, 104), (3, 2), (5, 1), (7, 1), (13, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_332306998946228967937721388918374401 : Nat.Prime 332306998946228967937721388918374401 := by
  apply certify 332306998946228967937721388918374401 17 [(2, 58), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1321

private theorem prime_1613 : Nat.Prime 1613 := by
  apply certify 1613 3 [(2, 2), (13, 1), (31, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2731 : Nat.Prime 2731 := by
  apply certify 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_8191 : Nat.Prime 8191 := by
  apply certify 8191 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1329227995784915577755901880927518721 : Nat.Prime 1329227995784915577755901880927518721 := by
  apply certify 1329227995784915577755901880927518721 11 [(2, 68), (3, 1), (5, 1), (53, 1), (157, 1), (1613, 1), (2731, 1), (8191, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1613
  · exact prime_2731
  · exact prime_8191

private theorem prime_1879897 : Nat.Prime 1879897 := by
  apply certify 1879897 5 [(2, 3), (3, 1), (29, 1), (37, 1), (73, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1549 : Nat.Prime 1549 := by
  apply certify 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_3259097 : Nat.Prime 3259097 := by
  apply certify 3259097 3 [(2, 3), (263, 1), (1549, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1549

private theorem prime_1453557263 : Nat.Prime 1453557263 := by
  apply certify 1453557263 5 [(2, 1), (223, 1), (3259097, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_3259097

private theorem prime_866320128749 : Nat.Prime 866320128749 := by
  apply certify 866320128749 2 [(2, 2), (149, 1), (1453557263, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1453557263

private theorem prime_194055708839777 : Nat.Prime 194055708839777 := by
  apply certify 194055708839777 3 [(2, 5), (7, 1), (866320128749, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_866320128749

private theorem prime_4380575376528289317731753 : Nat.Prime 4380575376528289317731753 := by
  apply certify 4380575376528289317731753 3 [(2, 3), (19, 1), (79, 1), (1879897, 1), (194055708839777, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1879897
  · exact prime_194055708839777

private theorem prime_1297440698667560637290197228193791 : Nat.Prime 1297440698667560637290197228193791 := by
  apply certify 1297440698667560637290197228193791 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (4380575376528289317731753, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_4380575376528289317731753

private theorem prime_5316911983139663491615228241138155519 : Nat.Prime 5316911983139663491615228241138155519 := by
  apply certify 5316911983139663491615228241138155519 6 [(2, 1), (3, 1), (683, 1), (1297440698667560637290197228193791, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1297440698667560637290197228193791

private theorem prime_958637 : Nat.Prime 958637 := by
  apply certify 958637 2 [(2, 2), (7, 2), (67, 1), (73, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_41051 : Nat.Prime 41051 := by
  apply certify 41051 2 [(2, 1), (5, 2), (821, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_52967 : Nat.Prime 52967 := by
  apply certify 52967 5 [(2, 1), (71, 1), (373, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_216071 : Nat.Prime 216071 := by
  apply certify 216071 7 [(2, 1), (5, 1), (17, 1), (31, 1), (41, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1031 : Nat.Prime 1031 := by
  apply certify 1031 14 [(2, 1), (5, 1), (103, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2063 : Nat.Prime 2063 := by
  apply certify 2063 5 [(2, 1), (1031, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_1031

private theorem prime_4127 : Nat.Prime 4127 := by
  apply certify 4127 5 [(2, 1), (2063, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_2063

private theorem prime_1389282017863562747 : Nat.Prime 1389282017863562747 := by
  apply certify 1389282017863562747 2 [(2, 1), (7, 1), (11, 1), (191, 1), (52967, 1), (216071, 1), (4127, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_52967
  · exact prime_216071
  · exact prime_4127

private theorem prime_8863619273969530325861 : Nat.Prime 8863619273969530325861 := by
  apply certify 8863619273969530325861 15 [(2, 2), (5, 1), (11, 1), (29, 1), (1389282017863562747, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1389282017863562747

private theorem prime_11092649215792137152259360406747 : Nat.Prime 11092649215792137152259360406747 := by
  apply certify 11092649215792137152259360406747 2 [(2, 1), (3, 1), (5081, 1), (41051, 1), (8863619273969530325861, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5081
  · exact prime_41051
  · exact prime_8863619273969530325861

private theorem prime_21267647932558653966460912964485447679 : Nat.Prime 21267647932558653966460912964485447679 := by
  apply certify 21267647932558653966460912964485447679 17 [(2, 1), (958637, 1), (11092649215792137152259360406747, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact prime_958637
  · exact prime_11092649215792137152259360406747

private theorem prime_229153 : Nat.Prime 229153 := by
  apply certify 229153 15 [(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_916613 : Nat.Prime 916613 := by
  apply certify 916613 2 [(2, 2), (229153, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_229153

private theorem prime_30449 : Nat.Prime 30449 := by
  apply certify 30449 3 [(2, 4), (11, 1), (173, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2857 : Nat.Prime 2857 := by
  apply certify 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_28571 : Nat.Prime 28571 := by
  apply certify 28571 2 [(2, 1), (5, 1), (2857, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2857

private theorem prime_1599977 : Nat.Prime 1599977 := by
  apply certify 1599977 3 [(2, 3), (7, 1), (28571, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_28571

private theorem prime_268796137 : Nat.Prime 268796137 := by
  apply certify 268796137 10 [(2, 3), (3, 1), (7, 1), (1599977, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1599977

private theorem prime_106739 : Nat.Prime 106739 := by
  apply certify 106739 2 [(2, 1), (83, 1), (643, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_2159116493 : Nat.Prime 2159116493 := by
  apply certify 2159116493 2 [(2, 2), (13, 1), (389, 1), (106739, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_106739

private theorem prime_77728193749 : Nat.Prime 77728193749 := by
  apply certify 77728193749 2 [(2, 2), (3, 2), (2159116493, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2159116493

private theorem prime_2642758587467 : Nat.Prime 2642758587467 := by
  apply certify 2642758587467 2 [(2, 1), (17, 1), (77728193749, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_77728193749

private theorem prime_21142068699737 : Nat.Prime 21142068699737 := by
  apply certify 21142068699737 3 [(2, 3), (2642758587467, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_2642758587467

private theorem prime_6864950924770925567290553 : Nat.Prime 6864950924770925567290553 := by
  apply certify 6864950924770925567290553 3 [(2, 3), (151, 1), (268796137, 1), (21142068699737, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_268796137
  · exact prime_21142068699737

private theorem prime_1254185344250099475590580289783 : Nat.Prime 1254185344250099475590580289783 := by
  apply certify 1254185344250099475590580289783 11 [(2, 1), (3, 1), (30449, 1), (6864950924770925567290553, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_30449
  · exact prime_6864950924770925567290553

private theorem prime_85070591730234615865843634265756008447 : Nat.Prime 85070591730234615865843634265756008447 := by
  apply certify 85070591730234615865843634265756008447 5 [(2, 1), (37, 1), (916613, 1), (1254185344250099475590580289783, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_916613
  · exact prime_1254185344250099475590580289783

private theorem prime_5851 : Nat.Prime 5851 := by
  apply certify 5851 2 [(2, 1), (3, 2), (5, 2), (13, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_58511 : Nat.Prime 58511 := by
  apply certify 58511 13 [(2, 1), (5, 1), (5851, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_5851

private theorem prime_117023 : Nat.Prime 117023 := by
  apply certify 117023 5 [(2, 1), (58511, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (by decide +kernel)
  · exact prime_58511

private theorem prime_129248627 : Nat.Prime 129248627 := by
  apply certify 129248627 2 [(2, 1), (13, 1), (43, 1), (193, 1), (599, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1282951 : Nat.Prime 1282951 := by
  apply certify 1282951 6 [(2, 1), (3, 2), (5, 2), (2851, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2851

private theorem prime_2347 : Nat.Prime 2347 := by
  apply certify 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem prime_1558409 : Nat.Prime 1558409 := by
  apply certify 1558409 3 [(2, 3), (83, 1), (2347, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_2347

private theorem prime_190125899 : Nat.Prime 190125899 := by
  apply certify 190125899 2 [(2, 1), (61, 1), (1558409, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1558409

private theorem prime_1428896319348485243 : Nat.Prime 1428896319348485243 := by
  apply certify 1428896319348485243 2 [(2, 1), (29, 1), (101, 1), (1282951, 1), (190125899, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1282951
  · exact prime_190125899

private theorem prime_1131685884924000312457 : Nat.Prime 1131685884924000312457 := by
  apply certify 1131685884924000312457 5 [(2, 3), (3, 2), (11, 1), (1428896319348485243, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_1428896319348485243

private theorem prime_290782467481553594988484834119533 : Nat.Prime 290782467481553594988484834119533 := by
  apply certify 290782467481553594988484834119533 2 [(2, 2), (7, 1), (71, 1), (129248627, 1), (1131685884924000312457, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_129248627
  · exact prime_1131685884924000312457

private theorem prime_340282366920938463463374607431701102591 : Nat.Prime 340282366920938463463374607431701102591 := by
  apply certify 340282366920938463463374607431701102591 11 [(2, 1), (5, 1), (117023, 1), (290782467481553594988484834119533, 1)] (by decide +kernel)
  intro q hq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact prime_117023
  · exact prime_290782467481553594988484834119533

private theorem finite_tail (n : ℕ) (hlo : 30 < n) (hhi : n ≤ 64) : Candidates n := by
  interval_cases n
  · exact ⟨8, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      4611686018427453439, prime_4611686018427453439, by norm_num⟩
  · exact ⟨4, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      18446744073709551359, prime_18446744073709551359, by norm_num⟩
  · exact ⟨1, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      73786976294838206459, prime_73786976294838206459, by norm_num⟩
  · exact ⟨10, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      295147905179351777281, prime_295147905179351777281, by norm_num⟩
  · exact ⟨17, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      1180591620700231434239, prime_1180591620700231434239, by norm_num⟩
  · exact ⟨2, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      4722366482869645213711, prime_4722366482869645213711, by norm_num⟩
  · exact ⟨4, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      18889465931478580854527, prime_18889465931478580854527, by norm_num⟩
  · exact ⟨2, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      75557863725914323419151, prime_75557863725914323419151, by norm_num⟩
  · exact ⟨4, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      302231454903657293676799, prime_302231454903657293676799, by norm_num⟩
  · exact ⟨24, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      1208925819333154197995521, prime_1208925819333154197995521, by norm_num⟩
  · exact ⟨20, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      4835703278457417187196929, prime_4835703278457417187196929, by norm_num⟩
  · exact ⟨9, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      19342813113834066795560959, prime_19342813113834066795560959, by norm_num⟩
  · exact ⟨6, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      77371252455336267181199359, prime_77371252455336267181199359, by norm_num⟩
  · exact ⟨33, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      309484936034368773886574593, prime_309484936034368773886574593, by norm_num⟩
  · exact ⟨16, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      1237940039285380270604156929, prime_1237940039285380270604156929, by norm_num⟩
  · exact ⟨11, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      4951760157141521099592302591, prime_4951760157141521099592302591, by norm_num⟩
  · exact ⟨4, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      19807040628566084398385987839, prime_19807040628566084398385987839, by norm_num⟩
  · exact ⟨6, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      79228162514264337593543954431, prime_79228162514264337593543954431, by norm_num⟩
  · exact ⟨3, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      316912650057057350374175801279, prime_316912650057057350374175801279, by norm_num⟩
  · exact ⟨20, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      1267650600228229400397191577601, prime_1267650600228229400397191577601, by norm_num⟩
  · exact ⟨34, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      5070602400617769700807459995649, prime_5070602400617769700807459995649, by norm_num⟩
  · exact ⟨22, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      20282409603651670406355065241601, prime_20282409603651670406355065241601, by norm_num⟩
  · exact ⟨9, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      81129638414606681695789004881921, prime_81129638414606681695789004881921, by norm_num⟩
  · exact ⟨25, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      324518553658426725657256113733633, prime_324518553658426725657256113733633, by norm_num⟩
  · exact ⟨39, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      1298074214331475452228966788628479, prime_1298074214331475452228966788628479, by norm_num⟩
  · exact ⟨17, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      5192296858534827628530513509089279, prime_5192296858534827628530513509089279, by norm_num⟩
  · exact ⟨30, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      20769187434139309361200480710033409, prime_20769187434139309361200480710033409, by norm_num⟩
  · exact ⟨52, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      83056467326953590386063994016235521, prime_83056467326953590386063994016235521, by norm_num⟩
  · exact ⟨29, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      332306998946228967937721388918374401, prime_332306998946228967937721388918374401, by norm_num⟩
  · exact ⟨34, by decide, by decide, -1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      1329227995784915577755901880927518721, prime_1329227995784915577755901880927518721, by norm_num⟩
  · exact ⟨12, by decide, by decide, 1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      5316911983139663491615228241138155519, prime_5316911983139663491615228241138155519, by norm_num⟩
  · exact ⟨8, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      21267647932558653966460912964485447679, prime_21267647932558653966460912964485447679, by norm_num⟩
  · exact ⟨22, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      85070591730234615865843634265756008447, prime_85070591730234615865843634265756008447, by norm_num⟩
  · exact ⟨13, by decide, by decide, -1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      340282366920938463463374607431701102591, prime_340282366920938463463374607431701102591, by norm_num⟩

/-- The even exponents beyond the checked interval. -/
def H1 : Prop := ∀ n : ℕ, 64 < n → Even n → Candidates n

/-- The odd exponents beyond the checked interval. -/
def H2 : Prop := ∀ n : ℕ, 64 < n → Odd n → Candidates n

theorem main : H1 → H2 → OMA.R_oeis_a196778_R1.H2 := by
  intro h₁ h₂ n hn
  apply (candidate_iff (by omega)).mp
  by_cases h : n ≤ 64
  · exact finite_tail n hn h
  · rcases Nat.even_or_odd n with he | ho
    · exact h₁ n (by omega) he
    · exact h₂ n (by omega) ho

end OMA.R_oeis_a196778_R1_H2_R1
