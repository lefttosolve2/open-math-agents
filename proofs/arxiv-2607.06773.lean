import OMAStatements.S_arxiv_2607_06773

namespace OMA.X_arxiv_2607_06773

theorem vsplit (r : ℕ) (hr : 3 ≤ r) (ho : Odd r) :
    padicValNat 2 (r ^ 2 - 1) = padicValNat 2 (r + 1) + padicValNat 2 (r - 1) ∧
      1 ≤ padicValNat 2 (r + 1) := by
  have hsq : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    have := Nat.sq_sub_sq r 1; simpa using this
  refine ⟨by rw [hsq, padicValNat.mul (by omega) (by omega)], ?_⟩
  exact one_le_padicValNat_of_dvd (by omega) (by obtain ⟨j, hj⟩ := ho; omega)

theorem lte (r : ℕ) (hr : 3 ≤ r) (ho : Odd r) (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    padicValNat 2 (r ^ n - 1) + 1 = padicValNat 2 (r ^ 2 - 1) + padicValNat 2 n := by
  have h := padicValNat.pow_two_sub_pow (x := r) (y := 1) (by omega)
    (by obtain ⟨j, hj⟩ := ho; omega) (by obtain ⟨j, hj⟩ := ho; omega) hn he
  rw [one_pow] at h
  rw [(vsplit r hr ho).1]
  omega

theorem divD (k r : ℕ) (hr : 3 ≤ r) (ho : Odd r) (hkv : padicValNat 2 (r ^ 2 - 1) ≤ k)
    (m : ℕ) (hm : 2 ^ k ∣ r ^ m - 1) : 2 ^ (k - padicValNat 2 (r ^ 2 - 1) + 1) ∣ m := by
  set v := padicValNat 2 (r ^ 2 - 1) with hvdef
  obtain ⟨hv, h1⟩ := vsplit r hr ho
  have hne : ∀ j, r ^ j - 1 ≠ 0 → True := fun _ _ => trivial
  have hx : ∀ j, ((r : ZMod (2 ^ k))) ^ j = 1 ↔ 2 ^ k ∣ r ^ j - 1 := by
    intro j
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]
  have hpos : ∀ j, j ≠ 0 → r ^ j - 1 ≠ 0 := fun j hj => by
    have := Nat.one_lt_pow hj (by omega : 1 < r); omega
  have hi : ((r : ZMod (2 ^ k))) ^ (2 ^ (k - v + 1)) = 1 := by
    rw [hx]
    have hl := lte r hr ho (2 ^ (k - v + 1)) (by positivity)
      ((Nat.even_pow' (by omega)).mpr even_two)
    rw [padicValNat.prime_pow] at hl
    rw [padicValNat_dvd_iff_le (hpos _ (by positivity))]
    omega
  have hii : ¬ ((r : ZMod (2 ^ k))) ^ (2 ^ (k - v)) = 1 := by
    rw [hx]
    by_cases hkv' : k = v
    · rw [hkv', Nat.sub_self, pow_zero, pow_one, padicValNat_dvd_iff_le (by omega)]
      omega
    · have hl := lte r hr ho (2 ^ (k - v)) (by positivity)
        ((Nat.even_pow' (by omega)).mpr even_two)
      rw [padicValNat.prime_pow] at hl
      rw [padicValNat_dvd_iff_le (hpos _ (by positivity))]
      omega
  have hord := orderOf_dvd_of_pow_eq_one hi
  obtain ⟨t, ht, hteq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord
  have htv : t = k - v + 1 := by
    by_contra hne'
    apply hii
    rw [← orderOf_dvd_iff_pow_eq_one, hteq]
    exact pow_dvd_pow 2 (by omega)
  rw [← htv, ← hteq]
  exact orderOf_dvd_of_pow_eq_one ((hx m).mpr hm)

end OMA.X_arxiv_2607_06773

open OMA.X_arxiv_2607_06773 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := by
  intro k r ℓ A hk hr ho hℓ
  set v := padicValNat 2 (r ^ 2 - 1) with hvdef
  obtain ⟨hv, h1⟩ := vsplit r hr ho
  by_cases hkv : k < v
  · calc _ ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  replace hkv : v ≤ k := by omega
  set D := 2 ^ (k - v + 1) with hD
  have hDpos : 0 < D := by positivity
  have hDk : 2 ^ k = 2 ^ (v - 1) * D := by rw [hD, ← pow_add]; congr 1; omega
  have key : ∀ n1 ∈ (Finset.range (2 ^ k)).filter (fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]),
      ∀ n2 ∈ (Finset.range (2 ^ k)).filter (fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]),
      n1 ≤ n2 → n1 % D = n2 % D := by
    intro n1 hn1 n2 hn2 hle
    simp only [Finset.mem_filter] at hn1 hn2
    have hd := (hn1.2.trans hn2.2.symm).dvd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : ℓ * (r : ℤ) ^ (n1 + d) - ℓ * (r : ℤ) ^ n1 = ((r : ℤ) ^ d - 1) * (ℓ * (r : ℤ) ^ n1) := by
      ring
    rw [e] at hd
    have hco : IsCoprime ((2 : ℤ) ^ k) (ℓ * (r : ℤ) ^ n1) := by
      apply IsCoprime.pow_left
      apply IsCoprime.mul_right (Int.isCoprime_two_left.mpr hℓ)
      apply IsCoprime.pow_right
      exact Int.isCoprime_two_left.mpr (by exact_mod_cast ho)
    have hd2 := hco.dvd_of_dvd_mul_right hd
    have hle1 : 1 ≤ r ^ d := Nat.one_le_pow _ _ (by omega)
    have hn : 2 ^ k ∣ r ^ d - 1 := by
      have : ((2 ^ k : ℕ) : ℤ) ∣ ((r ^ d - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle1]; push_cast; exact hd2
      exact Int.natCast_dvd_natCast.mp this
    have hDd := divD k r hr ho hkv d hn
    rw [← hD] at hDd
    obtain ⟨q, hq⟩ := hDd
    rw [hq, Nat.add_mul_mod_self_left]
  calc _ ≤ (Finset.range (2 ^ (v - 1))).card := by
        apply Finset.card_le_card_of_injOn (fun n => n / D)
        · intro n hn
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hDpos, ← hDk]; exact hn.1
        · intro n1 hn1 n2 hn2 heq
          simp only at heq
          have hm : n1 % D = n2 % D := by
            rcases le_total n1 n2 with h | h
            · exact key n1 hn1 n2 hn2 h
            · exact (key n2 hn2 n1 hn1 h).symm
          rw [← Nat.div_add_mod n1 D, ← Nat.div_add_mod n2 D, heq, hm]
    _ = 2 ^ (v - 1) := Finset.card_range _
