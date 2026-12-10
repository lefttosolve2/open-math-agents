import OMAStatements.S_arxiv_2301_00962
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00962.main := by
  intro p q hp hpq hcop a b ha hb c
  have hc' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have part1 : {m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p} =
      {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} := by
    ext ⟨m1, m2⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have hd : (p : ℤ) ∣ (m1 - a : ℤ) * q := ⟨b + c * q - m2, by linear_combination h⟩
      obtain ⟨k0, hk0⟩ := hc'.dvd_of_dvd_mul_right hd
      have hk0nn : 0 ≤ k0 := by
        by_contra hneg
        push Not at hneg
        have : (p : ℤ) * k0 ≤ -p := by nlinarith
        have : (a : ℤ) < p := by exact_mod_cast ha
        have : (0 : ℤ) ≤ m1 := by positivity
        linarith
      have h2 : (m2 : ℤ) = b + (c - k0) * q := by
        have : (p : ℤ) * ((q : ℤ) * k0) = p * (b + c * q - m2) := by
          linear_combination h - (q : ℤ) * hk0
        have := mul_left_cancel₀ hp0 this
        linarith
      have hkc : k0 ≤ c := by
        by_contra hneg
        push Not at hneg
        have : (c - k0) * (q : ℤ) ≤ -q := by nlinarith
        have : (b : ℤ) < q := by exact_mod_cast hb
        have : (0 : ℤ) ≤ m2 := by positivity
        linarith
      refine ⟨k0.toNat, by omega, ?_⟩
      have hk : ((k0.toNat : ℕ) : ℤ) = k0 := Int.toNat_of_nonneg hk0nn
      have hck : ((c.toNat - k0.toNat : ℕ) : ℤ) = c - k0 := by
        rw [Nat.cast_sub (by omega)]
        rw [hk, Int.toNat_of_nonneg (by omega)]
      ext
      · show m1 = a + k0.toNat * p
        have : (m1 : ℤ) = a + k0 * p := by linarith
        rw [← hk] at this
        exact_mod_cast this
      · show m2 = b + (c.toNat - k0.toNat) * q
        rw [← hck] at h2
        exact_mod_cast h2
    · rintro ⟨k, hkc, hm⟩
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hc0 : 0 ≤ c := le_trans (by positivity) hkc
      have hk : k ≤ c.toNat := by omega
      push_cast [Nat.cast_sub hk, Int.toNat_of_nonneg hc0]
      ring
  refine ⟨part1, ?_⟩
  rw [part1]
  rcases lt_or_ge c 0 with hc | hc
  · have : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro m ⟨k, hk, _⟩
      omega
    rw [this, Set.ncard_empty, max_eq_right (by omega)]
    simp
  · have hinj : Function.Injective (fun k : ℕ => (a + k * p, b + (c.toNat - k) * q)) := by
      intro k1 k2 h
      have := congrArg Prod.fst h
      simp only at this
      exact Nat.eq_of_mul_eq_mul_right hp (by omega)
    have hS : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} =
        (((Finset.range (c.toNat + 1)).image
          (fun k : ℕ => (a + k * p, b + (c.toNat - k) * q)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      ext m
      constructor
      · rintro ⟨k, hk, hm⟩
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), hm.symm⟩)
      · intro h
        obtain ⟨k, hk, hm⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
        rw [Finset.mem_range] at hk
        exact ⟨k, by omega, hm.symm⟩
    rw [hS, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range,
      max_eq_left (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg hc]
