import OMAStatements.S_mo_126031
import Mathlib

/-!
Elementary arithmetic of quotients and remainders: every part reduces to the division
identity x = d * (x / d) + x % d, the formula (x + y) / d = x / d + y / d + (x % d + y % d) / d,
ring identities over the rationals, and an induction for the termwise sum comparison.
-/

open OMA.S_mo_126031 in
theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  have hadd : ∀ d : ℕ, 0 < d → ∀ x y : ℕ,
      (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
    intro d hd x y
    have h1 : x + y = d * (x / d + y / d) + (x % d + y % d) := by
      rw [Nat.mul_add]
      linarith [Nat.div_add_mod x d, Nat.div_add_mod y d]
    rw [h1, Nat.mul_add_div hd]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d i a hd1 hi1 hid
    have hd : 0 < d := hd1
    have hsum : (d - i) * a + i * a = d * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hid.le]
    have l1 := Nat.mod_lt (i * a) hd
    have l2 := Nat.mod_lt ((d - i) * a) hd
    have key : ∃ c, c ≤ 1 ∧ (i * a) % d + ((d - i) * a) % d = d * c ∧
        (i * a) / d + ((d - i) * a) / d + c = a := by
      have hT : d * ((i * a) / d + ((d - i) * a) / d) + ((i * a) % d + ((d - i) * a) % d)
          = d * a := by
        rw [Nat.mul_add]
        linarith [Nat.div_add_mod (i * a) d, Nat.div_add_mod ((d - i) * a) d]
      have hdvd : d ∣ (i * a) % d + ((d - i) * a) % d :=
        (Nat.dvd_add_right (Nat.dvd_mul_right d _)).mp (by rw [hT]; exact Nat.dvd_mul_right d a)
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : c ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ c := by omega
        have h3 : d * 2 ≤ d * c := Nat.mul_le_mul_left d h2
        omega
      refine ⟨c, hc1, hc, ?_⟩
      rw [hc, ← Nat.mul_add] at hT
      exact Nat.eq_of_mul_eq_mul_left hd hT
    obtain ⟨c, hc1, hc, hfl⟩ := key
    have hmod : ((d - i) * a) % d = 0 ↔ (i * a) % d = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
      · omega
      · omega
    refine ⟨l1, Nat.div_add_mod (i * a) d, ?_, ?_, ?_⟩
    · show (if ((d - i) * a) % d = 0 then 0 else 1) = (if (i * a) % d = 0 then 0 else 1)
      by_cases h : (i * a) % d = 0
      · rw [if_pos h, if_pos (hmod.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hmod.mp h'))]
    · intro hne
      show (i * a) % d + ((d - i) * a) % d = d
      have hne' : (i * a) % d ≠ 0 := hne
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
      · omega
      · omega
    · show (i * a) / d + ((d - i) * a) / d + (if (i * a) % d = 0 then 0 else 1) = a
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl
      · by_cases h : (i * a) % d = 0
        · rw [if_pos h]
          omega
        · omega
      · by_cases h : (i * a) % d = 0
        · omega
        · rw [if_neg h]
          omega
  · intro d i j m a hd1 _ _ _
    have hd : 0 < d := hd1
    have hx := Nat.mod_lt (i * a) hd
    have hy := Nat.mod_lt (j * a) hd
    have hz := Nat.mod_lt (m * a) hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show ((i * a) % d + (j * a) % d) / d ≤ 1
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    · intro _
      show ((i + j) * a) / d = (i * a) / d + (j * a) / d + ((i * a) % d + (j * a) % d) / d
      rw [Nat.add_mul]
      exact hadd d hd _ _
    · intro hle
      show a + ((i + j - d) * a) / d
        = (i * a) / d + (j * a) / d + ((i * a) % d + (j * a) % d) / d
      have h1 : i * a + j * a = (i + j - d) * a + d * a := by
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hle]
      have h2 := hadd d hd (i * a) (j * a)
      rw [h1, Nat.add_mul_div_left _ _ hd] at h2
      omega
    · show ((i * a) % d + (j * a) % d) / d = ((j * a) % d + (i * a) % d) / d
      rw [Nat.add_comm]
    · have hm1 : ((i + j) % d * a) % d = ((i * a) % d + (j * a) % d) % d := by
        rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]
      have hm2 : ((j + m) % d * a) % d = ((j * a) % d + (m * a) % d) % d := by
        rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]
      show ((i * a) % d + (j * a) % d) / d + (((i + j) % d * a) % d + (m * a) % d) / d
        = ((i * a) % d + ((j + m) % d * a) % d) / d + ((j * a) % d + (m * a) % d) / d
      rw [hm1, hm2]
      generalize (i * a) % d = x at hx ⊢
      generalize (j * a) % d = y at hy ⊢
      generalize (m * a) % d = z at hz ⊢
      have hA := hadd d hd (x + y) z
      rw [Nat.add_assoc x y z, Nat.mod_eq_of_lt hz, Nat.div_eq_of_lt hz] at hA
      have hB := hadd d hd x (y + z)
      rw [Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx] at hB
      omega
  · intro d i a hd1
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
    have hr : (((i * a) % d : ℕ) : ℚ) < (d : ℚ) := by
      exact_mod_cast Nat.mod_lt (i * a) hd1
    have h1 : (((i * a) % d : ℕ) : ℚ) / (d : ℚ) < 1 := (div_lt_one hdq).mpr hr
    have h0 : 0 ≤ (((i * a) % d : ℕ) : ℚ) / (d : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · show (-1 : ℚ) < -((((i * a) % d : ℕ) : ℚ) / (d : ℚ))
      linarith
    · show -((((i * a) % d : ℕ) : ℚ) / (d : ℚ)) ≤ 0
      linarith
    · show -((((i * a) % d : ℕ) : ℚ) / (d : ℚ)) = 0 ↔ d ∣ i * a
      constructor
      · intro h
        have h2 : (((i * a) % d : ℕ) : ℚ) / (d : ℚ) = 0 := by linarith
        rcases div_eq_zero_iff.mp h2 with h3 | h3
        · exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast h3)
        · exact absurd h3 hdq.ne'
      · intro h
        rw [Nat.mod_eq_zero_of_dvd h, Nat.cast_zero, zero_div, neg_zero]
  · intro res f g df dg
    simp only [logCovDeriv]
    ring
  · intro r₁ r₂ g dg₁ dg₂ d₂g
    simp only [logCovDeriv]
    ring
  · intro m e_inf e_1
    have hmono : ∀ k : ℕ, (∀ t, t < k → e_inf t ≤ e_1 t) → sumNat e_inf k ≤ sumNat e_1 k := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Nat.le_refl _
      | succ k ih =>
        intro hle
        have h1 := ih (fun t ht => hle t (by omega))
        have h2 := hle k (by omega)
        show sumNat e_inf k + e_inf k ≤ sumNat e_1 k + e_1 k
        omega
    induction m with
    | zero =>
      intro _
      constructor
      · intro _ t ht
        omega
      · intro _
        rfl
    | succ m ih =>
      intro hle
      have hle' : ∀ t, t < m → e_inf t ≤ e_1 t := fun t ht => hle t (by omega)
      show sumNat e_inf m + e_inf m = sumNat e_1 m + e_1 m ↔ _
      constructor
      · intro h t ht
        have h1 := hmono m hle'
        have h2 := hle m (by omega)
        have h3 : sumNat e_inf m = sumNat e_1 m := by omega
        have h4 : e_inf m = e_1 m := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h5 | h5
        · exact (ih hle').mp h3 t h5
        · rw [h5]
          exact h4
      · intro h
        rw [(ih hle').mpr (fun t ht => h t (by omega)), h m (by omega)]
  · intro ζ
    constructor
    · intro h
      have h2 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · exfalso
        nlinarith [sq_nonneg (2 * ζ + 1)]
    · intro h
      rw [h]
      exact one_pow 3
