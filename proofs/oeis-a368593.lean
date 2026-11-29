import OMAStatements.S_oeis_a368593

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a368593

private lemma coeff_negArg (A : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (negArg A) = (-1 : ℤ) ^ n * PowerSeries.coeff n A := by
  simp [negArg]

private lemma negArg_mul (A B : PowerSeries ℤ) :
    negArg (A * B) = negArg A * negArg B := by
  ext n
  rw [coeff_negArg, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  simp only [coeff_negArg]
  have hpow : (-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ p.2 = (-1 : ℤ) ^ n := by
    rw [← pow_add, hp]
  calc (-1 : ℤ) ^ n * (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B)
      = ((-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ p.2) *
          (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by rw [hpow]
    _ = (-1 : ℤ) ^ p.1 * PowerSeries.coeff p.1 A *
          ((-1 : ℤ) ^ p.2 * PowerSeries.coeff p.2 B) := by ring

private lemma coeff_negArg_sq (A : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (negArg A ^ 2) = (-1 : ℤ) ^ n * PowerSeries.coeff n (A ^ 2) := by
  rw [sq, ← negArg_mul, ← sq, coeff_negArg]

private lemma coeff_negArg_pow4 (A : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (negArg A ^ 4) = (-1 : ℤ) ^ n * PowerSeries.coeff n (A ^ 4) := by
  have h4 : negArg A ^ 4 = negArg (A ^ 4) := by
    calc negArg A ^ 4 = (negArg A * negArg A) * (negArg A * negArg A) := by ring
      _ = negArg (A * A) * negArg (A * A) := by rw [← negArg_mul]
      _ = negArg ((A * A) * (A * A)) := by rw [← negArg_mul]
      _ = negArg (A ^ 4) := by ring_nf
  rw [h4, coeff_negArg]

private lemma coeff_sq_even_mod_two (A : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (2 * m) (A ^ 2) % 2 = PowerSeries.coeff m A % 2 := by
  rw [sq, PowerSeries.coeff_mul]
  have hmem : (m, m) ∈ Finset.antidiagonal (2 * m) := by
    rw [Finset.mem_antidiagonal]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest_even : 2 ∣ ∑ p ∈ (Finset.antidiagonal (2 * m)).erase (m, m),
      PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A := by
    let S := (Finset.antidiagonal (2 * m)).erase (m, m)
    let S1 := S.filter (fun p => p.1 < p.2)
    let S2 := S.filter (fun p => p.2 < p.1)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2
      omega
    have hunion : S = S1 ∪ S2 := by
      ext p
      simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_antidiagonal]
      constructor
      · intro ⟨hne, hsum⟩
        have hneq : p.1 ≠ p.2 := by
          intro h; apply hne; ext <;> omega
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · left; exact ⟨⟨hne, hsum⟩, hlt⟩
        · right; exact ⟨⟨hne, hsum⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hsum_eq : ∑ p ∈ S1, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
        ∑ p ∈ S2, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hp ⊢
        exact ⟨⟨by intro h; apply hp.1.1; ext <;> simp_all, by omega⟩, hp.2⟩
      · intro p1 _ p2 _ heq
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_antidiagonal] at hp ⊢
        exact ⟨⟨by intro h; apply hp.1.1; ext <;> simp_all, by omega⟩, hp.2⟩
      · intro p _; ring
    rw [show ∑ p ∈ (Finset.antidiagonal (2 * m)).erase (m, m),
        PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
        ∑ p ∈ S, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A from rfl]
    rw [hunion, Finset.sum_union hdisj, hsum_eq]
    exact ⟨∑ p ∈ S2, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A, by ring⟩
  obtain ⟨t, ht⟩ := hrest_even
  rw [ht]
  dsimp only
  have hsq : PowerSeries.coeff m A * PowerSeries.coeff m A % 2 = PowerSeries.coeff m A % 2 := by
    have := Int.emod_two_eq_zero_or_one (PowerSeries.coeff m A)
    rcases this with h | h <;> simp [Int.mul_emod, h]
  omega

private lemma coeff_sq_odd_mod_two (A : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (A ^ 2) % 2 = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S := Finset.antidiagonal (2 * m + 1)
  let S1 := S.filter (fun p => p.1 < p.2)
  let S2 := S.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hunion : S = S1 ∪ S2 := by
    ext p
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
    constructor
    · intro hsum
      have hneq : p.1 ≠ p.2 := by omega
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · left; exact ⟨hsum, hlt⟩
      · right; exact ⟨hsum, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hsum_eq : ∑ p ∈ S1, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
      ∑ p ∈ S2, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p1 _ p2 _ heq
      ext <;> simp_all
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [S1, S2, S, Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _; ring
  rw [show ∑ p ∈ Finset.antidiagonal (2 * m + 1),
      PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A =
      ∑ p ∈ S, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 A from rfl]
  rw [hunion, Finset.sum_union hdisj, hsum_eq]
  omega

private lemma coeff_zero_eq_one {A : PowerSeries ℤ} (hA : IsA368593 A) :
    PowerSeries.coeff 0 A = 1 := by
  rcases hA with ⟨S, _, _, hAeq⟩
  have h0 := congrArg (PowerSeries.coeff 0) hAeq
  have h2A : PowerSeries.coeff 0 (2 * A) = 2 * PowerSeries.coeff 0 A := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
  have h2c : PowerSeries.coeff 0 (2 : PowerSeries ℤ) = 2 := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C]
    simp
  have hX0 : ∀ B : PowerSeries ℤ, PowerSeries.coeff 0 (PowerSeries.X * B) = 0 := by
    intro B
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h2XS : PowerSeries.coeff 0 (2 * PowerSeries.X * S) = 0 := by
    rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, hX0, mul_zero]
  rw [h2A, map_add, map_add, h2c, hX0, h2XS] at h0
  omega

private lemma coeff_succ_mod_two {A S : PowerSeries ℤ}
    (hS2 : 2 * S ^ 2 = A ^ 4 + negArg A ^ 4)
    (hAeq : 2 * A = 2 + PowerSeries.X * (A ^ 2 - negArg A ^ 2) + 2 * PowerSeries.X * S)
    (n : ℕ) :
    PowerSeries.coeff (n + 1) A % 2 = PowerSeries.coeff n (A ^ 2) % 2 := by
  have hn := congrArg (PowerSeries.coeff (n + 1)) hAeq
  have h2A : PowerSeries.coeff (n + 1) (2 * A) = 2 * PowerSeries.coeff (n + 1) A := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
  have h2c : PowerSeries.coeff (n + 1) (2 : PowerSeries ℤ) = 0 := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C]
    simp
  have h2XS : PowerSeries.coeff (n + 1) (2 * PowerSeries.X * S) = 2 * PowerSeries.coeff n S := by
    rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rw [h2A, map_add, map_add, h2c, zero_add, PowerSeries.coeff_succ_X_mul, map_sub,
    coeff_negArg_sq, h2XS] at hn
  have hAS : PowerSeries.coeff (n + 1) A % 2 = PowerSeries.coeff n S % 2 := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hpow : (-1 : ℤ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow] at hn
      have heq : PowerSeries.coeff (r + r + 1) A = PowerSeries.coeff (r + r) S := by omega
      rw [heq]
    · have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow] at hn
      have heq : PowerSeries.coeff (2 * r + 1 + 1) A =
          PowerSeries.coeff (2 * r + 1) (A ^ 2) + PowerSeries.coeff (2 * r + 1) S := by omega
      have hodd := coeff_sq_odd_mod_two A r
      omega
  have hS_mod : PowerSeries.coeff n S % 2 = PowerSeries.coeff n (A ^ 2) % 2 := by
    have h2n := congrArg (PowerSeries.coeff (2 * n)) hS2
    have h2S2 : PowerSeries.coeff (2 * n) (2 * S ^ 2) = 2 * PowerSeries.coeff (2 * n) (S ^ 2) := by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    rw [h2S2, map_add, coeff_negArg_pow4] at h2n
    have hpow : (-1 : ℤ) ^ (2 * n) = 1 := by simp [pow_mul]
    rw [hpow] at h2n
    have heq : PowerSeries.coeff (2 * n) (S ^ 2) = PowerSeries.coeff (2 * n) ((A ^ 2) ^ 2) := by
      have hA4 : (A ^ 2) ^ 2 = A ^ 4 := by ring
      rw [hA4]
      omega
    rw [← coeff_sq_even_mod_two S n, heq, coeff_sq_even_mod_two (A ^ 2) n]
  rw [hAS, hS_mod]

private lemma odd_iff_pow_two_sub_one (n : ℕ) :
    ∀ A : PowerSeries ℤ, IsA368593 A →
      (PowerSeries.coeff n A % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA
    rcases n with _ | m
    · rw [coeff_zero_eq_one hA]
      constructor
      · intro _; exact ⟨0, by norm_num⟩
      · intro _; norm_num
    · rcases hA with ⟨S, hS0, hS2, hAeq⟩
      have hA' : IsA368593 A := ⟨S, hS0, hS2, hAeq⟩
      have hstep := coeff_succ_mod_two hS2 hAeq m
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hmr : m = 2 * r := by omega
        rw [hmr] at hstep ⊢
        rw [hstep, coeff_sq_even_mod_two, ih r (by omega) A hA']
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']
          omega
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · refine ⟨k, ?_⟩
            rw [pow_succ'] at hk
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
            omega
      · rw [hr] at hstep ⊢
        rw [hstep, coeff_sq_odd_mod_two]
        constructor
        · intro h; omega
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · rw [pow_succ'] at hk
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
            omega

end OMA.S_oeis_a368593

theorem OMA.solution : type_of% @OMA.S_oeis_a368593.main :=
  fun A hA n => OMA.S_oeis_a368593.odd_iff_pow_two_sub_one n A hA
