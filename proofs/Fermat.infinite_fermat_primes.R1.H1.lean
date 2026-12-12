import OMAReductions.R_Fermat_infinite_fermat_primes_R1

/-!
# Proof of `Fermat.infinite_fermat_primes.R1.H1`

Proves Pépin's / Lucas's sufficient condition for primality of Fermat numbers:
if `a ^ (2 ^ (2 ^ n - 1)) ≡ F_n - 1 [MOD F_n]`, then `F_n` is prime.
-/

-- Step Fermat.infinite_fermat_primes.R1.H1: hypothesis H1 of reduction Fermat.infinite_fermat_primes.R1
-- Credit: @josephabickel

namespace FermatR1H1

private lemma prime_of_sub_one_le_totient {N : ℕ} (hN : 2 ≤ N) (hφ : N - 1 ≤ N.totient) :
    Nat.Prime N := by
  rw [Nat.prime_def]
  refine ⟨hN, ?_⟩
  intro d hd
  by_contra hne
  push Not at hne
  rcases hne with ⟨hd1, hdN⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hd_lt : d < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdN
  have hd_not_cop : ¬ N.Coprime d := by
    intro hcop
    have h1 : d ∣ Nat.gcd N d := Nat.dvd_gcd hd dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    exact hd1 (Nat.dvd_one.mp h1)
  have hsub : (Finset.range N).filter N.Coprime ⊆ ((Finset.range N).erase 0).erase d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · rintro rfl; exact hd_not_cop hx.2
    · rintro rfl
      have h0 : N.Coprime 0 := hx.2
      simp only [Nat.coprime_zero_right] at h0
      omega
  have hcard : ((Finset.range N).filter N.Coprime).card ≤ (((Finset.range N).erase 0).erase d).card :=
    Finset.card_le_card hsub
  have hd_mem : d ∈ (Finset.range N).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  rw [Nat.totient_eq_card_coprime] at hφ
  have hfeq : (Finset.range N).filter (fun a => N.Coprime a) = (Finset.range N).filter N.Coprime := rfl
  rw [hfeq] at hφ
  omega

end FermatR1H1

open FermatR1H1 in
theorem OMA.solution : OMA.R_Fermat_infinite_fermat_primes_R1.H1 := by
  intro n ⟨a, ha⟩
  rcases n with _ | n
  · -- n = 0: F_0 = 3 is prime
    have h0 : Nat.fermatNumber 0 = 3 := by decide
    rw [h0]; decide
  · -- n + 1 ≥ 1: F = 2 ^ (2 ^ (n + 1)) + 1 ≥ 5
    set F : ℕ := (n + 1).fermatNumber with hF_def
    have hF_eq : F = 2 ^ (2 ^ (n + 1)) + 1 := rfl
    have hpow_ge : 2 ≤ 2 ^ (n + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hF_ge5 : 5 ≤ F := by
      have : 2 ^ 2 ≤ 2 ^ (2 ^ (n + 1)) := Nat.pow_le_pow_right (by norm_num) hpow_ge
      omega
    have : NeZero F := ⟨by omega⟩
    set k : ℕ := 2 ^ (n + 1) - 1 with hk_def
    have hk_succ : k + 1 = 2 ^ (n + 1) := by omega
    -- Cast Pepin congruence to ZMod F: (a : ZMod F) ^ (2 ^ k) = -1
    have hmod : ((a ^ (2 ^ k) : ℕ) : ZMod F) = ((F - 1 : ℕ) : ZMod F) :=
      (ZMod.natCast_eq_natCast_iff _ _ F).mpr ha
    have hFm1 : ((F - 1 : ℕ) : ZMod F) = -1 := by
      have h1 : (F - 1 : ℕ) + 1 = F := by omega
      have h2 : (((F - 1 : ℕ) + 1 : ℕ) : ZMod F) = (F : ZMod F) := congrArg Nat.cast h1
      push_cast at h2
      rw [ZMod.natCast_self] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hxk : (a : ZMod F) ^ (2 ^ k) = -1 := by
      simpa [Nat.cast_pow, hFm1] using hmod
    have hx_one : (a : ZMod F) ^ (2 ^ (k + 1)) = 1 := by
      rw [pow_succ, pow_mul, hxk]; norm_num
    -- Lift (a : ZMod F) to a unit u : (ZMod F)ˣ
    have hpow_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    let u : (ZMod F)ˣ := Units.mkOfMulEqOne (a : ZMod F) ((a : ZMod F) ^ (2 ^ (k + 1) - 1)) (by
      rw [← pow_succ', show (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1) by omega, hx_one])
    have hu_val : (u : ZMod F) = (a : ZMod F) := rfl
    have hu_one : u ^ (2 ^ (k + 1)) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, hu_val, hx_one]
    have hu_ne : u ^ (2 ^ k) ≠ 1 := by
      intro h
      have hv : ((u ^ (2 ^ k) : (ZMod F)ˣ) : ZMod F) = 1 := congrArg Units.val h
      simp only [Units.val_pow_eq_pow_val, hu_val, hxk] at hv
      have h20 : (2 : ZMod F) = 0 := by
        calc (2 : ZMod F) = 1 - (-1) := by ring
          _ = 1 - 1 := by rw [hv]
          _ = 0 := sub_self 1
      have hdvd : F ∣ 2 := (ZMod.natCast_eq_zero_iff 2 F).mp h20
      have hle : F ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    -- By orderOf_eq_prime_pow, orderOf u = 2 ^ (k + 1) = F - 1
    have hord : orderOf u = 2 ^ (k + 1) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime_pow hu_ne hu_one
    have hord_dvd : orderOf u ∣ Fintype.card (ZMod F)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, hord, hk_succ] at hord_dvd
    have hφ_pos : 0 < F.totient := Nat.totient_pos.mpr (by omega)
    have hφ_ge : F - 1 ≤ F.totient := by
      have hle := Nat.le_of_dvd hφ_pos hord_dvd
      omega
    exact prime_of_sub_one_le_totient (by omega) hφ_ge
