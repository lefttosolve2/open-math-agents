import OMAStatements.S_mo_467014

namespace OMA.P_mo_467014
open OMA.S_mo_467014

private lemma isPrimeB_iff (m : Nat) :
    isPrimeB m = true ↔ 2 ≤ m ∧ ∀ d, 2 ≤ d → d < m → m % d ≠ 0 := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hm, hall⟩; refine ⟨hm, fun d hd1 hd2 => ?_⟩
    rcases hall d hd2 with h | h
    · omega
    · exact h
  · rintro ⟨hm, hdiv⟩; refine ⟨hm, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr (hdiv d (by omega) hd)

private lemma hasBitlenDivisor_iff (α n : Nat) (hα : 1 ≤ α) :
    hasBitlenDivisor α n = true ↔ ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ F ∣ α := by
  simp only [hasBitlenDivisor, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨F, hlt, hlo, hmod⟩
    exact ⟨F, hlo, Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _), Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨F, hlo, hhi, hdvd⟩
    have hF_pos : 0 < F := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
    have hF_le : F ≤ α := Nat.le_of_dvd hα hdvd
    exact ⟨F, Nat.lt_min.mpr ⟨Nat.lt_succ_of_le hF_le, hhi⟩, hlo, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma hasBitlenPrimeDivisor_iff (α n : Nat) (hα : 1 ≤ α) :
    hasBitlenPrimeDivisor α n = true ↔
      ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ isPrimeB F = true ∧ F ∣ α := by
  simp only [hasBitlenPrimeDivisor, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨F, hlt, ⟨hlo, hp⟩, hmod⟩
    exact ⟨F, hlo, Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _), hp, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨F, hlo, hhi, hp, hdvd⟩
    have hF_le : F ≤ α := Nat.le_of_dvd hα hdvd
    exact ⟨F, Nat.lt_min.mpr ⟨Nat.lt_succ_of_le hF_le, hhi⟩, ⟨hlo, hp⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma sqrt_duality (α n F : Nat) (_hα : 1 ≤ α) (hlo : 2 ^ n ≤ F)
    (_hhi : F < 2 ^ (n + 1)) (hdvd : F ∣ α) :
    (α / F) ∣ α ∧ F * (α / F) = α ∧ (F ^ 2 ≤ α ∨ (α / F) ^ 2 ≤ α) ∧
      (α < 2 ^ (2 * n) → α / F < 2 ^ n) := by
  have hmul : F * (α / F) = α := Nat.mul_div_cancel' hdvd
  refine ⟨⟨F, by rw [Nat.mul_comm, hmul]⟩, hmul, ?_, ?_⟩
  · by_cases hfg : F ≤ α / F
    · left; calc F ^ 2 = F * F := Nat.pow_two F
        _ ≤ F * (α / F) := Nat.mul_le_mul_left F hfg
        _ = α := hmul
    · right; have hgf : α / F ≤ F := by omega
      calc (α / F) ^ 2 = (α / F) * (α / F) := Nat.pow_two (α / F)
        _ ≤ F * (α / F) := Nat.mul_le_mul_right (α / F) hgf
        _ = α := hmul
  · intro hsmall
    by_contra hge
    have h1 : 2 ^ n ≤ α / F := by omega
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
    have hprod : 2 ^ (2 * n) ≤ F * (α / F) := by rw [hpow]; exact Nat.mul_le_mul hlo h1
    omega

private lemma sqrt_primality_and_exclusion (α : Nat) (hα : 2 ≤ α)
    (hno : ∀ d : Nat, 2 ≤ d → d ^ 2 ≤ α → ¬ d ∣ α) :
    isPrimeB α = true ∧ ∀ n : Nat, 1 ≤ n → 2 ^ (n + 1) ≤ α → hasBitlenDivisor α n = false := by
  have hprime : isPrimeB α = true := by
    rw [isPrimeB_iff]
    refine ⟨hα, fun d hd2 hdlt hmod => ?_⟩
    have hdvd : d ∣ α := Nat.dvd_of_mod_eq_zero hmod
    have hmul : d * (α / d) = α := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ α / d := by
      match hq : α / d with
      | 0 => rw [hq, Nat.mul_zero] at hmul; omega
      | 1 => rw [hq, Nat.mul_one] at hmul; omega
      | _ + 2 => omega
    by_cases hle : d ≤ α / d
    · exact hno d hd2 (by calc d ^ 2 = d * d := Nat.pow_two d
        _ ≤ d * (α / d) := Nat.mul_le_mul_left d hle
        _ = α := hmul) hdvd
    · exact hno (α / d) hq2 (by calc (α / d) ^ 2 = (α / d) * (α / d) := Nat.pow_two _
        _ ≤ d * (α / d) := Nat.mul_le_mul_right (α / d) (by omega)
        _ = α := hmul) ⟨d, by rw [Nat.mul_comm, hmul]⟩
  refine ⟨hprime, fun n hn hle => ?_⟩
  by_contra htrue
  have hb : hasBitlenDivisor α n = true := by cases h : hasBitlenDivisor α n <;> simp_all
  rcases (hasBitlenDivisor_iff α n (by omega)).mp hb with ⟨F, hlo, hhi, hdvd⟩
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hF2 : 2 ≤ F := Nat.le_trans h2n hlo
  have hFlt : F < α := Nat.lt_of_lt_of_le hhi hle
  exact ((isPrimeB_iff α).mp hprime).2 F hF2 hFlt (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.P_mo_467014

open OMA.S_mo_467014 OMA.P_mo_467014 in
theorem OMA.solution : type_of% @OMA.S_mo_467014.main :=
  ⟨hasBitlenDivisor_iff,
   hasBitlenPrimeDivisor_iff,
   sqrt_duality,
   sqrt_primality_and_exclusion,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
