import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2

/-!
# Kummer carry-count shift equivalence for central binomial coefficients

For a positive multiple `m` of a prime `p` and a shift `i` with `i + 1 < p`,
Kummer's theorem (`padicValNat_choose'`) expresses `m.centralBinom.factorization p`
as the carry count for `m` up to `Nat.log p (2 * (m + i))`.
When `padicValNat p m = 1` and `p ≤ 2 * i`, both sides of the target hold because
`j = 1` already supplies a carry for `m + i`. Otherwise either `2 * i < p` or
`p ^ 2 ∣ m`, so for every `j ≥ 2` the carry condition at `p ^ j` is identical for
`m` and `m + i`, while `j = 1` adds `1` if and only if `p ≤ 2 * i`.
-/

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R2
-- Credit: @tarnhold

private lemma add_lt_of_dvd_of_lt {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hlt : a < b) :
    a + d ≤ b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have huv : u < v := by
    by_contra hge
    exact (not_le_of_gt hlt) (Nat.mul_le_mul_left d (Nat.le_of_not_lt hge))
  have hle : u + 1 ≤ v := huv
  calc d * u + d = d * (u + 1) := by ring
    _ ≤ d * v := Nat.mul_le_mul_left d hle

private lemma mod_add_of_dvd {m p i j : ℕ} (hj : 1 ≤ j) (hpm : p ∣ m) (hip : i < p) :
    (m + i) % p ^ j = m % p ^ j + i := by
  have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hdvd : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpj).mpr hpm
  have hppos : 0 < p := by omega
  have hlt : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hppos j)
  have hle : m % p ^ j + p ≤ p ^ j := add_lt_of_dvd_of_lt hdvd hpj hlt
  have hsum_lt : m % p ^ j + i < p ^ j := by omega
  have hp_le : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : i < p ^ j), Nat.mod_eq_of_lt hsum_lt]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro m p i hp hm hip hpm
  have : Fact p.Prime := ⟨hp⟩
  let B := Nat.log p (2 * (m + i))
  let A := (Finset.Icc 1 B).filter fun j => p ^ j ≤ 2 * (m % p ^ j)
  let C := (Finset.Icc 1 B).filter fun j => p ^ j ≤ 2 * ((m + i) % p ^ j)
  have hB1 : 1 ≤ B := by
    have hpm_le : p ≤ m := Nat.le_of_dvd hm hpm
    have hlog := Nat.le_log_of_pow_le hp.one_lt (show p ^ 1 ≤ 2 * (m + i) by rw [pow_one]; omega)
    exact hlog
  have hAcard : m.centralBinom.factorization p = A.card := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul]
    have hlog_lt : Nat.log p (m + m) < B + 1 := by
      have hmono : Nat.log p (m + m) ≤ Nat.log p (2 * (m + i)) :=
        Nat.log_mono_right (by omega)
      omega
    rw [padicValNat_choose' hlog_lt]
    congr 1
    ext j
    simp only [A, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h1_not_A : 1 ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc, pow_one]
    intro h
    have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpm
    have hp2 := hp.two_le
    omega
  have h1_in_C : 1 ∈ C ↔ p ≤ 2 * i := by
    simp only [C, Finset.mem_filter, Finset.mem_Icc, pow_one]
    have hmod1 : (m + i) % p = i := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpm, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : i < p)]
    rw [hmod1]
    exact ⟨fun h => h.2, fun h => ⟨⟨le_refl 1, hB1⟩, h⟩⟩
  have he1 : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd hm.ne' hpm
  by_cases hcase : padicValNat p m = 1 ∧ p ≤ 2 * i
  · rcases hcase with ⟨heq1, h2i⟩
    rw [heq1, if_pos h2i]
    have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨1, h1_in_C.mpr h2i⟩
    constructor <;> intro _ <;> omega
  · have hstep : ∀ j, 2 ≤ j → (p ^ j ≤ 2 * (m % p ^ j) ↔ p ^ j ≤ 2 * ((m + i) % p ^ j)) := by
      intro j hj2
      rw [mod_add_of_dvd (by omega : 1 ≤ j) hpm (by omega : i < p)]
      constructor
      · intro h; omega
      · intro h
        by_contra hlt
        push Not at hlt
        by_cases h2i : 2 * i < p
        · have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
          have hmod_dvd : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpj).mpr hpm
          have h2dvd : p ∣ 2 * (m % p ^ j) := dvd_mul_of_dvd_right hmod_dvd 2
          have hle := add_lt_of_dvd_of_lt h2dvd hpj hlt
          omega
        · have he2 : 2 ≤ padicValNat p m := by omega
          have hp2m : p ^ 2 ∣ m := by
            have := (padicValNat_dvd_iff_le hm.ne').mpr he2
            exact this
          have hp2j : p ^ 2 ∣ p ^ j := Nat.pow_dvd_pow p hj2
          have hmod_dvd : p ^ 2 ∣ m % p ^ j := (Nat.dvd_mod_iff hp2j).mpr hp2m
          have h2dvd : p ^ 2 ∣ 2 * (m % p ^ j) := dvd_mul_of_dvd_right hmod_dvd 2
          have hle := add_lt_of_dvd_of_lt h2dvd hp2j hlt
          have h2i_lt : 2 * i < p ^ 2 := by
            have hp2 := hp.two_le
            nlinarith
          omega
    have hCcard : C.card = A.card + if p ≤ 2 * i then 1 else 0 := by
      by_cases h2i : p ≤ 2 * i
      · rw [if_pos h2i]
        have hCeq : C = insert 1 A := by
          ext j
          simp only [Finset.mem_insert, A, C, Finset.mem_filter, Finset.mem_Icc]
          by_cases hj1 : j = 1
          · subst hj1
            have h1c : 1 ∈ C := h1_in_C.mpr h2i
            simp only [C, Finset.mem_filter, Finset.mem_Icc, pow_one] at h1c
            simp [h1c]
          · constructor
            · intro h
              right
              exact ⟨h.1, (hstep j (by omega)).mpr h.2⟩
            · rintro (rfl | h)
              · exact (hj1 rfl).elim
              · exact ⟨h.1, (hstep j (by omega)).mp h.2⟩
        rw [hCeq, Finset.card_insert_of_notMem h1_not_A]
      · rw [if_neg h2i, add_zero]
        congr 1
        ext j
        simp only [A, C, Finset.mem_filter, Finset.mem_Icc]
        by_cases hj1 : j = 1
        · subst hj1
          have h1c : 1 ∉ C := mt h1_in_C.mp h2i
          have h1a : 1 ∉ A := h1_not_A
          simp only [A, C, Finset.mem_filter, Finset.mem_Icc] at h1c h1a
          exact ⟨fun h => (h1c h).elim, fun h => (h1a h).elim⟩
        · exact ⟨fun h => ⟨h.1, (hstep j (by omega)).mpr h.2⟩,
            fun h => ⟨h.1, (hstep j (by omega)).mp h.2⟩⟩
    rw [hAcard, ← hCcard]
