import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Exact 2-adic orders in the even-gcd prime-power branch
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1

private theorem odd_exponent_order {p k : ℕ} (hp : 1 < p)
    (hpo : Odd p) (hko : Odd k) :
    padicValNat 2 (p ^ k - 1) = padicValNat 2 (p - 1) := by
  have hpp : 1 < p ^ k := by
    simpa using Nat.pow_lt_pow_right (m := 0) hp hko.pos
  have hcop : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hpo : ¬ 2 ∣ p)
  have hkcop : ¬ (2 : ℤ) ∣ (k : ℤ) := by
    exact_mod_cast (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hko : ¬ 2 ∣ k)
  have hdiff : (2 : ℤ) ∣ (p : ℤ) - 1 := by
    obtain ⟨j, hj⟩ := hpo
    exact ⟨j, by omega⟩
  have hm := emultiplicity_pow_sub_pow_of_prime Int.prime_two hdiff hcop hkcop
  rw [one_pow] at hm
  have hm' : emultiplicity (2 : ℕ) (p ^ k - 1) = emultiplicity (2 : ℕ) (p - 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity,
      Nat.cast_sub hpp.le, Nat.cast_sub hp.le]
    push_cast
    exact hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [← padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hpp),
    ← padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hp), Nat.cast_inj] using hm'

private theorem add_order_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt : padicValNat 2 a < padicValNat 2 b) :
    padicValNat 2 (a + b) = padicValNat 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u := padicValNat 2 a
  have hsum : a + b ≠ 0 := by omega
  apply le_antisymm
  · by_contra! h
    have hadd : 2 ^ (u + 1) ∣ a + b := (padicValNat_dvd_iff_le hsum).mpr h
    have hbdiv : 2 ^ (u + 1) ∣ b := (padicValNat_dvd_iff_le hb.ne').mpr hlt
    have hadiv : 2 ^ (u + 1) ∣ a := by simpa using Nat.dvd_sub hadd hbdiv
    exact pow_succ_padicValNat_not_dvd ha.ne' hadiv
  · exact (padicValNat_dvd_iff_le hsum).mp
      (dvd_add ((padicValNat_dvd_iff_le ha.ne').mpr le_rfl)
        ((padicValNat_dvd_iff_le hb.ne').mpr hlt.le))

private theorem add_order_equal {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : padicValNat 2 a = padicValNat 2 b) :
    padicValNat 2 a < padicValNat 2 (a + b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u := padicValNat 2 a
  obtain ⟨A, hA⟩ := (padicValNat_dvd_iff_le ha.ne' (p := 2) (n := u)).mpr le_rfl
  obtain ⟨B, hB⟩ := (padicValNat_dvd_iff_le hb.ne' (p := 2) (n := u)).mpr he.le
  have odd_cofactor {m n : ℕ} (hm : m ≠ 0) (hu : padicValNat 2 m = u)
      (hmn : m = 2 ^ u * n) : n % 2 = 1 := by
    by_contra! h
    have htwo : 2 ∣ n := by omega
    obtain ⟨l, rfl⟩ := htwo
    have hd : 2 ^ (u + 1) ∣ m := ⟨l, by rw [hmn, pow_succ]; ring⟩
    rw [← hu] at hd
    exact pow_succ_padicValNat_not_dvd hm hd
  have hAo := odd_cofactor ha.ne' rfl hA
  have hBo := odd_cofactor hb.ne' he.symm hB
  have hAB : 2 ∣ A + B := by omega
  obtain ⟨j, hj⟩ := hAB
  have hsum : 2 ^ (u + 1) ∣ a + b :=
    ⟨j, by rw [hA, hB, ← mul_add, hj, pow_succ]; ring⟩
  exact (padicValNat_dvd_iff_le (by omega : a + b ≠ 0)).mp hsum

/-- The unit summand becomes a square plus one. -/
def H1 : Prop :=
  ∀ A p k : ℕ, 0 < A → Even A → 2 < p → p.Prime → 2 < k → Odd k →
    A ^ 2 + 1 ≠ p ^ k

/-- Unequal orders give the smaller order exactly. -/
def H2 : Prop :=
  ∀ a b x y p k t : ℕ, 0 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → 0 < t → Nat.gcd x y = 2 ^ t → Odd k →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    let u := x * padicValNat 2 a
    let v := padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1
    u ≠ v → padicValNat 2 (p - 1) = min u v → a ^ x + b ^ y ≠ p ^ k

/-- Equal orders force cancellation at the first common power of 2. -/
def H3 : Prop :=
  ∀ a b x y p k t : ℕ, 0 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → 0 < t → Nat.gcd x y = 2 ^ t → Odd k →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    let u := x * padicValNat 2 a
    let v := padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1
    u = v → u < padicValNat 2 (p - 1) → a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 a b x y p k t ha hb hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod heq
  have htwo : 2 ∣ (2 : ℕ) ^ t := dvd_pow_self _ ht.ne'
  have hxe : Even x := even_iff_two_dvd.mpr
    ((hg ▸ htwo : 2 ∣ Nat.gcd x y).trans (Nat.gcd_dvd_left _ _))
  have hye : Even y := even_iff_two_dvd.mpr
    ((hg ▸ htwo : 2 ∣ Nat.gcd x y).trans (Nat.gcd_dvd_right _ _))
  by_cases hbunit : b = 1
  · have hxhalf : x = (x / 2) * 2 := (Nat.div_mul_cancel (even_iff_two_dvd.mp hxe)).symm
    have hA : 0 < a ^ (x / 2) := pow_pos ha _
    have hAe : Even (a ^ (x / 2)) := hae.pow_of_ne_zero (by omega)
    apply h1 (a ^ (x / 2)) p k hA hAe hp hp' hk hko
    rw [← pow_mul, ← hxhalf]
    simpa [hbunit] using heq
  have hb1 : 1 < b := by omega
  have hAp := pow_pos ha x
  have hBp : 0 < b ^ y - 1 := by
    have : 1 < b ^ y := by simpa using Nat.pow_lt_pow_right (m := 0) hb1 (by omega : 0 < y)
    omega
  have hpodd := hp'.odd_of_ne_two (by omega)
  have hpk := odd_exponent_order (by omega : 1 < p) hpodd hko
  have hsum : a ^ x + (b ^ y - 1) = p ^ k - 1 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvalA := padicValNat.pow (p := 2) a x
  have hvalB := padicValNat.pow_two_sub_one hb1 (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hbo)
    (by omega : y ≠ 0) hye
  have hvalB' : padicValNat 2 (b ^ y - 1) =
      padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1 := by omega
  by_cases horders : padicValNat 2 (a ^ x) = padicValNat 2 (b ^ y - 1)
  · have hc := add_order_equal hAp hBp horders
    rw [hsum, hpk, hvalA] at hc
    rw [hvalA, hvalB'] at horders
    exact h3 a b x y p k t ha hb1 hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod horders hc heq
  · have hc : padicValNat 2 (a ^ x + (b ^ y - 1)) =
        min (padicValNat 2 (a ^ x)) (padicValNat 2 (b ^ y - 1)) := by
      rcases lt_or_gt_of_ne horders with hlt | hgt
      · rw [min_eq_left hlt.le]
        exact add_order_lt hAp hBp hlt
      · rw [add_comm, min_eq_right hgt.le]
        exact add_order_lt hBp hAp hgt
    rw [hsum, hpk, hvalA, hvalB'] at hc
    rw [hvalA, hvalB'] at horders
    exact h2 a b x y p k t ha hb1 hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod horders hc heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1
