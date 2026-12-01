import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
The all-deep Wieferich case separates the two indices below 10000 from
larger indices, and square-depth from cubic-depth Fermat congruences.
In the square-depth case a layer prime has exact depth j+2. In the
cubic-depth case there cannot be just one prime at that depth.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @Max-Henning-Junghans
-- Uses the exact layer valuation and the squarefree exception lemma of PR #69980.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open scoped BigOperators
open Residue54264Prelude

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem small_modular_certificates {p : ℕ} (hsmall : p < 10000) (hp : 2 ≤ p) :
    (npowBinRecAuto (p - 1) (2 : ZMod (p ^ 2)) = 1 ↔ p = 1093 ∨ p = 3511) ∧
    npowBinRecAuto (p - 1) (2 : ZMod (p ^ 3)) ≠ 1 := by
  have hCheck : (List.range 10000).all (fun i =>
      decide (2 ≤ i →
        (npowBinRecAuto (i - 1) (2 : ZMod (i ^ 2)) = 1 ↔ i = 1093 ∨ i = 3511) ∧
        npowBinRecAuto (i - 1) (2 : ZMod (i ^ 3)) ≠ 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck p (List.mem_range.mpr hsmall)) hp

private theorem binary_power (m k : ℕ) :
    (2 : ZMod m) ^ k = npowBinRecAuto k (2 : ZMod m) := by
  induction k with
  | zero => exact (pow_zero _).trans (npowBinRec_zero _).symm
  | succ k ih => simp only [pow_succ, npowBinRecAuto, npowBinRec_succ, ih]

private theorem residue_iff_fermat_divisibility {p k : ℕ} :
    npowBinRecAuto (p - 1) (2 : ZMod (p ^ k)) = 1 ↔ p ^ k ∣ 2 ^ (p - 1) - 1 := by
  rw [← binary_power]
  have hpow : 1 ≤ (2 : ℕ) ^ (p - 1) := Nat.succ_le_of_lt (by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ResidueOneLayers.cast_one_iff (m := p ^ k) hpow)

/-- Below 10000, the only square congruences occur at 1093 and 3511.
There is no cubic congruence in that range. -/
theorem small_wieferich_indices {p : ℕ} (hp : 2 ≤ p) (hsmall : p < 10000) :
    (p ^ 2 ∣ 2 ^ (p - 1) - 1 ↔ p = 1093 ∨ p = 3511) ∧ ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1 := by
  obtain ⟨hs, hc⟩ := small_modular_certificates hsmall hp
  exact ⟨(residue_iff_fermat_divisibility (p := p) (k := 2)).symm.trans hs,
    mt (residue_iff_fermat_divisibility (p := p) (k := 3)).mpr hc⟩

private theorem coprime_48 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) : Nat.Coprime 48 p := by
  apply Nat.Coprime.symm
  apply (hp.coprime_iff_not_dvd).mpr
  intro h
  rw [show (48 : ℕ) = 3 * 2 ^ 4 by decide] at h
  rcases hp.dvd_mul.mp h with h3 | h2
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega

private theorem cubic_layer_iff {p j L : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hL : L = (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    p ^ (j + 3) ∣ L - 1 ↔ p ^ 3 ∣ 2 ^ (p - 1) - 1 := by
  subst L
  have hgt := PrimeLayerDepthCases.layer_gt_one hp (by omega) j
  have hseed : 1 < (2 : ℕ) ^ (p - 1) :=
    Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by decide)
  rw [hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hgt).ne',
    hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hseed).ne',
    PrimeLayerValuation.tower_layer_sub_one_factorization hp hp3 j]
  omega



/-- Bound the two Wieferich indices below 10000 with an exact-depth layer prime. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    p^2∣2^(p-1)-1 → (∀ r, r.Prime → r∣L → 48*p^(j+2)∣r-1) →
    (p = 1093 ∨ p = 3511) →
    (∃ r, r.Prime ∧ r ∣ L ∧ (r - 1).factorization p = j + 2) → p^(j+1)≤M

/-- Bound large square-depth indices with an exact-depth layer prime. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    p^2∣2^(p-1)-1 → (∀ r, r.Prime → r∣L → 48*p^(j+2)∣r-1) →
    10000 ≤ p → (¬ p ^ 3 ∣ 2 ^ (p - 1) - 1) →
    (∃ r, r.Prime ∧ r ∣ L ∧ (r - 1).factorization p = j + 2) → p^(j+1)≤M

/-- Bound the large cubic-depth indices with the squarefree layer alternative. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n a q : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → a % 8 = 4 → 17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (a % 24 = 12 → 241 ∣ n) →
    q ∈ S → q ≠ 17 → q % 3 = 2 → n.factorization q % 2 = 1 → 5 ≤ n.factorization q →
    (∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1+r^n.factorization r) →
    (∀ p ∈ S, p ∣ 2^a+1 → p ≤ B) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p^k ∣ a → p ∣ 2^a+1 → 16*p^k < B) →
    (∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ ¬ r ∣ a ∧ r ≤ B ∧
      ∀ t : ℕ, t.Prime → t % 3 = 2 → t ∣ 2^a+1 → t ≤ r) →
    ((17 ∣ a → 354689 ≤ B) ∧ (289 ∣ a → 2428691128313288513 ≤ B)) →
    ((1383 ∣ a/4 → 22129 ≤ B) ∧ (1929 ∣ a/4 → 61729 ≤ B) ∧
      (6067 ∣ a/4 → 291217 ≤ B) ∧ (9413 ∣ a/4 → 903649 ≤ B)) →
    ∀ p j : ℕ, p.Prime → p%3=1 → p^(j+1)∣a → B≤16*p^(j+1) →
    let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
    Squarefree L →
    (∀ r, r.Prime → r∣L → 48*p^(j+1)∣r-1 ∧ n.factorization r=1 ∧ (2^a+1).factorization r=1) →
    (2^a+1)*(∏ r∈L.primeFactors, (r+1)/2) ∣ n/2^a →
    p^2∣2^(p-1)-1 → (∀ r, r.Prime → r∣L → 48*p^(j+2)∣r-1) →
    10000 ≤ p → p ^ 3 ∣ 2 ^ (p - 1) - 1 →
    ((∀ r : ℕ, r.Prime → r ∣ L → p ^ (j + 3) ∣ r - 1) ∨
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ L ∧ s ∣ L ∧ r ≠ s ∧
        (r - 1).factorization p = j + 2 ∧ (s - 1).factorization p = j + 2) → p^(j+1)≤M

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 B
  obtain ⟨M₁, hM₁⟩ := h1 B
  obtain ⟨M₂, hM₂⟩ := h2 B
  obtain ⟨M₃, hM₃⟩ := h3 B
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro n a q hn ha S hS hcard h3simple h8 h17 h17B h17Even h41761 h241
    hq hqne hq3 hqodd hq5 hqUnique hSupply hSeedBound hPowers hMax h17bounds hOther
    p j hp hp3 hpPow hLarge L hSquare hFactor hJoint hWieferich hDeep
  have hLgt : 1 < L := PrimeLayerDepthCases.layer_gt_one hp (by omega) j
  have hL0 : L ≠ 0 := (lt_trans Nat.zero_lt_one hLgt).ne'
  have hnzero : 0 < L := Nat.pos_of_ne_zero hL0
  have hDiv := cubic_layer_iff (j := j) hp hp3 (rfl : L = (16^(p^(j+1))+1)/(16^(p^j)+1))
  have hLift (r : ℕ) (hr : r.Prime) (hd : r ∣ L) : 48 * p ^ (j + 2) ∣ r - 1 :=
    ((coprime_48 hp hp3).pow_right _).mul_dvd_of_dvd_of_dvd
      ((dvd_mul_right 48 _).trans (hFactor r hr hd).1) (hDeep r hr hd)
  have atDepth (r : ℕ) (hr : r.Prime) (hd : r ∣ L) (hnot : ¬ p ^ (j + 3) ∣ r - 1) :
      (r - 1).factorization p = j + 2 := by
    have hzero := (Nat.sub_pos_of_lt hr.one_lt).ne'
    have hlo := (hp.pow_dvd_iff_le_factorization hzero).mp (hDeep r hr hd)
    have hhi := mt ((hp.pow_dvd_iff_le_factorization hzero).mpr) hnot
    omega
  have witness (hcube : ¬ p ^ 3 ∣ 2 ^ (p - 1) - 1) :
      ∃ r : ℕ, r.Prime ∧ r ∣ L ∧ (r - 1).factorization p = j + 2 := by
    obtain ⟨r, hr, hd, hnot⟩ := CubicShell.exists_prime_not_one_mod hL0 (mt hDiv.mp hcube)
    exact ⟨r, hr, hd, atDepth r hr hd hnot⟩
  by_cases hsmall : p < 10000
  · obtain ⟨hclass, hnot⟩ := small_wieferich_indices hp.two_le hsmall
    have hindex := hclass.mp hWieferich
    exact (hM₁ n a q hn ha S hS hcard h3simple h8 h17 h17B h17Even h41761 h241
      hq hqne hq3 hqodd hq5 hqUnique hSupply hSeedBound hPowers hMax h17bounds hOther
      p j hp hp3 hpPow hLarge hSquare hFactor hJoint hWieferich hLift hindex (witness hnot)).trans
        (le_max_left _ _)
  have hpLarge : 10000 ≤ p := le_of_not_gt hsmall
  by_cases hcube : p ^ 3 ∣ 2 ^ (p - 1) - 1
  · have hCases :
        (∀ r : ℕ, r.Prime → r ∣ L → p ^ (j + 3) ∣ r - 1) ∨
          ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ L ∧ s ∣ L ∧ r ≠ s ∧
            (r - 1).factorization p = j + 2 ∧ (s - 1).factorization p = j + 2 := by
      rcases ResidueOneLayers.squarefree_no_single_exception hnzero hSquare (hDiv.mpr hcube)
        with hall | htwo
      · exact Or.inl fun r hr hd => hall r (Nat.mem_primeFactors.mpr ⟨hr, hd, hL0⟩)
      · obtain ⟨r, hr, s, hs, hrs, hrnot, hsnot⟩ := htwo
        obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
        obtain ⟨hsp, hsd, _⟩ := Nat.mem_primeFactors.mp hs
        exact Or.inr ⟨r, s, hrp, hsp, hrd, hsd, hrs,
          atDepth r hrp hrd hrnot, atDepth s hsp hsd hsnot⟩
    exact (hM₃ n a q hn ha S hS hcard h3simple h8 h17 h17B h17Even h41761 h241
      hq hqne hq3 hqodd hq5 hqUnique hSupply hSeedBound hPowers hMax h17bounds hOther
      p j hp hp3 hpPow hLarge hSquare hFactor hJoint hWieferich hLift hpLarge hcube hCases).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hM₂ n a q hn ha S hS hcard h3simple h8 h17 h17B h17Even h41761 h241
      hq hqne hq3 hqodd hq5 hqUnique hSupply hSeedBound hPowers hMax h17bounds hOther
      p j hp hp3 hpPow hLarge hSquare hFactor hJoint hWieferich hLift hpLarge hcube
      (witness hcube)).trans ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
