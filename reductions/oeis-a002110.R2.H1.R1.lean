import OMAReductions.R_oeis_a002110_R2

/-!
# Small-modulus certification (`3 ≤ D ≤ 12`) and CRT reduction (`156 ≤ D`, `12 ∣ D`, mod-4 split) for `oeis-a002110.R2.H1`

Strengthens `OMA.R_oeis_a002110_R2.H1` (`∃ C : ℕ, ∀ D a : ℕ, 3 ≤ D → a.Coprime D → ...`):
1. **Unconditional elimination of all `44` reduced residue classes `3 ≤ D ≤ 12`**:
   Certifies an explicit consecutive-prime pair `(p, q)` (all `≤ 15727 < 138^2`) with `p ≡ a [MOD D]`,
   `q ≡ a [MOD D]`, and `q - p ≤ 4 * D` for every `3 ≤ D ≤ 12` and `a.Coprime D`.
2. **CRT normalization (`13 ≤ D` → `156 ≤ D'`, `12 ∣ D'`, `0 < a' < D'`)**:
   Maps any `(D, a)` with `13 ≤ D` and `a.Coprime D` to `D' = 12 * D` and `a' ≡ a [MOD D]` with
   `a'.Coprime (12 * D)`, `0 < a' < D'`, losing at most a factor of `12` in `C`.
3. **Mod-4 residue split (`H1` / `H2`)**:
   Splits `156 ≤ D`, `12 ∣ D`, `0 < a < D`, `a.Coprime D` cleanly into `a % 4 = 1` (`H1`) and `a % 4 = 3` (`H2`).
-/

namespace OMA.R_oeis_a002110_R2_H1_R1

open OMA.S_oeis_a002110

-- 1. Verified primality certificate up to 18899 (< 138^2)

private def primesLt138 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private lemma tiny_primes_lt_13 : ∀ d : Fin 13, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
  decide +kernel

private lemma primesLt138_ok : ∀ q ∈ primesLt138, Nat.Prime q := by
  intro q hq
  have hchk : primesLt138.all (fun n =>
      2 ≤ n && n < 138 && ([2, 3, 5, 7, 11] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq138⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm13 : q.minFac < 13 := by nlinarith
  have hmm := tiny_primes_lt_13 ⟨q.minFac, hm13⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private lemma prime_of_le_18899 (q : ℕ) (hq2 : 2 ≤ q) (hqle : q ≤ 18899)
    (hchk : (q ∈ primesLt138 || primesLt138.all (fun d => q % d != 0)) = true) : Nat.Prime q := by
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  rcases hchk with hmem | hdivs
  · exact primesLt138_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm138 : q.minFac < 138 := by nlinarith
    have hcomp : (List.range 138).all (fun d =>
        d < 2 || d ∈ primesLt138 || ([2, 3, 5, 7, 11] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm138)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

private lemma composite_gap_of_witnesses (p gap : ℕ) (ws : List ℕ)
    (hlen : ws.length = gap - 1)
    (hchk : (List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
      (List.range' 1 (gap - 1)) ws).all id = true) :
    ∀ r : ℕ, p < r → r < p + gap → ¬ r.Prime := by
  intro r hpr hrq hrp
  have hi : r - p - 1 < gap - 1 := by omega
  have h1 : r - p - 1 < (List.range' 1 (gap - 1)).length := by simp [hi]
  have h2 : r - p - 1 < ws.length := by omega
  rw [List.all_eq_true] at hchk
  have hmem : (1 < ws[r - p - 1] && ws[r - p - 1] < p + (1 + (r - p - 1)) &&
      (p + (1 + (r - p - 1))) % ws[r - p - 1] == 0) ∈
      List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
        (List.range' 1 (gap - 1)) ws := by
    rw [List.mem_iff_getElem]
    exact ⟨r - p - 1, by simp [hi, h2], by simp only [List.getElem_zipWith, List.getElem_range', one_mul]⟩
  have hrow := hchk _ hmem
  simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  obtain ⟨⟨hq1, hqlt⟩, hmod⟩ := hrow
  have heq : p + (1 + (r - p - 1)) = r := by omega
  rw [heq] at hqlt hmod
  rcases hrp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- 2. Certified table of all 44 reduced residue classes for 3 ≤ D ≤ 12 (with C0 = 4)

private def smallModTable : List (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [
    (3, 1, 31, 37, [2, 3, 2, 5, 2]),
    (3, 2, 23, 29, [2, 5, 2, 3, 2]),
    (4, 1, 13, 17, [2, 3, 2]),
    (4, 3, 7, 11, [2, 3, 2]),
    (5, 1, 181, 191, [2, 3, 2, 5, 2, 11, 2, 3, 2]),
    (5, 2, 337, 347, [2, 3, 2, 11, 2, 7, 2, 3, 2]),
    (5, 3, 283, 293, [2, 3, 2, 7, 2, 17, 2, 3, 2]),
    (5, 4, 139, 149, [2, 3, 2, 11, 2, 5, 2, 3, 2]),
    (6, 1, 31, 37, [2, 3, 2, 5, 2]),
    (6, 5, 23, 29, [2, 5, 2, 3, 2]),
    (7, 1, 113, 127, [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2]),
    (7, 2, 317, 331, [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2]),
    (7, 3, 773, 787, [2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2]),
    (7, 4, 3833, 3847, [2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2]),
    (7, 5, 2357, 2371, [2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2]),
    (7, 6, 293, 307, [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2]),
    (8, 1, 89, 97, [2, 7, 2, 3, 2, 5, 2]),
    (8, 3, 491, 499, [2, 17, 2, 3, 2, 7, 2]),
    (8, 5, 389, 397, [2, 17, 2, 3, 2, 5, 2]),
    (8, 7, 359, 367, [2, 19, 2, 3, 2, 5, 2]),
    (9, 1, 523, 541, [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2]),
    (9, 2, 5483, 5501, [2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2]),
    (9, 4, 1381, 1399, [2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2]),
    (9, 5, 1913, 1931, [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2]),
    (9, 7, 1069, 1087, [2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2]),
    (9, 8, 1259, 1277, [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2]),
    (10, 1, 181, 191, [2, 3, 2, 5, 2, 11, 2, 3, 2]),
    (10, 3, 283, 293, [2, 3, 2, 7, 2, 17, 2, 3, 2]),
    (10, 7, 337, 347, [2, 3, 2, 11, 2, 7, 2, 3, 2]),
    (10, 9, 139, 149, [2, 3, 2, 11, 2, 5, 2, 3, 2]),
    (11, 1, 2311, 2333, [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 17, 2, 3, 2]),
    (11, 2, 10111, 10133, [2, 3, 2, 5, 2, 67, 2, 3, 2, 29, 2, 53, 2, 3, 2, 13, 2, 7, 2, 3, 2]),
    (11, 3, 6427, 6449, [2, 3, 2, 59, 2, 7, 2, 3, 2, 41, 2, 47, 2, 3, 2, 17, 2, 5, 2, 3, 2]),
    (11, 4, 1951, 1973, [2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2]),
    (11, 5, 2557, 2579, [2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2]),
    (11, 6, 3229, 3251, [2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2]),
    (11, 7, 1129, 1151, [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2]),
    (11, 8, 15683, 15727, [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2]),
    (11, 9, 8017, 8039, [2, 3, 2, 13, 2, 71, 2, 3, 2, 23, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2]),
    (11, 10, 3739, 3761, [2, 3, 2, 19, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2]),
    (12, 1, 661, 673, [2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2]),
    (12, 5, 509, 521, [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2]),
    (12, 7, 199, 211, [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2]),
    (12, 11, 467, 479, [2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2])
  ]

private lemma smallModTable_chk :
    smallModTable.all (fun row =>
      let D := row.1
      let a := row.2.1
      let p := row.2.2.1
      let q := row.2.2.2.1
      let ws := row.2.2.2.2
      ((3 ≤ D && D ≤ 12 && a < D) &&
      (2 ≤ p && p ≤ 18899 && (p ∈ primesLt138 || primesLt138.all (fun d => p % d != 0))) &&
      (2 ≤ q && q ≤ 18899 && (q ∈ primesLt138 || primesLt138.all (fun d => q % d != 0)))) &&
      ((p < q && p % D == a && q % D == a && q - p ≤ D * 4) &&
      (ws.length == q - p - 1 &&
      (List.zipWith (fun d w => 1 < w && w < p + d && (p + d) % w == 0)
        (List.range' 1 (q - p - 1)) ws).all id))) = true := by
  decide +kernel

private lemma all_small_mod_covered :
    (List.range' 3 10).all (fun D =>
      (List.range D).all (fun a =>
        (Nat.gcd a D != 1) || smallModTable.any (fun row => row.1 == D && row.2.1 == a))) = true := by
  decide +kernel

private lemma small_mod_witness (D a : ℕ) (hD3 : 3 ≤ D) (hD12 : D ≤ 12) (hcop : a.Coprime D) :
    ∃ p q : ℕ,
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧
      p ≡ a [MOD D] ∧ q ≡ a [MOD D] ∧ q - p ≤ D * 4 := by
  have hall := all_small_mod_covered
  rw [List.all_eq_true] at hall
  have hD_mem : D ∈ List.range' 3 10 := List.mem_range'.mpr ⟨D - 3, by omega, by omega⟩
  have hD_row := hall D hD_mem
  rw [List.all_eq_true] at hD_row
  have ha_mem : a % D ∈ List.range D := List.mem_range.mpr (Nat.mod_lt a (by omega))
  have ha_row := hD_row (a % D) ha_mem
  rw [Bool.or_eq_true, bne_iff_ne, List.any_eq_true] at ha_row
  have hgcd : Nat.gcd (a % D) D = 1 := by
    rw [← Nat.gcd_rec D a, Nat.gcd_comm]
    exact hcop
  rcases ha_row with hne | ⟨row, hrow_mem, hmatch⟩
  · exact absurd hgcd hne
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hmatch
    obtain ⟨hrD, hra⟩ := hmatch
    have hchk := smallModTable_chk
    rw [List.all_eq_true] at hchk
    have hok := hchk row hrow_mem
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨_, ⟨⟨hp2, hple⟩, hpchk⟩⟩, ⟨⟨hq2, hqle⟩, hqchk⟩⟩, ⟨⟨⟨⟨hpq, hpm⟩, hqm⟩, hgap⟩, ⟨hlen, hws⟩⟩⟩
    have hp_prime : Nat.Prime row.2.2.1 := prime_of_le_18899 row.2.2.1 hp2 hple hpchk
    have hq_prime : Nat.Prime row.2.2.2.1 := prime_of_le_18899 row.2.2.2.1 hq2 hqle hqchk
    have hno : ∀ r : ℕ, row.2.2.1 < r → r < row.2.2.2.1 → ¬ r.Prime := by
      intro r h1 h2
      have h2' : r < row.2.2.1 + (row.2.2.2.1 - row.2.2.1) := by omega
      exact composite_gap_of_witnesses row.2.2.1 (row.2.2.2.1 - row.2.2.1) row.2.2.2.2 hlen hws r h1 h2'
    refine ⟨row.2.2.1, row.2.2.2.1, ⟨hp_prime, hq_prime, hpq, hno⟩, ?_, ?_, ?_⟩
    · change row.2.2.1 % D = a % D
      rw [hrD, hra] at hpm
      exact hpm
    · change row.2.2.2.1 % D = a % D
      rw [hrD, hra] at hqm
      exact hqm
    · rw [hrD] at hgap
      exact hgap

-- 3. CRT normalization (13 ≤ D → 156 ≤ D' ∧ 12 ∣ D') and mod-4 split

private lemma shift_coprime_6_mod :
    ∀ a6 D6 : Fin 6, (a6.1 % 2 = 1 ∨ D6.1 % 2 = 1) → (a6.1 % 3 ≠ 0 ∨ D6.1 % 3 ≠ 0) →
      ∃ k : Fin 6, (a6.1 + k.1 * D6.1) % 2 = 1 ∧ (a6.1 + k.1 * D6.1) % 3 ≠ 0 := by
  decide

private lemma crt_lift_12 {D a : ℕ} (hD : 13 ≤ D) (hcop : a.Coprime D) :
    ∃ a' : ℕ, 0 < a' ∧ a' < 12 * D ∧ a'.Coprime (12 * D) ∧ a' % D = a % D ∧
      (a' % 4 = 1 ∨ a' % 4 = 3) := by
  have h2 : a % 2 = 1 ∨ D % 2 = 1 := by
    by_contra hnot
    have h2a : 2 ∣ a := by omega
    have h2d : 2 ∣ D := by omega
    have := Nat.dvd_gcd h2a h2d
    rw [hcop] at this
    omega
  have h3 : a % 3 ≠ 0 ∨ D % 3 ≠ 0 := by
    by_contra hnot
    have h3a : 3 ∣ a := by omega
    have h3d : 3 ∣ D := by omega
    have := Nat.dvd_gcd h3a h3d
    rw [hcop] at this
    omega
  have ha6 : (a % 6) % 2 = 1 ∨ (D % 6) % 2 = 1 := by omega
  have ha3 : (a % 6) % 3 ≠ 0 ∨ (D % 6) % 3 ≠ 0 := by omega
  obtain ⟨k, hk2, hk3⟩ := shift_coprime_6_mod ⟨a % 6, Nat.mod_lt a (by decide)⟩
    ⟨D % 6, Nat.mod_lt D (by decide)⟩ ha6 ha3
  dsimp only at hk2 hk3
  set x := a + k.1 * D
  have hxmod6 : x % 6 = (a % 6 + k.1 * (D % 6)) % 6 := by
    dsimp only [x]
    simp [Nat.add_mod, Nat.mul_mod]
  have hxm2 : x % 2 = (x % 6) % 2 := by omega
  have hxm3 : x % 3 = (x % 6) % 3 := by omega
  have hx2 : x % 2 = 1 := by rw [hxm2, hxmod6]; omega
  have hx3 : x % 3 ≠ 0 := by rw [hxm3, hxmod6]; omega
  set D' := 12 * D
  set a' := x % D'
  have hD'_pos : 0 < D' := by omega
  have ha'_lt : a' < D' := Nat.mod_lt x hD'_pos
  have ha'_mod_D : a' % D = a % D := by
    dsimp only [a', D']
    rw [Nat.mod_mod_of_dvd x ⟨12, by ring⟩]
    exact Nat.add_mul_mod_self_right a k.1 D
  have ha'_2 : a' % 2 = 1 := by
    have : a' % 2 = x % 2 := Nat.mod_mod_of_dvd x ⟨6 * D, by dsimp [D']; ring⟩
    omega
  have ha'_3 : a' % 3 ≠ 0 := by
    have : a' % 3 = x % 3 := Nat.mod_mod_of_dvd x ⟨4 * D, by dsimp [D']; ring⟩
    omega
  have ha'_cop : a'.Coprime D' := by
    by_contra hnc
    obtain ⟨r, hrp, hra', hrD'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrx : r ∣ x := by
      have hx_eq : D' * (x / D') + a' = x := Nat.div_add_mod x D'
      rw [← hx_eq]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hrD' _) hra'
    rcases hrp.dvd_mul.mp hrD' with hr12 | hrD
    · have hr_le : r ≤ 12 := Nat.le_of_dvd (by decide) hr12
      have hr23 : r = 2 ∨ r = 3 :=
        (by decide : ∀ m : Fin 13, Nat.Prime m.1 → m.1 ∣ 12 → m.1 = 2 ∨ m.1 = 3)
          ⟨r, by omega⟩ hrp hr12
      rcases hr23 with rfl | rfl
      · exact absurd (Nat.mod_eq_zero_of_dvd hra') (by omega)
      · exact absurd (Nat.mod_eq_zero_of_dvd hra') ha'_3
    · have hra : r ∣ a := by
        have hkD : r ∣ k.1 * D := dvd_mul_of_dvd_right hrD k.1
        exact (Nat.dvd_add_left hkD).mp hrx
      have := Nat.dvd_gcd hra hrD
      rw [hcop] at this
      exact hrp.not_dvd_one this
  have ha'_pos : 0 < a' := by
    by_contra h0
    have ha'0 : a' = 0 := by omega
    rw [ha'0] at ha'_cop
    simp at ha'_cop
    omega
  have ha'_4 : a' % 4 = 1 ∨ a' % 4 = 3 := by omega
  exact ⟨a', ha'_pos, ha'_lt, ha'_cop, ha'_mod_D, ha'_4⟩

def H1 : Prop :=
  ∃ C : ℕ, ∀ D a : ℕ, 156 ≤ D → 12 ∣ D → 0 < a → a < D → a % 4 = 1 → a.Coprime D →
    ∃ p q : ℕ,
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧
      p ≡ a [MOD D] ∧ q ≡ a [MOD D] ∧ q - p ≤ D * C

def H2 : Prop :=
  ∃ C : ℕ, ∀ D a : ℕ, 156 ≤ D → 12 ∣ D → 0 < a → a < D → a % 4 = 3 → a.Coprime D →
    ∃ p q : ℕ,
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧
      p ≡ a [MOD D] ∧ q ≡ a [MOD D] ∧ q - p ≤ D * C

theorem main : H1 → H2 → OMA.R_oeis_a002110_R2.H1 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩
  refine ⟨max 4 (12 * max C1 C2), fun D a hD3 hcop => ?_⟩
  by_cases hD12 : D ≤ 12
  · obtain ⟨p, q, hpq, hpm, hqm, hgap⟩ := small_mod_witness D a hD3 hD12 hcop
    refine ⟨p, q, hpq, hpm, hqm, le_trans hgap ?_⟩
    exact Nat.mul_le_mul_left D (le_max_left 4 _)
  · have hD13 : 13 ≤ D := by omega
    obtain ⟨a', ha'_pos, ha'_lt, ha'_cop, ha'_mod, ha'_4⟩ := crt_lift_12 hD13 hcop
    have hD'_156 : 156 ≤ 12 * D := by omega
    have hD'_12 : 12 ∣ 12 * D := ⟨D, rfl⟩
    have hfinish : ∀ (C : ℕ) (hC_le : C ≤ max C1 C2)
        (hex : ∃ p q : ℕ,
          (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧
          p ≡ a' [MOD 12 * D] ∧ q ≡ a' [MOD 12 * D] ∧ q - p ≤ (12 * D) * C),
        ∃ p q : ℕ,
          (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime) ∧
          p ≡ a [MOD D] ∧ q ≡ a [MOD D] ∧ q - p ≤ D * max 4 (12 * max C1 C2) := by
      intro C hC_le ⟨p, q, hpq, hpm, hqm, hgap⟩
      refine ⟨p, q, hpq, ?_, ?_, ?_⟩
      · change p % D = a % D
        rw [← ha'_mod, ← Nat.mod_mod_of_dvd p (dvd_mul_left D 12),
          ← Nat.mod_mod_of_dvd a' (dvd_mul_left D 12)]
        exact congrArg (· % D) hpm
      · change q % D = a % D
        rw [← ha'_mod, ← Nat.mod_mod_of_dvd q (dvd_mul_left D 12),
          ← Nat.mod_mod_of_dvd a' (dvd_mul_left D 12)]
        exact congrArg (· % D) hqm
      · calc q - p
            ≤ (12 * D) * C := hgap
          _ = D * (12 * C) := by ring
          _ ≤ D * (12 * max C1 C2) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left 12 hC_le)
          _ ≤ D * max 4 (12 * max C1 C2) := Nat.mul_le_mul_left D (le_max_right 4 _)
    rcases ha'_4 with h1 | h3
    · exact hfinish C1 (le_max_left C1 C2) (hC1 (12 * D) a' hD'_156 hD'_12 ha'_pos ha'_lt h1 ha'_cop)
    · exact hfinish C2 (le_max_right C1 C2) (hC2 (12 * D) a' hD'_156 hD'_12 ha'_pos ha'_lt h3 ha'_cop)

end OMA.R_oeis_a002110_R2_H1_R1
