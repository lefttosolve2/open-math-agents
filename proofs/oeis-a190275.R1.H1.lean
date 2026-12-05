import OMAReductions.R_oeis_a190275_R1

namespace OMA.A190275H1

def PMASK : ℕ := 159085582874019712269820766380
def PPRIM : ℕ := 2305567963945518424753102147331756070

def isP (p : ℕ) : Bool :=
  if p ≤ 100 then (PMASK >>> p) &&& 1 == 1
  else decide (p < 10201) && (Nat.gcd p PPRIM == 1)

theorem mask_spec : ∀ p < 101, ((PMASK >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem prim_spec : ∀ r < 101, (PMASK >>> r) &&& 1 = 1 → PPRIM % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : (PMASK >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [mask_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isP_prime (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  split_ifs at h with hp
  · exact (small_prime_iff p hp).mp (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr100 : p.minFac ≤ 100 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
      omega
    have hrP : p.minFac ∣ PPRIM :=
      Nat.dvd_of_mod_eq_zero (prim_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [h.2] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

def DATA : ℕ := 0x30000000000000000000300000000000000b000000000500000000000000200000000000000300000000000000000005000000000000005000000000d0000200000000000000000000000070000000000000020000000000000000000000000000000000200000000050000200000000070000000000000000000000000000000000500000000000000000000000020000300000000030000000000000030001700000000000000200000000000000500000000000000200000000000000000000000020000b000000000000002000000000300003000000000200000000000000000000000000000200000000000000000000000000000300003000000000200002000000000000000000000000200017000000000000005000000000000002000000000500000000000000200000000000000300003000000000000000000000001300002000000000000003000000000200000000000000000000000000000000002000000000b0000200000000050000200000000020000000000000000000300000000000000200000000030000000000000050000200000000020000000000000030000300000000000000200000000000000300000000020000200000000020000000000000020000300000000000000200000000030000200000000020000200000000020000200002

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, p, data =>
    let q := data &&& 1023
    (if q == 0 then !isP p
     else
       let r := (p - 1) * q - 1
       isP q && isP r && decide (q < r) && decide (p * q = q + r + 1)) &&
    checkAll k (p + 1) (data >>> 10)

theorem checkAll_ok : checkAll 398 3 DATA = true := by decide +kernel

theorem isP_complete (p : ℕ) (hp : p ≤ 400) (hpr : p.Prime) : isP p = true := by
  unfold isP
  split_ifs with h100
  · exact beq_iff_eq.mpr ((small_prime_iff p h100).mpr hpr)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    by_contra hne
    have hpos : 0 < Nat.gcd p PPRIM := Nat.gcd_pos_of_pos_left _ hpr.pos
    have hq := Nat.minFac_prime (by omega : Nat.gcd p PPRIM ≠ 1)
    have hqp : (Nat.gcd p PPRIM).minFac ∣ p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    rcases hpr.eq_one_or_self_of_dvd _ hqp with h1 | hself
    · exact hq.ne_one h1
    · have hpP : p ∣ PPRIM := hself ▸ dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hle100 : p ≤ 100 := by
        have hgt : ∀ r ≤ 100, r.Prime → p ≠ r := fun r hr _ => by omega
        -- Actually p divides PPRIM, and every prime factor of PPRIM is <= 100
        have hfac : PPRIM = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * (31 * (37 * (41 * (43 * (47 * (53 * (59 * (61 * (67 * (71 * (73 * (79 * (83 * (89 * (97)))))))))))))))))))))))) := by decide
        rw [hfac] at hpP
        repeat (rcases hpr.dvd_mul.mp hpP with h1 | hpP; · (have := Nat.le_of_dvd (by omega) h1; omega))
        have := Nat.le_of_dvd (by omega) hpP; omega
      omega

theorem checkAll_sound : ∀ k p data, p + k ≤ 401 → checkAll k p data = true →
    ∀ m, p ≤ m → m < p + k → m.Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m * q = q + r + 1 := by
  intro k
  induction k with
  | zero => intro p data _ _ m h1 h2; omega
  | succ k ih =>
    intro p data hbound hc m h1 h2 hm
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set q := data &&& 1023
      by_cases hq0 : q = 0
      · have hc1 := hc.1
        rw [hq0] at hc1
        simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hc1
        have hp_true := isP_complete p (by omega) hm
        rw [hp_true] at hc1
        exact absurd hc1 (by decide)
      · have hc1 := hc.1
        have hq0b : (q == 0) = false := beq_false_of_ne hq0
        rw [hq0b] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc1
        exact ⟨q, (p - 1) * q - 1, isP_prime _ hc1.1.1.1, isP_prime _ hc1.1.1.2, hc1.1.2, hc1.2⟩
    · exact ih (p + 1) (data >>> 10) (by omega) hc.2 m (by omega) (by omega) hm

end OMA.A190275H1

theorem OMA.solution : OMA.R_oeis_a190275_R1.H1 := by
  intro p hle hp h2
  exact OMA.A190275H1.checkAll_sound 398 3 OMA.A190275H1.DATA (by omega) OMA.A190275H1.checkAll_ok p (by omega) (by omega) hp
