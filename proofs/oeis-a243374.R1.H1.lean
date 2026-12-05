import OMAReductions.R_oeis_a243374_R1

namespace OMA.A243374H1

def MASKA : ℕ := 159085582874019712269820766380
def PRIMA : ℕ := 2305567963945518424753102147331756070
def PRIMB : ℕ := 1276313217141851929770138247158026460007395248264443955994517575367993391279170246651185064859902035365250975835400936711739802252329677

def isSmallP (p : ℕ) : Bool :=
  if p ≤ 100 then (MASKA >>> p) &&& 1 == 1
  else decide (p ≤ 421) && (Nat.gcd p PRIMA == 1)

def isBigP (p : ℕ) : Bool :=
  if p ≤ 421 then isSmallP p
  else decide (p < 178084) && (Nat.gcd p PRIMA == 1) && (Nat.gcd p PRIMB == 1)

theorem maskA_spec : ∀ p < 101, ((MASKA >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem primA_spec : ∀ r < 101, (MASKA >>> r) &&& 1 = 1 → PRIMA % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 100) : (MASKA >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [maskA_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isSmallP_prime (p : ℕ) (h : isSmallP p = true) : p.Prime := by
  unfold isSmallP at h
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
    have hrP : p.minFac ∣ PRIMA :=
      Nat.dvd_of_mod_eq_zero (primA_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
    rw [h.2] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

theorem primB_spec : ∀ r < 422, 100 < r → Nat.gcd r PRIMA = 1 → PRIMB % r = 0 := by
  decide +kernel

theorem isBigP_prime (p : ℕ) (h : isBigP p = true) : p.Prime := by
  unfold isBigP at h
  split_ifs at h with hp
  · exact isSmallP_prime p h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hlt, hgA⟩, hgB⟩ := h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr421 : p.minFac ≤ 421 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 422 ≤ p.minFac by omega) 2
      omega
    by_cases hr100 : p.minFac ≤ 100
    · have hrP : p.minFac ∣ PRIMA :=
        Nat.dvd_of_mod_eq_zero (primA_spec _ (by omega) ((small_prime_iff _ hr100).mpr hr))
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
      rw [hgA] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
    · have hrcop : Nat.gcd p.minFac PRIMA = 1 := by
        by_contra hne
        have hpos : 0 < Nat.gcd p.minFac PRIMA := Nat.gcd_pos_of_pos_left _ hr.pos
        have hq := Nat.minFac_prime (by omega : Nat.gcd p.minFac PRIMA ≠ 1)
        have hqr : (Nat.gcd p.minFac PRIMA).minFac ∣ p.minFac :=
          dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        rcases hr.eq_one_or_self_of_dvd _ hqr with h1 | hself
        · exact hq.ne_one h1
        · have hrP : p.minFac ∣ PRIMA := hself ▸ dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
          have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
          rw [hgA] at hd
          exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
      have hrB : p.minFac ∣ PRIMB :=
        Nat.dvd_of_mod_eq_zero (primB_spec _ (by omega) (by omega) hrcop)
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrB
      rw [hgB] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)

def DATA : ℕ := 0x90001b0000000001000030001100001000000000d000010001500007000000009500025000030001d00000000130000900007000090000000001000010002f0000d00000000150003b000150000300000000270003300001000070000000001000030000300001000000000b0006d000010002100000000010004d0000100001000000000b000010001700007000000000900001000130001100000000030000900031000030000000001000070000300001000000003300013000010000900000000270000900007000030000000007000010001b00001000000000b0000d00007000030000000001000030000700001000000000100001

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let k := data &&& 1023
    (if n % 10 == 1 || n % 10 == 3 || n % 10 == 7 || n % 10 == 9 then
      decide (0 < k) && isBigP (OMA.S_oeis_a243374.cat n k) && isBigP (OMA.S_oeis_a243374.cat k n)
     else true) && checkAll c (n + 1) (data >>> 10)

theorem checkAll_ok : checkAll 200 1 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c →
      (m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9) →
      ∃ k : ℕ, 0 < k ∧ (OMA.S_oeis_a243374.cat m k).Prime ∧ (OMA.S_oeis_a243374.cat k m).Prime := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2 hdig
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · have hcond : (n % 10 == 1 || n % 10 == 3 || n % 10 == 7 || n % 10 == 9) = true := by
        rcases hdig with h | h | h | h <;> simp [h]
      have hc1 := hc.1
      rw [hcond] at hc1
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc1
      exact ⟨data &&& 1023, hc1.1.1, isBigP_prime _ hc1.1.2, isBigP_prime _ hc1.2⟩
    · exact ih (n + 1) (data >>> 10) hc.2 m (by omega) (by omega) hdig

end OMA.A243374H1

theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := by
  intro n hle hpos hdig
  exact OMA.A243374H1.checkAll_sound 200 1 OMA.A243374H1.DATA OMA.A243374H1.checkAll_ok n (by omega) (by omega) hdig
