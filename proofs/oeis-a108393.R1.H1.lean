import OMAReductions.R_oeis_a108393_R1

namespace OMA.A108393H1

def MASKA : ℕ := 159085582874019712269820766380
def PRIMA : ℕ := 2305567963945518424753102147331756070
def PRIMB : ℕ := 27237454335755454347413752140294916935374725097005761150679454860786699655469390301011902996430662095644303335975413488091323620792741179701239244522153017499952988564761881

def isSmallP (p : ℕ) : Bool :=
  if p ≤ 100 then (MASKA >>> p) &&& 1 == 1
  else decide (p ≤ 503) && (Nat.gcd p PRIMA == 1)

def isBigP (p : ℕ) : Bool :=
  if p ≤ 503 then isSmallP p
  else decide (p < 254016) && (Nat.gcd p PRIMA == 1) && (Nat.gcd p PRIMB == 1)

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

theorem isSmallP_iff (p : ℕ) (hp : p ≤ 503) : isSmallP p = true ↔ p.Prime := by
  unfold isSmallP
  split_ifs with h100
  · rw [beq_iff_eq]; exact small_prime_iff p h100
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro ⟨_, hg⟩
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
      rw [hg] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hpr
      refine ⟨hp, ?_⟩
      by_contra hne
      have hpos : 0 < Nat.gcd p PRIMA := Nat.gcd_pos_of_pos_left _ hpr.pos
      have hq := Nat.minFac_prime (by omega : Nat.gcd p PRIMA ≠ 1)
      have hqp : (Nat.gcd p PRIMA).minFac ∣ p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      rcases hpr.eq_one_or_self_of_dvd _ hqp with h1 | hself
      · exact hq.ne_one h1
      · have hpP : p ∣ PRIMA := hself ▸ dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hfac : PRIMA = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * (23 * (29 * (31 * (37 * (41 * (43 * (47 * (53 * (59 * (61 * (67 * (71 * (73 * (79 * (83 * (89 * (97)))))))))))))))))))))))) := by decide
        rw [hfac] at hpP
        repeat (rcases hpr.dvd_mul.mp hpP with h1 | hpP; · (have := Nat.le_of_dvd (by omega) h1; omega))
        have := Nat.le_of_dvd (by omega) hpP; omega

theorem primB_spec : ∀ r < 504, 100 < r → Nat.gcd r PRIMA = 1 → PRIMB % r = 0 := by
  decide +kernel

theorem isBigP_prime (p : ℕ) (h : isBigP p = true) : p.Prime := by
  unfold isBigP at h
  split_ifs at h with hp
  · exact (isSmallP_iff p hp).mp h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hlt, hgA⟩, hgB⟩ := h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hr := Nat.minFac_prime (by omega : p ≠ 1)
    have hr503 : p.minFac ≤ 503 := by
      by_contra hc
      have := Nat.pow_le_pow_left (show 504 ≤ p.minFac by omega) 2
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

def DATA : ℕ := 0x8000000000c00004000000001c00000000000001800004030000600000000050000003800008000000600c00000000000201c0000000000030000000002000090000000002000000180000c000000100000010000000001400000040000700400000000000a0000000c00000000000000001000010080000400000000000000001000000000001002000010000000c050000001000000090000001c00000000000801400000010000201000024000000000000008000000000000020040000100800000000000300800000050000000400004000000500000008070000000000014010000002000010000000000000000000000201400004050000100000000020000000000008000000100c00004000000500c0000005000000040001002000010000000802000000000000c010000100800004010041

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, p, data =>
    let k := data &&& 31
    (if k == 0 then !isSmallP p || p == 23 || p == 83 || p == 113
     else decide (1 ≤ k) && isBigP (p ^ 2 + k ^ 2) && decide (p ^ 2 + k ^ 2 < (p + 1) ^ 2)) &&
    checkAll c (p + 1) (data >>> 5)

theorem checkAll_ok : checkAll 499 2 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c p data, p + c ≤ 501 → checkAll c p data = true →
    ∀ m, p ≤ m → m < p + c → m.Prime → m ∉ ({23, 83, 113, 811} : Finset ℕ) →
      ∃ k : ℕ, 1 ≤ k ∧ (m ^ 2 + k ^ 2).Prime ∧ m ^ 2 + k ^ 2 < (m + 1) ^ 2 := by
  intro c
  induction c with
  | zero => intro p data _ _ m h1 h2; omega
  | succ c ih =>
    intro p data hbound hc m h1 h2 hm hexcl
    simp only [checkAll, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set k := data &&& 31
      have hc1 := hc.1
      by_cases hk0 : k = 0
      · rw [hk0] at hc1
        simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc1
        have hp_true : isSmallP p = true := (isSmallP_iff p (by omega)).mpr hm
        rcases hc1 with (hnp | rfl) | rfl
        · rcases hnp with hnp | rfl
          · rw [hp_true] at hnp; exact absurd hnp (by decide)
          · exact absurd (by decide : (23 : ℕ) ∈ ({23, 83, 113, 811} : Finset ℕ)) hexcl
        · exact absurd (by decide : (83 : ℕ) ∈ ({23, 83, 113, 811} : Finset ℕ)) hexcl
        · exact absurd (by decide : (113 : ℕ) ∈ ({23, 83, 113, 811} : Finset ℕ)) hexcl
      · have hk0b : (k == 0) = false := beq_false_of_ne hk0
        rw [hk0b] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc1
        exact ⟨k, hc1.1.1, isBigP_prime _ hc1.1.2, hc1.2⟩
    · exact ih (p + 1) (data >>> 5) (by omega) hc.2 m (by omega) (by omega) hm hexcl

end OMA.A108393H1

theorem OMA.solution : OMA.R_oeis_a108393_R1.H1 := by
  intro p hle hp hexcl
  have hp2 := hp.two_le
  exact OMA.A108393H1.checkAll_sound 499 2 OMA.A108393H1.DATA (by omega) OMA.A108393H1.checkAll_ok
    p (by omega) (by omega) hp hexcl
