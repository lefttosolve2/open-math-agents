import OMAReductions.R_oeis_a027697_R2

namespace OMA.A027697R2H1

def PMASK : ℕ := 9054380
def PPRIM : ℕ := 223092870

def isP (p : ℕ) : Bool :=
  if p ≤ 23 then (PMASK >>> p) &&& 1 == 1
  else decide (p < 576) && (Nat.gcd p PPRIM == 1)

theorem mask_spec : ∀ p < 24, ((PMASK >>> p) &&& 1 = 1 ↔ (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

theorem prim_spec : ∀ r < 24, (PMASK >>> r) &&& 1 = 1 → PPRIM % r = 0 := by
  decide +kernel

theorem small_prime_iff (p : ℕ) (hp : p ≤ 23) : (PMASK >>> p) &&& 1 = 1 ↔ p.Prime := by
  rw [mask_spec p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

theorem isP_iff (p : ℕ) (hp : p < 576) : isP p = true ↔ p.Prime := by
  unfold isP
  split_ifs with h23
  · rw [beq_iff_eq]; exact small_prime_iff p h23
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro ⟨_, hg⟩
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hr := Nat.minFac_prime (by omega : p ≠ 1)
      have hr23 : p.minFac ≤ 23 := by
        by_contra hc
        have := Nat.pow_le_pow_left (show 24 ≤ p.minFac by omega) 2
        omega
      have hrP : p.minFac ∣ PPRIM :=
        Nat.dvd_of_mod_eq_zero (prim_spec _ (by omega) ((small_prime_iff _ hr23).mpr hr))
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
      rw [hg] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hpr
      refine ⟨hp, ?_⟩
      by_contra hne
      have hd : 1 < Nat.gcd p PPRIM := by
        have hpos : 0 < Nat.gcd p PPRIM := Nat.gcd_pos_of_pos_left _ hpr.pos
        omega
      have hq := Nat.minFac_prime (by omega : Nat.gcd p PPRIM ≠ 1)
      have hqp : (Nat.gcd p PPRIM).minFac ∣ p := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      rcases hpr.eq_one_or_self_of_dvd _ hqp with h1 | hself
      · exact hq.ne_one h1
      · have hpP : p ∣ PPRIM := hself ▸ dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hple : p ≤ 23 := by
          -- Every prime dividing PPRIM is <= 23
          have hmem : ∀ r, r.Prime → r ∣ PPRIM → r ≤ 23 := by
            intro r hr hrd
            have hfac : PPRIM = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) := by decide
            rw [hfac] at hrd
            repeat (rcases hr.dvd_mul.mp hrd with h1 | hrd; · (have := Nat.le_of_dvd (by omega) h1; omega))
            have := Nat.le_of_dvd (by omega) hrd; omega
          exact hmem p hpr hpP
        omega

def isOdiousB (p : ℕ) : Bool := isP p && (OMA.S_oeis_a027697.s2 p % 2 == 1)
def isEvilB (p : ℕ) : Bool := isP p && (OMA.S_oeis_a027697.s2 p % 2 == 0)

theorem isOdiousB_iff (p : ℕ) (hp : p < 576) :
    isOdiousB p = true ↔ p.Prime ∧ Odd (OMA.S_oeis_a027697.s2 p) := by
  simp only [isOdiousB, Bool.and_eq_true, beq_iff_eq, isP_iff p hp, Nat.odd_iff]

theorem isEvilB_iff (p : ℕ) (hp : p < 576) :
    isEvilB p = true ↔ p.Prime ∧ Even (OMA.S_oeis_a027697.s2 p) := by
  simp only [isEvilB, Bool.and_eq_true, beq_iff_eq, isP_iff p hp, Nat.even_iff]

def countB (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countB f n + if f n then 1 else 0

theorem countB_eq_natCount (f : ℕ → Bool) (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (hiff : ∀ k < N, f k = true ↔ P k) : ∀ m ≤ N, countB f m = Nat.count P m := by
  intro m
  induction m with
  | zero => intro _; simp [countB]
  | succ m ih =>
    intro hm
    rw [countB, Nat.count_succ, ih (by omega)]
    have h1 := hiff m (by omega)
    by_cases hfm : f m = true
    · rw [if_pos hfm, if_pos (h1.mp hfm)]
    · rw [if_neg hfm, if_neg (fun hp => hfm (h1.mpr hp))]

theorem odious_eq (n a : ℕ) (ha : a < 576 ∧ isOdiousB a = true) (hc : countB isOdiousB a = n - 1) :
    OMA.S_oeis_a027697.odious n = a := by
  unfold OMA.S_oeis_a027697.odious
  have hP : a.Prime ∧ Odd (OMA.S_oeis_a027697.s2 a) := (isOdiousB_iff a ha.1).mp ha.2
  have hcnt : Nat.count (fun p => p.Prime ∧ Odd (OMA.S_oeis_a027697.s2 p)) a = n - 1 := by
    rw [← countB_eq_natCount isOdiousB _ 576 (fun k hk => isOdiousB_iff k hk) a (by omega), hc]
  rw [← hcnt, Nat.nth_count hP]

theorem evil_eq (n a : ℕ) (ha : a < 576 ∧ isEvilB a = true) (hc : countB isEvilB a = n - 1) :
    OMA.S_oeis_a027697.evil n = a := by
  unfold OMA.S_oeis_a027697.evil
  have hP : a.Prime ∧ Even (OMA.S_oeis_a027697.s2 a) := (isEvilB_iff a ha.1).mp ha.2
  have hcnt : Nat.count (fun p => p.Prime ∧ Even (OMA.S_oeis_a027697.s2 p)) a = n - 1 := by
    rw [← countB_eq_natCount isEvilB _ 576 (fun k hk => isEvilB_iff k hk) a (by omega), hc]
  rw [← hcnt, Nat.nth_count hP]

end OMA.A027697R2H1

theorem OMA.solution : OMA.R_oeis_a027697_R2.H1 := by
  intro n hle h1 h2
  open OMA.A027697R2H1 in
  interval_cases n
  · have ho : OMA.S_oeis_a027697.odious 1 = 2 := odious_eq 1 2 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 1 = 3 := evil_eq 1 3 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · exact absurd rfl h2
  · have ho : OMA.S_oeis_a027697.odious 3 = 11 := odious_eq 3 11 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 3 = 17 := evil_eq 3 17 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 4 = 13 := odious_eq 4 13 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 4 = 23 := evil_eq 4 23 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 5 = 19 := odious_eq 5 19 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 5 = 29 := evil_eq 5 29 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 6 = 31 := odious_eq 6 31 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 6 = 43 := evil_eq 6 43 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 7 = 37 := odious_eq 7 37 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 7 = 53 := evil_eq 7 53 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 8 = 41 := odious_eq 8 41 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 8 = 71 := evil_eq 8 71 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 9 = 47 := odious_eq 9 47 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 9 = 83 := evil_eq 9 83 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 10 = 59 := odious_eq 10 59 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 10 = 89 := evil_eq 10 89 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 11 = 61 := odious_eq 11 61 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 11 = 101 := evil_eq 11 101 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 12 = 67 := odious_eq 12 67 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 12 = 113 := evil_eq 12 113 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 13 = 73 := odious_eq 13 73 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 13 = 139 := evil_eq 13 139 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 14 = 79 := odious_eq 14 79 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 14 = 149 := evil_eq 14 149 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 15 = 97 := odious_eq 15 97 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 15 = 163 := evil_eq 15 163 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 16 = 103 := odious_eq 16 103 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 16 = 197 := evil_eq 16 197 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 17 = 107 := odious_eq 17 107 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 17 = 257 := evil_eq 17 257 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 18 = 109 := odious_eq 18 109 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 18 = 263 := evil_eq 18 263 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 19 = 127 := odious_eq 19 127 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 19 = 269 := evil_eq 19 269 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 20 = 131 := odious_eq 20 131 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 20 = 277 := evil_eq 20 277 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 21 = 137 := odious_eq 21 137 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 21 = 281 := evil_eq 21 281 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 22 = 151 := odious_eq 22 151 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 22 = 293 := evil_eq 22 293 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 23 = 157 := odious_eq 23 157 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 23 = 311 := evil_eq 23 311 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 24 = 167 := odious_eq 24 167 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 24 = 317 := evil_eq 24 317 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 25 = 173 := odious_eq 25 173 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 25 = 337 := evil_eq 25 337 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 26 = 179 := odious_eq 26 179 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 26 = 347 := evil_eq 26 347 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 27 = 181 := odious_eq 27 181 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 27 = 349 := evil_eq 27 349 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 28 = 191 := odious_eq 28 191 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 28 = 353 := evil_eq 28 353 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 29 = 193 := odious_eq 29 193 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 29 = 359 := evil_eq 29 359 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
  · have ho : OMA.S_oeis_a027697.odious 30 = 199 := odious_eq 30 199 (by decide +kernel) (by decide +kernel)
    have he : OMA.S_oeis_a027697.evil 30 = 373 := evil_eq 30 373 (by decide +kernel) (by decide +kernel)
    rw [ho, he]; decide
