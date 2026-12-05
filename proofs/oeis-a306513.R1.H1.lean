import OMAReductions.R_oeis_a306513_R1

namespace OMA.A306513H1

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

def DATA : ℕ := 0xc070140301c0500c0b044070140301c0500c0301c0500c070140302c2f01c0500c070140304c110440d02c0b01c0500c030340b04c070140301c0500c0500c0d01c0500c0500c1f01c0500c0d02c0d01c0500c0500c030140304c070140301c0500c0500c070140300c0b02c070140300c0b044070140303407014030140304c070140301c0500c0500c070140301c0500c1301c0500c07014030140300c0b074070140301c0500c130340b03407014030140300c0500c1f0340b04c070140302c0b01c0500c030140301c0500c0301c0500c070140301c0500c0b02c070140300c07014030140300c0500c0d02c1701c0500c0d02c0b01c0500c030140300c0b02c070140300c070140301c0500c0500c070140301c0500c0302c0b01c0500c0301c0500c0500c130340b03407014030140300c0500c030140304c070140301c0500c0500c070140300c0500c070140300c070140301c0500c0500c030140301c0500c0301c0500c0500c030140300c0500c03

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, data =>
    let p := data &&& 1023
    let r := 2 * n + 2 - p
    decide (p < r) && isP p && isP r && checkAll k (n + 1) (data >>> 10)

theorem checkAll_ok : checkAll 298 3 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ k n data, checkAll k n data = true →
    ∀ m, n ≤ m → m < n + k →
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * m := by
  intro k
  induction k with
  | zero => intro n data _ m h1 h2; omega
  | succ k ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set p := data &&& 1023
      set r := 2 * n + 2 - p
      have hp : p.Prime := isP_prime p hc.1.1.2
      have hr : r.Prime := isP_prime r hc.1.2
      have hlt : p < r := hc.1.1.1
      refine ⟨p, r, hp.pos, hr.pos, (Nat.coprime_primes hp hr).mpr (by omega), ?_⟩
      rw [Nat.totient_prime hp, Nat.totient_prime hr]
      have hp2 := hp.two_le
      have hr2 := hr.two_le
      omega
    · exact ih (n + 1) (data >>> 10) hc.2 m (by omega) (by omega)

end OMA.A306513H1

theorem OMA.solution : OMA.R_oeis_a306513_R1.H1 := by
  intro n h1 h300
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
  by_cases hn2 : n = 2
  · subst hn2; exact ⟨3, 4, by decide, by decide, by decide, by decide⟩
  exact OMA.A306513H1.checkAll_sound 298 3 OMA.A306513H1.DATA OMA.A306513H1.checkAll_ok n (by omega) (by omega)
