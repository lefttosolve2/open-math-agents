import OMAReductions.R_oeis_a400541_R1

namespace OMA.A400541H1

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

def DATA : ℕ := 0x70140301c0500c0b044070140301c0500c0301c0500c070140302c2f01c0500c070140304c110440d02c0b01c0500c030340b04c070140301c0500c0500c0d01c0500c0500c1f01c0500c0d02c0d01c0500c0500c030140304c070140301c0500c0500c070140300c0b02c070140300c0b044070140303407014030140304c070140301c0500c0500c070140301c0500c1301c0500c07014030140300c0b074070140301c0500c130340b03407014030140300c0500c1f0340b04c070140302c0b01c0500c030140301c0500c0301c0500c070140301c0500c0b02c070140300c07014030140300c0500c0d02c1701c0500c0d02c0b01c0500c030140300c0b02c070140300c070140301c0500c0500c070140301c0500c0302c0b01c0500c0301c0500c0500c130340b03407014030140300c0500c030140304c070140301c0500c0500c070140300c0500c070140300c070140301c0500c0500c030140301c0500c0301c0500c0500c030140300c0500c0300c02

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let p := data &&& 1023
    decide (p ≤ 2 * n) && isP p && isP (2 * n - p) && checkAll c (n + 1) (data >>> 10)

theorem checkAll_ok : checkAll 299 2 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * m ∧
        Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set p := data &&& 1023
      set q := 2 * n - p
      have hp : p.Prime := isP_prime p hc.1.1.2
      have hq : q.Prime := isP_prime q hc.1.2
      refine ⟨p, q, hp.pos, hq.pos, by omega, ?_, ?_⟩
      · rw [ArithmeticFunction.cardFactors_apply_prime hp]; exact odd_one
      · rw [ArithmeticFunction.cardFactors_apply_prime hq]; exact odd_one
    · exact ih (n + 1) (data >>> 10) hc.2 m (by omega) (by omega)

end OMA.A400541H1

theorem OMA.solution : OMA.R_oeis_a400541_R1.H1 := by
  intro n hle h2
  exact OMA.A400541H1.checkAll_sound 299 2 OMA.A400541H1.DATA OMA.A400541H1.checkAll_ok n h2 (by omega)
