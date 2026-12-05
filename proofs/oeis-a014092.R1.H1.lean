import OMAReductions.R_oeis_a014092_R1

namespace OMA.A014092H1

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

def DATA : ℕ := 0xc26070280c0e050181406070280c0e050184c0e050181c0a030280c060b0e81c0a030381406130682c1a070280c0a0301814061f0682c26070280c160b0381406030280c0e050180c0e050181c0a0303814060b0581c0a030181c0a030280c060501834161703814060d0582c0e050180c0a030182c16070280c06070280c0e050181406070280c0e050180c160b0381406030381406050184c1a0b0681c0a030280c06050180c0a030981c0a030381406050181c0a030181406070280c06070280c0e050181406030280c0e050180c0e050181406030280c06050180c0602

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, m, data =>
    let p := data &&& 511
    let n := 2 * m
    decide (p ≤ n) && isP p && isP (n - p) && checkAll k (m + 1) (data >>> 9)

theorem checkAll_ok : checkAll 199 2 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ k m data, checkAll k m data = true →
    ∀ t, m ≤ t → t < m + k → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = 2 * t := by
  intro k
  induction k with
  | zero => intro m data _ t h1 h2; omega
  | succ k ih =>
    intro m data hc t h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · refine ⟨data &&& 511, 2 * m - (data &&& 511), isP_prime _ hc.1.1.2, isP_prime _ hc.1.2, ?_⟩
      omega
    · exact ih (m + 1) (data >>> 9) hc.2 t (by omega) (by omega)

end OMA.A014092H1

theorem OMA.solution : OMA.R_oeis_a014092_R1.H1 := by
  intro n hle hgt hnot
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · exfalso
    have h2m : n = 2 * m := by omega
    obtain ⟨p, q, hp, hq, hsum⟩ := OMA.A014092H1.checkAll_sound 199 2 OMA.A014092H1.DATA
      OMA.A014092H1.checkAll_ok m (by omega) (by omega)
    exact hnot p q hp hq (by omega)
  · exact hodd
