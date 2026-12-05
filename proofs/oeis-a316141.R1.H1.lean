import OMAReductions.R_oeis_a316141_R1

namespace OMA.A316141H1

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

def DATA : ℕ := 0x416171312161115351334161413121311113113121131123413121311113116151312113112351312161116171312113116151914161413121311161119151312113113121311161113121911193515371334161b13121911161516151914123413121311161113121311113116151914123413121311161119151312161119124312161113121911123513121911161413121311113116151914161413121311113119171312113113121911161716151912461416151312161113121311113113121311113113121911161419151312161116171312161113121911161413121311113113121131123413121311161116151312161112351312161113121311113113121131161413121311161116151312161113121311113113121311113113121311131111311

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let w := data &&& 255
    let k := w &&& 15
    let m := (w >>> 4) &&& 15
    let prod := Nat.fib k * OMA.S_oeis_a316141.lucas m
    let p := n - prod
    decide (0 < k) && decide (0 < m) && decide (prod ≤ n) && decide (p ≠ 2) && isP p &&
    checkAll c (n + 1) (data >>> 8)

theorem checkAll_ok : checkAll 297 4 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ x, n ≤ x → x < n + c →
      ∃ p k m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * OMA.S_oeis_a316141.lucas m = x := by
  intro c
  induction c with
  | zero => intro n data _ x h1 h2; omega
  | succ c ih =>
    intro n data hc x h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set w := data &&& 255
      set k := w &&& 15
      set m := (w >>> 4) &&& 15
      set prod := Nat.fib k * OMA.S_oeis_a316141.lucas m
      refine ⟨n - prod, k, m, isP_prime _ hc.1.2, hc.1.1.2, hc.1.1.1.1.1, hc.1.1.1.1.2, ?_⟩
      have hle : prod ≤ n := hc.1.1.1.2
      omega
    · exact ih (n + 1) (data >>> 8) hc.2 x (by omega) (by omega)

end OMA.A316141H1

theorem OMA.solution : OMA.R_oeis_a316141_R1.H1 := by
  intro n hle h3
  exact OMA.A316141H1.checkAll_sound 297 4 OMA.A316141H1.DATA OMA.A316141H1.checkAll_ok n (by omega) (by omega)
