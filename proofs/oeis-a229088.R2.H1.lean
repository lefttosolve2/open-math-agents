import OMAReductions.R_oeis_a229088_R2

-- Step oeis-a229088.R2.H1: the even case of A229088.
-- For even k = 2h the divisor sum and the non-divisor sum add up to h(2h+1),
-- so their residues mod k add up to h or 3h; equal residues then means the
-- residue is k/4 or 3k/4, which is exactly gcd(sigma(k), k) = k/4.

open OMA.S_oeis_a229088

theorem OMA.a229088_even_key (h r t : ℕ) (hr : r < 2*h) (ht : t < 2*h)
    (hs : r + t = h ∨ r + t = 3*h) :
    r = t ↔ 4 * Nat.gcd r (2*h) = 2*h := by
  constructor
  · rintro rfl
    rcases hs with hs | hs
    · have e : 2*h = r*4 := by omega
      rw [e, Nat.gcd_eq_left (Dvd.intro 4 rfl)]
      ring
    · obtain ⟨m, hm⟩ : ∃ m, h = 2*m := ⟨h/2, by omega⟩
      have e1 : r = 3*m := by omega
      have e2 : 2*h = 4*m := by omega
      rw [e1, e2, Nat.gcd_mul_right 3 m 4]
      norm_num
  · intro hg
    have hpos : 0 < Nat.gcd r (2*h) := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_left r (2*h)
    generalize hG : Nat.gcd r (2*h) = g at hg hm hpos
    have h4 : 2*h = g*4 := by omega
    have hm4 : m < 4 := by
      by_contra hc
      have : g*4 ≤ g*m := Nat.mul_le_mul_left g (by omega)
      omega
    have hgm : Nat.gcd (g*m) (g*4) = g * Nat.gcd m 4 := Nat.gcd_mul_left g m 4
    rw [← hm, ← h4, hG] at hgm
    have hc : Nat.gcd m 4 = 1 := by
      have : g * 1 = g * Nat.gcd m 4 := by rw [Nat.mul_one]; exact hgm
      exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
    interval_cases m
    · norm_num at hc
    · omega
    · norm_num at hc
    · omega

theorem OMA.solution : OMA.R_oeis_a229088_R2.H1 := by
  intro k hk he
  obtain ⟨h, rfl⟩ : ∃ h, k = 2*h := ⟨k/2, by obtain ⟨j, hj⟩ := he; omega⟩
  have htot := OMA.R_oeis_a229088_R2.total (k := 2*h) (by omega)
  have hsum : ArithmeticFunction.sigma 1 (2*h) + antisigma (2*h) = h + (2*h)*h := by
    rw [htot, show (2*h)*(2*h+1) = (h + (2*h)*h)*2 by ring, Nat.mul_div_cancel _ (by norm_num)]
  have hk0 : 0 < 2*h := by omega
  unfold IsTerm
  rw [and_iff_right hk0]
  generalize ArithmeticFunction.sigma 1 (2*h) = s at hsum ⊢
  generalize antisigma (2*h) = a at hsum ⊢
  have hr : s % (2*h) < 2*h := Nat.mod_lt _ hk0
  have ht : a % (2*h) < 2*h := Nat.mod_lt _ hk0
  have hmod : (s % (2*h) + a % (2*h)) % (2*h) = h := by
    rw [← Nat.add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hs : s % (2*h) + a % (2*h) = h ∨ s % (2*h) + a % (2*h) = 3*h := by
    rcases OMA.R_oeis_a229088_R2.rem_options (k := 2*h) (u := s % (2*h) + a % (2*h)) hk0
      (by omega) with e | ⟨e, le⟩
    · rw [e] at hmod; omega
    · rw [e] at hmod; omega
  rw [Nat.gcd_comm, Nat.gcd_rec]
  exact OMA.a229088_even_key h _ _ hr ht hs
