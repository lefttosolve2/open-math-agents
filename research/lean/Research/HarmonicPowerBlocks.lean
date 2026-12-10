import Research.HarmonicFactorialResidues

/-!
# Residues of A000276 modulo all powers of a prime

The boundary congruence also holds for a composite modulus m. The coefficient
at the end of the rth block is the integer r! H_r, where H_r is the ordinary
harmonic number. This coefficient decides whether the general prime-power
cutoff is sharp.
-/

namespace HarmonicFactorialResidues

/-- The integral scaled harmonic number n! H_n. -/
def harmonicInteger : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * harmonicInteger n + n.factorial

theorem harmonicInteger_eq (n : ℕ) : (harmonicInteger n : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [harmonicInteger]
  | succ n ih =>
    simp only [harmonicInteger, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih,
      Nat.factorial_succ, harmonic_succ]
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

private theorem vanish (m d : ℕ) : (m : ZMod (m ^ d)) ^ d = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private theorem lift_one (m d : ℕ) (a b : ℤ) (h : (a : ZMod (m ^ d)) = b) :
    (m : ZMod (m ^ (d+1))) * a = m * b := by
  have hi := (ZMod.intCast_eq_intCast_iff ..).mp h
  have hx : (m : ℤ) * a ≡ m * b [ZMOD (m ^ (d+1) : ℕ)] := by
    simpa only [Nat.cast_pow, pow_succ', Nat.cast_mul] using (hi.mul_left' (c := (m : ℤ)))
  simpa using (ZMod.intCast_eq_intCast_iff ..).mpr hx

private theorem propagate (m d r : ℕ) (b : ℤ) (u : ℕ → ℤ)
    (init : (u 0 : ZMod (m^(d+1))) = (m : ZMod (m^(d+1))) ^ d * b)
    (step : ∀ k, (u (k+1) : ZMod (m^(d+1))) = ((r : ZMod (m^(d+1)))*m+k+1) * u k)
    (k : ℕ) :
    (u k : ZMod (m^(d+1))) = (m : ZMod (m^(d+1))) ^ d * b * k.factorial := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    rw [step, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (r : ZMod (m^(d+1))) * b * k.factorial * vanish m (d+1)

private theorem block_factorial (m : ℕ) (hm : 0 < m) (r k : ℕ) :
    ((r*m+k).factorial : ZMod (m^(r+1))) =
      (m : ZMod (m^(r+1))) ^ r * ((r.factorial : ZMod (m^(r+1))) * ((m-1).factorial : ZMod (m^(r+1))) ^ r) * k.factorial := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    let z := (m-1).factorial
    let b : ℤ := (r+1).factorial * (z : ℤ) ^ (r+1)
    let u (i : ℕ) : ℤ := ((r+1)*m+i).factorial
    have hprev := ih (m-1)
    have hl := lift_one m (r+1) ((r*m+(m-1)).factorial)
      ((m : ℤ)^r * (r.factorial * (z : ℤ)^r) * z) (by simpa [z] using hprev)
    push_cast at hl
    have hidx : (r+1)*m = (r*m+(m-1))+1 := by rw [Nat.succ_mul]; omega
    have init : (u 0 : ZMod (m^(r+1+1))) = (m : ZMod (m^(r+1+1))) ^ (r+1) * b := by
      dsimp [u,b]
      push_cast
      rw [hidx, Nat.factorial_succ, Nat.cast_mul, ← hidx, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      linear_combination (r+1 : ZMod (m^(r+1+1))) * hl
    have h := propagate m (r+1) (r+1) b u init (fun i => by
      dsimp [u]; rw [← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring) k
    simpa only [u, b, z, Int.cast_natCast, Int.cast_mul, Int.cast_pow] using h

private theorem factorial_vanish (m d k : ℕ) (hm : 0 < m) :
    ((d*m+k).factorial : ZMod (m^d)) = 0 := by
  have h := block_factorial m hm d k
  let f := ZMod.castHom (pow_dvd_pow m (Nat.le_succ d)) (ZMod (m^d))
  have hh := congrArg f h
  simpa only [map_mul, map_natCast, map_pow, vanish, zero_mul] using hh

private theorem block_numerator_from_start (m e : ℕ) (hm : 0 < m)
    (init : (numerator ((e+1)*m) : ZMod (m^(e+1))) =
      (m : ZMod (m^(e+1))) ^ e * (harmonicInteger (e+1) * ((m-1).factorial : ZMod (m^(e+1)))^(e+1)))
    (k : ℕ) :
    (numerator ((e+1)*m+k) : ZMod (m^(e+1))) =
      (m : ZMod (m^(e+1))) ^ e * (harmonicInteger (e+1) * ((m-1).factorial : ZMod (m^(e+1)))^(e+1)) * k.factorial := by
  let b : ℤ := harmonicInteger (e+1) * (((m-1).factorial : ℤ)^(e+1))
  let u (i : ℕ) := numerator ((e+1)*m+i)
  have h := propagate m e (e+1) b u (by simpa [b, u] using init) (fun i => by
    dsimp [u]
    rw [← Nat.add_assoc, numerator]
    push_cast
    rw [factorial_vanish m (e+1) i hm]
    ring) k
  simpa [u, b] using h

private theorem block_numerator (m : ℕ) (hm : 0 < m) (e k : ℕ) :
    (numerator ((e+1)*m+k) : ZMod (m^(e+1))) =
      (m : ZMod (m^(e+1))) ^ e * (harmonicInteger (e+1) * ((m-1).factorial : ZMod (m^(e+1)))^(e+1)) * k.factorial := by
  induction e generalizing k with
  | zero =>
    apply block_numerator_from_start _ _ hm _ k
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have ht : (t : ZMod ((t+1)^1)) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (t+1) ((t+1)^1)).2 (by simp)
    simp only [Nat.zero_add, pow_one, one_mul, pow_zero, Nat.succ_sub_one]
    simp [harmonicInteger, numerator]
    exact mul_eq_zero_of_left ht _
  | succ e ih =>
    apply block_numerator_from_start _ _ hm _ k
    let z := (m-1).factorial
    let last := (e+1)*m+(m-1)
    have hidx : (e+2)*m = last + 1 := by
      dsimp [last]
      rw [show e+2=(e+1)+1 by omega, Nat.succ_mul]
      omega
    have hl := lift_one m (e+1) (numerator last)
      ((m : ℤ)^e * (harmonicInteger (e+1) * (z : ℤ)^(e+1)) * z) (by simpa [z,last] using ih (m-1))
    push_cast at hl
    have hf := block_factorial m hm (e+1) (m-1)
    change ((last.factorial : ZMod (m^(e+1+1)))) = _ at hf
    have he : numerator ((e+2)*m) =
        ((e : ℤ)+2) * m * numerator last + last.factorial := by
      rw [hidx, numerator]
      have hcast : ((e : ℤ)+2) * m = (last : ℤ) + 1 := by exact_mod_cast hidx
      rw [hcast]
    change (numerator ((e+2)*m) : ZMod (m^(e+1+1))) = _
    rw [he]
    push_cast
    rw [hf, harmonicInteger, Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
    dsimp [z] at hl
    push_cast
    linear_combination ((e : ZMod (m^(e+1+1)))+2) * hl

theorem power_residue (m : ℕ) (hm : 0 < m) (e k : ℕ) :
    (term ((e+1)*m+k+2) : ZMod (m^(e+1))) =
      (m : ZMod (m^(e+1))) ^ e * (harmonicInteger (e+1) * ((m-1).factorial : ZMod (m^(e+1)))^(e+1)) * (k+1).factorial := by
  have ht : term ((e+1)*m+k+2) = (((e+1)*m+k+1 : ℕ) : ℤ) * numerator ((e+1)*m+k) := by simp [term]
  rw [ht, Nat.factorial_succ]
  push_cast
  rw [block_numerator m hm]
  linear_combination ((e : ZMod (m^(e+1)))+1) * harmonicInteger (e+1) *
    ((m-1).factorial : ZMod (m^(e+1)))^(e+1) * k.factorial * vanish m (e+1)

/-- Throughout this block, divisibility is decided by the harmonic numerator and k+1. -/
theorem prime_power_zero_iff (p : ℕ) (hp : p.Prime) (e k : ℕ) :
    (p : ℤ) ^ (e+1) ∣ term ((e+1)*p+k+2) ↔
      p ∣ harmonicInteger (e+1) ∨ p ≤ k+1 := by
  have hf : ¬ p ∣ ((p-1).factorial)^(e+1) := by
    intro h
    have hle := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)
    have := hp.two_le
    omega
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (term ((e+1)*p+k+2)) (p^(e+1))).symm
  rw [Nat.cast_pow] at hcast
  rw [hcast, power_residue p hp.pos]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, pow_succ, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)]
  rw [hp.dvd_mul, hp.dvd_mul, hp.dvd_factorial]
  tauto

theorem power_cutoff_sharp_iff (p : ℕ) (hp : p.Prime) (e : ℕ) :
    ¬ (p : ℤ) ^ (e+1) ∣ term ((e+2)*p) ↔ ¬ p ∣ harmonicInteger (e+1) := by
  have h := prime_power_zero_iff p hp e (p-2)
  have htwo := hp.two_le
  have hid : (e+1)*p+(p-2)+2 = (e+2)*p := by
    calc
      _ = (e+1)*p+p := by omega
      _ = _ := by ring
  rw [hid, or_iff_left (by omega)] at h
  exact not_congr h

private theorem first_after_block (p e : ℕ) (hp : p.Prime) :
    (term ((e+2)*p+1) : ZMod (p^(e+2))) =
      (p : ZMod (p^(e+2))) ^ (e+1) *
        ((e+2) * harmonicInteger (e+1) * ((p-1).factorial : ZMod (p^(e+2))) ^ (e+2)) := by
  have htwo := hp.two_le
  let last := (e+1)*p+(p-1)
  have hidx : (e+2)*p = last + 1 := by
    calc
      (e+2)*p = (e+1)*p+p := by ring
      _ = last + 1 := by dsimp [last]; omega
  have he : term ((e+2)*p+1) = (((e : ℤ)+2)*p) * numerator last := by
    simp only [term, Nat.add_sub_cancel]
    have h : (e+2)*p+1-2 = last := by omega
    rw [h]
    push_cast
    rfl
  let z := (p-1).factorial
  have hl := lift_one p (e+1) (numerator last)
    ((p : ℤ)^e * (harmonicInteger (e+1) * (z : ℤ)^(e+1)) * z)
    (by simpa [last,z] using block_numerator p hp.pos e (p-1))
  dsimp [z] at hl
  push_cast at hl
  rw [he]
  push_cast
  linear_combination ((e : ZMod (p^(e+2)))+2) * hl

/-- When the preceding factorial is prime to p, an exceptional coefficient
moves the last nonzero index back to rp+1 exactly. -/
theorem exceptional_cutoff (p e : ℕ) (hp : p.Prime) (he : e+1 < p)
    (hbad : p ∣ harmonicInteger (e+2)) :
    ¬ (p : ℤ) ^ (e+2) ∣ term ((e+2)*p+1) ∧
      ∀ j > (e+2)*p+1, (p : ℤ) ^ (e+2) ∣ term j := by
  constructor
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^(e+2))).2 (by exact_mod_cast hd)
    rw [first_after_block p e hp] at hz
    have hh : p^(e+2) ∣ p^(e+1) * (((e+2)* harmonicInteger (e+1))* ((p-1).factorial)^(e+2)) := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      exact hz
    rw [show p^(e+2) = p^(e+1)*p by rw [← pow_succ], Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at hh
    have hf : ¬p ∣ (p-1).factorial ^ (e+2) := by
      intro h
      have := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)
      have := hp.two_le
      omega
    have hval := (hp.dvd_mul.mp hh).resolve_right hf
    rw [harmonicInteger] at hbad
    have := hp.dvd_factorial.mp ((Nat.dvd_add_right hval).mp hbad)
    omega
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = (e+2)*p+k+2 := ⟨j - ((e+2)*p+2), by omega⟩
    exact (prime_power_zero_iff p hp (e+1) k).2 (Or.inl hbad)

#print axioms exceptional_cutoff
#print axioms power_residue
#print axioms prime_power_zero_iff
#print axioms power_cutoff_sharp_iff

end HarmonicFactorialResidues
