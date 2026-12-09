import OMAStatements.S_mo_397653

open OMA.S_mo_397653

namespace OMA.Aux397653

lemma red_of_perfect (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    [PerfectRing R p] (x : R) (n : ℕ) (h : x ^ n = 0) : x = 0 := by
  have hn : n ≤ p ^ n := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 : x ^ (p ^ n) = 0 := pow_eq_zero_of_le hn h
  have h2 : (frobenius R p)^[n] x = (frobenius R p)^[n] 0 := by
    rw [iterate_frobenius, iterate_map_zero, h1]
  exact ((bijective_frobenius R p).injective.iterate n) h2

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

lemma w_cancel (x : WittVector p R) (h : x * (p : WittVector p R) = 0) : x = 0 := by
  rw [← WittVector.verschiebung_frobenius] at h
  have h1 : WittVector.verschiebung (WittVector.frobenius x) =
      WittVector.verschiebung 0 := by rw [h, map_zero]
  have h2 := WittVector.verschiebung_injective p R h1
  have h3 : WittVector.frobenius x = WittVector.frobenius 0 := by rw [h2, map_zero]
  exact (WittVector.frobenius_bijective p R).injective h3

lemma w_cancel_pow (n : ℕ) (x y : WittVector p R)
    (h : (p : WittVector p R) ^ n * x = (p : WittVector p R) ^ n * y) : x = y := by
  induction n generalizing x y with
  | zero => simpa using h
  | succ n ih =>
    have h1 : (p : WittVector p R) ^ n * ((p : WittVector p R) * x)
        = (p : WittVector p R) ^ n * ((p : WittVector p R) * y) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ]; exact h
    have h2 := ih _ _ h1
    have h3 : (x - y) * (p : WittVector p R) = 0 := by
      rw [sub_mul, mul_comm x, mul_comm y, h2, sub_self]
    exact sub_eq_zero.mp (w_cancel _ h3)

lemma w_divp (a : WittVector p R) (h : a.coeff 0 = 0) :
    ∃ c : WittVector p R, a = c * (p : WittVector p R) := by
  have h1 := WittVector.verschiebung_shift a 0 (fun i hi => by
    have : i = 0 := by omega
    subst this; exact h)
  have h2 : a.shift 0 = a := by
    ext n
    simp [WittVector.shift_coeff]
  rw [h2] at h1
  obtain ⟨c, hc⟩ := (WittVector.frobenius_bijective p R).surjective (a.shift 1)
  refine ⟨c, ?_⟩
  rw [← WittVector.verschiebung_frobenius, hc]
  exact h1.symm

lemma w_core [Nontrivial R] (m : ℕ) (hm : ¬ p ∣ m) (a : WittVector p R) :
    a ^ p ≠ (p : WittVector p R) ^ m := by
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    intro ha
    have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc0 : ((p : WittVector p R) ^ (m' + 1)).coeff 0 = 0 := by
      rw [pow_succ]; exact WittVector.mul_charP_coeff_zero _
    have h1 : (a.coeff 0) ^ p = 0 := by
      have := congrArg (fun z : WittVector p R => z.coeff 0) ha
      simp only [hc0] at this
      have h2 : (a ^ p).coeff 0 = (a.coeff 0) ^ p :=
        map_pow (WittVector.constantCoeff (p := p) (R := R)) a p
      rw [← h2]; exact this
    have h3 : a.coeff 0 = 0 := red_of_perfect p _ _ h1
    obtain ⟨c, rfl⟩ := w_divp a h3
    rw [mul_pow] at ha
    by_cases hpm : p ≤ m' + 1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpm
      have hk' : k < m' + 1 := by have := hp.out.pos; omega
      have hnd : ¬ p ∣ k := by
        intro hd; apply hm; rw [hk]; exact dvd_add (dvd_refl p) hd
      apply ih k hk' hnd c
      apply w_cancel_pow p
      have e : (p : WittVector p R) ^ p * (p : WittVector p R) ^ k
          = (p : WittVector p R) ^ (m' + 1) := by rw [← pow_add, ← hk]
      rw [e, mul_comm]; exact ha
    · obtain ⟨d, hd⟩ : ∃ d, p = (m' + 1) + (d + 1) := ⟨p - (m' + 1) - 1, by omega⟩
      have h5 : (p : WittVector p R) ^ (m' + 1) * (c ^ p * (p : WittVector p R) ^ (d + 1))
          = (p : WittVector p R) ^ (m' + 1) * 1 := by
        calc (p : WittVector p R) ^ (m' + 1) * (c ^ p * (p : WittVector p R) ^ (d + 1))
            = c ^ p * ((p : WittVector p R) ^ (m' + 1) * (p : WittVector p R) ^ (d + 1)) := by
              ring
          _ = c ^ p * (p : WittVector p R) ^ p := by rw [← pow_add, ← hd]
          _ = (p : WittVector p R) ^ (m' + 1) * 1 := by rw [ha, mul_one]
      have h6 := w_cancel_pow _ _ _ h5
      have h7 : (c ^ p * (p : WittVector p R) ^ (d + 1)).coeff 0 = 0 := by
        rw [pow_succ, ← mul_assoc]; exact WittVector.mul_charP_coeff_zero _
      rw [h6, WittVector.one_coeff_zero] at h7
      exact one_ne_zero h7

lemma no_hom [Nontrivial R] {S : Type*} [CommRing S] (y : S) (hy : y ^ p = (p : S))
    (f : S →+* Localization.Away (p : WittVector p R)) : False := by
  have hy' : (f y) ^ p = ((p : ℕ) : Localization.Away (p : WittVector p R)) := by
    rw [← map_pow, hy, map_natCast]
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (S := Localization.Away (p : WittVector p R))
    (p : WittVector p R) (f y)
  have hp' : algebraMap (WittVector p R) (Localization.Away (p : WittVector p R))
      (p : WittVector p R) = ((p : ℕ) : Localization.Away (p : WittVector p R)) :=
    map_natCast _ p
  have hle : Submonoid.powers (p : WittVector p R) ≤ nonZeroDivisors (WittVector p R) := by
    rw [Submonoid.powers_le]
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx => w_cancel x (by rw [mul_comm]; exact hx), fun x hx => w_cancel x hx⟩
  have hinj := IsLocalization.injective (Localization.Away (p : WittVector p R)) hle
  have h2 : algebraMap (WittVector p R) (Localization.Away (p : WittVector p R)) (a ^ p)
      = algebraMap (WittVector p R) (Localization.Away (p : WittVector p R))
        ((p : WittVector p R) ^ (n * p + 1)) := by
    rw [map_pow, ← h, mul_pow, hy', map_pow, ← pow_mul, hp', ← pow_succ']
  have h3 := hinj h2
  have hnd : ¬ p ∣ n * p + 1 := by
    intro hd
    have := (Nat.dvd_add_right (dvd_mul_left p n)).mp hd
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  exact w_core (n * p + 1) hnd a h3

end OMA.Aux397653

theorem OMA.solution : type_of% @OMA.S_mo_397653.main := by
  intro p hp
  have : Nontrivial (PreTilt 𝓞_ℂ_[p] p) := (PreTilt.coeff 0).domain_nontrivial
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp.out.pos
  constructor
  · rintro ⟨f⟩
    have hv : Valued.v y ≤ 1 := by
      by_contra h
      push Not at h
      have h1 : 1 < (Valued.v y) ^ p := one_lt_pow₀ h hp.out.ne_zero
      rw [← map_pow, hy, PadicComplex.valuation_p] at h1
      have h2 : (p : NNReal)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
      rw [one_div] at h1
      exact absurd h2 (not_le.mpr h1)
    let yO : 𝓞_ℂ_[p] := ⟨y, (Valuation.mem_valuationSubring_iff _ _).2 hv⟩
    have hyO : yO ^ p = (p : 𝓞_ℂ_[p]) := by
      apply Subtype.ext
      simpa [yO] using hy
    exact OMA.Aux397653.no_hom yO hyO
      ((algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p))
        (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))).comp f)
  · rintro ⟨f⟩
    exact OMA.Aux397653.no_hom y hy f
