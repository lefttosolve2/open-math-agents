import OMAReductions.R_mo_418864_R1

-- Step mo-418864.R1.H2: hypothesis H2 of reduction mo-418864.R1
-- Credit: @sn31122
-- H2 := ∀ (a b : ℤ) (p s : ℕ), p.Prime → 2 < p → 0 < s →     (¬ (p : ℤ) ∣ a) → (¬ (p : ℤ) ∣ b) →     (a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s]) →     (¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)]) →     (∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ s]) →     ∀ m : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ m]

namespace OMA_mo418864H2

lemma lte (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (s : ℕ) (hs : 0 < s) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (h1 : (p : ℤ) ^ s ∣ c - 1) (h2 : ¬ (p : ℤ) ^ (s + 1) ∣ c - 1)
    (j : ℕ) :
    (p : ℤ) ^ (s + j) ∣ c ^ (p ^ j) - 1 ∧ ¬ (p : ℤ) ^ (s + j + 1) ∣ c ^ (p ^ j) - 1 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpd : (p : ℤ) ∣ c - 1 := (dvd_pow_self (p : ℤ) hs.ne').trans h1
  have hm : emultiplicity (p : ℤ) (c - 1) = (s : ℕ∞) := emultiplicity_eq_coe.2 ⟨h1, h2⟩
  have key := emultiplicity_pow_prime_pow_sub_pow_prime_pow (R := ℤ) (p := p) (x := c) (y := 1)
    hpZ hodd hpd hc j
  rw [one_pow, hm] at key
  have h3 : emultiplicity (p : ℤ) (c ^ p ^ j - 1) = ((s + j : ℕ) : ℕ∞) := by
    rw [key]; push_cast; rfl
  exact emultiplicity_eq_coe.1 h3

lemma sq_dvd (e : ℤ) (j : ℕ) : e ^ 2 ∣ (1 + e) ^ j - 1 - j * e := by
  have h := sq_dvd_add_pow_sub_sub e 1 j
  rw [one_pow, one_pow, one_mul] at h
  rwa [show (1 + e) ^ j - 1 - j * e = (1 + e) ^ j - e * j - 1 by ring]

lemma step (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) (A b d : ℤ) (hA : ¬ (p : ℤ) ∣ A)
    (hd1 : (p : ℤ) ^ m ∣ d - 1) (hd2 : ¬ (p : ℤ) ^ (m + 1) ∣ d - 1)
    (hb : (p : ℤ) ^ m ∣ b - A) :
    ∃ j : ℕ, (p : ℤ) ^ (m + 1) ∣ b - A * d ^ j := by
  obtain ⟨v, hv⟩ := hd1
  obtain ⟨r, hr⟩ := hb
  have hpv : ¬ (p : ℤ) ∣ v := by
    rintro ⟨w, rfl⟩
    exact hd2 ⟨w, by rw [hv]; ring⟩
  have := Fact.mk hp
  have hAv : (A : ZMod p) * (v : ZMod p) ≠ 0 := by
    intro h
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
    exacts [hA h, hpv h]
  refine ⟨((r : ZMod p) / ((A : ZMod p) * (v : ZMod p))).val, ?_⟩
  set j := ((r : ZMod p) / ((A : ZMod p) * (v : ZMod p))).val with hjdef
  have hjc : ((j : ℕ) : ZMod p) = (r : ZMod p) / ((A : ZMod p) * (v : ZMod p)) :=
    ZMod.natCast_zmod_val _
  have hj : (p : ℤ) ∣ r - A * v * j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hjc, mul_div_cancel₀ _ hAv, sub_self]
  have hd : d = 1 + (p : ℤ) ^ m * v := by linarith
  have hX := sq_dvd ((p : ℤ) ^ m * v) j
  have h1 : (p : ℤ) ^ (m + 1) ∣ ((p : ℤ) ^ m * v) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  have h2 : (p : ℤ) ^ (m + 1) ∣ (p : ℤ) ^ m * (r - A * v * j) := by
    rw [pow_succ]; exact mul_dvd_mul_left _ hj
  have e : b - A * d ^ j = (p : ℤ) ^ m * (r - A * v * j)
      - A * ((1 + (p : ℤ) ^ m * v) ^ j - 1 - j * ((p : ℤ) ^ m * v)) := by
    rw [hd]; linear_combination hr
  rw [e]
  exact dvd_sub h2 (dvd_mul_of_dvd_right (h1.trans hX) _)

end OMA_mo418864H2

open OMA_mo418864H2 in
theorem OMA.solution : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa hpb h1 h2 hk m
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc1 : (p : ℤ) ^ s ∣ a ^ (p - 1) - 1 := Int.ModEq.dvd h1.symm
  have hc2 : ¬ (p : ℤ) ^ (s + 1) ∣ a ^ (p - 1) - 1 :=
    fun h => h2 (Int.ModEq.symm (Int.modEq_of_dvd h))
  have hc : ¬ (p : ℤ) ∣ a ^ (p - 1) := fun h => hpa (hpZ.dvd_of_dvd_pow h)
  have claim : ∀ n, s ≤ n → ∃ k : ℕ, (p : ℤ) ^ n ∣ b - a ^ k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      obtain ⟨k, hk⟩ := hk
      exact ⟨k, hk.dvd⟩
    | succ n hn ih =>
      obtain ⟨k, hk'⟩ := ih
      obtain ⟨d1, d2⟩ := lte p hp hp2 s hs (a ^ (p - 1)) hc hc1 hc2 (n - s)
      rw [Nat.add_sub_cancel' hn] at d1 d2
      obtain ⟨j, hj⟩ := step p hp n (by omega) (a ^ k) b _
        (fun h => hpa (hpZ.dvd_of_dvd_pow h)) d1 d2 hk'
      refine ⟨k + (p - 1) * p ^ (n - s) * j, ?_⟩
      rwa [show a ^ (k + (p - 1) * p ^ (n - s) * j) = a ^ k * ((a ^ (p - 1)) ^ p ^ (n - s)) ^ j by
        rw [pow_add, pow_mul, pow_mul]]
  obtain ⟨k, hk2⟩ := claim (m + s) (by omega)
  exact ⟨k, Int.modEq_of_dvd ((pow_dvd_pow _ (by omega : m ≤ m + s)).trans hk2)⟩
