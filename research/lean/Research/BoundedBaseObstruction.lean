import Mathlib

/-! Progressions of exponents on which every bounded base fails in OEIS A283450. -/
namespace BoundedBaseObstruction

/-- The divisor obtained by evaluating the expression at exponent two. -/
def divisor (a : ℕ) := 2 * (a^2-1) + 1

/-- One common period for all bases up to B. -/
def period (B : ℕ) := ∏ a ∈ Finset.Icc 2 B, divisor a * (divisor a).totient

private theorem divisor_coprime (a : ℕ) (ha : 2 ≤ a) : a.Coprime (divisor a) := by
  have ht : 1 ≤ a^2 := Nat.pow_pos (by omega)
  have he : divisor a + 1 = 2*a^2 := by
    unfold divisor
    omega
  apply Nat.coprime_of_mul_modEq_one (2*a)
  have hmod : divisor a + 1 ≡ 1 [MOD divisor a] := by simp [Nat.ModEq]
  rwa [he, show 2*a^2 = a*(2*a) by ring] at hmod

theorem period_pos (B : ℕ) : 0 < period B :=
  Finset.prod_pos fun _ _ => Nat.mul_pos (Nat.succ_pos _) (Nat.totient_pos.mpr (Nat.succ_pos _))

/-- A common shift of the exponent and the power preserves an arbitrary
divisor whenever both its modulus and its Euler totient divide the shift. -/
theorem anchor_congr {a h q t : ℕ} (ha : 0<a) (hc : a.Coprime q)
    (hq : q ∣ t) (hφ : q.totient ∣ t) :
    (h+t)*(a^(h+t)-1)+1 ≡ h*(a^h-1)+1 [MOD q] := by
  have he : h+t ≡ h [MOD q] := by
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr hq).add_left h
  have hp : a^(h+t) ≡ a^h [MOD q] := by
    obtain ⟨u,rfl⟩ := hφ
    simpa only [pow_add,pow_mul,one_pow,Nat.mul_one] using
      ((Nat.ModEq.pow_totient hc).pow u).mul_left (a^h)
  exact (he.mul (hp.sub_right (pow_pos ha _) (pow_pos ha _))).add_right 1

theorem anchor_divides {a h q t : ℕ} (ha : 0<a) (hc : a.Coprime q)
    (hd : q ∣ h*(a^h-1)+1) (hq : q ∣ t) (hφ : q.totient ∣ t) :
    q ∣ (h+t)*(a^(h+t)-1)+1 :=
  ((anchor_congr (h:=h) ha hc hq hφ).dvd_iff (dvd_refl q)).mpr hd

theorem value_strict_exp {a h n : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hhn : h < n) :
    h*(a^h-1)+1 < n*(a^n-1)+1 := by
  have hpos : 1 < a^h := one_lt_pow₀ ha (by omega)
  have hmono : a^h ≤ a^n := Nat.pow_le_pow_right (by omega) hhn.le
  exact Nat.add_lt_add_right (lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hhn (show 0 < a^h-1 by omega))
    (Nat.mul_le_mul_left n (show a^h-1 ≤ a^n-1 by omega))) 1

theorem proper_divisor (B a k : ℕ) (h₁ : 2 ≤ a) (h₂ : a ≤ B) (hk : 0 < k) :
    let n := 2 + k * period B
    1 < divisor a ∧ divisor a ∣ n*(a^n-1)+1 ∧ divisor a < n*(a^n-1)+1 := by
  let n := 2 + k * period B
  have hn : 2 < n := by dsimp [n]; have := Nat.mul_pos hk (period_pos B); omega
  have hprod : divisor a * (divisor a).totient ∣ period B :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)
  have hdiv : divisor a ∣ k*period B := (dvd_mul_right _ _).trans (hprod.trans (dvd_mul_left _ _))
  have hphi : (divisor a).totient ∣ k*period B := (dvd_mul_left _ _).trans (hprod.trans (dvd_mul_left _ _))
  have ha2 : 1 < a^2 := one_lt_pow₀ h₁ (by decide)
  refine ⟨?_, anchor_divides (by omega) (divisor_coprime a h₁) dvd_rfl hdiv hphi,
    value_strict_exp h₁ (by decide) hn⟩
  unfold divisor
  omega

/-- A prime witness must exceed the base cutoff at each exponent in the progression. -/
theorem prime_witness_above (B k p : ℕ) (hk : 0 < k) (hp : p.Prime) :
    let n := 2 + k * period B
    (n*(p^n-1)+1).Prime → B < p := by
  dsimp only
  intro hprime
  by_contra! hsmall
  obtain ⟨hbig,hdiv,hlt⟩ := proper_divisor B p k hp.two_le hsmall hk
  rcases (Nat.dvd_prime hprime).mp hdiv with h|h <;> omega

/-- Every total choice of prime witnesses, including the least one when it exists,
exceeds every fixed bound on an entire arithmetic progression. -/
theorem witness_sequence_unbounded (f : ℕ → ℕ)
    (hf : ∀ n ≥ 1, (f n).Prime ∧ (n*((f n)^n-1)+1).Prime) (B : ℕ) :
    0 < period B ∧ ∀ k > 0, B < f (2+k*period B) := by
  refine ⟨period_pos B,fun k hk => ?_⟩
  let n := 2+k*period B
  have ⟨hp,hv⟩ := hf n (by dsimp [n]; omega)
  exact prime_witness_above B k (f n) hk hp hv

end BoundedBaseObstruction
