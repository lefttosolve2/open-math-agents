import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H2.R1.H4.R1.H1.R1.H1`: Gaussian integer quartic descent

For every prime `r ≥ 5` and prime power `c = q ^ k` (`q % 16 = 1`, `Odd k`), any coprime
solution `a ^ 4 + b ^ 4 = c ^ r` factors in `GaussianInt` (`ℤ[i]`) as
`a ^ 2 + i * b ^ 2 = (u + i * v) ^ r` with `Int.gcd u v = 1` and `c = u ^ 2 + v ^ 2`.
An induction on odd exponents `r = 2 * k + 1` gives `a ^ 2 = u * P`, `b ^ 2 = v * Q` with
`P ≡ (-1) ^ k * r * v ^ (2 * k) (mod u ^ 2)` and `Q ≡ r * u ^ (2 * k) (mod v ^ 2)`, forcing
`(u.natAbs, v.natAbs)` to be `(s ^ 2, t ^ 2)`, `(r * s ^ 2, t ^ 2)`, or `(s ^ 2, r * t ^ 2)`
and hence `c = s ^ 4 + t ^ 4`, `c = r ^ 2 * s ^ 4 + t ^ 4`, or `c = s ^ 4 + r ^ 2 * t ^ 4`.
-/

namespace BealGaussianH1Aux

lemma exists_pow_of_mul_eq_pow_nat {x y m n : ℕ} (hcop : x.Coprime y)
    (hmul : x * y = m ^ n) : ∃ u v : ℕ, x = u ^ n ∧ y = v ^ n := by
  have h1 : IsUnit (gcd x y) := by
    have : gcd x y = 1 := hcop
    rw [this]; exact isUnit_one
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow h1 hmul
  have h2 : IsUnit (gcd y x) := by
    have : gcd y x = 1 := hcop.symm
    rw [this]; exact isUnit_one
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow h2 (mul_comm x y ▸ hmul)
  exact ⟨u, v, (associated_iff_eq.mp hu).symm, (associated_iff_eq.mp hv).symm⟩

lemma isCoprime_gaussian_conj {a b c r : ℕ} (hab : a.Coprime b) (hc_odd : c % 2 = 1)
    (heq : a ^ 4 + b ^ 4 = c ^ r) :
    IsCoprime (⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩ : GaussianInt)
      (⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩ : GaussianInt) := by
  let α : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  let β : GaussianInt := ⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩
  have hmul : α * β = ((c : ℤ) : GaussianInt) ^ r := by
    have h1 : α * β = ⟨(a : ℤ) ^ 4 + (b : ℤ) ^ 4, 0⟩ := by
      ext <;> simp [α, β] <;> ring
    have h2 : ((c : ℤ) : GaussianInt) ^ r = ⟨(c : ℤ) ^ r, 0⟩ := by
      rw [← Int.cast_pow]; rfl
    rw [h1, h2]
    have heqZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
    rw [heqZ]
  have hcop_ab2 : IsCoprime ((a : ℤ) ^ 2) ((b : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr hab).pow
  obtain ⟨x, y, hxy⟩ := hcop_ab2
  have hcomb : ((x : GaussianInt) + (y : GaussianInt) * ⟨0, -1⟩) * α +
      ((x : GaussianInt) - (y : GaussianInt) * ⟨0, -1⟩) * β = 2 := by
    have hxyG : (x : GaussianInt) * ((a : ℤ) ^ 2 : GaussianInt) +
        (y : GaussianInt) * ((b : ℤ) ^ 2 : GaussianInt) = 1 := by
      exact_mod_cast hxy
    have hadd : α + β = 2 * ((a : ℤ) : GaussianInt) ^ 2 := by
      ext <;> simp [α, β, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hsub : (α - β) * ⟨0, -1⟩ = 2 * ((b : ℤ) : GaussianInt) ^ 2 := by
      ext <;> simp [α, β, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    linear_combination 2 * hxyG + (x : GaussianInt) * hadd + (y : GaussianInt) * hsub
  have hcop2c : IsCoprime (2 : ℤ) (c : ℤ) := by
    refine ⟨-((c : ℤ) / 2), 1, ?_⟩
    omega
  have hcop2α : IsCoprime (2 : GaussianInt) α := by
    have h2cr : IsCoprime (2 : GaussianInt) (((c : ℤ) : GaussianInt) ^ r) := by
      simpa using (hcop2c.map (Int.castRingHom GaussianInt)).pow_right (n := r)
    rw [← hmul] at h2cr
    exact h2cr.of_mul_right_left
  obtain ⟨p, q, hpq⟩ := hcop2α
  refine ⟨p * ((x : GaussianInt) + (y : GaussianInt) * ⟨0, -1⟩) + q,
    p * ((x : GaussianInt) - (y : GaussianInt) * ⟨0, -1⟩), ?_⟩
  linear_combination p * hcomb + hpq

lemma gaussian_unit_eq_pow_odd {u : GaussianIntˣ} {r : ℕ} (hr : Odd r) :
    ∃ w : GaussianInt, w ^ r = (u : GaussianInt) := by
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by
    have h1 : Zsqrtd.norm (u : GaussianInt) * Zsqrtd.norm ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    have hn1 : 0 ≤ Zsqrtd.norm (u : GaussianInt) := GaussianInt.norm_nonneg _
    exact Int.eq_one_of_mul_eq_one_right hn1 h1
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have : Zsqrtd.norm (u : GaussianInt) = (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 := by
      simp [Zsqrtd.norm]; ring
    linarith
  have hcases : (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
    have hre_bnd : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hre : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 := by
      omega
    rcases hre with hr1 | hrm1 | hr0
    · left; ext <;> [exact hr1; nlinarith]
    · right; left; ext <;> [exact hrm1; nlinarith]
    · have him_bnd : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have him : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 := by
        have hne0 : (u : GaussianInt).im ≠ 0 := by
          intro h0; rw [hr0, h0] at hsq; norm_num at hsq
        omega
      rcases him with hi1 | him1
      · right; right; left; ext <;> [exact hr0; exact hi1]
      · right; right; right; ext <;> [exact hr0; exact him1]
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by ext <;> decide
  have hmi4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by ext <;> decide
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hr; omega
  have hdiv : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  rcases hcases with h | h | h | h
  · refine ⟨1, ?_⟩; rw [one_pow, h]; rfl
  · refine ⟨-1, ?_⟩; rw [hr.neg_one_pow, h]; ext <;> simp
  · rcases hr4 with h1 | h3
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hdiv, h1, pow_add, pow_mul, hi4, one_pow, one_mul, pow_one, h]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hdiv, h3, pow_add, pow_mul, hmi4, one_pow, one_mul, h]
      ext <;> decide
  · rcases hr4 with h1 | h3
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hdiv, h1, pow_add, pow_mul, hmi4, one_pow, one_mul, pow_one, h]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hdiv, h3, pow_add, pow_mul, hi4, one_pow, one_mul, h]
      ext <;> decide

lemma gaussian_pow_of_fourth_sum {a b c r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc_odd : c % 2 = 1) (hr : Odd r) (heq : a ^ 4 + b ^ 4 = c ^ r) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ Int.gcd u v = 1 ∧ (c : ℤ) = u ^ 2 + v ^ 2 ∧
      (⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩ : GaussianInt) = (⟨u, v⟩ : GaussianInt) ^ r := by
  let α : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  let β : GaussianInt := ⟨(a : ℤ) ^ 2, -((b : ℤ) ^ 2)⟩
  have hcop : IsCoprime α β := isCoprime_gaussian_conj hab hc_odd heq
  have hmul : α * β = ((c : ℤ) : GaussianInt) ^ r := by
    have h1 : α * β = ⟨(a : ℤ) ^ 4 + (b : ℤ) ^ 4, 0⟩ := by
      ext <;> simp [α, β] <;> ring
    have h2 : ((c : ℤ) : GaussianInt) ^ r = ⟨(c : ℤ) ^ r, 0⟩ := by
      rw [← Int.cast_pow]; rfl
    rw [h1, h2]
    have heqZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
    rw [heqZ]
  obtain ⟨γ, ε, hε⟩ := exists_associated_pow_of_associated_pow_mul hcop
    (show Associated (((c : ℤ) : GaussianInt) ^ r) (α * β) by rw [hmul])
  obtain ⟨w, hw⟩ := gaussian_unit_eq_pow_odd (u := ε) hr
  let z : GaussianInt := γ * w
  have hz_pow : z ^ r = α := by
    dsimp [z]; rw [mul_pow, hw]; exact hε
  refine ⟨z.re, z.im, ?_, ?_, ?_, ?_, ?_⟩
  · intro hu0
    have hz0 : z = ⟨0, z.im⟩ := by ext <;> [exact hu0; rfl]
    have hre0 : (z ^ r).re = 0 := by
      rw [hz0]
      obtain ⟨k, rfl⟩ := hr
      have hsq : (⟨0, z.im⟩ : GaussianInt) ^ 2 = ⟨-(z.im ^ 2), 0⟩ := by
        ext <;> simp [sq]
      have hpow : (⟨0, z.im⟩ : GaussianInt) ^ (2 * k + 1) =
          ⟨0, (-(z.im ^ 2)) ^ k * z.im⟩ := by
        rw [pow_succ, pow_mul, hsq]
        have hcast : (⟨-(z.im ^ 2), 0⟩ : GaussianInt) ^ k = ⟨(-(z.im ^ 2)) ^ k, 0⟩ := by
          change ((-(z.im ^ 2) : ℤ) : GaussianInt) ^ k = _
          rw [← Int.cast_pow]; rfl
        rw [hcast]; ext <;> simp
      rw [hpow]
    rw [hz_pow] at hre0
    simp [α] at hre0; omega
  · intro hv0
    have hz0 : z = ⟨z.re, 0⟩ := by ext <;> [rfl; exact hv0]
    have him0 : (z ^ r).im = 0 := by
      rw [hz0]
      have hcast : (⟨z.re, 0⟩ : GaussianInt) ^ r = ⟨z.re ^ r, 0⟩ := by
        change ((z.re : ℤ) : GaussianInt) ^ r = _
        rw [← Int.cast_pow]; rfl
      rw [hcast]
    rw [hz_pow] at him0
    simp [α] at him0; omega
  · by_contra hnc
    set l := (Int.gcd z.re z.im).minFac
    have hl : l.Prime := Nat.minFac_prime hnc
    have hlre : (l : ℤ) ∣ z.re :=
      (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left z.re z.im)
    have hlim : (l : ℤ) ∣ z.im :=
      (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right z.re z.im)
    obtain ⟨u', hu'⟩ := hlre
    obtain ⟨v', hv'⟩ := hlim
    have hldvd : ((l : ℤ) : GaussianInt) ∣ z := ⟨⟨u', v'⟩, by ext <;> simp [hu', hv']⟩
    have hr0 : r ≠ 0 := by obtain ⟨k, rfl⟩ := hr; omega
    have hlα : ((l : ℤ) : GaussianInt) ∣ α := by
      rw [← hz_pow]; exact dvd_pow hldvd hr0
    obtain ⟨q, hq⟩ := hlα
    have hla2 : (l : ℤ) ∣ (a : ℤ) ^ 2 := ⟨q.re, by
      have := congrArg Zsqrtd.re hq; simpa [α] using this⟩
    have hlb2 : (l : ℤ) ∣ (b : ℤ) ^ 2 := ⟨q.im, by
      have := congrArg Zsqrtd.im hq; simpa [α] using this⟩
    have hla : l ∣ a := hl.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast hla2))
    have hlb : l ∣ b := hl.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by exact_mod_cast hlb2))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hla, hlb⟩) hab
  · have hnorm_pow : (z.re ^ 2 + z.im ^ 2) ^ r = (c : ℤ) ^ r := by
      have h1 : Zsqrtd.norm (z ^ r) = (Zsqrtd.norm z) ^ r := map_pow Zsqrtd.normMonoidHom z r
      rw [hz_pow] at h1
      have hαn : Zsqrtd.norm α = (c : ℤ) ^ r := by
        have hZ : (a : ℤ) ^ 4 + (b : ℤ) ^ 4 = (c : ℤ) ^ r := by exact_mod_cast heq
        simp [α, Zsqrtd.norm]; linear_combination hZ
      have hzn : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by simp [Zsqrtd.norm]; ring
      rw [hαn, hzn] at h1; exact h1.symm
    have hnat : (z.re ^ 2 + z.im ^ 2).natAbs ^ r = c ^ r := by
      have := congrArg Int.natAbs hnorm_pow
      simpa [Int.natAbs_pow] using this
    have hr0 : r ≠ 0 := by obtain ⟨k, rfl⟩ := hr; omega
    have hnat_eq : (z.re ^ 2 + z.im ^ 2).natAbs = c := Nat.pow_left_injective hr0 hnat
    have hnn : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
    omega
  · exact hz_pow.symm

/-- Inductive expansion of `(u + i * v) ^ (2 * k + 1)` showing `u ∣ Re`, `v ∣ Im`, and exact
congruences of the cofactors modulo `u ^ 2` and `v ^ 2`. -/
lemma gaussian_odd_pow_cofactors (u v : ℤ) :
    ∀ k : ℕ, ∃ P Q : ℤ,
      ((⟨u, v⟩ : GaussianInt) ^ (2 * k + 1)).re = u * P ∧
      ((⟨u, v⟩ : GaussianInt) ^ (2 * k + 1)).im = v * Q ∧
      u ^ 2 ∣ P - (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) * v ^ (2 * k) ∧
      u ^ 2 ∣ Q - (-1 : ℤ) ^ k * v ^ (2 * k) ∧
      v ^ 2 ∣ P - u ^ (2 * k) ∧
      v ^ 2 ∣ Q - (2 * (k : ℤ) + 1) * u ^ (2 * k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, 1, by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> simp
  | succ k ih =>
    obtain ⟨P, Q, hre, him, hPu, hQu, hPv, hQv⟩ := ih
    let P' : ℤ := P * (u ^ 2 - v ^ 2) - 2 * v ^ 2 * Q
    let Q' : ℤ := Q * (u ^ 2 - v ^ 2) + 2 * u ^ 2 * P
    have hpow : (⟨u, v⟩ : GaussianInt) ^ (2 * (k + 1) + 1) =
        (⟨u, v⟩ : GaussianInt) ^ (2 * k + 1) * ((⟨u, v⟩ : GaussianInt) ^ 2) := by
      rw [← pow_add]; congr 1
    have hsq : (⟨u, v⟩ : GaussianInt) ^ 2 = ⟨u ^ 2 - v ^ 2, 2 * u * v⟩ := by
      ext <;> simp [sq] <;> ring
    refine ⟨P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpow, hsq, Zsqrtd.re_mul, hre, him]; dsimp [P']; ring
    · rw [hpow, hsq, Zsqrtd.im_mul, hre, him]; dsimp [Q']; ring
    · obtain ⟨a1, ha1⟩ := hPu
      obtain ⟨a2, ha2⟩ := hQu
      refine ⟨P - v ^ 2 * a1 - 2 * v ^ 2 * a2, ?_⟩
      dsimp [P']
      have h1 : P = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) * v ^ (2 * k) + u ^ 2 * a1 := by linarith
      have h2 : Q = (-1 : ℤ) ^ k * v ^ (2 * k) + u ^ 2 * a2 := by linarith
      have hpow1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
      have hpow2 : v ^ (2 * (k + 1)) = v ^ (2 * k) * v ^ 2 := by rw [← pow_add]; congr 1
      push_cast
      rw [hpow1, hpow2]
      linear_combination -v ^ 2 * h1 - 2 * v ^ 2 * h2
    · obtain ⟨a2, ha2⟩ := hQu
      refine ⟨Q + 2 * P - v ^ 2 * a2, ?_⟩
      dsimp [Q']
      have h2 : Q = (-1 : ℤ) ^ k * v ^ (2 * k) + u ^ 2 * a2 := by linarith
      have hpow1 : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
      have hpow2 : v ^ (2 * (k + 1)) = v ^ (2 * k) * v ^ 2 := by rw [← pow_add]; congr 1
      rw [hpow1, hpow2]
      linear_combination -v ^ 2 * h2
    · obtain ⟨b1, hb1⟩ := hPv
      refine ⟨u ^ 2 * b1 - P - 2 * Q, ?_⟩
      dsimp [P']
      have h1 : P = u ^ (2 * k) + v ^ 2 * b1 := by linarith
      have hpow2 : u ^ (2 * (k + 1)) = u ^ (2 * k) * u ^ 2 := by rw [← pow_add]; congr 1
      rw [hpow2]
      linear_combination u ^ 2 * h1
    · obtain ⟨b1, hb1⟩ := hPv
      obtain ⟨b2, hb2⟩ := hQv
      refine ⟨u ^ 2 * b2 + 2 * u ^ 2 * b1 - Q, ?_⟩
      dsimp [Q']
      have h1 : P = u ^ (2 * k) + v ^ 2 * b1 := by linarith
      have h2 : Q = (2 * (k : ℤ) + 1) * u ^ (2 * k) + v ^ 2 * b2 := by linarith
      have hpow2 : u ^ (2 * (k + 1)) = u ^ (2 * k) * u ^ 2 := by rw [← pow_add]; congr 1
      push_cast
      rw [hpow2]
      linear_combination u ^ 2 * h2 + 2 * u ^ 2 * h1

/-- From `x * M = A ^ 2` with `Int.gcd x y = 1` and `x ^ 2 ∣ M - sgn * r * y ^ e` (`r` prime),
`x.natAbs` is either a square (when `¬ r ∣ x`) or `r` times a square (when `r ∣ x`). -/
lemma sq_or_r_mul_sq_of_cofactor {x y M A : ℤ} {r e : ℕ} {sgn : ℤ}
    (hx0 : x ≠ 0) (hr : r.Prime) (hxy : Int.gcd x y = 1) (hsgn : sgn = 1 ∨ sgn = -1)
    (hmul : x * M = A ^ 2) (hdiv : x ^ 2 ∣ M - sgn * (r : ℤ) * y ^ e) :
    (¬ (r : ℤ) ∣ x ∧ ∃ s : ℕ, 0 < s ∧ x.natAbs = s ^ 2) ∨
    ((r : ℤ) ∣ x ∧ ∃ s : ℕ, 0 < s ∧ x.natAbs = r * s ^ 2) := by
  have hno_other : ∀ {l : ℕ}, l.Prime → l ≠ r → (l : ℤ) ∣ x → (l : ℤ) ∣ M → False := by
    intro l hl hlr hlx hlM
    have hlx2 : (l : ℤ) ∣ x ^ 2 := dvd_pow hlx (by decide)
    have hldiff : (l : ℤ) ∣ M - sgn * (r : ℤ) * y ^ e := hlx2.trans hdiv
    have hlry : (l : ℤ) ∣ sgn * (r : ℤ) * y ^ e := by
      have := dvd_sub hlM hldiff
      simpa using this
    have hlr_y : (l : ℤ) ∣ (r : ℤ) * y ^ e := by
      rcases hsgn with rfl | rfl
      · simpa using hlry
      · exact dvd_neg.mp (by simpa [neg_mul] using hlry)
    have hl_prime_Z : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
    have hlye : (l : ℤ) ∣ y ^ e := by
      rcases hl_prime_Z.dvd_or_dvd hlr_y with h1 | h2
      · exfalso
        have : l ∣ r := Int.natCast_dvd_natCast.mp h1
        exact hlr ((Nat.prime_dvd_prime_iff_eq hl hr).mp this)
      · exact h2
    have hly : (l : ℤ) ∣ y := hl_prime_Z.dvd_of_dvd_pow hlye
    have hlg : l ∣ Int.gcd x y := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hlx hly)
    rw [hxy] at hlg
    exact hl.not_dvd_one hlg
  by_cases hrx : (r : ℤ) ∣ x
  · right
    refine ⟨hrx, ?_⟩
    obtain ⟨x', rfl⟩ := hrx
    have hx'0 : x' ≠ 0 := by intro h; rw [h, mul_zero] at hx0; exact hx0 rfl
    have hry : ¬ (r : ℤ) ∣ y := by
      intro h3
      have hrg : r ∣ Int.gcd ((r : ℤ) * x') y :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd ⟨x', rfl⟩ h3)
      rw [hxy] at hrg
      exact hr.not_dvd_one hrg
    have hr2_div : ((r : ℤ) ^ 2) ∣ M - sgn * (r : ℤ) * y ^ e := by
      have h1 : (r : ℤ) ^ 2 ∣ ((r : ℤ) * x') ^ 2 := ⟨x' ^ 2, by ring⟩
      exact h1.trans hdiv
    have hrM : (r : ℤ) ∣ M := by
      have h1 : (r : ℤ) ∣ M - sgn * (r : ℤ) * y ^ e :=
        (dvd_pow_self (r : ℤ) (by decide : 2 ≠ 0)).trans hr2_div
      have h2 : (r : ℤ) ∣ sgn * (r : ℤ) * y ^ e := ⟨sgn * y ^ e, by ring⟩
      have h3 := dvd_add h1 h2
      simpa using h3
    obtain ⟨M', rfl⟩ := hrM
    have hr_not_M' : ¬ (r : ℤ) ∣ M' := by
      intro hrM'
      obtain ⟨M'', rfl⟩ := hrM'
      have h1 : (r : ℤ) ^ 2 ∣ sgn * (r : ℤ) * y ^ e := by
        have h2 : (r : ℤ) ^ 2 ∣ (r : ℤ) * ((r : ℤ) * M'') := ⟨M'', by ring⟩
        have h3 := dvd_sub h2 hr2_div
        simpa using h3
      obtain ⟨k, hk⟩ := h1
      have h2 : (r : ℤ) ∣ sgn * y ^ e := by
        refine ⟨k, ?_⟩
        have hr0 : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr.ne_zero
        exact mul_left_cancel₀ hr0 (by linear_combination hk)
      have h3 : (r : ℤ) ∣ y ^ e := by
        rcases hsgn with rfl | rfl
        · simpa using h2
        · exact dvd_neg.mp (by simpa using h2)
      exact hry ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow h3)
    have hrA : (r : ℤ) ∣ A := by
      have hrA2 : (r : ℤ) ∣ A ^ 2 := by
        rw [← hmul]; exact ⟨x' * ((r : ℤ) * M'), by ring⟩
      exact (Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow hrA2
    obtain ⟨A', rfl⟩ := hrA
    have hmul' : x' * M' = A' ^ 2 := by
      have hr2_ne : (r : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hr.ne_zero)
      exact mul_left_cancel₀ hr2_ne (by linear_combination hmul)
    have hcop' : x'.natAbs.Coprime M'.natAbs := by
      apply Nat.coprime_of_dvd
      intro l hl hlx' hlM'
      have hlx'Z : (l : ℤ) ∣ x' := Int.natCast_dvd.mpr hlx'
      have hlM'Z : (l : ℤ) ∣ M' := Int.natCast_dvd.mpr hlM'
      have hlr : l ≠ r := by
        intro h; subst h; exact hr_not_M' hlM'Z
      exact hno_other hl hlr (dvd_mul_of_dvd_right hlx'Z _) (dvd_mul_of_dvd_right hlM'Z _)
    have hnat' : x'.natAbs * M'.natAbs = A'.natAbs ^ 2 := by
      have := congrArg Int.natAbs hmul'
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    obtain ⟨s, _, hs_eq, _⟩ := exists_pow_of_mul_eq_pow_nat hcop' hnat'
    have hs_pos : 0 < s := by
      by_contra h; push Not at h
      have : s = 0 := by omega
      rw [this] at hs_eq; simp at hs_eq; exact hx'0 hs_eq
    refine ⟨s, hs_pos, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast, hs_eq]
  · left
    refine ⟨hrx, ?_⟩
    have hcop' : x.natAbs.Coprime M.natAbs := by
      apply Nat.coprime_of_dvd
      intro l hl hlx hlM
      have hlxZ : (l : ℤ) ∣ x := Int.natCast_dvd.mpr hlx
      have hlMZ : (l : ℤ) ∣ M := Int.natCast_dvd.mpr hlM
      have hlr : l ≠ r := by
        intro h; subst h; exact hrx hlxZ
      exact hno_other hl hlr hlxZ hlMZ
    have hnat' : x.natAbs * M.natAbs = A.natAbs ^ 2 := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    obtain ⟨s, _, hs_eq, _⟩ := exists_pow_of_mul_eq_pow_nat hcop' hnat'
    have hs_pos : 0 < s := by
      by_contra h; push Not at h
      have : s = 0 := by omega
      rw [this] at hs_eq; simp at hs_eq; exact hx0 hs_eq
    exact ⟨s, hs_pos, hs_eq⟩

end BealGaussianH1Aux

open BealGaussianH1Aux in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H1_R1.H1 := by
  intro a b c r q k ha hb hc hab hr hr5 hqp hq16 hk_odd hcqk heq
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hc_odd : c % 2 = 1 := by
    rw [hcqk, Nat.pow_mod]
    have hq2 : q % 2 = 1 := by omega
    rw [hq2, one_pow]; decide
  obtain ⟨u, v, hu0, hv0, huv, hcuv, hpow⟩ :=
    gaussian_pow_of_fourth_sum ha hb hab hc_odd hrodd heq
  obtain ⟨m, hm⟩ := hrodd
  obtain ⟨P, Q, hre, him, hPu, _, _, hQv⟩ := gaussian_odd_pow_cofactors u v m
  have ha2 : u * P = (a : ℤ) ^ 2 := by
    have := congrArg Zsqrtd.re hpow
    rw [hm, hre] at this; exact this.symm
  have hb2 : v * Q = (b : ℤ) ^ 2 := by
    have := congrArg Zsqrtd.im hpow
    rw [hm, him] at this; exact this.symm
  have hsgn : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := by
    rcases Nat.even_or_odd m with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hPu' : u ^ 2 ∣ P - (-1 : ℤ) ^ m * (r : ℤ) * v ^ (2 * m) := by
    have hrZ : (r : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [hrZ]; exact hPu
  have hQv' : v ^ 2 ∣ Q - (1 : ℤ) * (r : ℤ) * u ^ (2 * m) := by
    have hrZ : (r : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [one_mul, hrZ]; exact hQv
  have hu_case := sq_or_r_mul_sq_of_cofactor hu0 hr huv hsgn ha2 hPu'
  have hv_case := sq_or_r_mul_sq_of_cofactor hv0 hr (by rw [Int.gcd_comm]; exact huv)
    (Or.inl rfl) hb2 hQv'
  have hc_nat : c = u.natAbs ^ 2 + v.natAbs ^ 2 := by
    have h1 : (c : ℤ) = (u.natAbs : ℤ) ^ 2 + (v.natAbs : ℤ) ^ 2 := by
      rw [hcuv, Int.natAbs_sq, Int.natAbs_sq]
    exact_mod_cast h1
  refine ⟨u, v, hu0, hv0, huv, hcuv, hpow, ?_⟩
  rcases hu_case with ⟨hru, s, hs, hus⟩ | ⟨hru, s, hs, hus⟩ <;>
    rcases hv_case with ⟨hrv, t, ht, hvt⟩ | ⟨hrv, t, ht, hvt⟩
  · have hst : s.Coprime t := by
      have h1 : (s ^ 2).Coprime (t ^ 2) := by rw [← hus, ← hvt]; exact huv
      exact (Nat.coprime_pow_right_iff (by decide) s t).mp
        ((Nat.coprime_pow_left_iff (by decide) s (t ^ 2)).mp h1)
    refine ⟨s, t, hs, ht, hst, Or.inl ⟨hus, hvt, ?_⟩⟩
    rw [hc_nat, hus, hvt]; ring
  · have hst : s.Coprime t := by
      have h1 : (s ^ 2).Coprime (r * t ^ 2) := by rw [← hus, ← hvt]; exact huv
      have h2 : (s ^ 2).Coprime (t ^ 2) := h1.coprime_mul_left_right
      exact (Nat.coprime_pow_right_iff (by decide) s t).mp
        ((Nat.coprime_pow_left_iff (by decide) s (t ^ 2)).mp h2)
    refine ⟨s, t, hs, ht, hst, Or.inr (Or.inr ⟨hus, hvt, ?_⟩)⟩
    rw [hc_nat, hus, hvt]; ring
  · have hst : s.Coprime t := by
      have h1 : (r * s ^ 2).Coprime (t ^ 2) := by rw [← hus, ← hvt]; exact huv
      have h2 : (s ^ 2).Coprime (t ^ 2) := h1.symm.coprime_mul_left_right.symm
      exact (Nat.coprime_pow_right_iff (by decide) s t).mp
        ((Nat.coprime_pow_left_iff (by decide) s (t ^ 2)).mp h2)
    refine ⟨s, t, hs, ht, hst, Or.inr (Or.inl ⟨hus, hvt, ?_⟩)⟩
    rw [hc_nat, hus, hvt]; ring
  · exfalso
    have hrg : r ∣ Int.gcd u v := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hru hrv)
    rw [huv] at hrg
    exact hr.not_dvd_one hrg
