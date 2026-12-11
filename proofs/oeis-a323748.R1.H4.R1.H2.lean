import OMAReductions.R_oeis_a323748_R1_H4_R1

/-!
# Prime powers in the 2,3-smooth columns of OEIS A323748

Jianing Song posed the prime-power question. The OMA statement is by Sudharsan
Rajendiran. This proof follows the column calculations of @7fff-zip (#179876)
and the repeated-prime reduction of @1-13rm0d (#227392, from m66se/mathematical#13).
It uses the already checked results of @rongou and @tharunekam for Lebesgue,
Størmer, Ljunggren and Nagell. Their proofs and component credits follow below.
@PhantasticUniverse formalized the Fermat–Genocchi descent used for the dyadic columns
in OMA #220887.

For the remaining squares both signs reduce to x^6+x^3+1=3p^2.
Berkay Yüksel Sayim solved this equation using the elliptic quotient 1296.k1
(Cremona 1296f2) in section 5 of *Nonexistence of consecutive powerful triplets
around cubes with mixed prime factorizations*, doi:10.5281/zenodo.20654529.
Here an explicit descent proves the rational-point assertion. A norm cube in
ℤ[√3] or ℤ[i] gives a preimage on the companion curve. On returning to the
first curve, the 3-adic valuation of the coordinate has increased by two,
although every such valuation is nonpositive.
-/

-- Step oeis-a323748.R1.H1: hypothesis H1 of reduction oeis-a323748.R1
-- Credit: @rongou

private def Ig : GaussianInt := ⟨0, 1⟩

private lemma Ig_sq : Ig ^ 2 = (-1 : GaussianInt) := by
  ext <;> decide

private lemma Ig_pow_two_mul (k : ℕ) : Ig ^ (2 * k) = (((-1 : ℤ) ^ k : ℤ) : GaussianInt) := by
  rw [pow_mul, Ig_sq]
  simp

private lemma Ig_pow_two_mul_add_one (k : ℕ) :
    Ig ^ (2 * k + 1) = (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig := by
  rw [pow_succ, Ig_pow_two_mul]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma gaussian_im_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]

private lemma gaussian_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

private lemma gaussian_unit_eq_pow_odd (u : GaussianIntˣ) {p : ℕ} (hp : Odd p) :
    ∃ v : GaussianInt, v ^ p = (u : GaussianInt) := by
  have hmul : (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
    exact_mod_cast u.mul_inv
  have hnorm_mul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
    rw [← Zsqrtd.norm_mul, hmul, Zsqrtd.norm_one]
  have hn1 : 0 ≤ (u : GaussianInt).norm := GaussianInt.norm_nonneg _
  have hn2 : 0 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := GaussianInt.norm_nonneg _
  have hnorm : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    have hd : (u : GaussianInt).norm ∣ 1 := ⟨_, hnorm_mul.symm⟩
    have h1 : (u : GaussianInt).norm = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h <;> linarith
    simpa [Zsqrtd.norm, sq] using h1
  have hu4 : (u : GaussianInt) ^ 4 = 1 := by
    have hcases : ((u : GaussianInt).re = 1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = -1 ∧ (u : GaussianInt).im = 0) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = 1) ∨
        ((u : GaussianInt).re = 0 ∧ (u : GaussianInt).im = -1) := by
      have hre1 : -1 ≤ (u : GaussianInt).re := by nlinarith
      have hre2 : (u : GaussianInt).re ≤ 1 := by nlinarith
      have him1 : -1 ≤ (u : GaussianInt).im := by nlinarith
      have him2 : (u : GaussianInt).im ≤ 1 := by nlinarith
      interval_cases hre : (u : GaussianInt).re <;>
        interval_cases him : (u : GaussianInt).im <;> simp_all
    rcases hcases with ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩ | ⟨hr, hi⟩
    · have : (u : GaussianInt) = ⟨1, 0⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨-1, 0⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨0, 1⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
    · have : (u : GaussianInt) = ⟨0, -1⟩ := by ext <;> assumption
      rw [this]; ext <;> decide
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨t, rfl⟩ := hp
    omega
  rcases hmod with h1 | h3
  · refine ⟨(u : GaussianInt), ?_⟩
    rw [show p = 4 * (p / 4) + 1 by omega, pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]
  · refine ⟨(u : GaussianInt) ^ 3, ?_⟩
    rw [← pow_mul, show 3 * p = 4 * (3 * p / 4) + 1 by omega,
      pow_add, pow_mul, hu4, one_pow, one_mul, pow_one]

private lemma gaussian_intCast_re (t : ℤ) : ((t : GaussianInt)).re = t := rfl

private lemma gaussian_intCast_im (t : ℤ) : ((t : GaussianInt)).im = 0 := rfl

private lemma gaussian_intCast_mul_Ig_re (t : ℤ) : ((t : GaussianInt) * Ig).re = 0 := by
  simp [Ig]

private lemma gaussian_intCast_mul_Ig_im (t : ℤ) : ((t : GaussianInt) * Ig).im = t := by
  simp [Ig]

private lemma pow_odd_gaussian_im_re (a b : ℤ) (m : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).im =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) ∧
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).re =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
  have hdecomp : (⟨a, b⟩ : GaussianInt) = (b : GaussianInt) * Ig + (a : GaussianInt) := by
    ext <;> simp [Ig]
  rw [hdecomp, add_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_two_mul]
  constructor
  · rw [gaussian_im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Zsqrtd.im_add, mul_pow, mul_pow, Ig_pow_two_mul, Ig_pow_two_mul_add_one]
    have h1 : (((b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
        (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt)).im) = 0 := by
      have hcast : (b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
          (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt) =
          (((b ^ (2 * k) * (-1 : ℤ) ^ k * a ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) : ℤ)) : GaussianInt) := by
        push_cast; rfl
      rw [hcast, gaussian_intCast_im]
    have h2 : (((b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
        (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt)).im) =
        (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
      have hsub : 2 * m + 1 - (2 * k + 1) = 2 * m - 2 * k := by omega
      rw [hsub]
      have hcast : (b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
          (a : GaussianInt) ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
          ((((-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) : ℤ)) : GaussianInt) * Ig := by
        push_cast; ring
      rw [hcast, gaussian_intCast_mul_Ig_im]
    rw [h1, h2, zero_add]
  · rw [gaussian_re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Zsqrtd.re_add, mul_pow, mul_pow, Ig_pow_two_mul, Ig_pow_two_mul_add_one]
    have h1 : (((b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
        (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt)).re) =
        (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
          (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
      have hcast : (b : GaussianInt) ^ (2 * k) * (((-1 : ℤ) ^ k : ℤ) : GaussianInt) *
          (a : GaussianInt) ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : GaussianInt) =
          ((((-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
            (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) : ℤ)) : GaussianInt) := by
        push_cast; ring
      rw [hcast, gaussian_intCast_re]
    have h2 : (((b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
        (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt)).re) = 0 := by
      have hcast : (b : GaussianInt) ^ (2 * k + 1) * ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) * Ig) *
          (a : GaussianInt) ^ (2 * m + 1 - (2 * k + 1)) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
          (((b ^ (2 * k + 1) * (-1 : ℤ) ^ k * a ^ (2 * m + 1 - (2 * k + 1)) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) : ℤ)) : GaussianInt) * Ig := by
        push_cast; ring
      rw [hcast, gaussian_intCast_mul_Ig_re]
    rw [h1, h2, add_zero]

private lemma le_two_pow_sub_two : ∀ j : ℕ, 4 ≤ j → j ≤ 2 ^ (j - 2) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases eq_or_ne n 3 with rfl | hn3
    · decide
    · have h4 : 4 ≤ n := by omega
      have hih := ih h4
      have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ]
      omega

private lemma choose_mul_pair_eq (p j : ℕ) (hj : 2 ≤ j) (hp : 2 ≤ p) :
    j * (j - 1) * p.choose j = 2 * p.choose 2 * (p - 2).choose (j - 2) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (p' + 2).choose (j' + 2) * (j' + 2) = (p' + 2) * (p' + 1).choose (j' + 1) := by
    have := Nat.add_one_mul_choose_eq (p' + 1) (j' + 1)
    linarith
  have h2 : (p' + 1).choose (j' + 1) * (j' + 1) = (p' + 1) * p'.choose j' := by
    have := Nat.add_one_mul_choose_eq p' j'
    linarith
  have h3 : 2 * (p' + 2).choose 2 = (p' + 2) * (p' + 1) := by
    rw [Nat.choose_two_right]
    have hev : Even ((p' + 2) * (p' + 1)) := by
      simpa [mul_comm] using Nat.even_mul_succ_self (p' + 1)
    obtain ⟨t, ht⟩ := hev
    have hsub : p' + 2 - 1 = p' + 1 := by omega
    rw [hsub]
    omega
  calc
    (j' + 2) * (j' + 1) * (p' + 2).choose (j' + 2)
        = ((p' + 2).choose (j' + 2) * (j' + 2)) * (j' + 1) := by ring
    _ = (p' + 2) * ((p' + 1).choose (j' + 1) * (j' + 1)) := by rw [h1]; ring
    _ = ((p' + 2) * (p' + 1)) * p'.choose j' := by rw [h2]; ring
    _ = 2 * (p' + 2).choose 2 * p'.choose j' := by rw [h3]

private lemma gaussian_norm_pow (u : GaussianInt) (n : ℕ) :
    (u ^ n).norm = u.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma odd_prime_no_solution {x z p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hx : x ≠ 0) (heq : x ^ 2 + 1 = z ^ p) : False := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hp_odd
    omega
  -- x is even and z is odd
  have hx_even : 2 ∣ x := by
    by_contra hx_odd
    have hmod4 : (x ^ 2 + 1) % 4 = 2 := by
      have : x % 2 = 1 := by omega
      have h4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
      rcases h4 with h | h <;> rw [Nat.add_mod, Nat.pow_mod, h]
    have hz2 : 2 ∣ z := by
      have h2zp : 2 ∣ z ^ p := by omega
      exact Nat.prime_two.dvd_of_dvd_pow h2zp
    have h8 : 4 ∣ z ^ p := by
      have h2p : 2 ^ p ∣ z ^ p := pow_dvd_pow_of_dvd hz2 p
      have h4p : 4 ∣ 2 ^ p := by
        change 2 ^ 2 ∣ 2 ^ p
        exact pow_dvd_pow 2 (by omega)
      exact dvd_trans h4p h2p
    omega
  have hz_odd : ¬ 2 ∣ z := by
    intro h2z
    have h2zp : 2 ∣ z ^ p := dvd_pow h2z (by omega)
    obtain ⟨k, rfl⟩ := hx_even
    have hsq2 : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    omega
  -- Factor in GaussianInt
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  let α : GaussianInt := ⟨(x : ℤ), 1⟩
  let β : GaussianInt := ⟨(x : ℤ), -1⟩
  have hmul_G : α * β = ((z : GaussianInt)) ^ p := by
    have h1 : α * β = (((x ^ 2 + 1 : ℕ) : ℤ) : GaussianInt) := by
      ext <;> simp [α, β, sq]
    rw [h1, heq]
    push_cast
    rfl
  have hgcd_unit : IsUnit (gcd α β) := by
    set g := gcd α β
    have hg1 : g ∣ α := gcd_dvd_left α β
    have hg2 : g ∣ β := gcd_dvd_right α β
    have hg_diff : g ∣ α - β := dvd_sub hg1 hg2
    have hdiff : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
    rw [hdiff] at hg_diff
    obtain ⟨q1, hq1⟩ := hg_diff
    have hnd4 : g.norm ∣ 4 := by
      refine ⟨q1.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hq1
      rw [Zsqrtd.norm_mul] at h
      simpa [Zsqrtd.norm] using h
    have hg_prod : g ∣ ((z : GaussianInt)) ^ p := by
      rw [← hmul_G]
      exact dvd_mul_of_dvd_left hg1 β
    obtain ⟨q2, hq2⟩ := hg_prod
    have hndz : g.norm ∣ ((z : ℤ) ^ p) ^ 2 := by
      refine ⟨q2.norm, ?_⟩
      have h := congr_arg Zsqrtd.norm hq2
      rw [Zsqrtd.norm_mul] at h
      have hzG : (((z : GaussianInt)) ^ p).norm = ((z : ℤ) ^ p) ^ 2 := by
        rw [gaussian_norm_pow]
        have hz1 : ((z : GaussianInt)).norm = (z : ℤ) ^ 2 := by
          simp [Zsqrtd.norm, sq]
        rw [hz1, ← pow_mul, mul_comm 2 p, pow_mul]
      rw [hzG] at h
      exact h
    have hodd_z2 : ¬ (2 : ℤ) ∣ ((z : ℤ) ^ p) ^ 2 := by
      intro hd
      have h1 : (2 : ℤ) ∣ (z : ℤ) ^ p := Int.prime_two.dvd_of_dvd_pow hd
      have h2 : (2 : ℤ) ∣ (z : ℤ) := Int.prime_two.dvd_of_dvd_pow h1
      exact hz_odd (Int.ofNat_dvd.mp h2)
    have hgn_nonneg : 0 ≤ g.norm := GaussianInt.norm_nonneg g
    have hgn_one : g.norm = 1 := by
      obtain ⟨k, hk⟩ := hnd4
      have hk_pos : 1 ≤ k := by nlinarith
      have hgn_le : g.norm ≤ 4 := by nlinarith
      interval_cases hgn : g.norm
      · omega
      · rfl
      · exact False.elim (hodd_z2 (dvd_trans (by decide : (2 : ℤ) ∣ 2) (hgn ▸ hndz)))
      · omega
      · exact False.elim (hodd_z2 (dvd_trans (by decide : (2 : ℤ) ∣ 4) (hgn ▸ hndz)))
    have hgs : g * star g = 1 := by
      ext
      · simpa [Zsqrtd.norm, sq] using hgn_one
      · simp; ring
    exact isUnit_iff_exists_inv.mpr ⟨star g, hgs⟩
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hmul_G
  obtain ⟨v, hv⟩ := gaussian_unit_eq_pow_odd u hp_odd
  set γ : GaussianInt := w * v
  have hγp : γ ^ p = α := by
    calc
      γ ^ p = w ^ p * v ^ p := mul_pow w v p
      _ = w ^ p * (u : GaussianInt) := by rw [hv]
      _ = α := hu
  set a : ℤ := γ.re
  set b : ℤ := γ.im
  have hγ_eq : γ = ⟨a, b⟩ := by ext <;> rfl
  obtain ⟨m, hm⟩ := hp_odd
  have hm1 : 1 ≤ m := by omega
  have ⟨him_eq, hre_eq⟩ := pow_odd_gaussian_im_re a b m
  rw [← hγ_eq, ← hm, hγp] at him_eq hre_eq
  have him : (1 : ℤ) = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    simpa [α, hm] using him_eq
  have hre : (x : ℤ) = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m + 1 - 2 * k) *
        (((2 * m + 1).choose (2 * k) : ℕ) : ℤ) := by
    simpa [α, hm] using hre_eq
  -- b divides 1, so b = 1 or b = -1
  have hb_dvd : b ∣ 1 := by
    rw [him]
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    exact ⟨(-1 : ℤ) ^ k * b ^ (2 * k) * a ^ (2 * m - 2 * k) *
      (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ), by ring⟩
  have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hb_dvd)
  have hb_pow : ∀ k : ℕ, b ^ (2 * k + 1) = b := by
    intro k
    rcases hb_cases with hb | hb <;> rw [hb]
    · simp
    · simp [pow_add, pow_mul]
  -- a ≠ 0 (otherwise x = 0)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hx0 : (x : ℤ) = 0 := by
      rw [hre]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpos : 2 * m + 1 - 2 * k ≠ 0 := by omega
      rw [ha0, zero_pow hpos]
      ring
    exact hx (Int.natCast_eq_zero.mp hx0)
  -- a is even (from norm(γ)^p = z^p odd and b^2 = 1)
  have ha_even : (2 : ℤ) ∣ a := by
    have hnorm_p : (a ^ 2 + b ^ 2) ^ p = (z : ℤ) ^ p := by
      have h1 := congr_arg Zsqrtd.norm hγp
      rw [gaussian_norm_pow, hγ_eq] at h1
      have hαn : α.norm = (x : ℤ) ^ 2 + 1 := by simp [α, Zsqrtd.norm, sq]
      rw [hαn] at h1
      have hzcast : ((x : ℤ) ^ 2 + 1) = (z : ℤ) ^ p := by exact_mod_cast heq
      rw [hzcast] at h1
      simpa [Zsqrtd.norm, sq] using h1
    have hb2 : b ^ 2 = 1 := by rcases hb_cases with hb | hb <;> rw [hb] <;> norm_num
    rw [hb2] at hnorm_p
    by_contra ha_odd
    have h2ab : (2 : ℤ) ∣ a ^ 2 + 1 := by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, a = 2 * c + 1 := ⟨a / 2, by omega⟩
      exact ⟨2 * c ^ 2 + 2 * c + 1, by rw [hc]; ring⟩
    have h2zp : (2 : ℤ) ∣ (z : ℤ) ^ p := by
      rw [← hnorm_p]
      exact dvd_pow h2ab (by omega)
    have h2z : (2 : ℤ) ∣ (z : ℤ) := Int.prime_two.dvd_of_dvd_pow h2zp
    exact hz_odd (Int.ofNat_dvd.mp h2z)
  -- Simplify him and split off the k = m term
  rw [Finset.sum_range_succ] at him
  have hlast : (-1 : ℤ) ^ m * b ^ (2 * m + 1) * a ^ (2 * m - 2 * m) *
      (((2 * m + 1).choose (2 * m + 1) : ℕ) : ℤ) = b * (-1 : ℤ) ^ m := by
    rw [hb_pow m, Nat.sub_self, pow_zero, Nat.choose_self]
    ring
  rw [hlast] at him
  have hsum4 : (4 : ℤ) ∣ ∑ k ∈ Finset.range m,
      (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have ha2 : (4 : ℤ) ∣ a ^ 2 := by
      obtain ⟨c, hc⟩ := ha_even
      exact ⟨c ^ 2, by rw [hc]; ring⟩
    have ha_pow : a ^ 2 ∣ a ^ (2 * m - 2 * k) := pow_dvd_pow a (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans ha2 ha_pow) _) _
  have hbm : b * (-1 : ℤ) ^ m = 1 := by
    have h4sub : (4 : ℤ) ∣ 1 - b * (-1 : ℤ) ^ m := by
      have : 1 - b * (-1 : ℤ) ^ m = ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by linarith
      rw [this]
      exact hsum4
    have hpow_cases : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
    rcases hb_cases with hb | hb <;> rcases hpow_cases with h | h <;> rw [hb, h] at h4sub ⊢ <;> omega
  -- Cancel b * (-1)^m = 1 and divide by b
  have hsum0 : ∑ k ∈ Finset.range m,
      (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
        (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) = 0 := by
    have h1 : b * ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
          (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) = 0 := by
      rw [Finset.mul_sum]
      have h2 : ∑ k ∈ Finset.range m,
          b * ((-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ k * b ^ (2 * k + 1) * a ^ (2 * m - 2 * k) *
              (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb_pow k]
        ring
      rw [h2]
      linarith
    have hb_ne : b ≠ 0 := by rcases hb_cases with hb | hb <;> rw [hb] <;> decide
    exact (mul_eq_zero.mp h1).resolve_left hb_ne
  -- Split off the k = m - 1 term and use 2-adic valuation
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs at hsum0 => arg 1; rw [hm_eq]
  rw [Finset.sum_range_succ] at hsum0
  set A : ℕ := a.natAbs
  have hA_pos : 0 < A := Int.natAbs_pos.mpr ha_ne
  have hA_even : 2 ∣ A := Int.ofNat_dvd_left.mp ha_even
  have hchoose2_pos : 0 < p.choose 2 := Nat.choose_pos (by omega)
  have hT2_ne : p.choose 2 * A ^ 2 ≠ 0 := by positivity
  set v : ℕ := padicValNat 2 (p.choose 2 * A ^ 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot_dvd : ¬ 2 ^ (v + 1) ∣ p.choose 2 * A ^ 2 :=
    pow_succ_padicValNat_not_dvd hT2_ne
  have hdvd_v : 2 ^ v ∣ p.choose 2 * A ^ 2 := pow_padicValNat_dvd
  -- Every earlier term k < m - 1 is divisible by 2 ^ (v + 1)
  have hterm_dvd : ∀ k ∈ Finset.range (m - 1),
      ((2 : ℤ) ^ (v + 1)) ∣
        (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
    intro k hk
    have hkm1 : k < m - 1 := Finset.mem_range.mp hk
    set j : ℕ := 2 * m - 2 * k
    have hj4 : 4 ≤ j := by omega
    have hj_le_p : j ≤ p := by omega
    have hchoose_sym : (2 * m + 1).choose (2 * k + 1) = p.choose j := by
      rw [← hm, show 2 * k + 1 = p - j by omega]
      exact Nat.choose_symm hj_le_p
    rw [hchoose_sym]
    -- Show 2^(v+1) | p.choose j * A^j
    have hnat_dvd : 2 ^ (v + 1) ∣ p.choose j * A ^ j := by
      have hid := choose_mul_pair_eq p j (by omega) (by omega)
      have hprod_eq : j * (j - 1) * (p.choose j * A ^ j) =
          2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) * A ^ (j - 2) := by
        have hApow : A ^ j = A ^ 2 * A ^ (j - 2) := by
          rw [← pow_add, show 2 + (j - 2) = j by omega]
        rw [hApow]
        calc
          j * (j - 1) * (p.choose j * (A ^ 2 * A ^ (j - 2)))
              = (j * (j - 1) * p.choose j) * A ^ 2 * A ^ (j - 2) := by ring
          _ = (2 * p.choose 2 * (p - 2).choose (j - 2)) * A ^ 2 * A ^ (j - 2) := by rw [hid]
          _ = 2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) * A ^ (j - 2) := by ring
      have hAj : 2 ^ (j - 2) ∣ A ^ (j - 2) := pow_dvd_pow_of_dvd hA_even (j - 2)
      have hrhs_dvd : 2 ^ (1 + v + (j - 2)) ∣ j * (j - 1) * (p.choose j * A ^ j) := by
        rw [hprod_eq, pow_add, pow_add, pow_one]
        have h1 : 2 * 2 ^ v ∣ 2 * (p.choose 2 * A ^ 2) := mul_dvd_mul_left 2 hdvd_v
        have h2 : 2 * 2 ^ v ∣ 2 * (p.choose 2 * A ^ 2) * (p - 2).choose (j - 2) :=
          dvd_mul_of_dvd_left h1 _
        exact mul_dvd_mul h2 hAj
      set r : ℕ := padicValNat 2 j
      have hr_dvd : 2 ^ r ∣ j := pow_padicValNat_dvd
      have hr_not : ¬ 2 ^ (r + 1) ∣ j := pow_succ_padicValNat_not_dvd (by omega)
      have hr_le : r ≤ j - 2 := by
        have h2r_le_j : 2 ^ r ≤ j := Nat.le_of_dvd (by omega) hr_dvd
        have hj_le_pow : j ≤ 2 ^ (j - 2) := le_two_pow_sub_two j hj4
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2r_le_j.trans hj_le_pow)
      have hdvd_r : 2 ^ (v + 1 + r) ∣ j * (j - 1) * (p.choose j * A ^ j) :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hrhs_dvd
      obtain ⟨q, hq⟩ := hr_dvd
      have hq_odd : ¬ 2 ∣ q := by
        intro h2q
        apply hr_not
        rw [hq, pow_succ]
        exact mul_dvd_mul_left (2 ^ r) h2q
      have hj1_odd : ¬ 2 ∣ (j - 1) := by omega
      have hcop : Nat.Coprime (2 ^ (v + 1)) (q * (j - 1)) := by
        have hnot2 : ¬ 2 ∣ q * (j - 1) := fun h =>
          (Nat.prime_two.dvd_mul.mp h).elim hq_odd hj1_odd
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left (v + 1)
      have hdvd_after : 2 ^ (v + 1) ∣ (q * (j - 1)) * (p.choose j * A ^ j) := by
        have hmul_eq : j * (j - 1) * (p.choose j * A ^ j) =
            2 ^ r * ((q * (j - 1)) * (p.choose j * A ^ j)) := by
          calc
            j * (j - 1) * (p.choose j * A ^ j)
                = (2 ^ r * q) * (j - 1) * (p.choose j * A ^ j) := by rw [hq]
            _ = 2 ^ r * ((q * (j - 1)) * (p.choose j * A ^ j)) := by ring
        rw [pow_add, hmul_eq, mul_comm (2 ^ (v + 1)) (2 ^ r)] at hdvd_r
        exact (mul_dvd_mul_iff_left (by positivity : 2 ^ r ≠ 0)).mp hdvd_r
      exact hcop.dvd_of_dvd_mul_left hdvd_after
    have ha_pow_eq : a ^ j = (A : ℤ) ^ j := by
      have hj_even : j = 2 * (m - k) := by omega
      rw [hj_even, pow_mul, pow_mul, Int.natAbs_sq]
    rw [ha_pow_eq]
    have hint_dvd : ((2 : ℤ) ^ (v + 1)) ∣ ((p.choose j * A ^ j : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hnat_dvd
    push_cast at hint_dvd
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ ((-1 : ℤ) ^ k)
    simpa only [mul_comm] using hint_dvd
  -- Therefore 2^(v+1) divides the last term (-1)^(m-1) * a^2 * p.choose 2
  have hsum_dvd : ((2 : ℤ) ^ (v + 1)) ∣ ∑ k ∈ Finset.range (m - 1),
      (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) :=
    Finset.dvd_sum hterm_dvd
  have hlast_dvd : ((2 : ℤ) ^ (v + 1)) ∣
      (-1 : ℤ) ^ (m - 1) * a ^ (2 * m - 2 * (m - 1)) *
        (((2 * m + 1).choose (2 * (m - 1) + 1) : ℕ) : ℤ) := by
    have hneg : (-1 : ℤ) ^ (m - 1) * a ^ (2 * m - 2 * (m - 1)) *
        (((2 * m + 1).choose (2 * (m - 1) + 1) : ℕ) : ℤ) =
        - ∑ k ∈ Finset.range (m - 1),
          (-1 : ℤ) ^ k * a ^ (2 * m - 2 * k) * (((2 * m + 1).choose (2 * k + 1) : ℕ) : ℤ) := by
      linarith
    rw [hneg]
    exact dvd_neg.mpr hsum_dvd
  have hsub2 : 2 * m - 2 * (m - 1) = 2 := by omega
  have hch2 : (2 * m + 1).choose (2 * (m - 1) + 1) = p.choose 2 := by
    rw [← hm, show 2 * (m - 1) + 1 = p - 2 by omega]
    exact Nat.choose_symm (by omega)
  rw [hsub2, hch2, ← Int.natAbs_sq] at hlast_dvd
  have hfinal_nat : 2 ^ (v + 1) ∣ p.choose 2 * A ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hlast_dvd
    have h2 : (((-1 : ℤ) ^ (m - 1) * (A : ℤ) ^ 2 * (p.choose 2 : ℤ)).natAbs) = p.choose 2 * A ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm]
    rw [h2] at h1
    simpa [Int.natAbs_pow] using h1
  exact hnot_dvd hfinal_nat

private theorem priorMergedLebesgue : OMA.R_oeis_a323748_R1.H1 := by
  intro x y m hm heq
  by_contra hx
  by_cases h2m : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2m
    have hsq : x ^ 2 + 1 = (y ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact heq
    set w := y ^ k
    rcases lt_or_ge w x with hlt | hge
    · nlinarith
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · omega
      · have hx1 : 1 ≤ x := by omega
        have : (x + 1) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hgt 2
        nlinarith
  · have hm3 : 3 ≤ m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp_odd : Odd p := hp.odd_of_ne_two (fun h => h2m (h ▸ hpm))
    obtain ⟨k, hk⟩ := hpm
    have hzp : x ^ 2 + 1 = (y ^ k) ^ p := by
      rw [← pow_mul, mul_comm, ← hk]
      exact heq
    exact odd_prime_no_solution hp hp_odd hx hzp

/-!
Formalization of Størmer’s odd-exponent and Ljunggren’s quartic classification.
The statement is @7fff-zip’s reduction #179876. Cohn, “Perfect Pell powers,”
Glasgow Mathematical Journal (see DOI 10.1017/S0017089500031207),
p. 19, records the classification. Original quartic proof credits follow below.
-/


-- Quartic
-- Fourth-power branch: upstream PR #3031 by @MrSeizy. Original credits follow.
/-!
The Ljunggren proof below is reproduced from Pantelis Papageorgiou's
`proofs/RefactorableNumber.no_three_consecutive_refactorable.lean` (cd23e72).
That proof adapts Sky (ChironTheCentaur)'s Apache 2.0 formalization in
`rh-lab-refactorable-numbers` (1d1d800bc765379c544473134a2995db585d023b)
of the elementary Pell sequence and Jacobi symbol argument of M. Luo and L. Lin.
-/

namespace RefactorableFC.LjunggrenProof

open Zsqrtd

/-- The unit `1 + √2` of `ℤ√2`. -/
def u : (ℤ√2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by ext <;> simp, by ext <;> simp⟩

/-- `Q n` is the rational part of `(1 + √2) ^ n`. -/
def Q (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).re

/-- `P n` is the `√2` part of `(1 + √2) ^ n`. -/
def P (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).im

/-- The sign `(-1) ^ n` for `n : ℤ`, as an integer. -/
def sgn (n : ℤ) : ℤ := (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)

lemma coe_u_zpow (n : ℤ) : ((u ^ n : (ℤ√2)ˣ) : ℤ√2) = ⟨Q n, P n⟩ := by ext <;> rfl

lemma Q_zero : Q 0 = 1 := by simp [Q]
lemma P_zero : P 0 = 0 := by simp [P]

lemma Q_add_one (n : ℤ) : Q (n + 1) = Q n + 2 * P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by
    rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.re h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa [Q, mul_comm] using this

lemma P_add_one (n : ℤ) : P (n + 1) = Q n + P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by
    rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.im h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa using this

lemma Q_one : Q 1 = 1 := by simpa [Q_zero, P_zero] using Q_add_one 0
lemma P_one : P 1 = 1 := by simpa [Q_zero, P_zero] using P_add_one 0

lemma P_add_two (n : ℤ) : P (n + 2) = 2 * P (n + 1) + P n := by
  rw [show n + 2 = n + 1 + 1 by ring, P_add_one, Q_add_one, P_add_one]; ring

lemma Q_add_two (n : ℤ) : Q (n + 2) = 2 * Q (n + 1) + Q n := by
  rw [show n + 2 = n + 1 + 1 by ring, Q_add_one, Q_add_one, P_add_one]; ring

lemma sgn_add (m n : ℤ) : sgn (m + n) = sgn m * sgn n := by
  simp [sgn, zpow_add]

lemma sgn_sq (n : ℤ) : sgn n * sgn n = 1 := by
  rw [← sgn_add]; simp only [sgn]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with h | h
  · rw [← two_mul, mul_comm, zpow_mul, h]; simp
  · rw [← two_mul, mul_comm, zpow_mul, h]; simp

lemma sgn_odd {n : ℤ} (h : Odd n) : sgn n = -1 := by simp [sgn, h.neg_one_zpow]
lemma sgn_even {n : ℤ} (h : Even n) : sgn n = 1 := by simp [sgn, h.neg_one_zpow]

/-- (2.2) -/
lemma Q_sq_sub (n : ℤ) : Q n ^ 2 - 2 * P n ^ 2 = sgn n := by
  have hu : Units.map (Zsqrtd.normMonoidHom (d := 2)) u = -1 := by
    ext; show Zsqrtd.norm (⟨1, 1⟩ : ℤ√2) = -1; simp [Zsqrtd.norm_def]
  have h := congrArg Units.val (map_zpow (Units.map (Zsqrtd.normMonoidHom (d := 2))) u n)
  rw [hu] at h
  unfold sgn; rw [← h]
  show _ = Zsqrtd.norm ((u ^ n : (ℤ√2)ˣ) : ℤ√2)
  rw [coe_u_zpow, Zsqrtd.norm_def]; ring

lemma Q_add (m n : ℤ) : Q (m + n) = Q m * Q n + 2 * (P m * P n) := by
  have h := congrArg Zsqrtd.re (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simp at h; rw [h]; ring

lemma P_add (m n : ℤ) : P (m + n) = Q m * P n + P m * Q n := by
  have h := congrArg Zsqrtd.im (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simpa using h

/-- (2.1) -/
lemma Q_two_mul (n : ℤ) : Q (2 * n) = Q n ^ 2 + 2 * P n ^ 2 := by
  rw [two_mul, Q_add]; ring

/-- (2.1) -/
lemma P_two_mul (n : ℤ) : P (2 * n) = 2 * P n * Q n := by
  rw [two_mul, P_add]; ring

lemma sgn_neg (n : ℤ) : sgn (-n) = sgn n := by
  have h := sgn_add n (-n)
  rw [add_neg_cancel] at h
  have h0 : sgn 0 = 1 := by simp [sgn]
  linear_combination (-(sgn (-n))) * sgn_sq n - sgn n * (h0.symm.trans h)

lemma Q_neg_P_neg (n : ℤ) : Q (-n) = sgn n * Q n ∧ P (-n) = -(sgn n * P n) := by
  have e1 := Q_add n (-n)
  have e2 := P_add n (-n)
  rw [add_neg_cancel, Q_zero] at e1
  rw [add_neg_cancel, P_zero] at e2
  have e3 := Q_sq_sub n
  have e4 := sgn_sq n
  constructor
  · linear_combination (-(Q (-n))) * e4 + sgn n * (-(Q n) * e1 + 2 * P n * e2 - Q (-n) * e3)
  · linear_combination (-(P (-n))) * e4 + sgn n * (P n * e1 - Q n * e2 - P (-n) * e3)

/-- (2.3) -/
lemma P_neg (n : ℤ) : P (-n) = -(sgn n * P n) := (Q_neg_P_neg n).2

lemma Q_neg (n : ℤ) : Q (-n) = sgn n * Q n := (Q_neg_P_neg n).1

/-- (2.5), `P` half. -/
lemma Q_dvd_P_add (n k : ℤ) : Q k ∣ P (n + 2 * k) + sgn k * P n := by
  refine ⟨2 * Q n * P k + 2 * P n * Q k, ?_⟩
  rw [P_add, Q_two_mul, P_two_mul]
  linear_combination (-P n) * Q_sq_sub k

/-- (2.5), `Q` half. -/
lemma Q_dvd_Q_add (n k : ℤ) : Q k ∣ Q (n + 2 * k) + sgn k * Q n := by
  refine ⟨2 * Q n * Q k + 4 * P n * P k, ?_⟩
  rw [Q_add, Q_two_mul, P_two_mul]
  linear_combination (-Q n) * Q_sq_sub k

lemma pos_nat (n : ℕ) : 1 ≤ Q n ∧ 0 ≤ P n ∧ (1 ≤ n → 1 ≤ P n) := by
  induction n with
  | zero => simp [Q_zero, P_zero]
  | succ n ih =>
    push_cast
    rw [Q_add_one, P_add_one]
    omega

lemma P_pos_of_odd {n : ℤ} (h : Odd n) : 1 ≤ P n := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact (pos_nat n).2.2 (by rcases h with ⟨k, hk⟩; omega)
  · have := (pos_nat (-n).toNat).2.2 (by omega)
    rw [Int.toNat_of_nonneg (by omega), P_neg, sgn_odd h] at this
    linarith

/-- The fundamental solution `3 + 2√2` of `x ^ 2 - 2 y ^ 2 = 1`. -/
def f : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

lemma f_isFundamental : Pell.IsFundamental f := by
  refine ⟨by simp [f], by simp [f], fun {b} hb => ?_⟩
  have hp := b.prop
  simp only [f, Pell.Solution₁.x_mk]
  by_contra hlt
  have hx : b.x = 2 := by omega
  rw [hx] at hp
  omega

lemma coe_u_sq : ((u : ℤ√2)) ^ 2 = ⟨3, 2⟩ := by
  ext <;> simp [u, sq]

/-- Every nonnegative solution of `a ^ 2 - 2 b ^ 2 = -1` is `(Q n, P n)` with `n` odd. -/
theorem neg_pell_classify {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 - 2 * b ^ 2 = -1) :
    ∃ n : ℤ, Odd n ∧ a = Q n ∧ b = P n := by
  set s : Pell.Solution₁ 2 := Pell.Solution₁.mk (a + 2 * b) (a + b) (by linear_combination -h)
  obtain ⟨m, hm⟩ := f_isFundamental.eq_pow_of_nonneg (a := s)
    (by simp [s]; nlinarith) (by simp [s]; omega)
  have hc : ((u ^ (2 * (m : ℤ)) : (ℤ√2)ˣ) : ℤ√2) = ⟨a + 2 * b, a + b⟩ := by
    have h1 := congrArg (fun t : Pell.Solution₁ 2 => (t : ℤ√2)) hm
    simp only [s, Pell.Solution₁.coe_mk] at h1
    rw [h1, zpow_mul, zpow_natCast, zpow_two]
    push_cast
    rw [← sq, coe_u_sq]
    rfl
  rw [coe_u_zpow] at hc
  have hQ := congrArg Zsqrtd.re hc
  have hP := congrArg Zsqrtd.im hc
  simp only at hQ hP
  have h2 : 2 * (m : ℤ) = (2 * m - 1) + 1 := by ring
  rw [h2, Q_add_one] at hQ
  rw [h2, P_add_one] at hP
  exact ⟨2 * m - 1, ⟨m - 1, by ring⟩, by omega, by omega⟩

end RefactorableFC.LjunggrenProof

namespace RefactorableFC.LjunggrenProof

/-- One step of `(Q, P) ↦ (Q + 2P, Q + P)`, reduced mod `a`. -/
def stp (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := ((s.1 + 2 * s.2) % a, (s.1 + s.2) % a)

/-- `(Q n mod a, P n mod a)` computed by iteration. -/
def qp (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % a, 0)
  | n + 1 => stp a (qp a n)

/-- `v` is a square mod `a`. -/
def isSqMod (a v : ℕ) : Bool := (List.range a).any fun t => t * t % a == v

/-- The (prime, period) pairs of Luo–Lin §3. -/
def mods : List (ℕ × ℕ) :=
  [(13, 28), (113, 56), (3, 8), (7, 6), (83, 168), (41, 10), (19, 40), (31, 30), (281, 280),
    (71, 70), (241, 80)]

/-- Residue `r` (mod the period `T`) forces `P` to be a non-square mod `a`. -/
def bad (a T r : ℕ) : Bool := !isSqMod a (qp a (r % T)).2

/-- Every odd residue mod 1680 outside `±1, ±7 (mod 840)` is killed by one modulus. -/
def sieveOK : Bool := (List.range 1680).all fun r =>
  r % 2 == 0 || [1, 7, 833, 839].contains (r % 840) || mods.any fun m => bad m.1 m.2 r

/-- Each period is a period of `(1 + √2) ^ n` mod its prime, is even, and divides 1680. -/
def periodOK : Bool :=
  mods.all fun m => qp m.1 m.2 == (1 % m.1, 0) && 1680 % m.2 == 0 && m.2 % 2 == 0 && 0 < m.1

set_option maxRecDepth 100000 in
theorem sieveOK_eq : sieveOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem periodOK_eq : periodOK = true := by decide +kernel

lemma qp_spec (a n : ℕ) : (Q n : ZMod a) = (qp a n).1 ∧ (P n : ZMod a) = (qp a n).2 := by
  induction n with
  | zero => simp [qp, Q_zero, P_zero]
  | succ n ih =>
    have h1 := Q_add_one (n : ℤ)
    have h2 := P_add_one (n : ℤ)
    push_cast at h1 h2 ⊢
    simp only [qp, stp, ZMod.natCast_mod]
    rw [h1, h2]
    push_cast
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

lemma qp_snd_lt {a : ℕ} (ha : 0 < a) (n : ℕ) : (qp a n).2 < a := by
  cases n with
  | zero => simpa [qp] using ha
  | succ n => exact Nat.mod_lt _ ha

lemma period_mul {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (j : ℤ) :
    (Q (T * j) : ZMod a) = 1 ∧ (P (T * j) : ZMod a) = 0 := by
  have hQ : (Q T : ZMod a) = 1 := by rw [(qp_spec a T).1, hT]; simp
  have hP : (P T : ZMod a) = 0 := by rw [(qp_spec a T).2, hT]; simp
  have hs : sgn (T : ℤ) = 1 := sgn_even (by exact_mod_cast hev)
  induction j using Int.induction_on with
  | zero => simp [Q_zero, P_zero]
  | succ j ih =>
    rw [mul_add, mul_one, Q_add, P_add]
    push_cast
    rw [ih.1, ih.2, hQ, hP]; simp
  | pred j ih =>
    rw [show (T : ℤ) * (-(j : ℤ) - 1) = T * -j + -T by ring, Q_add, P_add, Q_neg, P_neg, hs]
    push_cast
    rw [ih.1, ih.2, hQ, hP]; simp

/-- `(Q n, P n)` mod `a` depends only on `n` mod a period `T`. -/
lemma QP_mod {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (hTpos : 0 < T) (n : ℤ) :
    (Q n : ZMod a) = (qp a (n % T).toNat).1 ∧ (P n : ZMod a) = (qp a (n % T).toNat).2 := by
  set r := (n % T).toNat with hr
  have hrz : (r : ℤ) = n % T := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hTpos.ne'))
  have hn : n = (r : ℤ) + T * (n / T) := by rw [hrz]; exact (Int.emod_add_mul_ediv n T).symm
  have h1 := (qp_spec a r).1
  have h2 := (qp_spec a r).2
  constructor
  · rw [hn, Q_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2, h1]; ring
  · rw [hn, P_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2, h2]; ring

lemma cast_mod {x : ℤ} {a c : ℕ} (h : (x : ZMod a) = (c : ZMod a)) : x % a = (c : ℤ) % a := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff'] at h; exact h

lemma isSqMod_of {a T : ℕ} (ha : 0 < a) (hT : qp a T = (1 % a, 0)) (hev : Even T)
    (hdvd : T ∣ 1680) {n : ℤ} (hsq : IsSquare (P n)) :
    isSqMod a (qp a ((n % 1680).toNat % T)).2 = true := by
  have : NeZero a := ⟨ha.ne'⟩
  have hTpos : 0 < T := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  set r := (n % 1680).toNat % T with hr
  have hrz : ((r : ℕ) : ℤ) = n % T := by
    rw [hr]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_emod_of_dvd n (by exact_mod_cast hdvd)
  have hn : n = (r : ℤ) + T * (n / T) := by rw [hrz]; exact (Int.emod_add_mul_ediv n T).symm
  have hPn : (P n : ZMod a) = (qp a r).2 := by
    rw [hn, P_add]; push_cast
    rw [(period_mul hT hev _).1, (period_mul hT hev _).2]
    have := (qp_spec a r).2
    rw [this]; ring
  obtain ⟨y, hy⟩ := hsq
  have hv := qp_snd_lt ha r
  unfold isSqMod
  rw [List.any_eq_true]
  refine ⟨(y : ZMod a).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
  rw [beq_iff_eq]
  have h1 : (((y : ZMod a).val * (y : ZMod a).val : ℕ) : ZMod a) = ((qp a r).2 : ZMod a) := by
    push_cast; rw [ZMod.natCast_zmod_val, ← hPn, hy]; push_cast; ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1, Nat.mod_eq_of_lt hv]

/-- Luo–Lin Lemma 3.1. -/
theorem sieve {n : ℤ} (hodd : Odd n) (hsq : IsSquare (P n)) :
    n % 840 = 1 ∨ n % 840 = 7 ∨ n % 840 = 833 ∨ n % 840 = 839 := by
  set r := (n % 1680).toNat with hr
  have hr0 : (r : ℤ) = n % 1680 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hrlt : r < 1680 := by omega
  have h840 : n % 840 = ((r % 840 : ℕ) : ℤ) := by
    push_cast; rw [hr0]; exact (Int.emod_emod_of_dvd n (by norm_num)).symm
  have hodd' : r % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩; omega
  have hs := sieveOK_eq
  unfold sieveOK at hs
  rw [List.all_eq_true] at hs
  have := hs r (List.mem_range.2 hrlt)
  simp only [Bool.or_eq_true, beq_iff_eq, hodd', List.any_eq_true] at this
  rcases this with (h | h) | ⟨m, hm, hb⟩
  · omega
  · simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [h840]; omega
  · exfalso
    have hp := periodOK_eq
    unfold periodOK at hp
    rw [List.all_eq_true] at hp
    have := hp m hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨hT, hd⟩, he⟩, ha⟩ := this
    have := isSqMod_of ha hT (Nat.even_iff.2 he) (Nat.dvd_of_mod_eq_zero hd) hsq
    rw [← hr] at this
    simp [bad, this] at hb

end RefactorableFC.LjunggrenProof

namespace RefactorableFC.LjunggrenProof

/-- Residues of `Q k`, `P k`, `P (k + 1)` for `k ≡ 9 (mod 12)`, read off the period 24 mod 40. -/
lemma res40 {k : ℤ} (hk : k % 12 = 9) :
    Q k % 8 = 1 ∧ P k % 2 = 1 ∧ P (k + 1) % 4 = 2 ∧ P (k + 1) % 5 = 3 := by
  have hT : qp 40 24 = (1 % 40, 0) := by decide +kernel
  have h1 := QP_mod hT (by decide) (by norm_num) k
  have h2 := QP_mod hT (by decide) (by norm_num) (k + 1)
  simp only [Nat.cast_ofNat] at h1 h2
  have hk24 : k % 24 = 9 ∨ k % 24 = 21 := by omega
  rcases hk24 with h | h
  · have h' : (k + 1) % 24 = 10 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    have c1 : (qp 40 9).1 % 8 = 1 := by decide +kernel
    have c2 : (qp 40 9).2 % 2 = 1 := by decide +kernel
    have c3 : (qp 40 10).2 % 4 = 2 := by decide +kernel
    have c4 : (qp 40 10).2 % 5 = 3 := by decide +kernel
    simp only [show ((9 : ℤ)).toNat = 9 from rfl, show ((10 : ℤ)).toNat = 10 from rfl] at a1 a2 a3
    omega
  · have h' : (k + 1) % 24 = 22 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    have c1 : (qp 40 21).1 % 8 = 1 := by decide +kernel
    have c2 : (qp 40 21).2 % 2 = 1 := by decide +kernel
    have c3 : (qp 40 22).2 % 4 = 2 := by decide +kernel
    have c4 : (qp 40 22).2 % 5 = 3 := by decide +kernel
    simp only [show ((21 : ℤ)).toNat = 21 from rfl, show ((22 : ℤ)).toNat = 22 from rfl] at a1 a2 a3
    omega

lemma J_congr {a b R : ℤ} {Rn : ℕ} (hR : (Rn : ℤ) = R) (h : R ∣ a - b) :
    jacobiSym a Rn = jacobiSym b Rn :=
  jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hR ▸ h)))

lemma J_sq_one {a x : ℤ} {Rn : ℕ} (_hR : 0 < (Rn : ℤ)) (h : (Rn : ℤ) ∣ a - x ^ 2)
    (hc : IsCoprime x Rn) : jacobiSym a Rn = 1 := by
  rw [J_congr rfl h]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hc)

/-- `R k ∣ P (n) + P (1 + 4 k)` for `n = 1 + (24 m - 8) k`. -/
lemma R_dvd {k m : ℤ} (hk : Odd k) :
    (8 * P k ^ 2 - 4 * P k - 1) ∣ P (1 + (24 * m - 8) * k) + P (1 + 4 * k) := by
  set R := 8 * P k ^ 2 - 4 * P k - 1 with hR
  have e := Q_sq_sub k
  rw [sgn_odd hk] at e
  have h6 : R ∣ Q (6 * k) := by
    have h1 : Q (6 * k) = Q (2 * k) * (Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2) := by
      rw [show 6 * k = 2 * k + 2 * (2 * k) by ring, Q_add, Q_two_mul (2 * k),
        P_two_mul (2 * k)]; ring
    have hfac : Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2 = (8 * P k ^ 2 + 4 * P k - 1) * R := by
      rw [Q_two_mul, P_two_mul, hR]
      linear_combination (30 * P k ^ 2 + Q k ^ 2 - 1) * e
    rw [h1, hfac]; exact ⟨Q (2 * k) * (8 * P k ^ 2 + 4 * P k - 1), by ring⟩
  have hstep : ∀ x, R ∣ P (x + 12 * k) + P x := by
    intro x
    have := Q_dvd_P_add x (6 * k)
    rw [sgn_even ⟨3 * k, by ring⟩, one_mul, show x + 2 * (6 * k) = x + 12 * k by ring] at this
    exact h6.trans this
  have h24 : ∀ y, R ∣ P (y + 24 * k) - P y := by
    intro y
    have a := hstep (y + 12 * k)
    have b := hstep y
    rw [show y + 12 * k + 12 * k = y + 24 * k by ring] at a
    have := dvd_sub a b
    rwa [show P (y + 24 * k) + P (y + 12 * k) - (P (y + 12 * k) + P y)
      = P (y + 24 * k) - P y by ring] at this
  have hj : ∀ j : ℤ, ∀ x, R ∣ P (x + 24 * k * j) - P x := by
    intro j
    induction j using Int.induction_on with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have := dvd_add (h24 (x + 24 * k * j)) (ih x)
      rwa [show x + 24 * k * j + 24 * k = x + 24 * k * (j + 1) by ring, sub_add_sub_cancel]
        at this
    | pred j ih =>
      intro x
      have h := h24 (x + 24 * k * (-j - 1))
      rw [show x + 24 * k * (-j - 1) + 24 * k = x + 24 * k * -j by ring] at h
      have hd := dvd_sub (ih x) h
      rwa [show P (x + 24 * k * -(j : ℤ)) - P x -
          (P (x + 24 * k * -(j : ℤ)) - P (x + 24 * k * (-(j : ℤ) - 1))) =
          P (x + 24 * k * (-(j : ℤ) - 1)) - P x by abel] at hd
  have a := hj (m - 1) (1 + 4 * k + 12 * k)
  have b := hstep (1 + 4 * k)
  rw [show 1 + 4 * k + 12 * k + 24 * k * (m - 1) = 1 + (24 * m - 8) * k by ring] at a
  have hd := dvd_add a b
  rwa [show P (1 + (24 * m - 8) * k) - P (1 + 4 * k + 12 * k) +
      (P (1 + 4 * k + 12 * k) + P (1 + 4 * k)) =
      P (1 + (24 * m - 8) * k) + P (1 + 4 * k) by abel] at hd

/-- The pure algebra of Theorem 1.1, after the Pell sequences are named. -/
lemma theorem_1_1_core {q p q' p' Pn P14 : ℤ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hq8 : q % 8 = 1) (hp2 : p % 2 = 1) (hp4 : p' % 4 = 2) (hp5 : p' % 5 = 3)
    (e : q ^ 2 - 2 * p ^ 2 = -1) (e' : q' ^ 2 - 2 * p' ^ 2 = 1)
    (hp' : p' = q + p) (hq' : q' = q + 2 * p)
    (hP14 : P14 = (q ^ 2 + 2 * p ^ 2) ^ 2 + 2 * (2 * p * q) ^ 2
      + 2 * (2 * p * q) * (q ^ 2 + 2 * p ^ 2))
    (hdvd : (8 * p ^ 2 - 4 * p - 1) ∣ Pn + P14) :
    jacobiSym Pn (8 * p ^ 2 - 4 * p - 1).toNat = -1 := by
  have hR0 : 0 < 8 * p ^ 2 - 4 * p - 1 := by nlinarith
  set Rn := (8 * p ^ 2 - 4 * p - 1).toNat with hRndef
  have hRn : (Rn : ℤ) = 8 * p ^ 2 - 4 * p - 1 := Int.toNat_of_nonneg hR0.le
  have hR8 : Rn % 8 = 3 := by
    have hpj : p = 2 * (p / 2) + 1 := by omega
    have : (Rn : ℤ) = 8 * (4 * (p / 2) ^ 2 + 3 * (p / 2)) + 3 := by
      rw [hRn]; nth_rw 1 [hpj]; nth_rw 2 [hpj]; ring
    omega
  have hRodd : Odd Rn := Nat.odd_iff.2 (by omega)
  -- step 1: `P n ≡ T0 (mod R)`
  set T0 := -4 * p ^ 2 + 2 * p - q * (2 * p + 1) with hT0
  have s1 : jacobiSym Pn Rn = jacobiSym T0 Rn := by
    refine J_congr hRn ?_
    have h2 : (8 * p ^ 2 - 4 * p - 1) ∣ P14 + T0 :=
      ⟨-(-4 * p ^ 2 - 2 * p * q - 2 * p - q + 1), by
        rw [hP14, hT0]
        linear_combination (-(-14 * p ^ 2 - 4 * p * q - q ^ 2 + 1)) * e⟩
    have hd := dvd_sub hdvd h2
    rwa [show Pn + P14 - (P14 + T0) = Pn - T0 by abel] at hd
  -- step 2: `J(-2 | R) = 1`
  have hneg2 : jacobiSym (-2) Rn = 1 := by
    rw [jacobiSym.at_neg_two hRodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have : Rn % 2 = 1 := by omega
    simp [hR8, this]
  have s2 : jacobiSym T0 Rn = jacobiSym (1 + q * (4 * p + 2)) Rn := by
    rw [show jacobiSym T0 Rn = jacobiSym (-2) Rn * jacobiSym T0 Rn by rw [hneg2, one_mul],
      ← jacobiSym.mul_left]
    exact J_congr hRn ⟨1, by rw [hT0]; ring⟩
  -- Lemma 4.1, first half: `J(Q k | R k) = 1`
  have hq0 : 0 ≤ q := by omega
  set qn := q.toNat with hqndef
  have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg hq0
  have L41a : jacobiSym q Rn = 1 := by
    rw [← hqn, jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hRodd, hRn]
    refine J_sq_one (x := 2 * p - 1) (by omega) ⟨2 * q, by rw [hqn]; linear_combination (-2) * e⟩
      ⟨2 * p + 1, -2 * q, by rw [hqn]; linear_combination (-2) * e⟩
  -- step 4
  set N := p' - 1 with hN
  have hN0 : 0 < N := by omega
  set Nn := N.toNat with hNndef
  have hNn : (Nn : ℤ) = N := Int.toNat_of_nonneg hN0.le
  have hN4 : Nn % 4 = 1 := by omega
  have hN5 : Nn % 5 = 2 := by omega
  have s4 : jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym N Rn := by
    rw [show jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym q Rn * jacobiSym (1 + q * (4 * p + 2)) Rn
      by rw [L41a, one_mul], ← jacobiSym.mul_left]
    exact J_congr hRn ⟨p + 1, by rw [hN, hp']; linear_combination (4 * p + 2) * e⟩
  -- step 5: reciprocity
  have s5 : jacobiSym N Rn = jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn := by
    rw [← hNn, jacobiSym.quadratic_reciprocity_one_mod_four hN4 hRodd, hRn]
  -- step 6: `R ≡ 5 (7 - 4 Q_{k+1}) (mod N)`
  have hpq : p = q' - p' := by omega
  have s6 : jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn = jacobiSym 5 Nn * jacobiSym (7 - 4 * q') Nn := by
    rw [← jacobiSym.mul_left]
    exact J_congr hNn ⟨24 * p' - 16 * q' + 28, by rw [hpq, hN]; linear_combination 8 * e'⟩
  -- Lemma 4.1, second half
  have L41b : jacobiSym (7 - 4 * q') Nn = 1 :=
    J_sq_one (x := q' - 2) (by omega) ⟨-(2 * p' + 2), by rw [hNn, hN]; linear_combination (-1) * e'⟩
      ⟨-(q' + 2), 2 * p' + 2, by rw [hNn, hN]; linear_combination (-1) * e'⟩
  -- step 7
  have s7 : jacobiSym 5 Nn = -1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := Nn) (by norm_num)
      (Nat.odd_iff.2 (by omega))
    push_cast at h
    rw [h, jacobiSym.mod_left, show ((Nn : ℤ) % ((5 : ℕ) : ℤ)) = 2 by omega]
    norm_num
  rw [s1, s2, s4, s5, s6, L41b, s7]; norm_num

/-- Luo–Lin Theorem 1.1. -/
theorem theorem_1_1 {k m : ℤ} (hk0 : 0 < k) (hk : k % 12 = 9) :
    jacobiSym (P (1 + (24 * m - 8) * k)) (8 * P k ^ 2 - 4 * P k - 1).toNat = -1 := by
  have hko : Odd k := Int.odd_iff.2 (by omega)
  have hk1e : Even (k + 1) := Int.even_iff.2 (by omega)
  obtain ⟨hq8, hp2, hp4, hp5⟩ := res40 hk
  have hpos : 1 ≤ Q k ∧ 1 ≤ P k := by
    have := pos_nat k.toNat
    rw [Int.toNat_of_nonneg hk0.le] at this
    exact ⟨this.1, this.2.2 (by omega)⟩
  have e := Q_sq_sub k
  rw [sgn_odd hko] at e
  have e' := Q_sq_sub (k + 1)
  rw [sgn_even hk1e] at e'
  have hP14 : P (1 + 4 * k) = (Q k ^ 2 + 2 * P k ^ 2) ^ 2 + 2 * (2 * P k * Q k) ^ 2
      + 2 * (2 * P k * Q k) * (Q k ^ 2 + 2 * P k ^ 2) := by
    rw [show 1 + 4 * k = 2 * (2 * k) + 1 by ring, P_add_one]
    simp only [Q_two_mul, P_two_mul]
  exact theorem_1_1_core hpos.2 hpos.1 hq8 hp2 hp4 hp5 e e' (P_add_one k) (Q_add_one k) hP14
    (R_dvd hko)

end RefactorableFC.LjunggrenProof

namespace RefactorableFC.LjunggrenProof

/-- Luo–Lin Lemma 5.1, even case: `x ^ 6 + 5 x ^ 4 + 6 x ^ 2 + 1 = s ^ 2` with `x = 2 z`, `z ≥ 1`,
forces `z = 1`. -/
lemma sextic {z s : ℤ} (hz : 1 ≤ z) (hs : 0 ≤ s)
    (h : (2 * z) ^ 6 + 5 * (2 * z) ^ 4 + 6 * (2 * z) ^ 2 + 1 = s ^ 2) : z = 1 := by
  set A := 8 * z ^ 3 + 5 * z with hA
  have hf : s ^ 2 = A ^ 2 - z ^ 2 + 1 := by rw [← h, hA]; ring
  have hA1 : 1 ≤ A := by nlinarith
  have hlo : (A - 1) ^ 2 < s ^ 2 := by rw [hf]; nlinarith
  have hhi : s ^ 2 ≤ A ^ 2 := by rw [hf]; nlinarith
  have h1 : A - 1 < s := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : s ≤ A := by
    by_contra hc; push Not at hc; nlinarith
  have hsA : s = A := by omega
  rw [hsA] at hf
  nlinarith

lemma three_le_Q_nat (n : ℕ) (hn : 2 ≤ n) : 3 ≤ Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · have h1 := Q_add_one 1
        rw [Q_one, P_one] at h1
        push_cast; rw [show (1 : ℤ) + 1 = 2 by norm_num] at h1; omega
    · have := ih h
      have h1 := Q_add_one (n : ℤ)
      have := (pos_nat n).2.1
      push_cast; omega

/-- `|Q m| = 1` with `m` odd forces `m = ±1`. -/
lemma eq_one_of_Q {m : ℤ} (h : Q m = 1 ∨ Q m = -1) : m = 1 ∨ m = -1 ∨ m = 0 := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · interval_cases m <;> simp
    · have := three_le_Q_nat m h2; omega
  · have hm' : 0 ≤ -m := by omega
    have hq := Q_neg (-m)
    rw [neg_neg] at hq
    lift (-m) to ℕ using hm' with k hk
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k <;> omega
    · have := three_le_Q_nat k h2
      have hs := sgn_sq (k : ℤ)
      have : sgn (k : ℤ) = 1 ∨ sgn (k : ℤ) = -1 := by
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (k : ℤ)) with h | h <;> simp [sgn, h]
      rcases this with h3 | h3 <;> rw [h3] at hq <;> omega

lemma P_seven_mul (m : ℤ) :
    P (7 * m) = P m * (7 * Q m ^ 6 + 70 * Q m ^ 4 * P m ^ 2 + 84 * Q m ^ 2 * P m ^ 4
      + 8 * P m ^ 6) := by
  rw [show 7 * m = m + (m + (m + (m + (m + (m + m))))) by ring]
  simp only [Q_add, P_add]
  ring

/-- Luo–Lin Lemma 5.2: `n = 7 m`, `m` odd, `P n` a square ⇒ `m = ±1`. -/
theorem seven {m : ℤ} (hm : Odd m) (hsq : IsSquare (P (7 * m))) : m = 1 ∨ m = -1 := by
  have e := Q_sq_sub m
  rw [sgn_odd hm] at e
  set q := Q m
  set p := P m
  set S := 7 * q ^ 6 + 70 * q ^ 4 * p ^ 2 + 84 * q ^ 2 * p ^ 4 + 8 * p ^ 6 with hS
  have hp1 : 1 ≤ p := P_pos_of_odd hm
  have hSpos : 0 < S := by positivity
  have h7 : ¬ (7 : ℤ) ∣ p := by
    rintro ⟨c, hc⟩
    have : q ^ 2 % 7 = 6 := by
      have : q ^ 2 = 7 * (14 * c ^ 2) - 1 := by rw [hc] at e; linear_combination e
      omega
    have h := Int.emod_emod_of_dvd q (by norm_num : (7 : ℤ) ∣ 7)
    have : q ^ 2 % 7 = (q % 7) ^ 2 % 7 := by rw [sq, sq, Int.mul_emod]
    have hq7 : 0 ≤ q % 7 ∧ q % 7 < 7 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    obtain ⟨h0, h6⟩ := hq7
    interval_cases hr : q % 7 <;> omega
  have hcop : IsCoprime p S := by
    -- S ≡ -7 (mod p) and 7 ∤ p, 7 prime
    have hSmod : S = 7 * q ^ 6 + p * (70 * q ^ 4 * p + 84 * q ^ 2 * p ^ 3 + 8 * p ^ 5) := by
      rw [hS]; ring
    have hq6 : IsCoprime p q := by
      refine ⟨2 * p, -q, ?_⟩; linear_combination (-1 : ℤ) * e
    have h7p : IsCoprime p 7 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Int.gcd p 7 ∣ 7 := by
        have := Int.gcd_dvd_right (a := p) (b := 7); exact_mod_cast this
      have h7' : Nat.Prime 7 := by norm_num
      rcases (Nat.dvd_prime h7').1 hd with h | h
      · exact h
      · exfalso; apply h7
        have := Int.gcd_dvd_left (a := p) (b := 7)
        rw [h] at this; exact_mod_cast this
    have : IsCoprime p (7 * q ^ 6) := h7p.mul_right (hq6.pow_right)
    rw [hSmod]
    exact this.add_mul_left_right _
  obtain ⟨y, hy⟩ := hsq
  rw [P_seven_mul] at hy
  obtain ⟨s0, hs0⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm, hy, sq])
  have hSsq : S = |s0| ^ 2 := by
    rcases hs0 with h | h
    · rw [h, sq_abs]
    · exfalso; have := sq_nonneg s0; linarith
  have hqne : q ≠ 0 := by rintro hq; rw [hq] at e; nlinarith
  have hz : 1 ≤ |q| := Int.one_le_abs hqne
  have hf : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1 = |s0| ^ 2 := by
    rw [← hSsq, hS]
    have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
    have e2 : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1
        = 64 * (q ^ 2) ^ 3 + 80 * (q ^ 2) ^ 2 + 24 * q ^ 2 + 1 := by rw [← hq2]; ring
    rw [e2]
    linear_combination (4 * p ^ 4 + 44 * p ^ 2 * q ^ 2 + 2 * p ^ 2 + 57 * q ^ 4
      + 23 * q ^ 2 + 1) * e
  have h1 := sextic hz (abs_nonneg s0) hf
  have hq1 : q = 1 ∨ q = -1 := by
    rcases abs_eq (zero_le_one) |>.1 h1 with h | h <;> simp [h]
  rcases eq_one_of_Q hq1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h] at hm; exact absurd hm (by decide)

end RefactorableFC.LjunggrenProof

namespace RefactorableFC.LjunggrenProof

/-- Luo–Lin Lemma 4.2. -/
lemma split {n : ℤ} (h1 : n % 840 = 1) (hne : n ≠ 1) :
    ∃ m k : ℤ, n = 1 + (24 * m - 8) * k ∧ 0 < k ∧ k % 12 = 9 := by
  obtain ⟨t, ht⟩ : ∃ t, n - 1 = 840 * t := ⟨(n - 1) / 840, by omega⟩
  have ht0 : t.natAbs ≠ 0 := by omega
  obtain ⟨e, w, hw, hsw⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 3 (by norm_num)
  set X : ℤ := 3 ^ e with hX
  have hXodd : X % 2 = 1 := by
    rw [hX, ← Int.odd_iff]; exact Odd.pow (by decide)
  have hXpos : 0 < X := by positivity
  have hw3 : (w : ℤ) % 3 ≠ 0 := by
    intro h; exact hw (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
  obtain ⟨w', hw', htw⟩ : ∃ w' : ℤ, w' % 3 ≠ 0 ∧ t = w' * X := by
    rcases Int.natAbs_eq t with h | h
    · exact ⟨w, hw3, by rw [h, hsw]; push_cast; ring⟩
    · exact ⟨-w, by omega, by rw [h, hsw]; push_cast; ring⟩
  have hn : n = 1 + 840 * (w' * X) := by rw [← htw]; omega
  have hX4 : X % 4 = 1 ∨ X % 4 = 3 := by omega
  have hl : (8 * w') % 24 = 8 ∨ (8 * w') % 24 = 16 := by omega
  rcases hX4 with hX4 | hX4 <;> rcases hl with hl | hl
  · -- l = 5 l0, k = 7 (3 X)
    refine ⟨(5 * (8 * w') + 8) / 24, 7 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((5 * (8 * w') + 8) / 24) - 8 = 5 * (8 * w') by omega, hn]; ring
  · -- l = l0, k = 35 (3 X)
    refine ⟨(8 * w' + 8) / 24, 35 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((8 * w' + 8) / 24) - 8 = 8 * w' by omega, hn]; ring
  · -- l = 35 l0, k = 3 X
    refine ⟨(35 * (8 * w') + 8) / 24, 3 * X, ?_, by omega, by omega⟩
    rw [show 24 * ((35 * (8 * w') + 8) / 24) - 8 = 35 * (8 * w') by omega, hn]; ring
  · -- l = 7 l0, k = 5 (3 X)
    refine ⟨(7 * (8 * w') + 8) / 24, 5 * (3 * X), ?_, by omega, by omega⟩
    rw [show 24 * ((7 * (8 * w') + 8) / 24) - 8 = 7 * (8 * w') by omega, hn]; ring

/-- Luo–Lin Corollary 4.3, the `n ≡ 1 (mod 840)` half. -/
lemma cor_4_3 {n : ℤ} (h1 : n % 840 = 1) (hsq : IsSquare (P n)) : n = 1 := by
  by_contra hne
  obtain ⟨m, k, rfl, hk0, hk⟩ := split h1 hne
  have hJ := theorem_1_1 (m := m) hk0 hk
  obtain ⟨y, hy⟩ := hsq
  rw [hy, ← sq, jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym y (8 * P k ^ 2 - 4 * P k - 1).toNat)]

lemma P_neg_odd {n : ℤ} (h : Odd n) : P (-n) = P n := by
  rw [P_neg, sgn_odd h]; ring

/-- All odd `n` with `P n` a square: `n = ±1, ±7`. -/
theorem P_sq {n : ℤ} (hodd : Odd n) (hsq : IsSquare (P n)) :
    n = 1 ∨ n = -1 ∨ n = 7 ∨ n = -7 := by
  rcases sieve hodd hsq with h | h | h | h
  · exact Or.inl (cor_4_3 h hsq)
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : Odd m := by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)
    rcases seven hm hsq with rfl | rfl <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : Odd m := by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)
    rcases seven hm hsq with rfl | rfl <;> simp
  · have h' : (-n) % 840 = 1 := by omega
    have := cor_4_3 h' (by rwa [P_neg_odd hodd])
    omega

lemma Q_seven : Q 7 = 239 := by
  simp only [show (7 : ℤ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num, Q_add_one, P_add_one,
    Q_zero, P_zero]
  norm_num

/-- **Ljunggren's theorem** (1942), by the elementary method of Luo–Lin (Proc. AMS 154 (2026)). -/
theorem ljunggren : ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239 := by
  intro x y h
  have h' : (x : ℤ) ^ 2 - 2 * ((y : ℤ) ^ 2) ^ 2 = -1 := by
    have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((2 * y ^ 4 : ℕ) : ℤ) := by rw [h]
    push_cast at this; linear_combination this
  obtain ⟨n, hodd, hx, hy⟩ := neg_pell_classify (by positivity) (by positivity) h'
  have hsq : IsSquare (P n) := ⟨(y : ℤ), by rw [← hy]; ring⟩
  have hs1 := sgn_odd (show Odd (1 : ℤ) by decide)
  have hs7 := sgn_odd (show Odd (7 : ℤ) by decide)
  rcases P_sq hodd hsq with rfl | rfl | rfl | rfl
  · left; rw [Q_one] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs1, Q_one] at hx; omega
  · right; rw [Q_seven] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs7, Q_seven] at hx; omega

end RefactorableFC.LjunggrenProof

-- Exponents
namespace Stormer

/-- Every exponent at least three is divisible by four or by an odd prime. -/
theorem four_or_odd_prime (m : ℕ) (hm : 3 ≤ m) :
    4 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact Or.inl h4
  right
  have extract (n : ℕ) (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hp2 : p ≠ 2 := fun e => ho (e ▸ hd)
    exact ⟨p, hp, hp.odd_of_ne_two hp2, hd⟩
  by_cases he : 2 ∣ m
  · obtain ⟨k, hk⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hko : ¬ 2 ∣ k := by
      rintro ⟨t, ht⟩
      apply h4
      exact ⟨t, by omega⟩
    obtain ⟨p, hp, ho, hd⟩ := extract k hk2 hko
    have hkm : k ∣ m := by
      rw [hk]
      exact dvd_mul_left k 2
    exact ⟨p, hp, ho, hd.trans hkm⟩
  · exact extract m (by omega) he

/-- Combine the quartic and odd prime equations without changing the target. -/
theorem classify_exponents
    (quartic : ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239)
    (oddPrime : ∀ x y p : ℕ, p.Prime → Odd p → x ^ 2 + 1 = 2 * y ^ p → x = 1)
    (x y m : ℕ) (hm : 3 ≤ m) (h : x ^ 2 + 1 = 2 * y ^ m) :
    x = 1 ∨ x = 239 := by
  rcases four_or_odd_prime m hm with hfour | ⟨p, hp, ho, hdiv⟩
  · obtain ⟨k, rfl⟩ := hfour
    exact quartic x (y ^ k) (by simpa only [← pow_mul, Nat.mul_comm k 4] using h)
  · obtain ⟨k, rfl⟩ := hdiv
    left
    exact oddPrime x (y ^ k) p hp ho (by simpa only [← pow_mul, Nat.mul_comm k p] using h)

end Stormer

-- Extraction
namespace Stormer

private theorem unit_times_pow_of_coprime {a b c : GaussianInt} {p : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hprod : a * b = c ^ p) :
    ∃ (z : GaussianInt) (u : GaussianIntˣ), a = (u : GaussianInt) * z ^ p := by
  have hrel := Associates.mk_isRelPrime_iff.mpr hab.isRelPrime
  have hprod' : Associates.mk a * Associates.mk b = (Associates.mk c) ^ p := by
    rw [Associates.mk_mul_mk, hprod, Associates.mk_pow]
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow
    (Associates.mk_ne_zero.mpr ha) (Associates.mk_ne_zero.mpr hb)
    (fun _ h₁ h₂ hp => hp.not_isUnit (hrel h₁ h₂)) hprod'
  obtain ⟨z, rfl⟩ := Associates.mk_surjective d
  rw [← Associates.mk_pow] at hd
  obtain ⟨u, hu⟩ := (Associates.mk_eq_mk_iff_associated.mp hd).symm
  exact ⟨z, u, by simpa only [mul_comm] using hu.symm⟩

/-- Gaussian factorization of x+i after removing its factor 1+i.
The quotient and its conjugate have an explicit Bézout identity. -/
theorem extract_gaussian_power {x y p : ℕ} (heq : x ^ 2 + 1 = 2 * y ^ p) :
    ∃ (z : GaussianInt) (u : GaussianIntˣ),
      (⟨(x : ℤ), 1⟩ : GaussianInt) = (⟨1, 1⟩ : GaussianInt) *
        ((u : GaussianInt) * z ^ p) := by
  have hodd : ∃ n : ℕ, x = 2 * n + 1 := by
    refine ⟨x / 2, ?_⟩
    by_contra h
    have hx : x = 2 * (x / 2) := by omega
    have hs : x ^ 2 = 4 * (x / 2) ^ 2 := by
      calc
        x ^ 2 = (2 * (x / 2)) ^ 2 := congrArg (fun t : ℕ => t ^ 2) hx
        _ = _ := by ring
    omega
  obtain ⟨n, rfl⟩ := hodd
  let k : ℤ := n
  let a : GaussianInt := ⟨k + 1, -k⟩
  let b : GaussianInt := ⟨k + 1, k⟩
  have hcast : (2 * k + 1) ^ 2 + 1 = 2 * (y : ℤ) ^ p := by
    dsimp [k]
    exact_mod_cast heq
  have hnorm : 2 * k * (k + 1) + 1 = (y : ℤ) ^ p := by nlinarith
  have hprod : a * b = ((y : ℤ) : GaussianInt) ^ p := by
    rw [← Int.cast_pow]
    apply Zsqrtd.ext
    · simp only [a, b, Zsqrtd.re_mul, Zsqrtd.re_intCast]
      nlinarith [hnorm]
    · simp only [a, b, Zsqrtd.im_mul, Zsqrtd.im_intCast]
      ring
  let t := k * (k + 1)
  have hcop : IsCoprime a b := by
    refine ⟨(⟨k + 1 - t, k + t⟩ : GaussianInt), (⟨-t, -t⟩ : GaussianInt), ?_⟩
    apply Zsqrtd.ext
    all_goals simp [a, b, t]
    all_goals ring
  have ha : a ≠ 0 := by
    intro h
    have e : k + 1 = 0 := congrArg Zsqrtd.re h
    dsimp [k] at e
    omega
  have hb : b ≠ 0 := by
    intro h
    have e : k + 1 = 0 := congrArg Zsqrtd.re h
    dsimp [k] at e
    omega
  obtain ⟨z, u, hu⟩ := unit_times_pow_of_coprime ha hb hcop hprod
  refine ⟨z, u, ?_⟩
  rw [← hu]
  apply Zsqrtd.ext
  all_goals simp [a, k]
  ring

end Stormer

-- Normalize
/-! Gaussian-unit absorption and normalization of the coordinates in Størmer's odd-prime case. -/

namespace Stormer

private theorem unit_fourth (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have classify (v : GaussianInt) (hv : v.norm = 1) : v ^ 4 = 1 := by
    obtain ⟨a, b⟩ := v
    change a * a - (-1) * b * b = 1 at hv
    have ha₀ : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
    have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
    have hb₀ : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
    have hb₁ : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
    interval_cases a <;> interval_cases b <;> norm_num [pow_succ, Zsqrtd.ext_iff] at *
  exact classify _ ((Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr u.isUnit)

/-- Every odd power map on the fourth roots of unity has an explicit inverse. -/
theorem absorb_gaussian_unit (u : GaussianIntˣ) (z : GaussianInt) {p : ℕ} (hp : Odd p) :
    ∃ w : GaussianInt, (u : GaussianInt) * z ^ p = w ^ p := by
  refine ⟨(u : GaussianInt) ^ p * z, ?_⟩
  have h : ∃ k : ℕ, p * p = 4 * k + 1 := by
    obtain ⟨m, hm⟩ := hp
    exact ⟨m * m + m, by rw [hm]; ring⟩
  obtain ⟨k, hk⟩ := h
  rw [mul_pow, ← pow_mul, hk, pow_add, pow_mul, unit_fourth]
  simp

private theorem pow_offset (w d : GaussianInt) (n : ℕ) :
    ∃ v : GaussianInt, (w + d) ^ n = w ^ n + d * v := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v * (w + d) + w ^ n, ?_⟩
    rw [pow_succ, pow_succ, hv]
    ring

private theorem linear_factor (a b : ℤ) (p : ℕ) (hp : Odd p) :
    (a + (if p % 4 = 1 then (1 : ℤ) else -1) * b) ∣
      ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im := by
  let e : ℤ := if p % 4 = 1 then 1 else -1
  let w : GaussianInt := ⟨-e * b, b⟩
  let d : ℤ := a + e * b
  have hzw : (⟨a, b⟩ : GaussianInt) = w + (d : GaussianInt) := by
    ext <;> simp [w, d]
  obtain ⟨v, hv⟩ := pow_offset w (d : GaussianInt) p
  rw [← hzw] at hv
  have hzero : (w ^ p).re + (w ^ p).im = 0 := by
    obtain ⟨m, hm⟩ := hp
    by_cases h : p % 4 = 1
    · have he : e = 1 := by simp [e, h]
      have h4 : w ^ 4 = ((-4 * b ^ 4 : ℤ) : GaussianInt) := by
        ext <;> norm_num [w, he, pow_succ] <;> ring
      have hk : p = 4 * (p / 4) + 1 := by omega
      have hpow : w ^ p = ((-4 * b ^ 4 : ℤ) : GaussianInt) ^ (p / 4) * w := by
        conv_lhs => rw [hk, pow_add, pow_mul, h4, pow_one]
      rw [hpow, ← Int.cast_pow]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      simp [w, he]
    · have he : e = -1 := by simp [e, h]
      have h4 : w ^ 4 = ((-4 * b ^ 4 : ℤ) : GaussianInt) := by
        ext <;> norm_num [w, he, pow_succ] <;> ring
      have hk : p = 4 * (p / 4) + 3 := by omega
      have hpow : w ^ p = ((-4 * b ^ 4 : ℤ) : GaussianInt) ^ (p / 4) * w ^ 3 := by
        conv_lhs => rw [hk, pow_add, pow_mul, h4]
      rw [hpow, ← Int.cast_pow]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      norm_num [w, he, pow_succ]; ring
  refine ⟨v.re + v.im, ?_⟩
  rw [hv]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
  change _ = d * _
  linear_combination hzero

private theorem unit_linear_factor (a b : ℤ) (p : ℕ) (hp : Odd p)
    (hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1) :
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 ∨
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = -1 := by
  have hd := linear_factor a b p hp
  rw [hF] at hd
  have hu := isUnit_iff_dvd_one.mpr hd
  exact Int.isUnit_eq_one_or hu

private theorem sum_mod_four (z : GaussianInt) (h : Even z.im) (p : ℕ) :
    ∃ k : ℤ, (z ^ p).re + (z ^ p).im = (z.re + z.im) ^ p + 4 * k := by
  obtain ⟨t, ht⟩ := h
  induction p with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * (z.re + z.im) - (z ^ n).im * t, ?_⟩
    calc
      (z ^ (n + 1)).re + (z ^ (n + 1)).im =
          ((z ^ n).re + (z ^ n).im) * (z.re + z.im) - 2 * (z ^ n).im * z.im := by
            rw [pow_succ]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      _ = _ := by rw [hk, ht, pow_succ]; ring

private theorem positive_linear_factor {p : ℕ} (a b : ℤ) (hp : Odd p) (hb : Even b)
    (hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1) :
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 := by
  rcases unit_linear_factor a b p hp hF with hd | hd
  · exact hd
  · obtain ⟨k, hk⟩ := sum_mod_four (⟨a, b⟩ : GaussianInt) hb p
    change _ = (a + b) ^ p + 4 * k at hk
    rw [hF] at hk
    obtain ⟨t, ht⟩ := hb
    have hbase : (a + b) ≡ -1 [ZMOD 4] := by
      change (a + b) % 4 = (-1) % 4
      by_cases h : p % 4 = 1 <;> simp [h] at hd <;> omega
    have hres := hbase.pow p
    rw [hp.neg_one_pow] at hres
    change (a + b) ^ p % 4 = (-1) % 4 at hres
    omega

private theorem swap_coords (z : GaussianInt) (p : ℕ) (hp : Odd p) :
    ∃ w : GaussianInt, (w.im = z.re ∨ w.im = -z.re) ∧
      (w ^ p).re = (z ^ p).im ∧ (w ^ p).im = (z ^ p).re := by
  let I : GaussianInt := ⟨0, 1⟩
  have hi : I ^ 4 = 1 := by norm_num [I, pow_succ, Zsqrtd.ext_iff]
  have hi' : (-I) ^ 4 = 1 := by norm_num [I, pow_succ, Zsqrtd.ext_iff]
  have exchange (q : GaussianInt) : (I * star q).re = q.im ∧ (I * star q).im = q.re := by
    simp [I]
  obtain ⟨m, hm⟩ := hp
  by_cases h : p % 4 = 1
  · have hk : p = 4 * (p / 4) + 1 := by omega
    have hpI : I ^ p = I := by conv_lhs => rw [hk, pow_add, pow_mul, hi, one_pow, one_mul, pow_one]
    refine ⟨I * star z, Or.inl (by simp [I]), ?_⟩
    rw [mul_pow, hpI, ← star_pow]
    exact exchange (z ^ p)
  · have hk : p = 4 * (p / 4) + 3 := by omega
    have hpI : (-I) ^ p = I := by
      rw [hk, pow_add, pow_mul, hi', one_pow, one_mul]
      norm_num [I, pow_succ, Zsqrtd.ext_iff]
    refine ⟨(-I) * star z, Or.inr (by simp [I]), ?_⟩
    rw [mul_pow, hpI, ← star_pow]
    exact exchange (z ^ p)

/-- Normalize a Gaussian power representing x+i, allowing the signed exchange of its coordinates. -/
theorem normalize_extracted {x p : ℕ} (hp : Odd p) (z : GaussianInt) (u : GaussianIntˣ)
    (h : (⟨(x : ℤ), 1⟩ : GaussianInt) =
      (⟨1, 1⟩ : GaussianInt) * ((u : GaussianInt) * z ^ p)) :
    ∃ a b : ℤ, Even b ∧
      a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 ∧
      ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 ∧
      (((⟨a, b⟩ : GaussianInt) ^ p).re - ((⟨a, b⟩ : GaussianInt) ^ p).im = x ∨
       ((⟨a, b⟩ : GaussianInt) ^ p).re - ((⟨a, b⟩ : GaussianInt) ^ p).im = -(x : ℤ)) := by
  obtain ⟨v, hv⟩ := absorb_gaussian_unit u z hp
  rw [hv] at h
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, one_mul, mul_one] at hr hi
  have hsum : (v ^ p).re + (v ^ p).im = 1 := by linarith
  have hsub : (v ^ p).re - (v ^ p).im = x := by linarith
  by_cases he : Even v.im
  · obtain ⟨a, b⟩ := v
    exact ⟨a, b, he, positive_linear_factor a b hp he hsum, hsum, Or.inl hsub⟩
  · have hodd : v.re + (if p % 4 = 1 then (1 : ℤ) else -1) * v.im = 1 ∨
          v.re + (if p % 4 = 1 then (1 : ℤ) else -1) * v.im = -1 :=
      unit_linear_factor v.re v.im p hp hsum
    have hre : Even v.re := by
      simp only [Int.even_iff] at he ⊢
      by_cases hmod : p % 4 = 1 <;> simp [hmod] at hodd <;> omega
    obtain ⟨⟨a, b⟩, hb, hfirst, hsecond⟩ := swap_coords v p hp
    have hbe : Even b := by
      change b = v.re ∨ b = -v.re at hb
      rcases hb with hb | hb
      · rw [hb]; exact hre
      · rw [hb]; exact hre.neg
    have hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 := by
      rw [hfirst, hsecond, add_comm]; exact hsum
    refine ⟨a, b, hbe, positive_linear_factor a b hp hbe hF, hF, Or.inr ?_⟩
    rw [hfirst, hsecond]
    linarith

end Stormer

-- Binomial
/-!
# The binomial obstruction in Størmer's odd-exponent equation

After Gaussian factorization and normalization the root is
`1 + b * (s + i)`, where `s = ±1` and `b` is even. In the expansion of
the sum of the coordinates, the first nonconstant nonzero term has strictly
smaller 2-adic valuation than the remaining terms.
-/
namespace Stormer

private def coordSum : GaussianInt →+ ℤ where
  toFun z := z.re + z.im
  map_zero' := rfl
  map_add' a b := by change (a.re + b.re) + (a.im + b.im) = _; ring

private lemma coordSum_apply (z : GaussianInt) : coordSum z = z.re + z.im := rfl

private def direction (s : ℤ) : GaussianInt := ⟨s, 1⟩

private lemma coordSum_smul (c : ℤ) (z : GaussianInt) :
    coordSum ((c : GaussianInt) * z) = c * coordSum z := by
  change (((c : GaussianInt) * z).re + ((c : GaussianInt) * z).im) =
    c * (z.re + z.im)
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma direction_div (s : ℤ) (hs : s = 1 ∨ s = -1) (j : ℕ) :
    (2 : ℤ) ^ (j / 2) ∣ coordSum (direction s ^ j) := by
  have h2 : direction s ^ 2 = ((2 : ℤ) : GaussianInt) * (⟨0, s⟩ : GaussianInt) := by
    rcases hs with rfl | rfl <;> ext <;> norm_num [direction, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hpow : direction s ^ j = (((2 : ℤ) ^ (j / 2) : ℤ) : GaussianInt) *
      ((⟨0, s⟩ : GaussianInt) ^ (j / 2) * direction s ^ (j % 2)) := by
    calc
      direction s ^ j = direction s ^ (2 * (j / 2) + j % 2) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_mul, h2, mul_pow, Int.cast_pow]; ring
  rw [hpow, coordSum_smul]
  exact dvd_mul_right _ _

private lemma choose_two_order (j : ℕ) (hj : 2 ≤ j) :
    (j.choose 2).factorization 2 < j / 2 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j / 2, by omega⟩
  · subst j
    have hk0 : k ≠ 0 := by omega
    have hodd : 2*k-1 ≠ 0 := by omega
    have heq : (2*k).choose 2 = k * (2*k-1) := by
      rw [Nat.choose_two_right]
      calc
        2*k*(2*k-1)/2 = (k*(2*k-1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, Nat.factorization_mul hk0 hodd, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k-1), add_zero]
    exact (Nat.factorization_lt 2 hk0).trans_le (by omega)
  · subst j
    have hk0 : k ≠ 0 := by omega
    have heq : (2*k+1).choose 2 = k * (2*k+1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      calc
        (2*k+1)*(2*k)/2 = (k*(2*k+1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, Nat.factorization_mul hk0 (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k+1), add_zero]
    exact (Nat.factorization_lt 2 hk0).trans_le (by omega)

private lemma choose_tail_dvd (p j : ℕ) (hj : 2 ≤ j) (hjp : j ≤ p) :
    2 ^ ((p.choose 2).factorization 2 + 1) ∣ p.choose j * 2 ^ (j / 2) := by
  have hc := Nat.choose_ne_zero hjp
  have htwo := Nat.choose_ne_zero (hj.trans hjp)
  have htail : (p-2).choose (j-2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hjtwo := Nat.choose_ne_zero hj
  have h := congrArg (fun n : ℕ => n.factorization 2) (Nat.choose_mul (n := p) (k := j) (s := 2) hj)
  rw [Nat.factorization_mul hc hjtwo, Nat.factorization_mul htwo htail, Finsupp.add_apply, Finsupp.add_apply] at h
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hc (pow_ne_zero _ (by decide : 2 ≠ 0)))).2
  rw [Nat.factorization_mul hc (pow_ne_zero _ (by decide : 2 ≠ 0)), Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
  have := choose_two_order j hj
  omega

private def binTerm (p : ℕ) (s b : ℤ) (j : ℕ) : ℤ :=
  (p.choose j : ℤ) * b ^ j * coordSum (direction s ^ j)

private lemma bin_expand (p : ℕ) (s b : ℤ) :
    coordSum (((b : GaussianInt) * direction s + 1) ^ p) =
      ∑ j ∈ Finset.range (p+1), binTerm p s b j := by
  rw [add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, ← Int.cast_pow, binTerm]
  rw [mul_comm _ (p.choose j : GaussianInt)]
  change coordSum ((((p.choose j : ℤ) : GaussianInt) *
    (((b^j : ℤ) : GaussianInt) * direction s ^ j))) = _
  rw [coordSum_smul, coordSum_smul]
  ring

private lemma bin_zero (p : ℕ) (s b : ℤ) : binTerm p s b 0 = 1 := by
  simp [binTerm, coordSum_apply]
private lemma bin_one (p : ℕ) (s b : ℤ) : binTerm p s b 1 = p * b * (s + 1) := by
  simp [binTerm, coordSum_apply, direction]
private lemma bin_two_minus (p : ℕ) (b : ℤ) :
    binTerm p (-1) b 2 = -(2 * (p.choose 2 : ℤ) * b ^ 2) := by
  have hv : coordSum (direction (-1) ^ 2) = -2 := by
    norm_num [coordSum_apply, direction, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [binTerm, hv]
  ring

private lemma plus_obstruction (p : ℕ) (hp : Odd p) (b : ℤ) (hb : Even b)
    (hp3 : 3 ≤ p) (h : (∑ j ∈ Finset.range (p+1), binTerm p 1 b j) = 1) : b = 0 := by
  by_contra hb0
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have dterm (j : ℕ) : 4 * b ∣ binTerm p 1 b (2+j) := by
    have hdir := direction_div 1 (Or.inl rfl) (2+j)
    have ht : (2 : ℤ) ∣ coordSum (direction 1 ^ (2+j)) :=
      (dvd_pow_self (2 : ℤ) (by omega : (2+j)/2 ≠ 0)).trans hdir
    obtain ⟨q, hq⟩ := ht
    refine ⟨(p.choose (2+j) : ℤ) * v * b^j * q, ?_⟩
    rw [binTerm, hq, pow_add b 2 j, hv]
    ring
  have hdvd : 4*b ∣ (∑ j ∈ Finset.range (p-1), binTerm p 1 b (2+j)) :=
    Finset.dvd_sum (fun j _ => dterm j)
  have hsplit := Finset.sum_range_add (binTerm p 1 b) 2 (p-1)
  rw [show 2 + (p-1) = p+1 by omega, h] at hsplit
  have hsmall : (∑ j ∈ Finset.range 2, binTerm p 1 b j) = 1 + (p:ℤ)*b*2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, bin_zero, bin_one]
    norm_num
  rw [hsmall] at hsplit
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hsplit
  have hfactor : b * ((p:ℤ) + 2*q) = 0 := by nlinarith only [hsplit]
  have hz := (mul_eq_zero.mp hfactor).resolve_left hb0
  obtain ⟨k,hk⟩ := hp
  omega

private lemma minus_obstruction (p : ℕ) (b : ℤ) (hb : Even b) (hp3 : 3 ≤ p)
    (h : (∑ j ∈ Finset.range (p+1), binTerm p (-1) b j) = 1) : b = 0 := by
  by_contra hb0
  let t := (p.choose 2).factorization 2 + 1
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have dterm (j : ℕ) (hj : 3+j ≤ p) : (2:ℤ)^t * 2 * b^2 ∣ binTerm p (-1) b (3+j) := by
    have hcoeffNat := choose_tail_dvd p (3+j) (by omega) hj
    have hcoeff : (2:ℤ)^t ∣ (p.choose (3+j) : ℤ) * 2^((3+j)/2) := by
      exact_mod_cast hcoeffNat
    obtain ⟨c,hc⟩ := hcoeff
    obtain ⟨q,hq⟩ := direction_div (-1) (Or.inr rfl) (3+j)
    refine ⟨c * v * b^j * q, ?_⟩
    calc
      binTerm p (-1) b (3+j) =
        ((p.choose (3+j) : ℤ) * 2^((3+j)/2)) * (b^3 * b^j) * q := by
          rw [binTerm, hq, pow_add]; ring
      _ = _ := by rw [hc, hv]; ring
  have hdvd : (2:ℤ)^t * 2 * b^2 ∣ (∑ j ∈ Finset.range (p-2), binTerm p (-1) b (3+j)) := by
    apply Finset.dvd_sum
    intro j hj
    exact dterm j (by have := Finset.mem_range.mp hj; omega)
  have hsplit := Finset.sum_range_add (binTerm p (-1) b) 3 (p-2)
  rw [show 3 + (p-2) = p+1 by omega, h] at hsplit
  have hsmall : (∑ j ∈ Finset.range 3, binTerm p (-1) b j) = 1 - 2*(p.choose 2 : ℤ)*b^2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, bin_zero, bin_one, bin_two_minus]
    ring
  rw [hsmall] at hsplit
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hsplit
  have hz : b^2 * ((p.choose 2 : ℤ) - (2:ℤ)^t * q) = 0 := by nlinarith only [hsplit]
  have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb0)
  have hd : (2:ℤ)^t ∣ (p.choose 2 :ℤ) := ⟨q, sub_eq_zero.mp hh⟩
  have hnat : (2:ℕ)^t ∣ p.choose 2 := by exact_mod_cast hd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (by omega : 2 ≤ p))).mp hnat
  change (p.choose 2).factorization 2 + 1 ≤ (p.choose 2).factorization 2 at hle
  omega

theorem binomial_rigidity (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) (hb : Even b)
    (hd : a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1)
    (hF : ((⟨a,b⟩ : GaussianInt)^p).re + ((⟨a,b⟩ : GaussianInt)^p).im = 1) : b = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  change coordSum ((⟨a,b⟩ : GaussianInt)^p) = 1 at hF
  by_cases h4 : p % 4 = 1
  · simp [h4] at hd
    have hroot : (⟨a,b⟩ : GaussianInt) = (b:GaussianInt) * direction (-1) + 1 := by
      ext <;> simp [direction]
      linarith
    rw [hroot, bin_expand] at hF
    exact minus_obstruction p b hb hp3 hF
  · simp [h4] at hd
    have hroot : (⟨a,b⟩ : GaussianInt) = (b:GaussianInt) * direction 1 + 1 := by
      ext <;> simp [direction]
      linarith
    rw [hroot, bin_expand] at hF
    exact plus_obstruction p (hp.odd_of_ne_two hp2) b hb hp3 hF

end Stormer

-- Assembly
namespace Stormer

theorem odd_prime_solution (x y p : ℕ) (hp : p.Prime) (ho : Odd p)
    (h : x ^ 2 + 1 = 2 * y ^ p) : x = 1 := by
  obtain ⟨z, u, hz⟩ := extract_gaussian_power h
  obtain ⟨a, b, he, hlin, hsum, hx⟩ := normalize_extracted ho z u hz
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := ho
    omega
  have hb := binomial_rigidity p hp hp2 a b he hlin hsum
  subst b
  have ha : a = 1 := by simpa only [mul_zero, add_zero] using hlin
  subst a
  change ((1 : GaussianInt) ^ p).re - ((1 : GaussianInt) ^ p).im = (x : ℤ) ∨
    ((1 : GaussianInt) ^ p).re - ((1 : GaussianInt) ^ p).im = -(x : ℤ) at hx
  simp only [one_pow, Zsqrtd.re_one, Zsqrtd.im_one, sub_zero] at hx
  omega

end Stormer

-- Credit: @tharunekam. Størmer's odd-exponent result and Ljunggren's quartic
-- theorem are classical. The target is from @7fff-zip's reduction #179876.
private theorem priorMergedStormer : OMA.R_oeis_a323748_R1.H2 := by
  exact Stormer.classify_exponents RefactorableFC.LjunggrenProof.ljunggren
    Stormer.odd_prime_solution

/-!
# The Nagell–Ljunggren alternatives for A323748.H3

The registered statement is from @7fff-zip's upstream PR #179876. The
unscaled cubic and prime-exponent arguments reuse @laurilehtinen's proofs
in PRs #157864 and #157886, including the Tzanakis cubic descent. The
scaled fourth-power calculation follows Zhu Huilin (2008), Lemma 1, p. 465.
-/

-- Adapted from @laurilehtinen's submitted A208242 proofs, PR #157864.
/-! Cubic repunits of length divisible by three. The descent for X²+3=4Y³ follows N. Tzanakis, On the Diophantine equation x³−3xy²−y³=1 and related equations (1984). The quartic unit argument uses independence at powers of two and Dirichlet’s rank bound. -/

namespace NumberField.RingOfIntegers

open _root_.RingOfIntegers

private abbrev nagellPrincipalCriterion :=
  @isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime

end NumberField.RingOfIntegers

namespace A227864.PureCubicDescent

-- Coefficients of (u+v r+w r²)² in the basis 1,r,r² with r³=6.
def c₀ (u v w : ℤ) := u^2+12*v*w
def c₁ (u v w : ℤ) := 2*u*v+6*w^2
def c₂ (u v w : ℤ) := v^2+2*u*w

/-- The square class represented by (2−r)(1−6r+3r²) always gives Y=7. -/
theorem twisted {u v w y : ℤ}
    (scalar : -16*c₀ u v w-78*c₂ u v w+72*c₁ u v w=2*y)
    (linear : 13*c₀ u v w+16*c₁ u v w-72*c₂ u v w=1)
    (quadratic : 12*c₀ u v w-13*c₁ u v w-16*c₂ u v w=0) : y=7 := by
  let L := -u+4*v-4*w
  let M := -2*u+2*v+3*w
  let N := -2*u-3*v+12*w
  simp only [c₀,c₁,c₂] at scalar linear quadratic
  have conic : L*N+M^2=0 := by dsimp [L,M,N]; linarith only [quadratic]
  have eq : 4*N*M-3*L^2=1 := by dsimp [L,M,N]; linear_combination linear
  have div : L∣1 := by
    refine ⟨-16*N^3-24*N*M*L+9*L^3,?_⟩
    linear_combination 16*N^2*conic-(4*N*M-3*L^2+1)*eq
  have ls : L^2=1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one div) with h|h <;> rw [h] <;> decide
  have nm : N*M=1 := by linarith only [eq,ls]
  have uN : IsUnit N := isUnit_of_dvd_one ⟨M,nm.symm⟩
  have choices : (u=49 ∧ v=27 ∧ w=15) ∨ (u= -49 ∧ v= -27 ∧ w= -15) := by
    rcases Int.isUnit_iff.mp uN with h|h <;> rw [h] at nm conic <;>
      norm_num at nm <;> have hm : M=N := by omega
    all_goals
      rw [hm,h] at conic
      norm_num at conic
      dsimp [L,M,N] at h hm conic
      omega
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at scalar <;> omega

def quartic (n m : ℤ) := n^4-6*n^2*m^2-4*n*m^3-3*m^4

private theorem positive_square {P Q d : ℤ} (pos : 0<P)
    (cop : IsCoprime P Q) (eq : P*Q=d^2) : ∃ a : ℤ, P=a^2 := by
  obtain ⟨a,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' cop eq
  rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] at hu
  · exact ⟨a,by simpa using hu.symm⟩
  · simp only [mul_neg,mul_one] at hu
    nlinarith only [pos,hu,sq_nonneg a]

private theorem untwisted_pos {u v w y : ℤ} (pos : 0<u-2*w)
    (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) :
    ∃ n m : ℤ, quartic n m=1 ∧ y=1+(m^2+2*m*n)^2+2*(m^2+4*m*n+n^2)*(m*n) := by
  simp only [c₀,c₁,c₂] at scalar linear quadratic
  let P:=u-2*w
  let Q:=u-6*w
  let d:=2*v-u
  have cop : IsCoprime P Q := ⟨u-3*v,2*w-v,by dsimp [P,Q]; linear_combination linear⟩
  have prod : P*Q=d^2 := by dsimp [P,Q,d]; linear_combination 2*quadratic
  have nzQ : Q≠0 := by
    intro zero
    dsimp [Q] at zero
    have id : 1=(u-3*v)*(u-2*w)+(2*w-v)*(u-6*w) := by linear_combination -linear
    rw [zero,show u=6*w by omega] at id
    ring_nf at id
    omega
  have qp : 0<Q := by
    by_contra! h
    have := mul_neg_of_pos_of_neg pos (show Q<0 by omega)
    nlinarith only [this,prod,sq_nonneg d]
  obtain ⟨a,ha⟩:=positive_square pos cop prod
  obtain ⟨c,hc⟩:=positive_square qp cop.symm (by simpa only [mul_comm Q P] using prod)
  have squares : (a*c)^2=d^2 := by rw [mul_pow,←ha,←hc,prod]
  obtain ⟨b,hb,hd⟩ : ∃ b : ℤ, Q=b^2 ∧ a*b=d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with h|h
    · exact ⟨c,hc,h⟩
    · exact ⟨-c,by simpa using hc,by rw [mul_neg,h,neg_neg]⟩
  have pp : a%2=b%2 := by
    change u-2*w=a^2 at ha
    change u-6*w=b^2 at hb
    have eq:=(congrArg (fun i : ℤ => (i:ZMod 2)) (show a^2-b^2=4*w by linarith))
    have rel : (a:ZMod 2)=(b:ZMod 2) := (by decide : ∀ i j : ZMod 2, i^2-j^2=0 → i=j)
      _ _ (by push_cast at eq; simpa [show (4:ZMod 2)=0 by decide] using eq)
    exact (ZMod.intCast_eq_intCast_iff ..).mp rel
  let m:=(a+b)/2
  let n:=(a-b)/2
  have af : a=m+n := by dsimp [m,n]; omega
  have bf : b=m-n := by dsimp [m,n]; omega
  change u-2*w=a^2 at ha
  change u-6*w=b^2 at hb
  change a*b=2*v-u at hd
  rw [af] at ha hd
  rw [bf] at hb hd
  have W : w=m*n := by linarith [ha,hb]
  have U : u=m^2+4*m*n+n^2 := by linarith [ha,W]
  have V : v=m^2+2*m*n := by linarith [hd,U]
  rw [U,V,W] at scalar linear quadratic
  refine ⟨n,m,?_,?_⟩
  · dsimp [quartic]; linear_combination linear
  · linear_combination -scalar+linear+2*quadratic

theorem untwisted {u v w y : ℤ} (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) :
    ∃ n m : ℤ, quartic n m=1 ∧ y=1+(m^2+2*m*n)^2+2*(m^2+4*m*n+n^2)*(m*n) := by
  rcases lt_trichotomy 0 (u-2*w) with pos|zero|neg
  · exact untwisted_pos pos scalar linear quadratic
  · unfold c₀ c₁ at linear
    rw [show u=2*w by omega] at linear
    ring_nf at linear
    omega
  · apply untwisted_pos (u:=-u) (v:=-v) (w:=-w) (by omega)
    · simp only [c₀,c₂] at scalar ⊢; linear_combination scalar
    · simp only [c₀,c₁] at linear ⊢; linear_combination linear
    · simp only [c₁,c₂] at quadratic ⊢; linear_combination quadratic

end A227864.PureCubicDescent

namespace A227864.QuarticField

open Polynomial
open scoped Polynomial

noncomputable section

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def poly (R : Type*) [CommRing R] : R[X] := X^4-6*X^2-4*X-3

theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_four (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=4 := by
  unfold poly
  compute_degree!

private theorem irreducible_five : Irreducible (poly (ZMod 5)) := by
  have h1 : poly (ZMod 5) ≠ 1 := by
    intro h
    have := degree_four (ZMod 5)
    simp [h] at this
  apply ((monic _).irreducible_iff_lt_natDegree_lt h1).mpr
  intro g hg degrees divisor
  rw [Finset.mem_Ioc,degree_four] at degrees
  rcases (show g.natDegree=1 ∨ g.natDegree=2 by omega) with d|d
  · let a := g.coeff 0
    have root : g.IsRoot (-a) := by
      rw [hg.eq_X_add_C d]
      simp [Polynomial.IsRoot,a]
    have h := root.dvd divisor
    have nonzero : ∀ t : ZMod 5, t^4-6*t^2-4*t-3 ≠ 0 := by decide
    exact nonzero (-a) (by simpa [IsRoot,poly] using h)
  · let a := g.coeff 1
    let b := g.coeff 0
    have lead : g.coeff 2=1 := d ▸ hg.coeff_natDegree
    have form : g=X^2+C a*X+C b := by
      have h:=g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
      simpa [Finset.sum_range_succ,lead,a,b,add_comm,add_left_comm,add_assoc] using h
    let A := -a^3+2*a*b+6*a-4
    let B := b^2-a^2*b+6*b-3
    have remEq : C A*X+C B=poly (ZMod 5)-g*(X^2-C a*X+(C a^2-C b-6)) := by
      rw [form]
      simp [poly,A,B,map_ofNat]
      ring
    have remDvd : g ∣ C A*X+C B := remEq ▸ dvd_sub divisor (dvd_mul_right ..)
    have remZero : C A*X+C B=0 := by
      by_contra h
      have small : (C A*X+C B).natDegree≤1 := by compute_degree
      have := natDegree_le_of_dvd remDvd h
      omega
    have B0 : B=0 := by simpa using congrArg (eval (0:ZMod 5)) remZero
    have A0 : A=0 := by simpa [B0] using congrArg (eval (1:ZMod 5)) remZero
    exact (by decide : ∀ a b : ZMod 5,
      -a^3+2*a*b+6*a-4=0 → b^2-a^2*b+6*b-3≠0) a b A0 B0

theorem irreducible_int : Irreducible (poly ℤ) := by
  apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 5)) _ (monic ℤ)
  simpa [poly] using irreducible_five

theorem irreducible_rat : Irreducible (poly ℚ) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp irreducible_int
  simpa [poly] using h

end

end A227864.QuarticField

namespace A227864.QuarticField

open NumberField Polynomial Module
open scoped Polynomial

noncomputable section

instance : Fact (Irreducible (poly ℚ)) := ⟨irreducible_rat⟩

abbrev K := AdjoinRoot (poly ℚ)

def t : K := AdjoinRoot.root (poly ℚ)

theorem relation : t^4-6*t^2-4*t-3=0 := by
  have h := AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval t ((X:ℚ[X])^4-6*X^2-4*X-3)=0 at h
  simpa only [map_sub,map_mul,map_pow,map_ofNat,aeval_X] using h

def basis : Basis (Fin 4) ℚ K :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree_four ℚ))

theorem basis_pow (i : Fin 4) : basis i=t^(i:ℕ) := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def reciprocal : K := t^3-6*t-4

theorem trace_square : Algebra.trace ℚ K (reciprocal^2)= -20 := by
  have c0 : reciprocal^2*basis 0=(-2:ℚ) • basis 0+(24:ℚ) • basis 1+
      (3:ℚ) • basis 2-(4:ℚ) • basis 3 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t^2-6)*relation
  have c1 : reciprocal^2*basis 1=(-12:ℚ) • basis 0-(18:ℚ) • basis 1+(3:ℚ) • basis 3 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t^3-6*t-4)*relation
  have c2 : reciprocal^2*basis 2=(9:ℚ) • basis 0 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t*(t^3-6*t-4)+3)*relation
  have c3 : reciprocal^2*basis 3=(9:ℚ) • basis 1 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination t*(t*(t^3-6*t-4)+3)*relation
  rw [Algebra.trace_eq_matrix_trace basis,Matrix.trace,Fin.sum_univ_four]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,c0,c1,c2,c3]
  norm_num [Module.Basis.repr_self,Finsupp.single_apply,
    show (2:Fin 4)≠0 by decide,show (3:Fin 4)≠0 by decide,
    show (3:Fin 4)≠1 by decide,show (0:Fin 4)≠2 by decide,show (1:Fin 4)≠3 by decide]

theorem unit_rank_le_two : NumberField.Units.rank K≤2 := by
  classical
  have nonreal : InfinitePlace.nrComplexPlaces K≠0 := by
    intro zero
    let := NumberField.nrComplexPlaces_eq_zero_iff.mp zero
    have tr := trace_eq_sum_embeddings (K:=ℚ) (L:=K) ℂ (x:=reciprocal^2)
    have pos : 0≤∑ σ : K →ₐ[ℚ] ℂ, (σ (reciprocal^2)).re := by
      apply Finset.sum_nonneg
      intro σ _
      have real := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
      have imag : (σ reciprocal).im=0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun real reciprocal)
      simpa [map_pow,pow_two,Complex.mul_re,imag] using sq_nonneg (σ reciprocal).re
    have eq := congrArg Complex.re tr
    rw [trace_square] at eq
    simp at eq
    simp only [map_pow] at pos
    linarith
  have dim : Module.finrank ℚ K=4 := by simpa using Module.finrank_eq_card_basis basis
  have places:=InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end

end A227864.QuarticField

namespace A227864.QuarticField

open Polynomial NumberField Module
open scoped Polynomial NumberField

noncomputable section

abbrev Order := AdjoinRoot (poly ℤ)
def delta : Order := AdjoinRoot.root (poly ℤ)

def toField : Order →+* K := AdjoinRoot.map (algebraMap ℤ ℚ) (poly ℤ) (poly ℚ)
  (by simp [poly])

theorem toField_injective : Function.Injective toField := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    unfold toField AdjoinRoot.map at h
    rw [AdjoinRoot.lift_mk,←Polynomial.eval₂_map,←AdjoinRoot.algebraMap_eq,
      ←aeval_def,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at h
    apply AdjoinRoot.mk_eq_zero.mpr
    apply (monic ℤ).isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ)
    simpa [poly] using h

instance : IsDomain Order := toField_injective.isDomain toField

def toIntegers : Order →+* 𝓞 K := RingHom.codRestrict toField (integralClosure ℤ K) fun x => by
  let : Module.Finite ℤ Order := (monic ℤ).finite_adjoinRoot
  exact (Algebra.IsIntegral.isIntegral (R:=ℤ) x).map toField.toIntAlgHom

theorem toIntegers_injective : Function.Injective toIntegers :=
  fun _ _ h => toField_injective (congrArg Subtype.val h)

theorem order_relation : delta^4-6*delta^2-4*delta-3=0 := by
  apply toField_injective
  simpa [toField,delta,t,map_ofNat] using relation

def intBasis : Basis (Fin 4) ℤ Order :=
  (AdjoinRoot.powerBasis' (monic ℤ)).basis.reindex (finCongr (degree_four ℤ))

theorem intBasis_pow (i : Fin 4) : intBasis i=delta^(i:ℕ) := by
  rw [intBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

theorem square_ne_neg_one (x : Order) : x^2≠ -1 := by
  let f : Order →+* ZMod 3 := AdjoinRoot.lift (Int.castRingHom _) 0 (by
    simp [poly,show (3:ZMod 3)=0 by decide])
  intro eq
  have h:=congrArg f eq
  exact (by decide : ∀ a : ZMod 3, a^2≠ -1) (f x) (by simpa using h)

end

end A227864.QuarticField

namespace A227864.TwoAdic

variable {R : Type*} [CommRing R]

/-- Modulo `2D`, the first term after an odd integer scalar is `D*r`. -/
def Near (D : ℤ) (x r : R) : Prop :=
  ∃ c : ℤ, Odd c ∧ ∃ w : R, x=(c:R)+(D:R)*(r+2*w)

theorem Near.mul {D : ℤ} {x y r s : R} (even : 2∣D)
    (hx : Near D x r) (hy : Near D y s) : Near D (x*y) (r+s) := by
  obtain ⟨a,ao,z,hx⟩:=hx
  obtain ⟨b,bo,w,hy⟩:=hy
  obtain ⟨k,hk⟩:=even
  obtain ⟨i,hi⟩:=ao
  obtain ⟨j,hj⟩:=bo
  refine ⟨a*b,(show Odd a from ⟨i,hi⟩).mul ⟨j,hj⟩,
    i*s+j*r+a*w+b*z+k*(r+2*z)*(s+2*w),?_⟩
  rw [hx,hy,hi,hj,hk]
  push_cast
  ring

theorem Near.double {D : ℤ} {x r : R} (four : 4∣D) (hx : Near D x r) :
    Near (2*D) (x^2) r := by
  obtain ⟨a,ao,z,hx⟩:=hx
  obtain ⟨k,hk⟩:=four
  obtain ⟨i,hi⟩:=ao
  refine ⟨a^2,(show Odd a from ⟨i,hi⟩).pow,
    i*r+a*z+k*(r+2*z)^2,?_⟩
  rw [hx,hi,hk]
  push_cast
  ring

theorem Near.raise {x r : R} (hx : Near 4 x r) (j : ℕ) :
    Near (4*2^j) (x^(2^j)) r := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h:=ih.double (dvd_mul_right ..)
    rw [pow_succ (2:ℤ),pow_succ (2:ℕ),pow_mul]
    simpa only [show 2*(4*(2:ℤ)^j)=4*(2^j*2) by ring] using h

theorem Near.pow {D : ℤ} {x r : R} (even : 2∣D) (hx : Near D x r) (n : ℕ) :
    Near D (x^n) (n • r) := by
  induction n with
  | zero => exact ⟨1,odd_one,0,by simp⟩
  | succ n ih => simpa only [pow_succ,succ_nsmul] using ih.mul even hx

theorem Near.neg_direction {D : ℤ} {x r : R} (h : Near D x r) : Near D x (-r) := by
  obtain ⟨a,ao,z,h⟩:=h
  exact ⟨a,ao,z+r,by rw [h]; ring⟩

theorem Near.zpow {D : ℤ} {u : Rˣ} {r : R} (even : 2∣D)
    (hu : Near D (u:R) r) (hi : Near D (↑u⁻¹:R) r) (a : ℤ) :
    Near D (↑(u^a):R) (a • r) := by
  cases a with
  | ofNat n => simpa using hu.pow even n
  | negSucc n =>
    rw [zpow_negSucc,←inv_pow]
    simpa [Int.negSucc_eq,add_mul,neg_add,add_comm] using (hi.pow even (n+1)).neg_direction

end A227864.TwoAdic

namespace A227864.QuarticField

open TwoAdic PureCubicDescent

noncomputable section

def U : Orderˣ := Units.mkOfMulEqOne
  (2701+2368*delta+4320*delta^2-1972*delta^3)
  (229+384*delta+592*delta^2+212*delta^3) (by
    linear_combination (-418064*delta^2-251584*delta-206176)*order_relation)

def V : Orderˣ := Units.mkOfMulEqOne
  (438277+392560*delta+711316*delta^2-303200*delta^3)
  (1275325+2622032*delta+38252*delta^2-407584*delta^3) (by
    linear_combination (123579468800*delta^2-301519026944*delta-186315205008)*order_relation)

theorem near_U : Near 4 (U:Order) (delta^3) ∧ Near 4 (↑U⁻¹:Order) (delta^3) := by
  constructor
  · refine ⟨2701,by decide,-247*delta^3+540*delta^2+296*delta,?_⟩
    change 2701+2368*delta+4320*delta^2-1972*delta^3=_
    push_cast
    ring
  · refine ⟨229,by decide,26*delta^3+74*delta^2+48*delta,?_⟩
    change 229+384*delta+592*delta^2+212*delta^3=_
    push_cast
    ring

theorem near_V : Near 4 (V:Order) (delta^2) ∧ Near 4 (↑V⁻¹:Order) (delta^2) := by
  constructor
  · refine ⟨438277,by decide,-37900*delta^3+88914*delta^2+49070*delta,?_⟩
    change 438277+392560*delta+711316*delta^2-303200*delta^3=_
    push_cast
    ring
  · refine ⟨1275325,by decide,-50948*delta^3+4781*delta^2+327754*delta,?_⟩
    change 1275325+2622032*delta+38252*delta^2-407584*delta^3=_
    push_cast
    ring

def W (n m : ℤ) (eq : quartic n m=1) : Orderˣ := Units.mkOfMulEqOne
  ((n:Order)-(m:Order)*delta)
  ((n:Order)^3+n^2*m*delta+n*m^2*delta^2+m^3*delta^3-6*m^2*(n+m*delta)-4*m^3) (by
    have h:=congrArg (fun s : ℤ => (s:Order)) eq
    simp only [quartic,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at h
    linear_combination h-(m:Order)^4*order_relation)

theorem near_W {n m D h : ℤ} (eq : quartic n m=1) (no : Odd n) (ho : Odd h)
    (even : 2∣D) (mh : m=D*h) :
    Near D (W n m eq:Order) delta ∧ Near D (↑(W n m eq)⁻¹:Order) delta := by
  obtain ⟨d,hd⟩:=even
  constructor
  · obtain ⟨j,hj⟩:=ho
    refine ⟨n,no,(-j-1:ℤ)*delta,?_⟩
    change (n:Order)-(m:Order)*delta=_
    rw [mh,hj]
    push_cast
    ring
  · obtain ⟨l,hl⟩:=(no.pow (n:=2)).mul ho
    refine ⟨n^3,no.pow,(l:Order)*delta+(d:Order)*
      (n*h^2*delta^2+D*h^3*delta^3-6*h^2*n-6*D*h^3*delta-4*D*h^3),?_⟩
    change (n:Order)^3+n^2*m*delta+n*m^2*delta^2+m^3*delta^3-6*m^2*(n+m*delta)-4*m^3=_
    have hc:=congrArg (fun s : ℤ => (s:Order)) hl
    rw [mh,hd]
    push_cast at hc ⊢
    linear_combination 2*(d:Order)*delta*hc

end

end A227864.QuarticField

namespace A227864.QuarticField

open TwoAdic NumberField Module
open scoped NumberField

noncomputable section

private theorem scalar_parity {D a b c z : ℤ} (nz : D≠0)
    (h : Near D (z:Order) (a • delta^3+b • delta^2+c • delta)) :
    2∣a ∧ 2∣b ∧ 2∣c := by
  obtain ⟨k,_,w,h⟩:=h
  have eq : z • intBasis 0=k • intBasis 0+D •
      (a • intBasis 3+b • intBasis 2+c • intBasis 1+(2:ℤ) • w) := by
    simpa [intBasis_pow,zsmul_eq_mul,mul_add] using h
  have atCoord (i : Fin 4) := congrArg (fun y : Order => intBasis.repr y i) eq
  have e1:=atCoord 1
  have e2:=atCoord 2
  have e3:=atCoord 3
  simp only [map_add,map_zsmul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply] at e1 e2 e3
  norm_num [Fin.ext_iff,nz] at e1 e2 e3
  omega

def Direction (D : ℤ) (u : Orderˣ) (r : Order) : Prop :=
  Near D (u:Order) r ∧ Near D (↑u⁻¹:Order) r

private def signed (u v w : Orderˣ) (a b c : ℤ) : Prop :=
  (↑(u^a*v^b*w^c):Order)=1 ∨ (↑(u^a*v^b*w^c):Order)= -1

private theorem relation_zero {D : ℤ} {u v w : Orderˣ} (nz : D≠0) (even : 2∣D)
    (hu : Direction D u (delta^3)) (hv : Direction D v (delta^2)) (hw : Direction D w delta)
    (a b c : ℤ) (rel : signed u v w a b c) : a=0 ∧ b=0 ∧ c=0 := by
  generalize hs : a.natAbs+b.natAbs+c.natAbs=s
  induction s using Nat.strong_induction_on generalizing a b c
  · rename_i s ih
    by_cases zero : a=0 ∧ b=0 ∧ c=0
    · exact zero
    have near := ((hu.1.zpow even hu.2 a).mul even (hv.1.zpow even hv.2 b)).mul even
      (hw.1.zpow even hw.2 c)
    change Near D (↑(u^a*v^b*w^c):Order) _ at near
    obtain ⟨ea,eb,ec⟩ : 2∣a ∧ 2∣b ∧ 2∣c := by
      rcases rel with r|r <;> rw [r] at near
      · exact scalar_parity (z:=1) nz (by simpa using near)
      · exact scalar_parity (z:= -1) nz (by simpa using near)
    obtain ⟨i,ai⟩:=ea
    obtain ⟨j,bj⟩:=eb
    obtain ⟨k,ck⟩:=ec
    have decomp : u^a*v^b*w^c=(u^i*v^j*w^k)^2 := by
      rw [ai,bj,ck,two_mul,two_mul,two_mul,zpow_add,zpow_add,zpow_add,pow_two]
      ac_rfl
    have small : i.natAbs+j.natAbs+k.natAbs<s := by
      rw [←hs,ai,bj,ck,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
      have nonzero : i.natAbs+j.natAbs+k.natAbs≠0 := by
        intro h
        have hi : i=0 := Int.natAbs_eq_zero.mp (by omega)
        have hj : j=0 := Int.natAbs_eq_zero.mp (by omega)
        have hk : k=0 := Int.natAbs_eq_zero.mp (by omega)
        exact zero ⟨by omega,by omega,by omega⟩
      norm_num
      omega
    have sub : signed u v w i j k := by
      unfold signed at rel ⊢
      rw [decomp,Units.val_pow_eq_pow_val] at rel
      have h2:=rel.resolve_right (square_ne_neg_one _)
      exact sq_eq_one_iff.mp h2
    obtain ⟨h1,h2,h3⟩:=ih _ small i j k sub rfl
    omega

theorem no_three_directions {D : ℤ} {u v w : Orderˣ} (nz : D≠0) (even : 2∣D)
    (hu : Direction D u (delta^3)) (hv : Direction D v (delta^2)) (hw : Direction D w delta) :
    False := by
  let f : Orderˣ →* (𝓞 K)ˣ := Units.map toIntegers.toMonoidHom
  have inj : Function.Injective f := Units.map_injective toIntegers_injective
  let B : Fin 3 → Additive ((𝓞 K)ˣ) := ![Additive.ofMul (f u),Additive.ofMul (f v),Additive.ofMul (f w)]
  have ind : LinearIndependent ℤ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq i
    have rel : f (u^(g 0)*v^(g 1)*w^(g 2))=1 := by
      simpa [Fin.sum_univ_three,B,map_mul,map_zpow] using congrArg Additive.toMul eq
    have triv := inj (rel.trans (map_one f).symm)
    have z:=relation_zero nz even hu hv hw (g 0) (g 1) (g 2) (Or.inl (by rw [triv]; rfl))
    fin_cases i <;> tauto
  have bound:=ind.fintype_card_le_finrank
  rw [Fintype.card_fin,NumberField.Units.finrank_eq] at bound
  have := unit_rank_le_two
  omega

end

end A227864.QuarticField

namespace A227864.QuarticField

open PureCubicDescent TwoAdic

private theorem parity {n m : ℤ} (eq : quartic n m=1) : Odd n ∧ 4∣m := by
  have finite : ∀ a b : ZMod 16, a^4-6*a^2*b^2-4*a*b^3-3*b^4=1 →
      (a.val:ℤ)%2=1 ∧ (b.val:ℤ)%4=0 := by decide
  have h:=congrArg (fun z : ℤ => (z:ZMod 16)) eq
  simp only [quartic,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at h
  have mods:=finite _ _ h
  rw [ZMod.val_intCast,ZMod.val_intCast] at mods
  exact ⟨⟨n/2,by omega⟩,⟨m/4,by omega⟩⟩

private theorem two_part {a : ℤ} (nz : a≠0) : ∃ j : ℕ, ∃ v : ℤ, Odd v ∧ a=2^j*v := by
  obtain ⟨j,b,⟨i,hi⟩,h⟩:=Nat.exists_eq_two_pow_mul_odd (show a.natAbs≠0 by simpa using nz)
  have hh : (a.natAbs:ℤ)=2^j*(b:ℤ) := by exact_mod_cast h
  have bo : Odd (b:ℤ) := ⟨i,by exact_mod_cast hi⟩
  rw [Int.natCast_natAbs] at hh
  rcases le_or_gt 0 a with pos|neg
  · exact ⟨j,b,bo,by simpa [abs_of_nonneg pos] using hh⟩
  · exact ⟨j,-(b:ℤ),bo.neg,by simpa [abs_of_neg neg] using congrArg Neg.neg hh⟩

private theorem raise_dir {u : Orderˣ} {r : Order} (h : Direction 4 u r) (j : ℕ) :
    Direction (4*2^j) (u^(2^j)) r :=
  ⟨h.1.raise j,by rw [←inv_pow]; exact h.2.raise j⟩

theorem quartic_trivial {n m : ℤ} (eq : quartic n m=1) : m=0 := by
  by_contra nz
  obtain ⟨no,⟨a,ma⟩⟩:=parity eq
  obtain ⟨j,h,ho,ah⟩:=two_part (a:=a) (by intro h; rw [h,mul_zero] at ma; exact nz ma)
  have even : (2:ℤ)∣4*2^j := dvd_mul_of_dvd_left (by decide) _
  have mh : m=(4*2^j)*h := by rw [ma,ah]; ring
  exact no_three_directions (by positivity) even (raise_dir near_U j) (raise_dir near_V j)
    (near_W eq no ho even mh)

theorem untwisted_one {u v w y : ℤ} (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) : y=1 := by
  obtain ⟨n,m,eq,hy⟩:=untwisted scalar linear quadratic
  simpa [quartic_trivial eq] using hy

end A227864.QuarticField

namespace A227864.CubicField

open Polynomial Module
open scoped Polynomial

noncomputable section

def poly (R : Type*) [CommRing R] : R[X] := X^3-6

theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_three (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=3 := by
  unfold poly
  compute_degree!

instance : Fact (Irreducible (poly ℚ)) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have finite : Irreducible (poly (ZMod 13)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [degree_three]; decide
    · intro t
      have := (by decide : ∀ t : ZMod 13, t^3-6≠0) t
      simpa [IsRoot,poly] using this
  have ints : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 13)) _ (monic ℤ)
    simpa [poly] using finite
  exact ⟨by simpa [poly] using
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp ints⟩

abbrev K := AdjoinRoot (poly ℚ)
def r : K := AdjoinRoot.root (poly ℚ)

theorem cube : r^3=6 := by
  have h:=AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval r ((X:ℚ[X])^3-6)=0 at h
  simpa only [map_sub,map_pow,map_ofNat,aeval_X,sub_eq_zero] using h

theorem integral_r : IsIntegral ℤ r := ⟨poly ℤ,monic ℤ,by simpa [poly,map_ofNat] using sub_eq_zero.mpr cube⟩

def basis : Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree_three ℚ))

theorem basis_pow (i : Fin 3) : basis i=r^(i:ℕ) := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def elt (a b c : ℚ) : K := (a:K)+(b:K)*r+(c:K)*r^2

theorem elt_basis (a b c : ℚ) : elt a b c=a • basis 0+b • basis 1+c • basis 2 := by
  simp [elt,basis_pow,Algebra.smul_def]

theorem coord (a b c : ℚ) (i : Fin 3) : basis.repr (elt a b c) i=![a,b,c] i := by
  rw [elt_basis]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply]
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem repr_elt (x : K) : x=elt (basis.repr x 0) (basis.repr x 1) (basis.repr x 2) := by
  apply basis.repr.injective
  ext i
  rw [coord]
  fin_cases i <;> rfl

theorem mul_r (a b c : ℚ) : elt a b c*r=elt (6*c) a b := by
  unfold elt
  push_cast
  linear_combination (c:K)*cube

theorem mul_sq (a b c : ℚ) : elt a b c*r^2=elt (6*b) (6*c) a := by
  rw [pow_two,←mul_assoc,mul_r,mul_r]

theorem matrix (a b c : ℚ) : Algebra.leftMulMatrix basis (elt a b c)=
    !![a,6*c,6*b;b,a,6*c;c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_pow]
  fin_cases j <;> norm_num [mul_r,mul_sq,coord] <;> fin_cases i <;> rfl

theorem trace_elt (a b c : ℚ) : Algebra.trace ℚ K (elt a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace basis,matrix,Matrix.trace,Fin.sum_univ_three]
  simp [Matrix.diag_apply]
  ring

theorem norm_elt (a b c : ℚ) : Algebra.norm ℚ (elt a b c)=a^3+6*b^3+36*c^3-18*a*b*c := by
  rw [Algebra.norm_eq_matrix_det basis,matrix,Matrix.det_fin_three]
  simp
  ring

end

end A227864.CubicField

namespace A227864.CubicField

noncomputable section

def det (a b c : ℤ) : ℤ := a^3+6*b^3+36*c^3-18*a*b*c

private theorem ramified {p s a b c k : ℤ} (prime : Prime p) (cop : ¬p∣s)
    (eq : a^3+p*s*b^3+p^2*s^2*c^3-3*p*s*a*b*c=p^3*k) : p∣a ∧ p∣b ∧ p∣c := by
  have da : p∣a^3 := ⟨p^2*k-s*b^3-p*s^2*c^3+3*s*a*b*c,by linear_combination eq⟩
  obtain ⟨A,ha⟩:=prime.dvd_of_dvd_pow da
  have e1 : p^2*A^3+s*b^3+p*s^2*c^3-3*p*s*A*b*c=p^2*k := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [ha] at eq
    linear_combination eq
  have db : p∣s*b^3 := ⟨p*k-p*A^3-s^2*c^3+3*s*A*b*c,by linear_combination e1⟩
  obtain ⟨B,hb⟩:=prime.dvd_of_dvd_pow ((prime.dvd_mul.mp db).resolve_left cop)
  have e2 : p*A^3+p^2*s*B^3+s^2*c^3-3*p*s*A*B*c=p*k := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [hb] at e1
    linear_combination e1
  have dc : p∣s^2*c^3 := ⟨k-A^3-p*s*B^3+3*s*A*B*c,by linear_combination e2⟩
  exact ⟨⟨A,ha⟩,⟨B,hb⟩,prime.dvd_of_dvd_pow ((prime.dvd_mul.mp dc).resolve_left
    (fun h => cop (prime.dvd_of_dvd_pow h)))⟩

theorem ramified_divides {p a b c : ℤ} (pr : p=2 ∨ p=3) (div : p^3∣det a b c) :
    p∣a ∧ p∣b ∧ p∣c := by
  obtain ⟨k,eq⟩:=div
  unfold det at eq
  rcases pr with rfl|rfl
  · exact ramified (s:=3) (k:=k) (by norm_num) (by decide) (by linear_combination eq)
  · exact ramified (s:=2) (k:=k) (by norm_num) (by decide) (by linear_combination eq)

def Represents (d : ℤ) (x : K) := ∃ a b c : ℤ, (d:K)*x=elt a b c

private theorem trace_integer {x : K} (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, (a:ℚ)=Algebra.trace ℚ K x :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L:=ℚ) hx)

theorem norm_integer {x : K} (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, (a:ℚ)=Algebra.norm ℚ x :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ hx)

theorem scale (d a b c : ℚ) : (d:K)*elt a b c=elt (d*a) (d*b) (d*c) := by
  simp [elt]
  ring

private theorem initial {x : K} (hx : IsIntegral ℤ x) : Represents 18 x := by
  obtain ⟨a,ha⟩:=trace_integer hx
  obtain ⟨c,hc⟩:=trace_integer (hx.mul integral_r)
  obtain ⟨b,hb⟩:=trace_integer (hx.mul (integral_r.pow 2))
  rw [repr_elt x,trace_elt] at ha
  rw [repr_elt x,mul_r,trace_elt] at hc
  rw [repr_elt x,mul_sq,trace_elt] at hb
  refine ⟨6*a,b,c,?_⟩
  change ((18:ℚ):K)*x=elt _ _ _
  rw [repr_elt x,scale]
  congr 1 <;> push_cast <;> linarith

private theorem descend {p d : ℤ} {x : K} (pr : p=2 ∨ p=3) (hx : IsIntegral ℤ x)
    (h : Represents (p*d) x) : Represents d x := by
  obtain ⟨a,b,c,h⟩:=h
  obtain ⟨k,hk⟩:=norm_integer hx
  have scalar (z : ℤ) : Algebra.norm ℚ (z:K)=(z:ℚ)^3 := by
    simpa [elt] using norm_elt (z:ℚ) 0 0
  have q:=congrArg (Algebra.norm ℚ) h
  rw [map_mul,scalar,←hk,norm_elt] at q
  have dz : (p*d)^3*k=det a b c := by unfold det; exact_mod_cast q
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩,⟨C,hc⟩⟩:=ramified_divides pr (a:=a) (b:=b) (c:=c)
    ⟨d^3*k,by linear_combination -dz⟩
  refine ⟨A,B,C,?_⟩
  have nz : (p:K)≠0 := by rcases pr with rfl|rfl <;> norm_num
  apply mul_left_cancel₀ nz
  calc (p:K)*((d:K)*x)=(↑(p*d:ℤ):K)*x := by push_cast; ring
       _=elt a b c := h
       _=(p:K)*elt A B C := by rw [ha,hb,hc]; simp [elt]; ring

theorem integral_coordinates {x : K} (hx : IsIntegral ℤ x) : ∃ a b c : ℤ, x=elt a b c := by
  have h9:=descend (p:=2) (d:=9) (Or.inl rfl) hx (initial hx)
  have h3:=descend (p:=3) (d:=3) (Or.inr rfl) hx h9
  simpa [Represents] using descend (p:=3) (d:=1) (Or.inr rfl) hx h3

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField Module
open scoped NumberField

noncomputable section

abbrev O := 𝓞 K
def root : O := ⟨r,integral_r⟩

theorem root_cube : root^3=6 := by
  apply Subtype.ext
  exact cube

def E (a b c : ℤ) : O := (a:O)+(b:O)*root+(c:O)*root^2

theorem coe_E (a b c : ℤ) : (↑(E a b c):K)=elt a b c := by
  change (a:K)+(b:K)*r+(c:K)*r^2=elt a b c
  simp [elt]

theorem exists_E (x : O) : ∃ a b c : ℤ, x=E a b c := by
  obtain ⟨a,b,c,h⟩:=integral_coordinates x.2
  exact ⟨a,b,c,Subtype.ext (h.trans (coe_E ..).symm)⟩

theorem E_inj {a b c d e f : ℤ} (h : E a b c=E d e f) : a=d ∧ b=e ∧ c=f := by
  have eq:=congrArg (fun x : O => (x:K)) h
  simp only [coe_E] at eq
  have component (i : Fin 3) := congrArg (fun x : K => basis.repr x i) eq
  have e0:=component 0
  have e1:=component 1
  have e2:=component 2
  simpa [coord] using And.intro e0 (And.intro e1 e2)

theorem E_mul (a b c d e f : ℤ) : E a b c*E d e f=
    E (a*d+6*(b*f+c*e)) (a*e+b*d+6*c*f) (a*f+b*e+c*d) := by
  unfold E
  push_cast
  linear_combination ((b:O)*f+c*e+c*f*root)*root_cube

theorem E_norm (a b c : ℤ) : Algebra.norm ℤ (E a b c)=det a b c := by
  apply Rat.intCast_inj.mp
  rw [Algebra.coe_norm_int,coe_E,norm_elt]
  simp [det]

theorem E_square (a b c : ℤ) : (E a b c)^2=E (a^2+12*b*c) (2*a*b+6*c^2) (b^2+2*a*c) := by
  rw [pow_two,E_mul]
  congr 1 <;> ring

theorem E_neg (a b c : ℤ) : -E a b c=E (-a) (-b) (-c) := by
  simp [E]
  ring

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField Module InfinitePlace
open scoped NumberField Real

noncomputable section

theorem dimension : finrank ℚ K=3 := by simpa using finrank_eq_card_basis basis

private theorem discr_basis : Algebra.discr ℚ basis= -972 := by
  have t0 : Algebra.trace ℚ K 1=3 := by simpa [elt] using trace_elt 1 0 0
  have t1 : Algebra.trace ℚ K r=0 := by simpa [elt] using trace_elt 0 1 0
  have t2 : Algebra.trace ℚ K (r^2)=0 := by simpa [elt] using trace_elt 0 0 1
  have t3 : Algebra.trace ℚ K (r^3)=18 := by
    rw [cube]
    have h:=trace_elt 6 0 0
    norm_num [elt] at h
    exact h
  have t4 : Algebra.trace ℚ K (r^4)=0 := by
    rw [show r^4=6*r by rw [←cube]; ring]
    simpa [elt] using trace_elt 0 6 0
  have mat : Algebra.traceMatrix ℚ basis=!![3,0,0;0,0,18;0,18,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_pow,basis_pow,←pow_add]
    fin_cases i <;> fin_cases j <;> norm_num [t0,t1,t2,t3,t4]
  rw [Algebra.discr_def,mat,Matrix.det_fin_three]
  change (3 : ℚ)*0*0 - 3*18*18 - 0*0*0 + 0*18*0 + 0*0*18 - 0*0*0 = -972
  norm_num

theorem discriminant : NumberField.discr K= -972 := by
  apply Rat.intCast_inj.mp
  rw [NumberField.coe_discr]
  norm_num only [Int.cast_neg,Int.cast_ofNat]
  refine (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K (b:=integralBasis K) (b':=basis) ?_ ?_).trans discr_basis
  · intro i j
    rw [Module.Basis.toMatrix_apply]
    let z : O := ⟨basis j,by rw [basis_pow]; exact integral_r.pow _⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap O K z) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Module.Basis.toMatrix_apply,NumberField.integralBasis_apply]
    obtain ⟨a,b,c,h⟩:=exists_E (RingOfIntegers.basis K j)
    rw [h]
    change IsIntegral ℤ (basis.repr (↑(E a b c):K) i)
    rw [coe_E,coord]
    fin_cases i <;> exact isIntegral_algebraMap

theorem complex_places : nrComplexPlaces K=1 := by
  have h:=card_add_two_mul_card_eq_rank K
  rw [dimension] at h
  have sign:=NumberField.sign_discr K
  rw [discriminant] at sign
  by_contra ne
  have zero : nrComplexPlaces K=0 := by omega
  rw [zero,pow_zero,show (-972:ℤ).sign= -1 by decide] at sign
  omega

theorem unit_rank : NumberField.Units.rank K=1 := by
  have h:=card_add_two_mul_card_eq_rank K
  rw [complex_places,dimension] at h
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,complex_places]
  omega

theorem minkowski : ⌊(4/Real.pi)^nrComplexPlaces K*
    ((finrank ℚ K).factorial/(finrank ℚ K:ℝ)^(finrank ℚ K)*Real.sqrt |(NumberField.discr K:ℝ)|)⌋₊≤8 := by
  rw [dimension,complex_places,discriminant]
  norm_num
  have bound : Real.sqrt 972 < 157/5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤972),Real.sqrt_nonneg 972]
  apply Nat.lt_succ_iff.mp
  apply (Nat.floor_lt (by positivity)).2
  have pi:=Real.pi_gt_d2
  have pp:=Real.pi_pos
  field_simp
  norm_num [Nat.succ_eq_add_one]
  nlinarith

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField Ideal Module
open scoped NumberField nonZeroDivisors

noncomputable section

private theorem principal_of_generator {a b c : ℤ} {P : Ideal O} (hp : P.IsPrime)
    (norm : (det a b c).natAbs.Prime) (h : E a b c∈P) : Submodule.IsPrincipal P := by
  let J:=Ideal.span ({E a b c}:Set O)
  have prime : J.absNorm.Prime := by simpa [J,Ideal.absNorm_span_singleton,E_norm] using norm
  have jp:=Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr prime)
  have nz : J≠⊥ := by intro zero; rw [zero,Ideal.absNorm_bot] at prime; exact Nat.not_prime_zero prime
  have eq := (jp.isMaximal nz).eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h)
  rw [←eq]
  exact ⟨E a b c,rfl⟩

private theorem two {P : Ideal O} (hp : P.IsPrime) (h : (2:O)∈P) : Submodule.IsPrincipal P := by
  apply principal_of_generator (a:=2) (b:= -1) (c:=0) hp (by decide)
  apply hp.mem_of_pow_mem 3
  have factor : (E 2 (-1) 0)^3=(2:O)*E 1 (-6) 3 := by
    rw [show (2:O)=E 2 0 0 by simp [E]]
    norm_num [pow_succ,E_mul]
  rw [factor]
  exact P.mul_mem_right _ h

private theorem three {P : Ideal O} (hp : P.IsPrime) (h : (3:O)∈P) : Submodule.IsPrincipal P := by
  apply principal_of_generator (a:=3) (b:=2) (c:=1) hp (by decide)
  apply hp.mem_of_pow_mem 3
  have factor : (E 3 2 1)^3=(3:O)*E 109 60 33 := by
    rw [show (3:O)=E 3 0 0 by simp [E]]
    norm_num [pow_succ,E_mul]
  rw [factor]
  exact P.mul_mem_right _ h

private theorem seven {P : Ideal O} (hp : P.IsPrime) (h : (7:O)∈P) : Submodule.IsPrincipal P := by
  have factor : E (-5) 1 1*E 1 1 0*E 7 4 2=7 := by
    rw [show (7:O)=E 7 0 0 by simp [E]]
    norm_num [E_mul]
  rw [←factor] at h
  rcases hp.mem_or_mem h with h|h
  · rcases hp.mem_or_mem h with h|h <;> exact principal_of_generator hp (by decide) h
  · exact principal_of_generator hp (by decide) h

private theorem five {P : Ideal O} [P.IsMaximal] (h : (5:O)∈P) (norm : P.absNorm=5) :
    Submodule.IsPrincipal P := by
  classical
  let : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by omega)
  let := Fintype.ofFinite (O ⧸ P)
  let := Ideal.Quotient.field P
  have card : Fintype.card (O ⧸ P)=5 := by
    rwa [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at norm
  let f:=Ideal.Quotient.mk P
  let z:=f root
  have zero : (5:O ⧸ P)=0 := by simpa [f,map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have z3 : z^3=1 := by
    have c:=congrArg f root_cube
    change (f (root^3))=f 6 at c
    rw [map_pow,map_ofNat] at c
    change (f root)^3=1
    linear_combination c+zero
  have nz : z≠0 := by intro hm; simp [hm] at z3
  have z4:=FiniteField.pow_card_sub_one_eq_one z nz
  rw [card] at z4
  have z1 : z=1 := by
    change z^4=1 at z4
    rwa [pow_succ,z3,one_mul] at z4
  apply principal_of_generator (a:= -1) (b:=1) (c:=0) (P:=P) (Ideal.IsMaximal.isPrime inferInstance) (by decide)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [E,z,f,sub_eq_add_neg,add_comm] using sub_eq_zero.mpr z1

instance principal : IsPrincipalIdealRing O := by
  apply NumberField.RingOfIntegers.nagellPrincipalCriterion
  intro I hp bound
  let P:= (I:Ideal O)
  have small : P.absNorm≤8 := (Nat.le_floor bound).trans minkowski
  let : P.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨p,n,np,mem,pp,pn⟩:=Ideal.exists_prime_and_absNorm_eq_pow P
  have le : p≤8 := (le_self_pow₀ pp.one_le (by omega : n≠0)).trans (pn ▸ small)
  have ps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
  rcases ps with rfl|rfl|rfl|rfl
  · exact two hp mem
  · exact three hp mem
  · have n1 : n=1 := by
      by_contra ne
      have hh : (5:ℕ)^2≤5^n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact five mem (by simpa [n1] using pn)
  · exact seven hp mem

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField
open scoped NumberField

noncomputable section

def epsilon : Oˣ := Units.mkOfMulEqOne (E 1 (-6) 3) (E 109 60 33) (by
  rw [E_mul]
  norm_num
  simp [E])

private theorem nonsquare_mod_five {s t q : ℤ}
    (non : ∀ z : ZMod 5, z^2≠(s:ZMod 5)+t+q) (x : O) : E s t q≠x^2 := by
  obtain ⟨a,b,c,rfl⟩:=exists_E x
  intro eq
  rw [E_square] at eq
  obtain ⟨h1,h2,h3⟩:=E_inj eq
  have sum : s+t+q=(a+b+c)^2+5*(2*b*c+c^2) := by rw [h1,h2,h3]; ring
  have h:=congrArg (fun i : ℤ => (i:ZMod 5)) sum
  push_cast at h
  exact non _ (by simpa [show (5:ZMod 5)=0 by decide] using h.symm)

theorem epsilon_nonsquare (x : O) : (epsilon:O)≠x^2 ∧ (epsilon:O)≠ -(x^2) := by
  constructor
  · exact nonsquare_mod_five (s:=1) (t:= -6) (q:=3) (by decide) x
  · intro h
    change E 1 (-6) 3= -(x^2) at h
    have H:=congrArg Neg.neg h
    rw [E_neg,neg_neg] at H
    exact nonsquare_mod_five (s:= -1) (t:=6) (q:= -3) (by decide) x (by simpa using H)

private theorem generator : ∃ g : Oˣ, ∀ x : Oˣ, ∃ n : ℤ, x=g^n ∨ x= -(g^n) := by
  classical
  have rank:=unit_rank
  let i : Fin (NumberField.Units.rank K):=⟨0,by omega⟩
  refine ⟨NumberField.Units.fundSystem K i,?_⟩
  intro x
  obtain ⟨⟨t,f⟩,eq⟩:=(NumberField.Units.exist_unique_eq_mul_prod K x).exists
  have prod : ∏ j, (NumberField.Units.fundSystem K j)^(f j)=(NumberField.Units.fundSystem K i)^(f i) := by
    apply Finset.prod_eq_single i
    · intro j _ ne
      exact (ne (Fin.ext (by have := j.isLt; dsimp [i]; omega))).elim
    · simp
  change x=(t:Oˣ)*∏ j, (NumberField.Units.fundSystem K j)^(f j) at eq
  rw [prod] at eq
  refine ⟨f i,?_⟩
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank (K:=K)
    (by rw [dimension]; decide) t with ht|ht <;> simp [ht] at eq <;> tauto

private theorem twice (g : Oˣ) (a : ℤ) : g^(2*a)=(g^a)^2 := by
  rw [two_mul,zpow_add,pow_two]

theorem unit_classes (x : Oˣ) :
    (∃ z : Oˣ, x=z^2 ∨ x= -(z^2)) ∨ (∃ z : Oˣ, x=epsilon*z^2 ∨ x= -(epsilon*z^2)) := by
  obtain ⟨g,gen⟩:=generator
  obtain ⟨l,he⟩:=gen epsilon
  have odd : Odd l := by
    by_contra h
    obtain ⟨k,hk⟩:=(Int.not_odd_iff_even.mp h).two_dvd
    rw [hk,twice] at he
    obtain ⟨p,q⟩:=epsilon_nonsquare (↑(g^k):O)
    rcases he with h|h
    · exact p (congrArg Units.val h)
    · exact q (congrArg Units.val h)
  obtain ⟨k,hx⟩:=gen x
  rcases Int.even_or_odd k with ek|ok
  · obtain ⟨a,ha⟩:=ek.two_dvd
    exact Or.inl ⟨g^a,by simpa [ha,twice] using hx⟩
  · obtain ⟨a,ha⟩:=ok
    obtain ⟨b,hb⟩:=odd
    have form : k=l+2*(a-b) := by omega
    rw [form,zpow_add,twice] at hx
    refine Or.inr ⟨g^(a-b),?_⟩
    rcases he with he|he <;> rcases hx with hx|hx <;> simp [he,hx]

end

end A227864.CubicField

namespace A227864.CubicField

noncomputable section

def pi : O := 2-root
private def lam : O := 4+2*root+root^2
private def A (y : ℤ) : O := 1+lam*((y:O)-1)
private def B (y : ℤ) : O := 1+pi*((y:O)-1)*(2*(y:O)+2+root)

private theorem cancel_two : pi*lam=2 := by unfold pi lam; linear_combination -root_cube

private theorem left_factor (y : ℤ) : pi*A y=2*(y:O)-root := by
  unfold A
  rw [mul_add,mul_one,←mul_assoc,cancel_two]
  unfold pi
  ring

private theorem right_factor (y : ℤ) : lam*B y=4*(y:O)^2+2*(y:O)*root+root^2 := by
  unfold B
  rw [mul_add,mul_one,←mul_assoc,←mul_assoc,mul_comm lam pi,cancel_two]
  unfold lam
  ring

private theorem three_free {x y : ℤ} (eq : x^2+3=4*y^3) : ¬(3:ℤ)∣x := by
  have h:=congrArg (fun i : ℤ => (i:ZMod 9)) eq
  push_cast at h
  have t:=(by decide : ∀ a b : ZMod 9, a^2+3=4*b^3 → (a.val:ℤ)%3≠0) _ _ h
  rw [ZMod.val_intCast] at t
  omega

private theorem product {x y : ℤ} (eq : x^2+3=4*y^3) : A y*B y=(x:O)^2 := by
  have rel:=congrArg (fun i : ℤ => (i:O)) eq
  push_cast at rel
  apply mul_left_cancel₀ (by norm_num : (2:O)≠0)
  calc 2*(A y*B y)=(pi*A y)*(lam*B y) := by rw [←cancel_two]; ring
       _=2*(x:O)^2 := by rw [left_factor,right_factor]; linear_combination -2*rel-root_cube

private theorem coprime {x y : ℤ} (eq : x^2+3=4*y^3) : IsCoprime (A y) (B y) := by
  have cop : IsCoprime (3:ℤ) x := (Prime.coprime_iff_not_dvd (by norm_num : Prime (3:ℤ))).mpr (three_free eq)
  obtain ⟨u,v,uv⟩:= (IsCoprime.pow_iff (x:=x) (y:=(3:ℤ)) (by decide : 0<2) (by decide : 0<2)).mpr cop.symm
  have scalar : (u-3*v)*x^2+v*y*(12*y^2)=1 := by linear_combination uv-3*v*eq
  have id:=congrArg (fun i : ℤ => (i:O)) scalar
  push_cast at id
  have mix : lam*B y+(4*(y:O)+root)*(pi*A y)=12*(y:O)^2 := by rw [left_factor,right_factor]; ring
  refine ⟨((u:O)-3*v)*B y+v*y*(4*(y:O)+root)*pi,(v:O)*y*lam,?_⟩
  linear_combination id+((u:O)-3*v)*(product eq)+(v:O)*y*mix

private theorem pi_E : pi=E 2 (-1) 0 := by simp [pi,E,sub_eq_add_neg]

private theorem oriented {x y : ℤ} (eq : x^2+3=4*y^3) {e z : O} (ne : Algebra.norm ℤ e=1)
    (h : 2*(y:O)-root=(pi*e)*z^2 ∨ 2*(y:O)-root= -((pi*e)*z^2)) :
    2*(y:O)-root=(pi*e)*z^2 := by
  rcases h with h|h
  · exact h
  have nz : x≠0 := by intro h; apply three_free eq; simp [h]
  have lhs : 2*(y:O)-root=E (2*y) (-1) 0 := by simp [E,sub_eq_add_neg]
  have pnorm : Algebra.norm ℤ pi=2 := by rw [pi_E,E_norm]; decide
  have neg : Algebra.norm ℤ (-1:O)= -1 := by rw [show (-1:O)=E (-1) 0 0 by simp [E],E_norm]; decide
  rw [lhs,show -((pi*e)*z^2)=(-1:O)*((pi*e)*z^2) by ring] at h
  have N:=congrArg (Algebra.norm ℤ) h
  simp only [E_norm,det,map_mul,map_pow,pnorm,ne,neg] at N
  have X : 0<x^2 := sq_pos_of_ne_zero nz
  nlinarith only [N,eq,X,sq_nonneg (Algebra.norm ℤ z)]

theorem lift {x y : ℤ} (eq : x^2+3=4*y^3) :
    (∃ z : O, 2*(y:O)-root=pi*z^2) ∨ (∃ z : O, 2*(y:O)-root=(pi*(epsilon:O))*z^2) := by
  obtain ⟨z,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' (coprime eq) (product eq)
  obtain ⟨e,choice,w,he⟩ : ∃ e : O, (e=1 ∨ e=(epsilon:O)) ∧
      ∃ w : O, (u:O)=e*w^2 ∨ (u:O)= -(e*w^2) := by
    rcases unit_classes u with ⟨w,h|h⟩|⟨w,h|h⟩
    · exact ⟨1,Or.inl rfl,w,Or.inl (by simp [h])⟩
    · exact ⟨1,Or.inl rfl,w,Or.inr (by simp [h])⟩
    · exact ⟨epsilon,Or.inr rfl,w,Or.inl (congrArg Units.val h)⟩
    · exact ⟨epsilon,Or.inr rfl,w,Or.inr (congrArg Units.val h)⟩
  have ne : Algebra.norm ℤ e=1 := by
    rcases choice with rfl|rfl
    · exact map_one _
    · change Algebra.norm ℤ (E 1 (-6) 3)=1
      rw [E_norm]; decide
  have H : 2*(y:O)-root=(pi*e)*(z*w)^2 := by
    apply oriented eq ne
    rw [←left_factor,←hu]
    rcases he with h|h <;> rw [h]
    · left; ring
    · right; ring
  rcases choice with rfl|rfl
  · exact Or.inl ⟨z*w,by simpa using H⟩
  · exact Or.inr ⟨z*w,H⟩

end

end A227864.CubicField

namespace A227864.CubicField

open PureCubicDescent

theorem nagell {x y : ℤ} (eq : x^2+3=4*y^3) : y=1 ∨ y=7 := by
  have lhs : 2*(y:O)-root=E (2*y) (-1) 0 := by simp [E,sub_eq_add_neg]
  have P : pi=E 2 (-1) 0 := by simp [pi,E,sub_eq_add_neg]
  have eps : pi*(epsilon:O)=E (-16) (-13) 12 := by
    change pi*E 1 (-6) 3=_
    rw [P,E_mul]
    norm_num
  have sq (u v w : ℤ) : (E u v w)^2=E (c₀ u v w) (c₁ u v w) (c₂ u v w) := E_square ..
  rcases lift eq with ⟨z,h⟩|⟨z,h⟩ <;> obtain ⟨u,v,w,rfl⟩:=exists_E z
  · rw [lhs,P,sq,E_mul] at h
    obtain ⟨s,l,q⟩:=E_inj h
    left
    apply QuarticField.untwisted_one (u:=u) (v:=v) (w:=w) <;> linarith
  · rw [lhs,eps,sq,E_mul] at h
    obtain ⟨s,l,q⟩:=E_inj h
    right
    apply twisted (u:=u) (v:=v) (w:=w) <;> linarith

private theorem phi_injective {k l : ℕ} (eq : k^2+k+1=l^2+l+1) : k=l := by
  rcases le_total k l with h|h <;> have := Nat.pow_le_pow_left h 2 <;> omega

theorem cube_classification {k y : ℕ} (eq : k^2+k+1=y^3) :
    (k=0 ∧ y=1) ∨ (k=18 ∧ y=7) := by
  have h : (2*(k:ℤ)+1)^2+3=4*(y:ℤ)^3 := by
    have z : (k:ℤ)^2+k+1=(y:ℤ)^3 := by exact_mod_cast eq
    linear_combination 4*z
  rcases nagell h with h|h
  · have hy : y=1 := by exact_mod_cast h
    exact Or.inl ⟨phi_injective (l:=0) (by simpa [hy] using eq),hy⟩
  · have hy : y=7 := by exact_mod_cast h
    exact Or.inr ⟨phi_injective (l:=18) (by rw [hy] at eq; norm_num at eq ⊢; exact eq),hy⟩

end A227864.CubicField

-- Adapted from @laurilehtinen's submitted A208242 proofs, PR #157886.
/-! Prime exponents and lengths for perfect powers among repunits of length divisible by three. -/

namespace A208242.EisensteinInt

abbrev R := QuadraticAlgebra ℤ (-1) (-1)

theorem trace_norm (z : R) : 4*z.norm=z.trace^2+3*z.im^2 := by
  rw [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def]
  ring

theorem norm_nonnegative (z : R) : 0≤z.norm := by
  nlinarith only [trace_norm z,sq_nonneg z.trace,sq_nonneg z.im]

theorem norm_positive {z : R} (nz : z≠0) : 0<z.norm := by
  by_contra! low
  have both := trace_norm z
  have van : z.im=0 := by nlinarith [sq_nonneg z.trace,sq_nonneg z.im]
  have re : z.re=0 := by
    rw [QuadraticAlgebra.trace_def,van] at both
    nlinarith [sq_nonneg z.re]
  exact nz (QuadraticAlgebra.ext re van)

private def quotient (x y : R) : R :=
  if y=0 then 0 else
    let u := x*star y
    let m := y.norm.natAbs
    ⟨u.re.bdiv m,u.im.bdiv m⟩

private theorem small (x : R) {y : R} (nz : y≠0) :
    (x-y*quotient x y).norm.natAbs<y.norm.natAbs := by
  let m:=y.norm.natAbs
  let u:=x*star y
  let r:=x-y*quotient x y
  have yp:=norm_positive nz
  have cast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg yp.le
  have mp : 0 < m := by omega
  have identity : r*star y=u-(y.norm:R)*quotient x y := by
    have eq : (y.norm:R)=y*star y := by
      simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star y
    dsimp only [u,r]; rw [eq]; ring
  have q : quotient x y=⟨u.re.bdiv m,u.im.bdiv m⟩ := by simp [quotient, nz, u, m]
  have rem : r*star y=⟨u.re.bmod m,u.im.bmod m⟩ := by
    rw [identity,q]
    ext <;> simp <;> rw [←cast]
    · linarith only [Int.bdiv_add_bmod u.re m]
    · linarith only [Int.bdiv_add_bmod u.im m]
  have nr:=congrArg QuadraticAlgebra.norm rem
  rw [map_mul,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_def] at nr
  let a:=u.re.bmod m
  let b:=u.im.bmod m
  change r.norm*y.norm=a*a+(-1)*a*b-(-1)*b*b at nr
  have bound (v : ℤ) : 4*(v.bmod m)^2≤(m:ℤ)^2 := by
    have lo:=Int.le_bmod (x:=v) mp
    have hi:=Int.bmod_lt (x:=v) mp
    nlinarith only [mul_nonneg (show 0≤(m:ℤ)-2*v.bmod m by omega)
      (show 0≤(m:ℤ)+2*v.bmod m by omega)]
  have ba : 4*a^2≤y.norm^2 := cast ▸ bound u.re
  have bb : 4*b^2≤y.norm^2 := cast ▸ bound u.im
  have less : r.norm<y.norm := by
    by_contra! ge
    nlinarith only [nr,ba,bb,sq_nonneg (a+b),mul_nonneg (sub_nonneg.mpr ge) yp.le,
      mul_pos yp yp]
  have non:=norm_nonnegative r
  change r.norm.natAbs < m
  omega

scoped instance euclidean : EuclideanDomain R :=
  { (inferInstance : CommRing R), (inferInstance : Nontrivial R) with
    quotient := quotient
    remainder := fun a b => a-b*quotient a b
    quotient_zero := fun _ => by simp [quotient]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => a.norm.natAbs<b.norm.natAbs
    r_wellFounded := (measure (fun a : R => a.norm.natAbs)).wf
    remainder_lt := fun a _ nz => small a nz
    mul_left_not_lt := fun a b nz => by
      have pos:=norm_positive nz
      change ¬(a*b).norm.natAbs<a.norm.natAbs
      rw [map_mul,Int.natAbs_mul]
      have h : 0<b.norm.natAbs := by omega
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left a.norm.natAbs h) }

end A208242.EisensteinInt

namespace A208242.EisensteinInt

open scoped A208242.EisensteinInt
open scoped QuadraticAlgebra

private theorem unit_six {z : R} (hz : IsUnit z) : z^6=1 := by
  have h:=Int.isUnit_iff.mp (hz.map QuadraticAlgebra.norm)
  have nn:=norm_nonnegative z
  obtain ⟨a,b⟩:=z
  have norm : a*a-a*b+b*b=1 := by
    simp only [QuadraticAlgebra.norm_def] at h nn
    rcases h with h|h <;> nlinarith only [h,nn]
  have small_a : -1≤a ∧ a≤1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2*b-a)]
  have small_b : -1≤b ∧ b≤1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2*a-b)]
  rcases small_a with ⟨_,_⟩
  rcases small_b with ⟨_,_⟩
  interval_cases a <;> interval_cases b <;> norm_num at norm <;> decide

theorem coprime_power_lift {a b y : R} {e : ℕ} (prime : e.Prime) (large : 3<e)
    (cop : IsCoprime a b) (prod : a*b=y^e) : ∃ z : R, z^e=a := by
  obtain ⟨z,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' cop prod
  have co : e.Coprime 6 := prime.coprime_iff_not_dvd.mpr (by
    intro div
    rcases prime.dvd_mul.mp (show e∣2*3 from div) with d|d
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) d
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) large) d)
  obtain ⟨m,_,hm⟩:=Nat.exists_mul_mod_eq_one_of_coprime co (by decide)
  have same : ((u:R)^m)^e=(u:R) := by
    rw [←pow_mul,Nat.mul_comm]
    exact (pow_eq_pow_of_modEq (show e*m≡1 [MOD 6] from hm) (unit_six u.isUnit)).trans (pow_one _)
  exact ⟨z*(u:R)^m,by rw [mul_pow,same]; exact hu⟩

theorem offset_lift {k y e : ℕ} (km : 3∣k*(k+1)) (prime : e.Prime) (large : 3<e)
    (pow : k^2+k+1=y^e) : ∃ z : R, z^e=⟨k+1,1⟩ := by
  let a : R := ⟨k+1,1⟩
  have norm : a.norm=(y:ℤ)^e := by
    have eq : (k:ℤ)^2+k+1=(y:ℤ)^e := by exact_mod_cast pow
    simp only [a,QuadraticAlgebra.norm_def]
    nlinarith only [eq]
  have prod : a*star a=(y:R)^e := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm]
    simp
  have cop : IsCoprime a (star a) := by
    obtain ⟨v,hv⟩:=km
    have eq : (k:ℤ)*((k:ℤ)+1)=3*(v:ℤ) := by exact_mod_cast hv
    refine ⟨star a+(v:R)*(a-star a),-(v:R)*(a-star a),?_⟩
    ext <;> simp [a] <;> nlinarith only [eq]
  exact coprime_power_lift prime large cop prod

theorem im_dvd (z : R) (e : ℕ) : z.im∣(z^e).im := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,QuadraticAlgebra.im_mul]
    exact dvd_add (dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_left ih _)) (dvd_mul_left ..)

theorem trace_dvd (z : R) {e : ℕ} (odd : Odd e) : z.trace∣(z^e).trace := by
  have h:=odd.add_dvd_pow_add_pow z (star z)
  rw [←star_pow,←QuadraticAlgebra.algebraMap_trace_eq_add_star,
    ←QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨v,eq⟩:=h
  exact ⟨v.re,by simpa using congrArg QuadraticAlgebra.re eq⟩

end A208242.EisensteinInt

namespace A208242.EisensteinBinomial

variable {R : Type*} [CommRing R]

private theorem double_power (d w : R) (j : ℕ) :
    ∃ v : R, (1+2*d*w)^(2^j*2)=
      1+2^j*2*(2*d)*w+2^j*(2*d)^2*(w^2+2*v) := by
  induction j with
  | zero => exact ⟨0,by simp only [pow_zero,one_mul]; ring⟩
  | succ j ih =>
    obtain ⟨v,h⟩:=ih
    refine ⟨v+2^j*(w+d*(w^2+2*v))^2,?_⟩
    rw [show 2^(j+1)*2=(2^j*2)*2 by rw [pow_succ],pow_mul,h,pow_succ (2:R) j]
    ring

private theorem multiple (S N d w v : R)
    (initial : S=1+2*N*(2*d)*w+N*(2*d)^2*(w^2+2*v)) (u : ℕ) :
    ∃ v' : R, S^u=1+2*N*u*(2*d)*w+N*(2*d)^2*(u*w^2+2*v') := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨z,eq⟩:=ih
    refine ⟨z+v+2*N*(u*w+d*(u*w^2+2*z))*(w+d*(w^2+2*v)),?_⟩
    rw [pow_succ,eq,initial,Nat.cast_succ]
    ring

theorem odd_expansion (d w : R) (j u : ℕ) :
    ∃ v : R, (1+2*d*w)^((2^j*2)*u+1)=
      1+(2^j*2*u+1)*(2*d)*w+2^j*(2*d)^2*(u*w^2+2*v) := by
  obtain ⟨v,h⟩:=double_power d w j
  obtain ⟨z,p⟩:=multiple _ (2^j) d w v (by simpa only [mul_comm (2:R) (2^j)] using h) u
  refine ⟨z+u*w^2+d*w*(u*w^2+2*z),?_⟩
  rw [pow_succ,pow_mul,p]
  ring

end A208242.EisensteinBinomial

namespace A208242.EisensteinInt

open scoped QuadraticAlgebra

private def zeta : R := ⟨0,1⟩
private def node (a : ℤ) : R := ⟨a,1⟩

private theorem six (e n d u : ℤ) (v : R) :
    (zeta*(1+(e:R)*(2*d)*zeta^2+(n:R)*(2*d)^2*((u:R)*(zeta^2)^2+2*v))).im =
      1+n*(2*d)^2*(-u+2*(v.re-v.im)) := by simp [zeta,pow_two]; ring

private theorem five (e n d u : ℤ) (v : R) :
    (zeta^2*(1+(e:R)*(2*d)*zeta^2+(n:R)*(2*d)^2*((u:R)*(zeta^2)^2+2*v))).im =
      -1+(2*d)*(e-4*n*d*v.re) := by simp [zeta,pow_two]; ring

private theorem at_one {e : ℕ} (odd : Odd e) (pow : zeta^e=zeta^2) (a : ℤ) :
    a-1∣((node a)^e).im+1 := by
  have base : node 1= -zeta^2 := by decide
  have known : (node 1)^e= -zeta := by
    rw [base,odd.neg_pow,←pow_mul,mul_comm 2 e,pow_mul,pow]
    rfl
  have h:=sub_dvd_pow_sub_pow (node a) (node 1) e
  obtain ⟨v,hv⟩:=h
  refine ⟨v.im,?_⟩
  have coords:=congrArg QuadraticAlgebra.im hv
  rw [known] at coords
  simpa [node,zeta] using coords

private theorem even_node {e : ℕ} (pe : e.Prime) (ge : 3<e) (d : ℤ)
    (small : ((node (2*d))^e).im=1 ∨ ((node (2*d))^e).im= -1) :
    d=0 ∨ d=1 := by
  by_cases zero : d=0
  · exact Or.inl zero
  right
  have odd:=pe.odd_iff.mpr (by omega)
  have en : e%3≠0 := by
    intro h
    have eq:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pe).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨s,u,uo,form⟩:=Nat.exists_eq_two_pow_mul_odd (show e-1≠0 by omega)
  cases s with
  | zero =>
    simp only [pow_zero,one_mul] at form
    obtain ⟨v,hv⟩:=uo
    obtain ⟨w,hw⟩:=odd
    omega
  | succ j =>
    have ef : e=(2^j*2)*u+1 := by rw [pow_succ] at form; omega
    obtain ⟨v,exp⟩:=EisensteinBinomial.odd_expansion (d:R) (zeta^2) j u
    rw [←ef] at exp
    let n : ℤ := (2:ℤ)^j
    have scale : (n:R)=(2:R)^j := by simp [n]
    have ep : ((e:ℤ):R)=(2:R)^j*2*u+1 := by rw [ef]; push_cast; ring
    have fac : node (2*d)=zeta*(1+2*(d:R)*zeta^2) := by ext <;> simp [node,zeta,pow_two]
    have actual : (node (2*d))^e=zeta^e*(1+((e:ℤ):R)*(2*d)*zeta^2+
        (n:R)*(2*d)^2*(((u:ℤ):R)*(zeta^2)^2+2*v)) := by
      rw [fac,mul_pow,exp,scale,ep]; push_cast; rfl
    have cub : zeta^3=1 := by decide
    have ul : Odd (u:ℤ) := by exact_mod_cast uo
    have el : Odd (e:ℤ) := by exact_mod_cast odd
    by_cases mod : e%3=1
    · have root : zeta^e=zeta := (pow_eq_pow_of_modEq
        (show e≡1 [MOD 3] from mod) cub).trans (pow_one _)
      rw [actual,root,six] at small
      have np : n≠0 := by dsimp [n]; positivity
      obtain ⟨w,hw⟩:=ul
      rcases small with pos|neg
      · have prod : (n*(2*d)^2)*(-(u:ℤ)+2*(v.re-v.im))=0 := by linarith only [pos]
        rcases mul_eq_zero.mp prod with nd | h
        · exact (mul_ne_zero np (pow_ne_zero 2 (mul_ne_zero (by decide) zero)) nd).elim
        · omega
      · have eq : 4*(n*d^2*(-(u:ℤ)+2*(v.re-v.im))) = -2 := by nlinarith only [neg]
        omega
    · have root : zeta^e=zeta^2 := pow_eq_pow_of_modEq
        (show e≡2 [MOD 3] from (by change e%3=2; omega)) cub
      have cong:=at_one odd root (2*d)
      rw [actual,root,five] at small cong
      obtain ⟨w,hw⟩:=el
      rcases small with pos|neg
      · have eq : d*((e:ℤ)-4*n*d*v.re)=1 := by nlinarith only [pos]
        rcases Int.eq_one_or_neg_one_of_mul_eq_one eq with yes|no
        · exact yes
        · rw [pos,no] at cong
          norm_num at cong
      · have prod : (2*d)*((e:ℤ)-4*n*d*v.re)=0 := by linarith only [neg]
        have bad:=(mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by decide) zero)
        have h : (e:ℤ)=4*(n*d*v.re) := by nlinarith only [bad]
        omega

theorem coefficient_one {e : ℕ} (pe : e.Prime) (ge : 3<e) (z : R) (im : (z^e).im=1) :
    z.norm=1 ∨ z.norm=3 := by
  have odd:=pe.odd_iff.mpr (by omega)
  have d:=im_dvd z e
  rw [im] at d
  have aux (a : ℤ) (h : ((node a)^e).im=1 ∨ ((node a)^e).im= -1) :
      (node a).norm=1 ∨ (node a).norm=3 := by
    have evenCase {b : ℤ} (par : Even b)
        (low : ((node b)^e).im=1 ∨ ((node b)^e).im= -1) :
        (node b).norm=1 ∨ (node b).norm=3 := by
      obtain ⟨t,ht⟩:=par
      have bval : b=2*t := by omega
      rw [bval] at low ⊢
      rcases even_node pe ge t low with rfl|rfl <;> decide
    rcases Int.even_or_odd a with ea|oa
    · exact evenCase ea h
    · have reflectNode : node (1-a)= -star (node a) := by ext <;> simp [node]; ring
      have ev : Even (1-a) := by obtain ⟨t,ht⟩:=oa; exact ⟨-t,by omega⟩
      have same : ((node (1-a))^e).im=((node a)^e).im := by
        rw [reflectNode,odd.neg_pow,←star_pow]
        simp only [QuadraticAlgebra.im_neg,QuadraticAlgebra.im_star,neg_neg]
      have norm : (node (1-a)).norm=(node a).norm := by rw [reflectNode]; simp
      rw [←norm]
      exact evenCase ev (same ▸ h)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with hi|hi
  · have eq : z=node z.re := QuadraticAlgebra.ext rfl hi
    rw [eq] at im ⊢
    exact aux _ (Or.inl im)
  · have eq : -z=node (-z.re) := QuadraticAlgebra.ext rfl (by change -z.im=1; omega)
    have ni : ((-z)^e).im= -1 := by rw [odd.neg_pow]; simp [im]
    rw [eq] at ni
    have res:=aux _ (Or.inr ni)
    simpa only [←eq,QuadraticAlgebra.norm_neg] using res

end A208242.EisensteinInt

namespace A208242.NagellQuadratic

def phi (k : ℕ) := k^2+k+1

private theorem nine {k : ℕ} : ¬9∣phi k := by
  intro d
  have h := (ZMod.natCast_eq_zero_iff (phi k) 9).mpr d
  have test : ∀ v : ZMod 9, v^2+v+1≠0 := by decide
  exact test k (by simpa [phi] using h)

theorem no_large_prime {k y e : ℕ} (pos : 0<k) (pe : e.Prime) (ge : 3<e) :
    phi k≠y^e := by
  intro eq
  have noThree : ¬3∣phi k := by
    intro d
    rw [eq] at d
    have dy:=(by decide : Nat.Prime 3).dvd_of_dvd_pow d
    have m : 9∣y^2 := by simpa using pow_dvd_pow_of_dvd dy 2
    exact nine (eq ▸ dvd_trans m (pow_dvd_pow y (by omega : 2≤e)))
  have mult : 3∣k*(k+1) := by
    have nz := (ZMod.natCast_eq_zero_iff (phi k) 3).not.mpr noThree
    have h : (k:ZMod 3)^2+k+1≠0 := by simpa [phi] using nz
    have test : ∀ v : ZMod 3, v^2+v+1≠0 → v*(v+1)=0 := by decide
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    simpa using test k h
  obtain ⟨z,hz⟩:=EisensteinInt.offset_lift mult pe ge eq
  have im : (z^e).im=1 := congrArg QuadraticAlgebra.im hz
  have h:=congrArg QuadraticAlgebra.norm hz
  rw [map_pow] at h
  have norm : z.norm^e=(phi k:ℤ) := by
    rw [h,QuadraticAlgebra.norm_def,phi]; push_cast; ring
  rcases EisensteinInt.coefficient_one pe ge z im with one|three
  · rw [one,one_pow] at norm
    have high : 1<phi k := by unfold phi; omega
    omega
  · rw [three] at norm
    have pn : 3^e=phi k := by exact_mod_cast norm
    exact noThree (pn ▸ dvd_pow_self 3 pe.ne_zero)

end A208242.NagellQuadratic

namespace A208242.EisensteinInt

open scoped QuadraticAlgebra

private theorem trace_next (z : R) (n : ℕ) : (z^(n+2)).trace=
    z.trace*(z^(n+1)).trace-z.norm*(z^n).trace := by
  have tr (m : ℕ) : ((z^m).trace:R)=z^m+(star z)^m := by
    simpa only [star_pow,eq_intCast] using QuadraticAlgebra.algebraMap_trace_eq_add_star (z^m)
  have t : (z.trace:R)=z+star z := by simpa using QuadraticAlgebra.algebraMap_trace_eq_add_star z
  have nz : (z.norm:R)=z*star z := by simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  have in_ring : ((z^(n+2)).trace:R)=
      ((z.trace*(z^(n+1)).trace-z.norm*(z^n).trace:ℤ):R) := by
    push_cast
    rw [tr,tr,tr,t,nz]
    ring
  simpa using congrArg QuadraticAlgebra.re in_ring

private theorem trace_terms {z : R} (one : z.trace=1) {e : ℕ} (ge : 3≤e) :
    ∃ h : ℤ, 2*(z^e).trace=2-2*e*z.norm+e*((e:ℤ)-3)*z.norm^2+z.norm^3*h := by
  let N:=z.norm
  let T (n : ℕ):=(z^n).trace
  have step (n : ℕ) : T (n+2)=T (n+1)-N*T n := by
    simpa only [T,N,one,one_mul] using trace_next z n
  have zero : T 0=2 := by simp [T,QuadraticAlgebra.trace_one]
  have first : T 1=1 := by simpa [T] using one
  have second : T 2=1-2*N := by
    have h:=step 0; norm_num only [Nat.reduceAdd] at h
    rw [first,zero] at h; linarith
  have third : T 3=1-3*N := by
    have h:=step 1; norm_num only [Nat.reduceAdd] at h
    rw [first,second] at h; linarith
  have fourth : T 4=1-4*N+2*N^2 := by
    have h:=step 2; norm_num only [Nat.reduceAdd] at h
    rw [second,third] at h; linear_combination h
  let good (k : ℕ) := ∃ h : ℤ, 2*T k=2-2*k*N+k*((k:ℤ)-3)*N^2+N^3*h
  have pair (k : ℕ) : good (k+3) ∧ good (k+4) := by
    induction k with
    | zero =>
      constructor
      · exact ⟨0,by norm_num [third]; ring⟩
      · exact ⟨0,by norm_num [fourth]; ring⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      obtain ⟨a,ha⟩:=ih.1
      obtain ⟨b,hb⟩:=ih.2
      refine ⟨b-N*a-((k:ℤ)+3)*k,?_⟩
      have r:=step (k+3)
      change T (k+5)=T (k+4)-N*T (k+3) at r
      change 2*T (k+5)=_
      push_cast at ha hb ⊢
      linear_combination 2*r+hb-N*ha
  obtain ⟨j,hj⟩ : ∃ j, e=j+3 := ⟨e-3,by omega⟩
  exact hj ▸ (pair j).1

theorem trace_one_power {z : R} {e : ℕ} (one : z.trace=1) (pe : e.Prime) (ge : 3<e)
    (output : (z^e).trace=1 ∨ (z^e).trace= -1) : z.norm=1 := by
  have norm:=trace_norm z
  rw [one,one_pow] at norm
  have pos : 0<z.norm := by nlinarith only [norm,sq_nonneg z.im]
  by_contra ne
  have big : 4<z.norm := by
    by_contra! short
    have lo : -2≤z.im := by by_contra! h; nlinarith
    have hi : z.im≤2 := by by_contra! h; nlinarith
    interval_cases z.im <;> norm_num at norm <;> omega
  obtain ⟨h,eq⟩:=trace_terms one (by omega : 3≤e)
  rcases output with yes|neg
  · rw [yes] at eq
    have pro : z.norm*(-2*(e:ℤ)+e*((e:ℤ)-3)*z.norm+z.norm^2*h)=0 := by
      linear_combination -eq
    have zero:=(mul_eq_zero.mp pro).resolve_left pos.ne'
    let s:=(e:ℤ)*((e:ℤ)-3)+z.norm*h
    have ds : z.norm*s=2*e := by dsimp [s]; linear_combination zero
    have epi : Prime (e:ℤ) := Nat.prime_iff_prime_int.mp pe
    have ep : (e:ℤ)≠0 := by exact_mod_cast pe.ne_zero
    rcases epi.dvd_mul.mp (ds ▸ dvd_mul_left (e:ℤ) 2 : (e:ℤ)∣z.norm*s) with en|es
    · obtain ⟨a,ea⟩:=en
      have d2 : (e:ℤ)∣2 := by
        refine ⟨((e:ℤ)-3)*a+a^2*h,?_⟩
        apply mul_left_cancel₀ ep
        rw [ea] at zero
        linear_combination -zero
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) d2
      omega
    · obtain ⟨a,ea⟩:=es
      have d2 : z.norm∣2 := by
        refine ⟨a,?_⟩
        apply mul_left_cancel₀ ep
        rw [ea] at ds
        linear_combination -ds
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) d2
      omega
  · rw [neg] at eq
    have dvd : z.norm∣4 := by
      refine ⟨2*e-e*((e:ℤ)-3)*z.norm-z.norm^2*h,?_⟩
      linear_combination -eq
    exact big.not_ge (Int.le_of_dvd (by decide : (0:ℤ)<4) dvd)

end A208242.EisensteinInt

namespace A208242.ConsecutiveCubes

def gap (s : ℕ) := 3*s^2+3*s+1

theorem no_cube {s y : ℕ} (pos : 0<s) : gap s≠y^3 := by
  intro eq
  have yp : y≠0 := by rintro rfl; unfold gap at eq; norm_num at eq
  apply fermatLastTheoremThree s y (s+1) pos.ne' yp (by omega)
  rw [←eq]
  unfold gap; ring

theorem no_large_prime {s y e : ℕ} (pos : 0<s) (pe : e.Prime) (big : 3<e) :
    gap s≠y^e := by
  intro eq
  let a : EisensteinInt.R := ⟨(s:ℤ)+1,2*s+1⟩
  have tr : a.trace=1 := by simp [a,QuadraticAlgebra.trace_def]; ring
  have norm : a.norm=(gap s:ℤ) := by simp [a,QuadraticAlgebra.norm_def,gap]; ring
  have add : a+star a=1 := by rw [←QuadraticAlgebra.algebraMap_trace_eq_add_star,tr,map_one]
  have cop : IsCoprime a (star a) := ⟨1,1,by simpa using add⟩
  have prod : a*star a=(y:EisensteinInt.R)^e := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm,eq]
    simp
  obtain ⟨z,hz⟩:=EisensteinInt.coprime_power_lift pe big cop prod
  have odd:=pe.odd_iff.mpr (by omega)
  have trace : (z^e).trace=1 := hz ▸ tr
  have divides:=EisensteinInt.trace_dvd z odd
  rw [trace] at divides
  have zn : z.norm=1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one divides) with h|h
    · exact EisensteinInt.trace_one_power h pe big (Or.inl trace)
    · have trNeg : (-z).trace=1 := by simp [h]
      have im : ((-z)^e).trace= -1 := by rw [odd.neg_pow]; simp [trace]
      simpa only [QuadraticAlgebra.norm_neg] using
        EisensteinInt.trace_one_power trNeg pe big (Or.inr im)
  have same:=congrArg QuadraticAlgebra.norm hz
  rw [map_pow,zn,one_pow,norm] at same
  have high : 1<gap s := by unfold gap; omega
  omega

end A208242.ConsecutiveCubes

namespace Nagell164

/-- Every exponent at least three is divisible by four or by an odd prime. -/
theorem four_or_odd_prime (m : ℕ) (hm : 3 ≤ m) :
    4 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact Or.inl h4
  right
  have extract (n : ℕ) (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hp2 : p ≠ 2 := fun e => ho (e ▸ hd)
    exact ⟨p, hp, hp.odd_of_ne_two hp2, hd⟩
  by_cases he : 2 ∣ m
  · obtain ⟨k, hk⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hko : ¬ 2 ∣ k := by
      rintro ⟨t, ht⟩
      apply h4
      exact ⟨t, by omega⟩
    obtain ⟨p, hp, ho, hd⟩ := extract k hk2 hko
    have hkm : k ∣ m := by
      rw [hk]
      exact dvd_mul_left k 2
    exact ⟨p, hp, ho, hd.trans hkm⟩
  · exact extract m (by omega) he

end Nagell164

/-! The final factorization in Zhu Huilin's proof of (4x^4-3y^2=1).
The odd-square parameters yield two coprime factors of a square. The first
factor is one less than a square, so it can only vanish. -/

namespace Nagell164

theorem zhu_descent {A B : ℤ} (ha : 0 < A) (hb : 0 < B)
    (hoa : Odd A) (hob : Odd B)
    (eq : 9 * (A ^ 2 - B ^ 2) ^ 2 = 8 * (A ^ 4 - 1)) :
    A = 1 ∧ B = 1 := by
  obtain ⟨a, ha'⟩ := hoa
  obtain ⟨b, hb'⟩ := hob
  let d := a * (a + 1)
  let e := b * (b + 1)
  have cop : IsCoprime (A ^ 2 - 1) (2 * d + 1) := by
    refine ⟨d, 1 - 2 * d, ?_⟩
    rw [ha']
    dsimp [d]
    ring
  have prod : (A ^ 2 - 1) * (2 * d + 1) = (3 * (d - e)) ^ 2 := by
    rw [ha', hb'] at eq
    rw [ha']
    dsimp [d, e]
    ring_nf at eq ⊢
    omega
  have ha₁ : 1 ≤ A := by omega
  have nonneg : 0 ≤ A ^ 2 - 1 := by nlinarith only [ha₁, sq_nonneg (A - 1)]
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have square : A ^ 2 - 1 = z ^ 2 := by
    rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] at hu
    · simpa using hu.symm
    · simp only [mul_neg, mul_one] at hu
      nlinarith only [hu, nonneg, sq_nonneg z]
  have factors : (A - z) * (A + z) = 1 := by linear_combination square
  have leftUnit := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨A + z, factors.symm⟩)
  have rightUnit := Int.isUnit_iff.mp (isUnit_of_dvd_one
    (show A + z ∣ (1 : ℤ) from ⟨A - z, by rw [mul_comm, factors]⟩))
  have one : A = 1 := by
    rcases leftUnit with h | h <;> rcases rightUnit with k | k <;> omega
  refine ⟨one, ?_⟩
  rw [one] at eq
  have hz : 1 - B ^ 2 = 0 := by
    norm_num at eq
    exact eq
  have hb₁ : 1 ≤ B := by omega
  nlinarith only [hb₁, hz, sq_nonneg (B - 1)]

end Nagell164

namespace Nagell164

private theorem coprime_square_factor {a b c : ℕ} (hg : a.Coprime b)
    (h : a * b = c ^ 2) : ∃ A : ℕ, a = A ^ 2 := by
  have hu : IsUnit (Nat.gcd a b) := by rw [hg.gcd_eq_one]; exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu h

private theorem three_square_right {a b c : ℕ} (hg : a.Coprime b)
    (h : a * b = 3 * c ^ 2) (hd : 3 ∣ b) :
    ∃ A B : ℕ, a = A ^ 2 ∧ b = 3 * B ^ 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hg' : a.Coprime k := hg.of_dvd_right (dvd_mul_left k 3)
  have eq : a * k = c ^ 2 := by nlinarith [h]
  obtain ⟨A, ha⟩ := coprime_square_factor hg' eq
  obtain ⟨B, hb⟩ := coprime_square_factor hg'.symm (by rwa [mul_comm])
  exact ⟨A, B, ha, by rw [hb]⟩

private theorem odd_coprime_of_common_dvd_eight {a b : ℕ} (ha : Odd a)
    (h : ∀ p : ℕ, p ∣ a → p ∣ b → p ∣ 8) : a.Coprime b := by
  by_contra H
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by exact h p hpa hpb)
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with he | he
  · exact hp.ne_one he
  · obtain ⟨k, hk⟩ := ha
    subst p
    omega

set_option maxHeartbeats 2000000 in
/-- Zhu Hui-lin, J. Xiamen University 47 (2008), Lemma 1, p. 465.
A fourth power in the gap produces coprime square factors in two stages. -/
theorem gap_fourth_of_descent
    (descent : ∀ {A B : ℤ}, 0 < A → 0 < B → Odd A → Odd B →
      9 * (A ^ 2 - B ^ 2) ^ 2 = 8 * (A ^ 4 - 1) → A = 1 ∧ B = 1)
    {s y : ℕ} (h : 3 * s ^ 2 + 3 * s + 1 = y ^ 4) : s = 0 := by
  have hy : 0 < y := by by_contra! hh; interval_cases y; simp_all
  let a := 2 * y ^ 2 - 1
  let b := 2 * y ^ 2 + 1
  have hhpos : 0 < y ^ 2 := by positivity
  have hay : a + 1 = 2 * y ^ 2 := by dsimp [a]; omega
  have hba : b = a + 2 := by dsimp [b]; omega
  have hao : Odd a := ⟨y ^ 2 - 1, by omega⟩
  have hab : a.Coprime b := by
    apply odd_coprime_of_common_dvd_eight hao
    intro p hpa hpb
    have hd : p ∣ b - a := Nat.dvd_sub hpb hpa
    have h2 : p ∣ 2 := by simpa [hba] using hd
    exact h2.trans (by decide)
  have hprod : a * b = 3 * (2 * s + 1) ^ 2 := by
    dsimp only [b]
    nlinarith only [congrArg (fun t : ℕ => t * (2 * y ^ 2 + 1)) hay, h]
  have hb3 : 3 ∣ b := by
    have h3 : 3 ∣ a * b := ⟨(2 * s + 1) ^ 2, hprod⟩
    rcases Nat.prime_three.dvd_mul.mp h3 with hd | hd
    · exfalso
      have hy3 := congrArg (fun t : ℕ => t % 3) hay
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd] at hy3
      have red : 2 * y ^ 2 % 3 = 0 ∨ 2 * y ^ 2 % 3 = 2 := by
        have hyrem := Nat.mod_lt y (by decide : 0 < 3)
        rw [Nat.mul_mod, Nat.pow_mod y 2 3]
        interval_cases y % 3 <;> decide
      omega
    · exact hd
  obtain ⟨u, v, hu, hv⟩ := three_square_right hab hprod hb3
  have hu1 : u ^ 2 + 1 = 2 * y ^ 2 := hu ▸ hay
  have huodd : Odd u := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (hu ▸ hao)
  have hule : u < 2 * y := by
    by_contra! too_large
    nlinarith only [hu1, Nat.pow_le_pow_left too_large 2, Nat.zero_le (y ^ 2)]
  let l := 2 * y - u
  let r := 2 * y + u
  have hly : l + u = 2 * y := by dsimp [l]; omega
  have hsum : l + r = 4 * y := by dsimp [r]; omega
  have hdiff : l + 2 * u = r := by dsimp [r]; omega
  have hlpos : 0 < l := by omega
  have hrpos : 0 < r := by omega
  have hlo : Odd l := by obtain ⟨k, hk⟩ := huodd; exact ⟨y-k-1, by omega⟩
  have hro : Odd r := by obtain ⟨k, hk⟩ := huodd; exact ⟨y+k, by omega⟩
  have hrel : l ^ 2 + r ^ 2 + 8 = 6 * l * r := by
    nlinarith only [hu1, congrArg (fun t : ℕ => t ^ 2) hsum, congrArg (fun t : ℕ => t ^ 2) hdiff,
      congrArg (fun t : ℕ => t * r) hdiff, congrArg (fun t : ℕ => t * l) hdiff]
  have hcop : l.Coprime r := by
    apply odd_coprime_of_common_dvd_eight hlo
    intro p hp hq
    have hpows : p ∣ l ^ 2 + r ^ 2 := dvd_add (hp.trans (dvd_pow_self l (by decide)))
      (hq.trans (dvd_pow_self r (by decide)))
    have htot : p ∣ l ^ 2 + r ^ 2 + 8 := hrel ▸ (hp.trans (by use 6 * r; ring))
    exact (Nat.dvd_add_iff_right hpows).mpr htot
  have hlr : l * r = 3 * v ^ 2 := by
    change 2 * y ^ 2 + 1 = 3 * v ^ 2 at hv
    dsimp only [r]
    nlinarith only [congrArg (fun t : ℕ => t * (2 * y + u)) hly, hu1, hv]
  have h3 : 3 ∣ l * r := ⟨v ^ 2, hlr⟩
  obtain ⟨A, B, he⟩ : ∃ A B : ℕ,
      (l = A ^ 2 ∧ r = 3 * B ^ 2) ∨ (r = A ^ 2 ∧ l = 3 * B ^ 2) := by
    rcases Nat.prime_three.dvd_mul.mp h3 with hl | hr
    · obtain ⟨A,B,hA,hB⟩ := three_square_right hcop.symm (by rwa [mul_comm]) hl
      exact ⟨A, B, Or.inr ⟨hA, hB⟩⟩
    · obtain ⟨A,B,hA,hB⟩ := three_square_right hcop hlr hr
      exact ⟨A, B, Or.inl ⟨hA, hB⟩⟩
  have finish (x z : ℕ) (hx : 0 < x) (hz : 0 < z) (hxo : Odd x) (hzo : Odd z)
      (ex : x = A ^ 2) (ez : z = 3 * B ^ 2)
      (eq : x ^ 2 + z ^ 2 + 8 = 6 * x * z) (sum : x + z = 4 * y) : s = 0 := by
    have hA : 0 < A := by by_contra! h0; interval_cases A; simp_all
    have hB : 0 < B := by by_contra! h0; interval_cases B; simp_all
    have hAo : Odd A := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (ex ▸ hxo)
    have hBo : Odd B := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp (ez ▸ hzo)).2
    rw [ex, ez] at eq sum
    have eqZ := eq
    zify at eqZ
    have hZ : 9 * ((A:ℤ) ^ 2 - (B:ℤ) ^ 2) ^ 2 = 8 * ((A:ℤ) ^ 4 - 1) := by
      linear_combination eqZ
    obtain ⟨hA1,hB1⟩ := descent (A := (A:ℤ)) (B := (B:ℤ)) (by exact_mod_cast hA)
      (by exact_mod_cast hB) (by exact_mod_cast hAo) (by exact_mod_cast hBo) hZ
    have aa : A = 1 := by exact_mod_cast hA1
    have bb : B = 1 := by exact_mod_cast hB1
    rw [aa, bb] at sum
    have yy : y = 1 := by omega
    rw [yy] at h
    omega
  rcases he with ⟨ex,ez⟩ | ⟨ex,ez⟩
  · exact finish l r hlpos hrpos hlo hro ex ez hrel hsum
  · exact finish r l hrpos hlpos hro hlo ex ez (by nlinarith only [hrel]) (by omega)

/-- The only fourth power of the form 3s²+3s+1 has s = 0. -/
theorem gap_fourth {s y : ℕ} (h : 3 * s ^ 2 + 3 * s + 1 = y ^ 4) : s = 0 :=
  gap_fourth_of_descent zhu_descent h

end Nagell164

namespace Nagell164

private theorem no_quadratic_square {x z : ℕ} (hx : 0 < x) :
    x ^ 2 + x + 1 ≠ z ^ 2 := by
  intro h
  by_cases hz : z ≤ x
  · have := Nat.pow_le_pow_left hz 2
    omega
  · have := Nat.pow_le_pow_left (show x + 1 ≤ z by omega) 2
    nlinarith

private theorem scaled_form {x z : ℕ} (h : x ^ 2 + x + 1 = 3 * z) :
    ∃ s : ℕ, x = 3 * s + 1 ∧ 3*s^2 + 3*s + 1 = z := by
  let s := x / 3
  have hx : x = 3*s ∨ x = 3*s+1 ∨ x = 3*s+2 := by dsimp [s]; omega
  rcases hx with h0 | h1 | h2
  · rw [h0] at h
    ring_nf at h
    omega
  · refine ⟨s, h1, ?_⟩
    rw [h1] at h
    nlinarith
  · rw [h2] at h
    ring_nf at h
    omega

theorem classify_all
    (quartic : ∀ {s y : ℕ}, 3*s^2 + 3*s + 1 = y^4 → s=0)
    (x y m : ℕ) (hm : 3 ≤ m) :
    (x ^ 2 + x + 1 = y ^ m → x = 0 ∨ x = 18) ∧
    (x ^ 2 + x + 1 = 3 * y ^ m → x = 1) := by
  rcases four_or_odd_prime m hm with h4 | ⟨p,hp,ho,hd⟩
  · obtain ⟨k,rfl⟩ := h4
    let u := y ^ k
    have hy : y ^ (4 * k) = u ^ 4 := by simp only [u, ← pow_mul, Nat.mul_comm k 4]
    rw [hy]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact (no_quadratic_square (z := u^2) (by omega : 0<x)
          (by simpa only [← pow_mul] using h)).elim
    · intro h
      obtain ⟨s,hs,he⟩ := scaled_form h
      have := quartic he
      omega
  · obtain ⟨k,rfl⟩ := hd
    let u := y ^ k
    have hy : y ^ (p * k) = u ^ p := by simp only [u, ← pow_mul, Nat.mul_comm k p]
    rw [hy]
    by_cases hp3 : p=3
    · subst p
      constructor
      · intro h
        rcases A227864.CubicField.cube_classification h with h0|h18
        · exact Or.inl h0.1
        · exact Or.inr h18.1
      · intro h
        obtain ⟨s,hs,he⟩ := scaled_form h
        by_contra hn
        exact A208242.ConsecutiveCubes.no_cube (by omega : 0<s) he
    · have hpgt : 3<p := by
        have := hp.two_le
        obtain ⟨t,ht⟩ := ho
        omega
      constructor
      · intro h
        by_cases hx : x=0
        · exact Or.inl hx
        · exact (A208242.NagellQuadratic.no_large_prime (by omega : 0<x) hp hpgt h).elim
      · intro h
        obtain ⟨s,hs,he⟩ := scaled_form h
        by_contra hn
        exact A208242.ConsecutiveCubes.no_large_prime (by omega : 0<s) hp hpgt he

end Nagell164

-- Credit: @tharunekam; the source of the earlier component proofs is recorded above.
private theorem priorMergedNagell : OMA.R_oeis_a323748_R1.H3 := by
  exact Nagell164.classify_all (Nagell164.gap_fourth_of_descent Nagell164.zhu_descent)

/- From OMA #220887, blob 0e9b285c, Fermat–Genocchi descent. -/
namespace FermatDescent

/- ## Section 1: Elementary Modular Arithmetic & Coprime Square-Factorization Lemmas -/

private lemma sq_mod_two (k : ℕ) : k ^ 2 % 2 = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four (k : ℕ) : k ^ 2 % 4 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 2 = 4 * q ^ 2 := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

private lemma sq_mod_eight (k : ℕ) : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
  set q := k / 4
  have hk : k = 4 * q + k % 4 := (Nat.div_add_mod k 4).symm
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · left
    have : k ^ 2 = 8 * (2 * q ^ 2) := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega
  · right; right
    have : k ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hk, h]; ring
    omega

private lemma odd_sq_mod_eight {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
  have h8 := sq_mod_eight k
  have h4 := sq_mod_four k
  simp only [hk, one_ne_zero, ↓reduceIte] at h4
  omega

private lemma pow4_mod_eight (k : ℕ) : k ^ 4 % 8 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4) := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4 + 4 * q ^ 3 + 3 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

/-- If `a` and `b` are coprime and `a * b = k ^ 2`, then both `a` and `b` are squares. -/
lemma coprime_mul_eq_sq {a b k : ℕ} (hcop : a.Coprime b) (h : a * b = k ^ 2) :
    (∃ x : ℕ, a = x ^ 2) ∧ (∃ y : ℕ, b = y ^ 2) := by
  have h1 : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  have h2 : IsUnit (gcd b a) := by
    change IsUnit (Nat.gcd b a)
    rw [hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨x, hx⟩ := exists_associated_pow_of_mul_eq_pow h1 h
  obtain ⟨y, hy⟩ := exists_associated_pow_of_mul_eq_pow h2 (by rw [mul_comm]; exact h)
  rw [associated_iff_eq] at hx hy
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- If `p` is prime, `a.Coprime b`, and `a * b = p * k ^ 2`, then either `a = p * x^2, b = y^2`
or `a = x^2, b = p * y^2`. -/
lemma coprime_mul_eq_prime_mul_sq {p a b k : ℕ} (hp : p.Prime) (hcop : a.Coprime b)
    (h : a * b = p * k ^ 2) :
    (∃ x y : ℕ, a = p * x ^ 2 ∧ b = y ^ 2) ∨ (∃ x y : ℕ, a = x ^ 2 ∧ b = p * y ^ 2) := by
  have hdvd : p ∣ a * b := ⟨k ^ 2, h⟩
  rcases hp.dvd_mul.mp hdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · left
    have h1 : a' * b = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a'.Coprime b := (Nat.coprime_mul_iff_left.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩
  · right
    have h1 : a * b' = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a.Coprime b' := (Nat.coprime_mul_iff_right.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩

/-- Four pairwise coprime numbers whose product is a square are all squares. -/
lemma four_coprime_sq {a b c d k : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = k ^ 2) :
    (∃ x, a = x ^ 2) ∧ (∃ y, b = y ^ 2) ∧ (∃ z, c = z ^ 2) ∧ (∃ w, d = w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq h1 (by linarith)
  obtain ⟨ha, hb⟩ := coprime_mul_eq_sq hab hu
  obtain ⟨hc, hd⟩ := coprime_mul_eq_sq hcd hv
  exact ⟨ha, hb, hc, hd⟩

/-- Four pairwise coprime numbers whose product is `p * k ^ 2` (`p` prime) have exactly one
factor of the form `p * □` and the other three squares. -/
lemma four_coprime_prime_mul_sq {p a b c d k : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = p * k ^ 2) :
    (∃ x y z w, a = p * x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = p * y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = p * z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = p * w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  rcases coprime_mul_eq_prime_mul_sq hp h1 (by linarith) with ⟨u, v, huv1, huv2⟩ | ⟨u, v, huv1, huv2⟩
  · obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := coprime_mul_eq_sq hcd huv2
    rcases coprime_mul_eq_prime_mul_sq hp hab huv1 with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · exact Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hab huv1
    rcases coprime_mul_eq_prime_mul_sq hp hcd huv2 with ⟨z, w, rfl, rfl⟩ | ⟨z, w, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))

/- ## Section 2: Primitive Pythagorean Triple Parameterization over `ℕ` -/

/-- Any primitive Pythagorean triple `X^2 + Y^2 = Z^2` in `ℕ` with `0 < X, 0 < Y` admits
coprime `m > n > 0` of opposite parity such that `Z = m^2 + n^2` and
`X * Y = 2 * m * n * (m - n) * (m + n)`. -/
lemma primitive_pythagorean_nat {X Y Z : ℕ} (hcop : X.Coprime Y) (hX : 0 < X) (hY : 0 < Y)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ (m + n) % 2 = 1 ∧
      Z = m ^ 2 + n ^ 2 ∧ X * Y = 2 * m * n * (m - n) * (m + n) := by
  have hpt : PythagoreanTriple (X : ℤ) (Y : ℤ) (Z : ℤ) := by
    unfold PythagoreanTriple
    simp only [← sq]
    exact_mod_cast hpyth
  have hgcd : Int.gcd (X : ℤ) (Y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  have hclass := hpt.isPrimitiveClassified_of_coprime hgcd
  obtain ⟨mZ, nZ, hm1, hcopZ, hpar⟩ := hclass
  let m := mZ.natAbs
  let n := nZ.natAbs
  have hm_sq : (m : ℤ) ^ 2 = mZ ^ 2 := Int.natAbs_sq mZ
  have hn_sq : (n : ℤ) ^ 2 = nZ ^ 2 := Int.natAbs_sq nZ
  have hZ_eq : Z = m ^ 2 + n ^ 2 := by
    have hZ2 : (Z : ℤ) ^ 2 = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ^ 2 := by
      rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · have : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 = (Z : ℤ) ^ 2 := by exact_mod_cast hpyth
        push_cast; nlinarith only [this, hx, hy, hm_sq, hn_sq]
    have hZ_int : (Z : ℤ) = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) := by nlinarith only [hZ2, Int.natCast_nonneg Z, Int.natCast_nonneg (m ^ 2 + n ^ 2)]
    exact_mod_cast hZ_int
  have hXY : X * Y = 2 * m * n * (m ^ 2 - n ^ 2) ∨ X * Y = 2 * m * n * (n ^ 2 - m ^ 2) := by
    have hprod_abs : X * Y = 2 * m * n * (mZ ^ 2 - nZ ^ 2).natAbs := by
      have hprod : ((X * Y : ℕ) : ℤ) = (mZ ^ 2 - nZ ^ 2) * (2 * mZ * nZ) := by
        rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · push_cast; rw [hx, hy]
        · push_cast; rw [hx, hy]; ring
      have habs := congrArg Int.natAbs hprod
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at habs
      change X * Y = (mZ ^ 2 - nZ ^ 2).natAbs * (2 * m * n) at habs
      linarith only [habs]
    by_cases hmn : n ≤ m
    · left
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = m ^ 2 - n ^ 2 := by
        rw [← hm_sq, ← hn_sq]
        have h1 : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hmn 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
    · right
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = n ^ 2 - m ^ 2 := by
        rw [← hm_sq, ← hn_sq, ← Int.natAbs_neg, neg_sub]
        have hnm : m ≤ n := by omega
        have h1 : ((n ^ 2 - m ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hnm 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
  have hcop_mn : m.Coprime n := by
    simpa [Nat.Coprime, m, n, Int.gcd] using hcopZ
  have hpar_mn : (m + n) % 2 = 1 := by
    have hmod_abs : ∀ z : ℤ, ∀ r : ℕ, z % 2 = (r : ℤ) → z.natAbs % 2 = r % 2 := by
      intro z r hz
      have h1 : ((z.natAbs ^ 2 : ℕ) : ℤ) % 2 = ((r ^ 2 : ℕ) : ℤ) % 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_pow, sq, sq, Int.mul_emod, hz]
      have h2 : z.natAbs ^ 2 % 2 = r ^ 2 % 2 := by exact_mod_cast h1
      rw [sq_mod_two, sq_mod_two] at h2
      exact h2
    rcases hpar with ⟨hm_par, hn_par⟩ | ⟨hm_par, hn_par⟩
    · have := hmod_abs mZ 0 hm_par; have := hmod_abs nZ 1 hn_par; omega
    · have := hmod_abs mZ 1 hm_par; have := hmod_abs nZ 0 hn_par; omega
  rcases hXY with hxy | hxy
  · have hpos : 0 < 2 * m * n * (m ^ 2 - n ^ 2) := by rw [← hxy]; positivity
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : n < m := by
      by_contra h; push Not at h
      have : m ^ 2 - n ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hZ_eq, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring
  · have hpos : 0 < 2 * m * n * (n ^ 2 - m ^ 2) := by rw [← hxy]; positivity
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : m < n := by
      by_contra h; push Not at h
      have : n ^ 2 - m ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨n, m, hm_pos, hlt, hcop_mn.symm, by omega, by linarith, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring

/-- Pairwise coprimality of `m, n, m - n, m + n` when `m.Coprime n`, `n < m`, and `(m + n) % 2 = 1`. -/
lemma coprime_four_of_pyth {m n : ℕ} (hlt : n < m) (hcop : m.Coprime n) (hpar : (m + n) % 2 = 1) :
    m.Coprime (m - n) ∧ m.Coprime (m + n) ∧ n.Coprime (m - n) ∧ n.Coprime (m + n) ∧
    (m - n).Coprime (m + n) := by
  have hm_sub : m.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpn : p ∣ n := by
      have h1 : p ∣ m - (m - n) := Nat.dvd_sub hpm hpms
      rwa [Nat.sub_sub_self (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hm_add : m.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_left] using hcop
  have hn_sub : n.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpm : p ∣ m := by
      have h1 : p ∣ (m - n) + n := dvd_add hpms hpn
      rwa [Nat.sub_add_cancel (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hn_add : n.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_right] using hcop.symm
  have hsub_add : (m - n).Coprime (m + n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ m - n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ m + n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_odd : p ≠ 2 := by rintro rfl; omega
    have hp_2m : p ∣ 2 * m := by
      have : (m - n) + (m + n) = 2 * m := by omega
      rw [← this]; exact dvd_add hp1 hp2
    have hp_2n : p ∣ 2 * n := by
      have : (m + n) - (m - n) = 2 * n := by omega
      rw [← this]; exact Nat.dvd_sub hp2 hp1
    have hpm : p ∣ m := (hp.dvd_mul.mp hp_2m).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hpn : p ∣ n := (hp.dvd_mul.mp hp_2n).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  exact ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩

/- ## Section 3: Helper Mod-8 Contradiction for `r^4 + s^4 = p * a^2` (`p ≡ 5 mod 8`) -/

private lemma no_r4_s4_mod8 {p a b c e : ℕ} (hp5 : p % 8 = 5) (ha_odd : a % 2 = 1)
    (hc_odd : c % 2 = 1) (he_odd : e % 2 = 1) (hcop : c.Coprime e)
    (h1 : c ^ 2 + 2 * b ^ 2 = p * a ^ 2) (h2 : p * a ^ 2 + 2 * b ^ 2 = e ^ 2) : False := by
  have hle : c ≤ e := by nlinarith only [h1, h2]
  let x := (e + c) / 2
  let y := (e - c) / 2
  have hxe : x + y = e := by omega
  have hxc : x = y + c := by omega
  have hxy_mul : x * y = b ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
  have hxy_cop : x.Coprime y := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : q ∣ x := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ y := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqe : q ∣ e := hxe ▸ dvd_add hqx hqy
    have hqc : q ∣ c := by
      have : x - y = c := by omega
      rw [← this]; exact Nat.dvd_sub hqx hqy
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqc hqe)
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hxy_cop hxy_mul
  have hrs_eq : r ^ 4 + s ^ 4 = p * a ^ 2 := by
    have hsum : x ^ 2 + y ^ 2 = p * a ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
    rw [hr, hs] at hsum
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  have hrs_par : (r + s) % 2 = 1 := by
    have hre : r ^ 2 + s ^ 2 = e := by omega
    have := sq_mod_two r
    have := sq_mod_two s
    omega
  have hlhs : (r ^ 4 + s ^ 4) % 8 = 1 := by
    have h1' := pow4_mod_eight r
    have h2' := pow4_mod_eight s
    have hr_c : r ^ 4 % 8 = if r % 2 = 0 then 0 else 1 := h1'
    have hs_c : s ^ 4 % 8 = if s % 2 = 0 then 0 else 1 := h2'
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [hr, hs] at hr_c hs_c <;> omega
  have hrhs : (p * a ^ 2) % 8 = 5 := by
    rw [Nat.mul_mod, hp5, odd_sq_mod_eight ha_odd]
  rw [hrs_eq] at hlhs
  omega

/- ## Section 4: Main Fermat–Genocchi Infinite Descent Theorem -/

/-- For `d ∈ {1, 2}`, `d = p` (prime `p ≡ 3 mod 8`), or `d = 2 * p` (prime `p ≡ 5 mod 8`),
there are no `u, v, w, z : ℕ` with `0 < w`, `z.Coprime w`, `u^2 + d * w^2 = z^2`, and
`z^2 + d * w^2 = v^2`. -/
theorem no_congruent_squares {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ (d.Prime ∧ d % 8 = 3) ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ d = 2 * p) :
    ∀ z u v w : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False := by
  have hd_sf : ¬ 4 ∣ d := by
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · decide
    · decide
    · omega
    · omega
  have hd_pos : 0 < d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, _, rfl⟩
    · omega
    · omega
    · exact hp.pos
    · exact Nat.mul_pos (by omega) hp.pos
  have hd_sqfree : Squarefree d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, hp8, rfl⟩
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact hp.squarefree
    · rw [Nat.squarefree_mul (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by omega) h; omega))]
      exact ⟨Nat.prime_two.squarefree, hp.squarefree⟩
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro u v w hw hcop hu hv
    have hz_pos : 0 < z := by nlinarith only [hu, hw, hd_pos]
    have hz_odd : z % 2 = 1 := by
      by_contra hze
      have hz0 : z % 2 = 0 := by omega
      have hz4 : z ^ 2 % 4 = 0 := by simpa [hz0] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4
        have h4dw : 4 ∣ d * w ^ 2 := by omega
        have h2w : 2 ∣ w := by
          by_contra hw2
          have hw1 : w % 2 = 1 := by omega
          have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
          have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
          omega
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (by omega) h2w)
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv1, one_ne_zero, ↓reduceIte] at hu4 hv4; omega
    have huv_odd : u % 2 = 1 ∧ v % 2 = 1 := by
      have hz4 : z ^ 2 % 4 = 1 := by simpa [hz_odd] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4; omega
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · exact ⟨hu1, hv1⟩
    have hw_even : 2 ∣ w := by
      have hu8 : u ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.1
      have hv8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.2
      have h4dw : 4 ∣ d * w ^ 2 := by omega
      by_contra hw2
      have hw1 : w % 2 = 1 := by omega
      have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
      have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
      omega
    have huv_lt : u < v := by nlinarith only [hu, hv, hw, hd_pos]
    let X := (v + u) / 2
    let Y := (v - u) / 2
    have hXv : X + Y = v := by omega
    have hXu : X = Y + u := by omega
    have hX_pos : 0 < X := by omega
    have hY_pos : 0 < Y := by omega
    have hpyth : X ^ 2 + Y ^ 2 = z ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_eq : 2 * X * Y = d * w ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_cop : X.Coprime Y := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqX : q ∣ X := hqd.trans (Nat.gcd_dvd_left _ _)
      have hqY : q ∣ Y := hqd.trans (Nat.gcd_dvd_right _ _)
      have hqz2 : q ∣ z ^ 2 := by rw [← hpyth]; exact dvd_add (dvd_pow hqX (by omega)) (dvd_pow hqY (by omega))
      have hqz : q ∣ z := hq.dvd_of_dvd_pow hqz2
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have hq2_dw : q ^ 2 ∣ d * w ^ 2 := by
        rw [← hXY_eq, sq]
        have : 2 * X * Y = 2 * (X * Y) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hqX hqY) 2
      have hqw : q ∣ w := by
        by_contra hnqw
        have hcop_qw : (q ^ 2).Coprime (w ^ 2) := (hq.coprime_iff_not_dvd.mpr hnqw).pow 2 2
        have hq2d : q ^ 2 ∣ d := hcop_qw.dvd_of_dvd_mul_right hq2_dw
        exact hq.not_isUnit (hd_sqfree q (by simpa [sq] using hq2d))
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqz hqw)
    obtain ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hz_eq, hXY_mn⟩ :=
      primitive_pythagorean_nat hXY_cop hX_pos hY_pos hpyth
    obtain ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩ := coprime_four_of_pyth hlt hcop_mn hpar_mn
    let W := w / 2
    have h2W : 2 * W = w := by obtain ⟨k, hk⟩ := hw_even; omega
    have hW_pos : 0 < W := by omega
    have h4eq : m * n * (m - n) * (m + n) = d * W ^ 2 := by
      have h1 : 2 * X * Y = 4 * (m * n * (m - n) * (m + n)) := by
        rw [show 2 * X * Y = 2 * (X * Y) by ring, hXY_mn]; ring
      have h2 : d * w ^ 2 = 4 * (d * W ^ 2) := by
        rw [← h2W]; ring
      omega
    have hsub_odd : (m - n) % 2 = 1 := by omega
    have hadd_odd : (m + n) % 2 = 1 := hpar_mn
    have hcop_sq : ∀ {x y : ℕ}, (x ^ 2).Coprime (y ^ 2) → x.Coprime y := fun h =>
      (Nat.coprime_pow_left_iff (by omega) _ _).mp ((Nat.coprime_pow_right_iff (by omega) _ _).mp h)
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · -- Case 1: `d = 1`
      rw [one_mul] at h4eq
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩⟩ :=
        four_coprime_sq hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq
      have ha_lt : a < z := by
        have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
        have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
        have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
      have hab_cop : a.Coprime b := hcop_sq (ha ▸ hb ▸ hcop_mn)
      exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
    · -- Case 2: `d = 2`
      rcases four_coprime_prime_mul_sq Nat.prime_two hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
        have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
        omega
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · omega
      · omega
    · -- Case 3: `d = p` prime, `p ≡ 3 (mod 8)`
      have hd2 : d % 2 = 1 := by omega
      rcases four_coprime_prime_mul_sq hp hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha4 := sq_mod_four a
        have hd4 : d % 4 = 3 := by omega
        have hda4 : (d * a ^ 2) % 4 = 1 := by omega
        rw [Nat.mul_mod, hd4] at hda4
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
          (simp [h] at ha4; rw [ha4] at hda4; omega)
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · have hc1 : c % 2 = 1 := by
          have : (d * c ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hdc8 : (d * c ^ 2) % 8 = 3 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha8 := sq_mod_eight a
        have hb8 := sq_mod_eight b
        omega
      · have he1 : e % 2 = 1 := by
          have : (d * e ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have hde4 : (d * e ^ 2) % 4 = 3 := by
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          rw [Nat.mul_mod, he4]; omega
        have ha4 := sq_mod_four a
        have hb4 := sq_mod_four b
        have ha_cases : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] at ha4 <;> omega
        have hb_cases : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] at hb4 <;> omega
        omega
    · -- Case 4: `d = 2 * p`, `p` prime, `p ≡ 5 (mod 8)`
      have hp2 : p % 2 = 1 := by omega
      by_cases hm_even : m % 2 = 0
      · let m' := m / 2
        have hm2 : m = 2 * m' := by omega
        have h4eq' : m' * n * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m' * n * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hm2]; ring
          omega
        have hcop_m'n : m'.Coprime n := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hcop_mn
        have hcop_m's : m'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_sub
        have hcop_m'a : m'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_add
        rcases four_coprime_prime_mul_sq hp hcop_m'n hcop_m's hcop_m'a hn_sub hn_add hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
          have ha8 := sq_mod_eight a
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have ha8 := sq_mod_eight a
          omega
      · let n' := n / 2
        have hn2 : n = 2 * n' := by omega
        have h4eq' : m * n' * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m * n' * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hn2]; ring
          omega
        have hcop_mn' : m.Coprime n' := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop_mn
        have hcop_n's : n'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_sub
        have hcop_n'a : n'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_add
        rcases four_coprime_prime_mul_sq hp hcop_mn' hm_sub hm_add hcop_n's hcop_n'a hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have ha1 : a % 2 = 1 := by
            have : (p * a ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hce_cop : c.Coprime e := hcop_sq (hc ▸ he ▸ hsub_add)
          exact no_r4_s4_mod8 (b := b) hp8 ha1 hc1 he1 hce_cop (by omega) (by omega)
        · have ha_lt : a < z := by
            have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
            have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
            have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
          have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
          have hab_cop : a.Coprime b :=
            hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn')).2
          exact ih a ha_lt c e b hb_pos hab_cop (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have hb8 := sq_mod_eight b
          omega
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have hb8 := sq_mod_eight b
          omega

end FermatDescent

namespace ECToSquares

/-- If the square of a rational number `q` equals an integer `n`, then `q.den = 1`. -/
lemma rat_den_eq_one_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) : q.den = 1 := by
  have h1 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have h2 : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨n * q.den, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have hnat : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hnat)
  have hcop2 : IsCoprime (q.den : ℤ) (q.num ^ 2) := hcop.pow_right
  have hu : IsUnit (q.den : ℤ) := isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hnat_u : q.den = 1 := by
    have := Int.natAbs_eq_iff.mp (Int.isUnit_iff_natAbs_eq.mp hu)
    omega
  exact hnat_u

/-- If `q ^ 2 = (n : ℚ)` for `n : ℕ`, then `q.num.natAbs ^ 2 = n`. -/
lemma rat_num_natAbs_sq_eq_of_sq_eq_nat {q : ℚ} {n : ℕ} (h : q ^ 2 = (n : ℚ)) :
    q.num.natAbs ^ 2 = n := by
  have hden : q.den = 1 := rat_den_eq_one_of_sq_eq_int (n := (n : ℤ)) (by simpa using h)
  have hq : q = (q.num : ℚ) := by
    rw [← Rat.num_div_den q, hden]
    simp
  rw [hq] at h
  have hz : q.num ^ 2 = (n : ℤ) := by exact_mod_cast h
  have hnat : (q.num.natAbs : ℤ) ^ 2 = (n : ℤ) := by
    rw [Int.natAbs_sq, hz]
  exact_mod_cast hnat

/-- The coordinate portion of the Fermat–Genocchi bridge from OMA PR 220887. -/
theorem affine_contradiction (d : ℕ)
    (hno : ∀ u v w z : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False)
    (x y : ℚ) (hy0 : y ≠ 0) (hy2 : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x) : False := by
  let r : ℚ := (x ^ 2 + (d : ℚ) ^ 2) / (2 * y)
  let s : ℚ := (x ^ 2 - 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
  let t : ℚ := (x ^ 2 + 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
  have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
  have hrs : r ^ 2 - (d : ℚ) = s ^ 2 := by
    dsimp only [r, s]
    field_simp [h2y]
    linear_combination -4 * (d : ℚ) * hy2
  have hrt : r ^ 2 + (d : ℚ) = t ^ 2 := by
    dsimp only [r, t]
    field_simp [h2y]
    linear_combination 4 * (d : ℚ) * hy2
  let w : ℕ := r.den
  let z : ℕ := r.num.natAbs
  have hw_pos : 0 < w := r.pos
  have hzw_cop : z.Coprime w := r.reduced
  have hrw_sq : (r * (w : ℚ)) ^ 2 = (z : ℚ) ^ 2 := by
    have h1 : r * (w : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    rw [h1]
    have hz : ((z ^ 2 : ℕ) : ℤ) = r.num ^ 2 := Int.natAbs_sq r.num
    have hzQ : ((z ^ 2 : ℕ) : ℚ) = (r.num : ℚ) ^ 2 := by exact_mod_cast hz
    push_cast at hzQ
    exact hzQ.symm
  have hsw_sq : (s * (w : ℚ)) ^ 2 = ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
    rw [mul_pow, ← hrs, sub_mul, ← mul_pow, hrw_sq]
    push_cast
    ring
  have htw_sq : (t * (w : ℚ)) ^ 2 = ((z ^ 2 + d * w ^ 2 : ℕ) : ℚ) := by
    rw [mul_pow, ← hrt, add_mul, ← mul_pow, hrw_sq]
    push_cast
    ring
  have hdw_le_z : d * w ^ 2 ≤ z ^ 2 := by
    have hnn : (0 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
      rw [← hsw_sq]; positivity
    have hleQ : ((d * w ^ 2 : ℕ) : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := sub_nonneg.mp hnn
    exact_mod_cast hleQ
  have hsw_sq_nat : (s * (w : ℚ)) ^ 2 = ((z ^ 2 - d * w ^ 2 : ℕ) : ℚ) := by
    rw [hsw_sq, Nat.cast_sub hdw_le_z]
  let u : ℕ := (s * (w : ℚ)).num.natAbs
  let v : ℕ := (t * (w : ℚ)).num.natAbs
  have hu_eq : u ^ 2 = z ^ 2 - d * w ^ 2 :=
    rat_num_natAbs_sq_eq_of_sq_eq_nat hsw_sq_nat
  have hv_eq : v ^ 2 = z ^ 2 + d * w ^ 2 :=
    rat_num_natAbs_sq_eq_of_sq_eq_nat htw_sq
  exact hno u v w z hw_pos hzw_cop (by omega) hv_eq.symm

theorem quartic_no_square (w p : ℕ) (hw : 2 ≤ w) (hp : 0 < p) :
    w ^ 4 + 1 ≠ 2 * p ^ 2 := by
  intro h
  have he : (w : ℚ) ^ 4 + 1 = 2 * (p : ℚ) ^ 2 := by exact_mod_cast h
  have hw' : (2 : ℚ) ≤ w := by exact_mod_cast hw
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hw0 : (w : ℚ) ≠ 0 := by linarith
  let x : ℚ := (p / (w : ℚ)) ^ 2
  let y : ℚ := p * ((w : ℚ) ^ 4 - 1) / (2 * (w : ℚ) ^ 3)
  have hy : 0 < y := by
    have hw4 : (1 : ℚ) < w ^ 4 := by exact one_lt_pow₀ (by linarith : (1 : ℚ) < w) (by decide)
    dsimp [y]
    positivity
  apply affine_contradiction 1 (fun u v w z => FermatDescent.no_congruent_squares (Or.inl rfl) z u v w)
    x y hy.ne'
  dsimp [x,y]
  push_cast
  field_simp
  linear_combination ((w : ℚ)^4 + 1 + 2*(p : ℚ)^2) * he

end ECToSquares

namespace SmoothPrimitiveDivisors

/-- An affine point of the curve with Cremona label 1296f2. -/
def OnCurve (X Y : ℚ) : Prop := Y ^ 2 = X ^ 3 - 81 * X + 243

theorem ninth_cyclotomic_to_curve (x p : ℚ) (hx : x ≠ 1)
    (h : x ^ 6 + x ^ 3 + 1 = 3 * p ^ 2) :
    OnCurve (9 + 9 * x / (x - 1) ^ 2) (27 * p / (x - 1) ^ 3) := by
  unfold OnCurve
  have hd : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  nlinarith [h]

theorem exclude_ninth_square (noPoint : ∀ X Y : ℚ, ¬ OnCurve X Y)
    (x p : ℤ) (hx : x ≠ 1) : x ^ 6 + x ^ 3 + 1 ≠ 3 * p ^ 2 := by
  intro eqn
  exact noPoint _ _ (ninth_cyclotomic_to_curve (x : ℚ) (p : ℚ)
    (by exact_mod_cast hx) (by exact_mod_cast eqn))

end SmoothPrimitiveDivisors

namespace SmoothPrimitiveDivisors
open OMA.S_oeis_a323748
open OMA.R_oeis_a323748_R1_H4_R1 (peel)

theorem smooth_shape (k : ℕ) (hk : 0 < k) (h : ∀ q : ℕ, q.Prime → q ∣ k → q ≤ 3) :
    ∃ a b : ℕ, k = 2 ^ a * 3 ^ b := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k = 1
    · exact ⟨0, 0, by simpa using one⟩
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨u,hu⟩ := hd
    have qu := h q hq ⟨u,hu⟩
    have up : 0 < u := Nat.pos_of_ne_zero (by intro hz; simp [hu,hz] at hk)
    have lt : u < k := hu ▸ lt_mul_of_one_lt_left up hq.one_lt
    obtain ⟨a,b,ab⟩ := ih u lt up (fun p pp pd => h p pp (pd.trans (hu ▸ dvd_mul_left u q)))
    have low := hq.two_le
    rcases (show q = 2 ∨ q = 3 by omega) with rfl | rfl
    · exact ⟨a+1,b,by rw [hu,ab]; ring⟩
    · exact ⟨a,b+1,by rw [hu,ab]; ring⟩

theorem peel_powers (q a v n : ℕ) (hq : q.Prime) (hv : 0 < v) :
    T n (q ^ a * (q * v)) = T (n ^ (q ^ a)) (q * v) := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    have eqn : q ^ (a+1) * (q*v) = q * (q * (q^a*v)) := by ring
    rw [eqn, peel _ _ _ hq (Nat.mul_pos (pow_pos hq.pos _) hv)]
    rw [show q*(q^a*v)=q^a*(q*v) by ring, ih, ← pow_mul, pow_succ']

end SmoothPrimitiveDivisors

namespace SmoothPrimitiveDivisors
open OMA.S_oeis_a323748
open OMA.R_oeis_a323748_R1 (T_four_a T_four_b T_three_a T_three_b T_six)

theorem dyadic_base (h₁ : OMA.R_oeis_a323748_R1.H1) (h₂ : OMA.R_oeis_a323748_R1.H2)
    (w p e : ℕ) (hw : 2 ≤ w) (hp : p.Prime) (he : 2 ≤ e) : T (w^2) 4 ≠ p^e := by
  have hww : 2 ≤ w^2 := by nlinarith
  intro h
  rcases Nat.mod_two_eq_zero_or_one (w^2) with hmod|hmod
  · rw [T_four_a _ hww hmod] at h
    have := h₁ _ _ _ he h
    omega
  · have eqn := T_four_b _ hww hmod
    rw [h] at eqn
    by_cases e2 : e = 2
    · subst e
      exact ECToSquares.quartic_no_square w p hw hp.pos (by nlinarith)
    · rcases h₂ _ _ _ (by omega) eqn.symm with h1 | h239
      · omega
      · by_cases wsmall : w ≤ 15
        · have := Nat.pow_le_pow_left wsmall 2
          omega
        · have := Nat.pow_le_pow_left (show 16 ≤ w by omega) 2
          omega

theorem square_straddle (x p : ℕ) (hx : 0 < x) : x^2+x+1 ≠ p^2 := by
  intro h
  rcases Nat.lt_or_ge x p with hlt|hle
  · have := Nat.pow_le_pow_left hlt 2
    nlinarith
  · have := Nat.pow_le_pow_left hle 2
    nlinarith

theorem cube_not_18_or_19 (w : ℕ) : w^3 ≠ 18 ∧ w^3 ≠ 19 := by
  by_cases small : w ≤ 2
  · have := Nat.pow_le_pow_left small 3
    omega
  · have := Nat.pow_le_pow_left (show 3 ≤ w by omega) 3
    omega

theorem cubic_base (h₃ : OMA.R_oeis_a323748_R1.H3) (hcurve : ∀ X Y : ℚ, ¬ OnCurve X Y)
    (w p e : ℕ) (hw : 2 ≤ w) (he : 2 ≤ e) : T (w^3) 3 ≠ p^e ∧ T (w^3) 6 ≠ p^e := by
  have hw3 : 8 ≤ w^3 := Nat.pow_le_pow_left hw 3
  have hcube := cube_not_18_or_19 w
  have pcase (x : ℕ) (hx : 2 ≤ x) (hx18 : x ≠ 18) (s : ℤ) (hs : s ≠ 1)
      (hid : (x : ℤ)^2 + x + 1 = s^6+s^3+1) :
      x^2+x+1 ≠ p^e ∧ x^2+x+1 ≠ 3*p^e := by
    by_cases e2 : e = 2
    · subst e
      refine ⟨square_straddle x p (by omega), ?_⟩
      intro eqn
      apply exclude_ninth_square hcurve s p hs
      rw [←hid]
      exact_mod_cast eqn
    · obtain ⟨lhs,rhs⟩ := h₃ x p e (by omega)
      exact ⟨fun h => by rcases lhs h with h | h <;> omega, fun h => by have := rhs h; omega⟩
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := pcase (w^3) (by omega) hcube.1 w (by exact_mod_cast (show w≠1 by omega)) (by push_cast; ring)
    by_cases hm : w^3 % 3 = 1
    · exact hb (by rw [←T_three_b _ (by omega) hm,h])
    · exact ha (by rw [←T_three_a _ (by omega) hm,h])
  · intro h
    obtain ⟨x,eqx⟩ : ∃ x, w^3 = x+1 := ⟨w^3-1,by omega⟩
    have hcast : (w : ℤ)^3 = (x : ℤ)+1 := by exact_mod_cast eqx
    have hdiv : ∀ d : ℕ, d ∣ 6*1 → d < 6*1 → d ∣ 3*1 ∨ d ∣ 2*1 := by
      intro d hd hlt
      norm_num at hlt
      interval_cases d <;> norm_num at *
    have hb := T_six (w^3) 1 x (by omega) (by decide) (by simpa using eqx) hdiv
    simp only [Nat.mul_one] at hb
    obtain ⟨ha,hb'⟩ := pcase x (by omega) (by omega) (-(w : ℤ)) (by omega)
      (by linear_combination -((w : ℤ)^3 + x) * hcast)
    by_cases hm : x % 3 = 1
    · exact hb' (by rw [←hb.2 hm,h])
    · exact ha (by rw [←hb.1 hm,h])

end SmoothPrimitiveDivisors

namespace SmoothPrimitiveDivisors
open OMA.S_oeis_a323748

/-- Every dyadic column beyond 4 is free of nontrivial prime powers. -/
theorem dyadic_columns (a n p e : ℕ) (hn : 2 ≤ n) (hp : p.Prime) (he : 2 ≤ e) :
    T n (2^(a+3)) ≠ p^e := by
  have h := peel_powers 2 (a+1) 2 n Nat.prime_two (by decide)
  rw [show (2:ℕ)^(a+1)*(2*2) = 2^(a+3) by ring,show 2*2=4 by decide,
      show n^(2^(a+1))=(n^(2^a))^2 by rw [←pow_mul,pow_succ]] at h
  rw [h]
  exact dyadic_base priorMergedLebesgue priorMergedStormer _ p e
    (hn.trans (Nat.le_self_pow (by positivity) n)) hp he

/-- Multiples of 9 with odd part a power of three reduce to the two signs of the same equation. -/
theorem ternary_columns (noPoint : ∀ X Y : ℚ, ¬ OnCurve X Y)
    (b n p e : ℕ) (hn : 2 ≤ n) (he : 2 ≤ e) :
    T n (3^(b+2)) ≠ p^e ∧ T n (2*3^(b+2)) ≠ p^e := by
  have h₃ := peel_powers 3 (b+1) 1 n Nat.prime_three (by decide)
  have h₆ := peel_powers 3 (b+1) 2 n Nat.prime_three (by decide)
  have hn' : n^(3^(b+1)) = (n^(3^b))^3 := by rw [←pow_mul,pow_succ]
  rw [show (3:ℕ)^(b+1)*(3*1) = 3^(b+2) by ring,show 3*1=3 by decide,hn'] at h₃
  rw [show (3:ℕ)^(b+1)*(3*2) = 2*3^(b+2) by ring,show 3*2=6 by decide,hn'] at h₆
  rw [h₃,h₆]
  exact cubic_base priorMergedNagell noPoint _ p e
    (hn.trans (Nat.le_self_pow (by positivity) n)) he

theorem host_of_curve (noPoint : ∀ X Y : ℚ, ¬ OnCurve X Y) :
    OMA.R_oeis_a323748_R1_H4_R1.H2 := by
  intro n k p e hn hk hp he ht k3 k4 k6 exc hs
  exfalso
  obtain ⟨a,b,ab⟩ := smooth_shape k (by omega) hs
  cases b with
  | zero =>
    simp only [pow_zero,mul_one] at ab
    have al : 3 ≤ a := by
      by_contra! ha
      interval_cases a <;> norm_num at ab <;> omega
    obtain ⟨u,ua⟩ : ∃ u, a=u+3 := ⟨a-3,by omega⟩
    exact dyadic_columns u n p e hn hp he (by simpa only [ab,ua] using ht)
  | succ b =>
    have small : a ≤ 1 := by
      by_contra! h
      exact exc ⟨a,b+1,by omega,by omega,ab⟩
    cases b with
    | zero => interval_cases a <;> norm_num at ab <;> omega
    | succ b =>
      obtain ⟨h₃,h₆⟩ := ternary_columns noPoint b n p e hn he
      interval_cases a
      · exact h₃ (by simpa [ab] using ht)
      · exact h₆ (by simpa [ab] using ht)

end SmoothPrimitiveDivisors

namespace ThreeDescent

private theorem three_not_square (z : ℤ) : (3 : ℤ) ≠ z * z := by
  by_cases h : -1 ≤ z ∧ z ≤ 1
  · obtain ⟨a,b⟩ := h
    interval_cases z <;> decide
  · push Not at h
    rcases le_or_gt z (-2) with h1 | h1
    · nlinarith [mul_nonneg (show 0 ≤ -2-z by omega) (show 0 ≤ -2-z by omega)]
    · have : 2 ≤ z := by omega
      nlinarith [sq_nonneg (z-2)]

private theorem norm_ne_zero {w : Zsqrtd 3} (hw : w ≠ 0) : w.norm ≠ 0 :=
  fun h => hw ((Zsqrtd.norm_eq_zero three_not_square _).mp h)

private def quotient (x y : Zsqrtd 3) : Zsqrtd 3 :=
  ⟨round ((x * star y).re / (y.norm : ℚ)), round ((x * star y).im / (y.norm : ℚ))⟩

private theorem remainder_lt (x y : Zsqrtd 3) (hy : y ≠ 0) :
    (x - y * quotient x y).norm.natAbs < y.norm.natAbs := by
  let n : ℚ := y.norm
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast norm_ne_zero hy
  let u : ℚ := (x * star y).re / n
  let v : ℚ := (x * star y).im / n
  have hu := abs_sub_round u
  have hv := abs_sub_round v
  have hu' : (u - round u)^2 ≤ 1/4 := by
    have : |u - round u| ^ 2 ≤ (1/2:ℚ)^2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rwa [sq_abs,show (1/2:ℚ)^2=1/4 by norm_num] at this
  have hv' : (v - round v)^2 ≤ 1/4 := by
    have : |v - round v| ^ 2 ≤ (1/2:ℚ)^2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rwa [sq_abs,show (1/2:ℚ)^2=1/4 by norm_num] at this
  have diff : |(u-round u)^2 - 3*(v-round v)^2| < 1 := by
    apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg (u-round u),sq_nonneg (v-round v)]
  let r := x - y * quotient x y
  have rid : r * star y = x * star y - (y.norm : Zsqrtd 3) * quotient x y := by
    rw [Zsqrtd.norm_eq_mul_conj]
    dsimp [r]
    ring
  have nm := congrArg Zsqrtd.norm rid
  rw [Zsqrtd.norm_mul,Zsqrtd.norm_conj] at nm
  simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_smul,Zsqrtd.im_smul] at nm
  change r.norm * y.norm = _ at nm
  have rat : (r.norm : ℚ) / n = (u-round u)^2 - 3*(v-round v)^2 := by
    have eqn : (r.norm : ℚ) * n =
        (((x*star y).re:ℚ) - n * round u)^2 - 3*(((x*star y).im:ℚ) - n * round v)^2 := by
      have eqZ : r.norm * y.norm =
          ((x*star y).re - y.norm * round u)^2 -
          3*((x*star y).im - y.norm * round v)^2 := by
        convert nm using 1 <;> dsimp [Zsqrtd.norm, quotient, u, v, n] <;> ring
      dsimp only [n]
      exact_mod_cast eqZ
    change (r.norm : ℚ)/n = (((x*star y).re:ℚ)/n-round u)^2 -
      3*(((x*star y).im:ℚ)/n-round v)^2
    field_simp
    linear_combination eqn
  rw [←rat, abs_div] at diff
  have hnorm := (div_lt_one (abs_pos.mpr hn)).mp diff
  change r.norm.natAbs < y.norm.natAbs
  dsimp only [n] at hnorm
  have hZ : |r.norm| < |y.norm| := by exact_mod_cast hnorm
  have hCast : (r.norm.natAbs : ℤ) < (y.norm.natAbs : ℤ) := by simpa using hZ
  exact_mod_cast hCast

noncomputable instance euclideanThree : EuclideanDomain (Zsqrtd 3) :=
  { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := quotient
    remainder := fun x y => x - y * quotient x y
    quotient_zero := by intro a; simp [quotient]; rfl
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := remainder_lt
    mul_left_not_lt := by
      intro a b hb
      change ¬ (a*b).norm.natAbs < a.norm.natAbs
      rw [Zsqrtd.norm_mul,Int.natAbs_mul]
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne_zero hb))) }

end ThreeDescent

namespace ThreeDescent

theorem coprime_cube_factor {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    (a b : R) (A C : ℤ) (hc : IsCoprime A C)
    (hn : a*b = (A : R)^3) (hd : (a-b)^2 = (C : R)) :
    ∃ z : R, Associated (z^3) a := by
  apply exists_associated_pow_of_mul_eq_pow _ hn
  have hZ : IsCoprime (A^3) C := hc.pow_left
  have hab : IsCoprime ((A:R)^3) (C:R) := by
    simpa using hZ.map (Int.castRingHom R)
  apply hab.isUnit_of_dvd'
  · rw [←hn]
    exact dvd_mul_of_dvd_left (gcd_dvd_left a b) _
  · rw [←hd]
    exact (dvd_sub (gcd_dvd_left a b) (gcd_dvd_right a b)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))

theorem coord_cube_norm {d : ℤ} (z : Zsqrtd d) :
    (z^3).norm = z.norm^3 := map_pow Zsqrtd.normMonoidHom z 3

theorem gaussian_unit_cube (u : GaussianIntˣ) : ∃ v : GaussianInt, v^3 = u := by
  have hn := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ) ≤ 0 by decide) _).mpr u.isUnit
  have norm : (u:GaussianInt).re ^ 2 + (u:GaussianInt).im ^ 2 = 1 := by simpa [Zsqrtd.norm,sq] using hn
  have hr : -1 ≤ (u:GaussianInt).re ∧ (u:GaussianInt).re ≤ 1 := by constructor <;> nlinarith
  have hi : -1 ≤ (u:GaussianInt).im ∧ (u:GaussianInt).im ≤ 1 := by constructor <;> nlinarith
  refine ⟨star (u:GaussianInt),?_⟩
  obtain ⟨a,b⟩ := hr
  obtain ⟨c,d⟩ := hi
  ext <;> simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;>
    interval_cases h₁ : (u:GaussianInt).re <;>
      interval_cases h₂ : (u:GaussianInt).im <;> simp_all

end ThreeDescent

namespace ThreeDescent
private def eps : Zsqrtd 3 := ⟨2,1⟩

private theorem units_mod_cube (u : (Zsqrtd 3)ˣ) :
    ∃ k : ℕ, k < 3 ∧ ∃ w : Zsqrtd 3, (u : Zsqrtd 3) = eps^k * w^3 := by
  let E : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)
  have ef : Pell.IsFundamental E := ⟨by decide,by decide,fun {b} hb => by change 2 ≤ b.x; omega⟩
  have norm := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit)
  have hn : (u : Zsqrtd 3).norm = 1 := by
    rcases norm with h|h
    · exact h
    · have hn := congrArg (Int.castRingHom (ZMod 3)) h
      have bad : ∀ t : ZMod 3, t*t ≠ -1 := by decide
      exact False.elim (bad ((u:Zsqrtd 3).re : ZMod 3) (by simpa [Zsqrtd.norm_def,show (3:ZMod 3)=0 by decide] using hn))
  let U : Pell.Solution₁ 3 := ⟨u, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hn⟩
  obtain ⟨n,hu⟩ := ef.eq_zpow_or_neg_zpow U
  let k := (n%3).toNat
  have hk : (k:ℤ) = n%3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  refine ⟨k,by omega,?_⟩
  have heq : E ^ n = E ^ k * (E ^ (n/3))^3 := by
    rw [←zpow_natCast E k,←zpow_natCast (E^(n/3)) 3,←zpow_mul,←zpow_add]
    congr 1
    omega
  let W : Zsqrtd 3 := (E^(n/3) : Pell.Solution₁ 3)
  have lifted : ((E^n : Pell.Solution₁ 3) : Zsqrtd 3) = eps^k*W^3 := by
    rw [heq]
    exact_mod_cast (rfl : (((E^k*(E^(n/3))^3 : Pell.Solution₁ 3)) : Zsqrtd 3) = _)
  rcases hu with hu|hu
  · exact ⟨W, (congrArg (fun t : Pell.Solution₁ 3 => (t : Zsqrtd 3)) hu).trans lifted⟩
  · refine ⟨-W,?_⟩
    have h : (u : Zsqrtd 3) = -((E^n : Pell.Solution₁ 3) : Zsqrtd 3) :=
      congrArg (fun t : Pell.Solution₁ 3 => (t : Zsqrtd 3)) hu
    rw [h,lifted]; ring

theorem untwist_three {a z : Zsqrtd 3} (assn : Associated (z^3) a)
    (hi : (3:ℤ) ∣ a.im) (hr : ¬(3:ℤ) ∣ a.re) : ∃ w : Zsqrtd 3, w^3 = a := by
  obtain ⟨u,hu⟩ := assn
  obtain ⟨k,hk,w,hw⟩ := units_mod_cube u
  rw [hw] at hu
  let t := w*z
  have eqn : a = eps^k*t^3 := by rw [←hu]; dsimp [t]; ring
  interval_cases k
  · exact ⟨t,by simpa using eqn.symm⟩
  · rw [eqn] at hr hi
    obtain ⟨v,hv⟩ := hi
    apply False.elim ∘ hr
    refine ⟨2*v - t.re^2*t.im - t.im^3,?_⟩
    simp [pow_succ,eps,Zsqrtd.im_mul,Zsqrtd.re_mul] at hv ⊢
    linarith only [hv]
  · rw [eqn] at hr hi
    obtain ⟨v,hv⟩ := hi
    apply False.elim ∘ hr
    have h : (eps^2*t^3).re - (eps^2*t^3).im =
        3 * (t.re^3 + 9*t.re*t.im^2 + 5*t.re^2*t.im + 5*t.im^3) := by
      simp [pow_succ,eps,Zsqrtd.im_mul,Zsqrtd.re_mul]
      ring
    exact ⟨v+(t.re^3 + 9*t.re*t.im^2 + 5*t.re^2*t.im + 5*t.im^3),by linarith⟩

end ThreeDescent

namespace ThreeDescent

/-- Primitive integral coordinates for the monic equation used on both sides of descent. -/
theorem normalized_coordinates (a b d : ℤ) (x y : ℚ)
    (eqn : y ^ 2 = x ^ 3 + d * (a*x+b)^2) :
    ∃ A B : ℤ, ∃ D : ℕ, 0 < D ∧ IsCoprime A (D : ℤ) ∧
      x = A / (D : ℚ)^2 ∧ y = B / (D : ℚ)^3 ∧
      B^2 = A^3 + d*(D : ℤ)^2*(a*A+b*(D : ℤ)^2)^2 := by
  let A := x.num
  let C : ℤ := x.den
  have hc : 0 < C := by dsimp [C]; exact_mod_cast x.pos
  have cop : IsCoprime A C := Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,C] using x.reduced)
  let F := A^3 + C*(d*(a*A+b*C)^2)
  have hcop : IsCoprime F (C^3) := (cop.pow_left.add_mul_left_left _).pow_right
  have hx : (A : ℚ) / C = x := by simpa [A,C] using x.num_div_den
  have hcQ : (C : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hf : y^2 = (F : ℚ) / ((C^3 : ℤ) : ℚ) := by
    rw [eqn,←hx]
    dsimp only [F]; push_cast; field_simp <;> ring
  have hyden := congrArg Rat.den hf
  have hval := Rat.den_div_eq_of_coprime (pow_pos hc 3) (Int.isCoprime_iff_nat_coprime.mp hcop)
  rw [Rat.den_pow] at hyden
  have hd : y.den^2 = x.den^3 := by
    have : ((y.den^2:ℕ) : ℤ) = C^3 := by rw [hyden]; exact hval
    dsimp only [C] at this
    exact_mod_cast this
  have dv : x.den ∣ y.den := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (hd ▸ pow_dvd_pow x.den (by decide : 2 ≤ 3))
  obtain ⟨D,hD⟩ := dv
  have sq : D^2 = x.den := by
    rw [hD,mul_pow,show x.den^3=x.den^2*x.den by ring] at hd
    exact Nat.eq_of_mul_eq_mul_left (pow_pos x.pos 2) hd
  have cub : y.den = D^3 := by rw [hD,←sq]; ring
  have pos : 0 < D := Nat.pos_of_ne_zero (by
    intro hz
    have impossible : x.den = 0 := by simpa only [hz, zero_pow (by decide : 2 ≠ 0)] using sq.symm
    exact x.den_ne_zero impossible)
  have hcD : C = (D:ℤ)^2 := by dsimp [C]; exact_mod_cast sq.symm
  refine ⟨A, y.num, D, pos, ?_, ?_, ?_, ?_⟩
  · rw [hcD] at cop
    exact cop.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [←hx,hcD]; push_cast; rfl
  · have hr := y.num_div_den.symm
    rw [cub] at hr; push_cast at hr; exact hr
  · have eqx : x = (A:ℚ) / (D:ℚ)^2 := by rw [←hx,hcD]; push_cast; rfl
    have eqy := y.num_div_den.symm
    rw [cub] at eqy; push_cast at eqy
    rw [eqx,eqy] at eqn
    field_simp at eqn
    have hh : (y.num:ℚ)^2 = A^3 + (d:ℚ)*(D:ℚ)^2*((a:ℚ)*A+b*(D:ℚ)^2)^2 := by linear_combination eqn
    exact_mod_cast hh

end ThreeDescent

namespace ThreeDescent

theorem primitive_parity (a b d A B D : ℤ) (hc : IsCoprime A D)
    (hs : (a=3 ∧ b=9 ∧ d=3) ∨ (a=3 ∧ b= -1 ∧ d= -1))
    (eqn : B^2=A^3+d*D^2*(a*A+b*D^2)^2) : ¬ (2:ℤ) ∣ A := by
  rintro ⟨t,ht⟩
  have hD : ¬ (2:ℤ) ∣ D := fun h => (by decide : ¬ IsUnit (2:ℤ)) (hc.isUnit_of_dvd' ⟨t,ht⟩ h)
  obtain ⟨r,hr⟩ : ∃ r : ℤ, D=2*r+1 := ⟨D/2,by omega⟩
  have z := congrArg (Int.castRingHom (ZMod 4)) eqn
  rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have test : ∀ t r b : ZMod 4, b^2 ≠ (2*t)^3+
        3*(2*r+1)^2*(3*(2*t)+9*(2*r+1)^2)^2 := by decide
    exact test t r B (by simpa [ht,hr] using z)
  · have test : ∀ t r b : ZMod 4, b^2 ≠ (2*t)^3+
        (-1)*(2*r+1)^2*(3*(2*t)+(-1)*(2*r+1)^2)^2 := by decide
    exact test t r B (by simpa [ht,hr] using z)

theorem primitive_three (A B D : ℤ) (hc : IsCoprime A D)
    (eqn : B^2=A^3+3*D^2*(3*A+9*D^2)^2) : ¬ (3:ℤ) ∣ A := by
  rintro ⟨k,hk⟩
  have hD : ¬ (3:ℤ) ∣ D := fun h => (by decide : ¬ IsUnit (3:ℤ)) (hc.isUnit_of_dvd' ⟨k,hk⟩ h)
  have hp : Prime (3:ℤ) := by norm_num
  let L := k+D^2
  have f : B^2=27*(k^3+9*D^2*L^2) := by rw [eqn,hk]; dsimp [L]; ring
  have div3 (m n : ℤ) (h : m^2=3*n) : (3:ℤ) ∣ m := hp.dvd_of_dvd_pow ⟨n,h⟩
  obtain ⟨v,hv⟩ := div3 B _ (show B^2=3*(9*(k^3+9*D^2*L^2)) by linarith [f])
  rw [hv] at f
  obtain ⟨l,hl⟩ := div3 v _ (show v^2=3*(k^3+9*D^2*L^2) by linarith only [f])
  rw [hl] at f
  have e : 3*l^2 = k^3 + 9*D^2*L^2 := by linarith only [f]
  have dk : (3:ℤ) ∣ k := hp.dvd_of_dvd_pow (show (3:ℤ) ∣ k^3 from ⟨l^2-3*D^2*L^2,by linarith⟩)
  obtain ⟨j,hj⟩ := dk
  rw [hj] at e
  obtain ⟨m,hm⟩ := div3 l _ (show l^2=3*(3*j^3+D^2*L^2) by linarith only [e])
  rw [hm] at e
  have dprod : (3:ℤ) ∣ (D*L)^2 := ⟨m^2-j^3,by linarith only [e]⟩
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow dprod) with dD | dL
  · exact hD dD
  · have dDsq : (3:ℤ) ∣ D^2 := by
      obtain ⟨s,hs⟩ := dL
      exact ⟨s-j, by dsimp [L] at hs; linarith⟩
    exact hD (hp.dvd_of_dvd_pow dDsq)

end ThreeDescent

namespace ThreeDescent

private theorem assoc_of_coordinates (d A B L : ℤ)
    [IsDomain (Zsqrtd d)] [GCDMonoid (Zsqrtd d)]
    (hc : IsCoprime A (4*d*L^2))
    (eqn : B^2 = A^3+d*L^2) :
    ∃ z : Zsqrtd d, Associated (z^3) (⟨B,L⟩ : Zsqrtd d) := by
  let a : Zsqrtd d := ⟨B,L⟩
  apply coprime_cube_factor a (star a) A (4*d*L^2) hc
  · ext <;> simp [a,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> linarith only [eqn]
  · ext <;> simp [a,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

private theorem rational_components (d a b A B : ℤ) (D : ℕ) (hD : 0 < D)
    (eqn : B^2=A^3+d*(D:ℤ)^2*(a*A+b*(D:ℤ)^2)^2)
    (z : Zsqrtd d) (hz : z^3 = ⟨B,(D:ℤ)*(a*A+b*(D:ℤ)^2)⟩) :
    ∃ u v : ℚ, (A : ℚ)/D^2 = u^2-d*v^2 ∧
      a*((A : ℚ)/D^2)+b = 3*u^2*v+d*v^3 := by
  have nm := congrArg Zsqrtd.norm hz
  rw [coord_cube_norm] at nm
  have norm : z.norm^3 = A^3 := by simpa [Zsqrtd.norm,sq] using nm.trans (by
    dsimp [Zsqrtd.norm]; linarith only [eqn])
  have norm1 : z.norm = A := (show Odd 3 by decide).pow_inj.mp norm
  have im := congrArg Zsqrtd.im hz
  refine ⟨z.re / (D:ℚ), z.im / (D:ℚ),?_,?_⟩
  · have ein : A=z.re^2-d*z.im^2 := by rw [←norm1]; simp [Zsqrtd.norm,sq]; ring
    rw [ein]
    push_cast; field_simp <;> ring
  · have eqi : (D:ℤ)*(a*A+b*(D:ℤ)^2) = 3*z.re^2*z.im+d*z.im^3 := by
      simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] at im
      linarith only [im]
    have eQ := congrArg (Int.castRingHom ℚ) eqi
    simp only [map_mul,map_add,map_pow,Int.coe_castRingHom,Int.cast_ofNat,Int.cast_natCast] at eQ
    field_simp
    linear_combination eQ

theorem real_components (x y : ℚ) (eqn : y^2 = x^3+3*(3*x+9)^2) :
    ∃ u v : ℚ, x=u^2-3*v^2 ∧ 3*x+9=3*u^2*v+3*v^3 := by
  letI : GCDMonoid (Zsqrtd 3) := EuclideanDomain.gcdMonoid _
  obtain ⟨A,B,D,hD,hc,hx,_,h⟩ := normalized_coordinates 3 9 3 x y (by simpa using eqn)
  have two := primitive_parity 3 9 3 A B D hc (Or.inl ⟨rfl,rfl,rfl⟩) h
  have three := primitive_three A B D hc h
  have c₂ := (Int.prime_two.irreducible.coprime_iff_not_dvd.mpr two).symm
  have c₃ := ((show Prime (3:ℤ) by norm_num).irreducible.coprime_iff_not_dvd.mpr three).symm
  let L := (D:ℤ)*(3*A+9*(D:ℤ)^2)
  have cL : IsCoprime A L := by
    dsimp [L]
    rw [show 3*A+9*(D:ℤ)^2 = 3*(3*(D:ℤ)^2+A*1) by ring]
    exact hc.mul_right (c₃.mul_right ((c₃.mul_right hc.pow_right).add_mul_left_right 1))
  have hcp : IsCoprime A (4*3*L^2) := ((c₂.mul_right c₂).mul_right c₃).mul_right cL.pow_right
  obtain ⟨z,hz⟩ := assoc_of_coordinates 3 A B L hcp (by dsimp [L]; linear_combination h)
  have hb : ¬ (3:ℤ) ∣ B := by
    rintro ⟨b,hb⟩
    apply three
    apply (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n:=3)
    exact ⟨3*b^2-(D:ℤ)^2*(3*A+9*(D:ℤ)^2)^2,by rw [hb] at h; linarith only [h]⟩
  obtain ⟨w,hw⟩ := untwist_three hz ⟨(D:ℤ)*(A+3*(D:ℤ)^2),by dsimp [L]; ring⟩ hb
  rw [hx]
  simpa using rational_components 3 3 9 A B D hD h w hw

theorem imaginary_components (x y : ℚ) (eqn : y^2 = x^3-(3*x-1)^2) :
    ∃ u v : ℚ, x=u^2+v^2 ∧ 3*x-1=3*u^2*v-v^3 := by
  letI : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid _
  obtain ⟨A,B,D,hD,hc,hx,_,h⟩ :=
    normalized_coordinates 3 (-1) (-1) x y (by push_cast; linear_combination eqn)
  have two := primitive_parity 3 (-1) (-1) A B D hc (Or.inr ⟨rfl,rfl,rfl⟩) h
  have c₂ := (Int.prime_two.irreducible.coprime_iff_not_dvd.mpr two).symm
  let L := (D:ℤ)*(3*A+(-1)*(D:ℤ)^2)
  have cL : IsCoprime A L := by
    dsimp [L]
    rw [show 3*A+(-1)*(D:ℤ)^2 = -((D:ℤ)^2) + 3*A by ring]
    exact hc.mul_right ((hc.pow_right.neg_right).add_mul_right_right 3)
  have hcp : IsCoprime A (4*(-1)*L^2) := by
    simpa using ((c₂.mul_right c₂).neg_right.mul_right cL.pow_right)
  obtain ⟨z,unit,hu⟩ := assoc_of_coordinates (-1) A B L hcp (by dsimp [L]; linear_combination h)
  obtain ⟨w,hw⟩ := gaussian_unit_cube unit
  have cube : (z*w)^3 = (⟨B,L⟩ : GaussianInt) := by rw [mul_pow,hw,hu]
  rw [hx]
  simpa [sub_eq_add_neg] using rational_components (-1) 3 (-1) A B D hD h (z*w) cube

end ThreeDescent

namespace ThreeDescent

def Plus (x y : ℚ) := y^2=x^3+3*(3*x+9)^2
def Minus (x y : ℚ) := y^2=x^3-(3*x-1)^2

theorem plus_preimage (x y : ℚ) (h : Plus x y) :
    ∃ t w : ℚ, t ≠ 0 ∧ Minus t w ∧ x*t^2=t^3-12*t^2+12*t-4 := by
  obtain ⟨u,v,hx,hu⟩ := real_components x y h
  subst x
  have hl : v-1 ≠ 0 := by
    intro he
    have ve : v=1 := by linarith
    rw [ve] at hu
    linarith only [hu]
  refine ⟨-1/(v-1), u/(v-1), div_ne_zero (by norm_num) hl, ?_, ?_⟩
  · unfold Minus
    field_simp
    linarith only [hu]
  · field_simp
    linarith only [hu]

theorem minus_preimage (t w : ℚ) (h : Minus t w) :
    ∃ s y : ℚ, s ≠ 0 ∧ Plus s y ∧ 9*t*s^2=s^3+36*s^2+324*s+972 := by
  obtain ⟨u,v,ht,hu⟩ := imaginary_components t w h
  subst t
  have hl : v-1 ≠ 0 := by
    intro he
    have ve : v=1 := by linarith
    rw [ve] at hu
    linarith only [hu]
  refine ⟨9/(v-1), 27*u/(v-1), div_ne_zero (by norm_num) hl, ?_, ?_⟩
  · unfold Plus
    field_simp
    linarith only [hu]
  · field_simp
    linarith only [hu]

theorem plus_local (x y : ℚ) (h : Plus x y) : x ≠ 0 ∧ padicValRat 3 x ≤ 0 := by
  obtain ⟨A,B,D,hD,hc,hx,_,he⟩ := normalized_coordinates 3 9 3 x y (by simpa [Plus] using h)
  have hthree := primitive_three A B D hc he
  have ha : A ≠ 0 := fun h => hthree (h ▸ dvd_zero _)
  have haQ : (A:ℚ) ≠ 0 := by exact_mod_cast ha
  have hdQ : (D:ℚ)^2 ≠ 0 := by positivity
  have hval : padicValRat 3 (A:ℚ) = 0 := by
    rw [padicValRat.of_int, (padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hthree)) : padicValInt 3 A = 0)]
    rfl
  rw [hx]
  refine ⟨div_ne_zero haQ hdQ,?_⟩
  rw [padicValRat.div haQ hdQ,padicValRat.pow,hval,padicValRat.of_nat]
  omega

end ThreeDescent

namespace ThreeDescent


private theorem add_dominant {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : (padicValRat 3) a < (padicValRat 3) b) :
    a+b ≠ 0 ∧ (padicValRat 3) (a+b) = (padicValRat 3) a := by
  have nz : a+b ≠ 0 := by
    intro he
    have eq : a = -b := by linarith
    have eqv : (padicValRat 3) a = (padicValRat 3) b := by rw [eq]; exact padicValRat.neg b
    omega
  exact ⟨nz,padicValRat.add_eq_of_lt nz ha hb h⟩

private theorem monic_dominates (r a b c : ℚ)
    (hr : r ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : (padicValRat 3) r < (padicValRat 3) a) (h₂ : 2*(padicValRat 3) r < (padicValRat 3) b) (h₃ : 3*(padicValRat 3) r < (padicValRat 3) c) :
    (padicValRat 3) (r^3 + a*r^2 + b*r + c) = 3*(padicValRat 3) r := by
  have p₃ : (padicValRat 3) (r^3) = 3*(padicValRat 3) r := padicValRat.pow r
  have p₂ : (padicValRat 3) (a*r^2) = (padicValRat 3) a + 2*(padicValRat 3) r := by rw [padicValRat.mul ha (pow_ne_zero 2 hr),padicValRat.pow]; rfl
  have p₁ : (padicValRat 3) (b*r) = (padicValRat 3) b + (padicValRat 3) r := padicValRat.mul hb hr
  obtain ⟨n₁,v₁⟩ := add_dominant (pow_ne_zero 3 hr) (mul_ne_zero ha (pow_ne_zero 2 hr))
    (show (padicValRat 3) (r^3) < (padicValRat 3) (a*r^2) by omega)
  obtain ⟨n₂,v₂⟩ := add_dominant n₁ (mul_ne_zero hb hr) (show (padicValRat 3) (r^3+a*r^2) < (padicValRat 3) (b*r) by omega)
  obtain ⟨_,v₃⟩ := add_dominant n₂ hc (show (padicValRat 3) (r^3+a*r^2+b*r) < (padicValRat 3) c by omega)
  omega

theorem descent (x y : ℚ) (h : Plus x y) :
    ∃ s z : ℚ, Plus s z ∧ (padicValRat 3) x + 2 = (padicValRat 3) s := by
  have hxn := (plus_local _ _ h).1
  obtain ⟨t,w,ht,hg,hxt⟩ := plus_preimage _ _ h
  obtain ⟨s,z,hs,he,hts⟩ := minus_preimage _ _ hg
  have vs := (plus_local _ _ he).2
  have sdom := monic_dominates s 36 324 972 hs (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (padicValRat 3) 36 = 2 by decide +kernel]; omega)
    (by rw [show (padicValRat 3) 324 = 4 by decide +kernel]; omega)
    (by rw [show (padicValRat 3) 972 = 5 by decide +kernel]; omega)
  have htsv := congrArg (padicValRat 3) hts
  rw [sdom,padicValRat.mul (mul_ne_zero (by norm_num) ht) (pow_ne_zero 2 hs),
      padicValRat.mul (by norm_num) ht,padicValRat.pow] at htsv
  have v9 : (padicValRat 3) 9 = 2 := by decide +kernel
  have vt : (padicValRat 3) t + 2 = (padicValRat 3) s := by omega
  have tdom := monic_dominates t (-12) 12 (-4) ht (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (padicValRat 3) (-12) = 1 by decide +kernel]; omega)
    (by rw [show (padicValRat 3) 12 = 1 by decide +kernel]; omega)
    (by rw [show (padicValRat 3) (-4) = 0 by decide +kernel]; omega)
  have hxt' : x*t^2 = t^3 + (-12)*t^2 + 12*t + (-4) := by linear_combination hxt
  have hxtv := congrArg (padicValRat 3) hxt'
  rw [tdom,padicValRat.mul hxn (pow_ne_zero 2 ht),padicValRat.pow] at hxtv
  exact ⟨s,z,he,by omega⟩

theorem curve_empty (X Y : ℚ) : ¬ SmoothPrimitiveDivisors.OnCurve X Y := by
  intro h
  have e : Plus (X-9) Y := by unfold Plus; unfold SmoothPrimitiveDivisors.OnCurve at h; linear_combination h
  have high (n : ℕ) : ∃ x y : ℚ, Plus x y ∧ (padicValRat 3) (X-9) + 2*n = (padicValRat 3) x := by
    induction n with
    | zero => exact ⟨X-9,Y,e,by simp⟩
    | succ n ih =>
      obtain ⟨x,y,hxy,hv⟩ := ih
      obtain ⟨s,z,he,hnext⟩ := descent x y hxy
      exact ⟨s,z,he,by push_cast; omega⟩
  obtain ⟨x,y,hxy,hv⟩ := high ((-((padicValRat 3) (X-9))).toNat + 1)
  have := (plus_local x y hxy).2
  omega

theorem smooth_column_conclusion : OMA.R_oeis_a323748_R1_H4_R1.H2 :=
  SmoothPrimitiveDivisors.host_of_curve curve_empty

end ThreeDescent

theorem OMA.solution : OMA.R_oeis_a323748_R1_H4_R1.H2 :=
  ThreeDescent.smooth_column_conclusion
