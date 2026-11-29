import OMAStatements.S_oeis_a364883
import Mathlib

namespace P364883

open Pell

/-- U c j with U 0 = 0, U 1 = 1, U (j+2) = 2c U (j+1) - U j: (b^j).y = b.y * U b.x j. -/
def U (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (j + 2) => 2 * c * U c (j + 1) - U c j

theorem U_succ_succ (c : ℤ) (j : ℕ) : U c (j + 2) = 2 * c * U c (j + 1) - U c j := rfl

theorem pow_xy {d : ℤ} (b : Solution₁ d) (j : ℕ) :
    (b ^ j).y = b.y * U b.x j ∧ (b ^ j).x = U b.x (j + 1) - b.x * U b.x j := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, ih.1, ih.2, U_succ_succ]
    have hp := b.prop
    constructor
    · ring
    · linear_combination (-(U b.x j)) * hp

theorem U_growth (c : ℤ) (hc : 2 ≤ c) (j : ℕ) : 0 ≤ U c j ∧ 3 * U c j ≤ U c (j + 1) := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [U_succ_succ]
    obtain ⟨h0, h1⟩ := ih
    constructor
    · linarith
    · nlinarith

theorem U_ge (c : ℤ) (hc : 2 ≤ c) (j : ℕ) : 3 ^ j ≤ U c (j + 1) := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    have := (U_growth c hc (j + 1)).2
    rw [pow_succ]; linarith

theorem choose_id (j : ℕ) :
    ((j + 2).choose 3 : ℤ) = 2 * ((j + 1).choose 3 : ℤ) - (j.choose 3 : ℤ) + j := by
  have h1 : (j + 2).choose 3 = (j + 1).choose 2 + (j + 1).choose 3 := Nat.choose_succ_succ _ _
  have h2 : (j + 1).choose 2 = j.choose 1 + j.choose 2 := Nat.choose_succ_succ _ _
  have h3 : (j + 1).choose 3 = j.choose 2 + j.choose 3 := Nat.choose_succ_succ _ _
  rw [Nat.choose_one_right] at h2
  have : ((j + 2).choose 3 : ℤ) = (j + 1).choose 2 + (j + 1).choose 3 := by exact_mod_cast h1
  have h2' : ((j + 1).choose 2 : ℤ) = j + j.choose 2 := by exact_mod_cast h2
  have h3' : ((j + 1).choose 3 : ℤ) = j.choose 2 + j.choose 3 := by exact_mod_cast h3
  linarith

/-- The congruence c^3 U_j = j c^(j+2) + C(j,3) c^j E mod E^2, E = c^2 - 1. -/
theorem U_mod (c : ℤ) (j : ℕ) :
    (c ^ 2 - 1) ^ 2 ∣ c ^ 3 * U c j - j * c ^ (j + 2) - (j.choose 3 : ℤ) * c ^ j * (c ^ 2 - 1) ∧
    (c ^ 2 - 1) ^ 2 ∣ c ^ 3 * U c (j + 1) - ((j + 1 : ℕ) : ℤ) * c ^ (j + 1 + 2) -
      ((j + 1).choose 3 : ℤ) * c ^ (j + 1) * (c ^ 2 - 1) := by
  induction j with
  | zero => simp [U, Nat.choose_eq_zero_of_lt (show 1 < 3 by norm_num)]
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨k0, h0⟩ := ih.1
    obtain ⟨k1, h1⟩ := ih.2
    refine ⟨2 * c * k1 - k0 + (j.choose 3 : ℤ) * c ^ j, ?_⟩
    have hc := choose_id j
    rw [show j + 1 + 1 = j + 2 by ring, U_succ_succ, hc]
    push_cast at h1 ⊢
    linear_combination 2 * c * h1 - h0

/-- Størmer's lemma: if every prime factor of (a₁^k).y divides d, then k <= 1. -/
theorem key {d : ℤ} {a₁ : Solution₁ d} (h : IsFundamental a₁) (k : ℕ) (hk : 2 ≤ k)
    (hall : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a₁ ^ k).y → (p : ℤ) ∣ d) : False := by
  have hd := h.d_pos
  -- x of a positive power is at least 2
  have hxpow : ∀ m : ℕ, 1 ≤ m → 2 ≤ (a₁ ^ m).x := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hy := Solution₁.y_pow_succ_pos h.x_pos h.2.1 m'
    have hx := Solution₁.x_pow_pos h.x_pos (m' + 1)
    have hp := (a₁ ^ (m' + 1)).prop
    nlinarith
  -- a prime p with (p : ℤ) ∣ z, for an integer z >= 2
  have exP : ∀ z : ℤ, 2 ≤ z → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ z := by
    intro z hz
    refine ⟨z.toNat.minFac, Nat.minFac_prime (by omega), ?_⟩
    have : ((z.toNat.minFac : ℕ) : ℤ) ∣ (z.toNat : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · -- even case: y = 2 x_m y_m
    set b := a₁ ^ m
    have hkb : a₁ ^ k = b * b := by rw [hm, pow_add]
    have hbx := hxpow m (by omega)
    obtain ⟨p, hp, hpx⟩ := exP b.x hbx
    have : (p : ℤ) ∣ (a₁ ^ k).y := by
      rw [hkb, Solution₁.y_mul]; exact Dvd.dvd.add (Dvd.dvd.mul_right hpx _) (Dvd.dvd.mul_left hpx _)
    have hpd := hall p hp this
    have h1 : (p : ℤ) ∣ b.x ^ 2 - d * b.y ^ 2 :=
      Dvd.dvd.sub (Dvd.dvd.mul_right hpx _ |>.trans (by rw [pow_two])) (Dvd.dvd.mul_right hpd _)
    rw [b.prop] at h1
    have := Int.eq_one_of_dvd_one (by positivity) h1
    norm_cast at this; exact hp.one_lt.ne' this
  · -- odd case
    set r := k.minFac with hr
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hr2 : r ≠ 2 := by
      intro h2; have := Nat.minFac_dvd k; rw [← hr, h2] at this
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
    have hr3 : 3 ≤ r := by have := hrp.two_le; omega
    obtain ⟨m, hm⟩ := Nat.minFac_dvd k
    rw [← hr] at hm
    have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with h0 | h0 <;> [simp [h0] at hm; omega]; omega
    set b := a₁ ^ m
    have hkb : a₁ ^ k = b ^ r := by rw [hm, ← pow_mul, mul_comm]
    set c := b.x with hc
    have hc2 : 2 ≤ c := hxpow m hm1
    have hE : d * b.y ^ 2 = c ^ 2 - 1 := b.prop_y
    have hy : (a₁ ^ k).y = b.y * U c r := by rw [hkb]; exact (pow_xy b r).1
    -- every prime factor of U c r is r
    have hQ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ U c r → p = r := by
      intro p hp hpu
      have hpd : (p : ℤ) ∣ d := hall p hp (by rw [hy]; exact Dvd.dvd.mul_left hpu _)
      have hpE : (p : ℤ) ∣ c ^ 2 - 1 := by rw [← hE]; exact Dvd.dvd.mul_right hpd _
      have hmod := (U_mod c r).1
      have h3 : (p : ℤ) ∣ (r : ℤ) * c ^ (r + 2) := by
        have := (hpE.trans (dvd_pow_self _ two_ne_zero)).trans hmod
        have h4 : (p : ℤ) ∣ c ^ 3 * U c r := Dvd.dvd.mul_left hpu _
        have h5 : (p : ℤ) ∣ (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1) := Dvd.dvd.mul_left hpE _
        have := (h4.sub this).sub h5
        rw [show (r:ℤ) * c ^ (r + 2) = c ^ 3 * U c r - (c ^ 3 * U c r - r * c ^ (r + 2) -
          (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1)) - (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1) by ring]
        exact this
      have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpi.dvd_or_dvd h3 with h6 | h6
      · exact (Nat.prime_dvd_prime_iff_eq hp hrp).mp (Int.natCast_dvd_natCast.mp h6)
      · have h7 := hpi.dvd_of_dvd_pow h6
        have h8 : (p : ℤ) ∣ c ^ 2 - (c ^ 2 - 1) := (Dvd.dvd.mul_left h7 c |>.trans (by rw [pow_two])).sub hpE
        simp only [sub_sub_cancel] at h8
        have := Int.eq_one_of_dvd_one (by positivity) h8
        norm_cast at this; exact absurd this hp.one_lt.ne'
    rcases Nat.lt_or_ge r 5 with hr5 | hr5
    · -- r = 3: U = (2c-1)(2c+1)
      have hr4 : r ≠ 4 := by rintro h4; rw [h4] at hrp; norm_num at hrp
      have hr3' : r = 3 := by omega
      have hU : U c r = (2 * c - 1) * (2 * c + 1) := by rw [hr3']; simp [U]; ring
      obtain ⟨p1, hp1, hd1⟩ := exP (2 * c - 1) (by omega)
      obtain ⟨p2, hp2, hd2⟩ := exP (2 * c + 1) (by omega)
      have e1 := hQ p1 hp1 (by rw [hU]; exact Dvd.dvd.mul_right hd1 _)
      have e2 := hQ p2 hp2 (by rw [hU]; exact Dvd.dvd.mul_left hd2 _)
      rw [e1, hr3'] at hd1; rw [e2, hr3'] at hd2
      omega
    · -- r >= 5
      have hUge : 3 ^ (r - 1) ≤ U c r := by
        have := U_ge c hc2 (r - 1); rwa [Nat.sub_add_cancel hrp.one_lt.le] at this
      have h3r : (r : ℤ) < 3 ^ (r - 1) := by
        have : r < 3 ^ (r - 1) := by
          calc r < 2 ^ r := Nat.lt_two_pow_self
            _ = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hrp.one_lt.le]
            _ ≤ 3 ^ (r - 1) := by
              have : 2 ^ (r - 1) * 2 ≤ 3 ^ (r - 1) := by
                obtain ⟨t, ht⟩ : ∃ t, r - 1 = t + 4 := ⟨r - 5, by omega⟩
                rw [ht, pow_add, pow_add]
                have : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
                norm_num; omega
              linarith
        exact_mod_cast this
      have hUpos : 0 < U c r := by
        have : (0:ℤ) < 3 ^ (r - 1) := by positivity
        linarith
      set N := (U c r).toNat with hN
      have hNU : (N : ℤ) = U c r := Int.toNat_of_nonneg hUpos.le
      have hNq : ∀ {p : ℕ}, p.Prime → p ∣ N → p = r := by
        intro p hp hpd; exact hQ p hp (by rw [← hNU]; exact_mod_cast hpd)
      have hNpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) hNq
      set e := N.primeFactorsList.length
      have hNe : N = r ^ e := hNpow
      have he : 2 ≤ e := by
        by_contra he
        have : N ≤ r := by
          rw [hNe]
          rcases (show e = 0 ∨ e = 1 by omega) with h | h <;> rw [h]
          · simp; exact hrp.one_lt.le
          · simp
        have : (N : ℤ) ≤ r := by exact_mod_cast this
        linarith
      have hr2N : r ^ 2 ∣ N := by rw [hNe]; exact Nat.pow_dvd_pow r he
      have hr2U : (r : ℤ) ^ 2 ∣ U c r := by rw [← hNU]; exact_mod_cast hr2N
      -- r divides d, hence E
      have hrU : (r : ℤ) ∣ U c r := (dvd_pow_self _ two_ne_zero).trans hr2U
      have hrd : (r : ℤ) ∣ d := hall r hrp (by rw [hy]; exact Dvd.dvd.mul_left hrU _)
      have hrE : (r : ℤ) ∣ c ^ 2 - 1 := by rw [← hE]; exact Dvd.dvd.mul_right hrd _
      have hrC : (r : ℤ) ∣ (r.choose 3 : ℤ) := by
        exact_mod_cast hrp.dvd_choose_self (by norm_num) (by omega)
      have hmod := (U_mod c r).1
      have hA : (r : ℤ) ^ 2 ∣ (r : ℤ) * c ^ (r + 2) := by
        have t1 : (r : ℤ) ^ 2 ∣ (c ^ 2 - 1) ^ 2 := pow_dvd_pow_of_dvd hrE 2
        have t2 : (r : ℤ) ^ 2 ∣ (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1) := by
          rw [pow_two]; exact mul_dvd_mul (Dvd.dvd.mul_right hrC _) hrE
        have := ((Dvd.dvd.mul_left hr2U (c ^ 3)).sub (t1.trans hmod)).sub t2
        rw [show (r:ℤ) * c ^ (r + 2) = c ^ 3 * U c r - (c ^ 3 * U c r - r * c ^ (r + 2) -
          (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1)) - (r.choose 3 : ℤ) * c ^ r * (c ^ 2 - 1) by ring]
        exact this
      rw [pow_two] at hA
      have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hrp.ne_zero
      have hA' := (mul_dvd_mul_iff_left hr0).mp hA
      have hpi : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hrp
      have h7 := hpi.dvd_of_dvd_pow hA'
      have h8 : (r : ℤ) ∣ c ^ 2 - (c ^ 2 - 1) := (Dvd.dvd.mul_left h7 c |>.trans (by rw [pow_two])).sub hrE
      simp only [sub_sub_cancel] at h8
      have := Int.eq_one_of_dvd_one (by positivity) h8
      norm_cast at this; omega

end P364883

namespace P364883

open OMA.S_oeis_a364883

/-- n (n^2 - 1) = (n-1) n (n+1). -/
def NN (n : ℕ) : ℕ := n * (n ^ 2 - 1)

theorem NN_succ (m : ℕ) : NN (m + 1) = (m + 1) * (m * (m + 2)) := by
  unfold NN; congr 1; exact Nat.sub_eq_of_eq_add (by ring)

theorem NN_cast (n : ℕ) (hn : 1 ≤ n) : ((NN n : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  unfold NN; push_cast [Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]; ring

theorem dvd_NN (m : ℕ) : m ∣ NN (m + 1) ∧ (m + 1) ∣ NN (m + 1) ∧ (m + 2) ∣ NN (m + 1) := by
  rw [NN_succ]
  refine ⟨?_, ?_, ?_⟩
  · exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  · exact dvd_mul_right _ _
  · exact Dvd.dvd.mul_left (dvd_mul_left _ _) _

theorem prime_dvd_NN {m p : ℕ} (hp : p.Prime) (h : p ∣ NN (m + 1)) :
    p ∣ m ∨ p ∣ m + 1 ∨ p ∣ m + 2 := by
  rw [NN_succ] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inr h2)

theorem two_three_dvd_NN (m : ℕ) : 2 ∣ NN (m + 1) ∧ 3 ∣ NN (m + 1) := by
  obtain ⟨h0, h1, h2⟩ := dvd_NN m
  constructor
  · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (show 2 ∣ m by omega).trans h0
    · exact (show 2 ∣ m + 1 by omega).trans h1
  · have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h | h
    · exact (show 3 ∣ m by omega).trans h0
    · exact (show 3 ∣ m + 2 by omega).trans h2
    · exact (show 3 ∣ m + 1 by omega).trans h1

/-- The divisibility condition for one prime: it holds exactly when p does not divide n(n^2-1). -/
theorem goodPrime (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : p.Prime) :
    (∃ z : ℤ, ((n : ℚ) ^ (p - 1) - 1) / (p : ℚ) = ((n : ℚ) ^ 2 - 1) * z) ↔ ¬ p ∣ NN n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : ∀ z : ℤ, (((n : ℚ) ^ (p - 1) - 1) / p = ((n : ℚ) ^ 2 - 1) * z ↔
      ((n : ℤ) ^ (p - 1) - 1 = p * ((n : ℤ) ^ 2 - 1) * z)) := by
    intro z
    rw [div_eq_iff hp0]
    constructor
    · intro h
      have : (((n : ℤ) ^ (p - 1) - 1 : ℤ) : ℚ) = ((p * ((n : ℤ) ^ 2 - 1) * z : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    · intro h
      have := congrArg (Int.cast : ℤ → ℚ) h
      push_cast at this; linarith
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : p ∣ NN n ↔ (p : ℤ) ∣ (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
    rw [← NN_cast n (by omega)]; exact Int.natCast_dvd_natCast.symm
  have hn1 : (n : ℤ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
    omega
  rw [hdvd]
  constructor
  · rintro ⟨z, hz⟩ hd
    rw [key] at hz
    rcases hpi.dvd_or_dvd hd with h1 | h1
    · have h2 : (p : ℤ) ∣ (n : ℤ) ^ (p - 1) := dvd_pow h1 (by have := hp.two_le; omega)
      have h3 : (p : ℤ) ∣ (n : ℤ) ^ (p - 1) - ((n : ℤ) ^ (p - 1) - 1) :=
        h2.sub ⟨((n : ℤ) ^ 2 - 1) * z, by rw [hz]; ring⟩
      simp only [sub_sub_cancel] at h3
      have := Int.eq_one_of_dvd_one (by positivity) h3
      norm_cast at this; exact hp.one_lt.ne' this
    · rcases hp.eq_two_or_odd' with h2 | ⟨m, hm⟩
      · subst h2
        have h4 : ((n : ℤ) - 1) * (1 - 2 * (((n : ℤ) + 1) * z)) = 0 := by
          simp at hz; linear_combination hz
        rcases mul_eq_zero.mp h4 with h5 | h5
        · omega
        · omega
      · have hpm : p - 1 = 2 * m := by omega
        rw [hpm, pow_mul] at hz
        have hgeom := geom_sum_mul ((n : ℤ) ^ 2) m
        set S := ∑ i ∈ Finset.range m, ((n : ℤ) ^ 2) ^ i
        have hS : S = p * z := by
          have : ((n : ℤ) ^ 2 - 1) * (S - p * z) = 0 := by linear_combination hgeom + hz
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hn1
          · linarith
        haveI : Fact p.Prime := ⟨hp⟩
        have hz1 : ((n : ZMod p)) ^ 2 - 1 = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) ^ 2 - 1) p).mpr h1
          push_cast at this; exact this
        have hn2 : ((n : ZMod p)) ^ 2 = 1 := by linear_combination hz1
        have hSz : (S : ZMod p) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨z, hS⟩
        have hSm : (S : ZMod p) = (m : ZMod p) := by
          simp only [S]; push_cast; simp [hn2]
        rw [hSm, ZMod.natCast_eq_zero_iff] at hSz
        have := hp.two_le
        have := Nat.le_of_dvd (by omega) hSz
        omega
  · intro hnd
    have hn2 : ¬ (p : ℤ) ∣ (n : ℤ) := fun h => hnd (Dvd.dvd.mul_right h _)
    have hn3 : ¬ (p : ℤ) ∣ (n : ℤ) ^ 2 - 1 := fun h => hnd (Dvd.dvd.mul_left h _)
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      apply hnd
      rw [← NN_cast (m + 1) (by omega)]
      exact_mod_cast (two_three_dvd_NN m).1
    obtain ⟨m, hm⟩ := (hp.eq_two_or_odd'.resolve_left hp2)
    have hpm : p - 1 = 2 * m := by omega
    have hferm := Int.ModEq.pow_card_sub_one_eq_one hp
      ((Prime.coprime_iff_not_dvd hpi).mpr hn2).symm
    have hd1 : (p : ℤ) ∣ (n : ℤ) ^ (p - 1) - 1 := (Int.ModEq.dvd hferm.symm)
    have hd2 : (n : ℤ) ^ 2 - 1 ∣ (n : ℤ) ^ (p - 1) - 1 := by
      exact ⟨∑ i ∈ Finset.range m, ((n : ℤ) ^ 2) ^ i, by
        rw [hpm, pow_mul, ← geom_sum_mul ((n : ℤ) ^ 2) m]; ring⟩
    obtain ⟨w, hw⟩ := IsCoprime.mul_dvd ((Prime.coprime_iff_not_dvd hpi).mpr hn3) hd1 hd2
    exact ⟨w, (key w).mpr (by rw [hw])⟩

/-- q is the largest prime factor of n(n^2-1). -/
def IsG (n q : ℕ) : Prop := q.Prime ∧ q ∣ NN n ∧ ∀ p : ℕ, p.Prime → p ∣ NN n → p ≤ q

theorem NN_pos (n : ℕ) (hn : 2 ≤ n) : 1 < NN n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [NN_succ]
  have : 1 ≤ m := by omega
  have : 1 * (1 * 3) ≤ (m + 1) * (m * (m + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul this (by omega))
  omega

theorem exG (n : ℕ) (hn : 2 ≤ n) : ∃ q, IsG n q := by
  have hne : (NN n).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (NN_pos n hn)
  refine ⟨(NN n).primeFactors.max' hne, ?_, ?_, ?_⟩
  · exact (Nat.mem_primeFactors.mp (Finset.max'_mem _ hne)).1
  · exact (Nat.mem_primeFactors.mp (Finset.max'_mem _ hne)).2.1
  · intro p hp hpd
    exact Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := NN_pos n hn; omega⟩)

theorem IsG_unique {n q q' : ℕ} (h : IsG n q) (h' : IsG n q') : q = q' :=
  le_antisymm (h'.2.2 q h.1 h.2.1) (h.2.2 q' h'.1 h'.2.1)

theorem good_iff (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    Good n k ↔ ∀ j : ℕ, k ≤ j → ¬ Nat.nth Nat.Prime (j - 1) ∣ NN n := by
  unfold Good Fq
  exact forall₂_congr fun j _ => goodPrime n hn _ (Nat.prime_nth_prime _)

theorem a_eq (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : IsG n q) : a n = Nat.count Nat.Prime q + 2 := by
  set i := Nat.count Nat.Prime q
  have hnth : Nat.nth Nat.Prime i = q := Nat.nth_count hq.1
  have hgood : Good n (i + 2) := by
    rw [good_iff n hn]
    intro j hj hd
    have h1 : q < Nat.nth Nat.Prime (j - 1) := by
      rw [← hnth]; exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have := hq.2.2 _ (Nat.prime_nth_prime _) hd
    omega
  have hbad : ∀ k, 1 ≤ k → Good n k → i + 2 ≤ k := by
    intro k hk hg
    by_contra hlt
    have := (good_iff n hn k).mp hg (i + 1) (by omega)
    rw [show i + 1 - 1 = i by omega, hnth] at this
    exact this hq.2.1
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, hgood⟩
  · exact le_csInf ⟨_, ⟨by omega, hgood⟩⟩ fun k ⟨hk, hg⟩ => hbad k hk hg

theorem a_eq_iff {m n q q' : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hq : IsG m q) (hq' : IsG n q') :
    a m = a n ↔ q = q' := by
  rw [a_eq m hm q hq, a_eq n hn q' hq']
  constructor
  · intro h
    have h2 : Nat.count Nat.Prime q = Nat.count Nat.Prime q' := by omega
    rw [← Nat.nth_count hq.1, ← Nat.nth_count hq'.1, h2]
  · rintro rfl; rfl

theorem a_lt_iff {m n q q' : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hq : IsG m q) (hq' : IsG n q') :
    a m < a n ↔ q < q' := by
  rw [a_eq m hm q hq, a_eq n hn q' hq']
  constructor
  · intro h
    by_contra h2
    have := Nat.count_monotone Nat.Prime (not_lt.mp h2)
    omega
  · intro h
    have := Nat.count_strict_mono hq.1 h
    omega

theorem IsG_three_le {n q : ℕ} (hn : 2 ≤ n) (hq : IsG n q) : 3 ≤ q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hq.2.2 3 Nat.prime_three (two_three_dvd_NN m).2

theorem IsG_le {n q : ℕ} (hn : 2 ≤ n) (hq : IsG n q) : q ≤ n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases prime_dvd_NN hq.1 hq.2.1 with h | h | h <;>
    exact (Nat.le_of_dvd (by omega) h).trans (by omega)

theorem IsG_pred {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : IsG (q - 1) q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  refine ⟨hq, (dvd_NN m).2.2, ?_⟩
  intro p hp hpd
  rcases prime_dvd_NN hp hpd with h | h | h <;>
    exact (Nat.le_of_dvd (by omega) h).trans (by omega)

theorem first_eq {n q : ℕ} (hn : 2 ≤ n) (hq : IsG n q) (hf : FirstOcc n) : n + 1 = q := by
  have h1 := IsG_le hn hq
  have h3 := IsG_three_le hn hq
  by_contra hne
  have hlt : q - 1 < n := by omega
  exact hf (q - 1) (by omega) hlt ((a_eq_iff (by omega) hn (IsG_pred hq.1 h3) hq).mpr rfl)

theorem part3 : ∀ n : ℕ, 2 ≤ n → FirstOcc n → Even n := by
  intro n hn hf
  obtain ⟨q, hq⟩ := exG n hn
  have h := first_eq hn hq hf
  have h3 := IsG_three_le hn hq
  have hodd := hq.1.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

theorem part4 : ∀ m n : ℕ, 2 ≤ m → m < n → FirstOcc m → FirstOcc n → a m < a n := by
  intro m n hm hmn hfm hfn
  obtain ⟨q, hq⟩ := exG m hm
  obtain ⟨q', hq'⟩ := exG n (by omega)
  have e1 := first_eq hm hq hfm
  have e2 := first_eq (by omega) hq' hfn
  exact (a_lt_iff hm (by omega) hq hq').mpr (by omega)

theorem pow5 (u : ℕ) (hu : 0 < u) (h2 : u % 2 ≠ 0) (h3 : u % 3 ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 5) : ∃ e, u = 5 ^ e := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {p} hp hpd => ?_⟩
  have := hs p hp hpd
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · rfl

theorem dvd_le_sub {q x y : ℕ} (hx : q ∣ x) (hy : q ∣ y) (hxy : x < y) : q ≤ y - x :=
  Nat.le_of_dvd (by omega) (Nat.dvd_sub hy hx)

theorem part2 : ∀ n : ℕ, 2 ≤ n →
    ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2) ∧ a (n + 2) = a (n + 3)) := by
  rintro n hn ⟨e1, e2, e3⟩
  obtain ⟨q0, h0⟩ := exG n hn
  obtain ⟨q1, h1⟩ := exG (n + 1) (by omega)
  obtain ⟨q2, h2⟩ := exG (n + 2) (by omega)
  obtain ⟨q3, h3⟩ := exG (n + 3) (by omega)
  have f1 := (a_eq_iff hn (by omega) h0 h1).mp e1
  have f2 := (a_eq_iff (by omega) (by omega) h1 h2).mp e2
  have f3 := (a_eq_iff (by omega) (by omega) h2 h3).mp e3
  subst f1 f2 f3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- q0 divides one of m, m+1, m+2 and one of m+3, m+4, m+5
  have hA := prime_dvd_NN h0.1 h0.2.1
  have hB := prime_dvd_NN (m := m + 3) h0.1 h3.2.1
  have hq5 : q0 ≤ 5 := by
    rcases hA with a1 | a1 | a1 <;> rcases hB with b1 | b1 | b1 <;>
      · have := dvd_le_sub a1 b1 (by omega); omega
  -- every number of the window m .. m+5 has all prime factors <= 5
  have hwin : ∀ x, m ≤ x → x ≤ m + 5 → ∀ p : ℕ, p.Prime → p ∣ x → p ≤ 5 := by
    intro x hx1 hx2 p hp hpx
    have hd0 := dvd_NN m
    have hd3 := dvd_NN (m + 3)
    have : x = m ∨ x = m + 1 ∨ x = m + 2 ∨ x = m + 3 ∨ x = m + 3 + 1 ∨ x = m + 3 + 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h0.2.2 p hp (hpx.trans hd0.1)).trans hq5
    · exact (h0.2.2 p hp (hpx.trans hd0.2.1)).trans hq5
    · exact (h0.2.2 p hp (hpx.trans hd0.2.2)).trans hq5
    · exact (h3.2.2 p hp (hpx.trans hd3.1)).trans hq5
    · exact (h3.2.2 p hp (hpx.trans hd3.2.1)).trans hq5
    · exact (h3.2.2 p hp (hpx.trans hd3.2.2)).trans hq5
  set u := m + (7 - m % 6) % 6 with hu
  set w := m + (11 - m % 6) % 6 with hw
  obtain ⟨e, he⟩ := pow5 u (by omega) (by omega) (by omega) (hwin u (by omega) (by omega))
  obtain ⟨f, hf⟩ := pow5 w (by omega) (by omega) (by omega) (hwin w (by omega) (by omega))
  have hm1 : m = 1 := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0] at he; simp at he; omega
    rcases Nat.eq_zero_or_pos f with hf0 | hf0
    · rw [hf0] at hf; simp at hf; omega
    have d1 : 5 ∣ u := by rw [he]; exact dvd_pow_self 5 (by omega)
    have d2 : 5 ∣ w := by rw [hf]; exact dvd_pow_self 5 (by omega)
    omega
  subst hm1
  -- q0 divides NN 2 = 6 but 5 divides NN 5 = 120
  have h5 : 5 ≤ q0 := h3.2.2 5 Nat.prime_five (by decide)
  have h6 : q0 ∣ 6 := h0.2.1
  have := Nat.le_of_dvd (by norm_num) h6
  interval_cases q0 <;> norm_num at h6

/-- primorial-type product of the primes up to q -/
def Pq (q : ℕ) : ℕ := ∏ p ∈ (Finset.range (q + 1)).filter Nat.Prime, p

theorem Pq_pos (q : ℕ) : 0 < Pq q :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem dvd_Pq (q t : ℕ) (ht : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ q) :
    ∏ p ∈ t.primeFactors, p ∣ Pq q := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := ht p this.1 this.2.1; omega), this.1⟩

open Pell Classical in
/-- the x coordinate of the fundamental solution of x^2 - D y^2 = 1, or 0 -/
noncomputable def F (D : ℕ) : ℕ :=
  if h : 0 < (D : ℤ) ∧ ¬ IsSquare (D : ℤ) then
    (Classical.choose (IsFundamental.exists_of_not_isSquare h.1 h.2)).x.toNat
  else 0

open Pell in
theorem fin_smooth (q : ℕ) :
    {n : ℕ | 2 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n ^ 2 - 1 → p ≤ q}.Finite := by
  apply Set.Finite.subset (((Pq q) ^ 3).divisors.image F).finite_toSet
  rintro n ⟨hn, hsm⟩
  have hN : 0 < n ^ 2 - 1 := by have : 4 ≤ n ^ 2 := by nlinarith
                                omega
  obtain ⟨s, t, hs0, ht0, hst, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  set R := ∏ p ∈ t.primeFactors, p with hR
  obtain ⟨Y, hY⟩ := Nat.prod_primeFactors_dvd t
  rw [← hR] at hY
  set D := s * R ^ 2 with hD
  have hND : n ^ 2 - 1 = D * Y ^ 2 := by rw [← hst, hY, hD]; ring
  have hs_sm : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ q := fun p hp hps =>
    hsm p hp (by rw [← hst]; exact Dvd.dvd.mul_left hps _)
  have ht_sm : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ q := fun p hp hpt =>
    hsm p hp (by rw [← hst]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hpt _ |>.trans (by rw [pow_two])) _)
  have hsP : s ∣ Pq q := by
    have := dvd_Pq q s hs_sm; rwa [Nat.prod_primeFactors_of_squarefree hsq] at this
  have hRP : R ∣ Pq q := dvd_Pq q t ht_sm
  have hDP : D ∣ Pq q ^ 3 := by
    rw [hD, show Pq q ^ 3 = Pq q * Pq q ^ 2 by ring]
    exact mul_dvd_mul hsP (pow_dvd_pow_of_dvd hRP 2)
  have hR0 : 0 < R := Nat.pos_of_dvd_of_pos hRP (Pq_pos q) |> fun h => h
  have hD0 : 0 < D := by positivity
  have hprop : (n : ℤ) ^ 2 - (D : ℤ) * (Y : ℤ) ^ 2 = 1 := by
    have : ((n ^ 2 - 1 : ℕ) : ℤ) = ((D * Y ^ 2 : ℕ) : ℤ) := by rw [hND]
    push_cast [Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)] at this
    linarith
  have hd0 : 0 < (D : ℤ) := by exact_mod_cast hD0
  have hns : ¬ IsSquare (D : ℤ) := by
    rintro ⟨w, hw⟩
    set v := w * (Y : ℤ)
    have h1 : (n : ℤ) ^ 2 = 1 + v ^ 2 := by rw [hw] at hprop; simp only [v]; linarith
    have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : |v| < (n : ℤ) := abs_lt_of_sq_lt_sq (by linarith) (by linarith)
    have h3 : |v| ≤ (n : ℤ) - 1 := by omega
    have h4 : v ^ 2 ≤ ((n : ℤ) - 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) h3 2
    nlinarith
  have hex := IsFundamental.exists_of_not_isSquare hd0 hns
  set a₁ := Classical.choose hex with ha₁
  have hfund : IsFundamental a₁ := Classical.choose_spec hex
  have hFD : F D = a₁.x.toNat := by unfold F; rw [dif_pos ⟨hd0, hns⟩]
  set sol : Solution₁ (D : ℤ) := Solution₁.mk (n : ℤ) (Y : ℤ) hprop
  obtain ⟨k, hk⟩ := hfund.eq_pow_of_nonneg (a := sol) (by simp [sol]; omega) (by simp [sol])
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨D, Nat.mem_divisors.mpr ⟨hDP, by
    have := Pq_pos q; positivity⟩, ?_⟩)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · have : sol.x = 1 := by rw [hk]; simp
      simp [sol] at this; omega
    · have : sol.x = a₁.x := by rw [hk]; simp
      simp [sol] at this
      rw [hFD, ← this]; simp
  · exfalso
    apply key hfund k hk2
    intro p hp hpy
    rw [← hk] at hpy
    simp [sol] at hpy
    have hpY : p ∣ Y := by exact_mod_cast hpy
    have hpt : p ∣ t := hpY.trans ⟨R, by rw [hY]; ring⟩
    have hpR : p ∣ R := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩)
    have : p ∣ D := Dvd.dvd.mul_left (hpR.trans (dvd_pow_self R two_ne_zero)) _
    exact_mod_cast this

theorem part1 : ∀ v : ℕ, {n : ℕ | 2 ≤ n ∧ a n = v}.Finite := by
  intro v
  apply (fin_smooth (Nat.nth Nat.Prime (v - 2))).subset
  rintro n ⟨hn, hv⟩
  refine ⟨hn, ?_⟩
  obtain ⟨q, hq⟩ := exG n hn
  have h1 := a_eq n hn q hq
  have hqv : q = Nat.nth Nat.Prime (v - 2) := by
    rw [← Nat.nth_count hq.1]; congr 1; omega
  intro p hp hpd
  rw [← hqv]
  exact hq.2.2 p hp (Dvd.dvd.mul_left hpd _)

end P364883

theorem OMA.solution : type_of% @OMA.S_oeis_a364883.main :=
  ⟨P364883.part1, P364883.part2, P364883.part3, P364883.part4⟩
