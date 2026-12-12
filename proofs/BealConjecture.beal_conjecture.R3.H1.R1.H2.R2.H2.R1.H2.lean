import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1
import Mathlib
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace BealLayers

private theorem four_not_dvd_square_pair {x z : ℕ} (cop : x.Coprime z) :
    ¬ 4 ∣ x ^ 2 + z ^ 2 := by
  intro hd
  have hh : ¬ (2 ∣ x ∧ 2 ∣ z) := by
    rintro ⟨hx, hz⟩
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hx hz) cop
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod z] at hd
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  have hz := Nat.mod_lt z (by decide : 0 < 4)
  interval_cases ax : x % 4 <;> interval_cases az : z % 4 <;> norm_num at hd <;> omega

private theorem odd_factor_of_four_free {n : ℕ} (hn : 2 < n) (hf : ¬ 4 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
  by_cases he : 2 ∣ n
  · obtain ⟨m, hm⟩ := he
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    refine ⟨q, hq, ?_, hm ▸ dvd_mul_of_dvd_right hqm 2⟩
    rintro rfl
    obtain ⟨k, hk⟩ := hqm
    apply hf
    exact ⟨k, by omega⟩
  · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨q, hq, fun eq => he (eq ▸ hqn), hqn⟩

/-- A prime on a difference-of-squares chord divides the intervening perfect-power base. -/
theorem chord_prime_dvd_base {x z b j h t q : ℕ} (hq : q.Prime) (hlt : h < t)
    (hch : q ∣ z ^ (2 ^ h) + x ^ (2 ^ h))
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) : q ∣ b := by
  let : Fact q.Prime := ⟨hq⟩
  have castCh := (ZMod.natCast_eq_zero_iff _ q).mpr hch
  push_cast at castCh
  have hneg := eq_neg_of_add_eq_zero_left castCh
  have hs : (z : ZMod q) ^ (2 ^ (h + 1)) = (x : ZMod q) ^ (2 ^ (h + 1)) := by
    rw [pow_succ (2 : ℕ) h, pow_mul, pow_mul, hneg]
    ring
  obtain ⟨m, hm⟩ := pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)
  have same : (z : ZMod q) ^ (2 ^ t) = (x : ZMod q) ^ (2 ^ t) := by
    rw [hm, pow_mul, pow_mul, hs]
  have he := congrArg (fun n : ℕ => (n : ZMod q)) eqn
  push_cast at he
  have hb : (b : ZMod q) ^ j = 0 := by linear_combination he + same
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by
    by_contra hn
    exact pow_ne_zero j hn hb)

/-- On the h-th chord, every odd prime sees the quotient of the endpoints
with exact multiplicative order 2^(h+1). -/
theorem order_on_binary_chord {x z q h : ℕ} [Fact q.Prime] (cop : x.Coprime z)
    (hq : q.Prime) (hodd : q ≠ 2) (hch : q ∣ z ^ (2 ^ h) + x ^ (2 ^ h)) :
    orderOf ((z : ZMod q) / (x : ZMod q)) = 2 ^ (h+1) := by
  have hsum := (ZMod.natCast_eq_zero_iff _ q).mpr hch
  push_cast at hsum
  have hx : (x : ZMod q) ≠ 0 := by
    intro hz
    have hnz : (2 : ℕ)^h ≠ 0 := by positivity
    have hp : (z : ZMod q) ^ (2 ^ h) = 0 := by simpa [hz, hnz] using hsum
    have hz' : (z : ZMod q) = 0 := by
      by_contra ha
      exact pow_ne_zero _ ha hp
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp hz) ((ZMod.natCast_eq_zero_iff _ _).mp hz')) cop
  let u := (z : ZMod q) / (x : ZMod q)
  have hu : u ^ (2 ^ h) = -1 := by
    dsimp [u]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hx)]
    linear_combination hsum
  have htwo : (2 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hodd))
  change orderOf u = _
  apply orderOf_eq_prime_pow (p := 2) (n := h)
  · intro hbad
    apply htwo
    linear_combination hu - hbad
  · rw [pow_succ (2 : ℕ) h, pow_mul, hu]
    norm_num

/-- Every quartic (or higher binary) layer contributes an odd prime, forced into
the residue class 1 modulo its level's power of two. -/
theorem prime_on_binary_chord {x z b j t h : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (hh : 0 < h) (hlt : h < t)
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b ∧
      q ∣ z ^ (2 ^ h) + x ^ (2 ^ h) ∧ 2 ^ (h+1) ∣ q - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  subst h
  have hz : 1 < z := by omega
  have hxp : 0 < x ^ (2 ^ k) := by positivity
  have hzp : 1 < z ^ (2 ^ k) := Nat.one_lt_pow (by positivity) hz
  have hcop := (cop.pow_left (2 ^ k)).pow_right (2 ^ k)
  have hbound : 2 < (x ^ (2 ^ k)) ^ 2 + (z ^ (2 ^ k)) ^ 2 := by nlinarith
  obtain ⟨q, hq, ho, hd⟩ := odd_factor_of_four_free hbound (four_not_dvd_square_pair hcop)
  have hch : q ∣ z ^ (2 ^ (k+1)) + x ^ (2 ^ (k+1)) := by
    simpa only [pow_succ (2 : ℕ) k, pow_mul, Nat.add_comm] using hd
  let : Fact q.Prime := ⟨hq⟩
  have hord := order_on_binary_chord cop hq ho hch
  have hu : (z : ZMod q) / (x : ZMod q) ≠ 0 := by
    intro he
    rw [he, orderOf_zero] at hord
    have : 1 < 2 ^ (k+1+1) := Nat.one_lt_pow (by omega) (by decide)
    omega
  exact ⟨q, hq, ho, chord_prime_dvd_base hq hlt hch eqn, hch,
    hord ▸ ZMod.orderOf_dvd_card_sub_one hu⟩

/-- Two fourth-power marks (on an input and the output) force at least two
distinct primes on the remaining base, for an arbitrary positive exponent. -/
theorem two_primes_of_quartic_chords {x z b j : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (eqn : x ^ 4 + b ^ j = z ^ 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b ∧ q ∣ b ∧ 4 ∣ q - 1 := by
  obtain ⟨q, hq, ho, hqb, hqs, hqmod⟩ :=
    prime_on_binary_chord (t := 2) (h := 1) hx hxz cop (by decide) (by decide) eqn
  obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (by omega : z + x ≠ 1)
  have hps : p ∣ z ^ (2^0) + x ^ (2^0) := by simpa using hpz
  refine ⟨p, q, hp, hq, ?_, chord_prime_dvd_base (t := 2) hp (by decide) hps eqn, hqb, hqmod⟩
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have h₀ := order_on_binary_chord (h := 0) cop hp ho hps
  have h₁ := order_on_binary_chord (h := 1) cop hp ho hqs
  norm_num at h₀ h₁
  omega

/-- Distinct levels on the same pair of primitive endpoints produce distinct
primes on the remaining base. Only the first chord is allowed to contribute 2. -/
theorem distinct_binary_chord_primes {x z b j t : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    ∃ P : Fin t → ℕ, Function.Injective P ∧ ∀ h : Fin t,
      (P h).Prime ∧ P h ∣ b ∧ P h ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) ∧
      (0 < h.val → P h ≠ 2 ∧ 2 ^ (h.val + 1) ∣ P h - 1) := by
  classical
  have each (h : Fin t) : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧
      p ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) ∧
      (0 < h.val → p ≠ 2 ∧ 2 ^ (h.val + 1) ∣ p - 1) := by
    by_cases hz : h.val = 0
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : z+x ≠ 1)
      have hd' : p ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) := by simpa [hz] using hd
      exact ⟨p, hp, chord_prime_dvd_base hp h.isLt hd' eqn, hd', by omega⟩
    · obtain ⟨p,hp,ho,hb,hd,hmod⟩ := prime_on_binary_chord hx hxz cop
        (Nat.pos_of_ne_zero hz) h.isLt eqn
      exact ⟨p, hp, hb, hd, fun _ => ⟨ho,hmod⟩⟩
  choose P prime prop using each
  have apart (h k : Fin t) (hk : h.val < k.val) : P h ≠ P k := by
    intro he
    let : Fact (P k).Prime := ⟨prime k⟩
    have ho := ((prop k).2.2 (by omega)).1
    have hh := order_on_binary_chord (h := h.val) cop (prime k) ho (he ▸ (prop h).2.1)
    have hK := order_on_binary_chord (h := k.val) cop (prime k) ho (prop k).2.1
    have hhK := (Nat.pow_right_inj (by decide : 1 < 2)).mp (hh.symm.trans hK)
    omega
  refine ⟨P, ?_, fun h => ⟨prime h, prop h⟩⟩
  intro h k he
  apply Fin.ext
  by_contra hd
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact apart h k hlt he
  · exact apart k h hgt he.symm

/-- If the first leg and the output both have a fourth-power lift and their
bases are coprime, the other base cannot be any power of a single prime. -/
theorem no_prime_power_between_fourth_marks {a b c i j r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime c)
    (hA : ∃ x : ℕ, a ^ i = x ^ 4) (hC : ∃ z : ℕ, c ^ r = z ^ 4)
    (hB : ∃ p k : ℕ, p.Prime ∧ b = p ^ k) : a ^ i + b ^ j ≠ c ^ r := by
  rintro he
  obtain ⟨x, hx⟩ := hA
  obtain ⟨z, hz⟩ := hC
  obtain ⟨p, k, hp, hbpk⟩ := hB
  have hpos : 0 < x := by
    have hxa : 0 < a ^ i := by positivity
    by_contra h
    have hzero : x = 0 := by omega
    simp [hzero] at hx
    omega
  have hrts : x.Coprime z := by
    by_contra h
    obtain ⟨l,hl,hlx,hlz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hla := hl.dvd_of_dvd_pow (hx ▸ dvd_pow hlx (by decide : (4:ℕ) ≠ 0))
    have hlc := hl.dvd_of_dvd_pow (hz ▸ dvd_pow hlz (by decide : (4:ℕ) ≠ 0))
    exact (Nat.not_coprime_of_dvd_of_dvd hl.one_lt hla hlc) cop
  rw [hx, hz] at he
  have hlt : x < z := by
    apply lt_of_not_ge
    intro hle
    have hpge := Nat.pow_le_pow_left hle 4
    have hbj : 0 < b ^ j := by positivity
    omega
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, _⟩ := two_primes_of_quartic_chords hpos hlt hrts he
  rw [hbpk] at h₁ h₂
  exact hne (((Nat.prime_dvd_prime_iff_eq hp₁ hp).mp (hp₁.dvd_of_dvd_pow h₁)).trans
    ((Nat.prime_dvd_prime_iff_eq hp₂ hp).mp (hp₂.dvd_of_dvd_pow h₂)).symm)

end BealLayers

namespace BealLayers

/-- A forced lower bound on the remaining base, quadratic in the exponent
of the binary depth on a logarithmic scale. -/
theorem height_of_binary_chords {x z b j t : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (cop : x.Coprime z)
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    2 ^ (t * (t + 1) / 2) ≤ b := by
  classical
  obtain ⟨P, inj, hP⟩ := distinct_binary_chord_primes hx hxz cop eqn
  have lower (h : Fin t) : 2 ^ (h.val + 1) ≤ P h := by
    by_cases hz : h.val = 0
    · simpa [hz] using (hP h).1.two_le
    · have hp := (hP h).1.two_le
      have hd := ((hP h).2.2.2 (Nat.pos_of_ne_zero hz)).2
      exact le_trans (Nat.le_of_dvd (by omega) hd) (Nat.sub_le _ _)
  have divides : (∏ h, P h) ∣ b := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro h k hne
      apply Nat.coprime_iff_isRelPrime.mp
      apply ((hP h).1.coprime_iff_not_dvd).mpr
      intro hd
      exact hne (inj ((Nat.prime_dvd_prime_iff_eq (hP h).1 (hP k).1).mp hd))
    · exact fun h => (hP h).2.1
  have exps : (∑ h : Fin t, (h.val + 1)) = t * (t+1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k+1) t, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    apply Nat.eq_div_of_mul_eq_left (by decide)
    rw [Nat.add_mul, Finset.sum_range_id_mul_two]
    cases t with
    | zero => simp
    | succ t =>
      simp
      ring
  calc
    2 ^ (t * (t + 1) / 2) = ∏ h : Fin t, 2 ^ (h.val + 1) := by
      rw [← exps, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ h, P h := Finset.prod_le_prod' (fun h _ => lower h)
    _ ≤ b := Nat.le_of_dvd hb divides

end BealLayers

namespace BealLayers

/-- The two alternatives are the marks of the mixed-exponent H2 reduction. -/
def ConicPowerMark (k d u : ℕ) : Prop :=
  (k = 4 ∧ d = 1 ∧ ∃ t : ℕ, u = t ^ 2) ∨ (k.Prime ∧ Odd k ∧ u = d ^ (k / 2))

private theorem fixed_mark {k d u U : ℕ} (hk : k ≠ 4)
    (hu : ConicPowerMark k d u) (hU : ConicPowerMark k d U) : u = U := by
  rcases hu with ⟨h, _⟩ | ⟨_, _, h⟩
  · exact (hk h).elim
  rcases hU with ⟨h', _⟩ | ⟨_, _, h'⟩
  · exact (hk h').elim
  exact h.trans h'.symm

private theorem integral_conic_of_rat {d e f u v w : ℕ} (hw : 0 < w)
    (eqn : (d : ℚ) * ((u : ℚ)/w)^2 + (e : ℚ) * ((v : ℚ)/w)^2 = f) :
    d * u^2 + e * v^2 = f * w^2 := by
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp [hw'] at eqn
  rw [Nat.mul_comm f]
  exact_mod_cast eqn

private theorem weighted_square_unique {d u v : ℕ} (hd : 0 < d)
    (h : d * u ^ 2 = d * v ^ 2) : u = v :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hd h)

/-- Fix the coefficients and signature, allowing at most one fourth exponent.
There is at most one positive marked triple on the entire rational conic. -/
theorem fixed_conic_unique_power_marks {d e f i j r u v w U V W : ℕ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hw : 0 < w) (hW : 0 < W)
    (hfixed : (i ≠ 4 ∧ j ≠ 4) ∨ (i ≠ 4 ∧ r ≠ 4) ∨ (j ≠ 4 ∧ r ≠ 4))
    (hu : ConicPowerMark i d u) (hv : ConicPowerMark j e v) (hz : ConicPowerMark r f w)
    (hU : ConicPowerMark i d U) (hV : ConicPowerMark j e V) (hZ : ConicPowerMark r f W)
    (h : (d : ℚ) * ((u : ℚ)/w)^2 + (e : ℚ) * ((v : ℚ)/w)^2 = f)
    (h' : (d : ℚ) * ((U : ℚ)/W)^2 + (e : ℚ) * ((V : ℚ)/W)^2 = f) :
    u = U ∧ v = V ∧ w = W := by
  have k := integral_conic_of_rat hw h
  have k' := integral_conic_of_rat hW h'
  rcases hfixed with ⟨hi,hj⟩ | ⟨hi,hr⟩ | ⟨hj,hr⟩
  · obtain rfl := fixed_mark hi hu hU
    obtain rfl := fixed_mark hj hv hV
    exact ⟨rfl, rfl, weighted_square_unique hf (k.symm.trans k')⟩
  · obtain rfl := fixed_mark hi hu hU
    obtain rfl := fixed_mark hr hz hZ
    exact ⟨rfl, weighted_square_unique he (Nat.add_left_cancel (k.trans k'.symm)), rfl⟩
  · obtain rfl := fixed_mark hj hv hV
    obtain rfl := fixed_mark hr hz hZ
    exact ⟨weighted_square_unique hd (Nat.add_right_cancel (k.trans k'.symm)), rfl, rfl⟩

/-- If one input and the output carry fourth exponents, the other powered
input is a fixed positive integer N. Its factorizations give an exact
description of every possible pair of remaining bases x,z. -/
theorem fourth_power_gap_divisors_iff {N x z : ℕ} (hN : 0 < N) :
    x ^ 4 + N = z ^ 4 ↔ ∃ h ∈ N.divisors,
      2 * x ^ 2 + h = N / h ∧ 2 * z ^ 2 = N / h + h := by
  constructor
  · intro eqn
    have hxz : x ^ 2 < z ^ 2 := by nlinarith
    let h := z ^ 2 - x ^ 2
    have hh : 0 < h := Nat.sub_pos_of_lt hxz
    have hsum : h + x ^ 2 = z ^ 2 := Nat.sub_add_cancel hxz.le
    have fac : h * (z ^ 2 + x ^ 2) = N := by nlinarith [congrArg (fun n => n*n) hsum]
    have hdvd : h ∣ N := ⟨z ^ 2 + x ^ 2, fac.symm⟩
    have hdiv : N / h = z ^ 2 + x ^ 2 := by rw [← fac, Nat.mul_div_cancel_left _ hh]
    exact ⟨h, Nat.mem_divisors.mpr ⟨hdvd, hN.ne'⟩, by omega, by omega⟩
  · rintro ⟨h, hdiv, hx, hz⟩
    have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdiv)
    nlinarith only [hmul, congrArg (fun n => n*n) hx, congrArg (fun n => n*n) hz,
      congrArg (fun n => n * h) hx, congrArg (fun n => n * h) hz]

/-- A finite test on the complementary powered value, with both fourth
power bases recovered by integer square roots of explicit half-sums. -/
theorem fixed_fourth_power_fiber_iff {N : ℕ} (hN : 0 < N) :
    (∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x ^ 4 + N = z ^ 4) ↔
    ∃ h ∈ N.divisors,
      let k := N / h
      h < k ∧ 2 * (Nat.sqrt ((k - h) / 2)) ^ 2 + h = k ∧
        2 * (Nat.sqrt ((k + h) / 2)) ^ 2 = k + h := by
  constructor
  · rintro ⟨x,z,hx,_,eqn⟩
    obtain ⟨h,hh,hs,ht⟩ := (fourth_power_gap_divisors_iff hN).mp eqn
    refine ⟨h, hh, ?_⟩
    dsimp only
    have hx2 := Nat.pow_pos (n := 2) hx
    have ex : (N / h - h) / 2 = x ^ 2 := by omega
    have ez : (N / h + h) / 2 = z ^ 2 := by omega
    rw [ex, ez]
    simpa using (show h < N / h ∧ 2 * x ^ 2 + h = N / h ∧ 2 * z ^ 2 = N / h + h from
      ⟨by omega, hs, ht⟩)
  · rintro ⟨h,hh,hlt,hx,hz⟩
    let x := Nat.sqrt ((N / h - h) / 2)
    let z := Nat.sqrt ((N / h + h) / 2)
    change 2 * x ^ 2 + h = N / h at hx
    change 2 * z ^ 2 = N / h + h at hz
    have px : 0 < x := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero] at hx; omega
    have pz : 0 < z := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero] at hz; omega
    exact ⟨x, z, px, pz, (fourth_power_gap_divisors_iff hN).mpr ⟨h, hh, hx, hz⟩⟩

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1.H2 := by
  intro a b c i j r ha hb hcop hA hC hB
  exact BealLayers.no_prime_power_between_fourth_marks ha hb hcop hA hC hB
