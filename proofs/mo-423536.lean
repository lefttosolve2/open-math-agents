import OMAStatements.S_mo_423536
import Mathlib

open OMA.S_mo_423536

namespace OMA.P_mo_423536

instance : DecidableEq Hurwitz := fun
  | ⟨a, b, c, d⟩, ⟨e, f, g, h⟩ =>
    decidable_of_iff (a = e ∧ b = f ∧ c = g ∧ d = h) (by simp only [Hurwitz.mk.injEq])

lemma assoc (p q r : Hurwitz) : hmul (hmul p q) r = hmul p (hmul q r) := by
  cases p <;> cases q <;> cases r
  simp only [hmul, Hurwitz.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma conj_mul (q : Hurwitz) :
    hmul q (hconj q) = ⟨nrd q, 0, 0, 0⟩ ∧ hmul (hconj q) q = ⟨nrd q, 0, 0, 0⟩ := by
  cases q
  simp only [hmul, hconj, nrd, Hurwitz.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

lemma norm_mul (p q : Hurwitz) : nrd (hmul p q) = nrd p * nrd q := by
  cases p <;> cases q
  simp only [hmul, nrd]
  ring

lemma norm_nonneg (q : Hurwitz) : 0 ≤ nrd q ∧ (nrd q = 0 ↔ q = hZero) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [nrd, hZero, Hurwitz.mk.injEq]
  have ha := sq_nonneg (2 * a + d)
  have hb := sq_nonneg (2 * b + d)
  have hc := sq_nonneg (2 * c + d)
  have hd := sq_nonneg d
  refine ⟨by linarith only [show 0 ≤ (2*a+d)^2 + (2*b+d)^2 + (2*c+d)^2 + d^2 by positivity,
    show (2*a+d)^2 + (2*b+d)^2 + (2*c+d)^2 + d^2 =
      4*(a*a+b*b+c*c+d*d+(a+b+c)*d) by ring], ?_⟩
  constructor
  · intro h
    have he : (2*a+d)^2 = 0 ∧ (2*b+d)^2 = 0 ∧ (2*c+d)^2 = 0 ∧ d^2 = 0 :=
      ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    simp only [pow_eq_zero_iff (by decide : 2 ≠ 0)] at he
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

lemma cancel_q (q u v : Hurwitz) (hn : 0 < nrd q) (h : hmul u q = hmul v q) : u = v := by
  have H := congrArg (fun w => hmul w (hconj q)) h
  simp only [assoc, (conj_mul q).1] at H
  cases u
  cases v
  simp only [hmul, mul_zero, sub_zero, add_zero, zero_add, zero_mul, Hurwitz.mk.injEq] at H ⊢
  exact ⟨mul_right_cancel₀ hn.ne' H.1, mul_right_cancel₀ hn.ne' H.2.1,
    mul_right_cancel₀ hn.ne' H.2.2.1, mul_right_cancel₀ hn.ne' H.2.2.2⟩

lemma sqmod (a : Int) : (a*a) % 2 = a % 2 := by
  rw [Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide

lemma pi_dvd (q : Hurwitz) : nrd q % 2 = 0 ↔ ∃ p, q = hmul p hPi := by
  constructor
  · obtain ⟨a, b, c, d⟩ := q
    intro hn
    change (a*a+b*b+c*c+d*d+(a+b+c)*d) % 2 = 0 at hn
    have hsa := sqmod a
    have hsb := sqmod b
    have hsc := sqmod c
    have hsd := sqmod d
    have hprod := Int.mul_emod (a+b+c) d 2
    have hd : d % 2 = 0 := by
      by_contra h
      have hd : d % 2 = 1 := by omega
      rw [hd, mul_one, Int.emod_emod] at hprod
      omega
    rw [hd, mul_zero] at hprod
    have habc : (a+b+c) % 2 = 0 := by omega
    let z := -d / 2
    let w := c - 2*z
    refine ⟨⟨(a+b-2*z-w)/2, (b-a-w)/2, z, w⟩, ?_⟩
    simp only [hmul, hPi, mul_one, mul_zero, add_zero, sub_zero, Hurwitz.mk.injEq, z, w]
    omega
  · rintro ⟨p, rfl⟩
    rw [norm_mul]
    change (nrd p * 2) % 2 = 0
    omega

def box (a b c d : Fin 7) : Hurwitz :=
  ⟨(a.val : Int)-3, (b.val : Int)-3, (c.val : Int)-3, (d.val : Int)-3⟩

lemma small (x : Int) (h : x*x ≤ 12) : -3 ≤ x ∧ x ≤ 3 := by
  constructor <;> by_contra! hx
  · nlinarith [mul_nonneg (show 0 ≤ -x-4 by omega) (show 0 ≤ -x+4 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x+4 by omega)]

lemma box_cover (q : Hurwitz) (h : nrd q ≤ 3) : ∃ a b c d, q = box a b c d := by
  obtain ⟨a, b, c, d⟩ := q
  change a*a+b*b+c*c+d*d+(a+b+c)*d ≤ 3 at h
  have ha := sq_nonneg (2*a+d)
  have hb := sq_nonneg (2*b+d)
  have hc := sq_nonneg (2*c+d)
  have hd := sq_nonneg d
  have ba := small a (by nlinarith [sq_nonneg (2*a+2*d)])
  have bb := small b (by nlinarith [sq_nonneg (2*b+2*d)])
  have bc := small c (by nlinarith [sq_nonneg (2*c+2*d)])
  have bd := small d (by nlinarith)
  refine ⟨⟨(a+3).toNat, by omega⟩, ⟨(b+3).toNat, by omega⟩,
    ⟨(c+3).toNat, by omega⟩, ⟨(d+3).toNat, by omega⟩, ?_⟩
  simp only [box, Hurwitz.mk.injEq]
  omega

def unitAt (i : Fin 24) : Hurwitz := hurwitzUnits.get i
def repAt (j : Fin 4) : Hurwitz := norm3Reps.get j

set_option maxHeartbeats 0 in
lemma units_box : ∀ a b c d, nrd (box a b c d) = 1 → box a b c d ∈ hurwitzUnits := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma reps_box : ∀ a b c d, nrd (box a b c d) = 3 →
    ∃ i j, box a b c d = hmul (unitAt i) (repAt j) := by
  decide +kernel

lemma units_iff (q : Hurwitz) : nrd q = 1 ↔ q ∈ hurwitzUnits := by
  constructor
  · intro hn
    obtain ⟨a, b, c, d, rfl⟩ := box_cover q (by omega)
    exact units_box a b c d hn
  · intro h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    exact (by decide +kernel : ∀ i, nrd (unitAt i) = 1) i

lemma reps_iff (q : Hurwitz) :
    nrd q = 3 ↔ ∃ u, u ∈ hurwitzUnits ∧ ∃ r, r ∈ norm3Reps ∧ q = hmul u r := by
  constructor
  · intro hn
    obtain ⟨a, b, c, d, rfl⟩ := box_cover q (by omega)
    obtain ⟨i, j, hij⟩ := reps_box a b c d hn
    exact ⟨unitAt i, List.mem_iff_get.mpr ⟨i, rfl⟩, repAt j, List.mem_iff_get.mpr ⟨j, rfl⟩, hij⟩
  · rintro ⟨u, hu, r, hr, rfl⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    rw [norm_mul, (units_iff u).mpr hu, one_mul]
    exact (by decide +kernel : ∀ j, nrd (repAt j) = 3) j

set_option maxHeartbeats 0 in
lemma reps_unique : ∀ i j k l, hmul (unitAt i) (repAt j) = hmul (unitAt k) (repAt l) →
    unitAt i = unitAt k ∧ repAt j = repAt l := by
  decide +kernel

open Finset ArithmeticFunction

lemma aux_sum (n : Nat) (hn : n ≠ 0) (f : Nat → Nat) (k : Nat) :
    sumDivsAux n f k = ∑ d ∈ range (k+1), if d ∣ n then f d else 0 := by
  induction k with
  | zero => simp [sumDivsAux, hn]
  | succ k ih =>
    rw [sumDivsAux, sum_range_succ, ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

lemma div_sum (n : Nat) (hn : n ≠ 0) (f : Nat → Nat) :
    sumDivs n f = ∑ d ∈ n.divisors, f d := by
  rw [sumDivs, aux_sum n hn, ← sum_filter, Nat.filter_dvd_eq_divisors hn]

def oddWeight (d : Nat) : Nat := if d % 2 = 1 then d else 0

lemma odd_sum (n : Nat) (hn : n ≠ 0) :
    sigma1Odd n = ∑ d ∈ n.divisors.filter (fun d => d % 2 = 1), d := by
  rw [sigma1Odd, div_sum n hn, sum_filter]

lemma double_sums (m : Nat) (hm : 1 ≤ m) :
    sigma1Odd (2*m) = sigma1Odd m ∧ sigma1Odd (2*m) + 2*sigma1 m = sigma1 (2*m) := by
  have hm0 : m ≠ 0 := by omega
  have hd0 : 2*m ≠ 0 := by omega
  have hfilter : (2*m).divisors.filter (fun d => d % 2 = 1) =
      m.divisors.filter (fun d => d % 2 = 1) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Ne, hm0, hd0, not_false_eq_true, and_true]
    refine ⟨fun ⟨h, ho⟩ => ⟨?_, ho⟩, fun ⟨h, ho⟩ => ⟨dvd_mul_of_dvd_right h 2, ho⟩⟩
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).dvd_of_dvd_mul_left h
  refine ⟨by rw [odd_sum _ hd0, odd_sum _ hm0, hfilter], ?_⟩
  have he : (∑ d ∈ m.divisors, 2*d) =
      ∑ d ∈ (2*m).divisors.filter (fun d => ¬ d % 2 = 1), d := by
    refine sum_bij (fun d _ => 2*d) ?_ ?_ ?_ (by intros; rfl)
    · intro d h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors h), hd0⟩,
        by omega⟩
    · intros
      omega
    · intro d h
      obtain ⟨hmem, hp⟩ := mem_filter.mp h
      have hd : 2*(d/2) = d := by omega
      refine ⟨d/2, Nat.mem_divisors.mpr ⟨?_, hm0⟩, hd⟩
      apply (mul_dvd_mul_iff_left (by decide : (2 : Nat) ≠ 0)).mp
      rw [hd]
      exact Nat.dvd_of_mem_divisors hmem
  rw [odd_sum _ hd0, sigma1, sigma1, div_sum _ hm0, div_sum _ hd0, mul_sum, he]
  exact sum_filter_add_sum_filter_not _ _ _

lemma odd_eq (n : Nat) (hn : n % 2 = 1) : sigma1Odd n = sigma1 n := by
  have hn0 : n ≠ 0 := by omega
  rw [odd_sum _ hn0, sigma1, div_sum _ hn0]
  congr 1
  ext d
  simp only [mem_filter, and_iff_left_iff_imp]
  intro hd
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
  exact Nat.odd_iff.mp ((Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr hn)).1)

def oddArith : ArithmeticFunction Nat := ⟨oddWeight, rfl⟩

lemma odd_mult : oddArith.IsMultiplicative := by
  refine ⟨rfl, ?_⟩
  intro m n _
  change oddWeight (m*n) = oddWeight m * oddWeight n
  simp only [oddWeight, ← Nat.odd_iff, Nat.odd_mul]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm, hn]

lemma odd_convolution (n : Nat) (hn : n ≠ 0) : sigma1Odd n = (oddArith * ArithmeticFunction.zeta) n := by
  rw [sigma1Odd, div_sum _ hn, mul_zeta_apply]
  rfl

end OMA.P_mo_423536

open OMA.P_mo_423536

theorem OMA.solution : type_of% @OMA.S_mo_423536.main := by
  refine ⟨assoc, ?_, conj_mul, norm_mul, norm_nonneg, cancel_q, ⟨rfl, by decide +kernel, units_iff⟩,
    ⟨rfl, pi_dvd⟩, ⟨by decide +kernel, reps_iff, ?_⟩,
    fun m hm => (double_sums m hm).1, odd_eq, fun m hm => (double_sums m hm).2, ?_, ?_⟩
  · intro q
    cases q
    simp [hmul, hOne]
  · intro u v r s hu hv hr hs h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hs
    exact reps_unique i j k l h
  · intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hk : 1 ≤ (2 : Nat)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [pow_succ, mul_comm, (double_sums _ hk).1, ih]
  · intro m n hm hn h
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    rw [odd_convolution (m*n) (mul_ne_zero hm0 hn0), odd_convolution m hm0, odd_convolution n hn0]
    exact (odd_mult.mul ArithmeticFunction.isMultiplicative_zeta).map_mul_of_coprime h
