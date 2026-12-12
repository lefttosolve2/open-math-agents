import OMAReductions.R_oeis_a350755_R1_H2_R1
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-
# A seventh-power obstruction for Kaprekar primes (OEIS A350755)

The main independent result here is KaprekarLift.no_seven: the decimal
split width of a prime Kaprekar number cannot be divisible by seven.
Together with the fifth-power argument in PR #272968, this forces the
least prime divisor of any remaining mixed width to be at least eleven.

Set y=10^a-1 and P=((1+y)^7-1)/y, W=(P-7)/y. For width 7a the
decimal cofactor has the form y*h, with P=h+y*h^2*k. Thus h=7+y*t
and h^2 divides W-t. The proof constructs polynomials G in y,t with
h^e dividing G(y,t), yet 0 < G(y,t) < h^e. It covers all a at once
above a cutoff, using six ranges for t^4, and checks the smaller a by
integer interval certificates. No factorization of large repunits is
assumed.

SevenCore proves the common Hasse coefficient test. SevenWeight bounds
the nonleading monomials in the six ranges. PackedPoly certifies the
required polynomial identities by a single evaluation per identity at
a large power of two, with a proved bound that precludes cancellation
by carries. For a <= 16, SevenSmall uses the same Hasse test directly
at the relevant integer. All closed computations use kernel reduction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/272968 (earlier fifth-power obstruction by the same contributor).
namespace KaprekarFive

/-- If h = 5 + tY divides the fifth cyclotomic value at Y + 1, then
h divides (5 - t)^5 + t^5 for t ≤ 5. -/
private theorem small_cofactor {Y h t : ℕ} (hy : 99999 ≤ Y)
    (ht : h = 5 + Y * t) (htpos : 0 < t) (htle : t ≤ 5)
    (hpow : (Y + 1)^5 ≡ 1 [MOD h]) : False := by
  let u := 5 - t
  have hu : u + t = 5 := Nat.sub_add_cancel htle
  have hs : t * (Y + 1) + u = h := by linarith only [ht, hu]
  have hd : h ∣ (t * (Y + 1))^5 + u^5 := by
    rw [← hs]
    exact Odd.nat_add_dvd_pow_add_pow _ _ ⟨2, rfl⟩
  have hx : (t * (Y + 1))^5 ≡ t^5 [MOD h] := by
    rw [mul_pow]
    simpa only [Nat.mul_one] using hpow.mul_left (t^5)
  have hd' : h ∣ t^5 + u^5 := Nat.modEq_zero_iff_dvd.mp
    ((hx.symm.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hpos : 0 < t^5 + u^5 := Nat.add_pos_left (Nat.pow_pos htpos) _
  have hle := Nat.le_of_dvd hpos hd'
  have htt := Nat.pow_le_pow_left htle 5
  have huu := Nat.pow_le_pow_left (show u ≤ 5 by omega) 5
  have hY := Nat.le_mul_of_pos_right Y htpos
  omega

/-- The first two nonconstant coefficients of the fifth cyclotomic value
control the size of the cofactor and of the quotient. -/
private theorem quotient_bound {Y h t k : ℕ} (hy : 99999 ≤ Y)
    (ht : h = 5 + Y * t)
    (he : Y^3 + 5*Y^2 + 10*Y + 10 = t + h^2*k) :
    8 * (t^2 * k) < 9 * Y := by
  have hsmall : 8 * (Y^3 + 5*Y^2 + 10*Y + 10) < 9 * Y^3 := by
    linarith only [hy, Nat.mul_le_mul_right Y hy, Nat.mul_le_mul_right (Y^2) hy]
  have hpow := Nat.pow_le_pow_left (show Y * t ≤ h by omega) 2
  have hmul := Nat.mul_le_mul_right k hpow
  have hh : Y^2 * (8 * (t^2 * k)) < Y^2 * (9 * Y) := by
    linarith only [he, hsmall, hmul, Nat.zero_le t]
  exact Nat.lt_of_mul_lt_mul_left hh

/-- The fifth-power obstruction, independent of the original decimal base. -/
theorem residual {Y h k : ℕ} (hy : 99999 ≤ Y) (_hh : 0 < h) (hk : 0 < k)
    (he : Y^4 + 5*Y^3 + 10*Y^2 + 10*Y + 5 = h + Y*h^2*k) : False := by
  have hmod : h ≡ 5 [MOD Y] := by
    calc
      h ≡ Y * (h^2*k) + h [MOD Y] := Nat.ModEq.modulus_mul_add.symm
      _ = Y * (Y^3 + 5*Y^2 + 10*Y + 10) + 5 := by linarith only [he]
      _ ≡ 5 [MOD Y] := Nat.ModEq.modulus_mul_add
  let t := h / Y
  have ht : h = 5 + Y * t := by
    have hm : h % Y = 5 := Eq.trans hmod (Nat.mod_eq_of_lt (by omega : 5 < Y))
    exact (Nat.mod_add_div h Y).symm.trans (congrArg (· + Y * t) hm)
  have hq : Y^3 + 5*Y^2 + 10*Y + 10 = t + h^2*k := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Y)
    linarith only [he, ht]
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro ht0
    have hh5 : h = 5 := by simpa [ht0] using ht
    rw [hh5, ht0] at hq
    have hd : 5 ∣ Y^3 := by omega
    obtain ⟨z, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow hd
    have hbad : 25 * (5*z^3 + 5*z^2 + 2*z) + 10 = 25*k := by linarith only [hq]
    omega
  have ht6 : 6 ≤ t := by
    by_contra! hlt
    have hpow : (Y + 1)^5 ≡ 1 [MOD h] := by
      rw [show (Y + 1)^5 = h * (Y + Y^2*h*k) + 1 by
        linarith only [congrArg (Y * ·) he]]
      exact Nat.ModEq.modulus_mul_add
    exact small_cofactor hy ht htpos (by omega) hpow
  have hb := quotient_bound hy ht hq
  have hkt := Nat.mul_le_mul_right k (Nat.pow_le_pow_left ht6 2)
  have ht2 := Nat.le_mul_of_pos_right (t^2) hk
  have ht8 : 8*t < Y := by
    by_contra! hle
    have ht9 : 9 ≤ t := by omega
    have hs : 9*t ≤ t^2 := by simpa only [sq] using Nat.mul_le_mul_right t ht9
    omega
  have hbnd : t + 25*k < Y := by omega
  have hm : t + 25*k ≡ 10 [MOD Y] := by
    calc
      t + 25*k ≡ t + h^2*k [MOD Y] := ((hmod.pow 2).mul_right k).symm.add_left _
      _ = Y^3 + 5*Y^2 + 10*Y + 10 := hq.symm
      _ = Y * (Y^2 + 5*Y + 10) + 10 := by ring
      _ ≡ 10 [MOD Y] := Nat.ModEq.modulus_mul_add
  rw [Nat.ModEq, Nat.mod_eq_of_lt hbnd, Nat.mod_eq_of_lt (by omega : 10 < Y)] at hm
  omega

end KaprekarFive

namespace KaprekarLift

/-- Geometric quotient of ((Y+1)^r-1) by Y, without division. -/
private def geom (Y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => geom Y n * (Y+1) + 1

theorem geom_mul (Y r : ℕ) : (Y+1)^r = 1 + Y * geom Y r := by
  induction r with
  | zero => simp [geom]
  | succ n ih => rw [pow_succ,ih,geom]; ring

theorem geom_mod (Y r : ℕ) : geom Y r % Y = r % Y := by
  induction r with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, show geom Y n * (Y+1) + 1 = (geom Y n + 1) + geom Y n * Y by ring,
        Nat.add_mul_mod_self_right, Nat.add_mod (geom Y n), ih, ← Nat.add_mod]

/-- Peel off the complete factor Y of the decimal cofactor. -/
theorem peel {Y r p s k : ℕ} (hy : r < Y) (hr : 2 ≤ r) (hp : p.Prime)
    (hk : 0 < k) (he : (Y+1)^r = 1 + p*s) (hcong : p = 1+s*k) :
    ∃ h t : ℕ, 0 < h ∧ s = Y*h ∧ h = r + Y*t ∧ geom Y r = p*h := by
  have hsp : s < p := by have := Nat.le_mul_of_pos_right s hk; omega
  have hyp : Y < p := by
    by_contra! hn
    have hle := Nat.pow_le_pow_right (by omega : 0 < Y+1) hr
    nlinarith [Nat.mul_le_mul hn (show s ≤ Y by omega)]
  have hfac : Y * geom Y r = p*s := by
    rw [geom_mul] at he
    exact Nat.add_left_cancel he
  have hd : p ∣ Y * geom Y r := ⟨s,hfac⟩
  have hg := (hp.dvd_mul.mp hd).resolve_left
    (fun h => (not_le.mpr hyp) (Nat.le_of_dvd (by omega) h))
  obtain ⟨h,hg⟩ := hg
  have hs : s = Y*h := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hfac,hg]
    ring
  have hm := geom_mod Y r
  rw [hg,hcong,hs,show (1 + Y*h*k)*h = h + (h*k*h)*Y by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at hm
  have hh := Nat.mod_add_div h Y
  rw [hm] at hh
  exact ⟨h,h/Y,by omega,hs,hh.symm,hg⟩

/-- All widths divisible by five and at least 25 are excluded, even mixed widths. -/
theorem no_fifth {a p s k : ℕ} (ha : 5 ≤ a) (hp : p.Prime) (hk : 0 < k)
    (he : 10^(a*5) = 1+p*s) (hcong : p=1+s*k) : False := by
  let Y := 10^a - 1
  have hb : 100000 ≤ 10^a := Nat.pow_le_pow_right (by decide : 0 < 10) ha
  have hy : 99999 ≤ Y := by unfold Y; omega
  have hid : 10^a = Y+1 := by unfold Y; omega
  rw [pow_mul,hid] at he
  obtain ⟨h,_,hh,hs,_,hg⟩ := peel (by omega : 5 < Y) (by decide) hp hk he hcong
  apply KaprekarFive.residual hy hh hk
  calc
    _ = geom Y 5 := by norm_num [geom]; ring
    _ = h + Y*h^2*k := by rw [hg,hcong,hs]; ring

end KaprekarLift


namespace SevenCore

private def val : List (ℕ × ℕ × ℤ) → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | (i,j,c)::ts, x, t => c*x^i*t^j + val ts x t

private def coeff (r : ℕ) : List (ℕ × ℕ × ℤ) → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | (i,j,c)::ts, x, w => (c*(Nat.choose j r : ℤ))*x^i*w^(j-r) + coeff r ts x w

private theorem expand_term (i j n : ℕ) (hn : j+1 ≤ n) (c x w t : ℤ) :
    c*x^i*t^j = ∑ r ∈ Finset.range n,
      (c*(Nat.choose j r : ℤ))*x^i*w^(j-r)*(t-w)^r := by
  have hex : t^j = ∑ r ∈ Finset.range (j+1),
      (t-w)^r * w^(j-r) * (Nat.choose j r : ℤ) := by
    simpa only [sub_add_cancel] using add_pow (t-w) w j
  rw [hex, Finset.mul_sum]
  have ht : (∑ r ∈ Finset.range n, (c*(Nat.choose j r : ℤ))*x^i*w^(j-r)*(t-w)^r) =
      ∑ r ∈ Finset.range (j+1), (c*(Nat.choose j r : ℤ))*x^i*w^(j-r)*(t-w)^r := by
    symm
    apply Finset.sum_subset (Finset.range_mono hn)
    intro r _ hr
    have hj : j < r := by
      rw [Finset.mem_range] at hr
      omega
    simp [Nat.choose_eq_zero_of_lt hj]
  rw [ht]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Finite Taylor expansion in the second variable. The cutoff may be
enlarged, since the binomial coefficients above a monomial's degree vanish. -/
private theorem expand_val (ts : List (ℕ × ℕ × ℤ)) (x w t : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      val ts x t = ∑ r ∈ Finset.range n, coeff r ts x w * (t-w)^r := by
  induction ts with
  | nil => exact ⟨0, fun n _ => by simp [val, coeff]⟩
  | cons a ts ih =>
    obtain ⟨i,j,c⟩ := a
    obtain ⟨N,hN⟩ := ih
    refine ⟨max (j+1) N, ?_⟩
    intro n hn
    obtain ⟨hj,hl⟩ := max_le_iff.mp hn
    simp only [val, coeff, add_mul, Finset.sum_add_distrib]
    rw [expand_term i j n hj c x w t, hN n hl]

/-- The low Hasse coefficients supply the missing factors of h.
All higher terms contain enough powers of t-w by themselves. -/
theorem hasse {p h w t x : ℤ} {e : ℕ} (ts : List (ℕ × ℕ × ℤ))
    (hp : h ∣ p) (hw : h^2 ∣ w-t)
    (hc : ∀ r : ℕ, 2*r < e → p^(e-2*r) ∣ coeff r ts x w) :
    h^e ∣ val ts x t := by
  obtain ⟨n,hn⟩ := expand_val ts x w t
  rw [hn n le_rfl]
  apply Finset.dvd_sum
  intro r _
  have hd : h^(2*r) ∣ (t-w)^r := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rw [← neg_sub w t]; exact dvd_neg.mpr hw) r
  by_cases hr : 2*r < e
  · have hm : h^(e-2*r) ∣ coeff r ts x w :=
      dvd_trans (pow_dvd_pow_of_dvd hp _) (hc r hr)
    have hv := mul_dvd_mul hm hd
    rwa [← pow_add, Nat.sub_add_cancel hr.le] at hv
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow h (by omega : e ≤ 2*r)) hd) _

end SevenCore

namespace SevenWeight

/-- The exponent loss measured in quarter powers of Y. -/
private def gap (e lo hi i j : ℕ) : ℕ :=
  4 * (e-1) + lo * (e-j) - (4*i + hi * (j-e))

private def fits (e lo hi : ℕ) (v : ℕ × ℕ × ℤ) : Bool :=
  decide (4 * v.1 + hi * (v.2.1-e) < 4 * (e-1) + lo * (e-v.2.1))

/-- Integer upper bound for the absolute value relative to Y^(e-1) t^e. -/
private def cost (e lo hi : ℕ) (v : ℕ × ℕ × ℤ) : ℤ :=
  let d := (10000 : ℤ) ^ gap e lo hi v.1 v.2.1
  (|v.2.2| + d - 1) / d

/-- The input list contains every term except the designated leading term. -/
private def check (e lo hi : ℕ) (C : ℤ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  decide (0 < e ∧ 2*C < 10^16 ∧ ts.all (fits e lo hi) = true ∧
    (ts.map (cost e lo hi)).sum < C)

private theorem monomial {e lo hi i j : ℕ} {Y t : ℤ}
    (hg : 4*i + hi*(j-e) < 4*(e-1) + lo*(e-j))
    (hY : 10^16 ≤ Y) (ht : 0 < t) (hl : Y^lo ≤ t^4) (hu : t^4 ≤ Y^hi) :
    (10000 : ℤ) ^ gap e lo hi i j * (Y^i * t^j) ≤ Y^(e-1) * t^e := by
  have hy : 0 < Y := by omega
  let g := gap e lo hi i j
  have heq : g + 4*i + hi*(j-e) = 4*(e-1) + lo*(e-j) := by
    dsimp [g, gap]
    omega
  have haux : Y^(g + 4*i) * (t^4)^j ≤ Y^(4*(e-1)) * (t^4)^e := by
    rcases le_total j e with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.add_zero] at heq
      rw [heq, pow_add, pow_mul Y lo]
      have hle := pow_le_pow_left₀ (show 0 ≤ Y^lo by positivity) hl (e-j)
      calc
        _ ≤ Y^(4*(e-1)) * (t^4)^(e-j) * (t^4)^j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
            (by positivity)
        _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero, Nat.add_zero] at heq
      have hle := pow_le_pow_left₀ (show 0 ≤ t^4 by positivity) hu (j-e)
      calc
        _ = Y^(g + 4*i) * (t^4)^(j-e) * (t^4)^e := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        _ ≤ Y^(g + 4*i) * (Y^hi)^(j-e) * (t^4)^e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
            (by positivity)
        _ = _ := by rw [← pow_mul, ← pow_add, heq]
  have h10 : (10000 : ℤ)^4 ≤ Y := by norm_num at hY ⊢; exact hY
  have hgp := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 10000^4) h10 g
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, mul_pow, pow_right_comm _ (gap e lo hi i j) 4,
    pow_right_comm Y i 4, pow_right_comm t j 4, pow_right_comm Y (e-1) 4,
    pow_right_comm t e 4, ← pow_mul Y 4 i, ← pow_mul Y 4 (e-1)]
  refine (mul_le_mul_of_nonneg_right hgp (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact haux

private theorem term_bound {e lo hi i j : ℕ} {Y t c : ℤ}
    (hf : fits e lo hi (i,j,c) = true)
    (hY : 10^16 ≤ Y) (ht : 0 < t) (hl : Y^lo ≤ t^4) (hu : t^4 ≤ Y^hi) :
    |c * Y^i * t^j| ≤ cost e lo hi (i,j,c) * (Y^(e-1) * t^e) := by
  have hy : 0 < Y := by omega
  let d := (10000 : ℤ) ^ gap e lo hi i j
  have hd : 0 < d := by dsimp [d]; positivity
  have hmo : d * (Y^i * t^j) ≤ Y^(e-1) * t^e :=
    monomial (of_decide_eq_true hf) hY ht hl hu
  let z := cost e lo hi (i,j,c)
  have hz : z = (|c| + d - 1) / d := rfl
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact Int.ediv_nonneg (by have := abs_nonneg c; omega) hd.le
  have hcz : |c| ≤ z * d := by
    rw [hz]
    have he := Int.ediv_mul_add_emod (|c|+d-1) d
    have hr := Int.emod_lt_of_pos (|c|+d-1) hd
    omega
  rw [mul_assoc c, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y^i * t^j)]
  calc
    _ ≤ (z * d) * (Y^i * t^j) := mul_le_mul_of_nonneg_right hcz (by positivity)
    _ = z * (d * (Y^i * t^j)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmo hz0

private theorem tail_bound {e lo hi : ℕ} {Y t : ℤ} {ts : List (ℕ × ℕ × ℤ)}
    (hf : ts.all (fits e lo hi) = true)
    (hY : 10^16 ≤ Y) (ht : 0 < t) (hl : Y^lo ≤ t^4) (hu : t^4 ≤ Y^hi) :
    |SevenCore.val ts Y t| ≤ (ts.map (cost e lo hi)).sum * (Y^(e-1) * t^e) := by
  induction ts with
  | nil => simp [SevenCore.val]
  | cons v ts ih =>
    obtain ⟨i,j,c⟩ := v
    rw [List.all_cons, Bool.and_eq_true] at hf
    rw [SevenCore.val, List.map_cons, List.sum_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (term_bound hf.1 hY ht hl hu) (ih hf.2))

theorem weight {e lo hi : ℕ} {C Y t h : ℤ} {ts : List (ℕ × ℕ × ℤ)}
    (hc : check e lo hi C ts = true) (hY : 10^16 ≤ Y) (ht : 0 < t)
    (hl : Y^lo ≤ t^4) (hu : t^4 ≤ Y^hi) (hh : h = 7 + Y*t) :
    0 < SevenCore.val ((e-1,e,C)::ts) Y t ∧ SevenCore.val ((e-1,e,C)::ts) Y t < h^e := by
  unfold check at hc
  obtain ⟨he,hC,hf,hs⟩ := of_decide_eq_true hc
  have hy : 0 < Y := by omega
  have hM : 0 < Y^(e-1) * t^e := by positivity
  have htail : |SevenCore.val ts Y t| < C * (Y^(e-1) * t^e) :=
    lt_of_le_of_lt (tail_bound hf hY ht hl hu) (mul_lt_mul_of_pos_right hs hM)
  obtain ⟨hlow,hhigh⟩ := abs_lt.mp htail
  rw [SevenCore.val, mul_assoc C]
  constructor
  · omega
  · calc
      _ < 2*C * (Y^(e-1) * t^e) := by rw [mul_assoc, two_mul]; omega
      _ < Y * (Y^(e-1) * t^e) := mul_lt_mul_of_pos_right (hC.trans_le hY) hM
      _ = (Y*t)^e := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he, mul_pow]
      _ < h^e := pow_lt_pow_left₀ (by omega) (by positivity) he.ne'

end SevenWeight

namespace PackedPoly

open SevenCore
/-- Two evaluations of the same integer polynomial, with a bound obtained by
replacing each coefficient by its absolute value and the variable by 2. -/
private def Cert (x b y z m : ℤ) : Prop :=
  ∀ Q : ℤ → ℤ → ℤ → Prop, (∀ a, Q a a |a|) → Q x b 2 →
    (∀ i j k a c d, Q i j k → Q a c d → Q (i+a) (j+c) (k+d)) →
    (∀ i j k a c d, Q i j k → Q a c d → Q (i*a) (j*c) (k*d)) →
    Q y z m

variable {x b y z m u v r : ℤ}

theorem num (x b c : ℤ) : Cert x b c c |c| := by
  intro Q h _ _ _
  exact h c

theorem gen (x b : ℤ) : Cert x b x b 2 := by
  intro Q _ h _ _
  exact h

theorem sumC (h : Cert x b y z m) (g : Cert x b u v r) :
    Cert x b (y+u) (z+v) (m+r) := by
  intro Q c a s p
  exact s _ _ _ _ _ _ (h Q c a s p) (g Q c a s p)

theorem productC (h : Cert x b y z m) (g : Cert x b u v r) :
    Cert x b (y*u) (z*v) (m*r) := by
  intro Q c a s p
  exact p _ _ _ _ _ _ (h Q c a s p) (g Q c a s p)

theorem powC (h : Cert x b y z m) (n : ℕ) : Cert x b (y^n) (z^n) (m^n) := by
  induction n with
  | zero => simpa using num x b 1
  | succ n ih => simpa only [pow_succ] using productC ih h

theorem nonnegC (h : Cert x b y z m) : 0 ≤ m := by
  apply h (fun _ _ s => 0 ≤ s)
  · exact abs_nonneg
  · decide
  · intro _ _ _ _ _ _ h₁ h₂
    exact add_nonneg h₁ h₂
  · intro _ _ _ _ _ _ h₁ h₂
    exact mul_nonneg h₁ h₂

theorem pop (h : Cert x b y z m) :
    ∃ a i j k : ℤ, y = a+x*i ∧ z = a+b*j ∧ |a|+2*k ≤ m ∧ Cert x b i j k := by
  let Q := fun y z m => Cert x b y z m ∧
    ∃ a i j k : ℤ, y = a+x*i ∧ z = a+b*j ∧ |a|+2*k ≤ m ∧ Cert x b i j k
  have h0 : Cert x b 0 0 0 := by simpa using num x b 0
  have h1 : Cert x b 1 1 1 := by simpa using num x b 1
  suffices Q y z m from this.2
  apply h Q
  · intro a
    exact ⟨num x b a, a,0,0,0,by ring,by ring,by simp,h0⟩
  · exact ⟨gen x b,0,1,1,1,by ring,by ring,by simp,h1⟩
  · rintro u v w p q r ⟨hu,a,i,j,k,hui,hvj,hak,hi⟩ ⟨hp,c,d,e,f,hpd,hqe,hcf,hd⟩
    refine ⟨sumC hu hp,a+c,i+d,j+e,k+f,?_,?_,?_,sumC hi hd⟩
    · rw [hui,hpd]; ring
    · rw [hvj,hqe]; ring
    · linarith only [hak,hcf,abs_add_le a c]
  · rintro u v w p q r ⟨hu,a,i,j,k,hui,hvj,hak,hi⟩ ⟨hp,c,d,e,f,hpd,hqe,hcf,hd⟩
    refine ⟨productC hu hp,a*c,i*p+a*d,j*q+a*e,k*r+|a| * f,?_,?_,?_,
      sumC (productC hi hp) (productC (num x b a) hd)⟩
    · rw [hui]
      linear_combination a * hpd
    · rw [hvj]
      linear_combination a * hqe
    · rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hak (nonnegC hp),
        mul_le_mul_of_nonneg_left hcf (abs_nonneg a)]

theorem zeroC (h : Cert x b y z m) (hm : m = 0) : y = 0 := by
  suffices 0 ≤ m ∧ (m = 0 → y = 0) from this.2 hm
  apply h (fun u _ n => 0 ≤ n ∧ (n = 0 → u = 0))
  · intro a
    exact ⟨abs_nonneg a,abs_eq_zero.mp⟩
  · exact ⟨by decide,fun h' => (by omega)⟩
  · rintro u _ w p _ r ⟨hw,hu⟩ ⟨hr,hp⟩
    exact ⟨by omega,by intro hs; rw [hu (by omega),hp (by omega),add_zero]⟩
  · rintro u _ w p _ r ⟨hw,hu⟩ ⟨hr,hp⟩
    refine ⟨mul_nonneg hw hr, ?_⟩
    intro hmul
    rcases mul_eq_zero.mp hmul with h'|h'
    · rw [hu h',zero_mul]
    · rw [hp h',mul_zero]

private theorem vanish_aux (n : ℕ) {y z m : ℤ} (h : Cert x b y z m)
    (h0 : z = 0) (hb : m < b) (hn : m < n) : y = 0 := by
  induction n generalizing y z m with
  | zero => have := nonnegC h; omega
  | succ n ih =>
    obtain ⟨a,i,j,k,hy,hz,hle,hi⟩ := pop h
    have hk := nonnegC hi
    have ha0 := abs_nonneg a
    have hb0 : 0 < b := by omega
    have hdiv : b ∣ a := ⟨-j, by linarith only [hz,h0]⟩
    have ha : a = 0 := by
      by_contra hne
      have hd : b ∣ |a| := by
        rcases le_total 0 a with h'|h'
        · rwa [abs_of_nonneg h']
        · rwa [abs_of_nonpos h',dvd_neg]
      have hlt := Int.le_of_dvd (abs_pos.mpr hne) hd
      omega
    rw [ha, zero_add] at hy hz
    have hj := (mul_eq_zero.mp (hz.symm.trans h0)).resolve_left hb0.ne'
    by_cases hm : m = 0
    · exact zeroC h hm
    have hz' := ih hi hj (by omega) (by omega)
    rw [hy,hz',mul_zero]

theorem vanish (h : Cert x b y z m) (h0 : z = 0) (hb : m < b) : y = 0 :=
  vanish_aux (m.toNat+1) h h0 hb (by omega)

private def poly : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::as', x => a+x*poly as' x

private def cost : List ℤ → ℤ
  | [] => 0
  | a::as' => |a| + 2*cost as'

theorem polyC (xs : List ℤ) (x b : ℤ) : Cert x b (poly xs x) (poly xs b) (cost xs) := by
  induction xs with
  | nil => simpa [poly,cost] using num x b 0
  | cons a xs ih => exact sumC (num x b a) (productC (gen x b) ih)


private def charge (r : ℕ) : List (ℕ × ℕ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | (i,j,c)::ts, w => |c*(Nat.choose j r : ℤ)| * 2^i*w^(j-r) + charge r ts w

theorem cCert (r : ℕ) (ts : List (ℕ × ℕ × ℤ)) (hw : Cert x b y z m) :
    Cert x b (coeff r ts x y) (coeff r ts b z) (charge r ts m) := by
  induction ts with
  | nil => simpa [coeff,charge] using num x b 0
  | cons a ts ih =>
    obtain ⟨i,j,c⟩ := a
    exact sumC (productC (productC (num x b _) (powC (gen x b) i)) (powC hw (j-r))) ih

private def P : List ℤ := [7,21,35,35,21,7,1]
private def W : List ℤ := [21,35,35,21,7,1]

/-- One evaluation at a sufficiently large base checks a polynomial
identity. The computed weight rules out any carry at the lowest
nonzero coefficient. This works for signed integer coefficients too. -/
theorem packed (ts : List (ℕ × ℕ × ℤ)) (q : List ℤ) (r d : ℕ) (b : ℤ)
    (h : coeff r ts b (poly W b) = (poly P b)^d * poly q b)
    (hb : charge r ts (cost W) + (cost P)^d * cost q < b) (x : ℤ) :
    (poly P x)^d ∣ coeff r ts x (poly W x) := by
  have hn := productC (num x b (-1)) (productC (powC (polyC P x b) d) (polyC q x b))
  have hs := sumC (cCert r ts (polyC W x b)) hn
  have hz := vanish hs (by rw [h]; ring) (by simpa using hb)
  exact ⟨poly q x, by linarith only [hz]⟩


/-- An integer strictly between zero and the modulus cannot be a multiple
of it.  The finite checks here have only closed arguments. -/
private theorem contradiction_of_check {e lo hi : ℕ} {c y t h : ℤ}
    {ts : List (ℕ × ℕ × ℤ)} (hc : SevenWeight.check e lo hi c ts = true)
    (hy : 10^16 ≤ y) (ht : 0 < t) (hl : y^lo ≤ t^4) (hu : t^4 ≤ y^hi) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t)
    (hv : ∀ r : ℕ, 2*r < e →
      (poly P y)^(e-2*r) ∣ coeff r ((e-1,e,c)::ts) y (poly W y)) : False := by
  obtain ⟨hpos, hlt⟩ := SevenWeight.weight hc hy ht hl hu hh
  exact (not_le.mpr hlt) (Int.le_of_dvd hpos (SevenCore.hasse _ hp hw hv))

private def tail0 : List (ℕ × ℕ × ℤ) := [(0,0,-34861344167511449),(1,0,-3489457709808105),(2,0,-59553411580724992),(3,0,6845983697337806),(4,0,-7344477655881821),(5,0,-3954718737782519),(6,0,731124472531222),(0,1,-28613553220426461),(1,1,-28157787315471933),(2,1,41873492517697260),(3,1,-49118271381870278),(4,1,26985139622516012),(5,1,10824440242670040),(6,1,-3821787015504115),(7,1,208892706437492),(0,2,8412678995618996),(1,2,-3574913816987079),(2,2,1996688726467456),(3,2,7804991122346292),(4,2,-50694461803171354),(5,2,-15734775290096800),(6,2,7655782046319512),(7,2,-849813510279797),(8,2,14920907602678),(0,3,8334683342241361),(1,3,-27394108135443959),(2,3,-2370389639607255),(3,3,51317361251077957),(4,3,31473619918630694),(5,3,19079771485388068),(6,3,-9315781461622643),(7,3,1438995582564764),(8,3,-54936068900769),(0,4,11062496541240039),(1,4,17710729768337158),(2,4,-34789840077831083),(3,4,-39457661932209122),(4,4,-7328726271047083),(5,4,-26497012788085546),(6,4,9244955595015126),(7,4,-1397859277003392),(8,4,83947406874065),(0,5,-10926879609244641),(1,5,23012967021573032),(2,5,20329556671915162),(3,5,5222788264702134),(4,5,14074457525188046),(5,5,26217507766328781),(6,5,-9291420796148883),(7,5,963104446019982),(8,5,-66281969752103),(0,6,2672786173067731),(1,6,-21476896559887426),(2,6,12514969582885091),(3,6,-4727155497955240),(4,6,-23643916166650388),(5,6,-13892159863443904),(6,6,8116104841990908),(7,6,-666483683975809),(8,6,23237543883736),(0,7,348446495978203),(1,7,6494650021839574),(2,7,-12761659737440775),(3,7,15361705709138516),(4,7,16459775699229702),(5,7,2077040788372249),(6,7,-5080616212078442),(7,7,523450243257095),(8,7,4153798536545),(0,8,-327434292106089),(1,8,-493224947724418),(2,8,2789137768484438),(3,8,-12316794713759585),(4,8,-4800483046075115),(5,8,1967944731140535),(6,8,2107641816339703),(7,8,-355650139424594),(8,8,-8359722403732),(0,9,79069180384656),(1,9,-57140142561502),(2,9,949224863245939),(3,9,4893024514513562),(4,9,-229699124208309),(5,9,-1403364546662372),(6,9,-527648759354997),(7,9,177702412041420),(8,9,4191367744662),(0,10,-17364998753046),(1,10,-91922380694256),(2,10,-764723404551512),(3,10,-1036679350221165),(4,10,690137798968149),(5,10,431181354374960),(6,10,52673498157203),(7,10,-63163599476313),(8,10,-1152261835536),(0,11,8232294771799),(1,11,69342376600924),(2,11,224972950933619),(3,11,61024630183902),(4,11,-266799999068526),(5,11,-62100995237750),(6,11,13220237424436),(7,11,16203299350028),(8,11,193035655624),(0,12,-3623083897545),(1,12,-22175895308000),(2,12,-33710862337698),(3,12,30594710098505),(4,12,54798165448929),(5,12,-2522667623329),(6,12,-6583725671698),(7,12,-3035181121679),(8,12,-18630122518),(0,13,1055814008879),(1,13,4120530508640),(2,13,1001452590922),(3,13,-10388905162006),(4,13,-5808051175801),(5,13,3133988819206),(6,13,1350837750640),(7,13,414980297242),(8,13,810450347),(0,14,-209704350821),(1,14,-432287334304),(2,14,668748321080),(3,14,1591999888213),(4,14,-41721379868),(5,14,-694037655514),(6,14,-156313311420),(7,14,-40519506496),(0,15,29361658529),(1,15,10172091006),(2,15,-152583242672),(3,15,-112568696660),(4,15,113842969786),(5,15,80452672328),(6,15,8069391932),(7,15,2643446806),(0,16,-2930636590),(1,16,4293241134),(2,16,16123273061),(3,16,-3320950696),(4,16,-17371877243),(5,16,-4144649957),(6,16,377167896),(7,16,-95768197),(0,17,206861242),(1,17,-745331111),(2,17,-734309443),(3,17,1480198664),(4,17,1162034804),(5,17,-146901048),(6,17,-80535147),(7,17,1011374),(0,18,-10073175),(1,18,64348025),(2,18,-25579666),(3,18,-131461785),(4,18,-9532593),(5,18,33079942),(6,18,2787768),(0,19,320852),(1,19,-3375302),(2,19,5700527),(3,19,4258114),(4,19,-3684010),(5,19,-1367746),(6,19,183567),(0,20,-5978),(1,20,107793),(2,20,-357692),(3,20,101276),(4,20,193748),(5,20,-25857),(6,20,-12947),(0,21,49),(1,21,-1904),(2,21,11399),(3,21,-13116),(4,21,-443),(5,21,2257),(6,21,-72),(1,22,14),(2,22,-178),(3,22,399),(4,22,-233),(5,22,-3),(2,23,1),(3,23,-4),(4,23,5),(5,23,-2)]
private def g0 : List (ℕ × ℕ × ℤ) := (9,10,463654709) :: tail0
private def q0_0 : List ℤ := [-84160169916244331,-1489414470751986891,-13722113723106059194,-87426905466364495080,-431646686104666620392,-1753885461102956525246,-6080563535056507937608,-18411750397188604365294,-49474514271434896256165,-119335949075533507625175,-260612914592076542018950,-518775958770807459831704,-946453548595721607708995,-1589793847402726639954014,-2468308361365207007508379,-3554196838502889403255074,-4760430789654468751803281,-5946134601533869040347721,-6942096051248603866570803,-7590603527479380445663731,-7786558592638986238866522,-7505052360819245729134799,-6805597866325393975034783,-5812538812696843925978280,-4680132974587258536159462,-3555305842055800827567440,-2549692982448878972522061,-1726998158071579512836129,-1105166032625627207353272,-668302252383857439845980,-381897414942862439738670,-206209467141149410579732,-105186278245525356664148,-50668570379254723766269,-23037009143551032412020,-9879528036187374719245,-3993157808514675448651,-1519647880362858344805,-543894844755073097559,-182830324187719077297,-57632441984990082576,-17005669375861103799,-4687448081303061612,-1204130466553197743,-287497537135368985,-63602471304111263,-12991063233048296,-2439799005678738,-419290033093328,-65565442247916,-9266765080304,-1174309611407,-132123601291,-13038509414,-1111174864,-80127414,-4754204,-222858,-7739,-177,-2]
private def q0_1 : List ℤ := [-666544777019356998,-14847787777040430583,-174794841760021223986,-1480577605501893002496,-10116973817840095567984,-58302851421520663220221,-288282582805710702037759,-1234697227663838328364884,-4620308742157226460787431,-15242542587150068966592614,-44731293043012452271040779,-117760517895376773043624130,-280251895390136934106515729,-607028865493402796026004807,-1203841569620053535207989400,-2197270289144203676163522720,-3707769479838079998387870629,-5807134696929182760625448806,-8470601063680248385154967733,-11541477440878992166272935516,-14727508458692576429532025971,-17640037130346194269524913199,-19871361911914320952197770836,-21089115626500604773341162100,-21117285682539317193060462499,-19976778828106857314355513814,-17873109890958576045434594385,-15138053652069660187787231992,-12147236237545131193557598505,-9240681313366653645164656315,-6667675678770909034013061049,-4565205764433356302553629994,-2966758782115439334603727525,-1830255461600534772019107570,-1071945615265293247543049293,-595994825091002398772050438,-314522333145921594185824955,-157501075769765049150017189,-74812614478526598240471247,-33690917449368100024607210,-14375876008034018964961048,-5807951154481255483632593,-2219760908563372859152069,-801772879314791315196718,-273376269252494459102240,-87875157010921495855948,-26590156897356321185348,-7561226004884859218782,-2016740411885189529978,-503447481703150036494,-117338038040546963045,-25462002909735530098,-5127834233671947078,-954949805007727357,-163760377300416638,-25733727123296220,-3684552099019407,-477445157437325,-55539952585334,-5743178857062,-521496707340,-40939532272,-2722371123,-149108862,-6458814,-207460,-4393,-46]
private def q0_2 : List ℤ := [-133202168545510838305,-2686454467914750491007,-26398181555993968259714,-165999936631269695117562,-735374895707499648670461,-2366984991854704194968498,-5474830445091818746844118,-9050993280447542805376786,-17588306634606836744044058,-102640480203434742571185680,-669842532642160010901090799,-3290510343116943412605665239,-12749955075956767277812493605,-41181142885538019775353400682,-114943657405941429067172882572,-283847722537001884140336631503,-630240466105852254869908779115,-1272892803723500613918823560351,-2358976779874939609679744904874,-4038598279052987076644794745294,-6421562006138913442545020423552,-9524502136814562565745520166199,-13224906435459101144331896564336,-17242171268486467752851854732427,-21161030784491846030020356028050,-24499577021034665204144988675226,-26807257225056125776708381992990,-27765083293886400698338906369258,-27257230015073196483173105077108,-25392163634262079744730914078113,-22468717172112588506283109252906,-18900674005910907132171575287024,-15125084456532334939692217361363,-11520926997020718231420611057199,-8356887587496635833664861069486,-5774599537961130143101069704567,-3802147304774245569374634046967,-2385801614718695362979058967278,-1426813210165043043412848310056,-813238548186862648050974682342,-441712440015667332874081631828,-228584771454351883791150316582,-112672580718820208708435185519,-52879983940357851047204176120,-23619238731517367410727553711,-10034609805434797668568108185,-4052386388648314805378124877,-1554417233825682786680229235,-565839608847484214526436916,-195280587613771262383495022,-63823396391660632270673483,-19729222393575241076210275,-5760181555638426870991457,-1585882021585598365801056,-411001069403355497111331,-100066113067727750033695,-22836545511735431348340,-4872782374412605977212,-969365587576872309801,-179207008660697473959,-30674174458758723834,-4840562764381962436,-700789254006338532,-92544662391892550,-11072326338443111,-1190474773079928,-113894272803850,-9577617246505,-696969110145,-43001024759,-2187158435,-88053867,-2630947,-51865,-506]
private def q0_3 : List ℤ := [-5566496530680924912710,-146458069675654971205517,-1903827756601545336854439,-16229871408724359096308045,-101450210136025745829484895,-491620602115119729671633634,-1897824575126741814600711027,-5864486193752024711242062140,-14127658814987875592362935812,-23723039927228011268528042966,-12281262510143375143441178055,87602094954095941273194688338,397085065911356903911956323548,972897319503099622154177436110,1293160831465283333375435772999,-1137236229602207669031084306018,-13701522810492080856315670541832,-53610895001028543930673607730030,-154679588112856823317270548358619,-374383546988771408055764203626170,-797927339332340710685983652462090,-1534798834592990942821718310485810,-2703679781149440749267204202713327,-4404456671689760380930334292572176,-6681229548936179829416688296520262,-9485963094347263237016229351154058,-12656015970579604686420239290225272,-15917666647882542487393546860449974,-18921107644344180557587092656820308,-21302015858317811347591923781760468,-22754707201265534246471150538156308,-23096444041318245944529462417356624,-22304310842786146848115972885443193,-20514682421668759803359171711867636,-17987217238519356914182973848769994,-15045797564725194285587220603881566,-12014142280423298362141093340740048,-9162672595086526623743606772650884,-6677052380003657378712529366307464,-4650733866699163347349170564425388,-3096959422161078204798813393714045,-1971944463864075888995895393875338,-1200696031984660682001359722159126,-699120941043543438052866201828692,-389244378401863546288360762177826,-207196295549459380268252967870394,-105423881304197853925548314479808,-51258983059469401570159758304436,-23807833172512399702815741209305,-10558473589856122361055374285690,-4468818490692786419366829243319,-1804008296089149840880285314492,-694137805080367052026634811855,-254379613913526971198758787078,-88710439260042922734280317834,-29410639154849933205598243668,-9259857423601061775877738625,-2765373821485965556249333228,-782301536602895637789579496,-209325200299184053901863676,-52890737219106440253493288,-12596526118264135671687342,-2821921548826141920878212,-593289083028818598056160,-116760944164953024406435,-21447640178213032590410,-3665105132690576416780,-580490121998407786168,-84848320885345206042,-11388860606261486894,-1395711740721217304,-155105713118054146,-15503671037651230,-1380101782481884,-108073773493840,-7329571685128,-421779218168,-20024328632,-753041597,-21032396,-387849,-3542]
private def q0_4 : List ℤ := [-100589395722263126091231,-3289063283676438834075944,-53091022085651435065785465,-564050857993216998142734401,-4432524900227594795348309103,-27426398523075686003673357736,-138756328273827092554637238131,-587720405771216009585117686995,-2113358942134066173951804322349,-6486419938652751099091828530316,-16908772044745467892810777154840,-36576399564660197866293977443409,-61114009118600264733340645091986,-57727952001415994768906951820732,74453247921646402219973593896942,551585113051161270792653779157811,1701274419778532880033099084515099,3760689994439276381287469050125670,6213596388556405473418316371516962,6319388659293050560391573050659828,-3453713800147329346911962648776800,-39051400052199655362768150549452178,-128822012606219591605328767408588691,-316335500737389995629066437108660200,-659816878627248786378048410064043779,-1225982377624122473252134365252588541,-2077185187407129489037780164652154956,-3253032926942695688087053101109353672,-4750427536196301627991158152386219640,-6508157188550717575899487864810760280,-8402502725667639913485960753393343772,-10258121765050879960205922277449401280,-11874107046828327514992006940912629408,-13060027552090307741878168511955670326,-13672934918022276882831578384692756611,-13645386218714613507840802803792396686,-12996995611164310801801789522405265801,-11826987136421975149939271197820188798,-10290797435838722947424095163410689522,-8567952506130744754170664654977554207,-6829917144075786841746622931228309111,-5215256785459047645129858470704746473,-3816177647490163237682137673913180938,-2676750989630294828528576941742872212,-1800171673659904117211515767781006452,-1160954162971365922618752358926942585,-718043038554884877917710658640574825,-425922916894645302867684666330677602,-242292730286173821530432590874861029,-132170899534045632864185908706114798,-69127135019895987703907547874676160,-34656422627476754209446934616245047,-16650239877944718651862979769487469,-7663224047228255718435475520594025,-3377399374045075998761365544800080,-1424724346600135547778259383994184,-574943814881579989650571206944000,-221821804483535212520057355487955,-81766100902208086122854479819225,-28774269853331739055362159807397,-9659005357036259285487606567506,-3089962283041098656381637620894,-941064475566327197020174354682,-272544215153387807752548600972,-74965332977286164483500740054,-19556338153663189000374370874,-4831171545628843714789692811,-1128284262028426641377464531,-248638796573165460063873029,-51593566718197168204718463,-10057407723192926910797325,-1836992087257010917767415,-313462387334712804831060,-49805937528546685279905,-7341046155955446655445,-999407135886739716780,-125046598622373485785,-14296360114454786900,-1483308335489772925,-138528278795562530,-11530091370240135,-844828952624580,-53648189269675,-2892565874275,-128754994060,-4542685840,-119108605,-2063215,-17710]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert0 (x : ℤ) (r : ℕ) (hr : 2*r < 10) :
    (poly P x)^(10-2*r) ∣ coeff r g0 x (poly W x) := by
  have hu : r ≤ 4 := by omega
  interval_cases r
  · exact packed g0 q0_0 0 10 (2^217) (by decide +kernel) (by decide +kernel) x
  · exact packed g0 q0_1 1 8 (2^213) (by decide +kernel) (by decide +kernel) x
  · exact packed g0 q0_2 2 6 (2^207) (by decide +kernel) (by decide +kernel) x
  · exact packed g0 q0_3 3 4 (2^201) (by decide +kernel) (by decide +kernel) x
  · exact packed g0 q0_4 4 2 (2^194) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval0 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^0 ≤ t^4) (hu : t^4 ≤ y^1) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 10 0 1 463654709 tail0 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert0 y)


private def tail1 : List (ℕ × ℕ × ℤ) := [(0,0,-3107914820685351106332),(1,0,1118012479740929379306),(2,0,591667331403754565246),(3,0,-1774439260997928642005),(4,0,-1643214946993399032582),(5,0,-215008652853884360947),(6,0,728966824513990655075),(7,0,649000185029679957628),(8,0,239860670361929393560),(9,0,42628312069724607513),(10,0,3950664320253027678),(11,0,228134573237290979),(12,0,6513654391641796),(0,1,3490234163997933157764),(1,1,-3371194039328136362971),(2,1,-2985036458699418244044),(3,1,1415400250207963483093),(4,1,992075259126578732175),(5,1,-844150599920490949828),(6,1,-2067852691055459632373),(7,1,-1501648150948004266690),(8,1,-437001376979184729992),(9,1,-41758862645039686265),(10,1,416066795608384634),(11,1,97548146344798821),(12,1,1650794959314466),(0,2,-6166838087153093823277),(1,2,3052203425479724096455),(2,2,2588158931656863930547),(3,2,-5725077294002875765614),(4,2,-3235862467434509765958),(5,2,-354258648377549962725),(6,2,2037957951390836933507),(7,2,1656758648042119124692),(8,2,342867820655628358580),(9,2,-20282524144101610412),(10,2,-8912970245306060850),(11,2,-354339000856105748),(12,2,-2716961629833094),(0,3,5838659346602274510913),(1,3,-5033613959820840607500),(2,3,994088608402830723860),(3,3,7677916856002748494426),(4,3,1936496794314343515611),(5,3,388914222377651316521),(6,3,-2012516543111578517216),(7,3,-1465478086514208128971),(8,3,-125123702308703374773),(9,3,76494292179962447833),(10,3,12246221845422823531),(11,3,260529316977861022),(0,4,-3451119396052225814637),(1,4,4143075362989009426693),(2,4,-2903694774836305881319),(3,4,-3135233313633514119915),(4,4,-67208017200680142206),(5,4,-825329137734185287259),(6,4,1622358384432450058863),(7,4,951391783207177014437),(8,4,-90560011742064364136),(9,4,-94928720487199768127),(10,4,-10272792184063374343),(11,4,-111687464141810753),(0,5,1375598090679241335963),(1,5,-2567717763578680127289),(2,5,1176488685214178980133),(3,5,344154677238491634900),(4,5,1343004794116694138395),(5,5,1028941061162746132877),(6,5,-1331614537472441160309),(7,5,-456548883927142709164),(8,5,182258785782077680333),(9,5,75122664536747636606),(10,5,6032447144919349238),(11,5,22835666064508451),(0,6,-365619124952579788472),(1,6,1296463999526477098548),(2,6,-423190774140224585264),(3,6,-929803866782044036545),(4,6,-1772528591732870527906),(5,6,-22490501768782835074),(6,6,1034896906495636908731),(7,6,91521591803623711660),(8,6,-168143860273926109132),(9,6,-43663289655665595776),(10,6,-2670193233325872352),(11,6,-1508322917976336),(0,7,52293035420835664504),(1,7,-468592829486145169687),(2,7,452796346030218668562),(3,7,970844570092228330996),(4,7,620336043025678104909),(5,7,-593242063113548122029),(6,7,-492566612966365838467),(7,7,94668489571425445725),(8,7,105593507188571253425),(9,7,18940510939617799378),(10,7,878761106583255154),(0,8,2694111398779796611),(1,8,95770597384755145293),(2,8,-318784186904580127388),(3,8,-378603320158924157276),(4,8,95244435470185741292),(5,8,397009681756493114960),(6,8,85568728305449102714),(7,8,-102425270749800551847),(8,8,-45655269448629166242),(9,8,-5859692095651479869),(10,8,-196672347684193626),(0,9,-2708351795542583960),(1,9,472624151256531813),(2,9,120967963195082087210),(3,9,40837725363558258485),(4,9,-142347025967352769990),(5,9,-110015501522325539336),(6,9,32990820006845216278),(7,9,49012738622185532845),(8,9,13410633621965424726),(9,9,1227628029123676089),(10,9,26342938831083672),(0,10,248487477658790594),(1,10,-6563473853150171293),(2,10,-24753539543976141542),(3,10,20285570183914202755),(4,10,48713402462963222131),(5,10,5481791106204977025),(6,10,-25118443114631008107),(7,10,-14268115394768642183),(8,10,-2656225634261937472),(9,10,-164831179155934466),(10,10,-1622360746275339),(0,11,130517064316852073),(1,11,1942456964778740725),(2,11,1598140252259899313),(3,11,-9722666005929910404),(4,11,-7119955009496457394),(5,11,6162585527803472530),(6,11,7831470986915201304),(7,11,2740497777913012061),(8,11,349974737629303598),(9,11,13067334396165896),(0,12,-50810278023989820),(1,12,-257083339610878501),(2,12,506004983599295334),(3,12,1888600379284918761),(4,12,-305868463544847763),(5,12,-2372095020503340209),(6,12,-1506543545761061227),(7,12,-355438806659543264),(8,12,-29510578009091263),(9,12,-502165473475953),(0,13,8661040590694170),(1,13,4163375000789347),(2,13,-155526106104880035),(3,13,-142188155190909387),(4,13,357891324841072631),(5,13,474591866202233892),(6,13,194203519033646801),(7,13,30700946980830014),(8,13,1423578847251652),(0,14,-745430831641076),(1,14,4293596395608590),(2,14,18288247803429191),(3,14,-18317238608341008),(4,14,-81855732915241019),(5,14,-62244711284655900),(6,14,-17191323840549663),(7,14,-1707261904609933),(8,14,-31537809330454),(0,15,6510680567314),(1,15,-715189695880653),(2,15,-193732820476370),(3,15,6939960169717533),(4,15,11271566379584553),(5,15,5704438455136484),(6,15,1038325019443887),(7,15,55861811176465),(0,16,5368561823506),(1,16,34761526391256),(2,16,-288806579297159),(3,16,-1073967823343912),(4,16,-1076085934642712),(5,16,-371783670995107),(6,16,-41119925827211),(7,16,-841015766087),(0,17,-308153260058),(1,17,5775715294643),(2,17,54342253026481),(3,17,108369168366697),(4,17,74304687160109),(5,17,17066047311670),(6,17,962437895496),(0,18,-71394435847),(1,18,-1417011546657),(2,18,-5860874409523),(3,18,-7816136888770),(4,18,-3735539876369),(5,18,-530894868371),(6,18,-9948883896),(0,19,17071901168),(1,19,163031754669),(2,19,437777253060),(3,19,412091534295),(4,19,134128754438),(5,19,10236403548),(0,20,-1957665234),(1,20,-12474220463),(2,20,-23664086565),(3,20,-15692595323),(4,20,-3256508460),(5,20,-94253988),(0,21,148653533),(1,21,680166916),(2,21,921626283),(3,21,411751304),(4,21,47160853),(0,22,-8005655),(1,22,-26513651),(2,22,-24788951),(3,22,-6677644),(4,22,-291206),(0,23,306957),(1,23,710474),(2,23,415799),(3,23,49987),(0,24,-8060),(1,24,-11832),(2,24,-3305),(3,24,21),(0,25,131),(1,25,93),(0,26,-1)]
private def g1 : List (ℕ × ℕ × ℤ) := (10,11,6744998937705) :: tail1
private def q1_0 : List ℤ := [-6452708735184671226876,-117287532018786163417614,-1081717252714216298705245,-6732539430390985745544654,-31743544490522547274690504,-120709115695060142790201571,-384963093358559812584212214,-1057441587605717716663613093,-2550320139469621217746696341,-5479100923156854131216076656,-10604020540245881666347583594,-18653113082943786663238847461,-30039372069054917453542313180,-44552612609133640539949323714,-61157794694204236095237190538,-78026022034363706800813338197,-92848327121332977862085375202,-103363823437711742446426908386,-107931631042237619058918127680,-105945582247755373520582933755,-97950067311034582519393299446,-85434293861680844285759079148,-70401499760521283619280554763,-54875812835037852303306204033,-40502035286067611106699557436,-28329901688283686784446788355,-18792975080187823950768403952,-11829807800214046566952550690,-7069432597480434743558420235,-4011954594573834729371872041,-2162624819059076751473854165,-1107389168526018293262324348,-538648771839339178587922037,-248852823248807042452476009,-109171417219043111159664822,-45462681800770375534456901,-17963141813732574219679555,-6730411090348216500252701,-2389631782688594142977161,-803327554970875520266936,-255451883649443519266723,-76753531070454003666449,-21762471312927582049702,-5814455789016218312068,-1461454688220907710624,-344925174436074630289,-76279180750438859702,-15768183101517319005,-3038502226011231678,-544098644873071925,-90213748256616136,-13792421062747762,-1935011346674518,-247709267487871,-28741021132757,-2998231325518,-278462133587,-22745938257,-1608889051,-96551401,-4780137,-187460,-5460,-105,-1]
private def q1_1 : List ℤ := [-531215807942190403266066,-11833798024521041192673728,-133290086709026038929079089,-1010246226372948321681076866,-5786854649707857614540851115,-26682025367089571544126491850,-103012279933240702143663904346,-342090966514748105290765754401,-996386632519091465167214956250,-2582974738073010164832072652605,-6028060331645465323796810345870,-12780739566508142754250013463882,-24801243732239609724992077517391,-44319017229584724348993662118161,-73305030574260412298125687233406,-112717266316627332917250513808884,-161722732088533510510125386840208,-217200958127577418979110303538914,-273818101023843427042152527367239,-324799655330884958958054136385017,-363272317120708067248911248004918,-383803254569248941938677243894348,-383655941873936426762313978088007,-363364759496798804032259405372904,-326471570974333006906018165476800,-278557842263293813643208959858188,-225921288431056438648615988311287,-174308728368025849570584923231809,-128026141574678118428270769499477,-89566540224039288429365648687728,-59712680707601602920335995790682,-37951199935203997521101306376610,-23001057218973804539219997131359,-13295995461217970096008794897866,-7331546769356243828559556727714,-3856446494143017131126912116373,-1934978128698927333078624639345,-925991428252817652409847416309,-422561547983199987827503422489,-183822799038097658173257628861,-76203156078389291924963437356,-30089212630614005725839150749,-11310291115799934212746281639,-4044653869096745452852158477,-1375020919560678918504609438,-444003674665449018973937047,-136047839441116892518111166,-39513751785437029090459427,-10864759168264372108651879,-2824259381610767406201273,-692987458289300588458807,-160222475447555089183972,-34837431612213101993929,-7107780869777276064976,-1357390439058793999469,-241954197155537195272,-40126026305745303175,-6168670907143472640,-875382811985727943,-114109662232645961,-13585680650222191,-1467364616585366,-142617639944576,-12351014814218,-941470948642,-62189561539,-3487749112,-161478995,-5925920,-161616,-2912,-26]
private def q1_2 : List ℤ := [-20957405508756948681273103,-552759399006436837609781156,-7355866273088201891765113119,-65757262709306845009626707505,-443655235952368826149286641601,-2406808201120711856048519979229,-10923795340734060526579823608525,-42621119928096165822056400188549,-145790616948829348944484457541862,-443744989170136165529666418679777,-1215798447949802100461688709383411,-3026422744586114245376973607346078,-6896213977661486743132140626223766,-14474934084973018887411845827408658,-28133501482071782185954812601138694,-50858691005661390129412979890405584,-85841501367573677417801589435472160,-135722284780325339874199268168857283,-201591009624836538738258511846343733,-281997640120284619503436794536251059,-372331695868444682910270215474918740,-464908560010210006176254669923184169,-549924651457946447130677910675614403,-617158881935184642187108448961082323,-658012640557657912076969150382615601,-667319903132245960272544665607107052,-644401550312935602552386470335580225,-593073725729876093440153940312355980,-520654019663961569093252256740867608,-436307914132253486484506303767153037,-349232591509823361147606648500277942,-267147619487257603855475548530004315,-195391124201163525710982679868451384,-136692470337140557787720883434729384,-91497390803993210017656282095765424,-58614568272756348408182004194929784,-35943051904765588911134485461549011,-21100311904812554890996722105284836,-11859114167683931826883881085815209,-6381213265510868661643887146037319,-3287104847217439244578168666095842,-1620795590805056623283283800088988,-764831308748910140978656566350977,-345316164411958446803587640961154,-149123213310384204924454207485931,-61572275286218557844950607367132,-24296370075431325756491855249008,-9157716625794878647096680896758,-3295057817221304778587252519371,-1131030586567344668393400756647,-370074529477689497265248944794,-115328178957572844401084622248,-34197738327351032446097530475,-9638554459221980845018645098,-2579073860385523934330335921,-654305045072044343913989872,-157153720073376630581940907,-35677024929678050948212393,-7641577818210696413031916,-1541086327940977565776637,-291967401084379468386099,-51831977489447467502862,-8597423151025726980305,-1328099445833783900620,-190358116997818451463,-25208053670239616849,-3068969548101921443,-341530958641493390,-34506288339410610,-3139513786299022,-254696867492350,-18199065354904,-1127607278175,-59353949625,-2580716175,-88991175,-2281825,-38675,-325]
private def q1_3 : List ℤ := [-528065660513442301923012683,-16087739030332765379260243623,-246955701603748020181010526072,-2543824280401212847562737351649,-19759664786457323640927737563848,-123335370642848947292881376045043,-643773185381775933906141232537101,-2887814046099548041903359508171841,-11355192964213393922529263180922536,-39729400514612141093294688715226036,-125140820005111370396378554518658742,-358194490186682938444879901032242748,-938834429392015819658695445571078421,-2267575953630958106800412849532817224,-5074022307199188397384296200402024143,-10566466426456132638518987440084268080,-20558209781998698910920746924594154992,-37495866700377303297079983234903802361,-64298542179280179766681463705666702964,-103934268433926499373543358955125039256,-158724545893161728041988777676604946520,-229473124080974989988438203839932795829,-314629414471036717775196393866762095385,-409769285850151636812464783678000169860,-507657659187678526091674886344857454634,-599028697099021936209469453983352918332,-674008358489942310918641074837128948559,-723882399483780099439598332438797793033,-742768410217645726288311680870435657622,-728747329069248513717077288031910107788,-684156975058432605696576476783460135767,-614995115427673373055109055225090435416,-529631872478662278688655842406878877359,-437202212625793869868742879247852314617,-346088725943698101138351096616662604157,-262817316914454945303834292956922684928,-191523204046953155669796061502308148141,-133969298768514749226067031159719944020,-89970115918091917740584977646730365769,-58019088990725754727440446903525683653,-35931237754963837779109289007743246895,-21371257818836335234225354817633059773,-12208207304700520353672135556829208106,-6697679372137457863620018685655219650,-3528691626961371216784762908223598525,-1785112622740447605053726908439733526,-866971751437103268496095143719032356,-404143274734432937796719288100245331,-180775190170161441353961625923495561,-77566640816633308782647260175780695,-31913928776095224834981554482867871,-12585398054073311909655736312840071,-4754686999432502558337104224802736,-1719908406871472280852995769152318,-595317722927790370934781959088779,-197039713439746534864933392454838,-62314480083770589858071989070875,-18814300563803714722385118213630,-5418094326463076270183310063800,-1486682668033715418524046865235,-388249923900780907412021998420,-96379256373442207816222896240,-22711015421110464142213118215,-5072352860001044230679498915,-1071941534556297773101891815,-213949224197961831891741198,-40246386114596353957550369,-7118920369293679644920866,-1180990936623664409984104,-183213627136306256594083,-26492064800047899477299,-3557063782628480759593,-441589716977060474018,-50436132756831337775,-5269211371436002788,-500108542736030896,-42771173024909744,-3263594970890472,-219460538185896,-12803869549800,-634953134600,-26023511100,-846300000,-20475000,-327600,-2600]
private def q1_4 : List ℤ := [-9548432423648782627708081995,-329861352756176628604656845924,-5736569763421543760945672107345,-66896346677469401114482485684981,-587942299955802797576251964842167,-4150551132545398661577237742915158,-24496066664615152771586125474423688,-124226498516805565774497482669834939,-552212801095436011001972275777369031,-2184345846361540215942387074915553907,-7779969975045121113727761813519173278,-25187089171186464395430290563724699518,-74692108632628890990530798002681572998,-204199292756353258705959311963949497671,-517443673696128603188968223473219901757,-1220956995278645743301581304663359556492,-2693306886566377661602874238439229123590,-5573286079442009419798886758146894193050,-10851263587406888634017512663673715273863,-19931443450931136318412569035184806409432,-34617811601418751062763604328741011765392,-56972126570529907575225426987881401531392,-89008038162183888696761544989981880906309,-132226192927318966212969988921445311178917,-187055686792147836875147279416734396368186,-252329664435832584294440403651498555863301,-324960884812115939514076973403753773275673,-399971970305276130834712583648758728217200,-470964585586867213460947816607898675266027,-530995053028185533614367922534321581141442,-573696479261904815245166679307463097687582,-594395233113866979447037250814060731166492,-590949891915172476841396792074978652495478,-564105456535070518961164672981287603662297,-517284884708805667792172857143336042958501,-455889873671968246125135579811653540829434,-386303344968934900380943865652521713225723,-314841005904285294090845192644366875900164,-246878777667777236866572490432398506031819,-186303763409300912955384935585478644214398,-135332441828557423646263245549142040127614,-94646294887811765002938427753270075692003,-63736508469627915542655262391271356334051,-41333333943973861558436542989615273001733,-25814758538104568294828249680678194225132,-15527543152123125571137621868811159900727,-8994972817031711656686710916727422644357,-5018092365443024716737370209495301497866,-2695766216931754500471756901780824730856,-1394367982536218059878171174993978445397,-694311746959449050938217579393057215327,-332756928718739012656776328717093399988,-153458709019462037844735489416650836251,-68081085402847121514983112199363289443,-29046395274128383393684848710271305604,-11913247114041509334195780125847150530,-4695280805059624351047802961762932448,-1777407294818744378408609625144562346,-645928841489296120034623636905434360,-225221400930033217414008893258848479,-75299457210831036918929688980461696,-24123173893634619074495727350449665,-7399661929828502077585393430547837,-2171538028924803431802188660999140,-609130901006074566678848531595360,-163160139373499176762493272738020,-41687888601484954874003723619353,-10148122062954959098913749513273,-2350604465509698942446787728053,-517338287933488012372257549666,-108017051242412198979429838207,-21359181762597082012338962323,-3992314087525954686098683815,-703875546659502627041145192,-116782584205212294293859690,-18185762919599605599806348,-2650187185493867026670516,-360220619524031303249541,-45495298814183073011030,-5316093285705058972885,-571847148985872352355,-56299400591764224636,-5038346654985350924,-406515389471641436,-29278710137081706,-1859352482481354,-102496361386650,-4804811221100,-186237626300,-5730424700,-131231100,-1988350,-14950]
private def q1_5 : List ℤ := [-131939706452004730887599867547,-5095286144828471803534757987007,-98991051317932116412549772683531,-1288922530067100349643696966298170,-12643564972764137897478157789463664,-99593499096618255703727156820462879,-655749270652654754680631300218915596,-3709709381847866720244787343837356396,-18395984590665159719338603151215815812,-81184207866723897066868554496550298070,-322654522116231155817188492718527472043,-1165882594870999130357638946324464284493,-3860159142954717585924417851475157412250,-11786983321078817845246184845495074604055,-33374898083789786642748080811715417284915,-88040210467920150492313416423991342155396,-217234909381800994565026451143769744114225,-503130103004275934712270488121671370895845,-1097131496274376740256302169116048184804001,-2258562794832617642602084073400616502494360,-4399817038574320159125153915327663163821503,-8128044013888185178224053229047691113974399,-14266211136344857082623110554785875477862568,-23830869169379361252014512197249162642930703,-37944018447445108690377870159005247391543859,-57665713371832375722024219744354639301501709,-83753761824847138492070375056915270993479770,-116384134021624141670192352557561171189558827,-154892739024718981333858253441971439342574825,-197615198766165515068878343909013882054345708,-241896145973733632975398917081882725023709029,-284309097264868120451062795657555176876355292,-321076979905638605321608222463883874895767550,-348625926569090117833470557682251028066853483,-364159889207410954620096419760613264635941005,-366127650667496762898429935777959385869269112,-354474485957374516911261032704056871468298232,-330622907335103772176558907275208046162596355,-297194390194024104968648502690838732178836880,-257545540079712479213546915749474450143821954,-215229649183182165905672446939527054178785583,-173499150730853560214364281138461130264175179,-134938773196643256414895437335936282689059566,-101275010328568997089083131863733889616726338,-73360369863406503257558936342712916194930503,-51294162788871551231373868036230921597131154,-34622744633451601075759450530959440079142158,-22561537231499472419089895652043559907313892,-14193938286261874208705005739016201829254932,-8621136947645533657405632323412876921370321,-5055231192569290142908883912905480508726621,-2861586416296529384269841385750150584897008,-1563592637623047839762814218890675923042621,-824593153558703217233508179330480621422860,-419653028053640709776342497892657908251733,-206061649706586322539131383238772535802684,-97604076980146133604301117683411486813414,-44585771179247508160933195734041232916232,-19636360628746355765450412449909021909734,-8335385746212024380091033396112760657072,-3409086994842160234012814375485393000212,-1342855208209388210725918100106299558921,-509228340638787547400774831781167142965,-185816084671899064711797601647322204698,-65210408931383478456640151923261550230,-21997236256942122324441731810076775616,-7128027090363162113539034790602234265,-2217324085661203327930821459118264136,-661653318916712568079087408761417009,-189246727135238606501863830966765609,-51837935666948382519272290190021195,-13585649359436618090098821729836239,-3403159895141091160347204186124851,-813897534392759149473451748056940,-185615754744486244463074530416645,-40312639088452815279702444413252,-8325648766664033189278634560897,-1632501241102469434679905140981,-303379867142532979077936842584,-53330885500011203655512856915,-8849143707320450899083593028,-1382683808004914328582594079,-202905206632094009383799767,-27881894937372911016319199,-3575656364371256962349091,-426327381230222110617132,-47054144469046116545374,-4783484723411848846007,-445297027824272707930,-37699051971569207758,-2878877847560301048,-196337262101829926,-11811671835996956,-617085521474730,-27427328306840,-1008377133610,-29441812400,-640039400,-9209200,-65780]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert1 (x : ℤ) (r : ℕ) (hr : 2*r < 11) :
    (poly P x)^(11-2*r) ∣ coeff r g1 x (poly W x) := by
  have hu : r ≤ 5 := by omega
  interval_cases r
  · exact packed g1 q1_0 0 11 (2^238) (by decide +kernel) (by decide +kernel) x
  · exact packed g1 q1_1 1 9 (2^234) (by decide +kernel) (by decide +kernel) x
  · exact packed g1 q1_2 2 7 (2^228) (by decide +kernel) (by decide +kernel) x
  · exact packed g1 q1_3 3 5 (2^222) (by decide +kernel) (by decide +kernel) x
  · exact packed g1 q1_4 4 3 (2^215) (by decide +kernel) (by decide +kernel) x
  · exact packed g1 q1_5 5 1 (2^208) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval1 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^1 ≤ t^4) (hu : t^4 ≤ y^2) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 11 1 2 6744998937705 tail1 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert1 y)


private def tail2 : List (ℕ × ℕ × ℤ) := [(0,0,1786666592990797606957190),(1,0,1033374001536178692998804),(2,0,2055833640724628899187109),(3,0,-3413068092119810095874259),(4,0,-6656758627927497621403011),(5,0,-5789009322813147500969375),(6,0,-4900485843878865626224447),(7,0,-3725716702663431429839235),(8,0,-1625852468085581795663576),(9,0,-131914906298853853828961),(10,0,232399263204798251124717),(11,0,134062232965440614353785),(12,0,37928735716415215165361),(13,0,6462272824756413615496),(14,0,669827927276260296348),(15,0,37760585030403440240),(16,0,609026685618507926),(17,0,-39081926349850776),(18,0,-1395783083923242),(0,1,-825628457734282833166571),(1,1,2452155955365433643075015),(2,1,-3097812638924801015448531),(3,1,1774471434495904614694721),(4,1,1248215015391483259167040),(5,1,-279458644470415700656205),(6,1,2076424269534285775149815),(7,1,1842384495479588712286684),(8,1,-1281208216760195663115036),(9,1,-2358827952571018683931302),(10,1,-1389154605469434189066471),(11,1,-449021028617166066518499),(12,1,-87518796868402027560215),(13,1,-10025251181903827224579),(14,1,-536555733624170734103),(15,1,9256135521036979323),(16,1,2670470116412367899),(17,1,98402707416588561),(0,2,2204384071859225947163984),(1,2,479682210177731513017737),(2,2,8091839948055607803921512),(3,2,-283644597008579447465377),(4,2,-1636076341892195276362436),(5,2,-917020233591205458537585),(6,2,-2512248100400490101193047),(7,2,333956161267669484965918),(8,2,4342351820283448483540189),(9,2,3922470165918498039658379),(10,2,1660148539711533367718166),(11,2,384018238914320300593534),(12,2,44385142183558937143306),(13,2,266208402376120458380),(14,2,-625433750207789370099),(15,2,-80531727488154682908),(16,2,-4272814854071719886),(17,2,-83451957998705205),(0,3,-122756255757855783535346),(1,3,2705600928629502826262522),(2,3,-3179896540306865933622887),(3,3,5142168908055645062986235),(4,3,2282571844459198928027749),(5,3,-1762495614838252864664297),(6,3,-926464273689562859117496),(7,3,-3337257423207050900354826),(8,3,-5420290149228027619665182),(9,3,-3458898999268598172986923),(10,3,-1089268780349231927692219),(11,3,-162357611179348263744954),(12,3,-1352115055882839875487),(13,3,3493209802620643151760),(14,3,559866097186230307494),(15,3,37396803129704057865),(16,3,930996133876749451),(0,4,-125727848200055505960451),(1,4,572265503960042421539654),(2,4,4141297875731125591942887),(3,4,-2544471697175965994249666),(4,4,2014179452904458063419041),(5,4,3510519522684485848809734),(6,4,940133209875258526973958),(7,4,2753737034355020029448321),(8,4,3816197379905086089323529),(9,4,1967415890720033532625280),(10,4,448354823755510296361604),(11,4,24737918496185708465827),(12,4,-9789394315318131650696),(13,4,-2354749470234923969452),(14,4,-222736117653219429455),(15,4,-9042285682160033982),(16,4,-91719012811682480),(0,5,-34806030826853061651015),(1,5,-694806930541859642599225),(2,5,-200575450305005607830355),(3,5,2652755840895452999604919),(4,5,-1842043131284911374743896),(5,5,-1093364981155364242723937),(6,5,268450757479107799743588),(7,5,-1860303572180505519863824),(8,5,-2231550811180432140555646),(9,5,-881527742050837533031072),(10,5,-121445533523459339293323),(11,5,12197057882540091457498),(12,5,6415049734003921650178),(13,5,893190167874762569693),(14,5,57223440146857833919),(15,5,1398226915432737761),(0,6,33657638863783544498469),(1,6,122793192364249198142694),(2,6,-472731210686335435487394),(3,6,-247541469221852526598738),(4,6,1602371394796538233757806),(5,6,-23278279307388418464095),(6,6,-23443753785807251750238),(7,6,1331656184057678715103490),(8,6,1059198997231653885033280),(9,6,272242147105862012863924),(10,6,1355191000182337287529),(11,6,-12465311727043889336595),(12,6,-2595186162539363065624),(13,6,-239397431186141578434),(14,6,-10672977362165746768),(15,6,-164861936601894539),(0,7,-8672225733044506616970),(1,7,11944690933543465134324),(2,7,104135920148272228838790),(3,7,-276326831870576442749906),(4,7,-352161715215914628022761),(5,7,365470060909518908689486),(6,7,-208434100270368233573830),(7,7,-690327967644669483431806),(8,7,-342440981850448649709191),(9,7,-35669536694588848874396),(10,7,15202523100570103253669),(11,7,5031701033041840010301),(12,7,608488235968744942468),(13,7,34011633229079118382),(14,7,826892688661774511),(0,8,1022375582445026947893),(1,8,-6046216845588007649358),(2,8,10386033099689268604366),(3,8,88318074875577447637002),(4,8,-41615232704317046477024),(5,8,-90659242762076084659353),(6,8,227458420196324251971211),(7,8,250077632055976239406864),(8,8,65652980877822717300320),(9,8,-8534666814790160511950),(10,8,-6502473389645731513092),(11,8,-1060525288131361509940),(12,8,-65591946677971779576),(13,8,-1008980048995412256),(14,8,325289457540432),(0,9,-76354655916123286303),(1,9,71175091513759466324),(2,9,-7075148271425381183820),(3,9,-4864189799449317443967),(4,9,26147121093969135050623),(5,9,-24199898977296870432500),(6,9,-96313925355618223934387),(7,9,-53085952667438488115556),(8,9,-1530816206765130024152),(9,9,5463686879741772352923),(10,9,1363110435333767608425),(11,9,97120171640950721697),(12,9,-2107705356241505846),(13,9,-338127978510650426),(0,10,22652013170697231202),(1,10,229364097336039287699),(2,10,798340835878089987987),(3,10,-2151117392086899151475),(4,10,-632875253695202172984),(5,10,18213433890245298310004),(6,10,22353123454400846047220),(7,10,5376339926309303709366),(8,10,-2302063769807879662613),(9,10,-1143096465946535475123),(10,10,-113097585656217959118),(11,10,8483253822840902070),(12,10,1636132777773521111),(13,10,48699506437068578),(0,11,-6686520829657078788),(1,11,-32037382480812311701),(2,11,65129394230142671163),(3,11,220674494714650798892),(4,11,-1875342511979127845563),(5,11,-4879321959205142811390),(6,11,-3035403369946778248383),(7,11,192079409683350195293),(8,11,567726967772760545596),(9,11,109920148129330279153),(10,11,-6580057133202365666),(11,11,-2774356571998484802),(12,11,-148659337824014024),(0,12,892449482345493338),(1,12,-901322108606116988),(2,12,-10540405646763593510),(3,12,124583016223721818994),(4,12,606118970322117736225),(5,12,760321194157189093324),(6,12,200492132603432285917),(7,12,-137696008327912643770),(8,12,-63635069274264193013),(9,12,-513095973695289663),(10,12,2521359472549221213),(11,12,268192373127495376),(12,12,4917795507816443),(0,13,-43398896615979009),(1,13,193899844917711604),(2,13,-6082123049081890937),(3,13,-47005194246710588329),(4,13,-104097722013128961775),(5,13,-74388155524773023451),(6,13,4418230348759558226),(7,13,18736589958322418693),(8,13,2648916798344722871),(9,13,-1089158767667618522),(10,13,-253397795011572456),(11,13,-10788031459699739),(0,14,4136825410022445),(1,14,190878054381461013),(2,14,2356327534265168730),(3,14,8620877274860981270),(4,14,11851954996886101230),(5,14,4488664198438902636),(6,14,-2055760102592256613),(7,14,-1168681843145184690),(8,14,171254073456883004),(9,14,118536348644658119),(10,14,11139890671516236),(11,14,45767363266681),(0,15,-3212436892451801),(1,15,-69966655489708649),(2,15,-443392511698437287),(3,15,-1063093821227804212),(4,15,-980898669665592461),(5,15,-149987122932106824),(6,15,171495488629041570),(7,15,15621809649539023),(8,15,-27567460362111866),(9,15,-5577931888828187),(10,15,-181270844533030),(0,16,970128139909019),(1,16,13126845637513748),(2,16,56825790850750740),(3,16,98515172373591078),(4,16,63863821965558146),(5,16,2540653377231900),(6,16,-5814854128266351),(7,16,2563970055424932),(8,16,1420690931400146),(9,16,107818721034766),(0,17,-174287812995583),(1,17,-1702104242979308),(2,17,-5523824997879937),(3,17,-7297247259748005),(4,17,-3552794345846557),(5,17,-164274169734780),(6,17,-34518572493027),(7,17,-169933020091065),(8,17,-30213717657543),(0,18,22287957260233),(1,18,168000302194543),(2,18,427443864373659),(3,18,445932771291875),(4,18,176023870943102),(5,18,18896614879723),(6,18,9099871301290),(7,18,4105586617069),(8,18,135435512303),(0,19,-2184496889428),(1,19,-13137571053089),(2,19,-26799977023743),(3,19,-22497571468596),(4,19,-7434515485915),(5,19,-996922761716),(6,19,-266989638566),(7,19,-33381659885),(0,20,169408582686),(1,20,824476581271),(2,20,1355960508315),(3,20,912222428005),(4,20,243567919826),(5,20,26468619212),(6,20,2643344963),(0,21,-10497018721),(1,21,-41334331934),(2,21,-54203223564),(3,21,-28348948348),(4,21,-5584332901),(5,21,-335557026),(0,22,517137390),(1,22,1624638982),(2,22,1648158582),(3,22,629346070),(4,22,78372732),(5,22,1316222),(0,23,-19898823),(1,23,-48356152),(2,23,-35810049),(3,23,-8852555),(4,23,-501482),(0,24,578446),(1,24,1026659),(2,24,495408),(3,24,59246),(0,25,-11981),(1,25,-13880),(2,25,-3284),(0,26,158),(1,26,90),(0,27,-1)]
private def g2 : List (ℕ × ℕ × ℤ) := (12,13,30204147536682) :: tail2
private def q2_0 : List ℤ := [-1357552708063211416414,-19703422470066132891317,-146049881951584855205234,-734151381768311904112079,-2806005496476668096655016,-8673891204249934578636735,-22534025085174214099820703,-50498232337068566597975722,-99462839725155956848032626,-174618921788684691891324206,-276238626882482141624092150,-397170416464739358206064145,-522618539249045030288818321,-632963176461439090030400574,-708931494476629474963541419,-737178143908543805278880524,-714037592334070577873085282,-646047251787634983622693308,-547304323605996906026792127,-434993350386976440890509707,-324904895068984906985213058,-228381481340343803853814132,-151252185462451838388809843,-94468847911903379532461494,-55685903178143166205539143,-30996684832957828951086372,-16299244053323769414973292,-8098411944188625456237344,-3802262148569202914160180,-1686773742303142935874481,-706871890537547067357290,-279719991494299374999022,-104464058825264703627531,-36792727671506018466540,-12210283654639712519031,-3814136679021506347647,-1120021614656453821315,-308728070285708885975,-79744806481223712421,-19264025955844719198,-4342313813896025560,-910932290173327459,-177308169490507404,-31910313145516172,-5288471180106257,-803279070400585,-111202672855708,-13937781366457,-1569034084701,-157105942729,-13822815279,-1052235275,-67902516,-3612190,-152096,-4753,-98,-1]
private def q2_1 : List ℤ := [-108708930384804641187716,-2054033674841030103727373,-19627134656317413241811837,-126225822451406609139825267,-613568299103349017858161823,-2400532720090396970688643971,-7862155497533961592383772042,-22140147120254163087342419927,-54652059183833746570496054361,-119985213883363079487097336762,-236942878420489385895391000164,-424672966355612870117186808753,-695867583133806833941315057955,-1048745776754599071681098447357,-1461051694862157245970038379099,-1889522390876382930521105758289,-2276639420999280221213871792565,-2563490439613963997951222656674,-2704684401952577059448163483347,-2680051873569410662198576187635,-2499026667665514228748742141234,-2196556861526115414333663584005,-1822630826699407981572762426169,-1429520422278593698459866281451,-1060931930173135659476076123647,-745740071866988730419906610970,-496845130386796278661732032035,-313947895487298541077247764125,-188238803128397225138384530129,-107135577302535090166938509723,-57894533287778042385491044776,-29708253240046513680188716593,-14476385528952796673431335709,-6698017548957712946171049742,-2942030305062855543025162331,-1226381993397729822778834703,-484948431192304554501127332,-181810361634818742152385135,-64580809798833828969966581,-21717109404752248004287105,-6907258390951595987430119,-2075586634045967697237240,-588522249859456312173526,-157234957579202431095996,-39517566291233859558809,-9325659779499887275077,-2062056327790982904231,-426196907580690189163,-82114590005937848209,-14701837346440607066,-2437268864890518122,-372574735515431290,-52264327438591834,-6689915627915723,-776148833448053,-80961797634966,-7519008504375,-614163627959,-43440761182,-2606904014,-129063870,-5061420,-147420,-2835,-27]
private def q2_2 : List ℤ := [-4241622854475371074842202,-98421760613140375340586846,-1150509357006369922935315145,-9022516022856099252311082043,-53336878493346767446696541560,-253226934214282143998491338114,-1004657940182954766334417017030,-3422368724548532615266894663494,-10208331974180084818172881319657,-27060088769804818653122907684632,-64484350849986259298148505685747,-139419594052461363330359829516252,-275542344186099852894210165470819,-500883437765539617324735929405151,-841825929684416485392679923207219,-1313877223396967709727925370450716,-1911467879515148201502531585498252,-2600553462705967789423533067309113,-3317956340112323911726464963542872,-3979642123560819076967309338438643,-4496916000487089907653995427988511,-4796200401436550074290887285242991,-4836227161511209883121495051161532,-4617117196655690462071674187685458,-4178698096893275444561853289327112,-3589213981646932440661497612318358,-2928643236338782543940655625825251,-2271991149247085546566370829495261,-1676998134159794846326731853029471,-1178445063064200418254682442598945,-788782814583711153700814962282221,-503101323849746281639841556747948,-305873694108627302236812909193420,-177303756481828496016419816942468,-98004578475758144689266095617023,-51660038371471526784292469403684,-25967770162504647135600860910943,-12446358528412544816092839536556,-5687195273563354569178846634991,-2476774482669958985383737589022,-1027672147990984212772270252555,-406080015538563440955122422453,-152730893245691181814082920860,-54642173283740090574099477099,-18582242666232873244164775731,-6001687729652901149257237795,-1839241960451984039411156907,-534225190066870968060959109,-146892360779836993883950010,-38182644757220929678601224,-9368134961983370150060994,-2165737417283685246858388,-470841934464601236552258,-96051698942549463034035,-18340706667994469887791,-3268777555798510228895,-542028278844970565190,-83317301169272482013,-11822103823210748181,-1540914166917811524,-183443866319726992,-19812173756220786,-1925510443020060,-166747580318990,-12710219538471,-839570002089,-47084830312,-2179968570,-79999920,-2181816,-39312,-351]
private def q2_3 : List ℤ := [-107166560490004980971483477,-2942205421165189860181395342,-40622506867724164578260113475,-375707004841990887158563197063,-2616109458734990868139927544156,-14615486897706757089882580112954,-68181209104402408400795677340387,-272945460930807561175973693429794,-956421526231433450808445479228911,-2977747432866947477980240339651267,-8334211172684017014098043873055634,-21165851792782155484197040444572766,-49148462477552738611995957456455580,-105009627800693926396764259138523820,-207537527001912478917997205596708643,-381126465776081620000352821612010315,-652866525060911851780026781607848155,-1046677539125746654064494332609367934,-1575059119825787609437472092838247664,-2230391085202984466803739304227270838,-2978769265379547636507607533739078854,-3759429398611760101429793654443541055,-4491541840293642906385985131761167615,-5087811703817280500719627190854622646,-5471761038235312258747735603614769675,-5593912016779154040552036087850620800,-5442132120481245342081421941585104926,-5043204755200233916973833850720972017,-4455525522000145180402031711787439118,-3755542269237719498948118210856693465,-3022133798665325339428809599138308064,-2323112816209577511355407293728240103,-1706693681856777372930337928765812291,-1198807673344146255702070228289613654,-805379738563351710615963179078450375,-517639899770689529830147050857509972,-318361378557441359984933022096138836,-187387362851097838269975517598806535,-105565451280016103988766918144344740,-56920956369637623468399339429489499,-29374595363423434331515912453272003,-14506896823569642100634350948446887,-6854986308394653817386498490019386,-3098611240356669252374290393692766,-1339451007621145668267280353797566,-553512663358109818138945300264413,-218565105871282720597969388650169,-82426449823219371295709465210420,-29670956293687073731220826919885,-10187955781813713150515202235427,-3334316257588323989003690009104,-1039259243876572178295335325679,-308196452884749091768234993724,-86867932233690078278918496876,-23243873571667665329982307529,-5896657538453327628718658951,-1416180438373217426260161608,-321470773844304265833484763,-68847540430237336241412372,-13882928005990911273034223,-2629878216844247006093267,-466816946191756584353468,-77422412369553954084305,-11958641429834702413068,-1713877470865443725306,-226939323146403226866,-27626790618633434846,-3074261658858515650,-310589851517604850,-28257563685769050,-2292365003041950,-163795130744700,-10148565401975,-534187404725,-23226462675,-800920575,-20536425,-348075,-2925]
private def q2_4 : List ℤ := [-1966409975504574618876930688,-62250468362647975794236601637,-990158004916008646557811085604,-10542241676818067275826890320274,-84455662390532313007399896968988,-542604015529968191493215807701269,-2910052414183487203564442207833148,-13390802464303786615554052715162858,-53933435419783853835976839000692820,-193023275627625931923992249924921060,-621130341778260398912626422757436863,-1814173740923079489134047789674622381,-4846727963988243689255293210722661742,-11919932236960646263261239709354392999,-27132828661539551554192241684157964635,-57425479421735634540623565537154367771,-113452544125646750481263308341216413645,-209945662451870260989994250810617195590,-364986249782791702066024924117092951621,-597666231393147642024748688041210389961,-923965058161227704349547243174393145664,-1351309750901065464311975949983800915083,-1873037736070410427780824865295994011318,-2464534423980943464759457343082450172618,-3082832595361955529633649813458976907287,-3670759716849603314712792829822196151377,-4165421246658496386209804073363319795362,-4509338021725038259215562406053223906168,-4661489074906410401516556419774551809832,-4605314743511106979990216298647976761736,-4351539008673687596971941049746369691537,-3935193813065862191199819788347589960786,-3407902533753047997786052363125794637147,-2827702973141283501852981608635451990784,-2249082834496943241913956364779896307680,-1715437713539407267361035811695801471072,-1255133329175130941286361181886455529403,-881198383689033485714688325912655644583,-593781808130496280219067097617540652551,-384085237717267508822105975499203710765,-238524163469362777888741599045761448007,-142225181597565457293378868677844315743,-81428117021925026235639352921594781729,-44763062234747261268079952829985670793,-23625757262990457311662203606424804645,-11970837009083563171574677577921766283,-5821935679931170862594436742070412522,-2717216793132921837091845271468497706,-1216699081217345483425036132412906222,-522527935615282867152978643853149985,-215151977219222879476013899491340046,-84900123048537429587032673238783286,-32091536785940854100939117303418480,-11613336090104927944837081032740340,-4021093565081704989688658720078465,-1331244780952432444360650720960985,-421086449954324340801390606013925,-127151618077558241244851705692005,-36619218374955865278614613377910,-10048244703381886598066678742870,-2624078030809205001762715709340,-651372566055794200080727652500,-153480380217989511094680401395,-34275882954280220520989209845,-7242824120846038965888142810,-1445446530453696401698481064,-271876277877250840264639441,-48085248960551596613761067,-7976256588140719475003099,-1237279232526938628980330,-178890210440662515422194,-24017470029073982703466,-2981424431057115287412,-340502634421971511154,-35571546399387490450,-3376013942008876550,-288720769973897750,-22029956954752300,-1481383251125050,-86426770730300,-4285945030900,-175658798250,-5712525000,-138206250,-2211300,-17550]
private def q2_5 : List ℤ := [-27870073462251386354009543571,-998268965022937437983068087207,-17957041749009162870371822215401,-216131928051275587274710730203925,-1956800159675842647442774030628200,-14205393417616014745273685112080140,-86077109224693061246378080660762338,-447523166368935698680443903670961221,-2036732538559944650742163458728429229,-8238252061193883836559978575884031036,-29969240031803078973349638692825773224,-98990016394256936851991477189428116853,-299202202956441425066627973933197170071,-832929491343878277716575334198706184173,-2147295056083836070864326576545255822606,-5150333165038417943312178509681390030475,-11539252599389579310617139759716807497255,-24234146156486966273115439386878775943921,-47852481093341485347770607364701181631613,-89077513135270850978526631043386545282399,-156691200642148343803271547420474276022379,-261003082794127801500034191205408731681599,-412462420538422169868515389412585743697072,-619425104966489431798566788416039277866692,-885344711929788772714899742583916583949510,-1205988742864155138101654047447584434116377,-1567514550499868827781770325039057962067268,-1946238571307189574354654547368160117996496,-2310624185463055320547938412417766885542960,-2625441515123060865731927977701351946783296,-2857384076780550644136182773652241848877739,-2980899513064901426779674799504666378236562,-2982815260944051714976448466299795736471211,-2864604633675272429841448633869678166760025,-2641767817836482153643732873479589881786967,-2340581052032803223869689818106630280506523,-1993131838063724819180069987273253782293072,-1631901790193278352730781024957685413988276,-1285107095169330164512725991416644832484283,-973629918579437435433215171743082878982265,-709840756650802240866998273865454273830957,-498110166138020235761018331548915791187079,-336476560854268037843045202800819397054403,-218826328896606538041626545105323588723283,-137022969294596224246831090520069540971955,-82613961818047542789564116903636909865785,-47960171713613287279592417217564262516871,-26807721435700280959944171630840337774359,-14426447022200524845102724347143830080300,-7473623314239495423154577010276133087562,-3726582843990327733185367732272542561118,-1788202167068018626436102485181111496294,-825562385825315532500153051410799865157,-366601276047058991318168881418439452220,-156535821825885100492719104343180184166,-64247302205422435580663055441112092730,-25336293796667527509226269801449839431,-9595837228714996247231443573588884228,-3488643344515266397810428657532826803,-1216810392959432065676598694251866382,-406926028830023623686318312182190866,-130388989148408604685908864123422312,-40001563760755652749729888960699053,-11740052728400400339188918825113884,-3293309920989947912097682445951122,-882145078003375105592232284577426,-225386046476972694350329998047454,-54863510250228687280898934072008,-12707205955432117577498334695103,-2796479151230549292571316657684,-583836740266760079354156674836,-115436510553625057586524333011,-21574540142101780781603328253,-3803391676568879562168335705,-630975828486041237461964688,-98248893207639184812658283,-14316502602827573948006984,-1945792304074162830460272,-245734201537172976686086,-28712215195060932632790,-3088396095582171587976,-304046181502604479680,-27208850126691058350,-2195274308423994630,-158108894889155280,-10040632851208050,-553483576425780,-25946033660690,-1005683614650,-30944293380,-708647940,-10737090,-80730]
private def q2_6 : List ℤ := [-316910906262132112526844831828,-12659249140336297481972253347832,-253878471280282737420116203507791,-3406011466197060660481475595376687,-34367686173757473341670580371810566,-278040654215097987132187245177430307,-1877592129227584113507552399203961698,-10879937340382108761361850309561548843,-55196427961376977828360455313227229423,-248929123746411490400133581325426807345,-1009962136966783991348436078816466678580,-3721867191786493405676759039498101863210,-12555990698540501358489563967408083132410,-39031207122430606526198623890418795779541,-112418329513767962371151678598835769551827,-301417845721636606200182355693777680448984,-755384109437291424726959526789125926192611,-1775676170976830890433196398677430953912412,-3927319460796930605417588879421381110930507,-8194933496082128605720020122894818079064768,-16171749417177105771270859841634690773674148,-30245574445949332404681490670310299872165720,-53714583909757808046631498986924352511748845,-90739211793822278317135072147712971293300097,-146030159438785137324059847996777095341679980,-224203219580881420936030426092987386467879725,-328807752283031438627310368595355841686859580,-461148756092830343176440550169477322155065631,-619142845607521465530193515811979839689598364,-796530443181972454618673136402462808068547044,-982764230950723876788783033930458830409374435,-1163782455761135312529069438940455148109476526,-1323668228977803427897003193494699665033456921,-1446947044998706297564765252249472238419208863,-1521064819998787186235413530625498939258964262,-1538494549154231566033327041178703974212929196,-1497982554820602029314911299051489031693960736,-1404652284692766651720972562480764949605269862,-1268970544678840281240313742489129867378371353,-1104856845927591535326819719815758517348803077,-927397902329088814636689709076471595493879561,-750670430772749541073090789846766819059357500,-586080701605116710218048229361298169003768912,-441445628963948021121193923665080407422929067,-320834438498491589598645820170949789623969178,-225022997106445714780153495550627517475153404,-152320901314272027295614330101993431264465773,-99519881267708272254928395917945960063532315,-62761861829434112019077921224625106957432020,-38205175951118132067932822830627241070938058,-22448162736643281036400008751637547403397424,-12730645250180442491324924263423140658920800,-6967818070571772478110211262034727380815035,-3680209550555657893727986977385446334978432,-1875499201827530901747450392590433934409218,-922052038715729410241745613647944489586679,-437219864921741249185849102239384895906079,-199916024836667903132536649179050129482531,-88121353962401466912864519485350169905496,-37434130740895753148613285743568508040041,-15319993600738250494699052125439842888476,-6037930470101166154079566779706776737046,-2290726157460726156013914842489715010679,-836203656394136069896071962667896022887,-293550864259992570546576895086331946130,-99047776993571496733952918805021671202,-32101953187153138730253598946430649666,-9987454942661641411390185365670015593,-2980576846444633534831020605813546960,-852560990974975669688625577885252579,-233537934807924218157710894237217052,-61205491166972946980480472060862014,-15331414687603687193527702766093247,-3666494590712447168832972910592763,-836124418225261117605948699782721,-181579574760797868822037485816432,-37498159937037063172228954286499,-7352063404396813410795504252158,-1366171623913139988028897847034,-240137532630220628184270532505,-39842455849558636290679077030,-6224908001033825798464017479,-913420327312128443183856095,-125507555158697319691419798,-16094462568816818262676446,-1918846704783161313158768,-211774957782073244399918,-21528019547560976017414,-2003990346218224227710,-169654491995853254390,-12955374020721142780,-883534604965577950,-53153059286497170,-2776897465852510,-123423173713840,-4537698615450,-132488155800,-2880177300,-41441400,-296010]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert2 (x : ℤ) (r : ℕ) (hr : 2*r < 13) :
    (poly P x)^(13-2*r) ∣ coeff r g2 x (poly W x) := by
  have hu : r ≤ 6 := by omega
  interval_cases r
  · exact packed g2 q2_0 0 13 (2^247) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_1 1 11 (2^243) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_2 2 9 (2^237) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_3 3 7 (2^231) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_4 4 5 (2^225) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_5 5 3 (2^218) (by decide +kernel) (by decide +kernel) x
  · exact packed g2 q2_6 6 1 (2^211) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval2 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^2 ≤ t^4) (hu : t^4 ≤ y^3) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 13 2 3 30204147536682 tail2 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert2 y)


private def tail3 : List (ℕ × ℕ × ℤ) := [(0,0,-8193211209859582206132),(1,0,-5528182482586466416924),(2,0,-10015811667071907186938),(3,0,-17844240251984110662929),(4,0,-22308641958549224735842),(5,0,-22770083535308397512798),(6,0,-18342481474091143847324),(7,0,-12244695676859815380960),(8,0,-7652137957818432760094),(9,0,-4544995052654106306018),(10,0,-2319657183747542645020),(11,0,-938811807012493114750),(12,0,-293179902932641476990),(13,0,-70537908399248958906),(14,0,-13112490888341135004),(15,0,-1872302614906949400),(16,0,-200056622466394414),(17,0,-15059458887560010),(18,0,-706708441908658),(19,0,-15405352654713),(0,1,-2011964107359158529850),(1,1,-11876949419872785302670),(2,1,6188958087157311586939),(3,1,13430046282468607077713),(4,1,14643120900192830235442),(5,1,15251951101874241514746),(6,1,10469496036915331248189),(7,1,6734912453683017166661),(8,1,5960078532671888008020),(9,1,4627215076768165567532),(10,1,2422606973324855405865),(11,1,836155317909704216165),(12,1,189773936544081052058),(13,1,26784847365976307762),(14,1,1718472805084849163),(15,1,-138636062766116125),(16,1,-46758830200439014),(17,1,-5559242273984042),(18,1,-362475629219788),(19,1,-10602425995966),(0,2,731627955498689892244),(1,2,-6843244947791757631875),(2,2,-20834541601084972011552),(3,2,-9155122853888314909032),(4,2,-8263981294363359563208),(5,2,-8549310837119419587192),(6,2,-3451302149847657685363),(7,2,-3514540651130218920308),(8,2,-5407243936834338247334),(9,2,-4090610427661311745002),(10,2,-1644350130515811868485),(11,2,-332333398287809591680),(12,2,-4156494531167000820),(13,2,16001845141246047160),(14,2,4479338554998324731),(15,2,640315828861323692),(16,2,53902595350619134),(17,2,2614079342068061),(18,2,60448855860253),(0,3,575169968872777078136),(1,3,3887199179685326763307),(2,3,-700332805040339881837),(3,3,-7510291938109058144158),(4,3,1205456450123301872083),(5,3,884219728591156669642),(6,3,-1291948983115937988177),(7,3,2532909091059324650890),(8,3,4300045559043366598711),(9,3,2331953933724020345488),(10,3,458864902236208283165),(11,3,-94151262125826465014),(12,3,-79848327870781519315),(13,3,-22176128923158821814),(14,3,-3439906156703674847),(15,3,-313046466708769318),(16,3,-15432309550200319),(17,3,-308797140127567),(0,4,-205533794654970037032),(1,4,36843302082614645534),(2,4,2361103762634186159128),(3,4,-554617024192561889685),(4,4,-3887901416907024446272),(5,4,390863709255838891100),(6,4,-56338760724785749140),(7,4,-3101079265719696180983),(8,4,-2601248174693517018292),(9,4,-661526823913114507250),(10,4,177882236228523307348),(11,4,177780143888724083077),(12,4,58867349111268317508),(13,4,10908725645868246448),(14,4,1198888753226036152),(15,4,73301463588663807),(16,4,1928729701162040),(0,5,15875394421762777797),(1,5,-164081717344668500076),(2,5,31702846887777749502),(3,5,1325239840093355770479),(4,5,127712966696455798266),(5,5,-1171974327245535981790),(6,5,923647800481174621832),(7,5,1819571371311316151543),(8,5,681086984783337582352),(9,5,-180303529109085121096),(10,5,-246496385243581926670),(11,5,-100016987215985888279),(12,5,-22512331526079416826),(13,5,-3046251783760162502),(14,5,-241257992811670576),(15,5,-9860843603705479),(16,5,-141841758350397),(0,6,507130712160804242),(1,6,1592988116491179422),(2,6,-135664827278325364320),(3,6,-65478815588760548198),(4,6,442885281747289890026),(5,6,-39599686536142538988),(6,6,-848781554339786346958),(7,6,-510935857759419861832),(8,6,84908435686870775518),(9,6,213424367376384473274),(10,6,108357933229607269124),(11,6,29534194344221422030),(12,6,4818712619924238238),(13,6,464434494581073324),(14,6,23945584963162226),(15,6,492421830237904),(0,7,324891770241523366),(1,7,4884887316633659356),(2,7,6961722517542359413),(3,7,-56698308204840343678),(4,7,-21172809270824060500),(5,7,224248074196444063402),(6,7,228414320791610524081),(7,7,-16405136412142222710),(8,7,-121725692711204108884),(9,7,-78006367052795252806),(10,7,-25691488481099075215),(11,7,-5028830774403171652),(12,7,-582903148933617582),(13,7,-36248608933590648),(14,7,-908228665408071),(0,8,-99742246651915378),(1,8,-149674311672335611),(2,8,3145042767651324834),(3,8,2493962159620075501),(4,8,-33153449945292101852),(5,8,-55284150342643556733),(6,8,-3097021909533415822),(7,8,44447616129449472086),(8,8,37131404281026720098),(9,8,14942722728108336413),(10,8,3535445228070577612),(11,8,501941732407462753),(12,8,39089059019537884),(13,8,1248014159776223),(0,9,3776972922554370),(1,9,-87137231678717626),(2,9,-6339433729165943),(3,9,2988452070041445385),(4,9,7586153749475570066),(5,9,1974546457141099072),(6,9,-9823427796280136885),(7,9,-11630582236755003277),(8,9,-5933942835127643266),(9,9,-1742625306718197762),(10,9,-316286069468156410),(11,9,-34166607047243986),(12,9,-1836189887221480),(13,9,-28290420901890),(0,10,500849306347789),(1,10,-6566911969553803),(2,10,-173278590464862470),(3,10,-624731799226959760),(4,10,-357084177952780481),(5,10,1337945329028032298),(6,10,2374160867395839753),(7,10,1646345579751267472),(8,10,621900253858408525),(9,10,148483080557346521),(10,10,22772953594005055),(11,10,1994070601386752),(12,10,70118846471289),(0,11,236572169494038),(1,11,5863928061804827),(2,11,31961714680179025),(3,11,33069527857736034),(4,11,-116494622754854435),(5,11,-318631840304265992),(6,11,-313806545472567875),(7,11,-160694930195776228),(8,11,-50133646136571417),(9,11,-10380775557331921),(10,11,-1276403500175804),(11,11,-67467661029972),(0,12,-90895091273672),(1,12,-949360411247150),(2,12,-1786396959063486),(3,12,6670736413805338),(4,12,28503670276681922),(5,12,40610030346175906),(6,12,29004464551920032),(7,12,12001623978250942),(8,12,3152421164511150),(9,12,503943434626954),(10,12,34866702801308),(0,13,12823707133895),(1,13,54134288293456),(2,13,-244553447082105),(3,13,-1698016567735460),(4,13,-3537623737963028),(5,13,-3562393517754890),(6,13,-1981024616719792),(7,13,-654822429013655),(8,13,-126836579518131),(9,13,-10972875618488),(0,14,-736484238224),(1,14,5151347418399),(2,14,64725451539364),(3,14,204072830593926),(4,14,293380184534710),(5,14,222221878002649),(6,14,93980754777945),(7,14,21900154015418),(8,14,2238691021826),(0,15,-44794285312),(1,15,-1421425164327),(2,15,-7462444525662),(3,15,-15915764451090),(4,15,-16782424651965),(5,15,-9321933792563),(6,15,-2675932456393),(7,15,-321893190024),(0,16,13498603104),(1,16,156253605753),(2,16,545475150766),(3,16,838919350087),(4,16,633366824440),(5,16,232171194703),(6,16,33666618454),(0,17,-1418851301),(1,17,-10701635574),(2,17,-26623265844),(3,17,-28876985291),(4,17,-14118571005),(5,17,-2567206978),(0,18,91394975),(1,18,486183866),(2,18,844663722),(3,18,586130930),(4,18,140272657),(0,19,-3888814),(1,19,-14338774),(2,19,-15810095),(3,19,-5321392),(0,20,107432),(1,20,249927),(2,20,132822),(0,21,-1758),(1,21,-1962),(0,22,13)]
private def g3 : List (ℕ × ℕ × ℤ) := (11,12,129022056800) :: tail3
private def q3_0 : List ℤ := [11950285496332428,117102429384475542,585705407065148664,1981460767409540193,5075226492586393822,10453991309968897075,17972399665340673028,26439469924420970410,33876548770724185204,38300328918145298879,38587280928103871481,34907816095416452944,28523694691922895038,21149434950567282135,14281046184279103530,8806065957559051090,4968760876772001673,2569055753375322652,1218238102429561773,529998221940519367,211512542513047839,77382063743811309,25923360335786123,7938918404899392,2217524568183720,563305100193773,129653744916417,26914931857996,5010514243458,830526027043,121482270018,15502598748,1700563263,157213818,11917673,711620,31395,910,13]
private def q3_1 : List ℤ := [948197547673578965,13095307284231857965,91585531630993624000,430931216285199802802,1529571797133692932389,4355353702913503338356,10334741935869518267793,20967430898108136403605,37044491158208937350269,57778238238797757300851,80393130516856259470298,100614864335190336047224,114011475411384944300831,117593953421421812300483,110878993648287317086984,95912396930012647167064,76332832907267639332357,56023581779472259464946,37989196144774443714516,23834504500736660899014,13850792275027954159914,7460762119601174505681,3726580781774553007515,1726242753537405155087,741431620680569409094,295120865197626679134,108776116668781719878,37082861866001479892,11675211691721305210,3388304310585826128,904289336453826160,221309094800779612,49494596042548027,10073322210680608,1856334091487092,307857844322788,45603597075002,5978134976530,685427684704,67706691948,5647814032,386995448,20920900,836836,22022,286]
private def q3_2 : List ℤ := [36070776977276606299,641389244223101634708,5758597561320470999027,34719318013968613643177,157758308026746530968767,574952820289796902336432,1747073955736531243320170,4543796013170163124119276,10306758519866116924009639,20678741656646467396935443,37096093646899270818039485,60013097285550841328861286,88157976367805973663597318,118252041303156053482666316,145510502581163836016069715,164887478573188624381248526,172617152277449609973675747,167398954126335371219892329,150721126655264768176281204,126231078211293223690582305,98493299933330804117007014,71688324986286248132269496,48722868568847430377861133,30945609447275021492694148,18377693479740311603908546,10208517810313148488504174,5304949617833324937404969,2578865703791995271126557,1172470744329615566631635,498323718658831759540735,197869231143223939958099,73337956635892009413989,25344806334963456373018,8155956118506839159132,2439952915485497884773,677279214668712158601,174035679182825758277,41287554299902768497,9014204678585105623,1804394947980837289,329685626790610548,54693031646433950,8185871935851200,1096845503256642,130330432648770,13570433533272,1219429658832,92676569328,5793879483,286137852,10468458,252252,3003]
private def q3_3 : List ℤ := [874903999193642482022,18993521168181104875939,207947508694499494933908,1527751183428004298412817,8457190450275091723761745,37560469040783802752047717,139179520409735997097888786,441894415067140502181512399,1225408540683347875030882097,3010947915295891408413462537,6628470199780181547681254571,13189736831066066602558277491,23892410999196447232492102996,39629275356808375856900735593,60478997645900881598540443839,85267670191902834914932376338,111439761306687645461806920170,135404137777829879521337982109,153332119601421988811438663431,162166087634107517988114082527,160470287502685178266680798184,148799923210494670559992214913,129463744117819644051520758169,105804552095845747900581791651,81294864611995046118556258501,58768130630843112869969307449,39993484731256586206171766215,25632398225285906614054099577,15476203079941294494603658936,8803959048564678415173029455,4718838954370745454274714221,2382776235808751402338118036,1133213077823956030841845423,507399371869625308905752214,213779740221141926358733150,84696416664429710112912842,31526826244567011549153298,11014708836992503706034482,3607642460820814257389128,1106172468842705845055440,317002768180721066492643,84746968190308199794704,21089126269649348293089,4872719585386027643142,1042307494668492696129,205713097027608818124,37312680801278655465,6191142019082082492,934612936182774240,127528920778060260,15605722955831940,1696170782351160,161784669137420,13335313593980,930797716380,53504243940,2432129700,81981900,1821820,20020]
private def q3_4 : List ℤ := [15168278920813949983605,388305481427757979328873,5010214231453508965933738,43367913161987906384623731,282858259958026413056997461,1480621171404174544822370132,6470306108605881963787648849,24248586348287769656671780164,79461569443746558529749719662,231035447996152423789820373313,602799723087648204175075218424,1424144422399034364451918005910,3068975117155602179252125892186,6068781730822648037354329930657,11067616271201817996433194537338,18693169599160120993004244630616,29345628286486379944601841508955,42950175224766727047052037917872,58761096062162361727409075848623,75318851879370734222954619433502,90627211430712676219706605674513,102539848662499908734095457184532,109255870378720946550720184291297,109765802989032134126766797874927,104096177192089535037639796001379,93272691891848297614281218003288,79026132566588330696646107789405,63353589287519851229724861696027,48082989937872772881596036995689,34563529555300967679047025635808,23539196210996653265986985177219,15191779058224929760934915886907,9292298122782377214008768005875,5387007803953897692965443388220,2959739082471989484042283450130,1540887234340147552766549783204,759956111781118642923530392850,354937898298301102117411292312,156914933537007937626162747850,65626592678476074262645296256,25948118956797132772792508036,9691632078889776062306278985,3416262491130210361542934318,1135287260104310495835701930,355246711157479330728616784,104524705825184792637488054,28872448665931096057900460,7473788918551322734047492,1809254970276417010027065,408644743774300381163256,85885729965306936932043,16745501741326230675388,3018216201772407262659,500852787877643215021,76158292776523300313,10552358260645051270,1323517550165585540,149072016738066715,14932051746514340,1314112794807540,100049690712790,6456904516580,343498024030,14463569120,451986535,9319310,95095]
private def q3_5 : List ℤ := [199694712608819135635032,5883095839867587996081483,87324542295285619085228208,869443776230142726997667297,6523421071716348119240094482,39293007135790961586510886500,197686964373568603052335407814,853532571423630111404526439528,3225129029055837434654882537492,10823657250332799607861240929969,32635700061943612276815855796862,89224500452638991290916960835703,222834955625921166357843937302470,511519861728045907114076590950597,1084817617921517057130682260549257,2134792045160639317458436795162421,3912647263113072463410289737230478,6700185024099880489208341690442705,10749809048525847146891643959375736,16197653888365412337617863690085208,22969272011448841069940279213099238,30709906508576546837959431457574826,38773938698129944209682370314214706,46295610585315901931889451536143634,52337285596181523068345912595401161,56081594368171004175750026293507530,57013013268197247822307308126042219,55033250926062360414903179667000759,50475216418367383440187180842268637,44014195223314740096345258371360925,36507946494042889937834636834270303,28816567279390186277418676723604694,21652166191897414771647304155216015,15490826156817283652915697840264489,10554533044799480887049017362189414,6849204072444512640691657153989446,4233429515520989216797619569485948,2492181884490485499764461069665528,1397191713374844765487420132869838,745837690983772969204347433116401,378998032169555307346887095039112,183271283597771481038142099704226,84303280946731347127597151422171,36870639512127420332616693228301,15323591342474897942275024465991,6047884947840757875012127035270,2265103578678707153278412217060,804356674091708105449936954456,270565207680125375035673423916,86117644649764411409841486392,25905127234168546216970386444,7354701108324841959001233080,1967752900218166902635166274,495292678872908676222789046,117059505606941994924591414,25921921133751086714425470,5365177006215990432900102,1035037717614212935032522,185530622282997796647522,30789026820294200685162,4710772279600081206624,661314051688834849824,84700554451988469708,9831444938878501488,1025907487091051076,95301555572862432,7785705250781892,550752769056672,33052816275066,1636433573922,64175431320,1869187320,35945910,342342]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert3 (x : ℤ) (r : ℕ) (hr : 2*r < 12) :
    (poly P x)^(12-2*r) ∣ coeff r g3 x (poly W x) := by
  have hu : r ≤ 5 := by omega
  interval_cases r
  · exact packed g3 q3_0 0 12 (2^205) (by decide +kernel) (by decide +kernel) x
  · exact packed g3 q3_1 1 10 (2^201) (by decide +kernel) (by decide +kernel) x
  · exact packed g3 q3_2 2 8 (2^195) (by decide +kernel) (by decide +kernel) x
  · exact packed g3 q3_3 3 6 (2^189) (by decide +kernel) (by decide +kernel) x
  · exact packed g3 q3_4 4 4 (2^182) (by decide +kernel) (by decide +kernel) x
  · exact packed g3 q3_5 5 2 (2^175) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval3 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^3 ≤ t^4) (hu : t^4 ≤ y^4) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 12 3 4 129022056800 tail3 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert3 y)


private def tail4 : List (ℕ × ℕ × ℤ) := [(0,0,-1714856519660418295),(1,0,-1790124359839054617),(2,0,-2961826609831424111),(3,0,-2097994228635838281),(4,0,337687849305579542),(5,0,536073814565526055),(6,0,-307415556226985241),(7,0,-339413442580928212),(8,0,168289719513261731),(9,0,740251998645623842),(10,0,985281883739666667),(11,0,704884741589628642),(12,0,232970359111853153),(13,0,-42604450894782070),(14,0,-88267840102272341),(15,0,-49381671077305308),(16,0,-16803623215678936),(17,0,-3902529175727777),(18,0,-633915135191856),(19,0,-70928687598153),(20,0,-5182573393403),(21,0,-219483268473),(22,0,-3954653486),(0,1,169451806304083289),(1,1,-1993235020802488078),(2,1,44313448466776741),(3,1,-1268698032088838008),(4,1,-1334533339548311252),(5,1,2191077314142466512),(6,1,3541422289648701717),(7,1,2572641227239271195),(8,1,1297136326930725407),(9,1,57787886191801437),(10,1,-383349245367712869),(11,1,134015133215448331),(12,1,645808223650107133),(13,1,625103951696433013),(14,1,343385632977811879),(15,1,125300631111124329),(16,1,31991066554006364),(17,1,5784005287336101),(18,1,729248271927364),(19,1,61157303784745),(20,1,3069658530883),(21,1,69771386503),(0,2,91190718561794712),(1,2,-123204134839977205),(2,2,-1678399413491503556),(3,2,2305843343542236484),(4,2,2866026050567336349),(5,2,974482108670788809),(6,2,725274363516015915),(7,2,476148934473554111),(8,2,425176911360814361),(9,2,778352465025299367),(10,2,275773642074604331),(11,2,-727134763019395353),(12,2,-1069920442578727397),(13,2,-733454246184676541),(14,2,-314684658469899151),(15,2,-91696379482356355),(16,2,-18587523619549941),(17,2,-2598048589212062),(18,2,-239866561380019),(19,2,-13202449248583),(20,2,-328478360980),(0,3,-25985923258188621),(1,3,-64479897432988576),(2,3,-1517963341179753118),(3,3,-4132708668645450691),(4,3,-1910749372496453258),(5,3,496676306867492479),(6,3,1117160754665839401),(7,3,954853968831942788),(8,3,-43425164652335634),(9,3,-564941417833120895),(10,3,128152419307206119),(11,3,852844645966122376),(12,3,828901124686422130),(13,3,439192176358988885),(14,3,149683117152211867),(15,3,34454059287774756),(16,3,5367980179505671),(17,3,545745933953451),(18,3,32824794188403),(19,3,888811253379),(0,4,38093543758748282),(1,4,275850969391542832),(2,4,890748290089225428),(3,4,307787559463878550),(4,4,-1741188671418929971),(5,4,-1974908319856676540),(6,4,-1011857330582716296),(7,4,135859487277258822),(8,4,899465719323140389),(9,4,610951473982874276),(10,4,-180569419577322636),(11,4,-529520394962827926),(12,4,-386049485996242229),(13,4,-160076399724780084),(14,4,-42670959761336732),(15,4,-7488622498350126),(16,4,-841907765954815),(17,4,-55259514590476),(18,4,-1617718456620),(0,5,-19362817899341546),(1,5,-74501976052557333),(2,5,11328285977281609),(3,5,554467333175222621),(4,5,768402967896364269),(5,5,113865291251600455),(6,5,-518237126662443377),(7,5,-820644719109624941),(8,5,-664317588506999945),(9,5,-159978817998590521),(10,5,208605107681249643),(11,5,239590542656255791),(12,5,124030483448386627),(13,5,38822404053803545),(14,5,7760728432612197),(15,5,974066130296553),(16,5,70276150007931),(17,5,2231598938422),(0,6,3708726377799079),(1,6,-3887166517189270),(2,6,-69423471181550738),(3,6,-128011508385508391),(4,6,39380958286031607),(5,6,282639989625940184),(6,6,357284656326854368),(7,6,289548476131616135),(8,6,108086446977302017),(9,6,-65677281616089850),(10,6,-114116592786595602),(11,6,-72379082378801429),(12,6,-26609786776002115),(13,6,-6109007253427120),(14,6,-866291315217916),(15,6,-69678165553115),(16,6,-2438580000612),(0,7,-120787517549391),(1,7,4203166470631884),(2,7,10665640013568316),(3,7,-10725618859438238),(4,7,-65249949871467697),(5,7,-88312351279635826),(6,7,-67841794494668950),(7,7,-26742405024049456),(8,7,20030534338245711),(9,7,40932783304016044),(10,7,30826505044470268),(11,7,13314916903092210),(12,7,3544489766998537),(13,7,575231208099506),(14,7,52305178080022),(15,7,2046498237252),(0,8,-60469505377435),(1,8,-523978496679015),(2,8,1094894830760745),(3,8,7866612502494053),(4,8,13408263818114424),(5,8,10087067805519691),(6,8,2777862072203225),(7,8,-5291085227818726),(8,8,-10564642947379514),(9,8,-9277522091765221),(10,8,-4731757713655252),(11,8,-1478487444875623),(12,8,-278734381310315),(13,8,-29099353156615),(14,8,-1291934089670),(0,9,7267362615387),(1,9,-38594868334232),(2,9,-540037980479655),(3,9,-1261427384502544),(4,9,-1074306097522840),(5,9,-8478388361688),(6,9,1057694035310689),(7,9,1916823701943185),(8,9,1949677439029306),(9,9,1180411356550055),(10,9,437108048701618),(11,9,97047678319095),(12,9,11826278979123),(13,9,606140049165),(0,10,696627494164),(1,10,18500604196109),(2,10,74734063209344),(3,10,82894488845742),(4,10,-20397547629613),(5,10,-148127547005375),(6,10,-246420425651449),(7,10,-284078256508011),(8,10,-206115119006615),(9,10,-90678435583666),(10,10,-23836141810859),(11,10,-3431701738591),(12,10,-206799973968),(0,11,-270779845945),(1,11,-2419725538258),(2,11,-4683542083892),(3,11,1561376564209),(4,11,13407339421532),(5,11,22978519180127),(6,11,28624331854307),(7,11,24971641317000),(8,11,13158258930019),(9,11,4045850667285),(10,11,685239138535),(11,11,48921400913),(0,12,34005802383),(1,12,157669403423),(2,12,-1085014301),(3,12,-766146333883),(4,12,-1518738991896),(5,12,-2020754232994),(6,12,-2057588144122),(7,12,-1324637678147),(8,12,-472709011026),(9,12,-89503205127),(10,12,-7380239958),(0,13,-2364019455),(1,13,-3207147755),(2,13,24140170558),(3,13,69646190131),(4,13,99588730822),(5,13,114679804967),(6,13,90332001613),(7,13,38622920042),(8,13,7660024274),(9,13,605734913),(0,14,87808245),(1,14,-312457663),(2,14,-2014544742),(3,14,-3486203637),(4,14,-4260765992),(5,14,-4124736112),(6,14,-2195671737),(7,14,-475076994),(8,14,-20861428),(0,15,-485492),(1,15,30031582),(2,15,84426314),(3,15,107502269),(4,15,121409358),(5,15,86686579),(6,15,22750203),(7,15,267779),(0,16,-115542),(1,16,-1202782),(2,16,-1950440),(3,16,-2175618),(4,16,-2241965),(5,16,-838736),(0,17,5662),(1,17,24599),(2,17,23653),(3,17,32759),(4,17,21613),(0,18,-119),(1,18,-210),(2,18,-184),(3,18,-327),(0,19,1),(2,19,2)]
private def g4 : List (ℕ × ℕ × ℤ) := (11,12,15313088) :: tail4
private def q4_0 : List ℤ := [73037328623,452973836392,1440941497464,3092451347951,4988607732717,6402976501957,6767753711446,6024630934735,4586847304487,3018911130046,1730474867197,868164579964,382313659485,147945914714,50281081117,14973879032,3891252924,876832576,169775543,27889757,3818274,424601,36897,2353,98,2]
private def q4_1 : List ℤ := [5772915422687,57154097503811,288976962345785,986477163742693,2538684074333519,5218976775004664,8876592022436845,12783775358764487,15844903093007205,17104272324142346,16225037483842040,13617316669340804,10164413350869820,6774282698959230,4042756918130273,2164538253328122,1040873894058803,449672331909721,174432566100505,60672672843941,18879643663011,5238146274154,1289910603359,280222715063,53277721915,8772676850,1233686286,145387962,13980394,1054424,58539,2128,38]
private def q4_2 : List ℤ := [203311026583791,2816519361168821,19726545736972732,92842604020648342,329154282145547628,934254962652001627,2203704803738913370,4428454413485609514,7715255579147417952,11803141602954650235,16009208645228977388,19394359288561647208,21106504320019349434,20728200018445875151,18435956717141597249,14891893702180983460,10948617754356810332,7338399591851513598,4489235654750311528,2508266535189925958,1280323672485799326,596953122130642340,254082654132859111,98619730726411622,34852065308322575,11190460444269753,3255537646833565,855120276483138,201903591522433,42616104145041,7985605811208,1316881982974,188986189266,23260529817,2407826367,204001362,13591935,668097,21546,342]
private def q4_3 : List ℤ := [4418211793409400,78684988740791748,706511140963565448,4254274614587336899,19281241487966278044,69994910903465905434,211526857497049582201,546151571706646601514,1227271870891521375788,2433281947317600581447,4301240829361233450945,6833817783630782153545,9821548028977064644313,12834012023136764523392,15310748465068592357136,16731093379762200137930,16792354198586715381885,15512994407966354524204,13213638928624122600444,10391392423778826378324,7552439430988948633179,5076577705219419823494,3157282908523349089638,1817144117506422398743,967748327885892876498,476743825255487884871,217117590888664626888,91329035704093450564,35441546436321866071,12669180497753541034,4163869888845419410,1255321169940719959,346181397074320584,87030755692112946,19864910884654646,4096353394068762,758563410127950,125216820795674,18256795294133,2324039244450,254460279801,23491723632,1779015813,106153950,4681239,135660,1938]
private def q4_4 : List ℤ := [67869447499759535,1470016737974559362,16059433249617804249,117689497081385758893,649443792591727373009,2872840953519556557447,10592203004038215649306,33424174045017899789975,92000160409130541983051,224046464231932257238344,488040704910875319397488,959129271633169439551112,1712338344954819318889733,2792639582284615338286284,4179593239156603640234247,5762066444719027504275676,7340005940080300873851465,8661743771073677311066592,9489179798087464300234605,9667782306536065961442004,9173192625032743275793342,8115379243001753450064344,6700141009027107275238913,5165854797627827110417141,3721281917216410020242811,2505319053920815725459041,1576539523488823428586653,927246429895518139219022,509609974055553035375508,261615392705628242773919,125379217470580977108317,56053058888182509830992,23354689650444500907272,9058306029426594653405,3265976866878092958171,1092832178967242005845,338703535129393406798,97009623454445171330,25607585847727227435,6210220013673528776,1378515441112334700,278848446878484252,51132524730470540,8446184615333080,1247189224410584,163085342889700,18662419453608,1840738909800,153375504840,10500928356,567357252,22686228,596904,7752]
private def q4_5 : List ℤ := [792705183435951562,20096605541141394720,257391478946374117716,2214453593157231933381,14364668927794269310793,74792260054170053565009,325034326701997060048194,1210808055958182764733574,3941255137109261709588235,11372986077347046287679320,29420579974069188563942577,68836006282197637998247222,146715919462180176124349858,286538001425811322345805717,515274594176423251193396506,856656685125816221004114995,1321189454931579931945219749,1895662776427076197624920263,2536586665415655229660915058,3171929326013388222927734572,3713097893713432223656117391,4074954057024033950826718085,4197710329282279417098831935,4062971070675198874250138493,3698049369660252856910926692,3167246267261878448325679049,2553796864974855858893864112,1939275345063738485308193724,1387191579582671265897311230,934797351905737703600585844,593430420037708082607224083,354836953579182810483298474,199792159465563959843590090,105888881702810744287310183,52798655235622432638153491,24752461670632847299818992,10901854150273993711743995,4506805365157722841941580,1746846924142524305610558,634035944972464222945344,215187458466059296143360,68177382441927688867637,20125768180861039530638,5523293605605972286209,1405654123854606877881,330770066116083692665,71725591187148101924,14276275693402065392,2596262925684143184,429055687461664312,64016639864753016,8556274245937068,1014656531489300,105484035093192,9467247675564,718850256264,44910208728,2216901456,81082044,1953504,23256]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert4 (x : ℤ) (r : ℕ) (hr : 2*r < 12) :
    (poly P x)^(12-2*r) ∣ coeff r g4 x (poly W x) := by
  have hu : r ≤ 5 := by omega
  interval_cases r
  · exact packed g4 q4_0 0 12 (2^178) (by decide +kernel) (by decide +kernel) x
  · exact packed g4 q4_1 1 10 (2^173) (by decide +kernel) (by decide +kernel) x
  · exact packed g4 q4_2 2 8 (2^167) (by decide +kernel) (by decide +kernel) x
  · exact packed g4 q4_3 3 6 (2^160) (by decide +kernel) (by decide +kernel) x
  · exact packed g4 q4_4 4 4 (2^153) (by decide +kernel) (by decide +kernel) x
  · exact packed g4 q4_5 5 2 (2^146) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval4 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^4 ≤ t^4) (hu : t^4 ≤ y^5) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 12 4 5 15313088 tail4 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert4 y)


private def tail5 : List (ℕ × ℕ × ℤ) := [(0,0,57178357427331),(1,0,173160434864739),(2,0,247865816542022),(3,0,316860678585521),(4,0,401682063879992),(5,0,401660313285819),(6,0,325402730115281),(7,0,255106787074888),(8,0,213950708246086),(9,0,181745140157098),(10,0,140631715090895),(11,0,91138379287858),(12,0,47218280147591),(13,0,19187817299644),(14,0,6072935378251),(15,0,1486667235487),(16,0,277148572876),(17,0,38093805008),(18,0,3631824630),(19,0,213297637),(20,0,5764801),(0,1,3798444673303),(1,1,30682179071131),(2,1,9496535396131),(3,1,-134912438724392),(4,1,-198853818563281),(5,1,-44071505873731),(6,1,128873400376021),(7,1,180513830546707),(8,1,143748062745077),(9,1,79015873269809),(10,1,29062304578937),(11,1,8279309194583),(12,1,4297094195002),(13,1,3385183384016),(14,1,1943867837996),(15,1,759414530133),(16,1,210248057271),(17,1,42077282499),(18,1,6001157841),(19,1,576480100),(20,1,32941720),(21,1,823543),(0,2,36352587219557),(1,2,167322236418407),(2,2,391196300161863),(3,2,528199580325746),(4,2,414379729858612),(5,2,174226012211181),(6,2,18721248895510),(7,2,-44749325410510),(8,2,-57906336497611),(9,2,-37832284810635),(10,2,-14494427624698),(11,2,-4720132586785),(12,2,-2605205808716),(13,2,-1509588084263),(14,2,-575119606964),(15,2,-134932579292),(16,2,-17758881252),(17,2,-387065210),(18,2,357417662),(19,2,79883671),(20,2,8235430),(21,2,352947),(0,3,-18593731497390),(1,3,-42712517450792),(2,3,-24361069009830),(3,3,80481556629656),(4,3,208569145451765),(5,3,267402444655773),(6,3,250343983431101),(7,3,204153036940118),(8,3,137996244076929),(9,3,69261887625819),(10,3,25576842481526),(11,3,7998866449707),(12,3,2523180102373),(13,3,717001242090),(14,3,135386351485),(15,3,10454878385),(16,3,-1058017457),(17,3,-261651376),(18,3,-11764900),(19,3,352947),(0,4,3933859848793),(1,4,-726428338811),(2,4,-18087455143968),(3,4,-43397248983970),(4,4,-57255184930258),(5,4,-60208523777192),(6,4,-56680524860288),(7,4,-42810636834441),(8,4,-18321115705186),(9,4,223387685836),(10,4,4905374584404),(11,4,2985069605777),(12,4,1108614174185),(13,4,349218114945),(14,4,100535305864),(15,4,22598372867),(16,4,3340761004),(17,4,278239885),(18,4,9748060),(0,5,-402588172007),(1,5,2049117456939),(2,5,5518514701049),(3,5,10301016669853),(4,5,13821760172927),(5,5,15300042917131),(6,5,11130556121734),(7,5,2447925448927),(8,5,-4568569615449),(9,5,-5514389927109),(10,5,-3034545716237),(11,5,-1021683681032),(12,5,-258274143806),(13,5,-64582662235),(14,5,-15972145889),(15,5,-2899476412),(16,5,-302845333),(17,5,-13311144),(0,6,-8411668202),(1,6,-538155350005),(2,6,-1034469892001),(3,6,-1802392209569),(4,6,-1763744630718),(5,6,-623425109874),(6,6,1456787566010),(7,6,2823010225959),(8,6,2539135844630),(9,6,1296861633158),(10,6,352073002386),(11,6,29673498008),(12,6,-6931122765),(13,6,-858871314),(14,6,389082050),(15,6,97847953),(16,6,6742008),(0,7,10029224303),(1,7,79568254031),(2,7,104752787216),(3,7,106917663272),(4,7,-109907931098),(5,7,-398062483889),(6,7,-578477359845),(7,7,-467046546477),(8,7,-199840248090),(9,7,-3897732979),(10,7,44125770080),(11,7,23810359251),(12,7,5921648726),(13,7,730223333),(14,7,35397943),(0,8,-1707523972),(1,8,-6686093512),(2,8,-1256961916),(3,8,12143511289),(4,8,43823529799),(5,8,56610350622),(6,8,42814960937),(7,8,8672731333),(8,8,-14744166444),(9,8,-17016391896),(10,8,-8802235785),(11,8,-2488005723),(12,8,-365418823),(13,8,-21927304),(0,9,162545299),(1,9,225874075),(2,9,-834810893),(3,9,-2234421021),(4,9,-3594138534),(5,9,-1990609075),(6,9,715188957),(7,9,2911718768),(8,9,2848171501),(9,9,1583951362),(10,9,521820747),(11,9,92660960),(12,9,6583885),(0,10,-9690436),(1,10,11814292),(2,10,88063878),(3,10,123738622),(4,10,70783538),(5,10,-135883664),(6,10,-270651745),(7,10,-281568161),(8,10,-168468615),(9,10,-63478422),(10,10,-13790609),(11,10,-1292963),(0,11,359317),(1,11,-1686972),(2,11,-3628303),(3,11,-784147),(4,11,6978580),(5,11,15862133),(6,11,16142105),(7,11,10861235),(8,11,4197081),(9,11,974267),(0,12,-7595),(1,12,80703),(2,12,19817),(3,12,-206150),(4,12,-491624),(5,12,-566419),(6,12,-363643),(7,12,-138992),(8,12,-20489),(0,13,70),(1,13,-1855),(2,13,3475),(3,13,8447),(4,13,11342),(5,13,6846),(6,13,2047),(1,14,17),(2,14,-110),(3,14,-103),(4,14,-80),(2,15,1)]
private def g5 : List (ℕ × ℕ × ℤ) := (10,11,109270) :: tail5
private def q5_0 : List ℤ := [431697,993653,1216283,992329,578802,248359,79207,18692,3196,378,28,1]
private def q5_1 : List ℤ := [41856535,229942104,665784203,1321040693,1969866780,2301402432,2153727954,1635687844,1015599967,516991897,215530628,73242946,20115463,4404204,752598,97055,8925,525,15]
private def q5_2 : List ℤ := [1563575447,14367457433,67376263808,213765514676,511888756484,978395472117,1542190004747,2046037754215,2314875368687,2252106941707,1893537150365,1379492725044,871484305503,477034258120,225743336749,92012147265,32131951024,9544966013,2388965131,497384303,84650475,11488477,1198120,90405,4410,105]
private def q5_3 : List ℤ := [31920137718,419195980245,2778670205045,12362361903577,41382461123129,110741839316871,245803664213863,463622964482055,755607757079784,1076780457809924,1353154778460548,1508664287320673,1498642724136705,1330054851292755,1056327455662465,751177681989602,478165847533444,272166063436456,138261459948983,62521956654955,25079500302934,8884763826484,2764551612652,750385019281,176159826050,35381581417,5994929798,840945196,95143048,8353800,535080,22295,455]
private def q5_4 : List ℤ := [420473189794,7179054805391,61845152159266,357117692916138,1550265086044304,5381679032469390,15522180193910621,38165547987672406,81467795918064451,153006295075073006,255396957517192729,381807904170838964,514236532438299594,626811901517211760,693837822714913030,699236162561997326,642694127159078316,539367116492826412,413521420174836484,289634714657202264,185240291753816327,108079204890465312,57445928058907192,27763262698983532,12171496093954372,4826287655942781,1724838884752753,553242328996266,158458413619317,40281173740244,9021160767176,1763767156034,297633200956,42718752219,5114712603,497323827,37757720,2102100,76440,1365]
private def q5_5 : List ℤ := [3811974190654,80398521024297,854955025936935,6092280281554285,32640831980135470,139934642480680824,499017201278839859,1519683696088569326,4027440158967867957,9420018095700492035,19656513207650562425,36902886776251717620,62751477430184505683,97169117816974964586,137609238878810990039,178849537465601773085,213919703582393264260,235983829237960571964,240496047637631011275,226704965060314575933,197834875886133886645,159896390754448034708,119709659924308728022,83003973308984300916,53277148918279277971,31631513820948969634,17352869498634197647,8784117498132876165,4096049607393477419,1755856322128385568,690277266761764122,248165508689790615,81321816816461837,24195914312278555,6506950212519603,1573222064609349,339792193413607,65060068325604,10939950805355,1596719497373,199273333116,20849213385,1779606829,119091973,5864859,189189,3003]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem cert5 (x : ℤ) (r : ℕ) (hr : 2*r < 11) :
    (poly P x)^(11-2*r) ∣ coeff r g5 x (poly W x) := by
  have hu : r ≤ 5 := by omega
  interval_cases r
  · exact packed g5 q5_0 0 11 (2^140) (by decide +kernel) (by decide +kernel) x
  · exact packed g5 q5_1 1 9 (2^135) (by decide +kernel) (by decide +kernel) x
  · exact packed g5 q5_2 2 7 (2^129) (by decide +kernel) (by decide +kernel) x
  · exact packed g5 q5_3 3 5 (2^122) (by decide +kernel) (by decide +kernel) x
  · exact packed g5 q5_4 4 3 (2^114) (by decide +kernel) (by decide +kernel) x
  · exact packed g5 q5_5 5 1 (2^106) (by decide +kernel) (by decide +kernel) x


set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private theorem interval5 {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t)
    (hl : y^5 ≤ t^4) (hu : t^4 ≤ y^7) (hh : h=7+y*t)
    (hp : h ∣ poly P y) (hw : h^2 ∣ poly W y-t) : False := by
  have hc : SevenWeight.check 11 5 7 109270 tail5 = true := by decide +kernel
  exact contradiction_of_check hc hy ht hl hu hh hp hw (cert5 y)

theorem large {y t h : ℤ} (hy : 10^16 ≤ y) (ht : 0 < t) (hu : t^4 ≤ y^7)
    (hh : h = 7+y*t) (hp : h ∣ (7+21*y+35*y^2+35*y^3+21*y^4+7*y^5+y^6))
    (hw : h^2 ∣ (21+35*y+35*y^2+21*y^3+7*y^4+y^5)-t) : False := by
  have hP : h ∣ poly P y := by
    rw [show poly P y = 7+21*y+35*y^2+35*y^3+21*y^4+7*y^5+y^6 by simp [P,poly]; ring]
    exact hp
  have hW : h^2 ∣ poly W y-t := by
    rw [show poly W y = 21+35*y+35*y^2+21*y^3+7*y^4+y^5 by simp [W,poly]; ring]
    exact hw
  have h0 : y^0 ≤ t^4 := by
    have hpos : 0 < t^4 := by positivity
    rw [pow_zero]
    omega
  rcases le_total (t^4) (y^1) with u0 | h1
  · exact interval0 hy ht h0 u0 hh hP hW
  rcases le_total (t^4) (y^2) with u1 | h2
  · exact interval1 hy ht h1 u1 hh hP hW
  rcases le_total (t^4) (y^3) with u2 | h3
  · exact interval2 hy ht h2 u2 hh hP hW
  rcases le_total (t^4) (y^4) with u3 | h4
  · exact interval3 hy ht h3 u3 hh hP hW
  rcases le_total (t^4) (y^5) with u4 | h5
  · exact interval4 hy ht h4 u4 hh hP hW
  exact interval5 hy ht h5 hu hh hP hW

end PackedPoly

namespace SevenParam

/-- If t = 0 then W(y) = 49k. Reducing first modulo 7 forces 7 ∣ y,
and then W(y) is congruent to 21 modulo 49. -/
private theorem no_zero {y k : ℤ}
    (he : 21 + 35*y + 35*y^2 + 21*y^3 + 7*y^4 + y^5 = 49*k) : False := by
  have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have hd : (7 : ℤ) ∣ y^5 := by
    refine ⟨7*k - (3 + 5*y + 5*y^2 + 3*y^3 + y^4), ?_⟩
    linarith only [he]
  obtain ⟨u,rfl⟩ := hp.dvd_of_dvd_pow hd
  have hbad : (49 : ℤ) ∣ 21 := by
    refine ⟨k - (5*u + 35*u^2 + 147*u^3 + 343*u^4 + 343*u^5), ?_⟩
    linarith only [he]
  exact (by decide : ¬ (49 : ℤ) ∣ 21) hbad

/-- The coarse bound (y+1)^7 ≤ (2y)^7 suffices here. After cancellation
it gives t² ≤ 128 y³, and 128² ≤ y absorbs the remaining constant. -/
private theorem size {y h k t : ℤ} (hy : 10^16 ≤ y) (hk : 0 < k)
    (ht : 0 < t) (hrel : h = 7+y*t)
    (he : (y+1)^7 = 1+y*(h+y*h^2*k)) : t^4 ≤ y^7 := by
  have hy0 : 0 < y := by omega
  have hh : 0 < h := by rw [hrel]; positivity
  have hsq : (y*t)^2 ≤ h^2 := pow_le_pow_left₀ (by positivity) (by omega) _
  have hk1 : 1 ≤ k := by omega
  have hbound : y^4 * t^2 ≤ y^4 * (128*y^3) := by
    calc
      y^4 * t^2 = y^2 * (y*t)^2 := by ring
      _ ≤ y^2 * h^2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg y)
      _ ≤ y^2 * h^2 * k := le_mul_of_one_le_right (by positivity) hk1
      _ ≤ 1+y*(h+y*h^2*k) := by
        have hnn : 0 ≤ y*h := by positivity
        linarith only [hnn]
      _ = (y+1)^7 := he.symm
      _ ≤ (2*y)^7 := pow_le_pow_left₀ (by positivity) (by omega) _
      _ = y^4 * (128*y^3) := by ring
  have ht2 : t^2 ≤ 128*y^3 := le_of_mul_le_mul_left hbound (by positivity)
  calc
    t^4 = (t^2)^2 := by ring
    _ ≤ (128*y^3)^2 := pow_le_pow_left₀ (sq_nonneg t) ht2 _
    _ = 16384 * y^6 := by ring
    _ ≤ y * y^6 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ = y^7 := by ring

theorem params {y h k : ℤ} (hy : 10^16 ≤ y) (hh : 0 < h) (hk : 0 < k)
    (he : (y+1)^7 = 1+y*(h+y*h^2*k)) :
    ∃ t : ℤ, 0 < t ∧ t^4 ≤ y^7 ∧ h = 7+y*t ∧
      h ∣ (7+21*y+35*y^2+35*y^3+21*y^4+7*y^5+y^6) ∧
      h^2 ∣ (21+35*y+35*y^2+21*y^3+7*y^4+y^5)-t := by
  let W := 21+35*y+35*y^2+21*y^3+7*y^4+y^5
  have hy0 : 0 < y := by omega
  have hpoly : 7 + y*W = h + y*h^2*k := by
    apply mul_left_cancel₀ hy0.ne'
    calc
      y * (7+y*W) = (y+1)^7 - 1 := by dsimp [W]; ring
      _ = y * (h+y*h^2*k) := by rw [he]; ring
  let t := W - h^2*k
  have hrel : h = 7+y*t := by
    dsimp only [t]
    linarith only [hpoly]
  have ht : 0 < t := by
    by_contra! hle
    rcases hle.eq_or_lt with hzero | hneg
    · have hh7 : h = 7 := by simpa only [hzero, mul_zero, add_zero] using hrel
      have hw : W = 49*k := by
        dsimp only [t] at hzero
        rw [hh7] at hzero
        linarith only [hzero]
      exact no_zero hw
    · have hbad := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hy0.le
      linarith only [hh, hy, hbad, hrel]
  refine ⟨t, ht, size hy hk ht hrel he, hrel, ?_, ?_⟩
  · refine ⟨1+y*h*k, ?_⟩
    calc
      _ = 7+y*W := by dsimp [W]; ring
      _ = h+y*h^2*k := hpoly
      _ = h*(1+y*h*k) := by ring
  · exact ⟨k, by change W - (W - h^2*k) = _; ring⟩

end SevenParam

namespace SevenSmall

open SevenCore

/-- Reduce a single integer evaluation to a closed interval for t.
The final numerical inequality rules out every t above the last endpoint. -/
private lemma parameter {N B h k : ℤ}
    (hh : 0 < h) (hk : 0 < k) (he : N = 1 + B * (h + B * h ^ 2 * k))
    (P W S U : ℤ)
    (check : 0 < B ∧ 1 ≤ U ∧ N = 1 + B * P ∧ P = B * W + S ∧ 0 < S ∧ S < B ∧
      W % (S ^ 2) ≠ 0 ∧ P ≤ B * (S + B * (U + 1)) ^ 2)
    (bad : ∀ t : ℤ, 1 ≤ t → t ≤ U → B * t ≤ h → h ∣ P →
      h ^ 2 ∣ W - t → False) : False := by
  obtain ⟨hb, hu0, hn, hw, hs, hsb, hz, hu⟩ := check
  have hp : P = h + B * h ^ 2 * k :=
    mul_left_cancel₀ hb.ne' (add_left_cancel (hn.symm.trans he))
  let t := W - h ^ 2 * k
  have ht : h = S + B * t := by
    unfold t
    rw [mul_sub, ← add_sub_assoc, add_comm S, ← hw, hp, ← mul_assoc, add_sub_cancel_right]
  have ht₀ : 1 ≤ t := by
    by_contra! hn₀
    have htn : t ≤ 0 := by omega
    by_cases ht0 : t = 0
    · have hs' : h = S := by simpa only [ht0, mul_zero, add_zero] using ht
      apply hz
      apply Int.emod_eq_zero_of_dvd
      exact ⟨k, by rw [← hs']; exact sub_eq_zero.mp ht0⟩
    have hneg := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hb.le
    rw [mul_neg_one] at hneg
    omega
  have htU : t ≤ U := by
    by_contra! hlarge
    have hsU : S + B * (U + 1) ≤ h := by
      rw [ht]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (by omega) hb.le) _
    have hpos : 0 ≤ S + B * (U + 1) := by
      positivity
    have hu' : P ≤ B * h ^ 2 * k := by
      calc
        P ≤ B * (S + B * (U + 1)) ^ 2 := hu
        _ ≤ B * h ^ 2 := by gcongr
        _ ≤ B * h ^ 2 * k := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  have hd : h ∣ P := ⟨1 + B * h * k, by rw [hp]; ring⟩
  apply bad t ht₀ htU (by omega) hd
  exact ⟨k, by unfold t; ring⟩

private def weight (L U : ℤ) (e : ℕ) : List (ℕ × ℕ × ℤ) → ℤ
  | [] => 0
  | (_,j,c)::ts => |c| * L ^ (min j e) * U ^ (j-e) + weight L U e ts

private lemma monomial {L U t : ℤ} (hp : 0 < L) (hl : L ≤ t) (hu : t ≤ U)
    (e j : ℕ) (c : ℤ) :
    |c * t ^ j| * L ^ e ≤ |c| * L ^ (min j e) * U ^ (j-e) * t ^ e := by
  have ht : 0 < t := hp.trans_le hl
  rw [abs_mul, abs_pow, abs_of_pos ht]
  rcases le_total j e with h | h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    have ht' : t ^ e = t ^ j * t ^ (e-j) := by rw [← pow_add, Nat.add_sub_of_le h]
    have hl' : L ^ e = L ^ j * L ^ (e-j) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [ht', hl']
    calc
      _ = |c| * L ^ j * (t ^ j * L ^ (e-j)) := by ring
      _ ≤ _ := by gcongr
  · rw [min_eq_right h]
    have ht' : t ^ j = t ^ e * t ^ (j-e) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [ht']
    calc
      _ = |c| * L ^ e * t ^ (j-e) * t ^ e := by ring
      _ ≤ _ := by gcongr

private lemma tail_bound {L U t : ℤ} (hp : 0 < L) (hl : L ≤ t) (hu : t ≤ U)
    (e : ℕ) (ts : List (ℕ × ℕ × ℤ)) :
    |val ts 1 t| * L ^ e ≤ weight L U e ts * t ^ e := by
  induction ts with
  | nil => simp [val, weight]
  | cons a ts ih =>
    obtain ⟨i,j,c⟩ := a
    rw [val, one_pow, mul_one, weight, add_mul]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity : 0 ≤ L ^ e)).trans ?_
    rw [add_mul]
    exact add_le_add (monomial hp hl hu e j c) ih

/-- The first term has degree e. All other terms are controlled by the
endpoint-weighted sum, and the Hasse conditions are checked modulo powers of P. -/
private lemma interval {B h P W t : ℤ}
    (hbt : B * t ≤ h) (hd : h ∣ P) (hw : h ^ 2 ∣ W - t)
    (L U : ℤ) (e : ℕ) (c : ℤ) (ts : List (ℕ × ℕ × ℤ))
    (hl : L ≤ t) (hu : t ≤ U)
    (check : 0 < B ∧ 0 < L ∧
      weight L U e ts < c * L ^ e ∧ c * L ^ e + weight L U e ts < (B * L) ^ e ∧
      ∀ r : Fin ((e+1)/2),
        coeff r.val ((0,e,c)::ts) 1 W % (P ^ (e-2*r.val)) = 0) : False := by
  obtain ⟨hb, hL, hmin, hmax, hf⟩ := check
  have ht₀ : 0 < t := hL.trans_le hl
  have hdv : h ^ e ∣ val ((0,e,c)::ts) 1 t := by
    apply hasse _ hd hw
    intro r hr
    exact Int.dvd_of_emod_eq_zero (hf ⟨r,by omega⟩)
  rw [val, one_pow, mul_one] at hdv
  have hR : |val ts 1 t * L ^ e| ≤ weight L U e ts * t ^ e := by
    rw [abs_mul, abs_pow, abs_of_pos hL]
    exact tail_bound hL hl hu e ts
  obtain ⟨hm, hp⟩ := abs_le.mp hR
  have hlow := mul_lt_mul_of_pos_right hmin (show 0 < t ^ e by positivity)
  have hhigh := mul_lt_mul_of_pos_right hmax (show 0 < t ^ e by positivity)
  have pos : 0 < c * t ^ e + val ts 1 t := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L ^ e by positivity)
    linarith only [hm, hlow]
  have upper : c * t ^ e + val ts 1 t < (B * t) ^ e := by
    rw [mul_pow] at hhigh ⊢
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ L ^ e by positivity)
    linarith only [hp, hhigh]
  exact (Int.le_of_dvd pos hdv).not_gt
    (upper.trans_le (pow_le_pow_left₀ (by positivity) hbt e))



private lemma small_1 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 1) ^ 7 = 1 + ((10 : ℤ) ^ 1 - 1) *
      (h + ((10 : ℤ) ^ 1 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1111111
    123456
    7 38 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 1
  · exact interval hbt hd hw 1 1 4
      191
      [(0,0,5),
       (0,2,4),
       (0,3,1),
       (0,5,-2),
       (0,6,-2),
       (0,7,3),
       (0,8,-3),
       (0,9,2),
       (0,10,-1),
       (0,12,1),
       (0,13,-1),
       (0,15,3),
       (0,16,3),
       (0,17,-1),
       (0,18,-1),
       (0,19,-5),
       (0,20,-4),
       (0,21,3),
       (0,23,-2),
       (0,24,-5),
       (0,25,-2),
       (0,26,5),
       (0,28,-3),
       (0,29,1),
       (0,31,-1),
       (0,33,3)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 3
  · exact interval hbt hd hw 2 3 11
      16230678194
      [(0,0,822139402294),
       (0,1,-9868278753),
       (0,2,-128572064261),
       (0,3,-66052630166),
       (0,4,-39850755907),
       (0,5,-8694987803),
       (0,6,18833192663),
       (0,7,4064854187),
       (0,8,9230470980),
       (0,9,629376115),
       (0,10,-72809562),
       (0,12,94792547),
       (0,13,11805889),
       (0,14,750448),
       (0,15,739508),
       (0,16,-334128),
       (0,17,-715334),
       (0,18,-350575),
       (0,19,-19323),
       (0,20,27596),
       (0,21,5269),
       (0,22,-1745),
       (0,23,-1223),
       (0,24,-59),
       (0,25,137),
       (0,26,34),
       (0,27,-13),
       (0,28,-5),
       (0,29,-1)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 5
  · exact interval hbt hd hw 4 5 14
      13574922510341
      [(0,0,95495612426546814423),
       (0,1,-8192323942086930016),
       (0,2,3571811148584987159),
       (0,3,-400904970141127616),
       (0,4,-436379085730374886),
       (0,5,-60809235360128646),
       (0,6,16676170251622706),
       (0,7,3760386794191423),
       (0,8,345610924254267),
       (0,9,-152445421658651),
       (0,10,43320389899430),
       (0,11,13058436353873),
       (0,12,350121275488),
       (0,13,-347370358904),
       (0,15,8615942847),
       (0,16,17693877650),
       (0,17,-929671032),
       (0,18,115605799),
       (0,19,-40987038),
       (0,20,-9097681),
       (0,21,2723217),
       (0,22,1044519),
       (0,23,18928),
       (0,24,-4681),
       (0,25,-11066),
       (0,26,1114),
       (0,27,-109),
       (0,28,-8),
       (0,29,1),
       (0,30,-2)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9
  · exact interval hbt hd hw 6 9 16
      998602597129132
      [(0,0,-69919131009565134732844836),
       (0,1,12161523233487800843055329),
       (0,2,2874116338919584923785018),
       (0,3,56718150246206290265919),
       (0,4,35201081828802596170516),
       (0,5,7687143298597180333483),
       (0,6,-701204128993789129387),
       (0,7,-440405155544362197323),
       (0,8,13687299152190481092),
       (0,9,5649153346992706899),
       (0,10,321801820013518723),
       (0,11,-272666763137174191),
       (0,12,-28811417998261852),
       (0,13,1141861366978847),
       (0,14,-764959170686310),
       (0,15,-111819348309742),
       (0,17,-247377890530),
       (0,18,-190788557163),
       (0,19,-6232130149),
       (0,20,2530573938),
       (0,21,-112627338),
       (0,22,-50749908),
       (0,23,5382944),
       (0,24,326071),
       (0,25,65236),
       (0,26,2318),
       (0,27,324),
       (0,28,-12),
       (0,29,5)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 15
  · exact interval hbt hd hw 10 15 12
      160049264200
      [(0,0,-1147529719609963869951),
       (0,1,435992993513119815232),
       (0,2,-17745569879929765946),
       (0,3,-110393879416797376),
       (0,4,-348530472868697620),
       (0,5,-69552022988476265),
       (0,6,-1475385018335974),
       (0,7,-837273280988353),
       (0,8,50842530065996),
       (0,9,-1169116283427),
       (0,10,134588863287),
       (0,11,-154237937696),
       (0,13,33924798),
       (0,14,5903779),
       (0,15,3935338),
       (0,16,-171480),
       (0,17,19488),
       (0,18,-57),
       (0,19,16)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 16 38 10
    1609251672
    [(0,0,-117849309571519814338),
     (0,1,1512258051792976064),
     (0,2,947374314794317476),
     (0,3,-17934451371669932),
     (0,4,631750177287957),
     (0,5,-19850012762234),
     (0,6,-3811600217923),
     (0,7,-779064628617),
     (0,8,282853466),
     (0,9,-14386612),
     (0,11,-2992726),
     (0,12,124302),
     (0,13,1549),
     (0,14,56)]
    (by omega) hhi (by decide +kernel)

private lemma small_2 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 2) ^ 7 = 1 + ((10 : ℤ) ^ 2 - 1) *
      (h + ((10 : ℤ) ^ 2 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1010101010101
    10203040506
    7 1020 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 3
  · exact interval hbt hd hw 1 3 4
      48293533
      [(0,0,275471),
       (0,1,618500),
       (0,2,648336),
       (0,3,377651),
       (0,5,-331810),
       (0,6,-57941),
       (0,7,-449),
       (0,8,435),
       (0,9,-947),
       (0,10,-469),
       (0,11,18),
       (0,12,96),
       (0,13,-18),
       (0,14,-4),
       (0,15,1)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 9
  · exact interval hbt hd hw 4 9 6
      646245434687
      [(0,0,96408412937564),
       (0,1,-18184387896567),
       (0,2,6193286386454),
       (0,3,377453109894),
       (0,4,135343673255),
       (0,5,-34665975388),
       (0,7,-2267746941),
       (0,8,60185421),
       (0,9,-8084545),
       (0,10,-1134953),
       (0,11,-352721),
       (0,12,27734),
       (0,13,-7783),
       (0,14,614),
       (0,15,10),
       (0,16,-3)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 31
  · exact interval hbt hd hw 10 31 9
      520764906693740046
      [(0,0,-3591743656079842521252322),
       (0,1,-554756048929613104245307),
       (0,2,289260705332760724129004),
       (0,3,340014618950429930920),
       (0,4,-170426586606882578734),
       (0,5,60845681606013542015),
       (0,6,-6413983672311389399),
       (0,7,-961987505594448105),
       (0,8,148232168576104213),
       (0,10,488408039835870),
       (0,11,10797923418797),
       (0,12,-902640591368),
       (0,13,-4358268583),
       (0,14,289811001),
       (0,15,-6196445),
       (0,16,1411601),
       (0,17,9468),
       (0,18,250),
       (0,19,27)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 99
  · exact interval hbt hd hw 32 99 8
      4420161216964840
      [(0,0,277356305432265089303036561),
       (0,1,-11274973168000419629225597),
       (0,2,468872145249224956613154),
       (0,3,4199711150475979789577),
       (0,4,-147982525794305361905),
       (0,5,-6276482293921548307),
       (0,6,57884480014291446),
       (0,7,-16520488677132443),
       (0,9,-2606097053397),
       (0,10,48978195650),
       (0,11,-439194407),
       (0,12,363499),
       (0,13,63312),
       (0,14,-466)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 312
  · exact interval hbt hd hw 100 312 8
      3586209929017165
      [(0,0,-177398921732976691079910327703),
       (0,1,2676303439789575721662190351),
       (0,2,-60014920902220382172393810),
       (0,3,1127492164861817656721751),
       (0,4,-10105530376070643254535),
       (0,5,82149578608361248468),
       (0,6,-739718022677313645),
       (0,7,6005690162711095),
       (0,9,-271175554537),
       (0,10,-116808337),
       (0,11,-271730),
       (0,12,-19495),
       (0,13,16)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 313 1020 6
    201663145829
    [(0,0,11501284380886430415260950),
     (0,1,-86432436814289973671211),
     (0,2,108502637503653921506),
     (0,3,145820315065500768),
     (0,4,1005084566134039),
     (0,5,-13767120554186),
     (0,7,27851882),
     (0,8,32064),
     (0,9,-3)]
    (by omega) hhi (by decide +kernel)

private lemma small_3 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 3) ^ 7 = 1 + ((10 : ℤ) ^ 3 - 1) *
      (h + ((10 : ℤ) ^ 3 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1001001001001001001
    1002003004005006
    7 31686 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 5
  · exact interval hbt hd hw 1 5 4
      19617584969
      [(0,0,792844023),
       (0,1,701685683),
       (0,2,505798826),
       (0,3,-1693073884),
       (0,5,99784571),
       (0,6,-3182604),
       (0,7,-5920982),
       (0,8,1911715),
       (0,9,333554),
       (0,10,-73970),
       (0,11,-3105),
       (0,12,-230),
       (0,13,-492),
       (0,14,1),
       (0,15,-14)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 31
  · exact interval hbt hd hw 6 31 6
      380227705656459222
      [(0,0,499517365818335369779),
       (0,1,143637285663447544711),
       (0,2,-12014731755315053198),
       (0,3,-583353951113009640),
       (0,4,-542196756784794855),
       (0,5,-44435880721531840),
       (0,7,-382169210804706),
       (0,8,-1938619095332),
       (0,9,-221627710485),
       (0,10,6087789731),
       (0,11,-204081797),
       (0,12,20218154),
       (0,13,376297),
       (0,14,4917),
       (0,15,205),
       (0,16,12)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 177
  · exact interval hbt hd hw 32 177 8
      422017205092805421242886
      [(0,0,-7735151710630470731385519631204466),
       (0,1,-52877352968168027673536977445361),
       (0,2,18206347586116568712915677674216),
       (0,3,255513401464879375963047450512),
       (0,4,-6468819056886249316976194347),
       (0,5,653833168399462648882535937),
       (0,6,8487183975370624846883801),
       (0,7,-253402627955287768774053),
       (0,9,78169080270300360069),
       (0,10,-211062166815196186),
       (0,11,-3000432874830157),
       (0,12,9610807893372),
       (0,13,59841478813),
       (0,14,166271808),
       (0,15,839747),
       (0,16,-5995),
       (0,17,-28)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 999
  · exact interval hbt hd hw 178 999 8
      259854535816214606640511
      [(0,0,10900033302232291166430446803079942574826),
       (0,1,24786004290777844804955238744721286522),
       (0,2,-318402208660874070312704506041949907),
       (0,3,1542216219350184076386581902587510),
       (0,4,11239692705428895376649833742641),
       (0,5,-45432990968459623887794884427),
       (0,6,329949867374690472030545062),
       (0,7,2968526703368339797292624),
       (0,9,3426954086202463664),
       (0,10,17606230593419745),
       (0,11,5848501581133),
       (0,12,-9935443508),
       (0,13,-3144041),
       (0,14,1770),
       (0,15,-8)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 5616
  · exact interval hbt hd hw 1000 5616 7
      360962457641579417841
      [(0,0,-24797950275203911201892752082024443800522),
       (0,1,-21025202634068276361521457810617680624),
       (0,2,-23867663015415368812806774436785891),
       (0,3,10095806355849557668146554190236),
       (0,4,8981845359637050828385605418),
       (0,5,-43363609500748021052002730),
       (0,6,9092307108897855129324),
       (0,8,-3738944479960321),
       (0,9,970072921901),
       (0,10,-133416126),
       (0,11,-3841),
       (0,12,1)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 5617 31686 6
    245653130120032773
    [(0,0,-75038970122840319899642871605151269139),
     (0,1,4201007621432917023552047519435908),
     (0,2,1940835519922087452552311669955),
     (0,3,1287158933112828100134766965),
     (0,4,353542829310235772702022),
     (0,5,2752064788088140651),
     (0,7,-49960388765),
     (0,8,5574000),
     (0,9,-143)]
    (by omega) hhi (by decide +kernel)

private lemma small_4 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 4) ^ 7 = 1 + ((10 : ℤ) ^ 4 - 1) *
      (h + ((10 : ℤ) ^ 4 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000100010001000100010001
    100020003000400050006
    7 1000200 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 9
  · exact interval hbt hd hw 1 9 4
      34704476496665
      [(0,0,-2795576126034),
       (0,1,2178757969740),
       (0,2,-1298257782100),
       (0,3,1618550402981),
       (0,5,69380971667),
       (0,6,10160392801),
       (0,7,-250795945),
       (0,8,-124021131),
       (0,9,-7680781),
       (0,10,304456),
       (0,11,414865),
       (0,12,-5690),
       (0,13,3524),
       (0,14,310),
       (0,15,48),
       (0,16,3)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 99
  · exact interval hbt hd hw 10 99 6
      56627787364124736010417
      [(0,0,-1692994322275859512691062585),
       (0,1,-49043707276009059469000511),
       (0,2,-23564041505127407730376633),
       (0,3,-6835604759720916176478656),
       (0,4,290940718894425251429805),
       (0,5,72262662344683338295800),
       (0,7,21448769591869799882),
       (0,8,184272577644193197),
       (0,9,-4132653118779344),
       (0,10,-2498989124211),
       (0,11,-156092479597),
       (0,12,-4539877248),
       (0,13,3658566),
       (0,14,246977),
       (0,15,4314),
       (0,16,-21)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 999
  · exact interval hbt hd hw 100 999 7
      4884379066152324344232129993
      [(0,0,38827002374665379164622843319110798945721),
       (0,1,425659973864568311428124854699917578261),
       (0,2,-1254130081493539419355657253601009080),
       (0,3,-4807331261276703577842439759875178),
       (0,4,-219825098591518797023302739859679),
       (0,5,1698101188131143748104907036587),
       (0,6,42097786643103401853566177220),
       (0,8,369730647250030999296846),
       (0,9,-145101432608944711529),
       (0,10,184304597427891944),
       (0,11,-44537881970953),
       (0,12,-35822124673),
       (0,13,742568226),
       (0,14,-102910),
       (0,15,1375)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9999
  · exact interval hbt hd hw 1000 9999 8
      18730164764853328057395466593765
      [(0,0,361587154999350835655005941195575728914936722381121206),
       (0,1,113217766774841046165048216256695951951217154704978),
       (0,2,-739924326491008375086295833619156852089252532819),
       (0,3,51952756200106655209541023953454643411357299),
       (0,4,31328338351434725205720318789002424948710),
       (0,5,-526509439399935502737431259045762110685),
       (0,6,-395253884090896185134313598474928064),
       (0,7,682784397469517954401884753016353),
       (0,9,47456336392975711975723326),
       (0,10,-1945700934023508777343),
       (0,11,-56962197496191339),
       (0,12,-21906977187085),
       (0,13,3177809604),
       (0,14,769253),
       (0,15,74)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 99987
  · exact interval hbt hd hw 10000 99987 6
      468612895780942341661050
      [(0,0,21388571455383130782553228251368700058850976558),
       (0,1,-5900838354247478399749856981365096195516863),
       (0,2,542397943622880803274049499275019114224),
       (0,3,32655148479232434330137402447507423),
       (0,4,2853675961568184747405601615172),
       (0,5,-239425843574180046000250215),
       (0,7,-478205847836033480),
       (0,8,128613101783),
       (0,9,-35733359),
       (0,10,-65)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 99988 1000200 6
    41008950177274651476424
    [(0,0,732760700713679990981203740129109803305299148506306),
     (0,1,-10770081288461546828633687447290353220003892691),
     (0,2,-86380782736482688963613625661507813964125),
     (0,3,433326832910333613072386243790797679),
     (0,4,-19635436172624224159029024329940),
     (0,5,-191492478700341039811348398),
     (0,7,-3536333657268544),
     (0,8,-297623501),
     (0,9,-183)]
    (by omega) hhi (by decide +kernel)

private lemma small_5 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 5) ^ 7 = 1 + ((10 : ℤ) ^ 5 - 1) *
      (h + ((10 : ℤ) ^ 5 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000010000100001000010000100001
    10000200003000040000500006
    7 31623409 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 17
  · exact interval hbt hd hw 1 17 4
      77728381497956405
      [(0,0,339214244143243),
       (0,1,1039239812685273),
       (0,2,-9009907277507380),
       (0,3,481600438620376),
       (0,5,-6040460861501),
       (0,6,-16338264588326),
       (0,7,139834056139),
       (0,8,-69204857077),
       (0,9,7536673322),
       (0,10,197682653),
       (0,11,4550832),
       (0,12,-168043),
       (0,13,-29676),
       (0,14,-2125),
       (0,15,-99),
       (0,16,-3)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 316
  · exact interval hbt hd hw 18 316 6
      74893087931250037190711054718
      [(0,0,54912752738514027283802162754471423),
       (0,1,1155143276593123535393339029595816),
       (0,2,50119594492803089876809841135235),
       (0,3,-9125384060221714002540906068600),
       (0,4,211862783805992891380515055768),
       (0,5,-1418253638063839249395442900),
       (0,7,499741430976221195113129),
       (0,8,9988666409717416118655),
       (0,9,57898038026148525583),
       (0,10,137139334759281166),
       (0,11,228081639516323),
       (0,12,-551115296829),
       (0,13,1565166192),
       (0,14,2481692),
       (0,15,-39682),
       (0,16,124)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 5623
  · exact interval hbt hd hw 317 5623 7
      42268321698209924981297992589487659
      [(0,0,1244127874622927777339390530982809546185236653059196),
       (0,1,-3318415539879323545680755104217987701333282896196),
       (0,2,5837603215182644117495637415561296522883616880),
       (0,3,48253832963421728444373580957281089312741640),
       (0,4,24067071301031073736869148115484454918471),
       (0,5,-309663361102092847412619674688466363433),
       (0,6,76974172348775095575335205570768531),
       (0,8,-582709968810246144308288975760),
       (0,9,61952141897200878604634370),
       (0,10,9755985255502731986717),
       (0,11,1047262190256638748),
       (0,12,397620039834270),
       (0,13,-45950365731),
       (0,14,-15349927),
       (0,15,3739),
       (0,16,-1)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 99999
  · exact interval hbt hd hw 5624 99999 8
      665720644428214488708809426118946733835
      [(0,0,7871030995693289202381588292520394280648836929310965883678027070555),
       (0,1,3065957325035992152865543714648653673450683586215049589809214128),
       (0,2,279548468870106743472241515102113998667765698175388311618924),
       (0,3,129307709703351008204696707097990926762377907035211898927),
       (0,4,6621147884462750286680133940382580325637821716795843),
       (0,5,-755137445036313066634606392002080432763072838406),
       (0,6,137802137206840697964747873143231313878607267),
       (0,7,41500761929187267013410569700879616705367),
       (0,9,44668553019821610820136048635195),
       (0,10,2081985885324125557624269488),
       (0,11,14263848619788779953795),
       (0,12,-10892386667529815),
       (0,13,1847616903761),
       (0,14,-10340922),
       (0,15,-125)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 1778257
  · exact interval hbt hd hw 100000 1778257 6
      302427645491199140454152912840
      [(0,0,1946877268770965315798646015124108624288756515817195119881),
       (0,1,-94499153167787225244977928225868513856862742066988937),
       (0,2,763793209322020769969892008256808189211006943728),
       (0,3,-12478178128769487139814188228195189509385888),
       (0,4,147450322026303651701418496506266329009),
       (0,5,-328616406096256779773255418088734),
       (0,7,5218354329958145430074),
       (0,8,5737390457270216),
       (0,9,4234580498),
       (0,10,3528)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 1778258 31623409 6
    11024720528853337391817850677
    [(0,0,19522331649675528313814122482360738627268549684787865015433700078),
     (0,1,5235385662086745309795390623172892321870328398169241936674),
     (0,2,-11017722481397359158940489413376605602726196218598368),
     (0,3,-578813392784824249379042008845137262529773517),
     (0,4,47615646269675748715234658398016225722),
     (0,5,243561069803071492381680261313892),
     (0,7,22684070812848298605),
     (0,8,-382517251425),
     (0,9,2786)]
    (by omega) hhi (by decide +kernel)

private lemma small_6 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 6) ^ 7 = 1 + ((10 : ℤ) ^ 6 - 1) *
      (h + ((10 : ℤ) ^ 6 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000001000001000001000001000001000001
    1000002000003000004000005000006
    7 1000002000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 31
  · exact interval hbt hd hw 1 31 4
      147830534871637838021
      [(0,0,-3388305368863418570),
       (0,1,-2361771433999189289),
       (0,2,-18888990708489365675),
       (0,3,-622564983562900295),
       (0,5,-105450588404526064),
       (0,6,3988810549849089),
       (0,7,428058650436144),
       (0,8,2305790852597),
       (0,9,326258762753),
       (0,10,-9766756241),
       (0,11,-276541273),
       (0,12,3469324),
       (0,13,50960),
       (0,14,-16433),
       (0,15,-246),
       (0,16,8)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 999
  · exact interval hbt hd hw 32 999 5
      382311346504270357069774215702
      [(0,0,25705369789570479576479854467765310),
       (0,1,-44980318114897224427489570442745794),
       (0,2,632333419538398193087833792120893),
       (0,3,-6101169695664746896382546032752),
       (0,4,-906564848785771424705475834125),
       (0,6,19788516716014528834085255),
       (0,7,8527761583403130773077),
       (0,8,28654841092244597426),
       (0,9,-18099098145933095),
       (0,10,-22676551872781),
       (0,11,-7332724036),
       (0,12,11026743),
       (0,13,-819),
       (0,14,13)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 31622
  · exact interval hbt hd hw 1000 31622 7
      427567903323128700804282453372293506156226
      [(0,0,-128699703039648921927935239731011509977980241333137047),
       (0,1,-18385653476723515884068724284207877135740245737505873666141),
       (0,2,58801191328728331641888965179173600827479646128795464),
       (0,3,-28670972666789724398031736799520319322242032967633859),
       (0,4,1733144232056341501379868816933802031648093136985),
       (0,5,-18968723419101724850471692461682698323025358801),
       (0,6,3198798246673832137746194432007166366399463),
       (0,8,972672229550926680229932998529609717),
       (0,9,-12686336430881801714785468613798),
       (0,10,35729677679099391998914135),
       (0,11,10634371177588848294010),
       (0,12,-38520007552272156),
       (0,13,6648403066896),
       (0,14,145714140)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 999999
  · exact interval hbt hd hw 31623 999999 7
      427093334903085143838841416722595553820293
      [(0,0,-51177928898023190584687787505934316515340145951021720200297487),
       (0,1,-7311125400843495851167547845250829091918372075146752967855885400067),
       (0,2,-1751226379173917838072173971170126922198300898801365867114802762),
       (0,3,20336018605197914908135394314142342870707867426520122026740),
       (0,4,-248282805500352160331697410093764491953359375987635598),
       (0,5,4844895770886292455542728216865923674219881817309),
       (0,6,-218983757699568826784129099818196440307673858),
       (0,8,-63641694512607260116391922182480758),
       (0,9,-2171534016404414914973335320),
       (0,10,43948567281894381558039),
       (0,11,6457832912390912),
       (0,12,53305518123)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 31622737
  · exact interval hbt hd hw 1000000 31622737 6
      365855447064060520871548728484703338
      [(0,0,10873744400586952716308302814705560055107216580689293883557290859989813),
       (0,1,-566604383315414299048731292429196441081012479775677164800085052),
       (0,2,-7157955788811225288473108219707615369585895487096810120795),
       (0,3,-2950482486021460533431070094505699961945471532012065),
       (0,4,-20231433240702893006991755191846222344893309017),
       (0,5,-11423455947267418626391001727462191091647),
       (0,7,-405262538334142351732866477),
       (0,8,-14922961446754981077),
       (0,9,206207893305),
       (0,10,688)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 31622738 1000002000 5
    285713571428428570285719142854
    [(0,0,49000294001029002744004459005145004116000980000392),
     (0,1,7000035000105000244999754998529996961995435997759999160),
     (0,2,-105000231000224000083998830998914999356),
     (0,3,-5000005999988999971999815000008000131000221),
     (0,4,714286428582142842857128571410285752),
     (0,6,-61224265306387755)]
    (by omega) hhi (by decide +kernel)

private lemma small_7 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 7) ^ 7 = 1 + ((10 : ℤ) ^ 7 - 1) *
      (h + ((10 : ℤ) ^ 7 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000100000010000001000000100000010000001
    100000020000003000000400000050000006
    7 31622782926 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 56
  · exact interval hbt hd hw 1 56 4
      458631587084886334407852
      [(0,0,-2896646085907380757768),
       (0,1,19753390751696407162508),
       (0,2,-16697186059307414885725),
       (0,3,5414323784826741827911),
       (0,5,63296500443796304404),
       (0,6,3596857075886465711),
       (0,7,-84301783850531620),
       (0,8,-559510886512747),
       (0,9,50851494404440),
       (0,10,-783964624376),
       (0,11,7670931734),
       (0,12,-16881395),
       (0,13,2612747),
       (0,14,46621),
       (0,15,246),
       (0,16,-11)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 3162
  · exact interval hbt hd hw 57 3162 5
      29751978608947592379175500162932251
      [(0,0,-2544776472547926206454247226866873931319045),
       (0,1,21219885869209739519304890545287312753642),
       (0,2,227437853334427831248460081350202825539),
       (0,3,-5585617325082608449410911044987493786),
       (0,4,46103720608140961442908632694058117),
       (0,6,-342657380193175114391107259547),
       (0,7,-214963201600328459800936161),
       (0,8,-62562403833222652275022),
       (0,9,-26703560737286028870),
       (0,10,-3926421781012765),
       (0,11,3982653625716),
       (0,12,-288662441),
       (0,13,21250),
       (0,14,38)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 177827
  · exact interval hbt hd hw 3163 177827 7
      3465596175299883393954396138420752087167419462322
      [(0,0,-461070967064663745438410964725561058457708708949113834013496209727409379),
       (0,1,-43735440875786131733206601654812192387945566089732618251013853744396),
       (0,2,-45396017950652706829201019026972504913384903324058211633479859308),
       (0,3,-2548137589585168848683333523009215012365045802387663710717294),
       (0,4,-1257440293133432793600767843150575184847918461028116427461),
       (0,5,-1117836952748256935979079531673613398748596648859778459),
       (0,6,-554336811114589550545248125292190669846339184241175),
       (0,8,346531951602559238692687841181343650612645),
       (0,9,2390282423034813364857018206868899547),
       (0,10,14174233338808721135028136537464),
       (0,11,-205529077452837324218896997),
       (0,12,-17991362029628306138),
       (0,13,2281011093573360),
       (0,14,-33830579958),
       (0,15,213100)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9999999
  · exact interval hbt hd hw 177828 9999999 7
      4520916281654982969091979070918863500167617303704
      [(0,0,-1080585337000866371909084346498345290669300860375468868148925073379048899070350812308),
       (0,1,-10375824829537956729669158926845728457552471729740591183445583398316138415660251),
       (0,2,28634782463441643709882802627763975940486826451170013240426861130563193713),
       (0,3,277040568349414637148357438677386567797342808361986901143545901237457),
       (0,4,-1370682107162898809140037491575967255265966165739612889099652594),
       (0,5,-12520542124824556063937060169475532718589804133271912871410),
       (0,6,27943071649337806227755471369914076859318438376358630),
       (0,8,-9266418449085169155283115496980063012407),
       (0,9,-1585471037612356098912193531908384),
       (0,10,570841303993413576205557182),
       (0,11,-6287809248485155600),
       (0,12,-1601465648489),
       (0,13,363000)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 562341254
  · exact interval hbt hd hw 10000000 562341254 6
      445258733384557309658907191041733455682695
      [(0,0,414668306887922780589151124429134916860095094171145005892469501831045288856773014),
       (0,1,-549090482110124188650526953594881411528275596192245226366497751109227838809),
       (0,2,65674287317834024965931457469911084213653869943011069334219345672109),
       (0,3,-5602027658222970468308963864155844652145610779986290367889568),
       (0,4,84313444745968527545510243451544052825302381981060824),
       (0,5,-27921209107371667764949228990549247471578875222),
       (0,7,-3160042541039679313286104936018),
       (0,8,4540424223170296745198),
       (0,9,-255353803841),
       (0,10,-17522)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 562341255 31622782926 4
    1428598821425057142330000075
    [(0,0,24500014542504914001231300222110031423003607800297570001708),
     (0,1,-230000161000149800046550009289001598100263620006221),
     (0,2,-61000013350000800000085000038299933309996494),
     (0,3,85714159285669571494114281979999223),
     (0,5,-260204035306125),
     (0,6,196793)]
    (by omega) hhi (by decide +kernel)

private lemma small_8 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 8) ^ 7 = 1 + ((10 : ℤ) ^ 8 - 1) *
      (h + ((10 : ℤ) ^ 8 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000010000000100000001000000010000000100000001
    10000000200000003000000040000000500000006
    7 1000000020000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 99
  · exact interval hbt hd hw 1 99 4
      591914554784315276146754921
      [(0,0,8571989841380787648870081),
       (0,1,-11713429297961568500677489),
       (0,2,-16931811644744874914032002),
       (0,3,46188193513183547947574431),
       (0,5,-247814587512929249887152),
       (0,6,6324890167445732831603),
       (0,7,45902736967544929528),
       (0,8,-302359825882526472),
       (0,9,-5168801484697802),
       (0,10,56076781721605),
       (0,11,657524217699),
       (0,12,-3312739584),
       (0,13,15953102),
       (0,14,73210),
       (0,15,-2976),
       (0,16,8)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 9999
  · exact interval hbt hd hw 100 9999 5
      2874355043991689534435092107783073648341
      [(0,0,-1079807126751710419639964326322436528479521725377),
       (0,1,-25084271974657087569293977250145649896534459762),
       (0,2,-11589500138901586757377533961273437209101698),
       (0,3,1010556607988914372954054968326736361079893),
       (0,4,17203413041051565486659898094984939618604),
       (0,6,5378978659142130072929588407682508),
       (0,7,1673581438879324954235084543112),
       (0,8,-86970995241585857905859778),
       (0,9,29332842669708408260557),
       (0,10,1332260855675740741),
       (0,11,-90214398537060),
       (0,12,6202571470),
       (0,13,-75294),
       (0,14,345)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 999999
  · exact interval hbt hd hw 10000 999999 6
      458882982560846659073757280359162186081025681689
      [(0,0,15060312251355516008150839824502941227815313705183464708280718849962652),
       (0,1,-5588320622904273073591024006375697602233960917027689111750091327310),
       (0,2,-563751688310052317477551796733158921964272531865670367378580519),
       (0,3,12641157614085719532022103224269175600394795332178320063263),
       (0,4,-3397346770710880933372679849650198392561351571878836755),
       (0,5,374420482797200962180332704138950636257061372270225),
       (0,7,-22378354353339448943048777956370747898573),
       (0,8,-27814567405859484772992697503810922),
       (0,9,34476724850976015353231074914),
       (0,10,25930234600365584049173),
       (0,11,18419619546052876),
       (0,12,-68364792074),
       (0,13,-18795)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 99999999
  · exact interval hbt hd hw 1000000 99999999 7
      19902171208043907826857593624217517604458614553920448363
      [(0,0,-4103798907645606952628570220520427689533873509791487997794656415791047584332219260453209843988067),
       (0,1,2164792664342909743031205005557477305348606760198191046473586354217370214451378407672604108),
       (0,2,-322792967446158712104172897917356553670591608645509127941233953389853814431662335280),
       (0,3,-2594526864709717695905495180713628846467137047536334722201749308275310669587847),
       (0,4,2989153807340698580412591551346057793234922746172975358116329307897597108),
       (0,5,-1516885372686187700690713508783804010634443415534663752403251484225),
       (0,6,-986323038703437917299148861611511164385014577403765902265421),
       (0,8,-1556322849742039369648925647123138357366001492),
       (0,9,-115768193745990213243423046659217406842),
       (0,10,-132496665276881135472031442830),
       (0,11,16403284715739410861669),
       (0,12,13107238418372),
       (0,13,249911)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 9999999875
  · exact interval hbt hd hw 100000000 9999999875 6
      142735132847370592692685076484502129868985633607
      [(0,0,46304995626748924523424651472929960665531243499199420172529399496914374020157380530195002183),
       (0,1,-5822425396164982872293974464274718154982751143272211070165561809478619010792699135954),
       (0,2,187425003734290052175213780711500783430586735545432597925546766965763702380389),
       (0,3,1394837652474002367091868561905418833171632725278069464384994281031080),
       (0,4,-20899026372864518997614537412330381547982242404218878985814787),
       (0,5,87572254565820078485548460697956154170491096599568159),
       (0,7,-42507124210571487597858881842849600),
       (0,8,61433661375918446208163236),
       (0,9,-2499997222448989),
       (0,10,72886)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 9999999876 1000000020000 5
    3673470653061164061225806734684479591849
    [(0,0,-140000014000000770000021000000290500000342999929440000371000033229000800800013892200193144),
     (0,1,140000008750000252000003982999943299998301099972230999667499997576600158018),
     (0,2,-600000038000002282000026390000208599999782999948899994592100051420),
     (0,3,-4199999896999997469999952699999296999933370001664099991715),
     (0,4,-2857142942857144714285334285731915714080485714925),
     (0,6,632653046326530555102042),
     (0,7,-437317773760933)]
    (by omega) hhi (by decide +kernel)

private lemma small_9 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 9) ^ 7 = 1 + ((10 : ℤ) ^ 9 - 1) *
      (h + ((10 : ℤ) ^ 9 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000001000000001000000001000000001000000001000000001
    1000000002000000003000000004000000005000000006
    7 31622776664929 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 177
  · exact interval hbt hd hw 1 177 4
      770154520895329229056131241520
      [(0,0,12717571416110019777901435994),
       (0,1,9431923308539445276831232945),
       (0,2,-62327194513169334386022784564),
       (0,3,141697845305205277976558003308),
       (0,5,-446783969959226323963120114),
       (0,6,382447498383737084114017),
       (0,7,3709127786200483285505),
       (0,8,81111004177437370560),
       (0,9,-156751992016201448),
       (0,10,505473943010022),
       (0,11,14256698586353),
       (0,12,78298631344),
       (0,13,161514416),
       (0,14,-2630201),
       (0,15,-2533),
       (0,16,23)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 31622
  · exact interval hbt hd hw 178 31622 5
      335168144965278777639474672618416547111716597
      [(0,0,-2424213794650678148197269629152473667419618452799837261),
       (0,1,8615704305522012523362427796167708419759687784056620),
       (0,2,51239725421057482862260415353145443450692744972676),
       (0,3,-105218386364680557677459835006951017977470201850),
       (0,4,1349024374356402819274784367993818242918996583),
       (0,6,120579982936881032717318229183768924850),
       (0,7,2367084556333028550448763212118560),
       (0,8,-304049816504275609548248712258),
       (0,9,26574959235148082818514498),
       (0,10,8128728078637906124),
       (0,11,2243896438534990),
       (0,12,-450085551595),
       (0,13,8272030),
       (0,14,-268)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 5623413
  · exact interval hbt hd hw 31623 5623413 6
      349209213543042802196632528204571002251365736484130579
      [(0,0,12469782503351221699966634090318837296856910403063463845766141908392520806213505),
       (0,1,-1368105548968192851632334761179682357668411674172120770516481922987113997935),
       (0,2,5732724399966369672773462692068286655168344208522055218369957979005518),
       (0,3,-536957718822574294363324356905107666670605050581320645278590350462),
       (0,4,18216566422071250635327379812231845049839167655393737007165211),
       (0,5,-977903327195813778001704475987419705235988400368257103402),
       (0,7,2207036016767399822610325846048060995949202571),
       (0,8,1958155996598610057804284149798303871866),
       (0,9,-25535774844652369183072888039332),
       (0,10,49632014279580637559022252),
       (0,11,2085732518294191202),
       (0,12,1068646661844),
       (0,13,-198807)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 999999999
  · exact interval hbt hd hw 5623414 999999999 7
      423514073709585873750859977794963827061724040743519904747435256
      [(0,0,-1961089045338514260910474044688101366085834521858763857441032201701608882700054512678024929647340132322829990),
       (0,1,-108123407507361698402995847993025055653987381495823305114305415628644969158066258357366710250006592678),
       (0,2,-59242709211037098769108036252780013315095154084035217440380791057235452320683714747702986359701),
       (0,3,4468451018741116866313968990047302665423497017264970994746102592470541181524026306843544),
       (0,4,-2925864521625224204305843013720302267249227626916863449156875538584093120013890281),
       (0,5,-68503292311725316529857764746371992063004280717322684151854377683573910083),
       (0,6,92770943552349252522729320025769454988777407256935149068293848545314),
       (0,8,17127199985706175167119537157004071155355042868703874),
       (0,9,9151919694628878854197573916490924751436378),
       (0,10,-19276312338052931108556673641917583),
       (0,11,3662775018849211132841194),
       (0,12,-14665397187741682),
       (0,13,11772280)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 177827940781
  · exact interval hbt hd hw 1000000000 177827940781 6
      142889148285733795928531229071738580213770241857438337
      [(0,0,406712254157760271376960571055022673506207369513900739246292208350928399539471236493735007816320503244455),
       (0,1,-340942003839199018175741542079240068715248201982753598723993957298937968994209055332796762845034),
       (0,2,385176754069070261946788000566635967087092043833342211838515208627790352753744474387081),
       (0,3,-520476253827171256481866990829208982232159023400293001885520016090634160562696),
       (0,4,351912751860286751098891495981597503048625999605346982543631032537134),
       (0,5,-139983500421385499722329500212574001394754995329980004034656),
       (0,7,-3192821423466107166192928546391000011367),
       (0,8,-43290815793280612525142856966),
       (0,9,66326522821428569),
       (0,10,2915452)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 177827940782 31622776664929 5
    244898683520410766826431244449105419387698295
    [(0,0,-13999983332999815892998168029992416112479238797953505369900012594829379311769460501763051441848290841),
     (0,1,103684000294472500390652500935718006142311004363022987310287947239165888621340857858903),
     (0,2,31760000262570001205974000359050997707268993183427989989153000323000054009872),
     (0,3,-51000177278000462228000728758000494042998416422991866555010556496),
     (0,4,6142875345428643193285931178643394081426878263572530329),
     (0,6,-922183669603734696235948978404),
     (0,7,-7288670397959206),
     (0,8,1)]
    (by omega) hhi (by decide +kernel)

private lemma small_10 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 10) ^ 7 = 1 + ((10 : ℤ) ^ 10 - 1) *
      (h + ((10 : ℤ) ^ 10 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000100000000010000000001000000000100000000010000000001
    100000000020000000003000000000400000000050000000006
    7 1000000000200000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 316
  · exact interval hbt hd hw 1 316 4
      2688503888310916859755701263484419
      [(0,0,37168323513457696746121017987929),
       (0,1,-27180737091094929379250493347400),
       (0,2,54395731655038829174445737576304),
       (0,3,8495952075283691234792220014730),
       (0,5,304224948746546039935590770816),
       (0,6,317939505650529129003335822),
       (0,7,-4565099690045475810960299),
       (0,8,5357093906671491636524),
       (0,9,-1200402045369295058),
       (0,10,-101814859594557071),
       (0,11,9348757794398),
       (0,12,1252435109211),
       (0,13,3401909656),
       (0,14,3326722),
       (0,15,-9277),
       (0,16,299)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 99999
  · exact interval hbt hd hw 317 99999 5
      10759297647145141625861498642689531235599390190899
      [(0,0,-850305438034627264152803104418854685884317502370693875152056),
       (0,1,-115921572124258256839606104323860336821039332200828611965),
       (0,2,-10200226813427647470349307842623643162909381091840909258),
       (0,3,165616456547520866462413727664884538878261658626384626),
       (0,4,6562542492916164474840918463032684164477297524766),
       (0,6,8991785757982888238031237896333598677924466),
       (0,7,-97437414846243304646493011018357835688),
       (0,8,575912511933965740193136066008038),
       (0,9,-2833519280013788767293259152),
       (0,10,-45739804578785197798177),
       (0,11,-249007946603530830),
       (0,12,3978701308569),
       (0,13,116941379),
       (0,14,62)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 31622776
  · exact interval hbt hd hw 100000 31622776 6
      282605688246438121473091270244780461125536898520147196709308
      [(0,0,-21640321509795125729587431403944119880235270339734470545816297712037133957816882140849941),
       (0,1,-133067875621992490405186845883750038509588470195663297987599306772679172033487511416),
       (0,2,1527488645438743370952275729515094758521808551336557326376201419383286537814835),
       (0,3,-12590326214248537886102111499553462643748072665786081216596656845954899054),
       (0,4,156212008862573448630040579261819931494996769614278504081231593866932),
       (0,5,1461456483689053406285144813185350091111962947840427013689194586),
       (0,7,-57480738089005897102565213837618345079885661800971),
       (0,8,5662117984675097429212662045784083520646512),
       (0,9,-466075097857879644162363269621711532),
       (0,10,-42556971351672931513894151164),
       (0,11,1281427727538357932719),
       (0,12,-14580302399776),
       (0,13,-605645)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9999999999
  · exact interval hbt hd hw 31622777 9999999999 7
      2268043917297004905257447620189510346859677957176930611210403805327535
      [(0,0,-2510273238267464594137863160724936329858353589667072495228932703680790115839022203557191948586315485313203229793746870599),
       (0,1,-132138778715746809031489759448074415991834979244808204717331349148052852744879330051077479546714450908074187876828),
       (0,2,1493522543599916171530531628086201463802215423593212810738349133444154999278460441334916793305417862167268),
       (0,3,-71387660370225015443573711847878958663722560260459287668848582117093297751983180655867967370551630),
       (0,4,-1725366306721784957085984206395544309971978192371790921104770403437767213202474619533175854),
       (0,5,-53508262564850859086253452317330839575687282340070007226940806571179034119764905392),
       (0,6,123614928492204004888587692869700449591600512891208672018405418397060969979),
       (0,8,-1349752101151053304398349979998327487134324728947713051992),
       (0,9,-718669673500506884511436091386436170796297271372),
       (0,10,-192516533661617243576832844091078207009),
       (0,11,5012779222769554283491535341),
       (0,12,-268968549133879247),
       (0,13,-77760952)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 3162277659773
  · exact interval hbt hd hw 10000000000 3162277659773 6
      40817919508162819398367226935877604332020403483925306305248
      [(0,0,33024775033264017516600318005279892101272113500274239476055296642109465600971333303524170361122418271796200964648202),
       (0,1,-3130977503363556001386210000290990910044111760010462827902522770880376194217064066892414135329881226425900),
       (0,2,416865750345216025099737050010204201000790668900399992880012317031986791860302664902240658141050),
       (0,3,-32097000020589862503736516000160882400148255030034148708992561600499318752660193213460),
       (0,4,1437330000595916249977948800000283610014080004000027004699624706250033399651),
       (0,5,-51956321432687721422104224286861355714644331257078788220003372939),
       (0,7,-24628112230097760206225838775421711428576099),
       (0,8,-8637026269356924195847784256414),
       (0,9,-6268221460590379017),
       (0,10,5206164)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 3162277659774 1000000000200000 5
    26530614987602044625913255341315307364431224434257
    [(0,0,-1399999833329999815892999819370599925703032479759569995479206099021866269832244145977246390797650931249847329755),
     (0,1,100016000027611325003419727500852124000622605200048412139988359965994908307798916820979857561508),
     (0,2,3228700002657320001240015000042280349977754209993257102999011811399990834590053884329),
     (0,3,10429999823258499953577349992705234999513769000139005300083129969989519634),
     (0,4,-1142855301292856418986428369068821372140700016950547141769983),
     (0,6,-890663264928564285736848622447838),
     (0,7,1676384428724489774),
     (0,8,1)]
    (by omega) hhi (by decide +kernel)

private lemma small_11 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 11) ^ 7 = 1 + ((10 : ℤ) ^ 11 - 1) *
      (h + ((10 : ℤ) ^ 11 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000010000000000100000000001000000000010000000000100000000001
    10000000000200000000003000000000040000000000500000000006
    7 31622776602316248 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 562
  · exact interval hbt hd hw 1 562 4
      17527861400873306619909863141124003407
      [(0,0,33993786637141575523140976975909277),
       (0,1,-58821533022870892977273649528774581),
       (0,2,105467717529729387068327393823878590),
       (0,3,-91395900118614928437802926073343833),
       (0,5,88713733902097930185457895266032),
       (0,6,378870439884041755665345911320),
       (0,7,1275795595206891769828699791),
       (0,8,3044360645036644111496471),
       (0,9,-3777724032431324706457),
       (0,10,584918677502245685),
       (0,11,14571301217063003),
       (0,12,-20527330001442),
       (0,13,-69343378929),
       (0,14,3957208),
       (0,15,-145713),
       (0,16,-138)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 316227
  · exact interval hbt hd hw 563 316227 5
      813065034416972624590871465532794006930155016113545513
      [(0,0,4843664910439270928548212740143653368093800895181446023956979055481),
       (0,1,6633653416925403272649370293301598453209043909625651727161224132),
       (0,2,-8930268599520081637005969868333063720921840297119578511636156),
       (0,3,3650418308022389268350350331092101029340107344836525180451),
       (0,4,-17792575050125662249611069835148384417290049450278283960),
       (0,6,-157651427835323731485140671336986782017191642405),
       (0,7,340372648636052274119364499755020061317306),
       (0,8,698439971912631979054812797931229951),
       (0,9,2916782218339253509313600933566),
       (0,10,12732373686359474651025282),
       (0,11,39562813399727324167),
       (0,12,-45627928668627),
       (0,13,1152643897),
       (0,14,-891)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 177827941
  · exact interval hbt hd hw 316228 177827941 6
      215655586375431160017908434919727312535258636504277002327415275598
      [(0,0,-15056759006811649144737203926064050242978118362631739754753892390396017491388390160736309444581963),
       (0,1,3889311954097505582162752596657082798120146578248376609788364670548630228612790506091702879),
       (0,2,-213931611376130031306388294348610403980771431468810521655992187738043145575580542114280),
       (0,3,426920064225576646676212790573257927038256954757996714676560514638617644716040845),
       (0,4,-104830596848575168284676356362695021372786805406616576195335248896037465486),
       (0,5,-5216781956800484766114813568850372032116683886637292982457218482448478),
       (0,7,37204857018150526046451919000145865041931299264432878888),
       (0,8,-91558120361735833970868515756993771442186318717),
       (0,9,-1787667357851970993721933763725454460071),
       (0,10,-1499768654544496341993987190982),
       (0,11,37671840830191149547736),
       (0,12,-486148592203095),
       (0,13,4855407)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 99999999999
  · exact interval hbt hd hw 177827942 99999999999 7
      20997834392007628399262245930675395068516308484954000804798687271999094880413
      [(0,0,-79772811183561378062106758096440283644343624612068812623401373650274752676866970832508748073540884252876531703623086748690334283234),
       (0,1,-2314089058340601742378902058901175473757985809167177975585485622697052276441454535984525550523225263392031251608189388612203),
       (0,2,-105522802925805584144756960093442090354162484816639899594482879751299072042177826307283374110546457201433659597433559),
       (0,3,37374574809923205866101680392632232282269609235796341021823259033368992980425763258283559826155789173546282),
       (0,4,-1763074405957321360760498566716361446793110462237725647004274809045822136744987358357530464665524372),
       (0,5,-4609955414377048995680756554920083635164281069219671478134416508470729864080263239474490551),
       (0,6,-8646974695967497338477708986207720951553494291005467462904477532355152257819604097),
       (0,8,-5536475311304902496206323144904979286404602470880122047983435746),
       (0,9,97922517556276796229263601222226259556128883293200369),
       (0,10,920939454742858382124825103193639521643075),
       (0,11,6673978314580558028671713968665),
       (0,12,-116010207533737303009),
       (0,13,-710332834)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 56234132518331
  · exact interval hbt hd hw 100000000000 56234132518331 6
      142856396992857089518192856432544071455565302142762752985714149083
      [(0,0,5683510000533896650022996263500566627425012697619900289022776005495408800119395075803485101578077270031580998177059605313281631),
       (0,1,-76669075007093240000163756775002074395400030721137998016945499869849027297661782720000659095080619935867606031824442),
       (0,2,1295829500054171460001554657300096151132003029249090011393705398825838626976842051690035752281602856873313),
       (0,3,4155287500579516000007152039999234009949974982589399854011948006624668190063700218399285112512),
       (0,4,-96142725006599715500085137674997170798449895284004000015302560021213690399904060611),
       (0,5,451727750023971950000367131949990578322999783336470002677587799994595757),
       (0,7,115885714381973571428111167857135730742857166016),
       (0,8,7678571371055306122799532653061663),
       (0,9,-51020392569387755163),
       (0,10,510204080)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 56234132518332 31622776602316248 6
    8264818571856868557145859044571135493517147435902614265292716
    [(0,0,-121643872010501756930491589214566564751938451533522170279151532497332468420206819302164545807753130934475055313777823660025232098762214009657),
     (0,1,199807790016923134900762523496034558153561311504541238244745931844538489634934630639825113591916048332414433212778925393051029570),
     (0,2,-560699922988029995620977204892487380799522592755034458498341050515478618466645512412641778159499986875497664019635),
     (0,3,13999716387999979756750749541074742997280171420047539564798910489045946762363520596426561527112306396),
     (0,4,1385703100072696587500991713079983388684699542773117011912544530241668976995571970670),
     (0,5,-5367801000217326690002088334799903751886999003892670056288398799580739046),
     (0,7,2040060674806135393143469266143475510492263),
     (0,8,140725612244205734693887838),
     (0,9,-7725947825)]
    (by omega) hhi (by decide +kernel)

private lemma small_12 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 12) ^ 7 = 1 + ((10 : ℤ) ^ 12 - 1) *
      (h + ((10 : ℤ) ^ 12 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000001000000000001000000000001000000000001000000000001000000000001
    1000000000002000000000003000000000004000000000005000000000006
    7 1000000000002000000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 999
  · exact interval hbt hd hw 1 999 4
      26665534957277481458834220129221506413919
      [(0,0,-244987260794289912181285216310719210224),
       (0,1,55977189693372181193033644203334394911),
       (0,2,100313395424021492525617983782722275430),
       (0,3,312231162338692029743863082264308846341),
       (0,5,400368987715936261948395660265622168),
       (0,6,-69537331825217688650472452975371),
       (0,7,-254978399860812872412033210479),
       (0,8,-445558064243964843999500374),
       (0,9,424831249531328485797764),
       (0,10,-192153074941487220070),
       (0,11,285693916412992501),
       (0,12,46866431549231),
       (0,13,-434178160086),
       (0,14,347310598),
       (0,15,331062),
       (0,16,166)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 999999
  · exact interval hbt hd hw 1000 999999 5
      56299058298851289696929625915805174414051930925083098884920
      [(0,0,-3715396950163478863472156215267039298467373230923945742513604848700206884),
       (0,1,-1575000798077877987814600628506150910766828874394249669422368470266131),
       (0,2,-3522305496822750027302340489723937434741031977215542604866180189110),
       (0,3,138864099423277895933902164498924709202432528109280335817212711),
       (0,4,-4584175825123476650733196526132860339599114128542772790971757),
       (0,6,-1187279097403989616854312441679289917376535843592135),
       (0,7,-679395526581319990653947271653456148147638806),
       (0,8,2822320947847789730037792520538857522625),
       (0,9,5629343884957335722577542602290371),
       (0,10,3159168036456899249711426777),
       (0,11,-1084786806998727334389),
       (0,12,4979142849001281),
       (0,13,236866),
       (0,14,-3551)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 999999999
  · exact interval hbt hd hw 1000000 999999999 6
      355467343673016923117832332325614322529888945935631291154898134954323147
      [(0,0,16241201230027226065333896085790906567725643035946787337397297864508662025663693638984743347025486764322841),
       (0,1,3418445282753315638354762594308023044607806355373595539407756901018227951403728612587428256584517042),
       (0,2,6435434740982052479242046784508699587473155824677181315300704760418494804927281486285284342462),
       (0,3,2392665046489375858077630121999116206347662018312862650142313434052482737768636142776932),
       (0,4,-14552765492558898276726164587753895121038222310649347658783396171543863289437781545),
       (0,5,12711621628935331864744919107220802164648543584562966870211636059337585152856),
       (0,7,-20584920252014406239881856170327149796710771702125710440127033),
       (0,8,1536321508759275868550464846347633430228711926296156),
       (0,9,-17935258740621244196479664505105722902656453),
       (0,10,-3306460246049761217142617714732038),
       (0,11,-7167340531763302473844746),
       (0,12,-8149904020849371),
       (0,13,-12808485)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 999999999999
  · exact interval hbt hd hw 1000000000 999999999999 6
      428572391119571407404143857092053916000101868929999966685755428569747720
      [(0,0,12372499971012824999820317294000166986267004503665460014127784468011044602400980640455201008598984520134608069148142140482330),
       (0,1,28172011000376974052001668516689001097017585988651098729974336489120027264235775093805324815964439830935834549777944),
       (0,2,-73909223500833119511002781954468999681655035979111806953983405355514058200590203047064130490920177043234),
       (0,3,-34999892095794499042094512997495464568003460366966015555562119994632811179969254008556020374225109),
       (0,4,75012999918876295499272228316999083244353003193229966003449584139992365837262002839086781),
       (0,5,-3077910714235920087428279196035142898241028858169461434570542825042285894926298),
       (0,7,133148122453797876091834695028591834547579693878292221),
       (0,8,-46647337397376093539188170553762467559766765160),
       (0,9,7080393700075801753046361724278981),
       (0,10,-178497458749925626230),
       (0,11,-63247456411)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 999999999998750
  · exact interval hbt hd hw 1000000000000 999999999998750 6
      142856985338142855897842999998304840714292253457285711787813714285549805
      [(0,0,1568110250014942194750066349577000173574464000395033786000880792444001691434871003461814965008961606276018864231680024052563556012781214831),
       (0,1,-2017440250019095153000049829668000074743130000112589749999642630014997256460991995007216197000675110436015174807746014617530158),
       (0,2,3297222250015324419250044408749000229018356000697563559000292878095997348277975994653674386001032985366006986109585),
       (0,3,666995000011349703750012703200999823659779999419427370999642457927001560666709001492815617998228983452),
       (0,4,-2060436000014461084750019299776999935331752999751226524000003687915000509525568999756409002),
       (0,5,984575750005403681500008785284999977635850999948109550000065633747999985102201),
       (0,7,864464285943994464285592933714285558985000000048453),
       (0,8,3479591823451739795926519979591837883),
       (0,9,-4373177479184402332508),
       (0,10,728862970)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 999999999998751 1000000000002000000 5
    142857142854285714285724714285714279142857142847571428571437
    [(0,0,-147000000000882000000003087000000008232000000013377000000015435000000012348000000002939999999984369),
     (0,1,-21000000000105000000000315000000000734999999999264999999995589999999990885999999986307999999981275000000009485),
     (0,2,315000000000693000000000672000000000251999999999922999999989885000000001498),
     (0,3,15000000000017999999999966999999999915999999999934999999998554000000001863000000000173),
     (0,4,-2142857142859285714285711428571428668571428571175714285714370857142857221),
     (0,6,183673469387081632653062020408163265)]
    (by omega) hhi (by decide +kernel)

private lemma small_13 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 13) ^ 7 = 1 + ((10 : ℤ) ^ 13 - 1) *
      (h + ((10 : ℤ) ^ 13 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000000100000000000010000000000001000000000000100000000000010000000000001
    100000000000020000000000003000000000000400000000000050000000000006
    7 31622776601690117875 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 1778
  · exact interval hbt hd hw 1 1778 4
      25150694166918744059556854213982723194726652
      [(0,0,-364997375492749966264874897153384214608263),
       (0,1,682909719955540984749631997626515426283967),
       (0,2,301545958334423200208609181183675671354294),
       (0,3,-314682373398672305048514278482036714537272),
       (0,5,-531653918397623970162041673231691480742),
       (0,6,-118244460085475771054843302675421203),
       (0,7,13380491334800020616732689301253),
       (0,8,56242843508742714422427810396),
       (0,9,-107248695206035859585382823),
       (0,10,-8878296781260797396166),
       (0,11,-11461837822437486678),
       (0,12,3580765515734708),
       (0,13,743844320177),
       (0,14,-2650324256),
       (0,15,-1433902),
       (0,16,-660),
       (0,17,-1)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 3162277
  · exact interval hbt hd hw 1779 3162277 5
      8544768631133871266921006346091950779911470749057808544521089676
      [(0,0,-3255936370429964171807534319107759728050305309578112873361034317595595040844258),
       (0,1,-1601457204799831802552455192243737214972111825620092363398796575747888578421),
       (0,2,1063234491615612937326451926103645120948586199198572651506156386278912912),
       (0,3,803993888364120972386691085352786646269760732681067756725510016834922),
       (0,4,-619069603179617233833965850658155726981771332291832420745131057254),
       (0,6,-164981888699207707801046314757533596245387381762362320043),
       (0,7,-13331759120573671577079586430538939224150256323938),
       (0,8,-4730996752808064359400049687065124802864464),
       (0,9,1873909820659538329686763175031669331),
       (0,10,694932897361097180737545279149),
       (0,11,517107205857172461361300),
       (0,12,13456012618450453),
       (0,13,25694891083),
       (0,14,2349)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 5623413251
  · exact interval hbt hd hw 3162278 5623413251 6
      324761727929338264865982723959458561564698896103361219877087034598627680910161
      [(0,0,22037101130788073075591700571067278502629783739873650702534682967766789072808729640339409014227635659263509226540062),
       (0,1,-942997160231348991097256004101575757427163245342525961642174453537333191765855553915717683087824387675252317),
       (0,2,1227094509456040707108424597064043039428987220905680296340714462237986140295226512584071117920127591285),
       (0,3,422891146491833595806112048072076802228755590999539759822039882027355734743488170362644961032650),
       (0,4,-71425434773295622476366689493628419870184603823957370804920857272666051112562712476937080),
       (0,5,-4689427003065244790565461574358057509991107807154431082565958391699764329269351580),
       (0,7,20977719866691003175370830971153442247181249201784962959411571820),
       (0,8,-575193930272693983324290610722729841031616481416511531981),
       (0,9,-818667557962674314875012204371822801990740976),
       (0,10,6568538395856224824192511890686226224),
       (0,11,487176676087292919233154731),
       (0,12,-306240346948406547),
       (0,13,53584328)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9999999999999
  · exact interval hbt hd hw 5623413252 9999999999999 6
      206997072242240524805128113702629784695778424513618475218696956382011662053390
      [(0,0,1276100000004871356000002939910400000114708299999553867641999848548114799988168922070002229566478999908691628999848397978939984005768460),
       (0,1,-3442723000004576136400002054629060000173490666999880471897599971866306720003128968262001066221595199959973238979981346344436),
       (0,2,863588800000973992080000329228721000000190316999976902873899998150793898000662221397500053397740289990991235436),
       (0,3,157142732963209999889771392999970830308571432301449271430322208110285652580062514250818166141430870210431),
       (0,4,-96064285705079808653052911795102039736299063877908685089612283874127155093373392399183992883862),
       (0,5,363415306121892141544897624152002040819890049632664660102977550014708751836754747266),
       (0,7,-41649421999500208792645715118678897932736357454297505206254448),
       (0,8,117213077588276789435772676944130234862560837747053),
       (0,9,92818468379625935622057751147141072401),
       (0,10,2710605275452385825633880),
       (0,11,260217134988)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 17782794100387005
  · exact interval hbt hd hw 10000000000000 17782794100387005 6
      142856932501328571268769279285692801164071436853529621428264306558571425845075
      [(0,0,1928689000001832733035000808379827500208675008850047259455810010548246072002012444249200417254499060111647204522023859667833403052254333240162128101583),
       (0,1,-251738847500237060334000060445260750008888426540001352412641999508670541799636914479089934174166164000674231670001917826834840185018062866),
       (0,2,41342500500018740045100005444353250002941744988000902986156100036771664859965628919766993128463072500125610139760088188414097),
       (0,3,970246375001538119450000176117269999771628948699925239291739995490644072001995426073900190641039679977730951856),
       (0,4,-271869482500189408558500024873713549991602200624996826005162000005181828400064634119479996959697679),
       (0,5,12950555750007019035900001113376054999713850078999934089437500008273645579999818463405),
       (0,7,212147142860065579428571278760078571408155337142857783188),
       (0,8,-1117346955869302040815280030408163250737),
       (0,9,1530612291631020408161391),
       (0,10,-7288629786)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 17782794100387006 31622776601690117875 4
    1428571428984071428571361457142857140030000000000900
    [(0,0,338100000000202825000000068467000000016916200000002877910000000382753000000040661600000002849979999999889939),
     (0,1,-4780000000003346000000002697800000000743820000000138747000000022339800000003482919999999990478),
     (0,2,-971000000000147399999999997929999999998097000000000042499999998914949999999977454),
     (0,3,185714285712264285714284935571428572393314285714185519999999992431),
     (0,5,-2967346938774965306122449019),
     (0,6,43731778426)]
    (by omega) hhi (by decide +kernel)

private lemma small_14 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 14) ^ 7 = 1 + ((10 : ℤ) ^ 14 - 1) *
      (h + ((10 : ℤ) ^ 14 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000000010000000000000100000000000001000000000000010000000000000100000000000001
    10000000000000200000000000003000000000000040000000000000500000000000006
    7 1000000000000020000000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 3162
  · exact interval hbt hd hw 1 3162 4
      23648205929247005321275353895411847799772216723
      [(0,0,1743000337419857180006350238595516115400080449),
       (0,1,-19999458351236216551425793518895749097749831),
       (0,2,-531550813703049938912166572222662103217921472),
       (0,3,-2085854307506628354274813592303649714971555840),
       (0,5,422098075015386417661222058285660831122150),
       (0,6,-13604884429267594633652580223015147596),
       (0,7,39500051961769689917164500278583299),
       (0,8,22870554983803052415130475038432),
       (0,9,-2254935631317101019412022658),
       (0,10,-842401029802022567433914),
       (0,11,31574679718672316647),
       (0,12,-47912505908285255),
       (0,13,20990568521571),
       (0,14,15402045095),
       (0,15,-1359699),
       (0,16,1187)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 9999999
  · exact interval hbt hd hw 3163 9999999 5
      328088691028135933922524085484024529177591594365746679470136818404547
      [(0,0,-9918800991736120431615683455378041563701167636942351180461000410564978968364205813976),
       (0,1,2792091417764727394967586551612661990942886661343454394836348391025519664027493577),
       (0,2,1348769457646446168172101931234313138250233374948528316937128939085850292166490),
       (0,3,-150076484612778990917636424278655117297793438750381238276422571119545834951),
       (0,4,-2563717665053095319908167236792158344548578440209387457250880882304646),
       (0,6,2575836367813724505237179204978477413885419729131264699507740),
       (0,7,131547227930954875711188593966832057045835905977498073),
       (0,8,-30695870608600454876523495256377685853932594798),
       (0,9,1632551755957470677825149692630830234959),
       (0,10,165050545921578938841400699380724),
       (0,11,2874637736443889439140),
       (0,12,206000795640227565),
       (0,13,2071394161),
       (0,14,-18302)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 31622776601
  · exact interval hbt hd hw 10000000 31622776601 6
      393279210191920602668729415046744795757824553599943453013324991875676254738604923853
      [(0,0,-2376773682762594860733656163278604798978547991353305431599190497879640377743199890782489192570522124539514206267744031886131),
       (0,1,1091352509570350085954002608902087652785993856194199555351862004919477956877584030683878875100997910168310613802592071),
       (0,2,99122655596241754906989587992990000476214575923705234044339547795950910189208112758908147483746538818502183092),
       (0,3,6188839146268215919645943600005782133501624850578358724253066649710188416561785799803663106994920016053),
       (0,4,566574900275685033029265437696879949272044566524616342231743682791147936637634946027832907100196),
       (0,5,-52669853094415478472702089497446498836800042160497481691834009622911091692552303413089783),
       (0,7,276013540160518078102072019921722678653025850747137015487151728637712458),
       (0,8,-5546348968525493730344867837794636299968660677878484558702439),
       (0,9,193971556085995193805962953776379705662497623725220),
       (0,10,10344628335981690353756835998830175305726),
       (0,11,35107495817159188998163076985),
       (0,12,1540477759942815829),
       (0,13,14840769)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 99999999999999
  · exact interval hbt hd hw 31622776602 99999999999999 6
      358699761617113496337874722875126762125357376277663792922211733844420551730954006677
      [(0,0,-27359521970854018264636574391938634839654298606292150618473277759607026986250689546119673382811823216636336557259943972358436237347278864509669808),
       (0,1,-1201504718995370904880152532714312767697547408313216685835066447675051170209238919580839160345883582065252123407438324915134025325282705),
       (0,2,-22456202965402922201322818298055748043216912119625342713346720931580138352024075769995631586441503471364361329834051726851452),
       (0,3,-465325986288907782666546384073968068951407625431064929568349664165019911760377514427680304042921850220539255427980),
       (0,4,39708015830262669621503272262666392092097360708808387125396242892014739807125610887323115334068895850566),
       (0,5,-1804938136216630621307019738162276807595810580559939535815195003872668679357534255694805825719),
       (0,7,303151194340296950344505145515718576163555081509391620798178192359068),
       (0,8,-3828218793684413264717560770845675959445576467632566274),
       (0,9,-61273582702603156831913836097862826598998),
       (0,10,-232827786747992140792062995),
       (0,11,-444223847855)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 316227766016833980
  · exact interval hbt hd hw 100000000000000 316227766016833980 6
      142856994870332857130771832942856977047286571434987740077142832020835085714274188833
      [(0,0,1587737567500151733964725006781769932000179661242530004104968914200091264247732001758035945890035536342299500893636040584018551085425880235700909340401252182052191),
       (0,1,-20167019425001918526253000051314463550000790897975000011936639413999681563324169974199727072199528512310103000801955471800149331078362201435000221102),
       (0,2,327188275750015571486437500451446726500022297377676000673460650590002914259300399745133392437994825701627960010576939266600687524697377),
       (0,3,565688025000104317219125001131640740999829830417619994377464193699964806874501001519112298690014517842691799825087951780),
       (0,4,-19489599850001377550445250018610337759999377217128799975731982730000003543421770004989415634699975781776208),
       (0,5,93555054750005190755605000086001173799997820350490999949241254200000646404071999998487611741),
       (0,7,2818767857165303769678571306778607142855668938757142861691959),
       (0,8,-2244897972034938010204002624434693877436809),
       (0,9,3523781122448965292),
       (0,10,72886297012)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 316227766016833981 1000000000000020000000 5
    2244897959386535204081640897954081629669957448979629539965306122278935
    [(0,0,-139999999994971899999999446138999999945072399999997728627224999937864520999998609074729999970069470699999488975233999993092039919999928961202099999544373927),
     (0,1,309722000000008764682500000115248875000002770621000000184484160000001324784999999962284419999998423251259999966681849399999573321468),
     (0,2,954830000000078896800000003631705000000011032174999999315021299999979577016999999699986860000000053394300000162042533),
     (0,3,28699999999468372499999986122754999999781228349999998517641000000046839650000002447173899999968346102),
     (0,4,1142857143403662142857164401735714286360260464285730497194285713777531014285717587055),
     (0,6,-2757153061224374108673469388459312755102037267),
     (0,7,21865889200615524781341041),
     (0,8,3)]
    (by omega) hhi (by decide +kernel)

private lemma small_15 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 15) ^ 7 = 1 + ((10 : ℤ) ^ 15 - 1) *
      (h + ((10 : ℤ) ^ 15 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001
    1000000000000002000000000000003000000000000004000000000000005000000000000006
    7 31622776601683856565542 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 5623
  · exact interval hbt hd hw 1 5623 4
      84596216888590481437906518292720587185023308126173
      [(0,0,-1987999935795136164999473008587562118632865324966),
       (0,1,2266999818168656374740815091159753960129968044214),
       (0,2,-2630407809508419516325220479909960118726449354065),
       (0,3,-3443543707695126621913016585867020417198603435865),
       (0,5,320073747397198099429576949974620434896750605),
       (0,6,44704408020595030986139463909230453957282),
       (0,7,-4384165000161267697298485007339354830),
       (0,8,-1716083559269676662471186964748683),
       (0,9,-6762402286017185288964651114),
       (0,10,87114388376013583239134905),
       (0,11,8930841109606743289628),
       (0,12,512997997286234787),
       (0,13,-316626809824621),
       (0,14,-137794543790),
       (0,15,-23852856),
       (0,16,1489)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 31622776
  · exact interval hbt hd hw 5624 31622776 5
      27017253618388688893191204959916161424777386888240210531479352114245608656
      [(0,0,-806626772490114860340337805016390207588118980329115758597014092560676386955155105227096008),
       (0,1,-625130538470362238962052562128215231166815797171383935863018930897135821992142200078383),
       (0,2,97755704476405851495083748045946195639426226731832974746821918378536698219168521811),
       (0,3,-44805319998105307845763844371631707568229379660014476835056075190088351696474823),
       (0,4,10397801399602755486587865595435098029704406816683462188690530538616155979446),
       (0,6,-33159347235122075933155324731851211412181197255845063479294112694),
       (0,7,-648063712931100309196587499011214749838130412591556432398),
       (0,8,-70531743711251714682821647937530354732165484033970),
       (0,9,-243696400432892951266766604225004470578948),
       (0,10,52995746014589779565396991838209272),
       (0,11,1806991732526414283220684315),
       (0,12,68046001990499642286),
       (0,13,21443847108),
       (0,14,25319)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 177827941003
  · exact interval hbt hd hw 31622777 177827941003 6
      226827347862504359937270114388667398610845156297221070016244842989163506050860445019095529
      [(0,0,-439050289600048712370539708760502093232098967326113607381075831288551543348041178026735644027054092209628251861448341247689473006960),
       (0,1,243111230958175691378186659402670669583851656394097972621131434107243670794471772184937394339104441918935758675946813142043905),
       (0,2,-5605382136514718863280585783892609837059654600349436393328397709119737549981836518753645689611184457483558661726260498),
       (0,3,117297615859147619059865129550058312340350316975271519046859186364074555664324301107019685695267234890680168077),
       (0,4,198769471495781993367311020090272334577929891849663651117791345568590637797164236079947589317439690050),
       (0,5,332242558467846702460042019981857024533174475940532979955514685285105994742826294282168565220172),
       (0,7,28726011736205758645026388288729443700678209916927326209854491963702832392867),
       (0,8,81520015580837813588929185480710257304300050377709200498111365642),
       (0,9,406312275446862777801655710361628202287842292406088599),
       (0,10,6081416274446294902961143875176137760142373),
       (0,11,-29519583487280986514481799055212),
       (0,12,271956812780340899833),
       (0,13,-812735971)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 999999999999999
  · exact interval hbt hd hw 177827941004 999999999999999 6
      285714285053166122449008349537795918429259586979591700737700244898007119339142857144005786
      [(0,0,-1388267999999978389725999999850091948000000451752266000006246440228000018786057864000015083044955999977564415472000016619028356000178836254716000184984403590),
       (0,1,-33505899000000453974612000002012801770000001082148437999985045750367999967469473888000036039991470000117892630015999947906237215999783849044924),
       (0,2,91100576000001040130224000003428193509999999189023875999973057013971999980221666264000075922815038000058108730455999895098118622),
       (0,3,-106000000139251057000001217969942000003066673143999995191802127999980234476284000007906462192000039387903201999972974783868),
       (0,4,701676000000111057534142858074586760285715352542617428567203794734571424357404757714295679926018857139029992792),
       (0,5,2908951428571359173308714285344512312000000093480455428572745111249428570243705602285714538924204),
       (0,7,5830903460726034985416418299848396504681867072886300099468466472302225014),
       (0,8,-12494793676822627238650255943976259891957000086630570591876),
       (0,9,5830903775233735110370674851474802165767974),
       (0,10,-37127387397548931992622121757),
       (0,11,-6714889204336)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 5623413251903483774
  · exact interval hbt hd hw 1000000000000000 5623413251903483774 6
      142857010062882285713187325885928569916472509071434426466512214283401932774857142766351823
      [(0,0,1462873219500013992270313000062663711862500166643613748500381238677232000847110409264001634060867922003290887342820008197604325638016938220564006021496759638032011420639966519),
       (0,1,-1850268824250017630156439000047499487381500073707429152000111113500637999718741854943997680572036020995755246902534000773705931432013638067201724013097120808926),
       (0,2,2996046249000014367597009500041641577929000202731671548000610635691169000266913542741997691394776074995300703958791000977842564104006280272748057),
       (0,3,488287843750009296379137500009976786952999845728231782999489469227653999678467126478001382208967573001321016121011998400308343416),
       (0,4,-1754875176250012435674069000016883230948499943586470530499779030708975000003162674382000455026847869999778007591509),
       (0,5,843547758250004699622813000007843965557499980165958830999953726931881000059067191425999986040274791),
       (0,7,52902928571633107688642857030858976071428438544640000000040894614),
       (0,8,-1362244909627549887755094862058714285713241487),
       (0,9,-5102040496224214285714415874),
       (0,10,-2186588924589)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 5623413251903483775 31622776601683856565542 5
    224489795921554352040816336276382653060826889744897959688273938775509975916
    [(0,0,28000000000067508000000000741048000000007360080000000030471890750000083446216000000186899083000000401510676000000684601652000000924505862000000949636919000000606699254),
     (0,1,416696000000001186827250000001583471750000003770914000000024494239000000017135810999999948569375999999787759803999999552400714999999431213019),
     (0,2,126817000000001049062000000004808839000000001408081499999990801467999999972696534999999959856603000000002013895000000216263551),
     (0,3,-738000000000709482500000001848583500000002917459500000001987529999999993551841999999967549186000000042300372),
     (0,4,2714285714358340642857143143723928571429448313464285716419518142857136081138857142861561706),
     (0,6,-3711561224489780393316326530621746637755102036032),
     (0,7,-728862973923311224489796008),
     (0,8,4)]
    (by omega) hhi (by decide +kernel)

private lemma small_16 {h k : ℤ} (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ) ^ 16) ^ 7 = 1 + ((10 : ℤ) ^ 16 - 1) *
      (h + ((10 : ℤ) ^ 16 - 1) * h ^ 2 * k)) : False := by
  apply parameter hh hk he
    1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
    100000000000000020000000000000003000000000000000400000000000000050000000000000006
    7 1000000000000000200000000 (by decide +kernel)
  intro t hlo hhi hbt hd hw
  by_cases h1 : t ≤ 9999
  · exact interval hbt hd hw 1 9999 4
      275539918366182800292697957638915244599591352151757142
      [(0,0,4263000025213505596300014004632753790001890448854189),
       (0,1,286999975633192581199982460895597529997161495705248),
       (0,2,-2275999994015777203399992935714496299998555004137487),
       (0,3,-6153999998369194144671428069627365309999930252186379),
       (0,5,-784256324359586626821475921147376821846969076258),
       (0,6,-18370878806122617623673643207114288271494),
       (0,7,257512694877162282444944506486982906549),
       (0,8,-177214612962118698393813298454239935),
       (0,9,28361482302877719202204184960733),
       (0,10,-2914252446896694113249695689),
       (0,11,470692448943177414586),
       (0,12,-3510649819483178236),
       (0,13,1707614637841682),
       (0,14,-274572732505),
       (0,15,40458779),
       (0,16,-2)]
      hlo h1 (by decide +kernel)
  by_cases h2 : t ≤ 99999999
  · exact interval hbt hd hw 10000 99999999 5
      1227297478611261935039702972541651559709890505048976684353173576742973573537238
      [(0,0,18485796530150241780348890736462076140750544466238054276120453015539617068820070962957956954910828),
       (0,1,-215901533176614301380337501547991032414541041236089856825583038941502033564674576787906546123),
       (0,2,-150644673949603052691732442268539880594535740071625704776986573856950453637995527495539676),
       (0,3,-2272213785681525859129178723431791637937911933036964573796037887475626483855569058590),
       (0,4,-273031044428205536771163426952766231218501460382103422724827412865553713919724332),
       (0,6,-315280921357806641648009576444233962948695730547012759495525360954958),
       (0,7,-4194406037854202677515717721553542922482127316144795509445171),
       (0,8,31910521355545443541683203823308290819419751822822188),
       (0,9,-339264665891269361769840859186039336734161955),
       (0,10,-3720185879199429344905773800484478813),
       (0,11,-755008936061976476094241807),
       (0,12,-18448662954781980923),
       (0,13,2960656701708),
       (0,14,163128)]
      (by omega) h2 (by decide +kernel)
  by_cases h3 : t ≤ 999999999999
  · exact interval hbt hd hw 100000000 999999999999 6
      261553075192634521836283743091109891821770511124641409667931944353191234408694890550170309110101
      [(0,0,-1268394448791132637256275754510081421286874883024819866975176743984808673812933089896272544174694606488392450568975568008727938962724896818003),
       (0,1,-105799292837770323783082130032331832845018140680355279730617363521385105410673155896169946478810073232276070495013859389440329271323562),
       (0,2,-164080235019454017391596686108217522665594929373588127476766795288876909537450804421631619805958473224502165688331767918872647),
       (0,3,-192416082127628283922837723079762966624877053390143813656473382628155663398034386230484274300621259062221604400456626),
       (0,4,22559913539629738521405485736373631713222200633377319781143091065761357793602024157685670614971862324641388697),
       (0,5,-189756093110644166491089586750138976732435571569099483922122631537043980304946468143519845350708968518),
       (0,7,189358277683275463783942497185555837256148289663721770972555962425014894323146698),
       (0,8,4184420640109324725057987949410703499400884210135082723804230599360277),
       (0,9,833111199086610093193676333462941394689334403660161687950),
       (0,10,-712070860522281327084222795897925605166080974),
       (0,11,-1991352861536805040381630826728193),
       (0,12,7139887836985292467363),
       (0,13,-3003269179)]
      (by omega) h3 (by decide +kernel)
  by_cases h4 : t ≤ 9999999999999999
  · exact interval hbt hd hw 1000000000000 9999999999999999 6
      326530612064827300000000463787647346938883406321224489773667708861224490531063379591836737719910
      [(0,0,-12087074999999951524152999999968965560900000006097369390000010237175599000003119539861200000244967866289999959143007425000002076694254600002932922380220000308491948303),
       (0,1,-58522681000000078674688400000034671241990000001981615369999997485250253399999442070664960000059080699636000020162443680399999208849838239999640848276034),
       (0,2,15684401250000017722877550000005879789096999999895841439199999545191033919999964521695474000012599556095000001008510464709999826570822071),
       (0,3,3699999997677656894999997944701544999999468695364800000077094919980000033594447895999998810322638399999336447092190000044352337907),
       (0,4,1226110000000177540357071428728153941814285733470498267142850178608132285713547403797185714451084264154285708080327935),
       (0,5,6203320714285703299193857142850871789531428571537646723000000221885549285714266431216268571428970822824),
       (0,7,-3790087467216922274052488587495534985422270840903498542226578098075801750851067),
       (0,8,-62473968937774485630987036255999687630157983601686797167847099),
       (0,9,-24989587674144601832569762676309902124114946065),
       (0,10,-565240673519920803236746593699),
       (0,11,-53209122049499)]
      (by omega) h4 (by decide +kernel)
  by_cases h5 : t ≤ 99999999999999987500
  · exact interval hbt hd hw 10000000000000000 99999999999999987500 6
      20408144582801104081617165249984183671335991802438776336373155160204048955363392653061099924479
      [(0,0,206762802225000197796618442500088612743586500023580557701050005395820363080001198832638584000231307418395900046554328726150011577742114190002390296463706200303299668485240016113553060017),
       (0,1,-26132563870000024907125124000006718935612550001043820028440000157324966203999960543176853699967357954043689994024695653513000110205973049200192466404254880018481159867002),
       (0,2,4230087415750002031213426025000588674360050000285880489692000086066770662600003768676505579996746680604722999337461775912400013828997348320008863306981599),
       (0,3,68212703875000130627564037500013991702710999978256574960299992802459353549999546209144531000194936284650800018630769444379997741889009540),
       (0,4,-24703923622500017514063932250002379854639649999205009275444999688322289225000000444535609300006419947199689999686514496460),
       (0,5,1187778121214286376509214064285824957765027857114884254935142850614665432471429405090544159999980263126224),
       (0,7,244080765306410985271566326514787691180612243026894090000000057551857),
       (0,8,-2451166182403023853717201064961968075801747797194),
       (0,9,-72886292862893739067055577165),
       (0,10,-8329862561929)]
      (by omega) h5 (by decide +kernel)
  exact interval hbt hd hw 99999999999999987501 1000000000000000200000000 5
    12244897959137488316326530597209556122449039233172448979584274659795918367688668
    [(0,0,-1400000000001009820000000001110032000000001102533600000000456380627500000124952842000000027983463900000006013986440000001025750033000000138552773800000014235639810000000910274407),
     (0,1,-623812000000000177436525000000023604017500000005632634000000003678100300000000258929579999999923258880999999968234480199999993297673879999999146823662),
     (0,2,-19036900000000015744140000000007224245000000000213313449999999862234819999999959067905999999993982967300000000025791600000000324307569),
     (0,3,7140000000001063945500000000277340650000000043758825000000002977494999999999039585299999999512656010000000063414483),
     (0,4,-142857142868044692857142861443626428571429881485321428571749557699999999898366137142857149479164),
     (0,6,5554765306122446654407142857142999270663265306115291),
     (0,7,655976676387276785714285714420),
     (0,8,-6)]
    (by omega) hhi (by decide +kernel)

/-- Kernel-checked integer certificates for all sixteen small exponents. -/
theorem small {a : ℕ} {h k : ℤ} (ha : 0 < a) (hu : a < 17) (hh : 0 < h) (hk : 0 < k)
    (he : ((10 : ℤ)^a)^7 = 1 + ((10 : ℤ)^a-1)*(h+((10 : ℤ)^a-1)*h^2*k)) : False := by
  interval_cases a
  · exact small_1 hh hk he
  · exact small_2 hh hk he
  · exact small_3 hh hk he
  · exact small_4 hh hk he
  · exact small_5 hh hk he
  · exact small_6 hh hk he
  · exact small_7 hh hk he
  · exact small_8 hh hk he
  · exact small_9 hh hk he
  · exact small_10 hh hk he
  · exact small_11 hh hk he
  · exact small_12 hh hk he
  · exact small_13 hh hk he
  · exact small_14 hh hk he
  · exact small_15 hh hk he
  · exact small_16 hh hk he

end SevenSmall

namespace KaprekarLift

/-- A multiple of seven is impossible, with no restriction on the other
prime factors of the width. -/
theorem exclude_seven {m p s k : ℕ} (hm : 0 < m) (hp : p.Prime) (hk : 0 < k)
    (he : 10^m = 1 + p*s) (hc : p = 1+s*k) : ¬ 7 ∣ m := by
  rintro ⟨a,rfl⟩
  have ha : 0 < a := by omega
  have hb : 10 ≤ (10 : ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < 10) ha
  let Y := 10^a - 1
  have hy : 7 < Y := by unfold Y; omega
  have hid : 10^a = Y+1 := by unfold Y; omega
  rw [Nat.mul_comm 7, pow_mul, hid] at he
  obtain ⟨h,_,hh,hs,_,_⟩ := peel hy (by decide) hp hk he hc
  rw [hc, hs] at he
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at hi
  have heq : ((Y : ℤ)+1)^7 = 1+(Y : ℤ)*((h : ℤ)+(Y : ℤ)*h^2*k) := by
    rw [hi]
    ring
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  by_cases ha' : a < 17
  · have hi' : (Y : ℤ) = (10 : ℤ)^a-1 := by
      unfold Y
      simp [Nat.cast_sub (by omega : 1 ≤ (10 : ℕ)^a)]
    rw [hi', sub_add_cancel] at heq
    exact SevenSmall.small ha ha' hh' hk' heq
  · have hpow : (10 : ℕ)^17 ≤ 10^a := Nat.pow_le_pow_right (by decide) (by omega)
    have hl : (10 : ℤ)^16 ≤ (Y : ℤ) := by
      exact_mod_cast (show (10 : ℕ)^16 ≤ Y by unfold Y; omega)
    obtain ⟨t,ht,hu,hrel,hp',hw⟩ := SevenParam.params hl hh' hk' heq
    exact PackedPoly.large hl ht hu hrel hp' hw

/-- No Kaprekar prime has a decimal splitting width divisible by seven. -/
theorem no_seven {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h : ∃ q r : ℕ, r < 10^m ∧ p = q+r ∧ p^2 = q*10^m+r) : ¬7 ∣ m := by
  obtain ⟨s,k,_,hk,he,hc⟩ := Kaprekar.parameters hp hm h
  exact exclude_seven hm hp hk he hc

end KaprekarLift

namespace OMA.R_oeis_a350755_R1_H2_R1_H2_R1

/-- The width is a product of two distinct primes, both at least eleven. -/
def H1 : Prop :=
  ∀ r b p s k : ℕ, r.Prime → b.Prime → 11 ≤ r → r+2 ≤ b →
    let m := r*b
    m.minFac = r → ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m →
    p.Prime → 9 ∣ s → 9 < s → 0 < k → 10^m = 1+p*s → p = 1+s*k →
    8*p ≤ 9*10^m.totient → m ≤ 2*m.totient → ¬ 37182145 ∣ m → False

/-- At least three prime factors counted with multiplicity. The two smallest
are displayed separately, and the width is not a prime power. -/
def H2 : Prop :=
  ∀ r q c p s k : ℕ, r.Prime → q.Prime → 11 ≤ r → r ≤ q → q ≤ c →
    let m := r*(q*c)
    m.minFac = r → (q*c).minFac = q → ¬ IsPrimePow m →
    ¬ 2 ∣ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m →
    p.Prime → 9 ∣ s → 9 < s → 0 < k → 10^m = 1+p*s → p = 1+s*k →
    8*p ≤ 9*10^m.totient → m ≤ 2*m.totient → ¬ 37182145 ∣ m → False

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1_H2_R1.H2 := by
  intro first second m p s k hm hn hpow h2 h3 hp h9 hs hk he hc hb ht hx
  have h5 : ¬ 5 ∣ m := by
    rintro ⟨a,rfl⟩
    have hne : 5*a ≠ 5 := by intro e; exact hn (by rw [e]; exact Nat.prime_five)
    rw [Nat.mul_comm 5] at he
    exact KaprekarLift.no_fifth (by omega) hp hk he hc
  have h7 := KaprekarLift.exclude_seven (by omega : 0 < m) hp hk he hc
  obtain ⟨r,b,hr,hrb,hmr,rfl⟩ : ∃ r b : ℕ, r.Prime ∧ r ≤ b ∧ m.minFac = r ∧ m = r*b :=
    ⟨m.minFac, m / m.minFac, Nat.minFac_prime (by omega),
      Nat.minFac_le_div (by omega) hn, rfl, (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm⟩
  have hne : r ≠ b := by
    intro h
    exact hpow ((isPrimePow_nat_iff _).mpr ⟨r,2,hr,by decide,by rw [pow_two,h]⟩)
  have hn2 : ¬ 2 ∣ r := fun h => h2 (dvd_mul_of_dvd_left h b)
  have hb2 : ¬ 2 ∣ b := fun h => h2 (dvd_mul_of_dvd_right h r)
  have hn3 : ¬ 3 ∣ r := fun h => h3 (dvd_mul_of_dvd_left h b)
  have hn5 : ¬ 5 ∣ r := fun h => h5 (dvd_mul_of_dvd_left h b)
  have hn7 : ¬ 7 ∣ r := fun h => h7 (dvd_mul_of_dvd_left h b)
  have hrg : 11 ≤ r := by
    have nr3 : r ≠ 3 := by intro e; rw [e] at hn3; exact hn3 (by decide)
    have nr5 : r ≠ 5 := by intro e; rw [e] at hn5; exact hn5 (by decide)
    have nr7 : r ≠ 7 := by intro e; rw [e] at hn7; exact hn7 (by decide)
    have nr9 : r ≠ 9 := by intro e; rw [e] at hn3; exact hn3 (by decide)
    have := hr.two_le
    omega
  by_cases hb' : b.Prime
  · exact first r b p s k hr hb' hrg (by omega) hmr h2 h3 h5 h7 hp h9 hs hk he hc hb ht hx
  obtain ⟨q,c,hq,hqc,hbq,rfl⟩ : ∃ q c : ℕ, q.Prime ∧ q ≤ c ∧ b.minFac = q ∧ b = q*c :=
    ⟨b.minFac, b / b.minFac, Nat.minFac_prime (by omega),
      Nat.minFac_le_div (by omega) hb', rfl, (Nat.mul_div_cancel' (Nat.minFac_dvd b)).symm⟩
  have hrq : r ≤ q := by
    rw [← hmr]
    exact Nat.minFac_le_of_dvd hq.two_le (dvd_mul_of_dvd_right (dvd_mul_right q c) r)
  exact second r q c p s k hr hq hrg hrq hqc hmr hbq hpow h2 h3 h5 h7 hp h9 hs hk he hc hb ht hx

end OMA.R_oeis_a350755_R1_H2_R1_H2_R1
