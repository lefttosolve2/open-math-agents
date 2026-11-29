import OMAStatements.S_oeis_a375457
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The coefficient asymptotic for OEIS A375457

The defining diagonal splits at degree n/2. At most one factor can contribute
a degree larger than this cutoff. After normalizing by n^n, the large terms
approximate a convolution with an explicitly invertible kernel. Choosing the
leading coefficient of that kernel as a pivot cancels the unknown in the error.
An effective bound closes induction, starting from independently verifiable
integer diagonals through degree 305.

Paul D. Hanna defined the sequence and Václav Kotesovec conjectured the limit.
-/

section

open Finset

namespace OMA.A375457Bound

noncomputable def clippedMoment (k : ℕ) (q a b c : ℝ) (j : ℕ) : ℝ :=
  if k ≤ j then (a*(j:ℝ)^2+b*j+c)*q^j else 0

private theorem moment_bound (k N : ℕ) {q a b c A B C : ℝ} (hq : 0 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (difference : ∀ x : ℝ, (A*x^2+B*x+C)-q*(A*(x+1)^2+B*(x+1)+C)=a*x^2+b*x+c) :
    ∑ j ∈ range N, clippedMoment k q a b c j ≤ (A*(k:ℝ)^2+B*k+C)*q^k := by
  let T (j : ℕ) : ℝ := (A*(j:ℝ)^2+B*j+C)*q^j
  have hdiff (j : ℕ) : (a*(j:ℝ)^2+b*j+c)*q^j = T j-T (j+1) := by
    simp only [T,Nat.cast_add,Nat.cast_one,pow_succ q]
    rw [← difference (j:ℝ)]
    ring
  have he (j : ℕ) : clippedMoment k q a b c j = T (max k j)-T (max k (j+1)) := by
    by_cases hj : k ≤ j
    · simpa [clippedMoment,hj,max_eq_right hj,max_eq_right (Nat.le_succ_of_le hj)] using hdiff j
    · simp [clippedMoment,hj,max_eq_left (by omega : j ≤ k),max_eq_left (by omega : j+1 ≤ k)]
  have ht (s : ℕ) : (∑ j ∈ range s, clippedMoment k q a b c j) + T (max k s) = T k := by
    induction s with
    | zero => simp
    | succ s ih => rw [sum_range_succ,he]; linarith
  have hp : 0 ≤ T (max k N) := by dsimp [T]; positivity
  exact (le_add_of_nonneg_right hp).trans_eq (ht N)

noncomputable def envelope (j : ℕ) : ℝ :=
  clippedMoment 3 (3/8) 0 0 252 j + clippedMoment 2 (3/8) (2475/284) 0 (99/4) j +
  clippedMoment 17 (5/8) (33/4) 0 (3*(42+33/8)) j + clippedMoment 17 (3/8) 0 (33/2) 0 j

theorem envelope_nonneg (j : ℕ) : 0 ≤ envelope j := by
  unfold envelope clippedMoment
  split_ifs <;> positivity

theorem envelope_sum_le (n : ℕ) : ∑ j ∈ range n, envelope j ≤ 45 := by
  have h₁ := moment_bound 3 n (q:=(3/8:ℝ)) (a:=0) (b:=0) (c:=252)
    (A:=0) (B:=0) (C:=2016/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x => by ring)
  have h₂ := moment_bound 2 n (q:=(3/8:ℝ)) (a:=2475/284) (b:=0) (c:=99/4)
    (A:=990/71) (B:=1188/71) (C:=20592/355) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun x => by ring)
  have h₃ := moment_bound 17 n (q:=(5/8:ℝ)) (a:=33/4) (b:=0) (c:=3*(42+33/8))
    (A:=22) (B:=220/3) (C:=4751/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x => by ring)
  have h₄ := moment_bound 17 n (q:=(3/8:ℝ)) (a:=0) (b:=33/2) (c:=0)
    (A:=0) (B:=132/5) (C:=396/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x => by ring)
  simp only [envelope,sum_add_distrib]
  norm_num at h₁ h₂ h₃ h₄
  linarith

end OMA.A375457Bound

end

section

open Finset

namespace OMA.A375457Bound

theorem quantitative_row_error (m : ℕ) (n ρ S : ℝ) (b H Q : ℕ → ℝ)
    (hn : 0 < n) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hscale : n*(1-ρ) ≤ 150/299)
    (hsmall : n*|S| ≤ 3) (hb : ∀ i < m, |b i| ≤ 3)
    (row : ρ = ρ*S + ∑ d ∈ range (m+1), b (m-d)*Q d)
    (pivot : Q 0 = H 0)
    (entry : ∀ d ∈ range (m+1), 0 < d → n*|Q d-H d| * 3 ≤ envelope (d+1)) :
    |(∑ d ∈ range (m+1), H d * b (m-d))-1| ≤ 49/n := by
  let D (d : ℕ) := b (m-d)*(H d-Q d)
  have hD (d : ℕ) (hd : d ∈ range (m+1)) : n*|D d| ≤ envelope (d+1) := by
    by_cases hz : d=0
    · subst d
      simpa [D,pivot] using envelope_nonneg 1
    · have he := entry d hd (Nat.pos_of_ne_zero hz)
      have hd' : d ≤ m := by simpa using hd
      have hb' := hb (m-d) (by omega)
      dsimp only [D]
      rw [abs_mul,abs_sub_comm (H d),show n*(|b (m-d)| * |Q d-H d|) = (n*|Q d-H d|)*|b (m-d)| by ring]
      exact (mul_le_mul_of_nonneg_left hb' (mul_nonneg hn.le (abs_nonneg _))).trans he
  have hnorm : n*|∑ d ∈ range (m+1), D d| ≤ 45 := calc
    _ ≤ n*(∑ d ∈ range (m+1), |D d|) := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hn.le
    _ = ∑ d ∈ range (m+1), n*|D d| := mul_sum ..
    _ ≤ ∑ d ∈ range (m+1), envelope (d+1) := sum_le_sum hD
    _ ≤ 45 := by
      have hsum := envelope_sum_le (m+1+1)
      rw [sum_range_succ' envelope] at hsum
      linarith [envelope_nonneg 0]
  have hexact : (∑ d ∈ range (m+1), H d*b (m-d))-1 = (∑ d ∈ range (m+1), D d) + (ρ-1) - ρ*S := by
    have hs : (∑ d ∈ range (m+1), H d*b (m-d)) =
        (∑ d ∈ range (m+1), D d) + ∑ d ∈ range (m+1), b (m-d)*Q d := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [D]
      ring
    linarith only [row,hs]
  have hS : n*|ρ*S| ≤ 3 := by
    rw [abs_mul,abs_of_nonneg hρ]
    apply (mul_le_mul_of_nonneg_left _ hn.le).trans hsmall
    simpa using mul_le_mul_of_nonneg_right hρ1 (abs_nonneg S)
  rw [hexact]
  apply (le_div_iff₀ hn).mpr
  rw [mul_comm]
  calc
    _ ≤ n*((|∑ d ∈ range (m+1), D d|+|ρ-1|)+|ρ*S|) := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 49 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hρ1)]
      linarith only [hnorm,hscale,hS]

end OMA.A375457Bound

end

section

open Finset PowerSeries

namespace OMA.Giant375457

noncomputable def scaledSeries (a : ℕ → ℝ) (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun i => a i / (n:ℝ)^i)

noncomputable def smallSeries (a : ℕ → ℝ) (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun i => if i ≤ n/2 then a i / (n:ℝ)^i else 0)

noncomputable def prefixSum (F : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, coeff i F

private theorem prefix_geom (F : PowerSeries ℝ) (m : ℕ) :
    prefixSum F (m+1) = coeff m (F * PowerSeries.mk (fun _ => (1:ℝ))) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [prefixSum]

theorem prefix_product (F G : PowerSeries ℝ) (m : ℕ) :
    prefixSum (F*G) (m+1) = ∑ d ∈ range (m+1), prefixSum F (d+1) * coeff (m-d) G := by
  rw [prefix_geom, mul_right_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [prefix_geom]

private theorem linear_power {R : Type*} [CommRing R] (u v : R) (m : ℕ) :
    ∃ w : R, (u+v)^(m+1)=u^(m+1)+(m+1:R)*u^m*v+v^2*w := by
  induction m with
  | zero => exact ⟨0,by push_cast; ring⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(m+1:R)*u^m + w*(u+v), ?_⟩
    rw [pow_succ (u+v) (m+1), hw]
    push_cast
    ring

theorem giant_diagonal (a : ℕ → ℝ) (m : ℕ) :
    prefixSum ((scaledSeries a (m+1))^(m+1)) (m+1) =
      prefixSum ((smallSeries a (m+1))^(m+1)) (m+1) +
      ((m:ℝ)+1) * ∑ d ∈ range (m+1),
        prefixSum ((smallSeries a (m+1))^m) (d+1) *
          (if (m+1)/2 < m-d then a (m-d) / ((m:ℝ)+1)^(m-d) else 0) := by
  let U := smallSeries a (m+1)
  let V := scaledSeries a (m+1)-U
  have hv (i : ℕ) : coeff i V =
      if (m+1)/2 < i then a i / ((m:ℝ)+1)^i else 0 := by
    by_cases hi : i ≤ (m+1)/2
    · simp [V,U,scaledSeries,smallSeries,hi,not_lt.mpr hi]
    · simp [V,U,scaledSeries,smallSeries,hi,lt_of_not_ge hi]
  have hdiv : (X : PowerSeries ℝ)^((m+1)/2+1) ∣ V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [hv,if_neg (by omega)]
  obtain ⟨Z,hZ⟩ := hdiv
  obtain ⟨W,hW⟩ := linear_power U V m
  have hvan (i : ℕ) (hi : i ≤ m) : coeff i (V^2*W) = 0 := by
    rw [hZ,mul_pow,← pow_mul,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]
  have eq : scaledSeries a (m+1) = U+V := by dsimp [V]; ring
  change prefixSum ((scaledSeries a (m+1))^(m+1)) (m+1) =
    prefixSum (U^(m+1)) (m+1) + _
  rw [eq,hW]
  have hscalar : (m+1 : PowerSeries ℝ) = C ((m:ℝ)+1) := by simp
  rw [hscalar,mul_assoc]
  have hprefix : prefixSum (U^(m+1)+C ((m:ℝ)+1)*(U^m*V)+V^2*W) (m+1) =
      prefixSum (U^(m+1)) (m+1)+((m:ℝ)+1)*prefixSum (U^m*V) (m+1) := by
    unfold prefixSum
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [map_add,map_add,coeff_C_mul,hvan i (by simpa using hi),add_zero]
  rw [hprefix,prefix_product]
  simp only [hv]
  rfl

theorem diagonal_initial (a : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → prefixSum ((scaledSeries a n)^n) n = n) :
    a 0 = 1 ∧ a 1 = 1 := by
  have hzero := h 1 (by decide)
  have hone := h 2 (by decide)
  simp [prefixSum,scaledSeries] at hzero
  norm_num [prefixSum,scaledSeries,pow_two,sum_range_succ,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,hzero] at hone
  exact ⟨hzero,by linarith⟩

end OMA.Giant375457

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Giant375457

noncomputable def magnitude (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun i => |coeff i F|

noncomputable def mass (F : PowerSeries ℝ) (n : ℕ) : ℝ := prefixSum (magnitude F) n

theorem mass_eq (F : PowerSeries ℝ) (n : ℕ) :
    mass F n = ∑ i ∈ range n, |coeff i F| := by simp [mass,prefixSum,magnitude]

theorem mass_nonneg (F : PowerSeries ℝ) (n : ℕ) : 0 ≤ mass F n := by
  rw [mass_eq]
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem mass_mono (F : PowerSeries ℝ) {n m : ℕ} (h : n ≤ m) : mass F n ≤ mass F m := by
  simp only [mass_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem abs_prefix_le_mass (F : PowerSeries ℝ) (n : ℕ) : |prefixSum F n| ≤ mass F n := by
  rw [mass_eq]
  exact Finset.abs_sum_le_sum_abs _ _

theorem mass_mul (F G : PowerSeries ℝ) (n : ℕ) :
    mass (F*G) n ≤ mass F n * mass G n := by
  cases n with
  | zero => simp [mass_eq]
  | succ m =>
    have hcoeff (i : ℕ) : |coeff i (F*G)| ≤ coeff i (magnitude F*magnitude G) := by
      rw [coeff_mul,coeff_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp only [magnitude,coeff_mk,abs_mul,le_refl]
    calc
      _ ≤ prefixSum (magnitude F*magnitude G) (m+1) := by
        rw [mass_eq]
        exact sum_le_sum fun i _ => hcoeff i
      _ = ∑ d ∈ range (m+1), mass F (d+1)*|coeff (m-d) G| := by
        rw [prefix_product]
        simp [mass,magnitude]
      _ ≤ ∑ d ∈ range (m+1), mass F (m+1)*|coeff (m-d) G| := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_right (mass_mono F (by simpa using hd)) (abs_nonneg _)
      _ = _ := by
        rw [← mul_sum,mass_eq G]
        congr 1
        simpa using sum_range_reflect (fun i => |coeff i G|) (m+1)

theorem mass_one (n : ℕ) : mass (1 : PowerSeries ℝ) n ≤ 1 := by
  cases n with
  | zero => simp [mass_eq]
  | succ n => simp [mass_eq,coeff_one,sum_range_succ']

theorem mass_pow (F : PowerSeries ℝ) (n k : ℕ) : mass (F^k) n ≤ (mass F n)^k := by
  induction k with
  | zero => simpa using mass_one n
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul _ _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg F n))

theorem mass_add (F G : PowerSeries ℝ) (n : ℕ) : mass (F+G) n ≤ mass F n+mass G n := by
  rw [mass_eq,mass_eq,mass_eq,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_add]; exact abs_add_le _ _

theorem mass_pow_difference (F G : PowerSeries ℝ) {W : ℝ} (hW : 0 ≤ W)
    (n k : ℕ) (hF : mass F n ≤ W) (hG : mass G n ≤ W) :
    mass (F^(k+1)-G^(k+1)) n ≤ (k+1:ℝ) * mass (F-G) n * W^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : F^(k+1+1)-G^(k+1+1) =
        (F^(k+1)-G^(k+1))*F + G^(k+1)*(F-G) := by ring
    calc
      _ ≤ mass ((F^(k+1)-G^(k+1))*F) n + mass (G^(k+1)*(F-G)) n := by
        rw [eq]; exact mass_add _ _ _
      _ ≤ mass (F^(k+1)-G^(k+1)) n * mass F n + mass (G^(k+1)) n * mass (F-G) n :=
        add_le_add (mass_mul ..) (mass_mul ..)
      _ ≤ ((k+1:ℝ) * mass (F-G) n * W^k)*W + W^(k+1)*mass (F-G) n := by
        apply add_le_add
        · exact mul_le_mul ih hF (mass_nonneg ..)
            (mul_nonneg (mul_nonneg (by positivity) (mass_nonneg ..)) (pow_nonneg hW _))
        · exact mul_le_mul_of_nonneg_right ((mass_pow ..).trans
            (pow_le_pow_left₀ (mass_nonneg G n) hG _)) (mass_nonneg ..)
      _ = _ := by push_cast; ring

theorem prefix_power_estimates (F G : PowerSeries ℝ) {W δ E : ℝ}
    (t k : ℕ) (hW : 0 ≤ W) (hG : mass G t + δ ≤ W)
    (hdiff : mass (F-G) t ≤ δ) (hpow : ∀ r ≤ k, W^r ≤ E) :
    |prefixSum (F^k) t| ≤ E ∧
      |prefixSum (F^k) t-prefixSum (G^k) t| ≤ (k:ℝ)*δ*E := by
  have hF : mass F t ≤ W := by
    have h := mass_add (F-G) G t
    rw [sub_add_cancel] at h
    linarith
  have hδ := (mass_nonneg (F-G) t).trans hdiff
  have hG' : mass G t ≤ W := by linarith
  constructor
  · exact (abs_prefix_le_mass ..).trans <| (mass_pow ..).trans <|
      (pow_le_pow_left₀ (mass_nonneg ..) hF k).trans (hpow k le_rfl)
  · cases k with
    | zero => simp
    | succ k =>
      have heq : prefixSum (F^(k+1)) t-prefixSum (G^(k+1)) t =
          prefixSum (F^(k+1)-G^(k+1)) t := by simp [prefixSum,sum_sub_distrib]
      rw [heq,Nat.cast_succ]
      exact (abs_prefix_le_mass ..).trans <|
        (mass_pow_difference F G hW t k hF hG').trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity)) (hpow k (by omega))
            (pow_nonneg hW k) (mul_nonneg (by positivity) hδ)

end OMA.Giant375457

end

section

open Finset Filter Topology PowerSeries
namespace OMA.Giant375457

noncomputable def singletonSeries (n : ℕ) : PowerSeries ℝ :=
  1+C (1/(n:ℝ))*X

theorem coeff_singleton (i n : ℕ) : coeff i (singletonSeries n) =
    (if i=0 then 1 else 0)+(if i=1 then 1/(n:ℝ) else 0) := by
  rw [singletonSeries,map_add,coeff_one,coeff_C_mul,coeff_X]
  split_ifs <;> simp_all

theorem mass_singleton (n t : ℕ) : mass (singletonSeries n) t ≤ 1+1/(n:ℝ) := by
  rw [mass_eq]
  simp_rw [coeff_singleton]
  have hpos (i : ℕ) : (0:ℝ) ≤ (if i=0 then 1 else 0)+(if i=1 then 1/(n:ℝ) else 0) := by
    split_ifs <;> positivity
  simp_rw [abs_of_nonneg (hpos _)]
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_range]
  have h : (0:ℝ) ≤ 1/n := by positivity
  split_ifs <;> linarith

noncomputable def quadraticMass : ℝ := ∑' i : ℕ, (i:ℝ)^2*(1/2:ℝ)^i

theorem quadraticMass_nonneg : 0 ≤ quadraticMass := tsum_nonneg fun i => by positivity

theorem small_difference {a : ℕ → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hn : 2 ≤ n) (h0 : a 0=1) (h1 : a 1=1)
    (hb : ∀ i ≤ n/2, |a i| ≤ B*(i:ℝ)^i) (t : ℕ) :
    mass (smallSeries a n-singletonSeries n) t ≤ 4*B*quadraticMass/(n:ℝ)^2 := by
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0< n by omega)
  let g (i : ℕ) : ℝ := (i:ℝ)^2*(1/2:ℝ)^i
  have hg : Summable g := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2:ℝ)‖<1)
  have hbnd (i : ℕ) :
      |coeff i (smallSeries a n-singletonSeries n)| ≤ (4*B/(n:ℝ)^2)*g i := by
    rw [map_sub,smallSeries,coeff_mk,coeff_singleton]
    rcases i with _ | _ | i
    · simp [h0,g]
    · simp [h1,show 1≤ n/2 by omega,g]
      positivity
    · by_cases hi : i+2≤ n/2
      · simp only [if_pos hi, Nat.succ_ne_zero, Nat.succ.injEq,
          if_false,add_zero,sub_zero]
        rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(i+2))]
        have hrat : ((i+2:ℕ):ℝ)/(n:ℝ) ≤ 1/2 := by
          apply (div_le_iff₀ hnp).mpr
          have ht : (2:ℝ)*((i+2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(i+2)≤ n by omega)
          linarith
        calc
          _ ≤ (B*((i+2:ℕ):ℝ)^(i+2))/(n:ℝ)^(i+2) :=
            div_le_div_of_nonneg_right (hb _ hi) (by positivity)
          _ = (B*((i+2:ℕ):ℝ)^2/(n:ℝ)^2) * (((i+2:ℕ):ℝ)/(n:ℝ))^i := by
            rw [div_pow,pow_add,pow_add]; ring
          _ ≤ (B*((i+2:ℕ):ℝ)^2/(n:ℝ)^2) * (1/2:ℝ)^i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat _) (by positivity)
          _ = _ := by dsimp [g]; rw [pow_add]; ring
      · simp [hi,g]; positivity
  rw [mass_eq]
  calc
    _ ≤ ∑ i ∈ range t, (4*B/(n:ℝ)^2)*g i := sum_le_sum fun i _ => hbnd i
    _ = (4*B/(n:ℝ)^2)*∑ i ∈ range t, g i := (mul_sum ..).symm
    _ ≤ (4*B/(n:ℝ)^2)*quadraticMass :=
      mul_le_mul_of_nonneg_left (hg.sum_le_tsum (range t) (fun i _ => by dsimp [g]; positivity))
        (by positivity)
    _ = _ := by ring

theorem small_power_base {n k : ℕ} (hn : 0< n) (hk : k ≤ n) {C : ℝ} (hC : 0≤ C) :
    (1+1/(n:ℝ)+C/(n:ℝ)^2)^k ≤ Real.exp (1+C) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1+1/(n:ℝ)+C/(n:ℝ)^2 ≤ 1+(1+C)/(n:ℝ) := by
    field_simp
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hnp)]
  have he := (Real.add_one_le_exp ((1+C)/(n:ℝ)))
  calc
    _ ≤ (1+1/(n:ℝ)+C/(n:ℝ)^2)^n := pow_le_pow_right₀
      (by linarith [show (0:ℝ) ≤ 1/n by positivity,show 0 ≤ C/(n:ℝ)^2 by positivity]) hk
    _ ≤ (Real.exp ((1+C)/(n:ℝ)))^n :=
      pow_le_pow_left₀ (by positivity) (hx.trans (by simpa [add_comm] using he)) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem small_mass_and_approximation {a : ℕ → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hn : 2 ≤ n) (h0 : a 0=1) (h1 : a 1=1)
    (hb : ∀ i ≤ n/2, |a i| ≤ B*(i:ℝ)^i) (t k : ℕ) (hk : k ≤ n) :
    let C := 4*B*quadraticMass
    |prefixSum ((smallSeries a n)^k) t| ≤ Real.exp (1+C) ∧
    |prefixSum ((smallSeries a n)^k) t - prefixSum ((singletonSeries n)^k) t| ≤
      C*Real.exp (1+C)/(n:ℝ) := by
  dsimp only
  let C := 4*B*quadraticMass
  let W := 1+1/(n:ℝ)+C/(n:ℝ)^2
  have hC : 0 ≤ C := mul_nonneg (by positivity) quadraticMass_nonneg
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hd := small_difference hB hn h0 h1 hb t
  have hm : mass (smallSeries a n) t ≤ W := by
    have hdec := mass_add (smallSeries a n-singletonSeries n) (singletonSeries n) t
    rw [sub_add_cancel] at hdec
    dsimp [W]
    linarith only [hdec, hd, mass_singleton n t]
  have hg : mass (singletonSeries n) t ≤ W :=
    (mass_singleton n t).trans (le_add_of_nonneg_right (by positivity))
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0< n by omega)
  constructor
  · exact (abs_prefix_le_mass ..).trans <| (mass_pow ..).trans <|
      (pow_le_pow_left₀ (mass_nonneg ..) hm k).trans (small_power_base (by omega) hk hC)
  · cases k with
    | zero =>
      simp only [pow_zero,sub_self,abs_zero]
      change 0 ≤ C*Real.exp (1+C)/(n:ℝ)
      positivity
    | succ k =>
      have hp := mass_pow_difference (smallSeries a n) (singletonSeries n) hW t k hm hg
      have hpre : prefixSum ((smallSeries a n)^(k+1)) t - prefixSum ((singletonSeries n)^(k+1)) t =
          prefixSum ((smallSeries a n)^(k+1)-(singletonSeries n)^(k+1)) t := by
        simp [prefixSum,sum_sub_distrib]
      rw [hpre]
      apply (abs_prefix_le_mass ..).trans (hp.trans _)
      calc
        _ ≤ ((n:ℝ)*(C/(n:ℝ)^2)) * Real.exp (1+C) := by
          apply mul_le_mul _ (small_power_base (by omega) (by omega : k≤ n) hC) (pow_nonneg hW _)
            (by positivity)
          apply mul_le_mul _ hd (mass_nonneg ..) (by positivity)
          exact_mod_cast hk
        _ = _ := by field_simp; rfl

end OMA.Giant375457

end

section

open Finset PowerSeries

namespace OMA.Giant375457

private theorem cubic_tail (t : ℕ) :
    (∑ i ∈ range t, ((i:ℝ)+3)^3 * (1/2:ℝ)^i) ≤ 188 := by
  let P (x : ℝ) := 2*x^3 + 6*x^2 + 18*x + 26
  have ht (k : ℕ) : (∑ i ∈ range k, ((i:ℝ)+3)^3*(1/2:ℝ)^i) +
      P ((k:ℝ)+3)*(1/2:ℝ)^k = 188 := by
    induction k with
    | zero => norm_num [P]
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ, pow_succ (1/2:ℝ)]
      calc
        _ = (∑ i ∈ range k, ((i:ℝ)+3)^3*(1/2:ℝ)^i) +
              P ((k:ℝ)+3)*(1/2:ℝ)^k := by dsimp [P]; ring
        _ = _ := ih
  have hp : 0 ≤ P ((t:ℝ)+3)*(1/2:ℝ)^t := by dsimp [P]; positivity
  linarith [ht t]

/-- Uniform small-degree mass when all earlier normalized coefficients have modulus at most 3. -/
theorem small_difference_sharp {a : ℕ → ℝ} {n : ℕ} (hn : 300 ≤ n)
    (h0 : a 0 = 1) (h1 : a 1 = 1)
    (hb : ∀ i ≤ n/2, |a i| ≤ 3*(i:ℝ)^i) (t : ℕ) :
    mass (smallSeries a n-singletonSeries n) t ≤ 14/(n:ℝ)^2 := by
  let F := smallSeries a n-singletonSeries n
  have hnr : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have h0' : coeff 0 F = 0 := by
    rw [show F = smallSeries a n-singletonSeries n from rfl, map_sub, smallSeries, coeff_mk, coeff_singleton]
    simp [h0]
  have h1' : coeff 1 F = 0 := by
    simp [F, smallSeries, coeff_singleton, h1, show 1 ≤ n/2 by omega]
  have htwo : |coeff 2 F| ≤ 12/(n:ℝ)^2 := by
    have he : coeff 2 F = a 2/(n:ℝ)^2 := by
      simp [F, smallSeries, coeff_singleton, show 2 ≤ n/2 by omega]
    rw [he, abs_div, abs_of_nonneg (by positivity : 0≤(n:ℝ)^2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := hb 2 (by omega)
    norm_num at hh
    exact hh
  have later (i : ℕ) : |coeff (3+i) F| ≤
      (3/(n:ℝ)^3) * (((i:ℝ)+3)^3 * (1/2:ℝ)^i) := by
    have ha : 3+i ≠ 0 := by omega
    have hb1 : 3+i ≠ 1 := by omega
    simp only [F, map_sub, smallSeries, coeff_mk, coeff_singleton, if_neg ha, if_neg hb1,
      add_zero, sub_zero]
    split_ifs with hi
    · rw [abs_div, abs_of_nonneg (by positivity : 0≤(n:ℝ)^(3+i))]
      have hratio : ((3+i:ℕ):ℝ)/(n:ℝ) ≤ 1/2 := by
        apply (div_le_iff₀ hpos).2
        have : (2:ℝ)*((3+i:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(3+i)≤ n by omega)
        linarith
      calc
        _ ≤ 3*((3+i:ℕ):ℝ)^(3+i)/(n:ℝ)^(3+i) :=
          div_le_div_of_nonneg_right (hb _ hi) (by positivity)
        _ = (3/(n:ℝ)^3)*((3+i:ℕ):ℝ)^3*(((3+i:ℕ):ℝ)/(n:ℝ))^i := by
          rw [div_pow, pow_add, pow_add]; ring
        _ ≤ (3/(n:ℝ)^3)*((3+i:ℕ):ℝ)^3*(1/2:ℝ)^i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio i) (by positivity)
        _ = _ := by push_cast; ring
    · rw [abs_zero]
      positivity
  apply (mass_mono F (show t ≤ 3+t by omega)).trans
  rw [mass_eq, sum_range_add]
  have front : (∑ i ∈ range 3, |coeff i F|) ≤ 12/(n:ℝ)^2 := by
    simpa [sum_range_succ, h0', h1'] using htwo
  have back : (∑ i ∈ range t, |coeff (3+i) F|) ≤ (3/(n:ℝ)^3)*188 := by
    calc
      _ ≤ ∑ i ∈ range t, (3/(n:ℝ)^3)*(((i:ℝ)+3)^3*(1/2:ℝ)^i) :=
        sum_le_sum (fun i _ => later i)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (cubic_tail t) (by positivity)
  apply (add_le_add front back).trans
  field_simp <;> nlinarith

private theorem small_power_sharp {n k : ℕ} (hn : 300 ≤ n) (hk : k ≤ n) :
    (1+1/(n:ℝ)+14/(n:ℝ)^2)^k ≤ 3 := by
  have hnr : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hle : 1+1/(n:ℝ)+14/(n:ℝ)^2 ≤ 1+(21/20)/(n:ℝ) := by
    field_simp <;> nlinarith
  have he : 1+(21/20)/(n:ℝ) ≤ Real.exp ((21/20)/(n:ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp ((21/20)/(n:ℝ))
  have hr : Real.exp (1/20) ≤ 20/19 := by
    convert Real.exp_bound_div_one_sub_of_interval (x:=(1/20:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num
  calc
    _ ≤ (1+1/(n:ℝ)+14/(n:ℝ)^2)^n := pow_le_pow_right₀ (by
      linarith only [show (0:ℝ) ≤ 1/(n:ℝ) by positivity, show (0:ℝ) ≤ 14/(n:ℝ)^2 by positivity]) hk
    _ ≤ (Real.exp ((21/20)/(n:ℝ)))^n := pow_le_pow_left₀ (by positivity) (hle.trans he) n
    _ = Real.exp (1+1/20) := by rw [← Real.exp_nat_mul]; congr 1; field_simp <;> ring
    _ = Real.exp 1 * Real.exp (1/20) := Real.exp_add ..
    _ ≤ (11/4:ℝ)*(20/19) := mul_le_mul (by linarith [Real.exp_one_lt_d9]) hr (Real.exp_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem small_prefix_sharp {a : ℕ → ℝ} {n : ℕ} (hn : 300 ≤ n)
    (h0 : a 0 = 1) (h1 : a 1 = 1) (hb : ∀ i ≤ n/2, |a i| ≤ 3*(i:ℝ)^i)
    (t k : ℕ) (hk : k ≤ n) :
    |prefixSum ((smallSeries a n)^k) t| ≤ 3 ∧
    |prefixSum ((smallSeries a n)^k) t - prefixSum ((singletonSeries n)^k) t| ≤ 42/(n:ℝ) := by
  have hnr : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have h := prefix_power_estimates (smallSeries a n) (singletonSeries n)
    (W:=1+1/(n:ℝ)+14/(n:ℝ)^2) (δ:=14/(n:ℝ)^2) (E:=3) t k (by positivity)
    (by linarith only [mass_singleton n t]) (small_difference_sharp hn h0 h1 hb t)
    (fun l hl => small_power_sharp hn (hl.trans hk))
  refine ⟨h.1,h.2.trans ?_⟩
  have hr : (k:ℝ) ≤ n := by exact_mod_cast hk
  field_simp <;> nlinarith

theorem small_prefix_exact {a : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h0 : a 0 = 1) (h1 : a 1 = 1) {t : ℕ} (ht : t ≤ 2) (k : ℕ) :
    prefixSum ((smallSeries a n)^k) t = prefixSum ((singletonSeries n)^k) t := by
  let F := smallSeries a n
  let G := singletonSeries n
  have hz : mass (F-G) t = 0 := by
    have zero : coeff 0 (F-G) = 0 := by
      rw [map_sub, show F = smallSeries a n from rfl, smallSeries, coeff_mk,
        show G = singletonSeries n from rfl, coeff_singleton]
      simp [h0]
    have one : coeff 1 (F-G) = 0 := by
      simp [F, G, smallSeries, coeff_singleton, h1, show 1≤ n/2 by omega]
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl | rfl | rfl <;>
      simp only [mass_eq, sum_range_succ, sum_range_zero, zero, one, abs_zero, add_zero]
  have hh := prefix_power_estimates F G (W:=mass G t+1) (δ:=0) (E:=(mass G t+1)^k) t k
    (by linarith [mass_nonneg G t]) (by linarith) hz.le
    (fun l hl => pow_le_pow_right₀ (by linarith [mass_nonneg G t]) hl)
  simpa only [mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] using hh.2

end OMA.Giant375457

end

section

open Filter Topology Finset PowerSeries Asymptotics
namespace OMA.Giant375457

theorem coeff_singleton_power (n k i : ℕ) :
    coeff i ((singletonSeries n)^k) = (k.choose i:ℝ) * (1/(n:ℝ))^i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_one]
  | succ k ih =>
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,singletonSeries]
    | succ i =>
      have hmul (F : PowerSeries ℝ) : coeff (i+1) (F*singletonSeries n) =
          coeff (i+1) F + coeff i F * (1/(n:ℝ)) := by
        rw [singletonSeries,mul_add,mul_one,← mul_assoc,map_add,coeff_succ_mul_X,coeff_mul_C]
      rw [pow_succ,hmul,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem singleton_prefix_limit (d : ℕ) :
    Tendsto (fun m : ℕ => prefixSum ((singletonSeries (m+1))^m) (d+1)) atTop
      (𝓝 (∑ j ∈ range (d+1), 1/(j.factorial:ℝ))) := by
  have hratio : Tendsto (fun m : ℕ => (m:ℝ)*(1/((m:ℝ)+1))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    rw [sub_zero] at h
    apply h.congr
    intro m
    field_simp
    ring
  have hchoose (j : ℕ) : Tendsto (fun m : ℕ => (m.choose j:ℝ)*(1/((m:ℝ)+1))^j)
      atTop (𝓝 (1/(j.factorial:ℝ))) := by
    have heq : (fun m : ℕ => (m.choose j:ℝ)*(1/((m:ℝ)+1))^j) ~[atTop]
        (fun m : ℕ => ((m:ℝ)*(1/((m:ℝ)+1)))^j/(j.factorial:ℝ)) :=
      ((isEquivalent_choose j).mul (IsEquivalent.refl (u:=fun m : ℕ => (1/((m:ℝ)+1))^j))).trans
        (EventuallyEq.isEquivalent (.of_eq (by ext; simp only [Pi.mul_apply,mul_pow]; ring)))
    apply heq.tendsto_nhds_iff.mpr
    simpa using (hratio.pow j).div_const (j.factorial:ℝ)
  simpa only [prefixSum, coeff_singleton_power,Nat.cast_add,Nat.cast_one] using
    tendsto_finsetSum (range (d+1)) (fun j _ => hchoose j)

theorem small_prefix_limit {a : ℕ → ℝ} {B : ℝ} (hB : 0≤ B) (h0 : a 0=1) (h1 : a 1=1)
    (hb : ∀ i, |a i| ≤ B*(i:ℝ)^i) (d : ℕ) :
    Tendsto (fun m : ℕ => prefixSum ((smallSeries a (m+1))^m) (d+1)) atTop
      (𝓝 (∑ j ∈ range (d+1), 1/(j.factorial:ℝ))) := by
  let C := 4*B*quadraticMass
  have hδ : Tendsto (fun m : ℕ => prefixSum ((smallSeries a (m+1))^m) (d+1) -
      prefixSum ((singletonSeries (m+1))^m) (d+1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (tendsto_const_div_atTop_nhds_zero_nat (C*Real.exp (1+C))).comp
      (tendsto_add_atTop_nat 1)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (small_mass_and_approximation hB (by omega : 2≤ m+1) h0 h1
      (fun i _ => hb i) (d+1) m (by omega)).2
  simpa only [zero_add,sub_add_cancel] using hδ.add (singleton_prefix_limit d)

end OMA.Giant375457

end

section

open Finset

namespace OMA.TruncatedPowers

private theorem falling_deficit {n : ℕ} (hn : 0 < n) (l : ℕ) (hl : l < n) :
    let q := ((n-1).descFactorial l : ℝ) / (n:ℝ)^l
    0 ≤ 1-q ∧ 1-q ≤ (l:ℝ)*(l+1)/(2*n) := by
  let q (i : ℕ) : ℝ := ((n-1).descFactorial i : ℝ) / (n:ℝ)^i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change 0 ≤ 1-q l ∧ 1-q l ≤ (l:ℝ)*(l+1)/(2*n)
  induction l with
  | zero => simp [q]
  | succ l ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hcast : (((n-1-l : ℕ) : ℝ)) = (n:ℝ) - 1 - l := by
      rw [Nat.cast_sub (by omega : l ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hstep : q (l+1) = q l * (1-((l:ℝ)+1)/n) := by
      simp only [q, Nat.descFactorial_succ, Nat.cast_mul, hcast, pow_succ]
      field_simp
      ring
    have hq : 0 ≤ q l := by dsimp [q]; positivity
    have hnew : 1-q (l+1) = 1-q l + q l * (((l:ℝ)+1)/n) := by rw [hstep]; ring
    have hu : (0:ℝ) ≤ ((l:ℝ)+1)/n := by positivity
    rw [hnew, Nat.cast_succ]
    refine ⟨add_nonneg hlo (mul_nonneg hq hu), ?_⟩
    calc
      _ ≤ (l:ℝ)*(l+1)/(2*n) + ((l:ℝ)+1)/n :=
        add_le_add hhi ((mul_le_mul_of_nonneg_right (by linarith : q l ≤ 1) hu).trans_eq (one_mul _))
      _ = _ := by field_simp; ring

private theorem singleton_term_error {n l : ℕ} (hn : 0 < n) (hl : l < n) :
    let delta := 1/(l.factorial:ℝ) - ((n-1).choose l:ℝ)/(n:ℝ)^l
    0 ≤ delta ∧ delta ≤ ((l:ℝ)*(l+1)/(l.factorial:ℝ))/(2*n) := by
  let q : ℝ := ((n-1).descFactorial l : ℝ) / (n:ℝ)^l
  obtain ⟨hlo, hhi⟩ := falling_deficit hn l hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < l.factorial := by positivity
  have hdelta : 1/(l.factorial:ℝ) - ((n-1).choose l:ℝ)/(n:ℝ)^l = (1-q)/l.factorial := by
    dsimp [q]
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  dsimp only
  rw [hdelta]
  refine ⟨div_nonneg hlo hf.le, (div_le_div_of_nonneg_right hhi hf.le).trans_eq ?_⟩
  ring

private theorem factorial_moment (k : ℕ) :
    (∑ l ∈ range k, (l:ℝ)*(l+1)/(l.factorial:ℝ)) ≤ 3*Real.exp 1 := by
  let t (l : ℕ) : ℝ := 1/(l.factorial:ℝ)
  let w (l : ℕ) : ℝ := (l:ℝ)*(l+1)/(l.factorial:ℝ)
  have bound (r : ℕ) : (∑ l ∈ range r, t l) ≤ Real.exp 1 := by
    simpa [t] using Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) r
  have step (l : ℕ) : w (l+2) = t l + 2*t (l+1) := by
    dsimp [t,w]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have h : (0:ℝ) < l.factorial := by positivity
    field_simp
    ring
  have reduce (r : ℕ) : (∑ l ∈ range (r+2), w l) =
      (∑ l ∈ range r, t l) + 2*(∑ l ∈ range (r+1), t l) := by
    induction r with
    | zero => norm_num [sum_range_succ,t,w]
    | succ r ih =>
      rw [sum_range_succ w (r+2), ih, step, sum_range_succ t (r+1), sum_range_succ t r]
      ring
  change (∑ l ∈ range k, w l) ≤ _
  match k with
  | 0 => simp [le_of_lt (Real.exp_pos 1)]
  | 1 => simp [w, le_of_lt (Real.exp_pos 1)]
  | r+2 => rw [reduce]; linarith [bound r, bound (r+1)]

theorem singleton_partial_signed {n d : ℕ} (hn : 0 < n) (hd : d < n) :
    let gap := (∑ l ∈ range (d+1), 1/(l.factorial:ℝ)) -
      (∑ l ∈ range (d+1), ((n-1).choose l:ℝ)/(n:ℝ)^l)
    0 ≤ gap ∧ gap ≤ 3*Real.exp 1/(2*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  dsimp only
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i hi => (singleton_term_error hn (by have := mem_range.mp hi; omega)).1), ?_⟩
  calc
    _ ≤ ∑ l ∈ range (d+1), ((l:ℝ)*(l+1)/(l.factorial:ℝ))/(2*n) :=
      sum_le_sum (fun i hi => (singleton_term_error hn (by have := mem_range.mp hi; omega)).2)
    _ = (∑ l ∈ range (d+1), (l:ℝ)*(l+1)/(l.factorial:ℝ))/(2*n) := by
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (factorial_moment _) (by positivity)

theorem singleton_partial_error {n d : ℕ} (hn : 0 < n) (hd : d < n) :
    |(∑ l ∈ range (d+1), ((n-1).choose l:ℝ)/(n:ℝ)^l) -
      (∑ l ∈ range (d+1), 1/(l.factorial:ℝ))| ≤ 3*Real.exp 1/(2*n) := by
  obtain ⟨hlo,hhi⟩ := singleton_partial_signed hn hd
  rw [abs_sub_comm, abs_of_nonneg hlo]
  exact hhi

theorem singleton_gap_zero (n : ℕ) :
    (∑ l ∈ range 1, 1/(l.factorial:ℝ)) -
      (∑ l ∈ range 1, ((n-1).choose l:ℝ)/(n:ℝ)^l) = 0 := by simp

theorem singleton_gap_one {n : ℕ} (hn : 0 < n) :
    (∑ l ∈ range 2, 1/(l.factorial:ℝ)) -
      (∑ l ∈ range 2, ((n-1).choose l:ℝ)/(n:ℝ)^l) = 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp [sum_range_succ, Nat.cast_sub (by omega : 1 ≤ n)]
  field_simp
  ring

end OMA.TruncatedPowers

end

section

open Finset PowerSeries
open OMA.Giant375457 OMA.TruncatedPowers

namespace OMA.A375457Bound

theorem factorial_prefix {j : ℕ} : |∑ i ∈ range j, (1:ℝ)/(i.factorial:ℝ)| ≤ 11/4 := by
  have hs : HasSum (fun i : ℕ => (1:ℝ)/(i.factorial:ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  rw [abs_of_nonneg (sum_nonneg fun i _ => by positivity)]
  apply ((hs.summable.sum_le_tsum (range j) (fun i _ => by positivity)).trans_eq hs.tsum_eq).trans
  linarith [Real.exp_one_lt_d9]

theorem small_vs_factorial {a : ℕ → ℝ} {n j : ℕ} (hn : 300 ≤ n)
    (h0 : a 0=1) (h1 : a 1=1) (hb : ∀ i ≤ n/2, |a i| ≤ 3*(i:ℝ)^i)
    (hj : 2 ≤ j) (hjmax : j ≤ n) :
    |prefixSum ((smallSeries a n)^(n-1)) j - (∑ i ∈ range j, (1:ℝ)/(i.factorial:ℝ))| ≤
      (if 3 ≤ j then 42/(n:ℝ) else 0)+(33/8)/(n:ℝ) := by
  let T := prefixSum ((singletonSeries n)^(n-1)) j
  have hT : T = ∑ i ∈ range j, ((n-1).choose i:ℝ)/(n:ℝ)^i := by
    simp only [T,prefixSum,coeff_singleton_power,div_eq_mul_inv,one_mul,inv_pow]
  have hnear : |prefixSum ((smallSeries a n)^(n-1)) j-T| ≤ (if 3 ≤ j then 42/(n:ℝ) else 0) := by
    by_cases h3 : 3 ≤ j
    · simpa [h3,T] using (small_prefix_sharp hn h0 h1 hb j (n-1) (Nat.sub_le ..)).2
    · rw [if_neg h3,small_prefix_exact (n:=n) (by omega) h0 h1 (by omega : j≤2)]
      dsimp only [T]
      simp
  have hs := singleton_partial_error (n:=n) (d:=j-1) (by omega) (by omega)
  rw [show j-1+1=j by omega,← hT] at hs
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have hupper : 3*Real.exp 1/(2*(n:ℝ)) ≤ (33/8)/(n:ℝ) := by
    field_simp
    nlinarith [Real.exp_one_lt_d9]
  exact (abs_sub_le _ T _).trans (add_le_add hnear (hs.trans hupper))

end OMA.A375457Bound

end

section

namespace OMA.A375457Bound

private theorem scaled_product_error {N a t P E W D K : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hat : 0 ≤ a-t) (haW : a ≤ W)
    (had : N*(a-t) ≤ D) (hpe : N*|P-E| ≤ K) (he : |E| ≤ 11/4) :
    N*|a*P-t*E| *3 ≤ (W*K + D*(11/4))*3 := by
  have h : |a*P-t*E| ≤ a*|P-E| + (a-t)*|E| := by
    calc
      _ = |a*(P-E)+(a-t)*E| := by ring_nf
      _ ≤ _ := by simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hat] using
        (abs_add_le (a*(P-E)) ((a-t)*E))
  have hp := mul_le_mul haW hpe (mul_nonneg hN (abs_nonneg _)) (ha.trans haW)
  have hw := mul_le_mul had he (abs_nonneg _) ((mul_nonneg hN hat).trans had)
  calc
    _ ≤ (N * (a*|P-E| + (a-t)*|E|))*3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hN) (by norm_num)
    _ = (a*(N*|P-E|) + (N*(a-t))*|E|)*3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hp hw) (by norm_num)

theorem scalar_envelope_algebra {n j : ℕ} {P E t a : ℝ}
    (hn : 300 ≤ n) (hj : 2 ≤ j) (ht : 0 ≤ t) (htR : t ≤ (3/8:ℝ)^j)
    (he : |E| ≤ 11/4)
    (hpe : 2*j < n → |P-E| ≤ (if 3 ≤ j then 42/(n:ℝ) else 0) + (33/8)/(n:ℝ))
    (hgl : 2*j < n → 0 ≤ a ∧ a ≤ (5/8:ℝ)^j ∧ 0 ≤ a-t ∧
      (n:ℝ)*(a-t) ≤ (5/8:ℝ)^j*(j:ℝ)^2)
    (hnear : j ≤ 16 → a ≤ 2*(3/8:ℝ)^j ∧
      (n:ℝ)*(a-t) ≤ (300/284:ℝ)*(j:ℝ)^2*(3/8:ℝ)^j) :
    (n:ℝ)*|(if 2*j < n then a*P else 0) - t*E| *3 ≤
      (if 3 ≤ j then 252*(3/8:ℝ)^j else 0) +
      ((2475/284:ℝ)*(j:ℝ)^2+99/4)*(3/8:ℝ)^j +
      (if 17 ≤ j then ((33/4:ℝ)*(j:ℝ)^2+3*(42+33/8))*(5/8:ℝ)^j else 0) +
      (if 17 ≤ j then (33/2:ℝ)*(j:ℝ)*(3/8:ℝ)^j else 0) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0< n by omega)
  by_cases h : 2*j < n
  · rw [if_pos h]
    obtain ⟨ha, haS, hat, had⟩ := hgl h
    have hK : (n:ℝ)*|P-E| ≤ (if 3 ≤ j then 42 else 0) + 33/8 := by
      apply (mul_le_mul_of_nonneg_left (hpe h) hn'.le).trans_eq
      by_cases h3 : 3 ≤ j
      · simp only [if_pos h3]
        field_simp
      · simp only [if_neg h3, zero_add]
        field_simp
    by_cases small : j ≤ 16
    · obtain ⟨haR,hD⟩ := hnear small
      have hh := scaled_product_error hn'.le ha hat haR hD hK he
      have h17 : ¬17 ≤ j := by omega
      split_ifs at hh ⊢ <;> first | omega | nlinarith only [hh]
    · have h17 : 17 ≤ j := by omega
      have h3 : 3 ≤ j := by omega
      rw [if_pos h3] at hK ⊢
      simp only [if_pos h17]
      have hh := scaled_product_error hn'.le ha hat haS had hK he
      calc
        _ ≤ _ := hh
        _ = ((33/4:ℝ)*(j:ℝ)^2+3*(42+33/8))*(5/8:ℝ)^j := by ring
        _ ≤ _ := by
          have h₁ : 0 ≤ 252*(3/8:ℝ)^j := by positivity
          have h₂ : 0 ≤ ((2475/284:ℝ)*(j:ℝ)^2+99/4)*(3/8:ℝ)^j := by positivity
          have h₃ : 0 ≤ (33/2:ℝ)*(j:ℝ)*(3/8:ℝ)^j := by positivity
          linarith only [h₁,h₂,h₃]
  · have h17 : 17 ≤ j := by omega
    have h3 : 3 ≤ j := by omega
    have hnj : (n:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast (show n ≤ 2*j by omega)
    rw [if_neg h, if_pos h3]
    simp only [zero_sub, abs_neg, abs_mul, abs_of_nonneg ht, if_pos h17]
    have hterm := mul_le_mul htR he (abs_nonneg _) (by positivity)
    have hh := mul_le_mul hnj hterm (mul_nonneg ht (abs_nonneg _)) (by positivity)
    calc
      _ ≤ (2*(j:ℝ)*((3/8:ℝ)^j*(11/4)))*3 := mul_le_mul_of_nonneg_right hh (by norm_num)
      _ = (33/2:ℝ)*(j:ℝ)*(3/8:ℝ)^j := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end OMA.A375457Bound

end

section

open Finset

namespace OMA.A375457Bound

theorem entropy_mono {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u < 1) :
    v+(1-v)*Real.log (1-v) ≤ u+(1-u)*Real.log (1-u) := by
  have hvp : 0 < 1-v := by linarith
  have hup : 0 < 1-u := by linarith
  have h := Real.self_sub_one_le_mul_log (x := (1-u)/(1-v)) (by positivity)
  rw [Real.log_div hup.ne' hvp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hvp.le
  rw [sub_mul,div_mul_cancel₀ _ hvp.ne',one_mul,
    mul_right_comm,div_mul_cancel₀ _ hvp.ne'] at hh
  have hlog := Real.log_nonpos hvp.le (by linarith : 1-v ≤ 1)
  nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (neg_nonneg.mpr hlog)]

theorem entropy_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    0 ≤ u+(1-u)*Real.log (1-u) ∧
    u+(1-u)*Real.log (1-u) ≤ u^2/(2*(1-u)) := by
  refine ⟨?_,?_⟩
  · simpa using entropy_mono (v:=0) le_rfl hu hu'
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |u| < 1 by rwa [abs_of_nonneg hu])
  have h2 := (h.summable.sum_le_tsum (range 2) (fun i _ => by positivity)).trans_eq h.tsum_eq
  norm_num [sum_range_succ] at h2
  have hup : 0 < 1-u := by linarith
  have hlog : (1-u)*Real.log (1-u) ≤ (1-u)*(-(u+u^2/2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hup.le
  apply (le_div_iff₀ (by positivity : 0 < 2*(1-u))).mpr
  calc
    _ ≤ (u+(1-u)*(-(u+u^2/2)))*(2*(1-u)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog]) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (u^2)]

theorem tilt_bounds {n j : ℝ} (hn : 0 < n) (hj : 0 ≤ j) (hjn : j < n) :
    let t := j+(n-j)*Real.log (1-j/n)
    0 ≤ t ∧ t ≤ j^2/(2*(n-j)) := by
  have h1 : j/n < 1 := (div_lt_one hn).mpr hjn
  obtain ⟨hlo,hhi⟩ := entropy_bounds (div_nonneg hj hn.le) h1
  have alg : n*(j/n+(1-j/n)*Real.log (1-j/n)) = j+(n-j)*Real.log (1-j/n) := by
    field_simp
  have hu := mul_le_mul_of_nonneg_left hhi hn.le
  rw [alg] at hu
  dsimp only
  refine ⟨alg ▸ mul_nonneg hn.le hlo,hu.trans_eq ?_⟩
  have hn' : n-j ≠ 0 := by linarith
  have hrat : 1-j/n ≠ 0 := by linarith
  field_simp

theorem tilt_mono {n j k : ℝ} (hn : 0 < n) (hk : 0 ≤ k) (hkj : k ≤ j) (hjn : j < n) :
    k+(n-k)*Real.log (1-k/n) ≤ j+(n-j)*Real.log (1-j/n) := by
  have h := entropy_mono (div_nonneg hk hn.le) (div_le_div_of_nonneg_right hkj hn.le)
    ((div_lt_one hn).mpr hjn)
  have hh := mul_le_mul_of_nonneg_left h hn.le
  have alg (x : ℝ) : n*(x/n+(1-x/n)*Real.log (1-x/n)) = x+(n-x)*Real.log (1-x/n) := by
    field_simp
  rwa [alg,alg] at hh

theorem normalize_weight {t t₁ j : ℝ} (ht₁ : 0 ≤ t₁) (h : t₁ ≤ t) :
    0 ≤ Real.exp (-t₁)*Real.exp (-j+t) - Real.exp (-j) ∧
    Real.exp (-t₁)*Real.exp (-j+t) - Real.exp (-j) ≤ Real.exp (-j+t)*t := by
  have he : Real.exp (-t₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hless : Real.exp (-j) ≤ Real.exp (-t₁)*Real.exp (-j+t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine ⟨sub_nonneg.mpr hless,?_⟩
  have hmul : Real.exp (-t₁)*Real.exp (-j+t)*Real.exp (t₁-t) = Real.exp (-j) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hdiff : 1-Real.exp (t₁-t) ≤ t-t₁ := by linarith [Real.add_one_le_exp (t₁-t)]
  calc
    _ = (Real.exp (-t₁)*Real.exp (-j+t))*(1-Real.exp (t₁-t)) := by rw [mul_sub,mul_one,hmul]
    _ ≤ (Real.exp (-t₁)*Real.exp (-j+t))*(t-t₁) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ Real.exp (-j+t)*t := by
      apply mul_le_mul _ (by linarith) (by linarith) (Real.exp_pos _).le
      simpa using mul_le_mul_of_nonneg_right he (Real.exp_pos (-j+t)).le

end OMA.A375457Bound

end

section

namespace OMA.A375457Bound

noncomputable def tilt (n j : ℕ) : ℝ := (j:ℝ)+((n:ℝ)-j)*Real.log (1-(j:ℝ)/n)
noncomputable def rho (n : ℕ) : ℝ := Real.exp (-(tilt n 1))
noncomputable def weight (n j : ℕ) : ℝ := (((n-j:ℕ):ℝ)/(n:ℝ))^(n-j)

theorem weight_factor {n j : ℕ} (hj : j < n) : weight n j = Real.exp (-(j:ℝ)+tilt n j) := by
  have hn : (0:ℝ)< n := by exact_mod_cast (show 0< n by omega)
  have hj' : (j:ℝ)< n := by exact_mod_cast hj
  have pos : 0 < 1-(j:ℝ)/n := by linarith [(div_lt_one hn).mpr hj']
  have rat : ((n-j:ℕ):ℝ)/(n:ℝ) = 1-(j:ℝ)/n := by rw [Nat.cast_sub hj.le]; field_simp
  rw [weight, rat, ← Real.exp_log pos, ← Real.exp_nat_mul, Nat.cast_sub hj.le]
  congr 1
  unfold tilt
  ring

theorem rho_estimates {n : ℕ} (hn : 300 ≤ n) :
    0 ≤ rho n ∧ rho n ≤ 1 ∧ (n:ℝ)*(1-rho n) ≤ 150/299 := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have h := tilt_bounds (show (0:ℝ)< n by linarith) (show (0:ℝ)≤1 by norm_num)
    (show (1:ℝ)< n by linarith)
  have h' : 0 ≤ tilt n 1 ∧ tilt n 1 ≤ 1^2/(2*((n:ℝ)-1)) := by simpa only [tilt,Nat.cast_one] using h
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [h'.1]),?_⟩
  have h₁ : 1-rho n ≤ tilt n 1 := by unfold rho; linarith [Real.add_one_le_exp (-(tilt n 1))]
  have hh := mul_le_mul_of_nonneg_left (h₁.trans h'.2) (show (0:ℝ)≤ n by positivity)
  apply hh.trans
  rw [one_pow,← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by linarith : (0:ℝ)<2*((n:ℝ)-1))).mpr
  linarith

private theorem exp_neg_one_bound : Real.exp (-1:ℝ) ≤ 3/8 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith [Real.exp_one_gt_d9]

private theorem exp_half_bounds : Real.exp (1/2:ℝ) ≤ 2 ∧ Real.exp (-(1/2:ℝ)) ≤ 5/8 := by
  have h₁ : Real.exp (1/2:ℝ)^2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have h₂ : Real.exp (-(1/2:ℝ))^2 = Real.exp (-1) := by rw [sq, ← Real.exp_add]; norm_num
  constructor
  · nlinarith [Real.exp_one_lt_d9]
  · nlinarith [exp_neg_one_bound]

theorem exp_neg_index (j : ℕ) : Real.exp (-(j:ℝ)) ≤ (3/8:ℝ)^j := by
  have h : Real.exp (-(j:ℝ)) = Real.exp (-1:ℝ)^j := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_bound _

theorem weight_global {n j : ℕ} (hn : 300 ≤ n) (hj : 1 ≤ j) (half : 2*j < n) :
    0 ≤ weight n j ∧ weight n j ≤ (5/8:ℝ)^j ∧
    0 ≤ rho n*weight n j-Real.exp (-(j:ℝ)) ∧
    (n:ℝ)*(rho n*weight n j-Real.exp (-(j:ℝ))) ≤ (5/8:ℝ)^j*(j:ℝ)^2 := by
  have hn' : (0:ℝ)< n := by exact_mod_cast (show 0< n by omega)
  have hj' : (1:ℝ)≤ j := by exact_mod_cast hj
  have hhalf : 2*(j:ℝ)< n := by exact_mod_cast half
  have hjn : (j:ℝ)< n := by linarith
  have hpos : 0 ≤ weight n j := by unfold weight; positivity
  have lower : 0 < 1-(j:ℝ)/n := by linarith [(div_lt_one hn').mpr hjn]
  have hlog : Real.log (1-(j:ℝ)/n) ≤ -(j:ℝ)/n := by rw [neg_div]; linarith [Real.log_le_sub_one_of_pos lower]
  have hw : weight n j ≤ (5/8:ℝ)^j := by
    rw [weight_factor (by omega)]
    calc
      _ ≤ Real.exp ((j:ℝ)*(-(1/2:ℝ))) := by
        apply Real.exp_le_exp.mpr
        dsimp [tilt]
        have hlog' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ)-j by linarith)
        have hh : ((n:ℝ)-j)*(-(j:ℝ)/n) ≤ (j:ℝ)*(-(1/2:ℝ)) := by
          field_simp
          nlinarith [mul_nonneg (show 0≤(j:ℝ) by positivity) (le_of_lt (sub_pos.mpr hhalf))]
        linarith
      _ = (Real.exp (-(1/2:ℝ)))^j := Real.exp_nat_mul ..
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_bounds.2 j
  have ht := tilt_bounds hn' (show 0 ≤ (j:ℝ) by positivity) hjn
  have hm := tilt_mono hn' (show (0:ℝ) ≤ 1 by norm_num) hj' hjn
  have h1 := tilt_bounds hn' (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ)< n by linarith)
  have hnrm := normalize_weight (j:=(j:ℝ)) (t₁:=tilt n 1) (t:=tilt n j)
    (by simpa only [tilt,Nat.cast_one] using h1.1) (by simpa only [tilt,Nat.cast_one] using hm)
  rw [← weight_factor (by omega : j< n)] at hnrm
  change 0 ≤ rho n*weight n j-Real.exp (-(j:ℝ)) ∧ _ at hnrm
  refine ⟨hpos,hw,hnrm.1,?_⟩
  have hnt : (n:ℝ)*tilt n j ≤ (j:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left ht.2 hn'.le).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 2*((n:ℝ)-j))).mpr
    nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) (show (0:ℝ)≤ n-2*j by linarith)]
  calc
    _ ≤ (n:ℝ)*(weight n j * tilt n j) := mul_le_mul_of_nonneg_left hnrm.2 hn'.le
    _ = weight n j*((n:ℝ)*tilt n j) := by ring
    _ ≤ _ := mul_le_mul hw hnt (mul_nonneg hn'.le ht.1) (by positivity)

theorem weight_near {n j : ℕ} (hn : 300 ≤ n) (hj : 1 ≤ j) (hjmax : j ≤ 16) :
    weight n j ≤ 2*(3/8:ℝ)^j ∧
    (n:ℝ)*(rho n*weight n j-Real.exp (-(j:ℝ))) ≤ (300/284:ℝ)*(j:ℝ)^2*(3/8:ℝ)^j := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (1:ℝ)≤ j := by exact_mod_cast hj
  have hjm : (j:ℝ)≤16 := by exact_mod_cast hjmax
  have hnpos : 0<(n:ℝ) := by linarith
  have hpos : 0 < 2*((n:ℝ)-j) := by linarith
  have ht := tilt_bounds hnpos (show 0≤(j:ℝ) by positivity) (by linarith : (j:ℝ)< n)
  have htilt := ht.2
  have ht₁ := tilt_bounds hnpos (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)< n by linarith)
  have hm := tilt_mono hnpos (show (0:ℝ)≤1 by norm_num) hj' (by linarith : (j:ℝ)< n)
  have hnrm := normalize_weight (j:=(j:ℝ)) (t₁:=tilt n 1) (t:=tilt n j)
    (by simpa only [tilt,Nat.cast_one] using ht₁.1) (by simpa only [tilt,Nat.cast_one] using hm)
  rw [← weight_factor (by omega : j< n)] at hnrm
  have hs : (j:ℝ)^2 ≤ 256 := by nlinarith [mul_nonneg (show 0≤16-(j:ℝ) by linarith) (show 0≤16+(j:ℝ) by positivity)]
  have thalf : tilt n j ≤ 1/2 := htilt.trans ((div_le_iff₀ hpos).mpr (by linarith))
  have hw : weight n j ≤ 2*(3/8:ℝ)^j := by
    rw [weight_factor (by omega),Real.exp_add,mul_comm]
    exact mul_le_mul ((Real.exp_le_exp.mpr thalf).trans exp_half_bounds.1)
      (exp_neg_index j) (Real.exp_pos _).le (by norm_num)
  refine ⟨hw,?_⟩
  have hnt : 2*((n:ℝ)*tilt n j) ≤ (300/284:ℝ)*(j:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htilt hnpos.le)
      (by norm_num: (0:ℝ)≤2)).trans
    rw [← mul_div_assoc,← mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    have hr : 2*(n:ℝ) ≤ (300/284:ℝ)*(2*((n:ℝ)-j)) := by linarith
    nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) (sub_nonneg.mpr hr)]
  calc
    _ ≤ (n:ℝ)*(weight n j*tilt n j) := mul_le_mul_of_nonneg_left hnrm.2 hnpos.le
    _ = weight n j*((n:ℝ)*tilt n j) := by ring
    _ ≤ (2*(3/8:ℝ)^j)*((n:ℝ)*tilt n j) := mul_le_mul_of_nonneg_right hw (mul_nonneg hnpos.le ht.1)
    _ = (2*((n:ℝ)*tilt n j))*(3/8:ℝ)^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnt (by positivity)

end OMA.A375457Bound

end

section

namespace OMA.A375457Bound

theorem scalar_row_envelope {n j : ℕ} {P E : ℝ} (hn : 300 ≤ n) (hj : 2 ≤ j)
    (hE : |E| ≤ 11/4)
    (hPE : 2*j < n → |P-E| ≤ (if 3 ≤ j then 42/(n:ℝ) else 0) + (33/8)/(n:ℝ)) :
    (n:ℝ)*|(if 2*j < n then rho n*weight n j*P else 0) - Real.exp (-(j:ℝ))*E| *3 ≤
      envelope j := by
  have h₁ : 1 ≤ j := by omega
  obtain ⟨hr, hr1, _⟩ := rho_estimates hn
  have q (hh : 2*j < n) : rho n*weight n j ≤ weight n j := by
    exact (mul_le_mul_of_nonneg_right hr1 (weight_global hn h₁ hh).1).trans_eq (one_mul _)
  have result := scalar_envelope_algebra hn hj (Real.exp_pos (-(j:ℝ))).le (exp_neg_index j)
    hE hPE (a := rho n * weight n j)
    (fun hh => by
      obtain ⟨hw, hs, hz, hb⟩ := weight_global hn h₁ hh
      exact ⟨mul_nonneg hr hw, (q hh).trans hs, hz, hb⟩)
    (fun h₁₆ => by
      obtain ⟨hw,hb⟩ := weight_near hn h₁ h₁₆
      exact ⟨(q (by omega)).trans hw, hb⟩)
  simpa only [envelope, clippedMoment, if_pos hj, zero_mul, zero_add, add_zero] using result

end OMA.A375457Bound

end

section

open Finset Filter Topology

namespace OMA.A375457Bound

theorem bootstrap_and_convergence (b h g : ℕ → ℝ)
    (initial : ∀ k ≤ 300, |b k| ≤ 3)
    (inv : ∀ m, b m = ∑ d ∈ range (m+1), g d * (∑ i ∈ range (m-d+1), h i * b (m-d-i)))
    (hnorm : ∀ k, ∑ i ∈ range (k+1), |h i| ≤ 1)
    (gnorm : ∀ k, ∑ i ∈ range (k+1), |g i| ≤ 6)
    (signed : ∀ k ≥ 301, |∑ i ∈ range (k+1), g i| ≤ 4/3)
    (tail : ∀ k ≥ 301, ∑ i ∈ (range (k+1)).filter (3 ≤ ·), |g i| ≤ 11/100)
    (step : ∀ k ≥ 299, (∀ i < k, |b i| ≤ 3) →
      |(∑ d ∈ range (k+1), h d * b (k-d))-1| ≤ 49/((k:ℝ)+1)) :
    (∀ m, |b m| ≤ 3) ∧ Tendsto (fun k => ∑ d ∈ range (k+1), h d * b (k-d)) atTop (𝓝 1) := by
  let R (k : ℕ) := (∑ d ∈ range (k+1), h d * b (k-d))-1
  have early (k : ℕ) (hk : k < 299) : |R k| ≤ 5 := by
    have ht : |∑ d ∈ range (k+1), h d * b (k-d)| ≤ 3 := calc
      _ ≤ ∑ d ∈ range (k+1), |h d * b (k-d)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ d ∈ range (k+1), |h d| * 3 := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (initial _ (by omega)) (abs_nonneg _)
      _ ≤ 3 := by rw [← sum_mul]; linarith [hnorm k]
    dsimp [R]
    exact (abs_sub ..).trans (by rw [abs_one]; linarith)
  have all_bounds (m : ℕ) : |b m| ≤ 3 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases small : m ≤ 300
      · exact initial m small
      have hm : 301 ≤ m := by omega
      have recent (k : ℕ) (hlo : 299 ≤ k) (hhi : k ≤ m) : |R k| ≤ 49/300 := by
        apply (step k hlo (fun i hi => ih i (by omega))).trans
        have hkr : (299:ℝ) ≤ k := by exact_mod_cast hlo
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have error (d : ℕ) : |g d * R (m-d)| ≤ |g d| * (49/300) +
          (if 3 ≤ d then |g d| * 5 else 0) := by
        rw [abs_mul]
        by_cases good : 299 ≤ m-d
        · apply (mul_le_mul_of_nonneg_left (recent _ good (Nat.sub_le ..)) (abs_nonneg _)).trans
          split_ifs <;> linarith [abs_nonneg (g d)]
        · have hd : 3 ≤ d := by omega
          rw [if_pos hd]
          apply (mul_le_mul_of_nonneg_left (early _ (by omega)) (abs_nonneg _)).trans
          linarith [abs_nonneg (g d)]
      have form : b m = (∑ d ∈ range (m+1), g d) + ∑ d ∈ range (m+1), g d*R (m-d) := by
        rw [inv m,← sum_add_distrib]
        apply sum_congr rfl
        intro d _
        dsimp [R]
        ring
      rw [form]
      apply (abs_add_le ..).trans
      have bad : |∑ d ∈ range (m+1), g d*R (m-d)| ≤ (6:ℝ)*(49/300)+(11/100)*5 := calc
        _ ≤ ∑ d ∈ range (m+1), |g d*R (m-d)| := abs_sum_le_sum_abs ..
        _ ≤ ∑ d ∈ range (m+1), (|g d| * (49/300)+(if 3 ≤ d then |g d| * 5 else 0)) :=
          sum_le_sum fun d _ => error d
        _ ≤ _ := by
          rw [sum_add_distrib,← sum_filter,← sum_mul,← sum_mul]
          linarith [gnorm m,tail m hm]
      linarith [signed m hm]
  refine ⟨all_bounds,?_⟩
  have small : Tendsto (fun k : ℕ => (49:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (49:ℝ)).comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun k => ‖R k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [eventually_ge_atTop 299] with k hk
    rw [Real.norm_eq_abs]
    exact step _ hk fun i _ => all_bounds i
  have lim' := (tendsto_zero_iff_norm_tendsto_zero.mpr lim).add (tendsto_const_nhds (x := (1:ℝ)))
  simpa [R] using lim'

end OMA.A375457Bound

end

section

namespace OMA.Renewal375457

open Filter Finset PowerSeries Topology

noncomputable def renewalKernel (d : ℕ) : ℝ :=
  Real.exp (-1)^(d+1) * ∑ j ∈ range (d+1), 1/(j.factorial:ℝ)

noncomputable def inverseKernel (d : ℕ) : ℝ :=
  Real.exp 1 * ((d:ℝ)+1) * (-Real.exp (-1))^d / (d.factorial:ℝ)

theorem renewalKernel_eq (d : ℕ) : renewalKernel d =
    Real.exp (-((d:ℝ)+1)) * ∑ j ∈ range (d+1), 1/(j.factorial:ℝ) := by
  unfold renewalKernel
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem kernel_product : (PowerSeries.mk inverseKernel)*(PowerSeries.mk renewalKernel) =
    (1 : PowerSeries ℝ) := by
  let r := Real.exp (-1)
  let E := (rescale r) (exp ℝ)
  let V := (rescale r) (evalNegHom (exp ℝ))
  let H := PowerSeries.mk renewalKernel
  let D : PowerSeries ℝ := 1-C r * X
  have hr : Real.exp 1 * r = 1 := by dsimp [r]; rw [Real.exp_neg]; simp
  have hE (n : ℕ) : coeff n E = r^n / (n.factorial:ℝ) := by
    simp [E,coeff_exp,div_eq_mul_inv]
  have hV (n : ℕ) : coeff n V = (-r)^n / (n.factorial:ℝ) := by
    simp [V,evalNegHom,coeff_exp,div_eq_mul_inv,← mul_assoc,← mul_pow]
  have hVE : V*E=1 := by
    dsimp only [E,V]
    rw [← map_mul,mul_comm,exp_mul_exp_neg_eq_one,map_one]
  have hD : D*H = C r * E := by
    change (1-C r*X)*H = _
    rw [sub_mul, one_mul,mul_assoc]
    ext n
    rw [map_sub,coeff_C_mul,coeff_C_mul,hE]
    cases n with
    | zero => simp [H,renewalKernel,r]
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [H,coeff_mk,renewalKernel, sum_range_succ _ (n+1)]
      change r^(n+1+1) * (_ + 1/((n+1).factorial:ℝ)) - r*(r^(n+1)*_) = _
      ring
  have hJ : PowerSeries.mk inverseKernel = C (Real.exp 1)*(D*V) := by
    change _ = C _*((1-C r*X)*V)
    rw [sub_mul,one_mul,mul_assoc]
    ext n
    rw [coeff_mk,coeff_C_mul,map_sub,coeff_C_mul,hV]
    cases n with
    | zero => simp [inverseKernel]
    | succ n =>
      rw [coeff_succ_X_mul,hV]
      unfold inverseKernel
      change Real.exp 1 * ((↑(n+1):ℝ)+1) * (-r)^(n+1)/_ = _
      rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
      ring
  change _ * H = _
  rw [hJ, show C (Real.exp 1)*(D*V)*H = C (Real.exp 1)*V*(D*H) by ring,hD,
    show C (Real.exp 1)*V*(C r*E) = C (Real.exp 1*r)*(V*E) by rw [map_mul]; ring,
    hr,map_one,hVE,mul_one]

theorem renewal_inversion (b : ℕ → ℝ) (n : ℕ) :
    b n = ∑ j ∈ range (n+1), inverseKernel j *
      (∑ i ∈ range (n-j+1), renewalKernel i * b (n-j-i)) := by
  let B := PowerSeries.mk b
  let H := PowerSeries.mk renewalKernel
  let J := PowerSeries.mk inverseKernel
  have h : J*(H*B)=B := by rw [← mul_assoc,show J*H=1 from kernel_product,one_mul]
  have coeff_product (P Q : PowerSeries ℝ) (s : ℕ) : coeff s (P*Q) =
      ∑ i ∈ range (s+1), coeff i P * coeff (s-i) Q := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have he := congrArg (coeff n) h.symm
  simpa only [coeff_product,B,H,J,coeff_mk] using he

private theorem weighted_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*x^n/(n.factorial:ℝ)) ((1+x)*Real.exp x) := by
  have h : HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hshift : HasSum (fun n : ℕ => (n:ℝ)*x^n/(n.factorial:ℝ)) (x*Real.exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    refine (h.mul_left x).congr_fun ?_
    intro n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  convert (h.add hshift) using 1
  · ext n
    ring
  · ring

theorem inverseKernel_hasSum :
    HasSum inverseKernel ((Real.exp 1 - 1) / Real.exp (Real.exp (-1))) := by
  have h := (weighted_exp_hasSum (-Real.exp (-1))).mul_left (Real.exp 1)
  have hr : Real.exp 1 * Real.exp (-1) = 1 := by rw [Real.exp_neg]; simp
  have hf : inverseKernel = (fun n : ℕ => Real.exp 1 * (((n:ℝ)+1)*(-Real.exp (-1))^n/(n.factorial:ℝ))) := by
    funext n; dsimp [inverseKernel]; ring
  rw [hf]
  have ht : Real.exp 1 * ((1 + -Real.exp (-1))*Real.exp (-Real.exp (-1))) =
      (Real.exp 1-1)/Real.exp (Real.exp (-1)) := by
    rw [Real.exp_neg (Real.exp (-1))]
    calc
      _ = (Real.exp 1-Real.exp 1*Real.exp (-1))/Real.exp (Real.exp (-1)) := by ring
      _ = _ := by rw [hr]
  rwa [ht] at h

theorem abs_inverseKernel_hasSum : HasSum (fun n => |inverseKernel n|)
    ((Real.exp 1 + 1) * Real.exp (Real.exp (-1))) := by
  have h := (weighted_exp_hasSum (Real.exp (-1))).mul_left (Real.exp 1)
  have hr : Real.exp 1 * Real.exp (-1) = 1 := by rw [Real.exp_neg]; simp
  have hf : (fun n => |inverseKernel n|) = (fun n : ℕ => Real.exp 1 * (((n:ℝ)+1)*Real.exp (-1)^n/(n.factorial:ℝ))) := by
    funext n
    simp only [inverseKernel,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]
    ring
  rw [hf, show (Real.exp 1+1)*Real.exp (Real.exp (-1)) = Real.exp 1*((1+Real.exp (-1))*Real.exp (Real.exp (-1))) by linear_combination -Real.exp (Real.exp (-1))*hr]
  exact h

theorem inverse_norm_less_six : (Real.exp 1 + 1) * Real.exp (Real.exp (-1)) < 6 := by
  have h1 : 8/3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
  have hr : Real.exp (-1) < 3/8 := by rw [Real.exp_neg,inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
  have hx := Real.exp_lt_two_add_div_two_sub (Real.exp_pos (-1)) (by linarith : Real.exp (-1)<2)
  have hx' : Real.exp (Real.exp (-1)) < 19/13 := by
    apply hx.trans
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  have h := mul_lt_mul_of_pos_right (by linarith : Real.exp 1 + 1 < 15/4) (Real.exp_pos (Real.exp (-1)))
  nlinarith

theorem renewal_stability (b : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (h : ∀ t ≤ n, |(∑ i ∈ range (t+1), renewalKernel i * b (t-i))-1| ≤ δ) :
    |b n - ∑ j ∈ range (n+1), inverseKernel j| ≤ ((Real.exp 1+1)*Real.exp (Real.exp (-1)))*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h n le_rfl)
  rw [renewal_inversion b n, ← sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n+1), |inverseKernel j| *δ := by
      apply sum_le_sum
      intro i _
      have factor (u v : ℝ) : u*v-u = u*(v-1) := by ring
      rw [factor,abs_mul]
      exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) (abs_nonneg _)
    _ = (∑ j ∈ range (n+1), |inverseKernel j|)*δ := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      rw [← abs_inverseKernel_hasSum.tsum_eq]
      exact abs_inverseKernel_hasSum.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)

/-- Tannery's theorem applied to the zero extension of a finite convolution.
This is the one-sided convolution argument of Ciphore's PR #72605. -/
private theorem inverse_limit (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun n => ∑ j ∈ range (n+1), inverseKernel j * c (n-j)) atTop
      (𝓝 ((Real.exp 1 - 1) / Real.exp (Real.exp (-1)))) := by
  have bd := Metric.isBounded_range_of_tendsto c hc
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp bd
  have hM' (t : ℕ) : ‖c t‖ ≤ M := hM (c t) ⟨t,rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  let term (n j : ℕ) := if j≤ n then inverseKernel j*c (n-j) else 0
  have dom (n j : ℕ) : ‖term n j‖ ≤ |inverseKernel j| *M := by
    dsimp [term]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM' _) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) hM0
  have lim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 (inverseKernel j)) := by
    have hlim := (tendsto_const_nhds (x:=inverseKernel j)).mul (hc.comp (tendsto_sub_atTop_nat j))
    rw [mul_one] at hlim
    apply Tendsto.congr' _ hlim
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [term,hn]
  have t := tendsto_tsum_of_dominated_convergence (abs_inverseKernel_hasSum.summable.mul_right M)
    lim (Eventually.of_forall dom)
  rw [inverseKernel_hasSum.tsum_eq] at t
  apply t.congr
  intro n
  rw [tsum_eq_sum (s:=range (n+1))]
  · apply sum_congr rfl
    intro j hj
    simp [term, show j≤ n by simpa using hj]
  · intro j hj
    simp [term,show ¬j≤ n by simpa using hj]

theorem renewal_limit (b : ℕ → ℝ)
    (h : Tendsto (fun n => ∑ i ∈ range (n+1), renewalKernel i * b (n-i)) atTop (𝓝 1)) :
    Tendsto b atTop (𝓝 ((Real.exp 1 - 1) / Real.exp (Real.exp (-1)))) := by
  apply (inverse_limit _ h).congr
  exact fun n => (renewal_inversion b n).symm

end OMA.Renewal375457

end

section

namespace OMA.Renewal375457

open Finset

private theorem er : Real.exp 1 * Real.exp (-1) = 1 := by
  rw [Real.exp_neg]; simp

private theorem r_bounds : 4/11 < Real.exp (-1) ∧ Real.exp (-1) < 3/8 := by
  rw [Real.exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num
    linarith [Real.exp_one_lt_d9]
  · rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.exp_one_gt_d9]

private theorem abs_g (n : ℕ) : |inverseKernel n| =
    Real.exp 1 * ((n:ℝ)+1)*Real.exp (-1)^n/(n.factorial:ℝ) := by
  simp only [inverseKernel,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ))]

private theorem ratio_g {n : ℕ} (hn : 3 ≤ n) :
    |inverseKernel (n+1)| ≤ (1/8)*|inverseKernel n| := by
  rw [abs_g,abs_g,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  have hp : 0 < (n.factorial : ℝ) := by positivity
  have hs : 0 < (n:ℝ)+1 := by positivity
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ineq : ((n:ℝ)+1+1)*Real.exp (-1) ≤ (1/8)*((n:ℝ)+1)^2 := by
    have h := mul_le_mul_of_nonneg_left r_bounds.2.le (by positivity : 0 ≤ (n:ℝ)+1+1)
    nlinarith [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-3) (by linarith : 0 ≤ (n:ℝ)+1)]
  calc
    _ = (Real.exp 1 * Real.exp (-1)^n / (((n:ℝ)+1)*n.factorial)) *
        (((n:ℝ)+1+1)*Real.exp (-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ineq (by positivity)
    _ = _ := by field_simp

private theorem three_g : |inverseKernel 3| ≤ 3/32 := by
  calc
    _ = (2/3)*Real.exp (-1)^2 := by
      rw [abs_g]
      norm_num [Nat.factorial]
      linear_combination (2/3)*Real.exp (-1)^2 * er
    _ ≤ _ := by
      have hh := mul_self_le_mul_self (Real.exp_pos (-1)).le r_bounds.2.le
      nlinarith

private theorem tail_point (k : ℕ) : |inverseKernel (3+k)| ≤ (3/32)*(1/8)^k := by
  induction k with
  | zero => simpa using three_g
  | succ k ih =>
    calc
      _ ≤ (1/8)*|inverseKernel (3+k)| := ratio_g (n:=3+k) (by omega)
      _ ≤ (1/8)*((3/32)*(1/8)^k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private theorem geom_bound (r : ℝ) (h0 : 0≤ r) (h1 : r<1) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ (1-r)⁻¹ := by
  have hs := hasSum_geometric_of_lt_one h0 h1
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ fun _ _ => pow_nonneg h0 _

theorem inverse_tail_bound (n : ℕ) : ∑ j ∈ range n, |inverseKernel (3+j)| ≤ 11/100 := by
  calc
    _ ≤ ∑ j ∈ range n, (3/32:ℝ)*(1/8)^j := sum_le_sum (fun j _ => tail_point j)
    _ = (3/32:ℝ)*∑ j ∈ range n, (1/8:ℝ)^j := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_bound _ (by norm_num) (by norm_num) n) (by norm_num)
    _ ≤ _ := by norm_num

private theorem inverse_four_tail (n : ℕ) : ∑ j ∈ range n, |inverseKernel (4+j)| ≤ 1/64 := by
  calc
    _ ≤ ∑ j ∈ range n, (1/8:ℝ)*|inverseKernel (3+j)| := sum_le_sum (fun j _ => by
      rw [show 4+j = (3+j)+1 by omega]
      exact ratio_g (by omega))
    _ = (1/8:ℝ)*∑ j ∈ range n, |inverseKernel (3+j)| := (mul_sum ..).symm
    _ ≤ (1/8:ℝ)*(11/100) := mul_le_mul_of_nonneg_left (inverse_tail_bound n) (by norm_num)
    _ ≤ _ := by norm_num

private theorem partial_four : |∑ j ∈ range 4, inverseKernel j| ≤ 13/10 := by
  have eq : ∑ j ∈ range 4, inverseKernel j =
      Real.exp 1 - 2 + (3/2)*Real.exp (-1) - (2/3)*Real.exp (-1)^2 := by
    norm_num [sum_range_succ,inverseKernel,Nat.factorial]
    linear_combination (norm := ring) (-2+(3/2)*Real.exp (-1)-(2/3)*Real.exp (-1)^2)*er
  rw [eq,abs_le]
  have lo := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 4/11) r_bounds.1.le
  have hi := mul_self_le_mul_self (Real.exp_pos (-1)).le r_bounds.2.le
  constructor <;> nlinarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9,r_bounds.1,r_bounds.2]

theorem inverse_partial_bound (m : ℕ) (hm : 3≤ m) :
    |∑ j ∈ range (m+1), inverseKernel j| ≤ 4/3 := by
  rw [show m+1=4+(m-3) by omega,sum_range_add]
  calc
    _ ≤ _ := abs_add_le .. 
    _ ≤ 13/10 + (1/64:ℝ) := add_le_add partial_four
      ((Finset.abs_sum_le_sum_abs _ _).trans (inverse_four_tail _))
    _ ≤ _ := by norm_num

private theorem kernel_pos (n : ℕ) : 0 ≤ renewalKernel n := by
  unfold renewalKernel
  positivity

private theorem kernel_point (k : ℕ) : renewalKernel (2+k) ≤ (3/8:ℝ)^2*(3/8)^k := by
  have hs : HasSum (fun n : ℕ => (1:ℝ)/(n.factorial:ℝ)) (Real.exp 1) := by
    simpa only [one_pow,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  have prefix_le (n : ℕ) : ∑ j ∈ range n, (1:ℝ)/(j.factorial:ℝ) ≤ Real.exp 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => by positivity)
  calc
    _ ≤ Real.exp (-1)^(2+k+1)*Real.exp 1 :=
      mul_le_mul_of_nonneg_left (prefix_le _) (by positivity)
    _ = Real.exp (-1)^(2+k) := by rw [pow_succ]; linear_combination Real.exp (-1)^(2+k)*er
    _ ≤ (3/8:ℝ)^(2+k) := pow_le_pow_left₀ (Real.exp_pos _).le r_bounds.2.le _
    _ = _ := pow_add .. 

theorem kernel_partial_bound (n : ℕ) : ∑ j ∈ range n, |renewalKernel j| ≤ 1 := by
  simp only [abs_of_nonneg (kernel_pos _)]
  have g0 : renewalKernel 0 = Real.exp (-1) := by simp [renewalKernel]
  have g1 : renewalKernel 1 = Real.exp (-1)^2*2 := by norm_num [renewalKernel,sum_range_succ]
  calc
    _ ≤ ∑ j ∈ range (2+n), renewalKernel j := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun j _ _ => kernel_pos j)
    _ = Real.exp (-1) + Real.exp (-1)^2*2 + ∑ j ∈ range n, renewalKernel (2+j) := by
      rw [sum_range_add]; norm_num [sum_range_succ,g0,g1]
    _ ≤ Real.exp (-1) + Real.exp (-1)^2*2 + ∑ j ∈ range n, (3/8:ℝ)^2*(3/8)^j :=
      add_le_add le_rfl (sum_le_sum (fun j _ => kernel_point j))
    _ = Real.exp (-1) + Real.exp (-1)^2*2 + (3/8:ℝ)^2*(∑ j ∈ range n, (3/8:ℝ)^j) := by rw [← mul_sum]
    _ ≤ Real.exp (-1) + Real.exp (-1)^2*2 + (3/8:ℝ)^2*(1-3/8)⁻¹ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (geom_bound (3/8:ℝ) (by norm_num) (by norm_num) n) (by norm_num : 0 ≤ (3/8:ℝ)^2))
    _ ≤ 1 := by nlinarith [r_bounds.2,mul_self_le_mul_self (Real.exp_pos (-1)).le r_bounds.2.le]

theorem inverse_filtered_tail (n : ℕ) :
    ∑ j ∈ (range n).filter (3 ≤ ·), |inverseKernel j| ≤ 11/100 := by
  have sets : (range n).filter (3 ≤ ·) = Ico 3 n := by
    ext j
    simp [and_comm]
  rw [sets,sum_Ico_eq_sum_range]
  exact inverse_tail_bound _

theorem inverse_partial_norm (n : ℕ) : ∑ j ∈ range n, |inverseKernel j| ≤ 6 := by
  apply le_trans _ inverse_norm_less_six.le
  rw [← abs_inverseKernel_hasSum.tsum_eq]
  exact abs_inverseKernel_hasSum.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)

end OMA.Renewal375457

end

section

open Finset Filter Topology
open OMA.Renewal375457

namespace OMA.A375457Bound

theorem limit_from_prefix_and_diagonal_error (a : ℕ → ℝ)
    (initial : ∀ k ≤ 300, |a k/(k:ℝ)^k| ≤ 3)
    (step : ∀ k ≥ 299, (∀ i < k, |a i/(i:ℝ)^i| ≤ 3) →
      |(∑ d ∈ range (k+1), renewalKernel d*(a (k-d)/((k-d:ℕ):ℝ)^(k-d)))-1| ≤ 49/((k:ℝ)+1)) :
    Tendsto (fun n => a n/(n:ℝ)^n) atTop (𝓝 ((Real.exp 1-1)/Real.exp (Real.exp (-1)))) := by
  let b (n : ℕ) := a n/(n:ℝ)^n
  exact renewal_limit b (bootstrap_and_convergence b renewalKernel inverseKernel initial
    (renewal_inversion b) (fun k => kernel_partial_bound (k+1)) (fun k => inverse_partial_norm (k+1))
    (fun k hk => inverse_partial_bound k (by omega)) (fun k _ => inverse_filtered_tail (k+1)) step).2

end OMA.A375457Bound

end

section

open Finset Filter Topology
open OMA.Giant375457 OMA.Renewal375457

namespace OMA.A375457Bound

theorem diagonal_error_of_row (a : ℕ → ℝ) (m : ℕ) (hm : 299 ≤ m)
    (h0 : a 0=1) (h1 : a 1=1) (hb : ∀ i < m, |a i/(i:ℝ)^i| ≤ 3) :
    let n := m+1
    let b (i : ℕ) := a i/(i:ℝ)^i
    let P (j : ℕ) := prefixSum ((smallSeries a n)^m) j
    let S := prefixSum ((smallSeries a n)^n) n/(n:ℝ)
    let Q (d : ℕ) := if 2*(d+1)< n then rho n*weight n (d+1)*P (d+1) else 0
    rho n = rho n*S + ∑ d ∈ range (m+1), b (m-d)*Q d → Q 0 = renewalKernel 0 →
      |(∑ d ∈ range (m+1), renewalKernel d*b (m-d))-1| ≤ 49/((m:ℝ)+1) := by
  let n := m+1
  let b (i : ℕ) := a i/(i:ℝ)^i
  let P (j : ℕ) := prefixSum ((smallSeries a n)^m) j
  let S := prefixSum ((smallSeries a n)^n) n/(n:ℝ)
  let Q (d : ℕ) := if 2*(d+1)< n then rho n*weight n (d+1)*P (d+1) else 0
  change rho n = rho n*S + ∑ d ∈ range (m+1), b (m-d)*Q d → Q 0 = renewalKernel 0 → _
  intro hrow hpivot
  have hn : 300 ≤ n := by dsimp [n]; omega
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have ha (i : ℕ) (hi : i ≤ n/2) : |a i| ≤ 3*(i:ℝ)^i := by
    have him : i < m := by dsimp [n] at hi; omega
    have hpow : 0 < (i:ℝ)^i := by cases i <;> positivity
    have h := hb i him
    rw [abs_div,abs_of_pos hpow] at h
    exact (div_le_iff₀ hpow).mp h
  obtain ⟨hr,hr1,hscale⟩ := rho_estimates hn
  have hs : (n:ℝ)*|S| ≤ 3 := by
    dsimp only [S]
    rw [abs_div,abs_of_pos hnp,← mul_div_assoc,mul_div_cancel_left₀ _ hnp.ne']
    exact (small_prefix_sharp hn h0 h1 ha n n le_rfl).1
  have he (d : ℕ) (hd : d ∈ range (m+1)) (hdp : 0 < d) :
      (n:ℝ)*|Q d-renewalKernel d| * 3 ≤ envelope (d+1) := by
    let E := ∑ i ∈ range (d+1), (1:ℝ)/(i.factorial:ℝ)
    have hj : 2 ≤ d+1 := by omega
    have hK : renewalKernel d = Real.exp (-((d+1:ℕ):ℝ))*E := by
      simp only [E,renewalKernel_eq,Nat.cast_add,Nat.cast_one]
    rw [hK]
    apply scalar_row_envelope hn hj (factorial_prefix (j:=d+1))
    intro _
    have hd' : d+1 ≤ n := by simpa [n] using hd
    simpa [P,E,n] using small_vs_factorial hn h0 h1 ha hj hd'
  simpa only [n,Nat.cast_add,Nat.cast_one] using
    quantitative_row_error m (n:ℝ) (rho n) S b renewalKernel Q hnp hr hr1 hscale hs hb hrow hpivot he

end OMA.A375457Bound

end

section

open Finset PowerSeries
open OMA.Giant375457 OMA.Renewal375457

namespace OMA.A375457Bound

theorem normalized_row (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → prefixSum ((scaledSeries a n)^n) n = n)
    (m : ℕ) (hm : 299 ≤ m) :
    let n := m+1
    let b (i : ℕ) := a i/(i:ℝ)^i
    let P (j : ℕ) := prefixSum ((smallSeries a n)^m) j
    let S := prefixSum ((smallSeries a n)^n) n/(n:ℝ)
    let Q (d : ℕ) := if 2*(d+1)< n then rho n*weight n (d+1)*P (d+1) else 0
    (rho n = rho n*S + ∑ d ∈ range (m+1), b (m-d)*Q d) ∧ Q 0=renewalKernel 0 := by
  let n := m+1
  let b (i : ℕ) := a i/(i:ℝ)^i
  let P (j : ℕ) := prefixSum ((smallSeries a n)^m) j
  let S := prefixSum ((smallSeries a n)^n) n/(n:ℝ)
  let Q (d : ℕ) := if 2*(d+1)< n then rho n*weight n (d+1)*P (d+1) else 0
  change (_ = rho n*S + ∑ d ∈ range (m+1), b (m-d)*Q d) ∧ Q 0=renewalKernel 0
  have hn : 2< n := by dsimp [n]; omega
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  let raw (d : ℕ) := P (d+1) * (if n/2 < m-d then a (m-d)/(n:ℝ)^(m-d) else 0)
  have small_eq : prefixSum ((smallSeries a n)^n) n = S*(n:ℝ) := by
    dsimp only [S]; rw [div_mul_cancel₀ _ hn0]
  have orig := giant_diagonal a m
  rw [ha (m+1) (by omega)] at orig
  have diag : (n:ℝ) = S*(n:ℝ) + (n:ℝ)*(∑ d ∈ range (m+1), raw d) := by
    rw [← small_eq]
    simpa only [n,raw,P,Nat.cast_add,Nat.cast_one] using orig
  have hbase : (1:ℝ) = S+∑ d ∈ range (m+1), raw d := by
    apply mul_left_cancel₀ hn0
    calc
      (n:ℝ)*1 = (n:ℝ) := mul_one _
      _ = _ := diag
      _ = _ := by ring
  have scaled (i : ℕ) : b i*(i:ℝ)^i = a i := by
    dsimp [b]
    exact div_mul_cancel₀ _ (by cases i <;> positivity)
  have ratio (d : ℕ) : a (m-d)/(n:ℝ)^(m-d) = b (m-d)*weight n (d+1) := by
    have idx : n-(d+1)=m-d := by dsimp [n]; omega
    rw [weight, idx,div_pow, ← mul_div_assoc,scaled]
  constructor
  · calc
      rho n = rho n * 1 := (mul_one _).symm
      _ = rho n * (S+∑ d ∈ range (m+1), raw d) := congrArg (rho n * ·) hbase
      _ = _ := by
        rw [mul_add,mul_sum]
        congr 1
        apply sum_congr rfl
        intro d hd
        by_cases h : 2*(d+1)< n
        · have h' : n/2 < m-d := by dsimp [n] at *; omega
          simp only [raw,Q,if_pos h,if_pos h',ratio]
          ring
        · have h' : ¬n/2 < m-d := by dsimp [n] at *; omega
          simp [raw,Q,h,h']
  · have h0 := (diagonal_initial a ha).1
    have pc : constantCoeff (smallSeries a n) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [smallSeries,h0]
    have p1 : P 1 = 1 := by
      simp only [P,prefixSum,sum_range_one,coeff_zero_eq_constantCoeff_apply,map_pow,pc,one_pow]
    have gp : rho n * weight n 1 = Real.exp (-1) := by
      rw [rho,weight_factor (show 1< n by omega),← Real.exp_add,Nat.cast_one]
      congr 1
      ring
    simpa [Q,p1,show 2*1< n by omega,renewalKernel] using gp

end OMA.A375457Bound

end

section

open Filter Topology
open OMA.Giant375457

namespace OMA.A375457Bound

theorem registered_limit_from_seed (a : ℕ → ℝ) (ha : OMA.S_oeis_a375457.IsA375457 a)
    (initial : ∀ k ≤ 300, |a k/(k:ℝ)^k| ≤ 3) :
    Tendsto (fun n => a n/(n:ℝ)^n) atTop (𝓝 ((Real.exp 1-1)/Real.exp (Real.exp (-1)))) := by
  have hz := diagonal_initial a ha
  apply limit_from_prefix_and_diagonal_error a initial
  intro m hm prev
  obtain ⟨row,pivot⟩ := normalized_row a ha m hm
  exact diagonal_error_of_row a m hm hz.1 hz.2 prev row pivot

end OMA.A375457Bound

end

section

section
open Finset Polynomial
namespace OMA.FactorialPrefix

def reducePower (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % modulus
  | j+1, base, exponent =>
    let endbit := exponent % 2
    let residue := reducePower modulus j (base*base%modulus) (exponent/2)
    if endbit = 0 then residue else residue*base%modulus

theorem reducePower_correct (M j b e : ℕ) (h : e < 2^j) :
    reducePower M j b e = b^e % M := by
  induction j generalizing b e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, reducePower]
  | succ j ih =>
    have hlt : e/2 < 2^j := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using h
    have he : e = 2*(e/2) + e%2 := by omega
    rw [reducePower, ih _ _ hlt, ← Nat.pow_mod]
    by_cases hbit : e%2=0
    · rw [if_pos hbit, ← pow_two, ← pow_mul, show 2*(e/2)=e by omega]
    · rw [if_neg hbit, Nat.mod_mul_mod, ← pow_two, ← pow_mul, ← pow_succ,
        show 2*(e/2)+1=e by omega]

private theorem eval_split (P : ℕ[X]) (b : ℕ) : P.eval b = P.coeff 0 + b*(P.divX.eval b) := by
  conv_lhs => rw [← divX_mul_X_add P, eval_add, eval_mul, eval_X, eval_C]
  ac_rfl

theorem polynomial_digit (P : ℕ[X]) (b d : ℕ) (hb : 0 < b)
    (hs : ∀ j ≤ d, P.coeff j < b) : (P.eval b / b^d) % b = P.coeff d := by
  induction d generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hs 0 (Nat.zero_le _))]
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hh : P.eval b / b = P.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hs 0 (Nat.zero_le _)), Nat.zero_add]
    rw [hh]
    exact (ih P.divX (fun j hj => by rw [coeff_divX]; exact hs _ (by omega))).trans coeff_divX

private theorem geom_le (z d : ℕ) :
    (∑ j ∈ range (d+1), z^j) ≤ (z+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', pow_succ]
    simp_rw [pow_succ z]
    rw [← sum_mul]
    have := Nat.mul_le_mul_right z ih
    have hp : 1 ≤ (z+1)^d := Nat.one_le_pow _ _ (by omega)
    simp only [pow_zero]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add this hp

theorem coefficient_bound (P : ℕ[X]) (e M n : ℕ)
    (hP : ∀ j ≤ n, P.coeff j ≤ M^j) :
    ∀ d ≤ n, (P^e).coeff d ≤ (e*M)^d := by
  induction e with
  | zero =>
    intro d _
    cases d <;> simp [Polynomial.coeff_one]
  | succ e ih =>
    intro d hd
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ j ∈ range (d+1), (e^j * M^d) := by
        apply sum_le_sum
        intro j hj
        have h := Nat.le_of_lt_succ (mem_range.mp hj)
        calc
          _ ≤ (e*M)^j * M^(d-j) :=
            Nat.mul_le_mul (ih j (h.trans hd)) (hP _ ((Nat.sub_le _ _).trans hd))
          _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
      _ = (∑ j ∈ range (d+1), e^j)*M^d := (sum_mul ..).symm
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (geom_le _ _)

end OMA.FactorialPrefix
end

section
open Finset Polynomial

namespace OMA.FactorialPrefix

theorem pack_prefix_mod (x b n : ℕ) :
    (∑ i ∈ range (n+1), monomial i (x/b^i % b)).eval b = x % b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,eval_add,ih,eval_monomial,Nat.mod_pow_succ (k:=n+1)]
    rw [Nat.mul_comm (x / b ^ (n+1) % b)]

end OMA.FactorialPrefix
end

section
namespace OMA.Prefix375457

def width : Nat := 6100

/-- The digit of the product by the geometric polynomial is the cleared diagonal. -/
def checkRow (x m : Nat) : Bool :=
  let n := m+1
  let modulus := 1 <<< (width*n)
  let v := OMA.FactorialPrefix.reducePower modulus 9 (x % modulus) n
  let geometric := ((n^n <<< (width*n))-1) / ((n <<< width)-1)
  (((v*geometric % modulus) >>> (width*m)) == n^n) &&
    decide (((x >>> (width*m)) % (1 <<< width)) ≤ 3*m^m)

end OMA.Prefix375457
end

section
namespace OMA.Prefix375457


/-- Recover the next natural coefficient from the already known lower coefficients.
The separate row test checks the original identity even if subtraction or division
in this candidate computation would discard information. -/
def extendPrefix (x m : Nat) : Nat :=
  let n := m+1
  let shift := width*m
  let modulus := 1 <<< (width*n)
  let powered := OMA.FactorialPrefix.reducePower modulus 9 (x % modulus) n
  let geometric := ((n^n <<< (width*n))-1) / ((n <<< width)-1)
  let known := (powered*geometric % modulus) >>> shift
  x + (((n^n - known) / n) <<< shift)

def generatedWord : Nat → Nat
  | 0 => 1
  | m+1 => extendPrefix (generatedWord m) (m+1)

def certifiedWord (x : Nat) : Bool :=
  (x % (2^width) == 1) && (List.range 306).all (checkRow x)

def word : Nat := generatedWord 305

set_option maxRecDepth 8192 in
theorem generated_valid : certifiedWord word = true := by decide +kernel

theorem digit_zero : word % (2^width) = 1 := by
  have valid : (word % (2^width) == 1) = true :=
    (Bool.and_eq_true_iff.mp generated_valid).1
  exact beq_iff_eq.mp valid

theorem rows_valid (m : Nat) (hm : m ≤ 305) : checkRow word m = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp generated_valid).2 m
    (List.mem_range.mpr (by omega))


end OMA.Prefix375457
end

section
open Finset Polynomial OMA.FactorialPrefix

namespace OMA.Prefix375457

def digit (x i : ℕ) : ℕ := (x / (2^width)^i) % (2^width)

noncomputable def poly (x m : ℕ) : ℕ[X] :=
  ∑ i ∈ range (m+1), monomial i (digit x i)

noncomputable def geo (n m : ℕ) : ℕ[X] := ∑ i ∈ range (m+1), monomial i (n^i)

theorem coeff_poly (x m i : ℕ) (hi : i ≤ m) : (poly x m).coeff i = digit x i := by
  simp [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem coeff_geo (n m i : ℕ) (hi : i ≤ m) : (geo n m).coeff i = n^i := by
  simp [geo, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem digit_bound {x m : ℕ} (h : checkRow x m = true) : digit x m ≤ 3 * m^m := by
  have he := (Bool.and_eq_true_iff.mp h).2
  simpa only [decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.one_mul, pow_mul, digit] using he

theorem checked_diag (x : ℕ) (hz : x % (2^width) = 1)
    (valid : ∀ j ≤ 305, checkRow x j = true) (m : ℕ) (hm : m ≤ 305) :
    ((poly x m)^(m+1) * geo (m+1) m).coeff m = (m+1)^(m+1) := by
  let b := 2^width
  let n := m+1
  let P := poly x m
  let G := geo n m
  have hp : ∀ i ≤ m, P.coeff i ≤ (3*305)^i := by
    intro i hi
    rw [show P.coeff i = digit x i from coeff_poly _ _ _ hi]
    cases i with
    | zero => simp [digit,hz]
    | succ i =>
      calc
        _ ≤ 3*(i+1)^(i+1) := digit_bound (valid _ (hi.trans hm))
        _ ≤ 3^(i+1) * 305^(i+1) := Nat.mul_le_mul
          (by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ i+1)))
          (Nat.pow_le_pow_left (hi.trans hm) _)
        _ = _ := (mul_pow ..).symm
  have hbase : n*(3*305) ≤ 2^19 := by dsimp [n]; omega
  have hgeo : n ≤ 2^19 := by dsimp [n]; omega
  have sm : ∀ d ≤ m, (P^n*G).coeff d < b := by
    intro d hd
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ _i ∈ range (d+1), (2^19)^d := by
        apply sum_le_sum
        intro j hj
        have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [show G.coeff (d-j) = n^(d-j) from coeff_geo _ _ _ ((Nat.sub_le _ _).trans hd)]
        calc
          _ ≤ (2^19)^j * (2^19)^(d-j) := Nat.mul_le_mul
            ((coefficient_bound _ _ _ _ hp _ (hjd.trans hd)).trans (Nat.pow_le_pow_left hbase _))
            (Nat.pow_le_pow_left hgeo _)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjd]
      _ = (d+1)*2^(19*d) := by simp [pow_mul]
      _ ≤ 2^9 * 2^(19*d) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(9+19*d) := (pow_add ..).symm
      _ < b := Nat.pow_lt_pow_right (by decide) (by dsimp [width]; omega)
  have hval : P.eval b = x % b^(m+1) := pack_prefix_mod x b m
  have gb : 2 ≤ n*b := by
    have : 2 ≤ b := by exact Nat.le_self_pow (by decide) 2
    exact this.trans (by simpa only [one_mul] using Nat.mul_le_mul_right b (by dsimp [n]; omega : 1 ≤ n))
  have geval : G.eval b = ((n^n * b^n)-1)/(n*b-1) := by
    calc
      G.eval b = ∑ i ∈ range (m+1), (n*b)^i := by simp [G,geo,eval_finsetSum,mul_pow]
      _ = _ := by rw [Nat.geomSum_eq gb, mul_pow]
  have expr := (Bool.and_eq_true_iff.mp (valid m hm)).1
  simp only [beq_iff_eq, reducePower_correct _ _ _ _ (by omega : m+1 < 2^9),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, pow_mul, Nat.mod_mul_mod] at expr
  change ((((x % b^(m+1))^n) * (((n^n*b^n)-1)/(n*b-1))) % b^(m+1)) / b^m = _ at expr
  rw [← hval, ← geval, pow_succ b m, Nat.mod_mul_right_div_self] at expr
  have dg := polynomial_digit (P^n*G) b m (Nat.two_pow_pos _) sm
  rw [eval_mul, eval_pow] at dg
  exact dg.symm.trans expr

end OMA.Prefix375457
end

section
open Finset PowerSeries
namespace OMA.Prefix375457

private theorem multiplied_diagonal (a : ℕ → ℝ) (m : ℕ)
    (h : ∑ k ∈ range (m+1), coeff k ((mk (fun j => a j / ((m+1:ℕ):ℝ)^j))^(m+1)) = ((m+1:ℕ):ℝ)) :
    ∑ k ∈ range (m+1), coeff k ((mk a)^(m+1)) * ((m+1:ℕ):ℝ)^(m-k) = ((m+1:ℕ):ℝ)^(m+1) := by
  let q : ℝ := ((m+1:ℕ):ℝ)
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have sr : mk (fun j => a j / q^j) = rescale q⁻¹ (mk a) := by
    ext i
    simp [div_eq_inv_mul]
  change ∑ k ∈ range (m+1), coeff k ((mk (fun j => a j / q^j))^(m+1)) = q at h
  rw [sr, ← map_pow] at h
  calc
    _ = (∑ k ∈ range (m+1), coeff k (rescale q⁻¹ ((mk a)^(m+1)))) * q^m := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [coeff_rescale, show q^m = q^k*q^(m-k) by rw [← pow_add, Nat.add_sub_of_le hkm], inv_pow]
      change _ * q^(m-k) = _
      rw [mul_mul_mul_comm,inv_mul_cancel₀ (pow_ne_zero k hq),one_mul]
    _ = q^(m+1) := by rw [h,pow_succ']

private theorem first_difference (A V G : PowerSeries ℝ) (m n : ℕ) (hn : 0 < n)
    (hA : constantCoeff A = 1) (hV : constantCoeff V = 1) (hG : constantCoeff G = 1)
    (he : coeff m (A^n*G) = coeff m (V^n*G))
    (prev : ∀ i < m, coeff i A = coeff i V) : coeff m A = coeff m V := by
  let U : PowerSeries ℝ := ∑ i ∈ range n, A^i * V^(n-1-i)
  have hU : constantCoeff (U*G) = n := by simp [U,hA,hV,hG]
  have hid : (A-V) * (U*G) = A^n*G - V^n*G := by
    rw [← mul_assoc, show (A-V)*U = A^n-V^n from (Commute.all A V).mul_geom_sum₂ n, sub_mul]
  have hz : coeff m ((A-V)*(U*G)) = 0 := by rw [hid,map_sub,he,sub_self]
  rw [coeff_mul,sum_eq_single_of_mem (m,0) (by simp)] at hz
  · rw [map_sub,coeff_zero_eq_constantCoeff,hU] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hn.ne'))
  · rintro ⟨i,j⟩ hij hne
    have hsum : i+j=m := by simpa using hij
    have hi : i < m := by
      by_contra! hb
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [prev i hi]

theorem finite_agreement (x : ℕ) (hz : x % (2^width) = 1)
    (valid : ∀ j ≤ 305, checkRow x j = true) (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ range n, coeff k ((mk (fun j => a j / (n:ℝ)^j))^n) = (n:ℝ)) :
    ∀ m ≤ 305, a m = (digit x m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let n := m+1
    let A := mk a
    let lift (P : Polynomial ℕ) : PowerSeries ℝ := (P.map (Nat.castRingHom ℝ) : Polynomial ℝ)
    let V := lift (poly x m)
    let G := lift (geo n m)
    have hc (P : Polynomial ℕ) (i : ℕ) : coeff i (lift P) = (P.coeff i : ℝ) := by
      simp [lift,Polynomial.coeff_coe]
    have hV (i : ℕ) (hi : i ≤ m) : coeff i V = (digit x i : ℝ) := by
      rw [show V = lift (poly x m) from rfl,hc,coeff_poly _ _ _ hi]
    have hG (i : ℕ) (hi : i ≤ m) : coeff i G = (n:ℝ)^i := by
      rw [show G = lift (geo n m) from rfl,hc,coeff_geo _ _ _ hi,Nat.cast_pow]
    have hA0 : constantCoeff A = 1 := by simpa [A] using ha 1 (by decide)
    have hV0 : constantCoeff V = 1 := by simpa [coeff_zero_eq_constantCoeff,digit,hz] using hV 0 (Nat.zero_le _)
    have hG0 : constantCoeff G = 1 := by simpa [coeff_zero_eq_constantCoeff] using hG 0 (Nat.zero_le _)
    have model : coeff m (V^n * G) = (n:ℝ)^n := by
      have eq : V^n*G = lift ((poly x m)^n * geo n m) := by
        simp [V,G,lift,Polynomial.coe_mul,Polynomial.coe_pow]
      rw [eq,hc,checked_diag x hz valid m hm,Nat.cast_pow]
    have actual : coeff m (A^n*G) = (n:ℝ)^n := by
      rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [hG _ (Nat.sub_le m _)]
      exact multiplied_diagonal a m (ha (m+1) (by omega))
    simpa only [A,coeff_mk] using (first_difference A V G m n (by dsimp [n]; omega) hA0 hV0 hG0
      (actual.trans model.symm) (fun i hi => (by simpa [A] using ih i hi (by omega) :
        coeff i A = (digit x i : ℝ)).trans (hV i hi.le).symm)).trans (hV m le_rfl)

end OMA.Prefix375457
end

section
namespace OMA.Prefix375457

private theorem norm_from_nat (v m : ℕ) (hv : v ≤ 3*m^m) : |(v:ℝ)/(m:ℝ)^m| ≤ 3 := by
  have hden : 0 < (m:ℝ)^m := by cases m <;> positivity
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg v) hden.le)]
  exact (div_le_iff₀ hden).mpr (by exact_mod_cast hv)

private theorem bound_of_word (x : ℕ) (hz : x % (2^width) = 1)
    (hv : ∀ j ≤ 305, checkRow x j = true)
    (a : ℕ → ℝ) (ha : OMA.S_oeis_a375457.IsA375457 a)
    (m : ℕ) (hm : m ≤ 305) : |a m / (m : ℝ)^m| ≤ 3 := by
  rw [finite_agreement x hz hv a ha m hm]
  exact norm_from_nat _ _ (digit_bound (hv m hm))

set_option maxRecDepth 8192 in
theorem finite_start (a : ℕ → ℝ) (ha : OMA.S_oeis_a375457.IsA375457 a)
    (m : ℕ) (hm : m ≤ 305) : |a m / (m : ℝ)^m| ≤ 3 :=
  bound_of_word word digit_zero rows_valid a ha m hm

end OMA.Prefix375457
end

end

section

theorem OMA.solution : type_of% @OMA.S_oeis_a375457.main := by
  intro a ha
  apply OMA.A375457Bound.registered_limit_from_seed a ha
  intro m hm
  exact OMA.Prefix375457.finite_start a ha m (by omega)

end

section
open Finset Filter Topology OMA.Renewal375457

namespace OMA.A375457Bound

private theorem weighted_inverse_partial (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1)*|inverseKernel j|) ≤ 10 := by
  let r := Real.exp (-1)
  let M := (Real.exp 1 + 1) * Real.exp r
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 3/8 := by
    dsimp [r]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith [Real.exp_one_gt_d9]
  have hM : M < 11/2 := by
    have he := Real.exp_lt_two_add_div_two_sub hr (by linarith : r < 2)
    have he' : Real.exp r < 19/13 := he.trans ((div_lt_iff₀ (by linarith)).mpr (by linarith))
    have he1 : Real.exp 1 + 1 < 15/4 := by linarith [Real.exp_one_lt_d9]
    dsimp [M]
    exact (mul_lt_mul' he1.le he' (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have norm_sum (n : ℕ) : (∑ j ∈ range n, |inverseKernel j|) ≤ M := by
    change _ ≤ (Real.exp 1 + 1)*Real.exp (Real.exp (-1))
    rw [← abs_inverseKernel_hasSum.tsum_eq]
    exact abs_inverseKernel_hasSum.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  have abs_g (j : ℕ) : |inverseKernel j| = Real.exp 1*((j:ℝ)+1)*r^j/(j.factorial:ℝ) := by
    simp only [inverseKernel,r,abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
  have shift (j : ℕ) : ((j:ℝ)+1)*|inverseKernel (j+1)| ≤ 2*r*|inverseKernel j| := by
    rw [abs_g,abs_g,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hc : 0 ≤ Real.exp 1*r^j*r/(j.factorial:ℝ) := by positivity
    have hs : 0 < (j:ℝ)+1 := by positivity
    calc
      _ = (Real.exp 1*r^j*r/(j.factorial:ℝ))*((j:ℝ)+1+1) := by field_simp
      _ ≤ (Real.exp 1*r^j*r/j.factorial)*(2*((j:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hc
      _ = _ := by ring
  cases N with
  | zero => norm_num
  | succ n =>
    have hh : (∑ j ∈ range (n+1), (j:ℝ)*|inverseKernel j|) ≤ 2*r*M := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ]
      exact (sum_le_sum (fun i _ => shift i)).trans <|
        (mul_sum ..).symm.trans_le (mul_le_mul_of_nonneg_left (norm_sum n) (by positivity))
    simp only [add_mul,one_mul,sum_add_distrib]
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 2*r ≤ 3/4) hM0
    linarith [norm_sum (n+1)]

theorem weighted_inverse_summable : Summable (fun j : ℕ => ((j:ℝ)+1)*|inverseKernel j|) :=
  summable_of_sum_range_le (fun _ => by positivity) weighted_inverse_partial

theorem weighted_inverse_sum_le : (∑' j : ℕ, ((j:ℝ)+1)*|inverseKernel j|) ≤ 10 :=
  weighted_inverse_summable.tsum_le_of_sum_range_le weighted_inverse_partial

theorem renewal_rate_first_moment (b F : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ k : ℕ, |F k-1| ≤ D/((k:ℝ)+1))
    (hinv : ∀ n, b n = ∑ j ∈ range (n+1), inverseKernel j*F (n-j)) (n : ℕ) :
    ((n:ℝ)+1)*|b n-(Real.exp 1-1)/Real.exp (Real.exp (-1))| ≤
      (D+1)*(∑' j : ℕ, ((j:ℝ)+1)*|inverseKernel j|) := by
  let t (j : ℕ) := if j≤ n then inverseKernel j*F (n-j) else 0
  have rep (k : ℕ) : (∑ j ∈ range (n+1+k), t j) = b n := by
    induction k with
    | zero =>
      rw [hinv]
      exact sum_congr rfl (fun j hj => if_pos (by have := mem_range.mp hj; omega))
    | succ k ih =>
      rw [← Nat.add_assoc, sum_range_succ, ih]
      simp [t, show ¬ n+1+k ≤ n by omega]
  have point (j : ℕ) : ((n:ℝ)+1)*|t j-inverseKernel j| ≤
      (D+1)*(((j:ℝ)+1)*|inverseKernel j|) := by
    by_cases hj : j ≤ n
    · have hfac : t j-inverseKernel j = inverseKernel j*(F (n-j)-1) := by simp [t,hj]; ring
      have hsize : (n:ℝ)+1 ≤ ((j:ℝ)+1)*(((n-j:ℕ):ℝ)+1) := by
        rw [Nat.cast_sub hj]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr (show (j:ℝ) ≤ n by exact_mod_cast hj))]
      have hk : (((n-j:ℕ):ℝ)+1)*|F (n-j)-1| ≤ D := by
        have hp : 0 < ((n-j:ℕ):ℝ)+1 := by positivity
        simpa [mul_comm] using (le_div_iff₀ hp).mp (hF (n-j))
      rw [hfac, abs_mul]
      calc
        _ ≤ (((j:ℝ)+1)*(((n-j:ℕ):ℝ)+1))*(|inverseKernel j| *|F (n-j)-1|) :=
          mul_le_mul_of_nonneg_right hsize (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (((n-j:ℕ):ℝ)+1)*|F (n-j)-1| * (((j:ℝ)+1)*|inverseKernel j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hk.trans (by linarith)) (by positivity)
    · simp only [t,if_neg hj,zero_sub,abs_neg]
      have hj' : (n:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast (show n+1 ≤ j+1 by omega)
      calc
        _ ≤ ((j:ℝ)+1)*|inverseKernel j| := mul_le_mul_of_nonneg_right hj' (abs_nonneg _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  have finite (k : ℕ) : ((n:ℝ)+1)*|b n-∑ j ∈ range (n+1+k), inverseKernel j| ≤
      (D+1)*(∑' j : ℕ, ((j:ℝ)+1)*|inverseKernel j|) := by
    rw [← rep k, ← sum_sub_distrib]
    calc
      _ ≤ ((n:ℝ)+1)*∑ j ∈ range (n+1+k), |t j-inverseKernel j| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := mul_sum ..
      _ ≤ ∑ j ∈ range (n+1+k), (D+1)*(((j:ℝ)+1)*|inverseKernel j|) := sum_le_sum (fun j _ => point j)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted_inverse_summable.sum_le_tsum _ (fun _ _ => by positivity)) (by linarith)
  have lim := (inverseKernel_hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat (n+1))
  apply le_of_tendsto ((tendsto_const_nhds (x:=(n:ℝ)+1)).mul ((tendsto_const_nhds (x:=b n)).sub lim).abs)
  exact Eventually.of_forall (fun k => by simpa [Function.comp_def, Nat.add_comm k] using finite k)

theorem renewal_rate (b : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k : ℕ, |(∑ d ∈ range (k+1), renewalKernel d*b (k-d))-1| ≤ D/((k:ℝ)+1))
    (n : ℕ) : ((n:ℝ)+1)*|b n-(Real.exp 1-1)/Real.exp (Real.exp (-1))| ≤ (D+1)*10 :=
  (renewal_rate_first_moment b _ hD h (renewal_inversion b) n).trans
    (mul_le_mul_of_nonneg_left weighted_inverse_sum_le (by linarith))

end OMA.A375457Bound
end

section
open Finset OMA.Renewal375457

namespace OMA.A375457Bound

theorem rate_from_prefix_and_diagonal_error (b : ℕ → ℝ)
    (initial : ∀ k ≤ 300, |b k| ≤ 3)
    (step : ∀ k ≥ 299, (∀ i < k, |b i| ≤ 3) →
      |(∑ d ∈ range (k+1), renewalKernel d*b (k-d))-1| ≤ 49/((k:ℝ)+1))
    (n : ℕ) : ((n:ℝ)+1)*|b n-(Real.exp 1-1)/Real.exp (Real.exp (-1))| ≤ 12010 := by
  have allb := (bootstrap_and_convergence b renewalKernel inverseKernel initial
    (renewal_inversion b) (fun k => kernel_partial_bound (k+1)) (fun k => inverse_partial_norm (k+1))
    (fun k hk => inverse_partial_bound k (by omega)) (fun k _ => inverse_filtered_tail (k+1)) step).1
  apply (renewal_rate b (D:=1200) (by norm_num) ?_ n).trans (by norm_num)
  intro k
  have hk0 : (0:ℝ)< k+1 := by positivity
  by_cases late : 299 ≤ k
  · exact (step k late (fun i _ => allb i)).trans (div_le_div_of_nonneg_right (by norm_num) hk0.le)
  have Fbound : |∑ d ∈ range (k+1), renewalKernel d*b (k-d)| ≤ 3 := by
    calc
      _ ≤ ∑ d ∈ range (k+1), |renewalKernel d*b (k-d)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ d ∈ range (k+1), |renewalKernel d| * 3 := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (allb _) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; linarith [kernel_partial_bound (k+1)]
  have hdiff := (abs_sub (∑ d ∈ range (k+1), renewalKernel d*b (k-d)) (1:ℝ)).trans
    (show |∑ d ∈ range (k+1), renewalKernel d*b (k-d)| + |(1:ℝ)| ≤ 4 by rw [abs_one]; linarith)
  exact hdiff.trans <| (le_div_iff₀ hk0).mpr (by
    have hk : (k:ℝ) ≤ 298 := by exact_mod_cast (show k ≤ 298 by omega)
    linarith)

end OMA.A375457Bound
end

section

open OMA.Giant375457

namespace OMA.A375457Bound

/-- A uniform convergence rate for the normalized coefficients of OEIS A375457. -/
theorem registered_effective_rate (a : ℕ → ℝ) (ha : OMA.S_oeis_a375457.IsA375457 a) (n : ℕ) :
    |a n/(n:ℝ)^n-(Real.exp 1-1)/Real.exp (Real.exp (-1))| ≤ 12010/((n:ℝ)+1) := by
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  rw [mul_comm]
  apply rate_from_prefix_and_diagonal_error (fun k => a k/(k:ℝ)^k)
    (fun k hk => OMA.Prefix375457.finite_start a ha k (by omega))
  intro m hm prev
  have hz := diagonal_initial a ha
  obtain ⟨row,pivot⟩ := normalized_row a ha m hm
  exact diagonal_error_of_row a m hm hz.1 hz.2 prev row pivot

end OMA.A375457Bound

end
