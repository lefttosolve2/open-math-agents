import OMAStatements.S_mo_482640
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace Mathoverflow482640

/-- Canonical representative in `[0, 1)` of a point `p : AddCircle 1`. -/
noncomputable def circleRep (p : AddCircle (1 : ℝ)) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ (x : AddCircle (1 : ℝ)) = p}

/-- Parameters of a continuous orientation-preserving degree-`d` (`d >= 2`) two-slope piecewise
linear circle map with break points at `0` and `brk in (0, 1)`, expanding slope `slopeLeft > 1`
on `[0, brk]`, contracting slope `slopeRight in (0, 1)` on `[brk, 1]`, and lift value `base` at
`0`. -/
structure TwoSlopeMap where
  /-- Covering degree `d >= 2`. -/
  deg : ℕ
  /-- Interior break point `c in (0, 1)` separating the expanding and contracting branches. -/
  brk : ℝ
  /-- Expanding slope `a > 1` on `[0, c]`. -/
  slopeLeft : ℝ
  /-- Contracting slope `b in (0, 1)` on `[c, 1]`. -/
  slopeRight : ℝ
  /-- Value `F(0)` of the lift at the origin. -/
  base : ℝ
  /-- The covering degree is at least `2`. -/
  two_le_deg : 2 ≤ deg
  /-- The interior break point is strictly positive. -/
  brk_pos : 0 < brk
  /-- The interior break point is strictly less than `1`. -/
  brk_lt_one : brk < 1
  /-- The left branch slope is strictly greater than `1`. -/
  one_lt_slopeLeft : 1 < slopeLeft
  /-- The right branch slope is strictly positive. -/
  slopeRight_pos : 0 < slopeRight
  /-- The right branch slope is strictly less than `1`. -/
  slopeRight_lt_one : slopeRight < 1
  /-- Continuity of the degree-`d` circle map across integer translates of `0`. -/
  slope_balance : slopeLeft * brk + slopeRight * (1 - brk) = (deg : ℝ)

/-- Continuous strictly increasing degree-`P.deg` lift `F : Real -> Real` of `P : TwoSlopeMap`. -/
noncomputable def TwoSlopeMap.lift (P : TwoSlopeMap) (x : ℝ) : ℝ :=
  let m : ℤ := Int.floor x
  let u : ℝ := x - (m : ℝ)
  P.base + (P.deg : ℝ) * (m : ℝ) +
    if u ≤ P.brk then P.slopeLeft * u
    else P.slopeLeft * P.brk + P.slopeRight * (u - P.brk)

/-- Induced circle endomorphism `f : AddCircle 1 -> AddCircle 1` of `P : TwoSlopeMap`. -/
noncomputable def TwoSlopeMap.circleMap (P : TwoSlopeMap)
    (p : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  ((P.lift (circleRep p) : ℝ) : AddCircle (1 : ℝ))

/-- Standard degree-`d` expanding circle map `y |-> d * y mod 1` on `AddCircle 1`. -/
noncomputable def mulCircleMap (d : ℕ) (p : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  (((d : ℝ) * circleRep p : ℝ) : AddCircle (1 : ℝ))

/-- Canonical degree-`1` monotone semiconjugacy lift `H_P(x) = lim_{N -> infty} F^N(x) / d^N`
satisfying `H_P(F(x)) = d * H_P(x)` and `H_P(x + 1) = H_P(x) + 1`. -/
noncomputable def semiconjugacyLift (P : TwoSlopeMap) (x : ℝ) : ℝ :=
  x + ∑' N : ℕ,
    (P.lift (P.lift^[N] x) - (P.deg : ℝ) * P.lift^[N] x) / (P.deg : ℝ) ^ (N + 1)

/-- Canonical degree-`1` circle semiconjugacy `h_P : AddCircle 1 -> AddCircle 1` from
`P.circleMap` to `mulCircleMap P.deg`. -/
noncomputable def semiconjugacyCircle (P : TwoSlopeMap)
    (p : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  ((semiconjugacyLift P (circleRep p) : ℝ) : AddCircle (1 : ℝ))

/-- A continuous degree-`2` piecewise linear lift `F : Real -> Real` with `F 0 in [0, 1)`,
constant slope strictly greater than `1` on `[0, 1/2]`, and constant slope in `(0, 1)` on
`[1/2, 1]`. -/
def IsDegreeTwoPLLift (F : ℝ → ℝ) : Prop :=
  Continuous F ∧
    F 0 ∈ Set.Ico (0 : ℝ) 1 ∧
    (∀ x : ℝ, F (x + 1) = F x + 2) ∧
    ∃ a b : ℝ,
      1 < a ∧ 0 < b ∧ b < 1 ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x) ∧
        ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, F x = F (1 / 2) + b * (x - 1 / 2)

/-- `F : Real -> Real` is a lift of `f : AddCircle 1 -> AddCircle 1` under the quotient map. -/
def IsCircleLift (F : ℝ → ℝ) (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∀ x : ℝ, f (x : AddCircle (1 : ℝ)) = (F x : AddCircle (1 : ℝ))

/-- `p` is a periodic point of `f` of minimal (prime) period `n >= 1`. -/
def IsMinimalPeriod (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  1 ≤ n ∧ f^[n] p = p ∧ ∀ m : ℕ, 1 ≤ m → m < n → f^[m] p ≠ p

/-- `p` is a topologically attracting periodic point of `f` of minimal period `n`. -/
def IsAttractingPeriodicPoint (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  IsMinimalPeriod f p n ∧
    ∃ U : Set (AddCircle (1 : ℝ)),
      IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, Filter.Tendsto (fun m : ℕ => f^[m * n] q) Filter.atTop (nhds p)

/-- `f` has a unique attracting periodic cycle, represented by `p` of minimal period `n`. -/
def HasUniqueAttractingCycle (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Prop :=
  IsAttractingPeriodicPoint f p n ∧
    ∀ (q : AddCircle (1 : ℝ)) (m : ℕ),
      IsAttractingPeriodicPoint f q m → ∃ j : ℕ, j < n ∧ q = f^[j] p

/-- `p` reaches one of the two break points `0` or `brk` in `AddCircle 1` under some nonnegative
iterate of `f`. -/
def IsPreperiodicToBreak (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (brk : ℝ) (p : AddCircle (1 : ℝ)) : Prop :=
  ∃ m : ℕ, f^[m] p = (0 : AddCircle (1 : ℝ)) ∨ f^[m] p = (brk : AddCircle (1 : ℝ))

/-- Lifted `n`-th iterate return branch `G(x) = F^n(x) - k` fixing a lift `xf` with
`F^n(xf) = xf + k`. -/
noncomputable def returnLift (P : TwoSlopeMap) (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  P.lift^[n] x - (k : ℝ)

/-- Lifted immediate basin component around `xf` for `returnLift P n k`: the set of `y : Real`
with `returnLift^[m] y -> xf` as `m -> infty`. -/
def liftedImmediateComponent (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ) : Set ℝ :=
  {y : ℝ | Filter.Tendsto (fun m : ℕ => (returnLift P n k)^[m] y) Filter.atTop (nhds xf)}

/-- Immediate basin of attraction of the cycle of `(xf : AddCircle 1)` in `AddCircle 1`. -/
def immediateBasin (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ) : Set (AddCircle (1 : ℝ)) :=
  ⋃ j ∈ Set.Iio n,
    (fun x : ℝ => (x : AddCircle (1 : ℝ))) ''
      (P.lift^[j] '' liftedImmediateComponent P xf n k)

/-- Full basin of attraction of the periodic cycle of `p` under `f` in `AddCircle 1`. -/
def fullBasin (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {q : AddCircle (1 : ℝ) | ∃ j < n,
    Filter.Tendsto (fun m : ℕ => f^[m * n] q) Filter.atTop (nhds (f^[j] p))}

/-- Residual invariant set `K_f = AddCircle 1 \ fullBasin f p n` (the maximal chaotic repeller). -/
def chaoticRepeller (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  (fullBasin f p n)ᶜ

/-- Lifted residual invariant set in `Real` above `chaoticRepeller f p n`. -/
def liftedRepeller (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (p : AddCircle (1 : ℝ)) (n : ℕ) : Set ℝ :=
  {x : ℝ | (x : AddCircle (1 : ℝ)) ∈ chaoticRepeller f p n}

/-- A homeomorphism `h : AddCircle 1 ~=t AddCircle 1` is orientation-preserving if it admits a
continuous strictly increasing degree-`+1` lift `Phi : Real -> Real`. -/
def IsOrientPresHomeo (h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) : Prop :=
  ∃ Φ : ℝ → ℝ, Continuous Φ ∧ StrictMono Φ ∧ (∀ x : ℝ, Φ (x + 1) = Φ x + 1) ∧ IsCircleLift Φ h

/-- A homeomorphism `h : AddCircle 1 ~=t AddCircle 1` is orientation-reversing if it admits a
continuous strictly decreasing degree-`-1` lift `Phi : Real -> Real`. -/
def IsOrientRevHomeo (h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) : Prop :=
  ∃ Φ : ℝ → ℝ, Continuous Φ ∧ StrictAnti Φ ∧ (∀ x : ℝ, Φ (x + 1) = Φ x - 1) ∧ IsCircleLift Φ h

/-- Two circle maps `f, g : AddCircle 1 -> AddCircle 1` are topologically conjugate. -/
def AreTopologicallyConjugate (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
    ∀ p : AddCircle (1 : ℝ), h (f p) = g (h p)

/-- Two circle maps are orientation-preservingly topologically conjugate. -/
def AreOrientPresConjugate (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
    IsOrientPresHomeo h ∧ ∀ p : AddCircle (1 : ℝ), h (f p) = g (h p)

/-- Two circle maps are orientation-reversing topologically conjugate. -/
def AreOrientRevConjugate (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
    IsOrientRevHomeo h ∧ ∀ p : AddCircle (1 : ℝ), h (f p) = g (h p)

/-- Primitivity of a type `(d, n, k)`: `k / (d^n - 1) mod 1` has exact minimal period `n` under
multiplication by `d`, i.e., `(d^n - 1)` does not divide `k * (d^m - 1)` for `1 <= m < n`. -/
def IsPrimitiveType (d n : ℕ) (k : ℤ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ (((d : ℤ) ^ n - 1) ∣ k * ((d : ℤ) ^ m - 1))

/-- Arithmetic equivalence of types `(k_1, k_2)` classifying orientation-preserving topological
conjugacy in degree `d >= 2` and period `n >= 1`:
`k_2 == d^r * k_1 + m * ((d^n - 1) / (d - 1)) (mod d^n - 1)`. -/
def OrientPresTypeEquiv (d n : ℕ) (k₁ k₂ : ℤ) : Prop :=
  ∃ r < n, ∃ m : ℤ,
    (((d : ℤ) ^ n - 1) * ((d : ℤ) - 1)) ∣
      ((k₂ - (d : ℤ) ^ r * k₁) * ((d : ℤ) - 1) - m * ((d : ℤ) ^ n - 1))

/-- Arithmetic equivalence of types `(k_1, k_2)` classifying general (possibly orientation-reversing)
topological conjugacy in degree `d >= 2` and period `n >= 1`:
`k_2 == +- d^r * k_1 + m * ((d^n - 1) / (d - 1)) (mod d^n - 1)`. -/
def UnorientedTypeEquiv (d n : ℕ) (k₁ k₂ : ℤ) : Prop :=
  OrientPresTypeEquiv d n k₁ k₂ ∨ OrientPresTypeEquiv d n (-k₁) k₂

section
open Set Filter Function MeasureTheory Metric Int
open Finset (range prod_pos prod_range_succ mem_range mem_filter card_pos sum_const mul_sum
  mem_insert_of_mem)
open Nat (succ_mul mod_lt)
open Fin (last)
open List (ofFn)
open QuotientAddGroup (mk_surjective)
private alias q1a := le_rfl
private alias q1b := iterate_add_apply
private alias q1c := iterate_succ_apply'
private alias q1e := iterate_succ_apply
private alias q1f := Finset.mem_Ico
private alias q1g := sub_pos
private alias q1h := le_of_not_gt
private alias q1j := congrArg
private alias q1l := mul_comm
private alias q1o := lt_of_not_ge
private alias q1q := add_comm
private alias q1s := iterate_fixed
private alias q1t := tendsto_nhds_unique
private alias q1u := of_not_not
private alias q1v := lt_of_le_of_ne
private alias q1w := le_antisymm
private alias q1x := continuous_id
private alias q1A := tendsto_const_nhds
private alias q1B := mk_surjective
private alias q1D := min_le_right
private alias q1E := min_le_left
private alias q1F := floor_le
private alias q1O := Finset.sum_congr
private alias q1P := sub_nonneg
private alias q1Q := sub_lt_sub_right
private alias q1R := pow_ne_zero
private alias q1S := mem_iUnion₂
private alias q1T := lt_add_one
private alias q1U := eq_or_lt_of_le
private alias q10 := zero_lt_one
private alias q11 := Finset.prod_congr
private alias q12 := pow_succ'
private alias q13 := mul_le_mul_of_nonneg_right
private alias q14 := lt_floor_add_one
private alias q15 := le_max_left
private alias q16 := floor_eq_iff
private alias q17 := Nat.div_add_mod
private alias q18 := continuous_neg
private alias q19 := Nat.cast_nonneg
private alias q1a1 := Finset.mem_univ
private alias q1a9 := strictMono_int_of_lt_succ
private alias q1aA := disjoint_left
private alias q1aB := continuous_const
private alias q1aC := add_one_le_iff
private alias q1aD := Nat.sub_add_cancel
private alias q1aL := add_mul_emod_self_right
private alias q1aM := IsPeriodicPt.mul_const
private alias q1aR := tendsto_pow_atTop_nhds_zero_of_lt_one
private alias q1aS := tendsto_add_atTop_nat
private alias q1aT := mul_right_cancel₀
private alias q1aU := mul_div_cancel_left₀
private alias q1aV := Finset.mem_singleton
private alias q1aW := Fin.prod_univ_eq_prod_range
private theorem coe_eq_coe_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
 rw[QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff]
 exact⟨fun⟨m,h⟩=>⟨-m,by simp at h;push_cast;linarith⟩,fun⟨m,h⟩=>⟨-m,by simp;linarith⟩⟩
private alias q1d := coe_eq_coe_iff
private theorem q1N (x : ℝ) (m : ℤ) : ((x + m : ℝ) : AddCircle (1 : ℝ)) = x :=
 (q1d _ _).2 ⟨m,by ring1⟩
private theorem q1Z (x : ℝ) : circleRep (x : AddCircle (1 : ℝ)) = fract x := by
 have a:fract x∈{y:ℝ | 0≤y∧(y:AddCircle (1:ℝ))=x}:=
  ⟨fract_nonneg x,(q1d _ _).2 ⟨-floor x,by unfold fract;push_cast;ring1⟩⟩
 refine q1w (csInf_le ⟨0,fun _ h=>h.1⟩ a) (le_csInf ⟨_,a⟩ fun y ⟨_,b⟩=>?_)
 obtain⟨m,h⟩:=(q1d y x).1 b;set k:=m+floor x
 have:y=fract x+k:=by dsimp[k];unfold fract;push_cast;linarith
 have:(-1:ℤ)<k:=by exact_mod_cast(by linarith[fract_lt_one x]:(-1:ℝ)<k)
 linarith[show (0:ℝ)≤k by exact_mod_cast(by omega:0≤k)]
private theorem circleRep_mem_Ico (p : AddCircle (1 : ℝ)) :
    circleRep p ∈ Set.Ico (0 : ℝ) 1 := by
 obtain⟨x,rfl⟩:=q1B p;rw[q1Z];exact⟨fract_nonneg x,fract_lt_one x⟩
private theorem coe_circleRep (p : AddCircle (1 : ℝ)) :
    ((circleRep p : ℝ) : AddCircle (1 : ℝ)) = p := by
 obtain⟨x,rfl⟩:=q1B p;simp[q1Z,fract,sub_eq_add_neg]
private theorem circleRep_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    circleRep (x : AddCircle (1 : ℝ)) = x := by
 rw[q1Z,fract_eq_iff.2 ⟨hx.1,hx.2,0,by simp⟩]
private theorem isOpenMap_coe_circle :
    IsOpenMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
  QuotientAddGroup.isOpenMap_coe
private alias q1aI := isOpenMap_coe_circle
private theorem q1cc : Continuous fun x : ℝ => (x : AddCircle (1 : ℝ)) := continuous_quotient_mk'
private theorem q1ne {x y : ℝ} (hn : x ≠ y) (h : |x - y| < 1) :
    (x : AddCircle (1 : ℝ)) ≠ (y : AddCircle (1 : ℝ)) := fun e => by
 obtain⟨m,hm⟩:=(q1d x y).1 e;rw[hm,abs_lt]at h
 have:(-1:ℤ)<m:=by exact_mod_cast h.1
 have:m<1:=by exact_mod_cast h.2
 exact hn (by rw[show m=0 by omega,cast_zero]at hm;linarith)
private theorem q1nh (x : ℝ) {U : Set (AddCircle (1 : ℝ))} (b : IsOpen U)
    (a : (x : AddCircle (1 : ℝ)) ∈ U) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧ ∀ y ∈ Ioo (x - d) (x + d), (y : AddCircle (1 : ℝ)) ∈ U := by
 obtain⟨e,g,f⟩:=isOpen_iff.1 (b.preimage q1cc) x a;have:=q1E e (1/8)
 exact⟨min e (1/8),lt_min g (by norm_num),(q1D _ _).trans_lt (by norm_num),fun y c=>
  f (mem_ball.2 ((Real.dist_eq y x).symm▸abs_lt.2 ⟨by linarith[c.1],by linarith[c.2]⟩))⟩
private theorem lift_add_int (P : TwoSlopeMap) (x : ℝ) (m : ℤ) :
    P.lift (x + (m : ℝ)) = P.lift x + (P.deg : ℝ) * (m : ℝ) := by
 unfold TwoSlopeMap.lift;simp only[floor_add_intCast,cast_add,add_sub_add_right_eq_sub];ring1
private alias q1aG := lift_add_int
private theorem lift_add_one (P : TwoSlopeMap) (x : ℝ) :
    P.lift (x + 1) = P.lift x + (P.deg : ℝ) := by simpa using lift_add_int P x 1
private theorem lift_int (P : TwoSlopeMap) (m : ℤ) :
    P.lift (m : ℝ) = P.base + (P.deg : ℝ) * (m : ℝ) := by
 unfold TwoSlopeMap.lift;simp[P.brk_pos.le]
private theorem lift_on_left (P : TwoSlopeMap) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + P.brk)) :
    P.lift x = P.base + (P.deg : ℝ) * (m : ℝ) + P.slopeLeft * (x - (m : ℝ)) := by
 unfold TwoSlopeMap.lift
 simp only[q16.2 ⟨hx.1,by linarith[hx.2,P.brk_lt_one]⟩];rw[if_pos (by linarith[hx.2])]
private alias q1y := lift_on_left
private theorem lift_on_right (P : TwoSlopeMap) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc ((m : ℝ) + P.brk) ((m : ℝ) + 1)) :
    P.lift x = P.base + (P.deg : ℝ) * (m : ℝ) +
      P.slopeLeft * P.brk + P.slopeRight * (x - (m : ℝ) - P.brk) := by
 rcases q1U hx.2 with rfl|a
 · rw[show (m:ℝ)+1=((m+1:ℤ):ℝ) by push_cast;ring1,lift_int];push_cast;linarith[P.slope_balance]
 · unfold TwoSlopeMap.lift;simp only[q16.2 ⟨by linarith[hx.1,P.brk_pos],a⟩]
   split_ifs with h
   · rw[show x-(m:ℝ)=P.brk by linarith[hx.1]];ring1
   · ring1
private alias q1r := lift_on_right
private theorem q1a0 (P : TwoSlopeMap) : 0 < P.slopeLeft := q10.trans P.one_lt_slopeLeft
private theorem q1ab (P : TwoSlopeMap) : P.slopeRight ≤ P.slopeLeft :=
 (P.slopeRight_lt_one.trans P.one_lt_slopeLeft).le
private theorem q1lp (P : TwoSlopeMap) {x y : ℝ} (h : x ≤ y) :
    P.slopeRight * (y - x) ≤ P.lift y - P.lift x ∧ P.lift y - P.lift x ≤ P.slopeLeft * (y - x) := by
 let Q u v:=P.slopeRight*(v-u)≤P.lift v-P.lift u∧ P.lift v-P.lift u≤P.slopeLeft*(v-u)
 have hb:=q1ab P;have f:∀ (m:ℤ) {u v:ℝ},m≤u→u≤v→v≤m+1→Q u v:=fun m u v e c d=>by
  dsimp only[Q];by_cases b:v≤m+P.brk
  · rw[q1y P m ⟨e.trans c,b⟩,q1y P m ⟨e,c.trans b⟩];exact⟨by nlinarith,by linarith⟩
  · by_cases a:(m:ℝ)+P.brk≤u
    · rw[q1r P m ⟨a.trans c,d⟩,q1r P m ⟨a,c.trans d⟩];exact⟨by linarith,by nlinarith⟩
    · rw[q1y P m ⟨e,le_of_not_ge a⟩,q1r P m ⟨le_of_not_ge b,d⟩];exact⟨by nlinarith,by nlinarith⟩
 suffices ∀ (k:ℕ) {u},u≤y→floor y-floor u=k→Q u y from
  this _ h (toNat_of_nonneg (q1P.2 (floor_mono h))).symm
 intro k;induction k with
 | zero=>intro u i l;exact f _ (q1F u) i ((show floor y=floor u by omega)▸(q14 y).le)
 | succ j g=>
  intro u _ l;have b:=f _ (q1F u) (q14 u).le q1a
  have a:=g (u:=((floor u+1:ℤ):ℝ)) ((cast_le.2 (by omega)).trans (q1F y))
   (by rw[floor_intCast];omega)
  dsimp only[Q]at b a ⊢;rw[cast_add,cast_one]at a;exact⟨by linarith,by linarith⟩
private theorem strictMono_lift (P : TwoSlopeMap) : StrictMono P.lift := fun _ _ h => by
 linarith[(q1lp P h.le).1,mul_pos P.slopeRight_pos (q1g.2 h)]
private alias q1m := strictMono_lift
private theorem continuous_lift (P : TwoSlopeMap) : Continuous P.lift :=
 (LipschitzWith.of_dist_le_mul (K:=Real.toNNReal P.slopeLeft) fun x y=>by
  wlog h:y≤x generalizing x y;· simpa[dist_comm] using this y x (le_of_not_ge h)
  rw[Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (q1a0 P).le,abs_of_nonneg (q1P.2 h),
   abs_of_nonneg (q1P.2 ((q1m P).monotone h))];exact(q1lp P h).2).continuous
private alias q1aP := continuous_lift
private theorem q1sj (P : TwoSlopeMap) : Surjective P.lift := fun y => by
 have hd:(2:ℝ)≤P.deg:=by exact_mod_cast P.two_le_deg
 obtain⟨M,hM⟩:=exists_nat_gt |y-P.base|;have ha:=abs_lt.1 hM
 have h1:=lift_int P (-M);have h2:=lift_int P M;push_cast at h1 h2
 exact(intermediate_value_Icc (by linarith[q19 (α:=ℝ) M] : -(M:ℝ)≤M)
  (q1aP P).continuousOn ⟨by rw[h1];nlinarith,by rw[h2];nlinarith⟩).imp fun _ h=>h.2
private noncomputable def liftOrderIso (P : TwoSlopeMap) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective P.lift (strictMono_lift P) (q1sj P)
private theorem iterate_lift_add_int (P : TwoSlopeMap) (n : ℕ) (x : ℝ) (m : ℤ) :
    P.lift^[n] (x + (m : ℝ)) = P.lift^[n] x + (P.deg : ℝ) ^ n * (m : ℝ) := by
 induction n generalizing x m with
 | zero=>simp
 | succ n a=>
  simp only[q1e,q1aG];rw[show (P.deg:ℝ)*m=(((P.deg:ℤ)*m:ℤ):ℝ) by push_cast;ring1,a];push_cast;ring1
private alias q1a7 := iterate_lift_add_int
private theorem q1M (P : TwoSlopeMap) (n : ℕ) : StrictMono (P.lift^[n]) := (q1m P).iterate n
private theorem q1C (P : TwoSlopeMap) (n : ℕ) : Continuous (P.lift^[n]) := (q1aP P).iterate n
private theorem q1p (P : TwoSlopeMap) : (0 : ℝ) < P.deg := by
 exact_mod_cast(by linarith[P.two_le_deg]:0<P.deg)
private theorem isCircleLift_circleMap (P : TwoSlopeMap) :
    IsCircleLift P.lift P.circleMap := fun x => by
 rw[TwoSlopeMap.circleMap,q1Z,show fract x=x+(-floor x:ℤ) by unfold fract;push_cast;ring1,q1aG]
 simpa[neg_mul] using q1N (P.lift x) (-(P.deg:ℤ)*floor x)
private alias q1aO := isCircleLift_circleMap
private theorem iterate_circleMap_coe (P : TwoSlopeMap) (n : ℕ) (x : ℝ) :
    P.circleMap^[n] (x : AddCircle (1 : ℝ)) = (P.lift^[n] x : AddCircle (1 : ℝ)) := by
 induction n generalizing x with
 | zero=>rfl
 | succ n a=>rw[q1e,q1e,q1aO,a]
private alias q1i := iterate_circleMap_coe
private theorem continuous_circleMap (P : TwoSlopeMap) : Continuous P.circleMap :=
 continuous_coinduced_dom.2 ((q1cc.comp (q1aP P)).congr fun x=>(q1aO P x).symm)
private alias q1aQ := continuous_circleMap
private theorem isCircleLift_mulCircleMap (d : ℕ) :
    IsCircleLift (fun x : ℝ => (d : ℝ) * x) (mulCircleMap d) := fun x => by
 rw[mulCircleMap,q1Z,q1d];exact⟨-(d:ℤ)*floor x,by unfold fract;push_cast;ring1⟩
/-- Existence, regularity, equivariance, and uniqueness of the canonical degree-`1` monotone
semiconjugacy `semiconjugacyLift P` from `P.lift` to `x |-> P.deg * x` (and of the induced circle
semiconjugacy `semiconjugacyCircle P` from `P.circleMap` to `mulCircleMap P.deg`). -/
theorem semiconjugacyLift_spec (P : TwoSlopeMap) :
    Continuous (semiconjugacyLift P) ∧
      Monotone (semiconjugacyLift P) ∧
      (∀ x : ℝ, semiconjugacyLift P (x + 1) = semiconjugacyLift P x + 1) ∧
      (∀ x : ℝ, semiconjugacyLift P (P.lift x) = (P.deg : ℝ) * semiconjugacyLift P x) ∧
      (∀ x : ℝ, Filter.Tendsto (fun N : ℕ => P.lift^[N] x / (P.deg : ℝ) ^ N)
        Filter.atTop (nhds (semiconjugacyLift P x))) ∧
      IsCircleLift (semiconjugacyLift P) (semiconjugacyCircle P) ∧
      (∀ p : AddCircle (1 : ℝ),
        semiconjugacyCircle P (P.circleMap p) =
          mulCircleMap P.deg (semiconjugacyCircle P p)) ∧
      ∀ H : ℝ → ℝ, (∃ C : ℝ, ∀ x : ℝ, |H x - x| ≤ C) →
        (∀ x : ℝ, H (P.lift x) = (P.deg : ℝ) * H x) → H = semiconjugacyLift P := by
 let T:=P.base
 have hd2:(2:ℝ)≤P.deg:=by exact_mod_cast P.two_le_deg
 have d:(0:ℝ)<P.deg:=by linarith
 have k:(P.deg:ℝ)⁻¹ < 1:=inv_lt_one_of_one_lt₀ (by linarith);set B:=|T| + P.slopeLeft+P.deg
 have e:∀ N x,‖(P.lift (P.lift^[N] x)-P.deg*P.lift^[N] x)/(P.deg:ℝ)^(N+1)‖≤
     B*(P.deg:ℝ)⁻¹ ^ (N+1):=fun N x=>by
  set y:=P.lift^[N] x;have t:=fract_nonneg y;have h1:=(fract_lt_one y).le
  have n:=q1lp P t;rw[show P.lift 0=T by simpa using lift_int P 0,sub_zero]at n
  rw[Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos d _),div_eq_mul_inv,←inv_pow,
   show P.lift y-P.deg*y=P.lift (fract y)-P.deg*fract y by
    conv_lhs=>rw[←fract_add_floor y,q1aG]
    ring1]
  refine q13 (abs_le.2 ?_) (by positivity);have:=P.one_lt_slopeLeft;have:=P.slopeRight_pos
  exact⟨by nlinarith[neg_le_abs T],by nlinarith[le_abs_self T]⟩
 have f:Summable (fun N=>B*((P.deg:ℝ)⁻¹)^(N+1)):=
  ((summable_geometric_of_lt_one (by positivity) k).comp_injective Nat.succ_injective).mul_left B
 have a:∀ x,Tendsto (fun N=>P.lift^[N] x/(P.deg:ℝ)^N) atTop (nhds (semiconjugacyLift P x)):=fun x=>
  (((Summable.of_norm_bounded f fun N=>e N x).hasSum.tendsto_sum_nat).const_add x).congr
   fun M=>by
    induction M with
    | zero=>simp
    | succ M j=>
     rw[Finset.sum_range_succ,←add_assoc,j,q1c,pow_succ]
     have:=d.ne';have:=q1R M d.ne';field_simp;ring1
 have q:=
  q1x.add (continuous_tsum (fun N=>by
   have c:=q1C P N
   exact(((q1aP P).comp c).sub (q1aB.mul c)).div_const _) f e)
 have l:Monotone (semiconjugacyLift P):=fun x y h=>
  le_of_tendsto_of_tendsto (a x) (a y) (Eventually.of_forall fun N=>
   div_le_div_of_nonneg_right ((q1M P N).monotone h) (by positivity))
 have g:∀ (x:ℝ) (m:ℤ),semiconjugacyLift P (x+m)=semiconjugacyLift P x+m:=
  fun x m=>q1t (a _) (((a x).add q1A).congr fun N=>by rw[q1a7,add_div,q1aU _ (q1R N d.ne')])
 have i:∀ x,semiconjugacyLift P (P.lift x)=P.deg*semiconjugacyLift P x:=fun x=>
  q1t (a _) ((((a x).comp (q1aS 1)).const_mul _).congr fun N=>by
   dsimp only[comp_def];rw[q1e,pow_succ];have:=d.ne';field_simp)
 have b:IsCircleLift (semiconjugacyLift P) (semiconjugacyCircle P):=fun x=>by
  rw[semiconjugacyCircle,q1Z,
   show fract x=x+(-floor x:ℤ) by unfold fract;push_cast;ring1,g];exact q1N _ _
 refine⟨q,l,fun x=>by simpa using g x 1,i,a,b,fun p=>?_,fun H ⟨C,s⟩ r=>?_⟩
 · obtain⟨x,rfl⟩:=q1B p;rw[q1aO,b,b,isCircleLift_mulCircleMap,i]
 · have o:∀ N x,H (P.lift^[N] x)=(P.deg:ℝ)^N*H x:=fun N x=>by
    induction N with|zero=>simp|succ N j=>rw[q1c,r,j,q12];ring1
   ext x;refine q1t ?_ (a x)
   suffices Tendsto (fun N=>P.lift^[N] x/(P.deg:ℝ)^N-H x) atTop (nhds 0) by
    simpa using this.add (q1A (x:=H x))
   refine squeeze_zero_norm (fun N=>?_) (by simpa using(q1aR (by positivity) k).const_mul (max C 0))
   rw[Real.norm_eq_abs,show P.lift^[N] x/(P.deg:ℝ)^N-H x =
    -(H (P.lift^[N] x)-P.lift^[N] x)/(P.deg:ℝ)^N by rw[o,neg_sub,sub_div,q1aU _ (q1R N d.ne')],
    abs_div,abs_neg,abs_of_pos (pow_pos d N),div_eq_mul_inv,←inv_pow]
   exact q13 ((s _).trans (q15 _ _)) (by positivity)
private alias q1a2 := semiconjugacyLift_spec
private theorem q1H (P : TwoSlopeMap) : Monotone (semiconjugacyLift P) := (q1a2 P).2.1
private theorem semiconjugacyLift_add_int (P : TwoSlopeMap) (x : ℝ) (m : ℤ) :
    semiconjugacyLift P (x + (m : ℝ)) = semiconjugacyLift P x + (m : ℝ) := by
 have a:=(q1a2 P).2.2.2.2.1;have b:=(q1p P).ne'
 exact q1t (a _) (((a x).add q1A).congr fun N=>by rw[q1a7,add_div,q1aU _ (q1R N b)])
private alias q1a3 := semiconjugacyLift_add_int
private theorem semiconjugacyLift_iterate (P : TwoSlopeMap) (n : ℕ) (x : ℝ) :
    semiconjugacyLift P (P.lift^[n] x) = (P.deg : ℝ) ^ n * semiconjugacyLift P x := by
 induction n with
 | zero=>simp
 | succ n a=>rw[q1c,(q1a2 P).2.2.2.1,a,q12];ring1
private alias q1k := semiconjugacyLift_iterate
private def isIntPt (x : ℝ) : Prop :=
  x = (Int.floor x : ℝ)
private def isBrkPt (P : TwoSlopeMap) (x : ℝ) : Prop :=
  x - (Int.floor x : ℝ) = P.brk
private def isAnyBreak (P : TwoSlopeMap) (x : ℝ) : Prop :=
  isIntPt x ∨ isBrkPt P x
private theorem isIntPt_iff_coe_zero (x : ℝ) :
    isIntPt x ↔ (x : AddCircle (1 : ℝ)) = 0 := by
 let T:=AddCircle (1:ℝ);refine⟨fun h=>by rw[h];simp,fun h=>?_⟩
 rw[show (0:T)=((0:ℝ):T) by simp,q1d]at h
 obtain⟨m,a⟩:=h;rw[sub_zero]at a;rw[isIntPt,a,floor_intCast]
private alias q1X := isIntPt_iff_coe_zero
private theorem isBrkPt_iff_coe_brk (P : TwoSlopeMap) (x : ℝ) :
    isBrkPt P x ↔ (x : AddCircle (1 : ℝ)) = (P.brk : AddCircle (1 : ℝ)) := by
 refine⟨fun h=>(q1d _ _).2 ⟨floor x,by unfold isBrkPt at h;linarith⟩,fun h=>?_⟩
 obtain⟨m,hm⟩:=(q1d x P.brk).1 h;unfold isBrkPt
 rw[q16.2 ⟨by linarith[P.brk_pos],by linarith[P.brk_lt_one]⟩];linarith
private alias q1aJ := isBrkPt_iff_coe_brk
private noncomputable def leftSlope (P : TwoSlopeMap) (x : ℝ) : ℝ :=
  if 0 < x - (Int.floor x : ℝ) ∧ x - (Int.floor x : ℝ) ≤ P.brk then
    P.slopeLeft
  else
    P.slopeRight
private noncomputable def rightSlope (P : TwoSlopeMap) (x : ℝ) : ℝ :=
  if x - (Int.floor x : ℝ) < P.brk then P.slopeLeft else P.slopeRight
private theorem leftSlope_pos (P : TwoSlopeMap) (x : ℝ) : 0 < leftSlope P x := by
 unfold leftSlope;split_ifs;exacts[q1a0 P,P.slopeRight_pos]
private theorem rightSlope_pos (P : TwoSlopeMap) (x : ℝ) : 0 < rightSlope P x := by
 unfold rightSlope;split_ifs;exacts[q1a0 P,P.slopeRight_pos]
private theorem q1Y (P : TwoSlopeMap) {x : ℝ} (h : isIntPt x) :
    leftSlope P x = P.slopeRight ∧ rightSlope P x = P.slopeLeft := by
 simp[leftSlope,rightSlope,sub_eq_zero.2 h,P.brk_pos]
private theorem q1sb (P : TwoSlopeMap) {x : ℝ} (h : isBrkPt P x) :
    leftSlope P x = P.slopeLeft ∧ rightSlope P x = P.slopeRight := by
 unfold leftSlope rightSlope;rw[h];simp[P.brk_pos]
private theorem leftSlope_eq_rightSlope_of_not_break (P : TwoSlopeMap) {x : ℝ}
    (hx : ¬ isAnyBreak P x) : leftSlope P x = rightSlope P x := by
 have a:0<x-floor x:=q1v (q1P.2 (q1F x)) (sub_ne_zero.2 fun h=>hx (Or.inl h)).symm
 unfold leftSlope rightSlope;by_cases h:x-floor x<P.brk
 · rw[if_pos ⟨a,h.le⟩,if_pos h]
 · rw[if_neg fun g=>hx (Or.inr (q1w g.2 (q1h h))),if_neg h]
private alias q1aH := leftSlope_eq_rightSlope_of_not_break
private theorem rightSlope_le_leftSlope_of_not_int (P : TwoSlopeMap) {x : ℝ}
    (hx : ¬ isIntPt x) : rightSlope P x ≤ leftSlope P x := by
 by_cases h:isBrkPt P x
 · rw[(q1sb P h).1,(q1sb P h).2];exact q1ab P
 · exact(q1aH P (·.elim hx h)).symm.le
private theorem lift_left_affine (P : TwoSlopeMap) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (x - δ) x, P.lift y = P.lift x + leftSlope P x * (y - x) := by
 set m:=floor x;have c:=q1F x;have d:=q14 x
 rcases q1U (q1P.2 c) with e|b
 · exact⟨1-P.brk,q1g.2 P.brk_lt_one,fun y a=>by
    rw[(q1Y P (by linarith:x=m)).1,q1r P (m-1) ⟨by push_cast;linarith[a.1],by
      push_cast;linarith[a.2]⟩,
     q1r P (m-1) ⟨by push_cast;linarith[P.brk_lt_one],by push_cast;linarith⟩];ring1⟩
 · by_cases h:x-m≤P.brk
   · exact⟨x-m,b,fun y a=>by rw[show leftSlope P x=_ from if_pos ⟨b,h⟩,
      q1y P m ⟨by linarith[a.1],by linarith[a.2]⟩,q1y P m ⟨c,by linarith⟩];ring1⟩
   · exact⟨x-m-P.brk,by linarith,fun y a=>by rw[show leftSlope P x=_ from if_neg fun g=>h g.2,
      q1r P m ⟨by linarith[a.1],by linarith[a.2]⟩,q1r P m ⟨by linarith,d.le⟩];ring1⟩
private theorem lift_right_affine (P : TwoSlopeMap) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc x (x + δ), P.lift y = P.lift x + rightSlope P x * (y - x) := by
 set m:=floor x;have c:=q1F x;have b:=q14 x;by_cases h:x-m<P.brk
 · exact⟨P.brk-(x-m),q1g.2 h,fun y a=>by rw[show rightSlope P x=_ from if_pos h,
    q1y P m ⟨c.trans a.1,by linarith[a.2]⟩,q1y P m ⟨c,by linarith⟩];ring1⟩
 · exact⟨m+1-x,q1g.2 b,fun y a=>by rw[show rightSlope P x=_ from if_neg h,
    q1r P m ⟨by linarith[a.1],by linarith[a.2]⟩,q1r P m ⟨by linarith,b.le⟩];ring1⟩
private theorem lift_affine_of_no_break (P : TwoSlopeMap) {u v : ℝ} (huv : u < v)
    (hnb : ∀ z ∈ Set.Ioo u v, ¬ isAnyBreak P z) :
    (∀ x ∈ Set.Icc u v, P.lift x = P.lift u + rightSlope P u * (x - u)) ∧
      leftSlope P v = rightSlope P u := by
 set m:=floor u;have i:=q1F u;have d:=q14 u;by_cases h:u-m<P.brk
 · have c:v≤m+P.brk:=by
    by_contra g;exact hnb (m+P.brk) ⟨by linarith,q1o g⟩ (Or.inr (by
     unfold isBrkPt;rw[q16.2 ⟨by linarith[P.brk_pos],by linarith[P.brk_lt_one]⟩];ring1))
   have b:rightSlope P u=P.slopeLeft:=if_pos h
   refine⟨fun x a=>by rw[b,q1y P m ⟨by linarith[a.1],by linarith[a.2]⟩,
    q1y P m ⟨i,by linarith⟩];ring1,?_⟩
   rw[b];unfold leftSlope;rw[q16.2 ⟨by linarith,by linarith[P.brk_lt_one]⟩]
   exact if_pos ⟨by linarith,by linarith⟩
 · have c:v≤m+1:=by
    by_contra g;exact hnb ((m+1:ℤ):ℝ) ⟨by push_cast;exact d,by push_cast;linarith⟩
     (Or.inl (by rw[isIntPt,floor_intCast]))
   have b:rightSlope P u=P.slopeRight:=if_neg h
   refine⟨fun x a=>by rw[b,q1r P m ⟨by linarith[a.1],by linarith[a.2]⟩,
    q1r P m ⟨by linarith,d.le⟩];ring1,?_⟩
   rw[b];rcases q1U c with e|f
   · exact(q1Y P (by rw[show v=((m+1:ℤ):ℝ) by push_cast;exact e,isIntPt,floor_intCast])).1
   · unfold leftSlope;rw[q16.2 ⟨by linarith,f⟩];exact if_neg fun g=>by linarith[g.2]
private alias q1aX := lift_affine_of_no_break
private noncomputable def iterLeftSlope (P : TwoSlopeMap) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, leftSlope P (P.lift^[j] x)
private noncomputable def iterRightSlope (P : TwoSlopeMap) (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, rightSlope P (P.lift^[j] x)
private theorem q1il {s : ℝ → ℝ} (a : ∀ x, 0 < s x) (P : TwoSlopeMap) (e : ℝ)
    (b : ∀ z, ∃ d > 0, ∀ t ∈ Icc (0 : ℝ) d, P.lift (z + e * t) = P.lift z + s z * (e * t))
    (n : ℕ) (x : ℝ) : ∃ d > 0, ∀ t ∈ Icc (0 : ℝ) d,
      P.lift^[n] (x + e * t) = P.lift^[n] x + (∏ j ∈ range n, s (P.lift^[j] x)) * (e * t) := by
 induction n with
 | zero=>exact⟨1,q10,fun _ _=>by simp⟩
 | succ n i=>
  obtain⟨o,h,l⟩:=i;obtain⟨m,g,k⟩:=b (P.lift^[n] x)
  set S:=∏ j∈range n,s (P.lift^[j] x);have f:0<S:=prod_pos fun _ _=>a _
  refine⟨min o (m/S),lt_min h (div_pos g f),fun t c=>?_⟩
  rw[q1c,l t ⟨c.1,c.2.trans (q1E _ _)⟩,
   show S*(e*t)=e*(S*t) by ring1,k _ ⟨mul_nonneg f.le c.1,
    (le_div_iff₀' f).1 (c.2.trans (q1D _ _))⟩,q1c,prod_range_succ];ring1
private theorem iterate_lift_left_affine (P : TwoSlopeMap) (n : ℕ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (x - δ) x,
        P.lift^[n] y = P.lift^[n] x + iterLeftSlope P n x * (y - x) :=
 let⟨d,p,f⟩:=q1il (leftSlope_pos P) P (-1) (fun z=>let⟨d,p,f⟩:=lift_left_affine P z
  ⟨d,p,fun t ht=>by simpa[sub_eq_add_neg] using f (z-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩⟩) n x
 ⟨d,p,fun y hy=>by simpa[iterLeftSlope,sub_eq_add_neg] using f (x-y) ⟨by linarith[hy.2],by
   linarith[hy.1]⟩⟩
private alias q1J := iterate_lift_left_affine
private theorem iterate_lift_right_affine (P : TwoSlopeMap) (n : ℕ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc x (x + δ),
        P.lift^[n] y = P.lift^[n] x + iterRightSlope P n x * (y - x) :=
 let⟨d,p,f⟩:=q1il (rightSlope_pos P) P 1 (fun z=>let⟨d,p,f⟩:=lift_right_affine P z
  ⟨d,p,fun t ht=>by simpa using f (z+t) ⟨by linarith[ht.1],by linarith[ht.2]⟩⟩) n x
 ⟨d,p,fun y hy=>by simpa[iterRightSlope] using f (y-x) ⟨by linarith[hy.1],by linarith[hy.2]⟩⟩
private alias q1W := iterate_lift_right_affine
private theorem q1ia (P : TwoSlopeMap) (n : ℕ) {u v : ℝ} (a : u < v)
    (b : ∀ z ∈ Ioo u v, ∀ j < n, ¬ isAnyBreak P (P.lift^[j] z)) :
    (∀ x ∈ Icc u v, P.lift^[n] x = P.lift^[n] u + iterRightSlope P n u * (x - u)) ∧
      iterLeftSlope P n v = iterRightSlope P n u := by
 induction n with
 | zero=>simp[iterLeftSlope,iterRightSlope]
 | succ n g=>
  obtain⟨l,k⟩:=g fun z d j i=>b z d j (Nat.lt_succ_of_lt i)
  have c:=q1M P n
  obtain⟨m,f⟩:=q1aX P (c a) fun w h=>by
   obtain⟨z,d,rfl⟩:=intermediate_value_Ioo a.le (q1C P n).continuousOn h
   exact b z d n (Nat.lt_succ_self n)
  refine⟨fun x e=>?_,
   by unfold iterLeftSlope iterRightSlope;rw[prod_range_succ,prod_range_succ,f]
      exact q1j (· * _) k⟩
  rw[q1c,q1c,m _ ⟨c.monotone e.1,c.monotone e.2⟩,
   l x e];unfold iterRightSlope;rw[prod_range_succ];ring1
open scoped Classical in
private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  simp only[Finset.prod_insert ha];have c:=hf a (Finset.mem_insert_self a s)
  have b:=hfg a (Finset.mem_insert_self a s)
  exact mul_le_mul b (ih (fun _ h=>hf _ (mem_insert_of_mem h)) fun _ h=>hfg _ (mem_insert_of_mem h))
   (Finset.prod_nonneg fun _ h=>hf _ (mem_insert_of_mem h)) (c.trans b)
private theorem q1sd {h : ℝ → ℝ} (a : Continuous h) {u v : ℝ} (b : u < v)
    (f : h u = 0) (d : h v = 0) (c : 0 < h ((u + v) / 2)) :
    ∃ w ∈ Ioo u v, ∀ {sL sR d1 d2 : ℝ}, 0 < d1 → 0 < d2 →
      (∀ y ∈ Icc (w - d1) w, h y - h w = sL * (y - w)) →
      (∀ y ∈ Icc w (w + d2), h y - h w = sR * (y - w)) → sR < sL := by
 obtain⟨t,s,n⟩:=isCompact_Icc.exists_isMaxOn ⟨u,left_mem_Icc.2 b.le⟩ a.continuousOn
 have hM:=c.trans_le (n ⟨by linarith,by linarith⟩)
 set S:=Icc u v∩{z|h z=h t};have r:BddAbove S:=⟨v,fun _ g=>g.1.2⟩
 obtain⟨q,i⟩:=(isClosed_Icc.inter (isClosed_eq a q1aB)).csSup_mem ⟨t,s,rfl⟩ r
 set w:=sSup S;change h w=h t at i
 have j:w∈Ioo u v:=⟨q1v q.1 fun e=>by linarith[e▸i],
  q1v q.2 fun e=>by linarith[e.symm▸i]⟩
 refine⟨w,j,fun {sL sR d1 d2} p1 p2 B x=>?_⟩
 set l:=max u (w-d1);have p:l<w:=max_lt j.1 (by linarith)
 set k:=min v (w+d2);have m:w<k:=lt_min j.2 (by linarith)
 have o:k∈Icc u v:=⟨(j.1.trans m).le,q1E _ _⟩;have g1:h l≤h w:=i.symm▸n ⟨q15 _ _,(p.trans j.2).le⟩
 have g2:h k<h w:=q1v (i.symm▸n o) fun e=>m.not_ge (le_csSup r ⟨o,e.trans i⟩)
 have:=B l ⟨le_max_right _ _,p.le⟩;have:=x k ⟨m.le,q1D _ _⟩
 have:sR<0:=by nlinarith
 nlinarith
private noncomputable def returnOrderIso (P : TwoSlopeMap) (n : ℕ) (k : ℤ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (returnLift P n k)
    (fun _ _ h => sub_lt_sub_right ((q1M P n) h) _)
    (fun y => let ⟨x, hx⟩ := (q1sj P).iterate n (y + k); ⟨x, by rw [returnLift, hx]; ring1⟩)
private theorem q1L (P : TwoSlopeMap) (n : ℕ) (k m : ℤ) (x : ℝ) :
    returnLift P n k (x + m) = returnLift P n k x + (P.deg : ℝ) ^ n * m := by
 unfold returnLift;rw[q1a7];ring1
private theorem coe_iterate_returnLift (P : TwoSlopeMap) (n : ℕ) (k : ℤ) (m : ℕ) (x : ℝ) :
    P.circleMap^[m * n] (x : AddCircle (1 : ℝ)) =
      ((returnLift P n k)^[m] x : AddCircle (1 : ℝ)) := by
 induction m generalizing x with
 | zero=>simp
 | succ m a=>
  rw[succ_mul,q1b,q1i,q1e,
   (q1d (P.lift^[n] x) (returnLift P n k x)).2 ⟨k,by unfold returnLift;ring1⟩,a]
private alias q1a8 := coe_iterate_returnLift
private theorem deg_pow_ge_two (P : TwoSlopeMap) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (P.deg : ℝ) ^ n :=
 (by norm_num:(2:ℝ)≤2^1).trans ((pow_le_pow_right₀ (by norm_num) hn).trans
  (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.two_le_deg) n))
private alias q1z := deg_pow_ge_two
private theorem q1up {g : ℝ → ℝ} (h : Continuous g) {a b y : ℝ} (c : y ∈ Ico a b)
    (d : ∀ x ∈ Ioo a b, x < g x ∧ g x < b) (f : y < g y ∧ g y < b) :
    Tendsto (fun m : ℕ => g^[m] y) atTop (nhds b) := by
 have k:∀ m,g^[m] y∈Ico a b∧g^[m] y<g^[m+ 1] y∧g^[m+ 1] y<b:=fun m=>by
  induction m with
  | zero=>exact⟨c,f⟩
  | succ m i=>
   have l:g^[m+ 1] y∈Ioo a b:=⟨i.1.1.trans_lt i.2.1,i.2.2⟩
   exact⟨⟨l.1.le,l.2⟩,by simpa only[q1c] using d _ l⟩
 have n:BddAbove (range fun m=>g^[m] y):=⟨b,by rintro _ ⟨m,rfl⟩;exact(k m).1.2.le⟩
 have j:=tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m=>(k m).2.1.le) n
 rcases q1U (ciSup_le fun m=>(k m).1.2.le) with e|o
 · exact e▸j
 · exact absurd (q1t ((h.tendsto _).comp j) ((j.comp (q1aS 1)).congr fun m=>q1c g m y))
    (d _ ⟨c.1.trans_lt (f.1.trans_le (le_ciSup n 1)),o⟩).1.ne'
private theorem q1ni (g : ℝ → ℝ) (m : ℕ) (t : ℝ) : (fun u => -g (-u))^[m] t = -(g^[m] (-t)) := by
 induction m with|zero=>simp|succ m a=>simp[q1c,a]
private theorem q1dn {g : ℝ → ℝ} (e : Continuous g) {a b y : ℝ} (c : y ∈ Ioo a b)
    (d : ∀ x ∈ Ioo a b, a < g x ∧ g x < x) : Tendsto (fun m : ℕ => g^[m] y) atTop (nhds a) := by
 have h0:=d y c
 simpa[q1ni] using(q1up (g:=fun t=>-g (-t)) (q18.comp (e.comp q18))
  (a:=-b) (b:=-a) (y:=-y) ⟨by linarith[c.2],by linarith[c.1]⟩
  (fun x f=>by have:=d (-x) ⟨by linarith[f.2],by linarith[f.1]⟩;exact⟨by linarith,by linarith⟩)
  ⟨by rw[neg_neg];linarith,by rw[neg_neg];linarith⟩).neg
private theorem exists_Ioo_eq {f : ℝ → ℝ} (hf : Continuous f) {a b y : ℝ}
    (hab : a ≤ b) (ha : f a < y) (hb : y < f b) : ∃ x ∈ Set.Ioo a b, f x = y :=
  intermediate_value_Ioo hab hf.continuousOn ⟨ha,hb⟩
private theorem exists_Icc_eq {f : ℝ → ℝ} (hf : Continuous f) {a b y : ℝ}
    (hab : a ≤ b) (ha : f a ≤ y) (hb : y ≤ f b) : ∃ x ∈ Set.Icc a b, f x = y :=
  intermediate_value_Icc hab hf.continuousOn ⟨ha,hb⟩
private alias q1aK := exists_Icc_eq
private theorem q1nr (G : ℝ ≃o ℝ) (x d e : ℝ) (b : 0 < d) (n : d < 1) (l : 0 < e) (a : G x = x)
    (c : ∀ u v : ℝ, (u : AddCircle (1 : ℝ)) = v → (G u : AddCircle (1 : ℝ)) = G v)
    (k : ∀ y ∈ Ico (x - e) x, G y ≤ y) (j : G (G (x - 1)) < x - 2) (i : ∀ z ∈ Ioo (x - d) (x + d),
      Tendsto (fun m : ℕ => ((G : ℝ → ℝ)^[m] z : AddCircle (1 : ℝ))) atTop (nhds x)) : False := by
 let T:=AddCircle (1:ℝ);set r:=min d e;have hr:=lt_min b l;have rd:=q1E d e;have re:=q1D d e
 by_cases C:∃ y∈Ioo (x-r) x,G y=y
 · obtain⟨y,B,gy⟩:=C;exact q1ne B.2.ne (abs_lt.2 ⟨by linarith[B.1],by linarith[B.2]⟩)
    (q1t (by simp[q1s gy]) (i y ⟨by linarith[B.1],by linarith[B.2]⟩))
 · have H:=G.toHomeomorph.continuous
   have J:∀ y∈Ioo (x-r) x,G y<y:=fun y B=>q1v (k y ⟨by linarith[B.1],B.2⟩) fun g=>C ⟨y,B,g⟩
   have Z:x-r/2∈Ioo (x-r) x:=⟨by linarith,by linarith⟩
   obtain⟨q,P,qe⟩:=exists_Ioo_eq (f:=fun t=>G (G t)-t) ((H.comp H).sub q1x)
    (by linarith:x-1≤x) (by linarith:_<(-1:ℝ)) (by rw[a,a];linarith)
   set L:=max q (x-r/2);set F:=Icc q L∩({w|w≤G w}∪{q});have R:BddAbove F:=⟨L,fun _ g=>g.1.2⟩
   obtain⟨⟨K,W⟩,hp⟩:=(isClosed_Icc.inter ((isClosed_le q1x H).union
    isClosed_singleton)).csSup_mem ⟨q,⟨q1a,q15 _ _⟩,Or.inr rfl⟩ R
   set p:=sSup F;have E:p<x:=W.trans_lt (max_lt P.2 Z.2)
   have I:∀ u∈Ioo p x,G u<u:=fun u s=>q1o fun g=>if h1:u≤x-r/2 then s.1.not_ge
     (le_csSup R ⟨⟨K.trans s.1.le,h1.trans (le_max_right _ _)⟩,Or.inl g⟩)
    else (J u ⟨by linarith,s.2⟩).not_ge g
   have S:Tendsto (fun m=>2*m) atTop atTop:=
    tendsto_atTop_mono (fun m=>Nat.le_mul_of_pos_left m two_pos) tendsto_id
   obtain⟨w,O,gw,U⟩: ∃ w∈Ico p x,G w<w∧
       Tendsto (fun m=>((⇑G)^[2*m] w:T)) atTop (nhds p):=by
    rcases hp with Q|V
    · change p≤G p at Q
      have ge:G p=p:=q1w (q1h fun h=>by
       have:=G.strictMono E;rw[a]at this
       linarith[I ((p+G p)/2) ⟨by linarith,by linarith⟩,G.strictMono (by linarith:p<(p+G p)/2)]) Q
      have D:(p+x)/2∈Ioo p x:=⟨by linarith,by linarith⟩
      exact⟨_,⟨D.1.le,D.2⟩,I _ D,((q1cc.tendsto p).comp
       (q1dn H D fun u s=>⟨ge▸G.strictMono s.1,I u s⟩)).comp S⟩
    · rw[show p=q from V]at E ⊢;refine⟨q,⟨q1a,E⟩,
       q1o fun g=>by linarith[G.monotone g],q1A.congr fun m=>Eq.symm ?_⟩
      induction m with
      | zero=>rfl
      | succ m X=>
       rw[Nat.mul_succ,q1q,q1b];exact(c _ _ (c _ _ X)).trans
        ((q1d _ q).2 ⟨-1,by push_cast;linarith⟩)
   have N:∀ {u},u<x→G u<u→u<G.symm u∧G.symm u<x:=fun s gu=>
    ⟨G.lt_symm_apply.2 gu,G.symm_apply_lt.2 (a.symm▸s)⟩
   obtain⟨M,Y⟩:=(((q1up G.symm.toHomeomorph.continuous O (fun u s=>N s.2 (I u s))
    (N O.2 gw)).comp S).eventually (Ioo_mem_nhds (sub_lt_self x b) (lt_add_of_pos_right x
      b))).exists
   exact q1ne E.ne (abs_lt.2 ⟨by linarith[P.1,show q≤p from K],by linarith⟩) (q1t
    (U.congr fun m=>by change _=((⇑G)^[2*m+2*M] ((⇑G.symm)^[2*M] w):T);rw[q1b,RightInverse.iterate
      G.apply_symm_apply _ w])
    ((i _ Y).comp (f:=fun m=>2*m+2*M) (tendsto_atTop_mono (fun m=>show m≤2*m+2*M by omega)
      tendsto_id)))
private theorem attracting_iterSlopes_lt_one (P : TwoSlopeMap) {xf : ℝ} {n : ℕ} {k : ℤ}
    (hattr : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ)) :
    iterLeftSlope P n xf < 1 ∧ iterRightSlope P n xf < 1 := by
 let T:=AddCircle (1:ℝ);obtain⟨U,B,i,q⟩:=hattr.2;obtain⟨d,s,hd4,p⟩:=q1nh xf B i
 set G:=returnOrderIso P n k
 have g:returnLift P n k xf=xf:=by unfold returnLift;linarith
 have d2:=q1z P hattr.1.1;have r:∀ x y:ℝ,(x:T)=y→(G x:T)=G y:=fun x y e=>by
  obtain⟨m,h⟩:=(q1d x y).1 e;change (returnLift P n k x:T)=returnLift P n k y
  rw[show x=y+m by linarith,q1L,q1d];exact⟨(P.deg:ℤ)^n*m,by push_cast;ring1⟩
 have u:∀ z∈Ioo (xf-d) (xf+d),Tendsto (fun m=>((⇑G)^[m] z:T)) atTop (nhds xf):=
  fun z f=>by
   change Tendsto (fun m=>((returnLift P n k)^[m] z:T)) _ _;simpa only[←q1a8 P n k] using q _ (p z
     f)
 constructor
 · obtain⟨e,l,j⟩:=q1J P n xf;by_contra w;have v:returnLift P n k (returnLift P n k (xf-1))<xf-2:=by
    have a:=q1L P n k (-1) xf;have c:=q1L P n k (-(P.deg:ℤ)^n) xf
    rw[g]at a c;push_cast at a c;rw[show xf-1=xf + -1 by ring1,a]
    rw[show xf+(P.deg:ℝ)^n * -1=xf + -((P.deg:ℝ)^n) by ring1,c];nlinarith
   exact q1nr G xf d e s (by linarith) l g r
    (fun y b=>by change P.lift^[n] y-k≤y;rw[j y ⟨b.1,b.2.le⟩];nlinarith[b.2]) v u
 · obtain⟨e,l,j⟩:=q1W P n xf;by_contra w
   let H:ℝ ≃o ℝ:=⟨⟨fun t=>-G (-t),fun t=>-G.symm (-t),by intro;simp,by intro;simp⟩,
    by simp[G.map_rel_iff]⟩
   have a:=q1L P n k 1 xf;have c:=q1L P n k ((P.deg:ℤ)^n) xf;rw[g]at a c;push_cast at a c
   exact q1nr H (-xf) d e s (by linarith) l (by change -returnLift P n k _=_;rw[neg_neg,g])
    (fun x y h=>by simpa[H] using q1j Neg.neg (r (-x) (-y) (by simpa using q1j Neg.neg h)))
    (fun y b=>by change -(P.lift^[n] (-y)-k)≤y;rw[j (-y) ⟨by linarith[b.2],by
      linarith[b.1]⟩];nlinarith[b.2])
    (by change -returnLift P n k (- -returnLift P n k (-(-xf-1)))<_
        rw[mul_one]at a;rw[neg_neg,show -(-xf-1)=xf+1 by ring1,a,c];nlinarith)
    fun z f=>by simpa[show (H:ℝ→ℝ)=fun t=>-G (-t) from rfl,q1ni] using
     (u (-z) ⟨by linarith[f.2],by linarith[f.1]⟩).neg
private theorem q1fp {g : ℝ → ℝ} (i : Continuous g) (j : StrictMono g) {a x d : ℝ}
    (n : a < x) (l : 0 < d) (b : g a < a) (m : g x = x) (c : ∀ y ∈ Ico (x - d) x, y < g y) :
    ∃ u ∈ Ioo a x, g u = u ∧ ∀ y ∈ Ioo u x, y < g y ∧ g y < x := by
 set e:=min d ((x-a)/2);have he:0<e:=lt_min l (by linarith)
 have:=q1E d ((x-a)/2);have:=q1D d ((x-a)/2)
 set S:=Icc a (x-e)∩{z|g z≤z};have s:BddAbove S:=⟨x-e,fun _ h=>h.1.2⟩
 obtain⟨p,v⟩:=(isClosed_Icc.inter (isClosed_le i q1x)).csSup_mem ⟨a,⟨q1a,by linarith⟩,b.le⟩ s
 change g (sSup S)≤sSup S at v
 have q:∀ y∈Ioo (sSup S) x,y<g y:=fun y o=>q1o fun k=>
  if h:y≤x-e then o.1.not_ge (le_csSup s ⟨⟨p.1.trans o.1.le,h⟩,k⟩)
  else (c y ⟨by linarith,o.2⟩).not_ge k
 have eq:g (sSup S)=sSup S:=q1w v (q1h fun lt=>by
  obtain⟨z,r,w⟩:=exists_Ioo_eq (f:=fun t=>g t-t) (i.sub q1x) p.2
   (sub_neg.2 lt) (q1g.2 (c (x-e) ⟨by linarith,by linarith⟩))
  exact(q z ⟨r.1,by linarith[r.2]⟩).ne' (sub_eq_zero.1 w))
 exact⟨_,⟨q1v p.1 fun k=>b.ne (k▸eq),by linarith[p.2]⟩,eq,fun y o=>⟨q y o,m▸j o.2⟩⟩
private theorem primitive_of_minimal_period (P : TwoSlopeMap) {xf : ℝ} {n : ℕ} {k : ℤ}
    (hmin : IsMinimalPeriod P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ)) :
    IsPrimitiveType P.deg n k := by
 refine⟨hmin.1,fun m b d ⟨c,v⟩=>?_⟩;let S (r a:ℕ):ℤ:=∑ i∈range r,(P.deg:ℤ)^(i*a)
 have f:∀ a (l:ℤ) r,(fun x=>P.lift^[a] x-l)^[r] xf=P.lift^[r*a] xf-l*S r a:=
  fun a l r=>by
   induction r with
   | zero=>simp[S]
   | succ r u=>
    rw[q1c,u,show P.lift^[r*a] xf-l*(S r a:ℝ)=P.lift^[r*a] xf+((-l*S r a:ℤ):ℝ) by
     push_cast;ring1,q1a7,←q1b,succ_mul,q1q (r*a)]
    rw[show (S (r+1) a:ℝ)=(P.deg:ℝ)^a*S r a+1 by
     simp only[S,Finset.sum_range_succ'];push_cast;rw[mul_sum,zero_mul,pow_zero]
     exact q1j (· + 1) (Finset.sum_congr rfl fun i _=>by rw[succ_mul,q1q,pow_add])]
    push_cast;ring1
 have j:∀ r a,(S r a:ℝ)*((P.deg:ℝ)^a-1)=(P.deg:ℝ)^(r*a)-1:=fun r a=>by
  simpa only[S,cast_sum,cast_pow,cast_natCast,←pow_mul,q1l a] using geom_sum_mul ((P.deg:ℝ)^a) r
 set g:ℝ→ℝ:=fun x=>P.lift^[m] x-c
 have e0:=(q1s (show P.lift^[n] xf-k=xf by linarith) m).symm.trans (f n k m);have o:g^[n] xf=xf:=by
  have y:=q1g.2 (one_lt_two.trans_le (q1z P b));have w:=q1g.2 (one_lt_two.trans_le (q1z P hmin.1))
  have t:(k:ℝ)*((P.deg:ℝ)^m-1)=((P.deg:ℝ)^n-1)*c:=by exact_mod_cast v
  have q:=j m n;have p:=q1l n m▸j n m
  have z:(k*(S m n:ℝ)-c*S n m)*(((P.deg:ℝ)^n-1)*((P.deg:ℝ)^m-1))=0:=by
   linear_combination (k:ℝ)*((P.deg:ℝ)^m-1)*q - (c:ℝ)*((P.deg:ℝ)^n-1)*p+((P.deg:ℝ)^(m*n)-1)*t
  rw[f m c n,q1l n m,
   (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (mul_pos w y).ne')).symm];linarith
 have e:StrictMono g:=fun _ _ h=>q1Q (q1M P m h) c
 have B:g xf=xf:=q1w
  (q1h fun h=>absurd o (Nat.le_induction (m:=1) (P:=fun s _=>xf<g^[s] xf) h (fun s _ i=>q1c g s
    xf▸h.trans (e i)) n hmin.1).ne')
  (q1h fun h=>absurd o (Nat.le_induction (m:=1) (P:=fun s _=>g^[s] xf<xf) h (fun s _ i=>q1c g s
    xf▸(e i).trans h) n hmin.1).ne)
 exact hmin.2.2 m b d (by rw[q1i,q1d];exact⟨c,by dsimp[g]at B;linarith⟩)
private theorem q1dv {P : TwoSlopeMap} {n : ℕ} {k : ℤ} (c : IsPrimitiveType P.deg n k)
    {i j : ℕ} (f : i < n) (e : j < n) (ne : i ≠ j) (l : ℤ)
    (g : ((P.deg : ℝ) ^ j - (P.deg : ℝ) ^ i) * (k / ((P.deg : ℝ) ^ n - 1)) = l) : False := by
 have r:(0:ℝ)<(P.deg:ℝ)^n-1:=by linarith[q1z P c.1]
 have q:((P.deg:ℤ)^j-(P.deg:ℤ)^i)*k=((P.deg:ℤ)^n-1)*l:=by
  exact_mod_cast(show ((P.deg:ℝ)^j-(P.deg:ℝ)^i)*k=((P.deg:ℝ)^n-1)*l by
   rw[←mul_div_assoc,div_eq_iff r.ne']at g;linarith)
 have o:∀ {a b},a<b→b<n→((P.deg:ℤ)^n-1)∣((P.deg:ℤ)^b-(P.deg:ℤ)^a)*k→
     False:=fun {a b} m p d=>c.2 (b-a) (by omega) (by omega)
  (IsCoprime.dvd_of_dvd_mul_left ⟨-1,(P.deg:ℤ)^(n-a),by rw[←pow_add,q1aD (m.trans p).le];ring1⟩
   (by rwa[show (P.deg:ℤ)^a*(k*((P.deg:ℤ)^(b-a)-1))=((P.deg:ℤ)^b-(P.deg:ℤ)^a)*k by
    conv_rhs=>rw[←Nat.add_sub_of_le m.le,pow_add]
    ring1]))
 exact(lt_or_gt_of_ne ne).elim (fun h=>o h e ⟨l,q⟩) fun h=>o h f ⟨-l,by linarith⟩
private theorem q1ps {f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} {q a b : AddCircle (1 : ℝ)}
    {n m : ℕ} (hn : 1 ≤ n) (d : 1 ≤ m) (i : Tendsto (fun s => f^[s * n] q) atTop (nhds a))
    (e : Tendsto (fun s => f^[s * m] q) atTop (nhds b)) : a = b := by
 have g:∀ {c u v},1≤v→Tendsto (fun s=>f^[s*u] q) atTop (nhds c)→
     Tendsto (fun s=>f^[s*(u*v)] q) atTop (nhds c):=fun {c u v} j h=>
  (h.comp (f:=(· * v)) (tendsto_atTop_mono (fun s=>Nat.le_mul_of_pos_right s j) tendsto_id)).congr
   fun s=>by change f^[s*v*u] q=_;rw[mul_assoc,q1l v]
 exact q1t (g d i) (q1l n m▸g hn e)
private theorem q1fx (P : TwoSlopeMap) {n : ℕ} (hn : 1 ≤ n) {k : ℤ} {w : ℝ}
    (a : returnLift P n k w = w) : semiconjugacyLift P w = k / ((P.deg : ℝ) ^ n - 1) :=
 (eq_div_iff (by linarith[q1z P hn])).2 (by
  have h:=q1k P n w
  rw[show P.lift^[n] w=w+k by unfold returnLift at a;linarith,q1a3]at h;linarith)
private theorem q1ct {P : TwoSlopeMap} {x w : ℝ} {n j : ℕ} {k : ℤ} {q : AddCircle (1 : ℝ)}
    (a : w ∈ liftedImmediateComponent P x n k) (e : (P.lift^[j] w : AddCircle (1 : ℝ)) = q) :
    Tendsto (fun s => P.circleMap^[s * n] q) atTop (nhds (P.circleMap^[j] x)) :=
 ((((q1aQ P).iterate j).tendsto _).comp ((q1cc.tendsto x).comp a)).congr fun s=>by
  change P.circleMap^[j] ((returnLift P n k)^[s] w)=_;rw[←q1a8 P n k,←q1b,q1q,q1b,q1i,e]
private theorem q1cr (P : TwoSlopeMap) (x : ℝ) (m : ℕ) (l : ℤ)
    (c : IsAttractingPeriodicPoint P.circleMap x m) (d : P.lift^[m] x = x + l) :
    ∃ u zL zR v : ℝ, ∃ jL jR : ℕ,
      x - 1 < u ∧ u < zL ∧ zL < x ∧ x < zR ∧ zR < v ∧ v < u + 1 ∧ jL < m ∧ jR < m ∧
      liftedImmediateComponent P x m l = Ioo u v ∧ returnLift P m l u = u ∧
      returnLift P m l v = v ∧ isBrkPt P (P.lift^[jL] zL) ∧ isIntPt (P.lift^[jR] zR) ∧
      ∀ j < m, P.lift^[j] v - P.lift^[j] u < 1 := by
 obtain⟨sl,sr⟩:=attracting_iterSlopes_lt_one P c d;set G:=returnLift P m l
 have k:Continuous G:=(q1C P m).sub q1aB;have B:StrictMono G:=fun _ _ h=>q1Q (q1M P m h) l
 have O:G x=x:=by change P.lift^[m] x-l=x;linarith
 have U:=q1z P c.1.1;obtain⟨dl,M,fl⟩:=q1J P m x;obtain⟨dr,L,fr⟩:=q1W P m x
 obtain⟨u,⟨F,p⟩,gu,hlu⟩:=q1fp k B (sub_lt_self x q10) M
  (by have h:=q1L P m l (-1) x;push_cast at h;rw[sub_eq_add_neg];linarith) O
  fun y f=>by change y<P.lift^[m] y-l;rw[fl y ⟨f.1,f.2.le⟩];nlinarith[f.2]
 obtain⟨W,w,gnv,H⟩:=q1fp (g:=fun t=>-G (-t))
  (q18.comp (k.comp q18)) (fun _ _ h=>neg_lt_neg (B (neg_lt_neg h)))
  (a:=-(u+1)) (by linarith : -(u+1) < -x) L
  (by have h:=q1L P m l 1 u;rw[cast_one,mul_one,show returnLift P m l u=u from gu]at h
      change -G (- -(u+1))<_;rw[neg_neg];linarith) (by rw[neg_neg,O])
  fun y f=>by change y < -(P.lift^[m] (-y)-l);rw[fr (-y) ⟨by linarith[f.2],by
    linarith[f.1]⟩];nlinarith[f.2]
 set v:=-W;have Q:G v=v:=by linarith
 have o:x<v:=by linarith[w.2]
 have E:v<u+1:=by linarith[w.1]
 have q:∀ y∈Ioo x v,x<G y∧G y<y:=fun y f=>by
  have:=H (-y) ⟨by linarith[f.2],by linarith[f.1]⟩;rw[neg_neg]at this;exact⟨by linarith,by linarith⟩
 have Y:liftedImmediateComponent P x m l=Ioo u v:=ext fun y=>
  ⟨fun h=>⟨q1o fun g=>p.not_ge (le_of_tendsto' h fun s=>q1s gu s▸(B.iterate s).monotone g),
    q1o fun g=>o.not_ge (ge_of_tendsto' h fun s=>q1s Q s▸(B.iterate s).monotone g)⟩,
   fun⟨T,Z⟩=>(lt_trichotomy y x).elim (fun h=>q1up k ⟨T.le,h⟩ hlu (hlu y ⟨T,h⟩))
    fun h=>h.elim (fun e=>e.symm▸q1A.congr fun s=>(q1s O s).symm) fun h=>q1dn k ⟨h,Z⟩ q⟩
 obtain⟨zL,n,sL⟩:=q1sd (h:=fun t=>G t-t) (k.sub q1x) p
  (by linarith) (by linarith) (q1g.2 (hlu _ ⟨by linarith,by linarith⟩).1)
 have N:∃ j<m,isBrkPt P (P.lift^[j] zL):=by
  by_contra hn;obtain⟨d1,D,S⟩:=q1J P m zL;obtain⟨U,C,R⟩:=q1W P m zL
  have lt:=sL (sL:=iterLeftSlope P m zL-1) (sR:=iterRightSlope P m zL-1) D C
   (fun y f=>by dsimp[G,returnLift];rw[S y f];ring1)
   fun y f=>by dsimp[G,returnLift];rw[R y f];ring1
  refine(by linarith:iterRightSlope P m zL< iterLeftSlope P m zL).not_ge
   (real_prod_le_prod _ (fun _ _=>(leftSlope_pos P _).le) fun j z=>?_)
  by_cases i:isIntPt (P.lift^[j] zL)
  · rw[(q1Y P i).1,(q1Y P i).2];exact q1ab P
  · exact(q1aH P (·.elim i fun b=>hn ⟨j,mem_range.1 z,b⟩)).le
 obtain⟨V,r,sR⟩:=q1sd (h:=fun t=>-t-G (-t)) (q18.sub (k.comp q18))
  (u:=-v) (v:=-x) (neg_lt_neg o) (by rw[neg_neg];linarith) (by rw[neg_neg];linarith)
  (by rw[show -((-v + -x)/2)=(x+v)/2 by ring1];linarith[(q ((x+v)/2) ⟨by linarith,by linarith⟩).2])
 set zR:=-V;have K:∃ j<m,isIntPt (P.lift^[j] zR):=by
  by_contra hn;obtain⟨d1,D,S⟩:=q1J P m zR;obtain⟨U,C,R⟩:=q1W P m zR
  have lt:=sR (sL:=iterRightSlope P m zR-1) (sR:=iterLeftSlope P m zR-1) C D
   (fun y f=>by dsimp only[G,returnLift,zR];rw[R (-y) ⟨by linarith[f.2],by linarith[f.1]⟩];ring1)
   fun y f=>by dsimp only[G,returnLift,zR];rw[S (-y) ⟨by linarith[f.2],by linarith[f.1]⟩];ring1
  exact(by linarith:iterLeftSlope P m zR< iterRightSlope P m zR).not_ge
   (real_prod_le_prod _ (fun _ _=>(rightSlope_pos P _).le) fun j z=>
    rightSlope_le_leftSlope_of_not_int P fun i=>hn ⟨j,mem_range.1 z,i⟩)
 obtain⟨jL,J,bL⟩:=N;obtain⟨jR,I,X⟩:=K
 refine⟨u,zL,zR,v,jL,jR,F,n.1,n.2,by linarith[r.2],by linarith[r.1],E,J,I,Y,
  gu,Q,bL,X,fun j z=>q1o fun hg=>?_⟩
 have s:=(q1M P (m-j)).monotone (by linarith:P.lift^[j] u+1≤P.lift^[j] v)
 rw[show (1:ℝ)=((1:ℤ):ℝ) by simp,q1a7,←q1b,
  ←q1b,q1aD z.le,cast_one,mul_one]at s
 change P.lift^[m] u-l=u at gu;change P.lift^[m] v-l=v at Q;linarith[q1z P (show 1≤m-j by omega)]
/-- Both-Break-Points Trap, automatic uniqueness of the attracting cycle, symmetric three-piece
affine return law, and arithmetic primitivity of `(P.deg, n, k)` for any attracting periodic orbit
of any degree-`d` (`d >= 2`) two-slope piecewise linear circle map `P : TwoSlopeMap`. -/
theorem attracting_cycle_break_trap_and_three_piece
    (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ)
    (hattr : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ)) :
    HasUniqueAttractingCycle P.circleMap (xf : AddCircle (1 : ℝ)) n ∧
      (0 : AddCircle (1 : ℝ)) ∈ immediateBasin P xf n k ∧
      (P.brk : AddCircle (1 : ℝ)) ∈ immediateBasin P xf n k ∧
      ¬ IsPreperiodicToBreak P.circleMap P.brk (xf : AddCircle (1 : ℝ)) ∧
      (∀ m : ℕ, P.circleMap^[m] (0 : AddCircle (1 : ℝ)) ≠ (xf : AddCircle (1 : ℝ)) ∧
        P.circleMap^[m] (P.brk : AddCircle (1 : ℝ)) ≠ (xf : AddCircle (1 : ℝ))) ∧
      IsPrimitiveType P.deg n k ∧
      ∃ u₀ zL zR v₀ lamM : ℝ,
        xf - 1 < u₀ ∧ u₀ < zL ∧ zL < xf ∧ xf < zR ∧ zR < v₀ ∧ v₀ < u₀ + 1 ∧
        liftedImmediateComponent P xf n k = Set.Ioo u₀ v₀ ∧
        returnLift P n k u₀ = u₀ ∧ returnLift P n k v₀ = v₀ ∧
        P.slopeRight / P.slopeLeft < lamM ∧ lamM < 1 ∧
        1 < (P.slopeLeft / P.slopeRight) * lamM ∧
        (∀ x ∈ Set.Icc u₀ zL,
          returnLift P n k x = u₀ + (P.slopeLeft / P.slopeRight) * lamM * (x - u₀)) ∧
        (∀ x ∈ Set.Icc zL zR,
          returnLift P n k x = xf + lamM * (x - xf)) ∧
        (∀ x ∈ Set.Icc zR v₀,
          returnLift P n k x = v₀ + (P.slopeLeft / P.slopeRight) * lamM * (x - v₀)) ∧
        v₀ - u₀ =
          ((P.slopeLeft - P.slopeRight) * lamM /
            (P.slopeLeft * lamM - P.slopeRight)) * (zR - zL) ∧
        (∃ jL < n, (P.lift^[jL] zL : AddCircle (1 : ℝ)) = (P.brk : AddCircle (1 : ℝ))) ∧
        (∃ jR < n, (P.lift^[jR] zR : AddCircle (1 : ℝ)) = (0 : AddCircle (1 : ℝ))) ∧
        (∀ x ∈ Set.Icc u₀ v₀,
          semiconjugacyLift P x = (k : ℝ) / ((P.deg : ℝ) ^ n - 1)) ∧
        (∀ j < n, P.lift^[j] v₀ - P.lift^[j] u₀ < 1) ∧
        ∀ j₁ < n, ∀ j₂ < n, j₁ ≠ j₂ →
          Disjoint
            ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' (P.lift^[j₁] '' Set.Icc u₀ v₀))
            ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' (P.lift^[j₂] '' Set.Icc u₀ v₀)) := by
 let T:=AddCircle (1:ℝ)
 obtain⟨u,zL,zR,v,jL,jR,a3,G,p,F,r,a1,C,B,H,gu,Z,L,J,t⟩:=q1cr P xf n k hattr htf
 have hn:=hattr.1.1;have hp:=primitive_of_minimal_period P hattr.1 htf
 have sm:∀ x∈Icc u v,semiconjugacyLift P x=k/((P.deg:ℝ)^n-1):=fun x E=>
  q1w (q1fx P hn Z▸q1H P E.2) (q1fx P hn gu▸q1H P E.1)
 have dj:∀ a<n,∀ b<n,a≠b→ Disjoint ((fun x:ℝ=>(x:T)) '' (P.lift^[a] '' Icc u v))
       ((fun x:ℝ=>(x:T)) '' (P.lift^[b] '' Icc u v)):=
  fun a ha b hb ne=>q1aA.2 fun _ ⟨_,⟨x,E,rfl⟩,e1⟩ ⟨_,⟨y,hy,rfl⟩,e2⟩=>by
   have sc:=(q1a2 P).2.2.2.2.2.1;have c:=q1j (semiconjugacyCircle P) (e1.trans e2.symm)
   rw[sc,sc,q1k,q1k,sm x E,sm y hy,q1d]at c
   obtain⟨l,hl⟩:=c;exact q1dv hp hb ha ne.symm l (by linarith)
 have R:zL∈Ioo u v:=⟨G,by linarith⟩;have N:zR∈Ioo u v:=⟨by linarith,r⟩
 have S:=(q1X _).1 J;have cL:=(q1aJ P _).1 L
 have U:∀ {w j0},w∈Ioo u v→j0<n→∀ z∈Ioo u v,∀ j<n,(P.lift^[j] z:T)=P.lift^[j0] w→z=w∧j=j0:=
  fun {w j0} M a5 z f j o e=>by
   obtain rfl:j=j0:=q1u fun h=>q1aA.1 (dj j o j0 a5 h)
    ⟨_,⟨z,⟨f.1.le,f.2.le⟩,rfl⟩,rfl⟩ ⟨_,⟨w,⟨M.1.le,M.2.le⟩,rfl⟩,e.symm⟩
   have s:=q1M P j
   exact⟨q1u fun n=>q1ne (s.injective.ne n) (abs_lt.2
    ⟨by linarith[t j o,s f.1,s M.2],by linarith[t j o,s f.2,s M.1]⟩) e,rfl⟩
 have W:∀ z∈Ioo u v,∀ j<n,isBrkPt P (P.lift^[j] z)→z=zL∧j=jL:=fun z f j o h=>
  U R C z f j o (((q1aJ P _).1 h).trans cL.symm)
 have V:∀ z∈Ioo u v,∀ j<n,isIntPt (P.lift^[j] z)→z=zR∧j=jR:=fun z f j o h=>
  U N B z f j o (((q1X _).1 h).trans S.symm)
 have X:∀ z∈Ioo u v,z≠zL→z≠zR→∀ j<n,¬isAnyBreak P (P.lift^[j] z):=
  fun z f n1 n2 j o h=>h.elim (fun i=>n2 (V z f j o i).1) fun b=>n1 (W z f j o b).1
 obtain⟨fL,sL⟩:=q1ia P n G fun z f=>X z ⟨f.1,by linarith[f.2]⟩ f.2.ne (by linarith[f.2])
 obtain⟨fM,sM⟩:=q1ia P n (by linarith:zL<zR) fun z f=>
  X z ⟨by linarith[f.1],by linarith[f.2]⟩ f.1.ne' f.2.ne
 obtain⟨fR,_⟩:=q1ia P n r fun z f=>X z ⟨by linarith[f.1],f.2⟩ (by linarith[f.1]) f.1.ne'
 set D:=iterRightSlope P n zL;have O:D<1:=by
  dsimp[D];rw[←(q1ia P n p fun z f=>X z ⟨by linarith[f.1],by linarith[f.2]⟩
   f.1.ne' (by linarith[f.2])).2];exact(attracting_iterSlopes_lt_one P hattr htf).1
 let a:=P.slopeLeft;let b:=P.slopeRight;have b0:=P.slopeRight_pos;have a0:=q1a0 P
 have rt:∀ {z j0},j0<n→(∀ j<n,j≠j0→¬isAnyBreak P (P.lift^[j] z))→
     iterLeftSlope P n z*rightSlope P (P.lift^[j0] z) =
      iterRightSlope P n z*leftSlope P (P.lift^[j0] z):=fun {z j0} o Y=>by
  have m:=mem_range.2 o;unfold iterLeftSlope iterRightSlope
  rw[←Finset.mul_prod_erase _ _ m,←Finset.mul_prod_erase (range n) _ m,q11 rfl fun j h=>q1aH P
    (Y j (mem_range.1 (Finset.mem_of_mem_erase h)) (Finset.ne_of_mem_erase h))];ring1
 have eL:=rt (z:=zL) C fun j o h g=>g.elim (fun i=>by linarith[(V zL R j o i).1])
  fun b=>h (W zL R j o b).2
 rw[sL,(q1sb P L).1,(q1sb P L).2]at eL
 have eR:=rt (z:=zR) B fun j o h g=>g.elim (fun i=>h (V zR N j o i).2)
  fun b=>by linarith[(W zR N j o b).1]
 rw[sM,(q1Y P J).1,(q1Y P J).2]at eR;set K:=a/b*D
 have kb:K*b=D*a:=by dsimp[K];rw[div_mul_eq_mul_div,div_mul_cancel₀ _ b0.ne'];ring1
 have rL:iterRightSlope P n u=K:=q1aT b0.ne' (by change _*b=_ at eL;linarith)
 have rR:iterRightSlope P n zR=K:=q1aT b0.ne' (by change _=_*b at eR;linarith)
 have gM:∀ x∈Icc zL zR,returnLift P n k x=xf+D*(x-xf):=fun x E=>by
  unfold returnLift;linarith[fM x E,fM xf ⟨p.le,F.le⟩]
 have gL:∀ x∈Icc u zL,returnLift P n k x=u+K*(x-u):=fun x E=>by
  unfold returnLift at gu ⊢;linarith[rL▸fL x E]
 have gR:∀ x∈Icc zR v,returnLift P n k x=v+K*(x-v):=fun x E=>by
  unfold returnLift at Z ⊢;linarith[rR▸fR x E,rR▸fR v ⟨r.le,q1a⟩]
 have:=gL zL ⟨G.le,q1a⟩;have:=gM zL ⟨q1a,by linarith⟩
 have:=gR zR ⟨q1a,r.le⟩;have:=gM zR ⟨by linarith,q1a⟩
 have l1:1<K:=by nlinarith[mul_pos (q1g.2 O) (q1g.2 p)]
 have M:v-u=(a-b)*D/(a*D-b)*(zR-zL):=by
  rw[div_mul_eq_mul_div,eq_div_iff (show (0:ℝ)<a*D-b by nlinarith).ne']
  nlinarith[show (K-1)*(zL-u+(v-zR))=(1-D)*(zR-zL) by linarith]
 have i0:(0:T)∈immediateBasin P xf n k:=by rw[←S,immediateBasin];exact q1S.2 ⟨jR,B,_,⟨zR,H.symm▸N,
   rfl⟩,rfl⟩
 have ic:(P.brk:T)∈immediateBasin P xf n k:=by rw[←cL,immediateBasin];exact q1S.2 ⟨jL,C,_,⟨zL,
   H.symm▸R,rfl⟩,rfl⟩
 have I:xf∈Ioo u v:=⟨by linarith,by linarith⟩
 have gx:returnLift P n k xf=xf:=by unfold returnLift;linarith
 have a2:HasUniqueAttractingCycle P.circleMap xf n:=⟨hattr,fun q m Q=>by
  set xq:=circleRep q;rw[←coe_circleRep q]at Q ⊢;obtain⟨lq,hlq⟩:=(q1d _ _).1 (q1i P m xq▸Q.1.2.1)
  obtain⟨U,_,zq,vq,_,jq,_,h1,h2,h3,h4,_,_,a4,cq,_,_,_,iq,_⟩:=q1cr P xq m lq Q (by linarith)
  have eo:=q1j (P.circleMap^[m-jq]) (q1ps Q.1.1 hn
   (q1ct (show zq∈liftedImmediateComponent P xq m lq by rw[cq];exact⟨by linarith,h4⟩) ((q1X _).1
     iq))
   (q1ct (H.symm▸N) S))
  rw[←q1b,q1aD a4.le,Q.1.2.1,←q1b]at eo;refine⟨(m-jq+jR) % n,mod_lt _ (by omega),?_⟩;rw[eo]
  conv_lhs=>rw[←q17 (m-jq+jR) n,q1q,q1b,
   q1aM hattr.1.2.1]⟩
 have Y:∀ z∈Ioo u v,z≠xf→∀ j<n,∀ m,
     P.circleMap^[m] (P.lift^[j] z:T)≠xf:=fun z f ne j _ m e=>by
  set q:=(m+j)/n
  rw[←q1i,←q1b,show m+j=(m+j) % n+q*n by dsimp only[q];rw[q1q ((m+j) % n),q1l _ n,q17],q1b,q1a8 P n
    k,
   q1i]at e
  have sr:=(show StrictMono (returnLift P n k) from fun _ _ h=>q1Q (q1M P n h) k).iterate q
  exact sr.injective.ne ne ((U I hn _ ⟨q1s gu q▸sr f.1,
   q1s Z q▸sr f.2⟩ _ (mod_lt _ hn) (by simpa using e)).1.trans (q1s gx q).symm)
 refine⟨a2,i0,ic,fun⟨m,h⟩=>?_,fun m=>⟨S▸Y zR N F.ne' jR B m,
  cL▸Y zL R p.ne jL C m⟩,hp,u,zL,zR,v,D,a3,G,p,F,r,a1,H,gu,Z,(div_lt_iff₀ a0).2 (by nlinarith),O,l1,
  gL,gM,gR,M,⟨jL,C,cL⟩,⟨jR,B,S⟩,sm,t,dj⟩
 rw[←q17 m n,q1q,q1b,q1l,q1a8 P n k,q1s gx,q1i]at h;have hr:m % n<n:=mod_lt m (by omega)
 exact h.elim (fun i=>F.ne (V xf I _ hr ((q1X _).2 i)).1)
  fun b=>p.ne' (W xf I _ hr ((q1aJ P _).2 b)).1
private alias q1aY := attracting_cycle_break_trap_and_three_piece
private def modFin {n : ℕ} (hn : 1 ≤ n) (α : ℤ) : Fin n :=
  ⟨(α % (n : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg α (by omega))).mpr (Int.emod_lt_of_pos α (by omega))⟩
private theorem modFin_coe_eq {n : ℕ} (hn : 1 ≤ n) (α : ℤ) :
    ((modFin hn α).1 : ℤ) = α % (n : ℤ) :=
  toNat_of_nonneg (emod_nonneg α (by omega))
private alias q1a6 := modFin_coe_eq
private theorem modFin_add_mul {n : ℕ} (hn : 1 ≤ n) (α l : ℤ) :
    modFin hn (α + l * (n : ℤ)) = modFin hn α :=
 Fin.ext (by simp[modFin])
private theorem modFin_fin {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    modFin hn (r.1 : ℤ) = r :=
 Fin.ext (by simp[modFin,emod_eq_of_lt (q19 r.1) (Nat.cast_lt.2 r.2)])
private theorem int_div_mod_decomp {n : ℕ} (hn : 1 ≤ n) (α : ℤ) :
    α = ((modFin hn α).1 : ℤ) + (α / (n : ℤ)) * (n : ℤ) := by
 rw[q1a6 hn α];linarith[mul_ediv_add_emod α n]
private alias q1K := int_div_mod_decomp
private theorem q1mf {n : ℕ} (hn : 1 ≤ n) (b : ℤ) (s : Fin n) :
    modFin hn b = s ↔ b % (n : ℤ) = s.1 :=
 ⟨fun h=>by rw[←h,q1a6],fun h=>Fin.ext (by exact_mod_cast(q1a6 hn b).trans h)⟩
open scoped Classical in
private theorem q1im {E : Type} [LinearOrder E] {t : ℤ → E} (c : StrictMono t) {a b : ℤ} {g : E}
    (f : a < b) (e : t a ≤ g) (d : g < t b) : ∃ u ∈ Finset.Ico a b, t u ≤ g ∧ g < t (u + 1) := by
 set S:=(Finset.Ico a b).filter fun u=>t u≤g
 have ne:S.Nonempty:=⟨a,mem_filter.2 ⟨q1f.2 ⟨q1a,f⟩,e⟩⟩
 obtain⟨i,k⟩:=mem_filter.1 (Finset.max'_mem S ne);refine⟨_,i,k,q1o fun h=>?_⟩
 have j:S.max' ne+1<b:=q1o fun l=>(d.trans_le (c.monotone l)).not_ge h
 exact absurd (Finset.le_max' S _ (mem_filter.2 ⟨q1f.2 ⟨by linarith[(q1f.1 i).1],j⟩,h⟩)) (by omega)
private structure MarkovSystem (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ) where
  hn : 1 ≤ n
  u₀ : ℝ
  v₀ : ℝ
  hu₀_lt : u₀ < xf
  hv₀_gt : xf < v₀
  hvu : v₀ < u₀ + 1
  hcomp : liftedImmediateComponent P xf n k = Set.Ioo u₀ v₀
  hGu : returnLift P n k u₀ = u₀
  hGv : returnLift P n k v₀ = v₀
  bL : ℤ → ℝ
  bR : ℤ → ℝ
  bIdx : ℤ → Fin n
  bShift : ℤ → ℤ
  bEta : ℤ → ℝ
  tau : ℤ → ℤ
  slopes : Fin n → ℝ
  A : Matrix (Fin n) (Fin n) ℕ
  hbL_eq : ∀ α : ℤ, bL α = P.lift^[(bIdx α).1] u₀ + (bShift α : ℝ)
  hbR_eq : ∀ α : ℤ, bR α = P.lift^[(bIdx α).1] v₀ + (bShift α : ℝ)
  hmake_idx : ∀ (j : Fin n) (l : ℤ),
    ∃ α : ℤ, bL α = P.lift^[j.1] u₀ + (l : ℝ) ∧ bR α = P.lift^[j.1] v₀ + (l : ℝ)
  hb_lt : ∀ α : ℤ, bL α < bR α
  hgap_lt : ∀ α : ℤ, bR α < bL (α + 1)
  hbL_per : ∀ α l : ℤ, bL (α + l * (n : ℤ)) = bL α + (l : ℝ)
  hbR_per : ∀ α l : ℤ, bR (α + l * (n : ℤ)) = bR α + (l : ℝ)
  hEta_on : ∀ α : ℤ, ∀ x ∈ Set.Icc (bL α) (bR α), semiconjugacyLift P x = bEta α
  hEta_eq : ∀ α : ℤ,
    bEta α = (P.deg : ℝ) ^ (bIdx α).1 * ((k : ℝ) / ((P.deg : ℝ) ^ n - 1)) + (bShift α : ℝ)
  hEta_strict : StrictMono bEta
  hEta_per : ∀ α l : ℤ, bEta (α + l * (n : ℤ)) = bEta α + (l : ℝ)
  hzero_cap : ∃ α₀ : ℤ, (0 : ℝ) ∈ Set.Ioo (bL α₀) (bR α₀)
  hbrk_cap : ∃ α₁ : ℤ, P.brk ∈ Set.Ioo (bL α₁) (bR α₁)
  hF_bL : ∀ α : ℤ, P.lift (bL α) = bL (tau α)
  hF_bR : ∀ α : ℤ, P.lift (bR α) = bR (tau α)
  htau_strict : StrictMono tau
  htau_per : ∀ α l : ℤ, tau (α + l * (n : ℤ)) = tau α + (P.deg : ℤ) * l * (n : ℤ)
  hblk_no_brk : ∀ α : ℤ, ∀ x ∈ Set.Icc (bR α) (bL (α + 1)), ¬ isAnyBreak P x
  hslopes_mem : ∀ r : Fin n, slopes r = P.slopeLeft ∨ slopes r = P.slopeRight
  hblk_aff : ∀ α : ℤ, ∀ x ∈ Set.Icc (bR α) (bL (α + 1)),
    P.lift x = P.lift (bR α) + slopes (modFin hn α) * (x - bR α)
  hblk_rslope : ∀ α : ℤ, ∀ x ∈ Set.Icc (bR α) (bL (α + 1)),
    rightSlope P x = slopes (modFin hn α) ∧ leftSlope P x = slopes (modFin hn α)
  hA_def : ∀ r s : Fin n, A r s =
    ((Finset.Ico (tau (r.1 : ℤ)) (tau ((r.1 : ℤ) + 1))).filter
      (fun β : ℤ => β % (n : ℤ) = (s.1 : ℤ))).card
private theorem exists_markovSystem (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ)
    (hattr : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ)) :
    Nonempty (MarkovSystem P xf n k) := by
 let T:=AddCircle (1:ℝ)
 have hn:=hattr.1.1;have Z:(0:ℤ)<n:=by omega
 obtain⟨_,_,_,_,_,hp,u,zL,zR,v,_,_,Y,U,X,V,a2,hc,gu,gv,_,_,_,_,_,_,_,⟨jL,a3,cL⟩,
  ⟨jR,hjR,cR⟩,hsm,hlen,hdj⟩:=q1aY P xf n k hattr htf
 have J:=Y.trans U;have I:=X.trans V;have C:=J.trans I;let m (j:Fin n):ℤ:=floor (P.lift^[j.1] u)
 let a (j:Fin n):ℝ:=P.lift^[j.1] u-m j;let b (j:Fin n):ℝ:=P.lift^[j.1] v-m j
 have F:∀ j,a j∈Ico (0:ℝ) 1:=fun j=>⟨q1P.2 (q1F _),by linarith[q14 (P.lift^[j.1] u)]⟩
 have E:∀ j,a j<b j:=fun j=>q1Q (q1M P j.1 C) _
 have a0:∀ j,b j-a j<1:=fun j=>by dsimp only[a,b];linarith[hlen j.1 j.2]
 have D:∀ (j:Fin n) {x},x∈Icc (a j) (b j)→(x:T)∈
     (fun t:ℝ=>(t:T)) '' (P.lift^[j.1] '' Icc u v):=fun j {x} hx=>by
  obtain⟨w,hw,fw⟩:=q1aK (q1C P j.1) C.le
   (by linarith[hx.1]:P.lift^[j.1] u≤x+m j) (by linarith[hx.2])
  exact⟨_,⟨w,hw,rfl⟩,(q1d _ _).2 ⟨m j,by linarith⟩⟩
 have K:∀ i j,i≠j→a i≤a j→b i<a j:=fun i j ne h=>by
  by_contra g;exact q1aA.1 (hdj i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne ne))
   (D i ⟨h,q1h g⟩) (D j ⟨q1a,(E j).le⟩)
 let jF:Fin n:=⟨jR,hjR⟩;have q:(1:ℝ)∈Ioo (a jF) (b jF):=by
  set l:ℤ:=floor (P.lift^[jR] zR)-m jF;have iR:P.lift^[jR] zR=floor (P.lift^[jR] zR):=(q1X _).2 cR
  have hl:P.lift^[jR] zR-m jF=l:=by dsimp[l];push_cast;linarith
  have l1:a jF<l:=hl▸q1Q (q1M P jR (J.trans X)) _;have l2:(l:ℝ)<b jF:=hl▸q1Q (q1M P jR V) _
  have:(0:ℤ)<l:=by exact_mod_cast(F jF).1.trans_lt l1
  have:l<2:=by exact_mod_cast(by linarith[(F jF).2,a0 jF]:(l:ℝ)<2)
  simpa[show l=1 by omega] using And.intro l1 l2
 let S:=(Finset.univ.image a).orderIsoOfFin (by
  rw[Finset.card_image_of_injective _ fun i j e=>by by_contra h;linarith[K i j h e.le,E i],
   Finset.card_fin])
 let of (r:Fin n):=(Finset.mem_image.1 (S r).2).choose
 have oe:∀ r,a (of r)=S r:=fun r=>(Finset.mem_image.1 (S r).2).choose_spec.2
 let c:=Equiv.ofBijective of (Finite.injective_iff_bijective.1 fun r s h=>
  S.injective (Subtype.ext (by rw[←oe,←oe,h])))
 have am:Monotone (a∘c):=fun r s h=>by change a (of r)≤a (of s);rw[oe,oe];exact S.monotone h
 let fL:Fin n:=⟨n-1,by omega⟩;let f:Fin n:=⟨0,by omega⟩;have L:c fL=jF:=by
  by_contra h;set r:=c.symm jF
  have rl:r<fL:=Fin.lt_def.2 (by
   have:r.1≠n-1:=fun e=>h (by have:=q1j c (show r=fL from Fin.ext e);simpa[r] using this.symm)
   dsimp[fL];omega)
  have:=K (c r) (c fL) (c.injective.ne rl.ne) (am rl.le)
  rw[c.apply_symm_apply]at this;linarith[q.2,(F (c fL)).2]
 have a1:b jF<a (c f)+1:=by
  by_cases O:n=1
  · rw[show f=fL from Fin.ext (by dsimp[f,fL];omega),L];linarith[a0 jF]
  · have ne:c f≠jF:=L▸c.injective.ne (mt (q1j Fin.val) (show 0≠n-1 by omega))
    by_contra g;have m2:=D jF (x:=a (c f)+1) ⟨by linarith[q.1,(F (c f)).1],q1h g⟩
    rw[show ((a (c f)+1:ℝ):T)=a (c f) by simpa only[cast_one] using q1N (a (c f)) 1]at m2
    exact q1aA.1 (hdj _ (c f).2 jF.1 jF.2 (Fin.val_ne_of_ne ne)) (D (c f) ⟨q1a,(E _).le⟩) m2
 let d (x:ℤ):Fin n:=c (modFin hn x);let o (x:ℤ):ℤ:=x/n-m (d x)
 let bL (x:ℤ):ℝ:=a (d x)+((x/n:ℤ):ℝ);let bR (x:ℤ):ℝ:=b (d x)+((x/n:ℤ):ℝ)
 let bE (x:ℤ):ℝ:=semiconjugacyLift P (bL x)
 have eL:∀ x,bL x=P.lift^[(d x).1] u+o x:=fun x=>by dsimp[bL,a,o];push_cast;ring1
 have eR:∀ x,bR x=P.lift^[(d x).1] v+o x:=fun x=>by dsimp[bR,b,o];push_cast;ring1
 have M:∀ x,bL x<bR x:=fun x=>add_lt_add_of_lt_of_le (E (d x)) q1a
 have H:∀ x l:ℤ,bL (x+l*n)=bL x+l:=fun x l=>by
  dsimp[bL,d];rw[modFin_add_mul hn,add_mul_ediv_right _ _ Z.ne'];push_cast;ring1
 have R:∀ x l:ℤ,bR (x+l*n)=bR x+l:=fun x l=>by
  dsimp[bR,d];rw[modFin_add_mul hn,add_mul_ediv_right _ _ Z.ne'];push_cast;ring1
 have br:∀ r:Fin n,bL r.1=a (c r)∧bR r.1=b (c r):=fun r=>by
  simp[bL,bR,d,modFin_fin hn,ediv_eq_zero_of_lt (q19 r.1) (by exact_mod_cast r.2:(r.1:ℤ)<n)]
 have G:∀ x,bR x<bL (x+1):=fun x=>by
  set r:=modFin hn x;rw[q1K hn x,R,add_right_comm (r.1:ℤ),H,(br r).2];by_cases hr:r.1+1<n
  · let r':Fin n:=⟨r.1+1,hr⟩;have rr:r<r':=Fin.lt_def.2 (Nat.lt_succ_self _)
    simpa[show (r.1:ℤ)+1=r'.1 by simp[r'],(br r').1] using K _ _ (c.injective.ne rr.ne) (am rr.le)
  · rw[show r=fL from Fin.ext (by dsimp[fL];omega),L,
     show (fL.1:ℤ)+1=f.1+1*n by dsimp[fL,f];omega,H,(br f).1];simpa using a1
 have Q:=q1a9 fun x=>(M x).trans (G x)
 have eH:∀ x w,w∈Icc u v→semiconjugacyLift P (P.lift^[(d x).1] w+o x) =
     (P.deg:ℝ)^(d x).1*(k/((P.deg:ℝ)^n-1))+o x:=fun x w hw=>by
  rw[q1a3,q1k,hsm w hw]
 have eE:∀ x,bE x=(P.deg:ℝ)^(d x).1*(k/((P.deg:ℝ)^n-1))+o x:=fun x=>(q1j _ (eL x)).trans (eH x u
   ⟨q1a,C.le⟩)
 have oE:∀ x y,y∈Icc (bL x) (bR x)→semiconjugacyLift P y=bE x:=fun x y p=>
  q1w ((((q1j _ (eR x)).trans (eH x v ⟨C.le,q1a⟩)).trans (eE x).symm)▸ q1H P p.2) (q1H P p.1)
 have pE:∀ x l:ℤ,bE (x+l*n)=bE x+l:=fun x l=>by dsimp[bE];rw[H,q1a3]
 have sE:StrictMono bE:=q1a9 fun x=>
  q1v (q1H P (Q (q1T x)).le) fun eq=>by
   by_cases O:n=1
   · have:=pE x 1;rw[O]at this;simp at this;linarith
   · refine q1dv hp (d x).2 (d (x+1)).2 (fun h=>?_) (o x-o (x+1))
      (by push_cast;linarith[eE x,eE (x+1)])
     have e:=q1j (fun i:Fin n=>(i.1:ℤ)) (c.injective (Fin.ext h))
     have:(x+1-x) % (n:ℤ)=0:=by rw[sub_emod,←q1a6 hn (x+1),←q1a6 hn x,←e,sub_self,zero_emod]
     rw[add_sub_cancel_left,emod_eq_of_lt zero_le_one (by omega)]at this;omega
 have mk:∀ (j:Fin n) (s:ℤ),∃ y,bL y=P.lift^[j.1] u+s∧bR y=P.lift^[j.1] v+s:=
  fun j s=>⟨(c.symm j).1+(s+m j)*n,
   by rw[H,(br _).1,c.apply_symm_apply];dsimp[a];push_cast;ring1,
   by rw[R,(br _).2,c.apply_symm_apply];dsimp[b];push_cast;ring1⟩
 have ht:∀ x,∃ y,P.lift (bL x)=bL y∧P.lift (bR x)=bR y:=fun x=>by
  have st:∀ w,P.lift (P.lift^[(d x).1] w+o x)=P.lift^[(d x).1+ 1] w+P.deg*o x:=
   fun w=>by rw[q1aG,q1c]
  by_cases hj:(d x).1+1<n
  · exact(mk ⟨_,hj⟩ (P.deg*o x)).imp fun _ h=>
     ⟨by rw[eL,st,h.1];push_cast;rfl,by rw[eR,st,h.2];push_cast;rfl⟩
  · unfold returnLift at gu gv;have jn:(d x).1+1=n:=by omega
    exact(mk f (k+P.deg*o x)).imp fun _ h=>
     ⟨by rw[eL,st,jn,h.1];dsimp[f];push_cast;linarith,
      by rw[eR,st,jn,h.2];dsimp[f];push_cast;linarith⟩
 let tu (x:ℤ):ℤ:=(ht x).choose;have B:∀ x,P.lift (bL x)=bL (tu x):=fun x=>(ht x).choose_spec.1
 have a4:∀ x,P.lift (bR x)=bR (tu x):=fun x=>(ht x).choose_spec.2
 have zc:∃ N,(0:ℝ)∈Ioo (bL N) (bR N):=by
  obtain⟨y,O,h2⟩:=mk jF (-m jF-1);dsimp[a,b]at q
  exact⟨y,by rw[O];push_cast;linarith[q.1],by rw[h2];push_cast;linarith[q.2]⟩
 have bc:∃ x1,P.brk∈Ioo (bL x1) (bR x1):=by
  obtain⟨l,hl⟩:=(q1d P.brk _).1 cL.symm;obtain⟨y,O,h2⟩:=mk ⟨jL,a3⟩ l;have sm:=q1M P jL
  exact⟨y,by rw[O];linarith[sm Y],by rw[h2];linarith[sm (U.trans I)]⟩
 have nb:∀ x y,y∈Icc (bR x) (bL (x+1))→¬isAnyBreak P y:=by
  have sR:=q1a9 fun x=>(G x).trans (M (x+1))
  intro x y p hb
  obtain⟨N,h0⟩: ∃ g,y-floor y∈Ioo (bL g) (bR g):=hb.elim
   (fun i=>by simpa[sub_eq_zero.2 i] using zc) fun b=>b.symm▸bc
  have:=H N (floor y);have:=R N (floor y)
  rcases le_or_gt (N+floor y*n) x with h|h
  exacts[by linarith[sR.monotone h,p.1,h0.2],by linarith[Q.monotone (q1aC.2 h),p.2,h0.1]]
 let sl (r:Fin n):ℝ:=rightSlope P (bR r.1)
 have sr:∀ x,rightSlope P (bR x)=sl (modFin hn x):=fun x=>by
  conv_lhs=>rw[q1K hn x,R]
  unfold sl rightSlope;rw[floor_add_intCast,cast_add,add_sub_add_right_eq_sub]
 exact⟨⟨hn,u,v,J,I,a2,hc,gu,gv,bL,bR,d,o,bE,tu,sl,_,eL,eR,mk,M,G,H,R,oE,eE,sE,pE,
  zc,bc,B,a4,fun x y h=>Q.lt_iff_lt.1 (by rw[←B,←B];exact q1m P (Q h)),
  fun x l=>Q.injective (by rw[←B,H,q1aG,B,H];push_cast;ring1),nb,
  fun r=>by unfold sl rightSlope;split_ifs;exacts[Or.inl rfl,Or.inr rfl],
  fun x y p=>sr x▸(q1aX P (G x) fun z W=>nb x z ⟨W.1.le,W.2.le⟩).1 y p,
  fun x y p=>by
   have lr:=q1aH P (nb x y p)
   rcases q1U p.1 with rfl|hl
   · exact⟨sr x,lr.trans (sr x)⟩
   · have:=(q1aX P hl fun z W=>nb x z ⟨W.1.le,W.2.le.trans p.2⟩).2.trans (sr x)
     exact⟨lr.symm.trans this,this⟩,fun _ _=>rfl⟩⟩
private def msBlk {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (α : ℤ) : Set ℝ :=
  Set.Icc (M.bR α) (M.bL (α + 1))
private theorem ms_bL_strict {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) : StrictMono M.bL :=
  q1a9 (fun α=>lt_trans (M.hb_lt α) (M.hgap_lt α))
private alias q1I := ms_bL_strict
private theorem ms_bR_strict {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) : StrictMono M.bR :=
  q1a9 (fun α=>lt_trans (M.hgap_lt α) (M.hb_lt (α + 1)))
private theorem ms_slope_pos {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (r : Fin n) : 0 < M.slopes r := by
 rcases M.hslopes_mem r with h|h <;> rw[h]
 exacts[q1a0 P,P.slopeRight_pos]
private theorem ms_blk_per {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (α l : ℤ) :
    M.bL (α + l * (n : ℤ) + 1) - M.bR (α + l * (n : ℤ)) = M.bL (α + 1) - M.bR α := by
 rw[show α + l*n+1=(α + 1)+l*n by ring1,M.hbL_per,M.hbR_per];ring1
private theorem q1pt {P xf n k} (M : MarkovSystem P xf n k) (x : ℝ) :
    (∃ a, x ∈ Ioo (M.bL a) (M.bR a)) ∨ ∃ a, x ∈ msBlk M a := by
 have d:(0:ℤ)<n:=by have:=M.hn;omega
 obtain⟨K,c⟩:=exists_nat_gt |x-M.bL 0|;have ha:=abs_lt.1 c
 have kp:0<K:=by exact_mod_cast(abs_nonneg _).trans_lt c
 obtain⟨a,_,h,i⟩:=q1im (g:=x) (q1I M) (mul_lt_mul_of_pos_right (by omega : -(K:ℤ)<K) d)
  (by rw[show -(K:ℤ)*n=0 + -(K:ℤ)*n by ring1,M.hbL_per];push_cast;linarith)
  (by rw[show (K:ℤ)*n=0+K*n by ring1,M.hbL_per];push_cast;linarith)
 rcases lt_or_ge x (M.bR a) with b|b
 · exact(q1U h).elim (fun e=>Or.inr ⟨a-1,by simpa[←e] using(M.hgap_lt (a-1)).le,
    by simp[←e]⟩) fun f=>Or.inl ⟨a,f,b⟩
 · exact Or.inr ⟨a,b,i.le⟩
private theorem ms_blk_disj_basin {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {α β : ℤ} {x : ℝ}
    (h1 : x ∈ msBlk M α) (h2 : x ∈ Set.Ioo (M.bL β) (M.bR β)) : False := by
 rcases le_or_gt β α with h|h
 · linarith[(ms_bR_strict M).monotone h,h1.1,h2.2]
 · linarith[(q1I M).monotone (q1aC.2 h),h1.2,h2.1]
private alias q1aN := ms_blk_disj_basin
private theorem ms_imm_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈ immediateBasin P xf n k ↔
      ∃ α : ℤ, x ∈ Set.Ioo (M.bL α) (M.bR α) := by
 unfold immediateBasin;rw[M.hcomp];simp only[q1S];refine⟨fun⟨j,f,_,⟨w,b,rfl⟩,e⟩=>?_,fun⟨a,d⟩=>?_⟩
 · obtain⟨l,hl⟩:=(q1d x _).1 e.symm;obtain⟨a,h,g⟩:=M.hmake_idx ⟨j,f⟩ l;have c:=q1M P j
   exact⟨a,by rw[h];linarith[c b.1],by rw[g];linarith[c b.2]⟩
 · obtain⟨w,b,fw⟩:=exists_Ioo_eq (q1C P (M.bIdx a).1)
    (M.hu₀_lt.trans M.hv₀_gt).le (by linarith[M.hbL_eq a,d.1]:_<x-M.bShift a)
    (by linarith[M.hbR_eq a,d.2])
   exact⟨_,(M.bIdx a).2,_,⟨w,b,rfl⟩,(q1d _ _).2 ⟨-M.bShift a,by push_cast;linarith⟩⟩
private theorem q1mi {P : TwoSlopeMap} {a : ℝ} {n j : ℕ} {k : ℤ} (M : MarkovSystem P a n k)
    (h : j < n) : P.circleMap^[j] (a : AddCircle (1 : ℝ)) ∈ immediateBasin P a n k :=
 q1i P j a▸q1S.2 ⟨j,h,_,⟨a,M.hcomp.symm▸⟨M.hu₀_lt,M.hv₀_gt⟩,rfl⟩,rfl⟩
private theorem q1oi {P xf n k} (M : MarkovSystem P xf n k) : IsOpen (immediateBasin P xf n k) := by
 unfold immediateBasin;rw[M.hcomp];refine isOpen_biUnion fun j _=>q1aI _ ?_
 rw[show P.lift^[j] '' Ioo M.u₀ M.v₀=Ioo (P.lift^[j] M.u₀) (P.lift^[j] M.v₀) from
  Subset.antisymm (by rintro _ ⟨w,b,rfl⟩;exact⟨(q1M P j) b.1,
   (q1M P j) b.2⟩) fun y a=>exists_Ioo_eq
   (q1C P j) (M.hu₀_lt.trans M.hv₀_gt).le a.1 a.2]
 exact isOpen_Ioo
private theorem ms_fullBasin_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (q : AddCircle (1 : ℝ)) :
    q ∈ fullBasin P.circleMap (xf : AddCircle (1 : ℝ)) n ↔
      ∃ i : ℕ, P.circleMap^[i] q ∈ immediateBasin P xf n k := by
 have hn:=M.hn;refine⟨fun⟨j,g,e⟩=>?_,fun⟨i,h⟩=>?_⟩
 · obtain⟨m,f⟩:=(e.eventually ((q1oi M).mem_nhds (q1mi M g))).exists;exact⟨m*n,f⟩
 · obtain⟨j,_,⟨_,⟨w,c,rfl⟩,ew⟩⟩:=q1S.1 h;have b:=q1ct c ew;set s:=i/n+1;set d:=s*n-i
   have l:d+i=s*n:=q1aD (by
    dsimp[s];rw[add_mul,one_mul,q1l (i/n)];exact(Nat.lt_mul_div_succ i (by omega)).le)
   have o:returnLift P n k xf=xf:=by
    have t:xf∈liftedImmediateComponent P xf n k:=M.hcomp.symm▸⟨M.hu₀_lt,M.hv₀_gt⟩
    exact q1t ((((q1C P n).sub q1aB).tendsto xf).comp t) ((t.comp (q1aS 1)).congr fun m=>q1c _ m xf)
   have a:=(((q1aQ P).iterate d).tendsto _).comp b
   rw[←q1b,show P.circleMap^[d+j] (xf:AddCircle (1:ℝ))=P.circleMap^[(d+j) % n] xf by
    conv_lhs=>rw[←q17 (d+j) n,q1q,q1b,q1l,
     q1a8 P n k,q1s o]]at a
   exact⟨_,mod_lt _ (by omega),(tendsto_add_atTop_iff_nat s).1 (a.congr fun m=>by
    change P.circleMap^[d] (P.circleMap^[m*n] (P.circleMap^[i] q))=_
    rw[←q1b,←q1b,show d+m*n+i=(m+s)*n by rw[add_mul,←l];ring1])⟩
private theorem ms_isOpen_fullBasin {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) :
    IsOpen (fullBasin P.circleMap (xf : AddCircle (1 : ℝ)) n) := by
 rw[show fullBasin P.circleMap (xf:AddCircle (1:ℝ)) n =
  ⋃ i,P.circleMap^[i] ⁻¹' immediateBasin P xf n k by ext;simp[ms_fullBasin_iff M]]
 exact isOpen_iUnion fun i=>(q1oi M).preimage ((q1aQ P).iterate i)
private theorem ms_liftedBasin_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (x : ℝ) :
    x ∉ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ↔
      ∃ (i : ℕ) (α : ℤ), P.lift^[i] x ∈ Set.Ioo (M.bL α) (M.bR α) := by
 change ¬(x:AddCircle (1:ℝ))∉fullBasin P.circleMap _ n↔_
 simp only[Classical.not_not,ms_fullBasin_iff M,q1i,ms_imm_iff M]
private alias q1V := ms_liftedBasin_iff
private theorem ms_liftedRepeller_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (x : ℝ) :
    x ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ↔
      ∀ i : ℕ, ∃ α : ℤ, P.lift^[i] x ∈ msBlk M α := by
 rw[←Classical.not_not (a:=x∈_),q1V M]
 exact⟨fun h i=>(q1pt M (P.lift^[i] x)).resolve_left fun⟨a,c⟩=>h ⟨i,a,c⟩,
  fun h ⟨i,a,c⟩=>let⟨b,hb⟩:=h i;q1aN M hb c⟩
private alias q1G := ms_liftedRepeller_iff
private theorem ms_repeller_iter_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (N : ℕ) (x : ℝ) :
    P.lift^[N] x ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ↔
      x ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n := by
 induction N generalizing x with
 | zero=>rfl
 | succ N d=>
  rw[q1e,d,q1G M,q1G M];refine⟨fun h i=>?_,fun h i=>by simpa[q1e] using h (i+1)⟩
  rcases i with _|i
  · exact(q1pt M x).resolve_left fun⟨a,c⟩=>let⟨b,hb⟩:=h 0
     q1aN M hb ⟨M.hF_bL a▸q1m P c.1,M.hF_bR a▸q1m P c.2⟩
  · simpa[q1e] using h i
private alias q1aE := ms_repeller_iter_iff
private theorem ms_F_iter_bL {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (N : ℕ) (α : ℤ) :
    P.lift^[N] (M.bL α) = M.bL (M.tau^[N] α) := by
 induction N generalizing α with
 | zero=>rfl
 | succ N a=>rw[q1e,M.hF_bL,a,q1e]
private alias q1aF := ms_F_iter_bL
private theorem ms_F_iter_bR {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (N : ℕ) (α : ℤ) :
    P.lift^[N] (M.bR α) = M.bR (M.tau^[N] α) := by
 induction N generalizing α with
 | zero=>rfl
 | succ N a=>rw[q1e,M.hF_bR,a,q1e]
private theorem ms_Eta_tau_iter {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (N : ℕ) (α : ℤ) :
    M.bEta (M.tau^[N] α) = (P.deg : ℝ) ^ N * M.bEta α := by
 rw[←M.hEta_on _ (M.bL _) ⟨q1a,(M.hb_lt _).le⟩,←q1aF,q1k,M.hEta_on _ (M.bL _) ⟨q1a,(M.hb_lt _).le⟩]
private alias q1a5 := ms_Eta_tau_iter
private theorem ms_bL_repeller {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (α : ℤ) :
    M.bL α ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n :=
 (q1G M _).2 fun i=>⟨M.tau^[i] α - 1,
  by simpa[q1aF] using(M.hgap_lt (M.tau^[i] α - 1)).le,by simp[q1aF]⟩
private theorem ms_bR_repeller {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (α : ℤ) :
    M.bR α ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n :=
 (q1G M _).2 fun i=>ms_F_iter_bR M i α▸⟨_,q1a,(M.hgap_lt _).le⟩
private theorem int_Ico_telescope (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ β ∈ Finset.Ico a b, (f (β + 1) - f β)) = f b - f a := by
 obtain⟨m,rfl⟩:=Int.le.dest hab;clear hab;induction m with
 | zero=>simp
 | succ m c=>
  rw[show Finset.Ico a (a+((m+1:ℕ):ℤ))=insert (a+m) (Finset.Ico a (a+m)) by
   ext;simp only[q1f,Finset.mem_insert];omega,Finset.sum_insert (by simp),c,
     Nat.cast_succ,←add_assoc];ring1
private theorem q1tp {P xf n k} (M : MarkovSystem P xf n k) (N : ℕ) (a : ℤ) :
    M.tau^[N] a = M.tau^[N] (modFin M.hn a).1 + (P.deg : ℤ) ^ N * (a / n) * n ∧
      M.tau^[N] (a + 1) = M.tau^[N] ((modFin M.hn a).1 + 1) + (P.deg : ℤ) ^ N * (a / n) * n := by
 have p:∀ N x l,M.tau^[N] (x+l*n)=M.tau^[N] x+(P.deg:ℤ)^N*l*n:=fun N x l=>by
  induction N generalizing x l with
  | zero=>simp
  | succ N b=>rw[q1c,b,M.htau_per,q1c,q12];ring1
 have d:=q1K M.hn a
 exact⟨by conv_lhs=>rw[d,p],
  by rw[show a+1=((modFin M.hn a).1+1)+a/n*n by linarith,p]⟩
private theorem ms_gap_eigenvec {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) :
    ∃ gap : Fin n → ℝ, (∀ r : Fin n, 0 < gap r) ∧
      ∀ r : Fin n, (∑ s : Fin n, (M.A r s : ℝ) * gap s) = (P.deg : ℝ) * gap r := by
 let g (r:Fin n):ℝ:=M.bEta (r.1+1)-M.bEta r.1
 refine⟨g,fun r=>q1g.2 (M.hEta_strict (q1T _)),fun r=>?_⟩
 set S:=Finset.Ico (M.tau r.1) (M.tau (r.1+1))
 have a:∀ b,g (modFin M.hn b)=M.bEta (b+1)-M.bEta b:=fun b=>by
  have d:=q1K M.hn b
  have h:=M.hEta_per ((modFin M.hn b).1+1) (b/n);have f:=M.hEta_per (modFin M.hn b).1 (b/n)
  rw[show ((modFin M.hn b).1:ℤ)+1+b/n*n=b+1 by linarith]at h;rw[←d]at f;dsimp[g];linarith
 have c:(∑ b∈S,g (modFin M.hn b))=P.deg*g r:=by
  rw[q1O rfl fun b _=>a b,int_Ico_telescope M.bEta (M.htau_strict (q1T _)).le,
   show M.bEta (M.tau (r.1+1))=P.deg*M.bEta (r.1+1) by simpa using q1a5 M 1 (r.1+1),
   show M.bEta (M.tau r.1)=P.deg*M.bEta r.1 by simpa using q1a5 M 1 r.1];dsimp[g];ring1
 rw[←c,←Finset.sum_fiberwise_of_maps_to (g:=modFin M.hn) fun _ _=>q1a1 _];refine q1O rfl fun s _=>?_
 rw[q1O rfl fun b e=>show g (modFin M.hn b)=g s by rw[(mem_filter.1 e).2],
  sum_const,nsmul_eq_mul,M.hA_def,Finset.filter_congr fun b _=>q1mf M.hn b s]
private theorem ms_primitive {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∀ r : Fin n, 3 * (n : ℤ) ≤ M.tau^[N] ((r.1 : ℤ) + 1) - M.tau^[N] (r.1 : ℤ)) ∧
      ∀ r s : Fin n, 2 ≤ (M.A ^ N) r s := by
 let T:=M.htau_strict;let U:=M.hEta_strict
 have hn:=M.hn;have p:(0:ℤ)<n:=by omega
 let g (r:Fin n):=M.bEta (r.1+1)-M.bEta r.1
 obtain⟨r0,_,j⟩:=Finset.univ.exists_min_image g ⟨⟨0,by omega⟩,q1a1 _⟩
 have z:0<g r0:=q1g.2 (U (q1T _))
 have hd:(2:ℝ)≤P.deg:=by exact_mod_cast P.two_le_deg
 obtain⟨L,i⟩:=(((tendsto_pow_atTop_atTop_of_one_lt (by linarith:(1:ℝ)<P.deg)).atTop_mul_const
  z).eventually_gt_atTop 4).exists
 refine⟨max L 1,le_max_right _ _,fun N I=>?_⟩
 have o:∀ r:Fin n,3*(n:ℤ)≤M.tau^[N] (r.1+1)-M.tau^[N] r.1:=fun r=>
  q1h fun h=>by
   have F:=mul_le_mul (pow_le_pow_right₀ (by linarith:(1:ℝ)≤P.deg) ((q15 _ _).trans I))
    (j r (q1a1 r)) z.le (by positivity)
   have x:=U.monotone (by omega:M.tau^[N] (r.1+1)≤M.tau^[N] r.1+3*n)
   rw[M.hEta_per,q1a5,q1a5]at x;push_cast at x;dsimp[g]at F;linarith
 have K:∀ m (r s:Fin n),(M.A^m) r s=((Finset.Ico (M.tau^[m] r.1) (M.tau^[m] (r.1+1))).filter
     fun b=>b % (n:ℤ)=s.1).card:=fun m=>by
  induction m with
  | zero=>
   intro r s;rw[pow_zero,Matrix.one_apply,iterate_zero];dsimp only[id_eq]
   rw[show Finset.Ico (r.1:ℤ) (r.1+1) = {(r.1:ℤ)} by ext;simp only[q1f,q1aV];omega,
    Finset.filter_singleton]
   by_cases e:r=s <;> simp[e,←q1mf hn,modFin_fin hn]
  | succ m G=>
   intro r s;rw[pow_succ,Matrix.mul_apply];simp only[G,M.hA_def]
   set S:=Finset.Ico (M.tau^[m] r.1) (M.tau^[m] (r.1+1))
   let f (b:ℤ):=(Finset.Ico (M.tau b) (M.tau (b+1))).filter fun y=>y % (n:ℤ)=s.1
   have J:∀ b,(f b).card=(f (modFin hn b).1).card:=fun b=>by
    obtain⟨C,B⟩:=q1tp M 1 b;simp only[iterate_one,pow_one]at C B
    set c:ℤ:=P.deg*(b/n);rw[←Finset.card_image_of_injective (f (modFin hn
      b).1) (add_left_injective (c*n))]
    congr 1;ext y;simp only[f,Finset.mem_image,Finset.mem_filter,q1f]
    exact⟨fun⟨h,e⟩=>⟨y-c*n,⟨⟨by linarith,by linarith⟩,
      by rw[←q1aL (y-c*n) c n,sub_add_cancel,e]⟩,by ring1⟩,
     fun⟨u,⟨h,e⟩,w⟩=>w▸⟨⟨by linarith,by linarith⟩,by rwa[q1aL]⟩⟩
   rw[show ((Finset.Ico (M.tau^[m+ 1] r.1) (M.tau^[m+ 1] (r.1+1))).filter
     fun y=>y % (n:ℤ)=s.1)=S.biUnion f by
    ext y;simp only[S,f,Finset.mem_biUnion,mem_filter,q1f,q1c]
    exact⟨fun⟨⟨i,l⟩,e⟩=>let⟨b,d,h⟩:=q1im T ((T.iterate m) (q1T _)) i l
     ⟨b,q1f.1 d,h,e⟩,fun⟨b,d,v,e⟩=>⟨⟨(T.monotone d.1).trans v.1,
      v.2.trans_le (T.monotone (q1aC.2 d.2))⟩,e⟩⟩,
    Finset.card_biUnion fun a _ b _ ne=>Finset.disjoint_left.2 fun y i l=>by
     have:=q1f.1 (mem_filter.1 i).1;have:=q1f.1 (mem_filter.1 l).1
     rcases lt_or_gt_of_ne ne with h|h <;> linarith[T.monotone (q1aC.2 h)],
    q1O rfl fun b _=>J b,←Finset.sum_fiberwise_of_maps_to (g:=modFin hn) fun _ _=>q1a1 _]
   exact q1O rfl fun u _=>by
    rw[q1O rfl fun b d=>show (f (modFin hn b).1).card=(f u.1).card by rw[(mem_filter.1 d).2],
     sum_const,smul_eq_mul,Finset.filter_congr fun b _=>q1mf hn b u]
 refine⟨o,fun r s=>?_⟩;rw[K];have:=o r;set a:=M.tau^[N] r.1;set q:=a/n+1
 have:=mul_ediv_add_emod a n;have:=emod_nonneg a p.ne';have:=emod_lt_of_pos a p
 have E:=q19 (α:=ℤ) s.1;have D:(s.1:ℤ)<n:=by exact_mod_cast s.2
 have t:∀ c:ℤ,c=0∨c=1→s.1+(q+c)*n∈
     (Finset.Ico a (M.tau^[N] (r.1+1))).filter fun b=>b % (n:ℤ)=s.1:=fun c H=>
  mem_filter.2 ⟨q1f.2 (by rcases H with rfl|rfl <;> exact⟨by nlinarith,by nlinarith⟩),
   by rw[q1aL,emod_eq_of_lt E D]⟩
 exact(Finset.card_pair (by nlinarith:(s.1:ℤ)+(q+0)*n≠s.1+(q+1)*n)).symm.le.trans
  (Finset.card_le_card fun b d=>(Finset.mem_insert.1 d).elim (·▸t 0 (Or.inl rfl))
   fun h=>q1aV.1 h▸t 1 (Or.inr rfl))
private def msAdm {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {N : ℕ} (γ : Fin (N + 1) → ℤ) : Prop :=
  ∀ i : Fin N, M.tau (γ i.castSucc) ≤ γ i.succ ∧ γ i.succ < M.tau (γ i.castSucc + 1)
private noncomputable def msPathSlope {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {N : ℕ} (γ : Fin (N + 1) → ℤ) : ℝ :=
  ∏ i : Fin N, M.slopes (modFin M.hn (γ i.castSucc))
private theorem msPathSlope_pos {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {N : ℕ} (γ : Fin (N + 1) → ℤ) :
    0 < msPathSlope M γ :=
  Finset.prod_pos (fun _ _=>ms_slope_pos M _)
private theorem ms_cyl_exists {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {N : ℕ} (γ : Fin (N + 1) → ℤ) (hγ : msAdm M γ) :
    ∃ a b : ℝ, M.bR (γ 0) ≤ a ∧ a < b ∧ b ≤ M.bL (γ 0 + 1) ∧
      P.lift^[N] a = M.bR (γ (Fin.last N)) ∧
      P.lift^[N] b = M.bL (γ (Fin.last N) + 1) ∧
      (∀ x ∈ Set.Icc a b, P.lift^[N] x = P.lift^[N] a + msPathSlope M γ * (x - a)) ∧
      (∀ x : ℝ, (∀ i : Fin (N + 1), P.lift^[i.1] x ∈ msBlk M (γ i)) ↔ x ∈ Set.Icc a b) := by
 let T:=M.hblk_aff
 induction N with
 | zero=>exact⟨_,M.bL (γ 0+1),q1a,M.hgap_lt _,q1a,rfl,rfl,fun _ _=>by simp[msPathSlope],
    fun x=>⟨fun h=>h 0,fun h i=>Fin.eq_zero i▸h⟩⟩
 | succ N v=>
  obtain⟨a',b',ha',ab',hb',fa',fb',af',me'⟩:=v (fun i=>γ i.succ) fun i=>hγ i.succ
  have q:=hγ 0;set s:=M.slopes (modFin M.hn (γ 0));have m:=ms_slope_pos M (modFin M.hn (γ 0))
  have t:P.lift (M.bR (γ 0))≤a':=M.hF_bR _▸((ms_bR_strict M).monotone q.1).trans ha'
  have hi:b'≤P.lift (M.bL (γ 0+1)):=M.hF_bL _▸hb'.trans ((q1I M).monotone (q1aC.2 q.2))
  have fb1:=T (γ 0) _ ⟨(M.hgap_lt _).le,q1a⟩;let d u:=M.bR (γ 0)+(u-P.lift (M.bR (γ 0)))/s
  have l:M.bR (γ 0)≤d a':=le_add_of_nonneg_right (div_nonneg (q1P.2 t) m.le)
  have p:d a'<d b':=add_lt_add_of_le_of_lt q1a ((div_lt_div_iff_of_pos_right m).2 (q1Q ab' _))
  have g:d b'≤M.bL (γ 0+1):=by
   linarith[(div_le_iff₀ m).2 (by linarith:b'-P.lift (M.bR (γ 0))≤(M.bL (γ 0+1)-M.bR (γ 0))*s)]
  have r:∀ u,d u∈msBlk M (γ 0)→P.lift (d u)=u:=fun u w=>by
   rw[T _ _ w];dsimp only[d];rw[add_sub_cancel_left,mul_div_cancel₀ _ m.ne'];ring1
  have c:=r a' ⟨l,p.le.trans g⟩;have f:=r b' ⟨l.trans p.le,g⟩;set a:=d a';set b:=d b'
  refine⟨a,b,l,p,g,by rw[q1e,c,fa'];rfl,by rw[q1e,f,fb'];rfl,
   fun x e=>?_,fun x=>?_⟩
  · have o:P.lift x∈Icc a' b':=⟨c▸(q1m P).monotone e.1,f▸(q1m P).monotone e.2⟩
    rw[q1e,q1e,c,af' _ o,←c,T _ x ⟨l.trans e.1,e.2.trans g⟩,T _ a ⟨l,p.le.trans g⟩,
     show msPathSlope M γ = s*msPathSlope M (fun i=>γ i.succ) by
      unfold msPathSlope;rw[Fin.prod_univ_succ];rfl];ring1
  · refine⟨fun h=>?_,fun e i=>Fin.cases ⟨l.trans e.1,e.2.trans g⟩ (fun j=>?_) i⟩
    · have o:=(me' (P.lift x)).1 fun i=>by simpa[q1e] using h i.succ
      exact⟨(q1m P).le_iff_le.1 (c.symm▸o.1),(q1m P).le_iff_le.1 (f.symm▸o.2)⟩
    · simpa[q1e] using(me' (P.lift x)).2 ⟨c▸(q1m P).monotone e.1,f▸(q1m P).monotone e.2⟩ j
private theorem q1tb {P xf n k} (M : MarkovSystem P xf n k) {a b : ℤ} {x : ℝ}
    (c : x ∈ msBlk M a) (d : P.lift x ∈ msBlk M b) : b ∈ Finset.Ico (M.tau a) (M.tau (a + 1)) := by
 have lo:M.bR (M.tau a)≤P.lift x:=M.hF_bR a▸(q1m P).monotone c.1
 have hi:P.lift x≤M.bL (M.tau (a+1)):=M.hF_bL _▸(q1m P).monotone c.2
 exact q1f.2 ⟨q1h fun h=>by
   linarith[(q1I M).monotone (show b+1≤M.tau a by omega),M.hb_lt (M.tau a),d.2],
  q1o fun h=>by linarith[(q1I M).monotone h,M.hb_lt b,d.1]⟩
private theorem q1rp {P : TwoSlopeMap} {a : ℝ} {n : ℕ} {k : ℤ} (M : MarkovSystem P a n k) {x : ℝ}
    (b : x ∈ liftedRepeller P.circleMap (a : AddCircle (1 : ℝ)) n) (N : ℕ) :
    ∃ g : Fin (N + 1) → ℤ, msAdm M g ∧ (∀ i, P.lift^[i.1] x ∈ msBlk M (g i)) ∧
      iterRightSlope P N x = msPathSlope M g ∧ iterLeftSlope P N x = msPathSlope M g := by
 let T:=M.hblk_rslope;have d:=(q1G M x).1 b;let g (i:Fin (N+1)):=(d i.1).choose
 have c:∀ i,P.lift^[i.1] x∈msBlk M (g i):=fun i=>(d i.1).choose_spec
 exact⟨g,fun i=>q1f.1 (q1tb M (c i.castSucc) (by have h:=c i.succ;rwa[Fin.val_succ,q1c]at h)),c,
  by rw[iterRightSlope,msPathSlope,←q1aW]
     exact q11 rfl fun i _=>(T _ _ (c i.castSucc)).1,
  by rw[iterLeftSlope,msPathSlope,←q1aW]
     exact q11 rfl fun i _=>(T _ _ (c i.castSucc)).2⟩
private theorem q1nn {P : TwoSlopeMap} {a : ℝ} {n m : ℕ} {k l : ℤ}
    (f : IsAttractingPeriodicPoint P.circleMap (a : AddCircle (1 : ℝ)) n)
    (p : P.lift^[n] a = a + k) (e : 1 ≤ m) {z o : ℝ} (c : 0 < o)
    (i : ∀ y ∈ Icc (z - o) z, P.lift^[m] y = y + l) : False := by
 obtain⟨_,R,Q,L,_⟩:=q1aY P a n k f p;have X:=i z ⟨by linarith,q1a⟩
 set T:={w|w≤z∧∀ y∈Icc w z,P.lift^[m] y=y+l}
 have F:BddBelow T:=⟨z-1,fun w t=>q1h fun h=>by
  have D:=q1a7 P m z (-1);push_cast at D;rw[show z + -1=z-1 by ring1,X]at D
  linarith[t.2 (z-1) ⟨h.le,by linarith⟩,q1z P e]⟩
 set r:=sInf T;have B:=(csInf_le F ⟨by linarith,i⟩).trans_lt (sub_lt_self z c)
 have C:∀ y∈Icc r z,P.lift^[m] y=y+l:=fun y S=>
  (isClosed_eq (q1C P m) (q1x.add q1aB)).closure_subset_iff.2
   (fun u (v:u∈Ioc r z)=>by
    obtain⟨w,t,G⟩:=exists_lt_of_csInf_lt (⟨z,q1a,fun y g=>by rwa[q1w g.2 g.1]⟩:T.Nonempty) v.1
    exact t.2 u ⟨G.le,v.2⟩) ((closure_Ioc B.ne).symm▸S)
 have H:=C r ⟨q1a,B.le⟩
 obtain⟨O,_,E⟩: ∃ j<m,isAnyBreak P (P.lift^[j] r):=q1u fun M=>by
  obtain⟨d,hd,V⟩:=q1W P m r;set y:=min z (r+d);have x:r<y:=lt_min B (by linarith)
  have J:iterRightSlope P m r=1:=q1aT (q1g.2 x).ne' (by linarith[V y ⟨x.le,q1D _ _⟩,C y ⟨x.le,q1E _
    _⟩])
  obtain⟨d',hd',W⟩:=q1J P m r
  exact(sub_lt_self r hd').not_ge (csInf_le F ⟨by linarith,fun u v=>
   if h:u≤r then by
    rw[W u ⟨v.1,h⟩,show iterLeftSlope P m r=1 from(q11 rfl fun j U=>
     q1aH P fun b=>M ⟨j,mem_range.1 U,b⟩).trans J,H];ring1
   else C u ⟨le_of_not_ge h,v.2⟩⟩)
 set q:=(P.lift^[O] r:AddCircle (1:ℝ))
 have K:P.circleMap^[m] q=q:=by dsimp[q];rw[←q1i,←q1b,q1q,q1b,q1i,(q1d _ r).2 ⟨l,by linarith⟩,q1i]
 obtain⟨N,_,⟨_,⟨w,t,rfl⟩,ew⟩⟩:=q1S.1 (E.elim
  (fun h=>((q1X _).1 h).symm▸R) fun h=>((q1aJ P _).1 h).symm▸Q)
 have I:=q1ct t ew;have eq:=q1ps f.1.1 e I (q1A.congr fun s=>q1l s m▸(q1aM K s).symm)
 exact L ⟨N,E.imp (eq.trans∘(q1X _).1) (eq.trans∘(q1aJ P _).1)⟩
open scoped Classical in
private theorem ms_attracting_of_slopes_lt_one {P : TwoSlopeMap} {m : ℕ} (hm : 1 ≤ m)
    {z : ℝ} {l : ℤ} (hFz : P.lift^[m] z = z + (l : ℝ))
    (hl : iterLeftSlope P m z < 1) (hr : iterRightSlope P m z < 1) :
    ∃ m₀ : ℕ, m₀ ≤ m ∧ IsAttractingPeriodicPoint P.circleMap (z : AddCircle (1 : ℝ)) m₀ := by
 let T:=AddCircle (1:ℝ)
 have c:P.circleMap^[m] (z:T)=z:=by rw[q1i,hFz,q1N]
 have g:∃ r,1≤r∧P.circleMap^[r] (z:T)=z:=⟨m,hm,c⟩;set a:=Nat.find g;obtain⟨k,b⟩:=Nat.find_spec g
 have C:IsMinimalPeriod P.circleMap z a:=⟨k,b,fun r K J j=>Nat.find_min g J ⟨K,j⟩⟩
 have G:∀ s,P.circleMap^[s*a] (z:T)=z:=fun s=>by rw[q1l];exact q1aM b s
 obtain⟨q0,B⟩: a∣m:=Nat.dvd_of_mod_eq_zero (by
  by_contra h;rw[←q17 m a,q1q,q1b,q1l a,G]at c
  exact C.2.2 _ (Nat.one_le_iff_ne_zero.2 h) (mod_lt _ (by omega)) c)
 have v:0<q0:=Nat.pos_of_ne_zero fun h=>by simp[h]at B;omega
 have D:0< iterLeftSlope P m z:=prod_pos fun _ _=>leftSlope_pos P _
 have j:0< iterRightSlope P m z:=prod_pos fun _ _=>rightSlope_pos P _
 set S:=max (iterLeftSlope P m z) (iterRightSlope P m z)
 have i:0<S:=D.trans_le (q15 _ _);have u:=max_lt hl hr;obtain⟨q,o,V⟩:=q1J P m z
 obtain⟨p,n,U⟩:=q1W P m z;set d:=min q p;have O:=lt_min o n
 have L:∀ y,|y-z| < d→∀ s,|(returnLift P m l)^[s] y-z| ≤S^s*d:=fun y f s=>by
  induction s with
  | zero=>simpa using f.le
  | succ s E=>
   set w:=(returnLift P m l)^[s] y
   have wd:=abs_le.1 (E.trans (mul_le_of_le_one_left O.le (pow_le_one₀ i.le u.le)))
   have I : |returnLift P m l w-z| ≤S*|w-z|:=by
    rcases le_or_gt w z with h|h
    · rw[show returnLift P m l w-z=iterLeftSlope P m z*(w-z) by
       unfold returnLift;linarith[V w ⟨by linarith[q1E q p],h⟩],abs_mul,abs_of_pos D]
      exact q13 (q15 _ _) (abs_nonneg _)
    · rw[show returnLift P m l w-z=iterRightSlope P m z*(w-z) by
       unfold returnLift;linarith[U w ⟨h.le,by linarith[q1D q p]⟩],abs_mul,abs_of_pos j]
      exact q13 (le_max_right _ _) (abs_nonneg _)
   rw[q1c,q12,mul_assoc];exact I.trans (mul_le_mul_of_nonneg_left E i.le)
 refine⟨a,Nat.find_min' g ⟨hm,c⟩,C,(fun t:ℝ=>(t:T)) '' Ioo (z-d) (z+d),
  q1aI _ isOpen_Ioo,⟨z,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
 rintro _ ⟨y,f,rfl⟩
 have R:Tendsto (fun s=>(returnLift P m l)^[s] y-z) atTop (nhds 0):=
  squeeze_zero_norm (fun s=>(Real.norm_eq_abs _).le.trans (L y (abs_lt.2 ⟨by linarith[f.1],by
    linarith[f.2]⟩) s))
   (by simpa using(q1aR i.le u).mul_const d)
 have H:Tendsto (fun s=>P.circleMap^[s*m] (y:T)) atTop (nhds z):=
  ((q1cc.tendsto z).comp (show Tendsto _ _ _ by simpa using R.add (q1A (x:=z)))).congr
   fun s=>(q1a8 P m l s y).symm
 rw[Metric.tendsto_nhds];intro e N
 obtain⟨W,Q⟩:=eventually_atTop.1 ((eventually_all_finset (range q0)).2 fun r _=>by
  have F:=(((q1aQ P).iterate (r*a)).tendsto _).comp H;rw[G r]at F
  exact(F.congr fun s=>by
   change P.circleMap^[r*a] (P.circleMap^[s*m] y)=_
   rw[←q1b,show r*a+s*m=(s*q0+r)*a by rw[B];ring1]).eventually (ball_mem_nhds _ N))
 exact eventually_atTop.2 ⟨W*q0,fun t M=>by
  simpa only[show t/q0*q0+t % q0=t by linarith[q17 t q0]] using
   Q (t/q0) ((Nat.le_div_iff_mul_le v).2 M) (t % q0) (mem_range.2 (mod_lt t v))⟩
private def q1n {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : List (Fin n) → Fin n → Prop
 | [], _ => True
 | a :: l, e => 0 < A a (l.headD e) ∧ q1n A l e
private theorem q1oa {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : List (Fin n)) (e : Fin n) :
    q1n A (u ++ v) e ↔ q1n A u (v.headD e) ∧ q1n A v e := by
 induction u with
 | nil=>simp[q1n]
 | cons a u c=>
  cases u with|nil=>simp[q1n] | cons b u=>exact(and_congr_right' c).trans and_assoc.symm
open scoped Classical in
private theorem ms_uniform_expansion {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (hattr : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ))
    (M : MarkovSystem P xf n k) :
    ∃ lam C₀ : ℝ, 1 < lam ∧ 0 < C₀ ∧
      (∀ (N : ℕ) (w : Fin (N + 1) → Fin n),
        (∀ i : Fin N, 0 < M.A (w i.castSucc) (w i.succ)) →
        C₀ * lam ^ N ≤ ∏ i : Fin N, M.slopes (w i.castSucc)) ∧
      ∀ (N : ℕ) (γ : Fin (N + 1) → ℤ), msAdm M γ → C₀ * lam ^ N ≤ msPathSlope M γ := by
 let T:=M.hblk_rslope;let U:=P.slopeRight_pos;have hn:=M.hn
 have wl:∀ (u:List (Fin n)) e,q1n M.A u e→∃ g:Fin (u.length+1)→ℤ,
     g 0=(u.headD e).1∧modFin hn (g (last _))=e∧msAdm M g∧
     msPathSlope M g=(u.map M.slopes).prod:=fun u e h=>by
  induction u with
  | nil=>exact⟨fun _=>e.1,rfl,modFin_fin hn e,Fin.elim0,by simp[msPathSlope]⟩
  | cons a u C=>
   obtain⟨x,h0,B,O,I⟩:=C h.2;obtain⟨b,hb⟩:=card_pos.1 (M.hA_def _ _▸h.1)
   obtain⟨bI,bm⟩:=mem_filter.1 hb;rw[q1f]at bI;set q:=b/(n:ℤ)
   have be:b=x 0+q*n:=by rw[h0,←(q1mf hn b _).2 bm];exact q1K hn b
   let g:Fin (u.length+2)→ℤ:=Fin.cons a.1 fun i=>x i+(P.deg:ℤ)^i.1*q*n
   refine⟨g,rfl,by change modFin hn (g (last u.length).succ)=e;simp only[g,Fin.cons_succ,
     modFin_add_mul,B],
    fun i=>Fin.cases (by simpa[g,←be] using bI)
     (fun j=>by simp only[g,Fin.cons_succ,Fin.castSucc_succ,Fin.val_castSucc,Fin.val_succ,
       M.htau_per,q12]
                have p2:=M.htau_per (x j.castSucc+1) ((P.deg:ℤ)^j.1*q)
                rw[show x j.castSucc+1+(P.deg:ℤ)^j.1*q*n=x j.castSucc+(P.deg:ℤ)^j.1*q*n+1 by
                  ring1]at p2
                have e:(P.deg:ℤ)*((P.deg:ℤ)^j.1*q)*n=P.deg*(P.deg:ℤ)^j.1*q*n:=by ring1
                exact⟨by linarith[(O j).1],by linarith[(O j).2]⟩) i,
    by unfold msPathSlope at I ⊢;change (∏ i:Fin (u.length+1),M.slopes (modFin hn (g i.castSucc)))=_
       rw[Fin.prod_univ_succ];simp only[g,Fin.castSucc_zero,Fin.cons_zero,modFin_fin,
         Fin.castSucc_succ,
        Fin.cons_succ,modFin_add_mul,List.map_cons,List.prod_cons,←I]⟩
 have ev:∀ (r:Fin n) (f:Fin (r.1+1)→Fin n),∀ᶠ l:ℝ in nhdsWithin 1 (Ioi 1),
     q1n M.A (ofFn f) (f 0)→l^(r.1+1)≤((ofFn f).map M.slopes).prod:=fun r f=>
  if D:q1n M.A (ofFn f) (f 0) then by
   obtain⟨g,x,B,O,I⟩:=wl (ofFn f) (f 0) D;let m:=r.1+1;have lm:(ofFn f).length=m:=List.length_ofFn
   have d:=q1K hn (g (last _));rw[B,show f 0=(ofFn f).headD (f 0) by simp[List.ofFn_succ],←x]at d
   obtain⟨a,b,_,ab,_,fa,fb,_,me⟩:=ms_cyl_exists M g O;obtain⟨c,hc⟩: ∃ c,g (last _)/n=c:=⟨_,rfl⟩
   rw[hc]at d;rw[d,M.hbR_per]at fa;rw[d,show g 0+c*n+1=(g 0+1)+c*n by ring1,M.hbL_per]at fb
   obtain⟨z,hz,ez⟩:=q1aK (f:=fun t=>P.lift^[(ofFn f).length] t-t)
    ((q1C P _).sub q1x) (y:=c) ab.le (by linarith) (by linarith)
   have fz:P.lift^[m] z=z+c:=by rw[←lm];linarith
   have Q:=(me z).2 hz
   have R:iterRightSlope P m z=msPathSlope M g∧iterLeftSlope P m z=msPathSlope M g:=by
    rw[←lm];simp only[iterRightSlope,iterLeftSlope,msPathSlope,←q1aW]
    exact⟨q11 rfl fun i _=>(T _ _ (Q i.castSucc)).1,q11 rfl fun i _=>(T _ _ (Q i.castSucc)).2⟩
   have gt:1<msPathSlope M g:=q1o fun h=>(lt_or_eq_of_le h).elim (fun L=>by
     obtain⟨m0,_,az⟩:=ms_attracting_of_slopes_lt_one (Nat.succ_pos _) fz (R.2.trans_lt
       L) (R.1.trans_lt L)
     obtain⟨j,hj,zj⟩:=(q1aY P xf n k hattr htf).1.2 _ m0 az
     obtain⟨q,hq⟩:=(ms_imm_iff M z).1 (zj.symm▸q1mi M hj);exact q1aN M (Q 0) hq)
    fun L=>let⟨d',hd',fl⟩:=q1J P m z
     q1nn hattr htf (Nat.succ_pos _) hd' fun y hy=>by rw[fl y hy,R.2.trans L,fz];ring1
   exact((continuous_pow m).continuousWithinAt.eventually
    (gt_mem_nhds (show (1:ℝ)^m<_ by rwa[one_pow,←I]))).mono fun l hl _=>hl.le
  else Eventually.of_forall fun _ g=>(D g).elim
 have:(nhdsWithin (1:ℝ) (Ioi 1)).NeBot:=nhdsWithin_Ioi_neBot q1a
 obtain⟨lm,X,K⟩:=((eventually_all.2 fun r=>eventually_all.2 (ev r)).and self_mem_nhdsWithin).exists
 change 1<lm at K;have J:0<lm:=q10.trans K;set H:=(P.slopeRight/lm)^n
 have Z:=div_pos U J;have rl:=(div_le_one J).2 (P.slopeRight_lt_one.trans K).le
 have S:∀ (u:List (Fin n)) (e:Fin n),q1n M.A u e→H*lm^u.length≤(u.map M.slopes).prod:=by
  intro u;generalize hN:u.length=N
  induction N using Nat.strong_induction_on generalizing u with
  | h N C=>
   intro e D;by_cases E:N≤n
   · have p1:P.slopeRight^N≤(u.map M.slopes).prod:=by
      subst hN;clear C E;induction u with
      | nil=>simp
      | cons a u iu=>
       have sg:P.slopeRight≤M.slopes a:=(M.hslopes_mem a).elim
        (fun h=>h.symm▸q1ab P) fun h=>h.symm.le
       have bp:=U;simp only[List.length_cons,q12,List.map_cons,List.prod_cons]
       exact mul_le_mul sg (iu D.2) (by positivity) (ms_slope_pos M a).le
     exact((q13 (pow_le_pow_of_le_one Z.le rl E)
      (by positivity)).trans_eq (by rw[div_pow,div_mul_cancel₀ _ (q1R N J.ne')])).trans p1
   · let f (i:Fin (n+1)):Fin n:=(u.drop i.1).headD e
     obtain⟨i,j,ne,fe⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp)
     wlog hij:i<j generalizing i j
     · exact this j i ne.symm fe.symm (q1v (q1h hij) ne.symm)
     have lt:i.1<j.1:=hij;set m:=j.1-i.1
     set v:=u.take i.1;set p:=(u.drop i.1).take m;set o:=u.drop j.1;have G:p ++ o=u.drop i.1:=by
      dsimp[p,o];rw[show j.1=i.1+m by omega,←List.drop_drop,List.take_append_drop]
     have eq:u=v ++ (p ++ o):=by rw[G,List.take_append_drop]
     have ha:(p ++ o).headD e=o.headD e:=G.symm▸fe
     have l2:p.length=m:=by simp[p];omega
     have B:m-1+1=m:=by omega
     let F (t:Fin (m-1+1)):=p.get ⟨t.1,by omega⟩
     have ef:ofFn F=p:=List.ext_getElem (by simp[l2,B]) fun _ h _=>List.getElem_ofFn h
     have f0:F 0=o.headD e:=by
      rw[←ha];rcases eu:p with _|⟨a,s⟩;· simp[eu]at l2;omega
      · simp[F,eu]
     rw[eq]at D;obtain⟨o1,V⟩:=(q1oa M.A v _ e).1 D;obtain⟨o2,o3⟩:=(q1oa M.A p o e).1 V
     have c2:lm^m≤(p.map M.slopes).prod:=by
      have h:lm^(m-1+1)≤((ofFn F).map M.slopes).prod:=X ⟨m-1,by omega⟩ F (by rw[f0,ef];exact o2)
      rwa[ef,B]at h
     rw[ha]at o1;have W:(v ++ o).length=N-m:=by simp[v,o];omega
     rw[show (u.map M.slopes).prod=(p.map M.slopes).prod*((v ++ o).map M.slopes).prod by
       conv_lhs=>rw[eq]
       simp only[List.map_append,List.prod_append];ring1,
      show H*lm^N=lm^m*(H*lm^(N-m)) by rw[mul_left_comm,←pow_add,Nat.add_sub_of_le (by omega)]]
     exact mul_le_mul c2 (C (N-m) (by omega) (v ++ o) W _ ((q1oa M.A v o e).2 ⟨o1,o3⟩))
      (by positivity) ((pow_pos J m).le.trans c2)
 have Y:∀ N (w:Fin (N+1)→Fin n),(∀ i:Fin N,0<M.A (w i.castSucc) (w i.succ))→
     H*lm^N≤∏ i:Fin N,M.slopes (w i.castSucc):=fun N w hw=>by
  have ok:∀ N (w:Fin (N+1)→Fin n),(∀ i:Fin N,0<M.A (w i.castSucc) (w i.succ))→
      q1n M.A (ofFn fun i:Fin N=>w i.castSucc) (w (last N)):=fun N=>by
   induction N with|zero=>simp[q1n] | succ N C=>
    intro w h;rw[List.ofFn_succ];exact⟨by cases N <;> simpa using h 0,C (fun i=>w i.succ) fun i=>h
      i.succ⟩
  simpa[List.prod_ofFn] using S _ _ (ok N w hw)
 refine⟨lm,H,K,pow_pos Z n,Y,fun N g hg=>Y N (fun i=>modFin hn (g i)) fun i=>?_⟩
 rw[M.hA_def,card_pos];set a:=g i.castSucc;obtain⟨t1,t2⟩:=q1tp M 1 a
 simp only[iterate_one,pow_one]at t1 t2;have h0:=hg i
 exact⟨g i.succ-P.deg*(a/n)*n,mem_filter.2 ⟨q1f.2 ⟨by linarith,by linarith⟩,
  by rw[show g i.succ-P.deg*(a/n)*n=g i.succ+(-(P.deg:ℤ)*(a/n))*n by ring1,
   q1aL,←q1a6 hn]⟩⟩
open scoped Classical in
private theorem ms_volume_zero {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) :
    MeasureTheory.volume (liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n) = 0 := by
 let T:=AddCircle (1:ℝ);let U:=M.htau_strict
 have hn:=M.hn;set K:=liftedRepeller P.circleMap (xf:T) n;let d (a:ℤ):=M.bL (a+1)-M.bR a
 let v (a:ℤ):=(volume (K∩msBlk M a)).toReal;have j:∀ a,0<d a:=fun a=>q1g.2 (M.hgap_lt a)
 have h:∀ a,volume (K∩msBlk M a)≠⊤:=fun a=>ne_top_of_le_ne_top
  (by rw[msBlk,Real.volume_Icc];exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
 have I:∀ a l:ℤ,v (a+l*n)=v a:=fun a l=>q1j ENNReal.toReal (by
  rw[←measure_preimage_add_right (μ:=volume) (-(l:ℝ)) (K∩msBlk M a)];congr 1;ext x
  have Y:((x + -l:ℝ):T)=x:=by simpa only[cast_neg] using q1N x (-l)
  have G:=M.hbL_per (a+1) l;rw[show (a+1)+l*n=a+l*n+1 by ring1]at G
  simp only[mem_inter_iff,mem_preimage,msBlk,Set.mem_Icc,M.hbR_per,G]
  exact and_congr (by change ((x:ℝ):T)∈chaoticRepeller _ _ _↔
    ((x + -l:ℝ):T)∈chaoticRepeller _ _ _;rw[Y])
   ⟨fun⟨W,V⟩=>⟨by linarith,by linarith⟩,fun⟨W,V⟩=>⟨by linarith,by linarith⟩⟩)
 obtain⟨e,_,o⟩:=Finset.univ.exists_max_image (fun r:Fin n=>v r.1/d r.1) ⟨⟨0,by omega⟩,q1a1 _⟩
 set c:=v e.1/d e.1
 have q:∀ a,v a≤c*d a:=fun a=>(div_le_iff₀ (j a)).1 (by
  rw[q1K hn a,I,show d _=d (modFin hn a).1 from ms_blk_per M _ _]
  exact o (modFin hn a) (q1a1 _))
 have X:c≤0:=q1h fun cp=>by
  have N:∀ a,c*d a≤v a→M.tau (a+1)=M.tau a+1∧c*d (M.tau a)≤v (M.tau a):=
   fun a F=>by
    set s:=M.slopes (modFin hn a);have f:=ms_slope_pos M (modFin hn a)
    set S:=Finset.Ico (M.tau a) (M.tau (a+1));have w:s*d a=M.bL (M.tau (a+1))-M.bR (M.tau a):=by
     have:=M.hblk_aff a _ ⟨(M.hgap_lt a).le,q1a⟩;rw[M.hF_bL,M.hF_bR]at this;dsimp[d];linarith
    set E:=⋃ b∈S,K∩msBlk M b
    have O:volume (K∩msBlk M a)≤ENNReal.ofReal s⁻¹ * ∑ b∈S,volume (K∩msBlk M b):=
     (measure_mono (t:=(fun x=>s*x) ⁻¹' ((fun y=>y+(M.bR (M.tau a)-s*M.bR a)) ⁻¹' E))
      fun x (g:x∈K∩msBlk M a)=>by
       obtain⟨C,p⟩:=g
       have z:s*x+(M.bR (M.tau a)-s*M.bR a)=P.lift x:=by rw[←M.hF_bR,M.hblk_aff a x p];ring1
       obtain⟨b,D⟩:=(q1G M x).1 C 1;rw[iterate_one]at D
       exact q1S.2 ⟨b,q1tb M p D,show s*x+_∈K by rw[z];exact(q1aE M 1 x).2 C,show s*x+_∈_ by rwa[z]⟩
      ).trans (by rw[Real.volume_preimage_mul_left f.ne',measure_preimage_add_right,
       abs_of_pos (inv_pos.2 f)];exact mul_le_mul_right (measure_biUnion_finset_le S _) _)
    have L:s*v a≤∑ b∈S,v b:=(le_inv_mul_iff₀ f).1 (by
     have:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun b _=>h b)) O
     rwa[ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.2 f.le),
      ENNReal.toReal_sum fun b _=>h b]at this)
    have sb:(∑ b∈S,v b)≤c*∑ b∈S,d b:=by rw[mul_sum];exact Finset.sum_le_sum fun b _=>q b
    have u:=int_Ico_telescope M.bL (U (q1T a)).le
    rw[show (∑ b∈S,(M.bL (b+1)-M.bL b))=(∑ b∈S,d b)+∑ b∈S,(M.bR b-M.bL b) by
     rw[←Finset.sum_add_distrib];exact q1O rfl fun b _=>by dsimp[d];ring1]at u
    have i:M.tau (a+1)=M.tau a+1:=q1u fun ne'=>by
     have J:=U (q1T a);rw[←Finset.add_sum_erase _ (fun b=>M.bR b-M.bL b) (q1f.2 ⟨q1a,J⟩)]at u
     have g1:M.bR (M.tau a+1)-M.bL (M.tau a+1)≤∑ b∈S.erase (M.tau a),(M.bR b-M.bL b):=
      Finset.single_le_sum (fun b _=>(q1g.2 (M.hb_lt b)).le)
       (Finset.mem_erase.2 ⟨by omega,q1f.2 ⟨by omega,by omega⟩⟩)
     have:s*d a≤∑ b∈S,d b:=by nlinarith
     linarith[M.hb_lt (M.tau a+1)]
    rw[show S = {M.tau a} by ext;simp only[S,i,q1f,q1aV];omega,
     Finset.sum_singleton]at L
    exact⟨i,by rw[i]at w;change s*d a=d (M.tau a)at w;nlinarith⟩
  have Q:∀ m,M.tau^[m] (e.1+1)=M.tau^[m] e.1+1∧
      c*d (M.tau^[m] e.1)≤v (M.tau^[m] e.1):=fun m=>by
   induction m with
   | zero=>exact⟨rfl,(div_mul_cancel₀ _ (j e.1).ne').le⟩
   | succ m B=>rw[q1c,q1c,B.1];exact N _ B.2
  obtain⟨H,_,R⟩:=ms_primitive M;have:=(R H q1a).1 e;rw[(Q H).1]at this;omega
 exact measure_mono_null (t:=⋃ a:ℤ,K∩msBlk M a)
  (fun x g=>let⟨a,F⟩:=(q1G M x).1 g 0;mem_iUnion.2 ⟨a,g,F⟩)
  (measure_iUnion_null fun a=>((ENNReal.toReal_eq_zero_iff _).1 (q1w
   ((q a).trans (mul_nonpos_of_nonpos_of_nonneg X (j a).le))
   ENNReal.toReal_nonneg)).resolve_right (h a))
private theorem ms_exists_basin_in_Ioo {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {a b : ℝ} (hab : a < b) :
    ∃ w ∈ Set.Ioo a b, ∃ (i : ℕ) (α : ℤ), P.lift^[i] w ∈ Set.Ioo (M.bL α) (M.bR α) := by
 by_contra h
 have v:=measure_mono_null (fun w c=>q1u fun g=>h ⟨w,c,(q1V M w).1 g⟩) (ms_volume_zero M)
 rw[Real.volume_Ioo,ENNReal.ofReal_eq_zero]at v;linarith
private alias q1a4 := ms_exists_basin_in_Ioo
private theorem q1eb {P xf n k} (M : MarkovSystem P xf n k) (a : ℤ) (z : ℝ) :
    (z < M.bL a → semiconjugacyLift P z < M.bEta a) ∧
      (M.bR a < z → M.bEta a < semiconjugacyLift P z) := by
 let T:=M.hEta_strict
 refine⟨fun h=>let⟨_,hu,r,b,hb⟩:=q1a4 M h
   lt_of_mul_lt_mul_left (a:=(P.deg:ℝ)^r) (by
    rw[←q1k,←q1a5]
    exact(M.hEta_on b _ ⟨hb.1.le,hb.2.le⟩▸q1H P (q1M P r hu.1).le).trans_lt
     (T ((q1I M).lt_iff_lt.1 (hb.1.trans (q1aF M r a▸q1M P r hu.2)))))
    (pow_pos (q1p P) r).le,
  fun h=>let⟨_,hu,r,b,hb⟩:=q1a4 M h
   lt_of_mul_lt_mul_left (a:=(P.deg:ℝ)^r) (by
    rw[←q1k,←q1a5]
    exact(T ((ms_bR_strict M).lt_iff_lt.1 ((ms_F_iter_bR M r a▸q1M P r hu.1).trans hb.2))).trans_le
     (M.hEta_on b _ ⟨hb.1.le,hb.2.le⟩▸q1H P (q1M P r hu.2).le)) (pow_pos (q1p P) r).le⟩
private theorem ms_semiconj_eq_iff {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) {x y : ℝ} (hxy : x ≤ y) :
    semiconjugacyLift P x = semiconjugacyLift P y ↔
      x = y ∨ ∃ (m : ℕ) (α : ℤ),
        P.lift^[m] x ∈ Set.Icc (M.bL α) (M.bR α) ∧
        P.lift^[m] y ∈ Set.Icc (M.bL α) (M.bR α) := by
 let T:=M.hEta_on;have q:=q1p P
 refine⟨fun e=>?_,fun h=>h.elim (·▸rfl) fun⟨m,a,b,p⟩=>mul_left_cancel₀ (q1R m q.ne')
  (by rw[←q1k,←q1k,T _ _ b,T _ _ p])⟩
 refine(q1U hxy).imp_right fun o=>?_
 obtain⟨w,j,m,a,b⟩:=q1a4 M o;have f:=q1M P m
 have l:semiconjugacyLift P (P.lift^[m] x)=semiconjugacyLift P (P.lift^[m] y):=by simp only[q1k,e]
 have d:=(f j.1).le.trans b.2.le;have c:=b.1.le.trans (f j.2).le;have i:=q1H P
 exact⟨m,a,⟨q1h fun g=>(((q1eb M a _).1 g).trans_le (T a _ ⟨q1a,(M.hb_lt a).le⟩▸i c)).ne l,d⟩,
  ⟨c,q1h fun g=>((T a _ ⟨(M.hb_lt a).le,q1a⟩▸i d).trans_lt ((q1eb M a _).2 g)).ne l⟩⟩
private theorem ms_fiber_dichotomy {P : TwoSlopeMap} {xf : ℝ} {n : ℕ} {k : ℤ}
    (M : MarkovSystem P xf n k) (y : ℝ) :
    ((∃ (m : ℕ) (l : ℤ),
        (P.deg : ℝ) ^ m * y = (k : ℝ) / ((P.deg : ℝ) ^ n - 1) + (l : ℝ)) ∧
      ∃ a b : ℝ, a < b ∧ {x : ℝ | semiconjugacyLift P x = y} = Set.Icc a b ∧
        a ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ∧
        b ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ∧
        ∀ x ∈ Set.Ioo a b, x ∉ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n) ∨
    ((¬ ∃ (m : ℕ) (l : ℤ),
        (P.deg : ℝ) ^ m * y = (k : ℝ) / ((P.deg : ℝ) ^ n - 1) + (l : ℝ)) ∧
      ∃ x : ℝ, semiconjugacyLift P x = y ∧
        x ∈ liftedRepeller P.circleMap (xf : AddCircle (1 : ℝ)) n ∧
        ∀ z : ℝ, semiconjugacyLift P z = y → z = x) := by
 let T:=M.hEta_on;have hn:=M.hn;have G:=q1p P
 have H:(0:ℝ)<(P.deg:ℝ)^n-1:=by linarith[q1z P hn]
 by_cases q:∃ (m:ℕ) (l:ℤ),(P.deg:ℝ)^m*y=k/((P.deg:ℝ)^n-1)+l
 · refine Or.inl ⟨q,?_⟩;obtain⟨m,l,r⟩:=q;obtain⟨c,I,_⟩:=M.hmake_idx ⟨0,by omega⟩ l
   have u:M.bEta c=(P.deg:ℝ)^m*y:=by
    rw[←T c _ ⟨q1a,(M.hb_lt c).le⟩,I,iterate_zero,id_eq,q1a3,r,q1fx P hn M.hGu]
   let p:=liftOrderIso P;have f:∀ s t,P.lift^[s] ((⇑p.symm)^[s] t)=t:=fun s=>RightInverse.iterate
     p.apply_symm_apply s
   set a:=(⇑p.symm)^[m] (M.bL c);set b:=(⇑p.symm)^[m] (M.bR c)
   have B:∀ {w},P.lift^[m] w∈Icc (M.bL c) (M.bR c)→semiconjugacyLift P w=y:=fun g=>
    mul_left_cancel₀ (q1R m G.ne') (by rw[←q1k,T c _ g,u])
   have i:=q1M P m
   refine⟨a,b,(p.symm.strictMono.iterate m) (M.hb_lt c),?_,
    (q1aE M m a).1 (f m _▸ms_bL_repeller M c),
    (q1aE M m b).1 (f m _▸ms_bR_repeller M c),
    fun x d=>(q1V M x).2 ⟨m,c,f m (M.bL c)▸i d.1,f m (M.bR c)▸i d.2⟩⟩
   ext x;exact⟨fun(d:semiconjugacyLift P x=y)=>⟨q1h fun g=>((q1eb M c _).1 (f m (M.bL c)▸i g)).ne
      (by rw[q1k,d,u]),
     q1h fun g=>((q1eb M c _).2 (f m (M.bR c)▸i g)).ne' (by rw[q1k,d,u])⟩,
    fun d=>B ⟨f m (M.bL c)▸i.monotone d.1,f m (M.bR c)▸i.monotone d.2⟩⟩
 · have ne:∀ {z},semiconjugacyLift P z=y→∀ m a,P.lift^[m] z∉Icc (M.bL a) (M.bR a):=
    fun {z} o m a g=>by
     have e:(P.deg:ℝ)^m*y=M.bEta a:=by rw[←o,←q1k,T a _ g]
     set j:=(M.bIdx a).1;have C:j<n:=(M.bIdx a).2;refine q ⟨n-j+m,k+P.deg^(n-j)*M.bShift a,?_⟩
     have v:(P.deg:ℝ)^(n-j)*(P.deg:ℝ)^j=(P.deg:ℝ)^n:=by rw[←pow_add,q1aD C.le]
     rw[pow_add,mul_assoc,e,M.hEta_eq a];push_cast;have:=H.ne';field_simp;linear_combination (k:ℝ)*v
   obtain⟨K,D⟩:=exists_nat_gt |y-semiconjugacyLift P 0|;have ha:=abs_lt.1 D
   have F:=q1a3 P 0 (-K);have E:=q1a3 P 0 K;simp only[zero_add,cast_neg,cast_natCast]at F E
   obtain⟨x,_,d⟩:=q1aK (q1a2 P).1 (y:=y)
    (by linarith[q19 (α:=ℝ) K] : -(K:ℝ)≤K) (by linarith) (by linarith)
   exact Or.inr ⟨q,x,d,q1u fun g=>let⟨m,a,hm⟩:=(q1V M x).1 g
    ne d m a ⟨hm.1.le,hm.2.le⟩,fun z o=>(le_total z x).elim
     (fun h=>((ms_semiconj_eq_iff M h).1 (o.trans d.symm)).resolve_right fun⟨m,a,g,_⟩=>ne o m a g)
     fun h=>(((ms_semiconj_eq_iff M h).1 (d.trans o.symm)).resolve_right fun⟨m,a,g,_⟩=>ne d m a
       g).symm⟩
/-- Finite affine Markov structure, universal primitivity, uniform exponential expansion (without
requiring pointwise branch slopes to exceed `1`), Lebesgue measure zero, open dense full basin,
nonempty compact perfect totally disconnected uncountable Cantor repeller with topological
exactness and dense periodic points, absence of wandering intervals and neutral cycles, and exact
semiconjugacy fiber dichotomy for any hyperbolic `P : TwoSlopeMap`. -/
theorem markov_hyperbolicity_and_fiber_structure
    (P : TwoSlopeMap) (xf : ℝ) (n : ℕ) (k : ℤ)
    (hattr : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k : ℝ)) :
    let f := P.circleMap
    let p := (xf : AddCircle (1 : ℝ))
    let B := fullBasin f p n
    let K := chaoticRepeller f p n
    IsOpen B ∧ Dense B ∧
      MeasureTheory.volume (liftedRepeller f p n) = 0 ∧
      K.Nonempty ∧ IsCompact K ∧ Set.MapsTo f K K ∧
      Preperfect K ∧ IsTotallyDisconnected K ∧ ¬ Set.Countable K ∧
      (∀ U : Set (AddCircle (1 : ℝ)), IsOpen U → (U ∩ K).Nonempty →
        (∃ q ∈ U ∩ K, ∃ m : ℕ, 1 ≤ m ∧ f^[m] q = q) ∧
        ∃ m : ℕ, K ⊆ f^[m] '' (U ∩ K)) ∧
      (∀ a b : ℝ, a < b →
        (∀ i j : ℕ, i ≠ j →
          Disjoint (f^[i] '' ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo a b))
            (f^[j] '' ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo a b))) →
        (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo a b ⊆ B) ∧
      (∀ (m : ℕ) (z : ℝ) (l : ℤ), 1 ≤ m → P.lift^[m] z = z + (l : ℝ) →
        ¬ (∃ δ : ℝ, 0 < δ ∧
          ((∀ y ∈ Set.Icc (z - δ) z, P.lift^[m] y = y + (l : ℝ)) ∨
           (∀ y ∈ Set.Icc z (z + δ), P.lift^[m] y = y + (l : ℝ))))) ∧
      (∃ (A : Matrix (Fin n) (Fin n) ℕ) (slopes : Fin n → ℝ) (gap : Fin n → ℝ)
          (N₀ : ℕ) (lam C₀ : ℝ),
        1 ≤ N₀ ∧ 1 < lam ∧ 0 < C₀ ∧
        (∀ r : Fin n, slopes r = P.slopeLeft ∨ slopes r = P.slopeRight) ∧
        (∀ r : Fin n, 0 < gap r ∧
          (∑ s : Fin n, (A r s : ℝ) * gap s) = (P.deg : ℝ) * gap r) ∧
        (∀ m : ℕ, N₀ ≤ m → ∀ r s : Fin n, 1 ≤ (A ^ m) r s) ∧
        (∀ (m : ℕ) (w : Fin (m + 1) → Fin n),
          (∀ i : Fin m, 0 < A (w i.castSucc) (w i.succ)) →
          C₀ * lam ^ m ≤ ∏ i : Fin m, slopes (w i.castSucc)) ∧
        ∀ x ∈ liftedRepeller f p n, ∀ m : ℕ,
          ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℝ, C₀ * lam ^ m ≤ s ∧
            ∀ y ∈ Set.Ioo (x - δ) (x + δ),
              P.lift^[m] y = P.lift^[m] x + s * (y - x)) ∧
      ∀ y : ℝ,
        ((∃ (m : ℕ) (l : ℤ),
            (P.deg : ℝ) ^ m * y = (k : ℝ) / ((P.deg : ℝ) ^ n - 1) + (l : ℝ)) →
          ∃ a b : ℝ, a < b ∧ {x : ℝ | semiconjugacyLift P x = y} = Set.Icc a b ∧
            a ∈ liftedRepeller f p n ∧ b ∈ liftedRepeller f p n ∧
            ∀ x ∈ Set.Ioo a b, (x : AddCircle (1 : ℝ)) ∈ B) ∧
        ((¬ ∃ (m : ℕ) (l : ℤ),
            (P.deg : ℝ) ^ m * y = (k : ℝ) / ((P.deg : ℝ) ^ n - 1) + (l : ℝ)) →
          ∃! x : ℝ, semiconjugacyLift P x = y) := by
 intro f p B K;let T:=AddCircle (1:ℝ)
 obtain⟨M⟩:=exists_markovSystem P xf n k hattr htf;have hn:=M.hn;have bO:=ms_isOpen_fullBasin M
 have bD:Dense B:=dense_iff_inter_open.2 fun U W ⟨q,J⟩=>by
  obtain⟨x,rfl⟩:=q1B q;obtain⟨d,hd,_,hs⟩:=q1nh x W J;obtain⟨w,hw,hi⟩:=q1a4 M (by linarith:x-d<x+d)
  exact⟨w,hs w hw,q1u ((q1V M w).2 hi)⟩
 have kN:K.Nonempty:=⟨_,ms_bL_repeller M 0⟩;have kM:MapsTo f K K:=fun q J=>by
  obtain⟨x,rfl⟩:=q1B q;change P.circleMap x∈K;rw[q1aO];exact(q1aE M 1 x).2 J
 obtain⟨C,b5,hp⟩:=ms_primitive M;obtain⟨lm,C0,V,a2,a8,a0⟩:=ms_uniform_expansion hattr htf M
 have lp:=q10.trans V;have d0:Tendsto (fun N=>C0⁻¹ * (lm⁻¹)^N) atTop (nhds 0):=by
  simpa using(q1aR (by positivity) (inv_lt_one_of_one_lt₀ V)).const_mul C0⁻¹
 have le:∀ U,IsOpen U→(U∩K).Nonempty→ (∃ q∈U∩K,∃ m,1≤m∧f^[m] q=q∧∃ q'∈U∩K,q'≠q)∧
     ∃ m,K⊆f^[m] '' (U∩K):=fun U W ⟨q0,qU,qK⟩=>by
  obtain⟨x,rfl⟩:=q1B q0;obtain⟨d,hd,d4,hs⟩:=q1nh x W qU
  obtain⟨N,hN⟩:=((d0.eventually (gt_mem_nhds hd)).and (eventually_ge_atTop 1)).exists
  obtain⟨H,a6,a7,_,_⟩:=q1rp M qK N;obtain⟨a1,b1,b4,O,b3,a4,a3,b9,b8⟩:=ms_cyl_exists M H a6
  have a5:b1-a1<d:=(by
   have hb:=b9 b1 ⟨O.le,q1a⟩;rw[a4,a3]at hb
   have bl:=(q1I M).monotone (show H (last N)+1≤H (last N)+1*n by omega);rw[M.hbL_per,cast_one]at bl
   have Y:=q13 (a0 N H a6) (q1g.2 O).le
   have X:M.bL (H (last N)+1)-M.bR (H (last N))≤1:=by linarith[M.hb_lt (H (last N))]
   rw[inv_pow,←mul_inv,←one_div,le_div_iff₀' (mul_pos a2 (pow_pos lp N))]
   linarith:b1-a1≤C0⁻¹ * lm⁻¹ ^ N).trans_lt hN.1
  have xI:=(b8 x).1 a7
  have Is:Icc a1 b1⊆Ioo (x-d) (x+d):=fun y E=>⟨by linarith[xI.2,E.1],by linarith[xI.1,E.2]⟩
  set a:=H (last N);have np:(0:ℤ)<n:=by omega
  have sp:3*(n:ℤ)≤M.tau^[C] (a+1)-M.tau^[C] a:=by
   obtain⟨e1,e2⟩:=q1tp M C a;linarith[(hp C q1a).1 (modFin hn a)]
  set t0:=M.tau^[C] a;set q:=t0/n+1;have cM:=q1C P (N+C)
  have:=mul_ediv_add_emod t0 n;have:=emod_nonneg t0 np.ne';have:=emod_lt_of_pos t0 np
  have pb:∀ (F c:ℤ),c=0∨c=1→ P.lift^[N+C] a1≤M.bR F+((q+c-F/n:ℤ):ℝ)∧
       M.bL (F+1)+((q+c-F/n:ℤ):ℝ)≤P.lift^[N+C] b1:=fun F c hc=>by
   set r:=modFin hn F;set l:ℤ:=q+c-F/n;set b:ℤ:=r.1+(q+c)*n
   have:=q19 (α:=ℤ) r.1;have:(r.1:ℤ)<n:=by exact_mod_cast r.2
   have be:b=F+l*n:=by linarith[q1K hn F]
   rw[q1q N C,q1b,q1b,a4,a3,ms_F_iter_bR,q1aF,
    ←M.hbR_per,←M.hbL_per,←be,show (F+1)+l*n=b+1 by linarith]
   exact⟨(ms_bR_strict M).monotone (by rcases hc with rfl|rfl <;> nlinarith),
    (q1I M).monotone (by rcases hc with rfl|rfl <;> nlinarith)⟩
  have mp:∀ c:ℤ,c=0∨c=1→∃ z∈Icc a1 b1,(z:T)∈U∩K∧ P.lift^[N+C] z=z+((q+c-H 0/n:ℤ):ℝ)∧
      f^[N+C] (z:T)=z:=fun c hc=>by
   obtain⟨fA,fB⟩:=pb (H 0) c hc;set l:ℤ:=q+c-H 0/n
   obtain⟨z,hz,ez⟩:=q1aK (f:=fun t=>P.lift^[N+C] t-t) (cM.sub q1x)
    (y:=l) O.le (by linarith) (by linarith)
   have pz:f^[N+C] (z:T)=z:=by rw[q1i,show P.lift^[N+C] z=z+l by linarith,q1N]
   refine⟨z,hz,⟨hs z (Is hz),fun⟨j,hj,tj⟩=>?_⟩,by linarith,pz⟩
   obtain⟨c',hc'⟩:=(ms_imm_iff M z).1 (q1ps hn (by omega) tj (q1A.congr fun s=>q1l s _▸(q1aM pz
     s).symm)▸
    q1mi M hj)
   exact q1aN M ⟨b4.trans hz.1,hz.2.trans b3⟩ hc'
  obtain⟨z1,R,u1,f1,p1⟩:=mp 0 (Or.inl rfl);obtain⟨z2,Q,u2,f2,_⟩:=mp 1 (Or.inr rfl)
  refine⟨⟨z1,u1,N+C,by omega,p1,z2,u2,q1ne (fun e=>by subst e;push_cast at f1 f2;linarith)
   (abs_lt.2 ⟨by linarith[R.1,R.2,Q.1,Q.2,a5,d4],by linarith[R.1,R.2,Q.1,Q.2,a5,d4]⟩)⟩,
   N+C,fun q' qK'=>?_⟩
  obtain⟨y,rfl⟩:=q1B q';obtain⟨F,E⟩:=(q1G M y).1 qK' 0;change y∈Icc _ _ at E
  obtain⟨fA,fB⟩:=pb F 0 (Or.inl rfl);set l:ℤ:=q+0-F/n
  obtain⟨w,wI,fw⟩:=q1aK cM (y:=y+l) O.le (by linarith[E.1]) (by linarith[E.2]);have Z:=q1N y l
  exact⟨w,⟨hs w (Is wI),(q1aE M (N+C) w).1 (fw.symm▸
   show y+(l:ℝ)∈liftedRepeller f p n by change ((y+l:ℝ):T)∈K;rwa[Z])⟩,
   by change P.circleMap^[N+C] w=y;rw[q1i,fw,Z]⟩
 have pf:Preperfect K:=fun q J=>accPt_iff_nhds.2 fun U W=>by
  obtain⟨⟨q1,Y,_,_,_,q2,X,ne⟩,_⟩:=le (interior U) isOpen_interior
   ⟨q,mem_interior_iff_mem_nhds.2 W,J⟩
  by_cases e:q1=q
  · exact⟨q2,⟨interior_subset X.1,X.2⟩,e▸ne⟩
  · exact⟨q1,⟨interior_subset Y.1,Y.2⟩,e⟩
 have td:IsTotallyDisconnected K:=fun S sK sc q1 Y q2 X=>by
  by_contra ne;obtain⟨D,_,i0⟩:=q1a4 M (q10 (α:=ℝ));have n0:(D:T)∉S:=fun h=>(q1V M D).2 i0 (sK h)
  have xl:∀ q:T,q≠D→∃ t∈Ioo D (D+1),(t:T)=q:=
   fun q qn=>by
    obtain⟨x,rfl⟩:=q1B q
    have Z:=(q1d (D+fract (x-D)) x).2 ⟨-floor (x-D),by unfold fract;push_cast;ring1⟩
    have fp:=q1v (fract_nonneg (x-D)) fun h=>qn (by rw[←Z,←h,add_zero])
    exact⟨_,⟨by linarith,by linarith[fract_lt_one (x-D)]⟩,Z⟩
  have ax:∀ {u v:ℝ},u∈Ioo D (D+1)→v∈Ioo D (D+1)→
      (u:T)∈S→(v:T)∈S→u<v→False:=fun iu iv hu hv h=>by
   obtain⟨w,hw,hi⟩:=q1a4 M h
   obtain⟨_,_,⟨t,G,rfl⟩,t',ht',Z⟩:=sc _ _ (q1aI _ isOpen_Ioo)
    (q1aI _ isOpen_Ioo) (fun q qs=>let⟨t,G,e⟩:=xl q fun k=>n0 (k▸qs)
     e▸(lt_trichotomy t w).elim (fun l=>Or.inl ⟨t,⟨G.1,l⟩,rfl⟩) fun o=>o.elim
      (fun r=>((q1V M t).2 (r▸hi) (sK (e▸qs))).elim) fun l=>Or.inr ⟨t,⟨l,G.2⟩,rfl⟩)
    ⟨_,hu,_,⟨iu.1,hw.1⟩,rfl⟩ ⟨_,hv,_,⟨hw.2,iv.2⟩,rfl⟩
   exact q1ne (by linarith[G.2,ht'.1]) (abs_lt.2 ⟨by linarith[G.1,G.2,ht'.1,ht'.2],by linarith[G.1,
     G.2,ht'.1,ht'.2]⟩) Z
  obtain⟨t1,R,rfl⟩:=xl q1 fun h=>n0 (h▸Y);obtain⟨t2,Q,rfl⟩:=xl q2 fun h=>n0 (h▸X)
  exact(lt_or_gt_of_ne fun e:t1=t2=>ne (e▸rfl)).elim (ax R Q Y X) (ax Q R X Y)
 have uc:¬Countable K:=fun ct=>by
  have cm:MapsTo (fun x:ℝ=>(x:T)) (Ico 0 1) (semiconjugacyCircle P '' K):=fun x _=>by
   have sc:=(q1a2 P).2.2.2.2.2.1
   rcases ms_fiber_dichotomy M x with ⟨_,a,_,ab,fb,aK,_⟩|⟨_,a,I,aK,_⟩
   · exact⟨a,aK,(sc a).trans (q1j _ (show a∈{z|semiconjugacyLift P z=x} from fb.symm▸⟨q1a,ab.le⟩))⟩
   · exact⟨a,aK,(sc a).trans (q1j _ I)⟩
  simpa[Real.volume_Ico] using(cm.countable_of_injOn (fun x I y E h=>by
   rw[←circleRep_of_mem_Ico I,h,circleRep_of_mem_Ico E]) (Countable.image ct
     _)).measure_zero (μ:=volume)
 obtain⟨gp,b7,b6⟩:=ms_gap_eigenvec M
 refine⟨bO,bD,ms_volume_zero M,kN,bO.isClosed_compl.isCompact,kM,pf,td,uc,
  fun U W ne=>let⟨⟨q,J,m,L,pq,_⟩,ex⟩:=le U W ne;⟨⟨q,J,m,L,pq⟩,ex⟩,
  fun a b _ dj q J=>q1u fun nb=>by
   obtain⟨_,m,L⟩:=le _ (q1aI _ isOpen_Ioo) ⟨q,J,nb⟩
   obtain⟨q0,qK⟩:=kN;obtain⟨z,hz,fz⟩:=image_mono inter_subset_left (L qK)
   exact q1aA.1 (dj m (m+1) (by omega)) (image_mono inter_subset_left (L (kM qK)))
    ⟨z,hz,by rw[q1c,fz]⟩,
  fun m z l L _ ⟨d,hd,h⟩=>h.elim (q1nn hattr htf L hd)
   fun hr=>q1nn hattr htf L hd (z:=z+d) fun y E=>hr y ⟨by linarith[E.1],E.2⟩,
  ⟨M.A,M.slopes,gp,C,lm,C0,b5,V,a2,M.hslopes_mem,fun r=>⟨b7 r,b6 r⟩,
   fun m L r s=>one_le_two.trans ((hp m L).2 r s),a8,fun x I m=>by
    obtain⟨g,ad,_,rs,ls⟩:=q1rp M I m;obtain⟨dl,b2,fl⟩:=q1J P m x
    obtain⟨dr,a9,fr⟩:=q1W P m x;refine⟨min dl dr,lt_min b2 a9,msPathSlope M g,a0 m g ad,fun y E=>?_⟩
    rcases le_or_gt y x with h|h
    · rw[fl y ⟨by linarith[E.1,q1E dl dr],h⟩,ls]
    · rw[fr y ⟨h.le,by linarith[E.2,q1D dl dr]⟩,rs]⟩,
  fun y=>(ms_fiber_dichotomy M y).elim
   (fun⟨G,a,b,ab,fb,aK,bK,md⟩=>⟨fun _=>⟨a,b,ab,fb,aK,bK,fun x I=>q1u (md x I)⟩,fun nt=>(nt G).elim⟩)
   fun⟨nt,x,I,_,u⟩=>⟨fun G=>(nt G).elim,fun _=>⟨x,I,u⟩⟩⟩
end

private alias q2a := IsAttractingPeriodicPoint
private alias q2b := IsPrimitiveType
private alias q2c := OrientPresTypeEquiv
private alias q2f := coe_eq_coe_iff
private alias q2g := Function.iterate_add_apply
private alias q2h := Function.iterate_succ_apply'
private alias q2i := semiconjugacyLift_spec
private alias q2k := semiconjugacyLift_add_int
private alias q2l := iterate_circleMap_coe
private alias q2n := attracting_cycle_break_trap_and_three_piece
private alias q2o := semiconjugacyLift_iterate
private alias q2p := isCircleLift_circleMap
private alias q2r := eq_or_lt_of_le
private alias q2s := Nat.mod_eq_of_lt
private alias q2t := Nat.sub_add_cancel
private alias q2u := circleRep_of_mem_Ico
private alias q2v := mul_lt_mul_of_pos_left
private alias q2w := mul_le_mul_of_nonneg_left
private alias q2x := coe_circleRep
private alias q2y := Int.cast_zero
private alias q20 := pow_le_pow_right₀
private alias q22 := strictMono_lift
private alias q23 := _root_.sub_one_dvd_pow_sub_one
private alias q25 := Finset.sum_range_succ
private alias q27 := QuotientAddGroup.mk_surjective
private alias q28 := div_lt_div_iff_of_pos_right
private alias q29 := mul_div_cancel_left₀
private alias q2_ := mul_div_cancel₀
private alias q2B := Int.fract_nonneg
private alias q2C := Int.fract_lt_one
private alias q2D := Int.fract_add_floor
private alias q2E := lt_of_not_ge
private alias q2F := le_of_not_ge
private alias q2G := sub_sub_cancel
private alias q2I := sub_add_cancel
private alias q2J := lt_or_eq_of_le
private alias q2K := lt_or_gt_of_ne
private alias q2L := add_sub_cancel_left
private alias q2N := add_sub_cancel_right
private alias q2P := dvd_mul_right
private alias q2S := continuousWithinAt_of_notMem_closure
private alias q2T := lift_add_int
private alias q2U := continuousAt_const
private alias q2V := continuousOn_const
private alias q2W := Nat.pos_of_ne_zero
private alias q2Y := Nat.mod_add_div
private alias q2aa := Real.dist_eq
private alias q2ab := dist_zero_right
private alias q2ac := zero_le_one
private alias q2ad := zero_lt_one
private alias q2ae := sub_nonneg
private alias q2ah := Function.iterate_succ_apply
section
open Set Finset Filter Function Real
private structure ThreePieceBranch where
  u : ℝ
  zL : ℝ
  x₀ : ℝ
  zR : ℝ
  v : ℝ
  μ : ℝ
  ν : ℝ
  G : ℝ → ℝ
  huzL : u < zL
  hzLx : zL < x₀
  hxzR : x₀ < zR
  hzRv : zR < v
  hμ0 : 0 < μ
  hμ1 : μ < 1
  hν1 : 1 < ν
  haffL : ∀ y ∈ Set.Icc u zL, G y = u + ν * (y - u)
  haffM : ∀ y ∈ Set.Icc zL zR, G y = x₀ + μ * (y - x₀)
  haffR : ∀ y ∈ Set.Icc zR v, G y = v + ν * (y - v)
open scoped Classical in
private theorem q2at {v d t : ℝ} (hv : 1 < v) (ht : 0 < t) (hd : t ≤ d) :
  ∃ m : ℕ, 1 ≤ m ∧ d < v ^ m * t ∧ v ^ m * t ≤ v * d := by
 have ex:∃ m:ℕ,d<v^m*t:=
  (((tendsto_pow_atTop_atTop_of_one_lt hv).atTop_mul_const ht).eventually_gt_atTop d).exists
 have g:=Nat.find_spec ex
 have h1:1≤Nat.find ex:=Nat.one_le_iff_ne_zero.2 fun h=>by simp[h]at g;linarith
 refine⟨_,h1,g,?_⟩;rw[←q2t h1,pow_succ',mul_assoc]
 exact q2w (le_of_not_gt (Nat.find_min ex (Nat.sub_lt h1 q2ad)))
  (by linarith)
private theorem q2aP {v d t : ℝ} (hv : 1 < v) (hd : 0 < d) {a b : ℕ}
  (ha : d < v ^ a * t ∧ v ^ a * t ≤ v * d) (hb : d < v ^ b * t ∧ v ^ b * t ≤ v * d) : a = b := by
 have st:∀ {i j:ℕ},i<j→d<v^i*t→v^j*t≤v*d→False:=fun h hi hj=>by
  have vp:0<v:=by linarith
  have m:=mul_le_mul_of_nonneg_right (q20 hv.le h)
   (pos_of_mul_pos_right (hd.trans hi) (pow_nonneg vp.le _)).le
  rw[pow_succ',mul_assoc]at m;nlinarith[q2v hi vp]
 exact(lt_trichotomy a b).elim (fun h=>(st h ha.1 hb.2).elim)
  fun h=>h.elim id fun h=>(st h hb.1 ha.2).elim
private noncomputable def q2M (d c D C a s : ℝ) : ℝ := C - (C - D) * ((c - s) / (c - d)) ^ a
open scoped Classical in
private noncomputable def q2H (d c D C a v V : ℝ) (hv : 1 < v) (s : ℝ) : ℝ :=
  if h1:s≤0 then 0 else if h2:s≤d then
    let m:=(q2at hv (q2E h1) h2).choose;q2M d c D C a (v^m*s)/V^m
  else if s<c then q2M d c D C a s else C
private theorem q2aA {d c u v D C U V : ℝ} (hd : 0 < d) (hc : d < c) (u0 : 0 < u) (u1 : u < 1)
  (hv : 1 < v) (b1 : c - v * d = u * (c - d)) (hD : 0 < D) (hC : D < C) (U0 : 0 < U)
  (U1 : U < 1) (hV : 1 < V) (b2 : C - V * D = U * (C - D)) :
  let h := q2H d c D C (log U / log u) v V hv; let h' := q2H D C d c (log u / log U) V v hV
  let g := fun s => if s ≤ d then v * s else c - u * (c - s)
  let G := fun s => if s ≤ D then V * s else C - U * (C - s)
  h 0 = 0 ∧ h c = C ∧ StrictMonoOn h (Icc 0 c) ∧ (∀ s ∈ Icc 0 c, h' (h s) = s) ∧
  (∀ s ∈ Icc 0 c, g s ≤ c ∧ (s < c → g s < c) ∧ h (g s) = G (h s)) ∧
  (u = U → v = V → ∀ s ∈ Icc 0 c, h s = C / c * s) := by
 intro h h' g G;set a:=log U/log u;set M:=q2M d c D C a;set M':=q2M D C d c (log u/log U)
 have l1:=(log_neg u0 u1).ne;have l2:=(log_neg U0 U1).ne
 have ha:0<a:=div_pos_of_neg_of_neg (log_neg U0 U1) (log_neg u0 u1)
 have rp:u^a=U:=by rw[rpow_def_of_pos u0,q2_ _ l1,exp_log U0]
 have s1:0<c-d:=sub_pos.2 hc;have s2:0<C-D:=sub_pos.2 hC;have v0:0<v:=by linarith
 have V0:0<V:=by linarith
 have c0:=hd.trans hc;have vc:v*d<c:=by nlinarith
 have Md:M d=D:=by simp[M,q2M,div_self s1.ne']
 have Mc:M c=C:=by simp[M,q2M,zero_rpow ha.ne']
 have Mv:M (v*d)=V*D:=by simp only[M,q2M,b1,mul_div_cancel_right₀ _ s1.ne',rp];linarith
 have Ms:StrictMonoOn M (Iic c):=fun x _ y hy xy=>by
  have r:=rpow_lt_rpow (div_nonneg (q2ae.2 hy) s1.le) ((q28 s1).2 (sub_lt_sub_left xy c)) ha
  dsimp[M,q2M];linarith[q2v r s2]
 have Mi:∀ s≤c,M' (M s)=s:=fun s hs=>by
  dsimp[M,M',q2M];rw[q2G,q29 _ s2.ne',
   ←rpow_mul (div_nonneg (q2ae.2 hs) s1.le),show a*(log u/log U)=1 by
    dsimp[a];rw[div_mul_div_cancel₀ l1,div_self l2],rpow_one,q2_ _ s1.ne',q2G]
 have hL:∀ {s} (p:0<s) (q:s≤d) m,d<v^m*s∧v^m*s≤v*d→
     h s=M (v^m*s)/V^m:=fun p q m hm=>by
  dsimp[h,q2H];rw[dif_neg p.not_ge,dif_pos q,q2aP hv hd (q2at hv p q).choose_spec.2 hm]
 have h0:h 0=0:=by simp[h,q2H]
 have H:h c=C:=by simp[h,q2H,not_le.2 c0,not_le.2 hc]
 have hM:∀ {s},s∈Icc d c→h s=M s:=fun {s} hs=>by
  rcases q2r hs.1 with rfl|p
  · rw[hL hd le_rfl 1 ⟨by rw[pow_one];nlinarith,by rw[pow_one]⟩,pow_one,Mv,pow_one,q29 _ V0.ne',Md]
  · rcases q2r hs.2 with rfl|q
    · rw[H,Mc]
    · dsimp[h,q2H];rw[dif_neg (hd.trans p).not_ge,dif_neg p.not_ge,if_pos q]
 have hR:∀ {s} (p:0<s) (q:s≤d) {m},1≤m→d<v^m*s→v^m*s≤v*d→
     v^m*s≤c∧D<M (v^m*s)∧M (v^m*s)≤V*D∧0<h s∧h s≤D:=
  fun {s} p q {m} hm o i=>by
   have w:=i.trans vc.le;have o':D<M _:=Md▸Ms hc.le w o;have i':M _≤V*D:=Mv▸Ms.monotoneOn w vc.le i
   have hp:V≤V^m:=by simpa using q20 hV.le hm
   refine⟨w,o',i',?_,?_⟩<;>rw[hL p q m ⟨o,i⟩]
   · exact div_pos (hD.trans o') (pow_pos V0 m)
   · rw[div_le_iff₀ (pow_pos V0 m)];nlinarith
 have S:StrictMonoOn h (Icc 0 d):=fun x hx y hy xy=>by
  have y0:=hx.1.trans_lt xy;obtain⟨n,hn,y1,y2⟩:=q2at hv y0 hy.2;have ry:=hR y0 hy.2 hn y1 y2
  rcases q2r hx.1 with rfl|x0
  · exact h0.symm▸ry.2.2.2.1
  obtain⟨m,hm,x1,x2⟩:=q2at hv x0 hx.2;have rx:=hR x0 hx.2 hm x1 x2
  rw[hL x0 hx.2 m ⟨x1,x2⟩,hL y0 hy.2 n ⟨y1,y2⟩]
  rcases q2r (not_lt.1 fun lt:m<n=>by
   have z:=mul_le_mul_of_nonneg_right (q20 hv.le lt) x0.le;rw[pow_succ',mul_assoc]at z
   nlinarith[q2v xy (pow_pos v0 n),q2v x1 v0]) with rfl|lt
  · exact(q28 (pow_pos V0 n)).2 (Ms rx.1 ry.1 (q2v xy (pow_pos v0 n)))
  · refine lt_of_le_of_lt ((div_le_div_iff₀ (pow_pos V0 m) (pow_pos V0 n)).2 ?_)
     ((q28 (pow_pos V0 n)).2 ry.2.1)
    have z:=q2w (q20 hV.le lt) hD.le;rw[pow_succ']at z;nlinarith[pow_pos V0 n,rx.2.2.1]
 refine⟨h0,H,fun x hx y hy xy=>?_,fun s hs=>?_,fun s hs=>?_,fun eu ev s hs=>?_⟩
 · by_cases xd:x≤d
   · by_cases yd:y≤d
     · exact S ⟨hx.1,xd⟩ ⟨hy.1,yd⟩ xy
     · exact(S.monotoneOn ⟨hx.1,xd⟩ ⟨hd.le,le_rfl⟩ xd).trans_lt
        (by rw[hM ⟨le_rfl,hc.le⟩,hM ⟨(q2E yd).le,hy.2⟩];exact Ms hc.le hy.2 (q2E yd))
   · rw[hM ⟨(q2E xd).le,hx.2⟩,hM ⟨((q2E xd).trans xy).le,hy.2⟩];exact Ms hx.2 hy.2 xy
 · rcases q2r hs.1 with rfl|s0
   · simp[h0,h',q2H]
   by_cases t:s≤d
   · obtain⟨m,hm,o,i⟩:=q2at hv s0 t;obtain⟨w,r1,r2,r3,r4⟩:=hR s0 t hm o i
     have e:V^m*h s=M (v^m*s):=by
      rw[hL s0 t m ⟨o,i⟩,q2_ _ (pow_ne_zero m V0.ne')]
     dsimp[h',q2H];rw[dif_neg r3.not_ge,dif_pos r4,
      q2aP hV hD (q2at hV r3 r4).choose_spec.2 ⟨by rwa[e],by rwa[e]⟩,e]
     exact(congrArg (·/v^m) (Mi _ w)).trans (q29 _ (pow_ne_zero m v0.ne'))
   · rcases q2r hs.2 with rfl|lt
     · simp[H,h',q2H,not_le.2 (hD.trans hC),not_le.2 hC]
     · have z:D<M s:=Md▸Ms hc.le hs.2 (q2E t);rw[hM ⟨(q2E t).le,hs.2⟩];dsimp[h',q2H]
       rw[dif_neg (hD.trans z).not_ge,dif_neg z.not_ge,
        if_pos (show M s<C from Mc▸Ms hs.2 (le_refl c) lt)];exact Mi s hs.2
 · have gc:g s≤c∧(s<c→g s<c):=by
    dsimp[g];split_ifs with t
    · have:=q2w t v0.le;exact⟨by linarith,fun _=>by linarith⟩
    · exact⟨by linarith[mul_nonneg u0.le (q2ae.2 hs.2)],fun h=>by linarith[mul_pos u0 (sub_pos.2
      h)]⟩
   refine⟨gc.1,gc.2,?_⟩
   rcases q2r hs.1 with rfl|s0
   · simp[g,G,h0,hd.le,hD.le]
   by_cases t:s≤d
   · obtain⟨m,hm,o,i⟩:=q2at hv s0 t;obtain⟨w,_,_,_,r4⟩:=hR s0 t hm o i
     dsimp[g,G];rw[if_pos t,if_pos r4,hL s0 t m ⟨o,i⟩];rcases q2r hm with rfl|z
     · simp only[pow_one]at o w ⊢;rw[hM ⟨o.le,w⟩,q2_ _ V0.ne']
     · obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le' z
       have e:v^(k+1)*(v*s)=v^(k+1+1)*s:=by rw[pow_succ];ring
       have p:v≤v^(k+1):=by simpa using q20 hv.le (Nat.succ_pos k)
       rw[hL (mul_pos v0 s0) (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right p
        (by positivity)).trans (e.symm▸i)) v0) (k+1) ⟨by rwa[e],by rwa[e]⟩,e,
        pow_succ' V (k+1),div_mul_eq_div_div,div_right_comm,q2_ _ V0.ne']
   · have d':=q2E t
     have g1:d<c-u*(c-s):=by linarith[mul_lt_mul_of_pos_right u1 s1,q2v (sub_lt_sub_left d' c) u0]
     have g2:c-u*(c-s)≤c:=by linarith[mul_nonneg u0.le (q2ae.2 hs.2)]
     have z:D<h s:=by rw[hM ⟨d'.le,hs.2⟩];exact Md▸Ms hc.le hs.2 d'
     dsimp only[g,G];rw[if_neg t,if_neg z.not_ge,hM ⟨g1.le,g2⟩,hM ⟨d'.le,hs.2⟩]
     change q2M d c D C a _=C-U*(C-q2M d c D C a s);unfold q2M
     have e:(c-(c-u*(c-s)))/(c-d)=u*((c-s)/(c-d)):=by ring
     rw[e,mul_rpow u0.le (div_nonneg (q2ae.2 hs.2) s1.le),rp];ring
 · subst eu ev
   have hr:(C-D)/(c-d)=C/c:=(div_eq_div_iff s1.ne' c0.ne').2
    (by apply mul_left_cancel₀ (show v-u≠0 by linarith);nlinarith)
   have Ml:∀ w,M w=C/c*w:=fun w=>by
    simp only[M,q2M,a,div_self l1,rpow_one,mul_div_left_comm (C-D),hr]
    have:=c0.ne';field_simp;ring
   rcases q2r hs.1 with rfl|s0
   · simp[h0]
   by_cases t:s≤d
   · obtain⟨m,_,o,i⟩:=q2at hv s0 t;rw[hL s0 t m ⟨o,i⟩,Ml]
     rw[mul_left_comm,q29 _ (pow_ne_zero m v0.ne')]
   · rw[hM ⟨(q2E t).le,hs.2⟩,Ml]
private noncomputable def tpbConj (B₁ B₂ : ThreePieceBranch) (y : ℝ) : ℝ :=
  if y≤B₁.x₀ then B₂.u+q2H (B₁.zL-B₁.u) (B₁.x₀-B₁.u) (B₂.zL-B₂.u) (B₂.x₀-B₂.u)
    (log B₂.μ/log B₁.μ) B₁.ν B₂.ν B₁.hν1 (y-B₁.u)
  else B₂.v-q2H (B₁.v-B₁.zR) (B₁.v-B₁.x₀) (B₂.v-B₂.zR) (B₂.v-B₂.x₀)
    (log B₂.μ/log B₁.μ) B₁.ν B₂.ν B₁.hν1 (B₁.v-y)
private theorem q2a_ (A : ThreePieceBranch) :
  A.x₀ - A.u - A.ν * (A.zL - A.u) = A.μ * (A.x₀ - A.u - (A.zL - A.u)) := by
 linarith[A.haffL A.zL ⟨A.huzL.le,le_rfl⟩,A.haffM A.zL ⟨le_rfl,(A.hzLx.trans A.hxzR).le⟩]
private theorem q2aB (A : ThreePieceBranch) :
  A.v - A.x₀ - A.ν * (A.v - A.zR) = A.μ * (A.v - A.x₀ - (A.v - A.zR)) := by
 linarith[A.haffR A.zR ⟨le_rfl,A.hzRv.le⟩,A.haffM A.zR ⟨(A.hzLx.trans A.hxzR).le,le_rfl⟩]
private theorem tpbConj_spec (B₁ B₂ : ThreePieceBranch) :
    tpbConj B₁ B₂ B₁.u = B₂.u ∧
      tpbConj B₁ B₂ B₁.x₀ = B₂.x₀ ∧
      tpbConj B₁ B₂ B₁.v = B₂.v ∧
      StrictMonoOn (tpbConj B₁ B₂) (Set.Icc B₁.u B₁.v) ∧
      (∀ y ∈ Set.Icc B₁.u B₁.v, tpbConj B₁ B₂ y ∈ Set.Icc B₂.u B₂.v) ∧
      (∀ y ∈ Set.Icc B₁.u B₁.v, tpbConj B₂ B₁ (tpbConj B₁ B₂ y) = y) ∧
      ∀ y ∈ Set.Icc B₁.u B₁.v, tpbConj B₁ B₂ (B₁.G y) = B₂.G (tpbConj B₁ B₂ y) := by
 let A:=B₁;let E:=B₂
 obtain⟨l0,lc,ls,li,lg,_⟩:=q2aA (sub_pos.2 A.huzL) (by linarith[A.hzLx]) A.hμ0 A.hμ1
  A.hν1 (q2a_ A) (sub_pos.2 E.huzL) (by linarith[E.hzLx]) E.hμ0 E.hμ1 E.hν1 (q2a_ E)
 obtain⟨r0,rc,rs,ri,rg,_⟩:=q2aA (sub_pos.2 A.hzRv) (by linarith[A.hxzR]) A.hμ0 A.hμ1
  A.hν1 (q2aB A) (sub_pos.2 E.hzRv) (by linarith[E.hxzR]) E.hμ0 E.hμ1 E.hν1 (q2aB E)
 have ux:=A.huzL.trans A.hzLx;have xv:=A.hxzR.trans A.hzRv;set f:=tpbConj A E
 have hu:f A.u=E.u:=by simp[f,tpbConj,ux.le,l0]
 have hx:f A.x₀=E.x₀:=by simp[f,tpbConj,lc]
 have hv:f A.v=E.v:=by simp[f,tpbConj,not_le.2 xv,r0]
 have mL:∀ {y},A.u≤y→y≤A.x₀→y-A.u∈Icc 0 (A.x₀-A.u):=fun a b=>⟨q2ae.2 a,sub_le_sub_right b _⟩
 have mR:∀ {y},A.x₀≤y→y≤A.v→A.v-y∈Icc 0 (A.v-A.x₀):=fun a b=>⟨q2ae.2 b,sub_le_sub_left a _⟩
 have sm:StrictMonoOn f (Icc A.u A.v):=fun a ha b hb ab=>by
  by_cases ax:a≤A.x₀
  · by_cases bx:b≤A.x₀
    · simp only[f,tpbConj,if_pos ax,if_pos bx,add_lt_add_iff_left]
      exact ls (mL ha.1 ax) (mL hb.1 bx) (by linarith)
    · have p:=ls.monotoneOn (mL ha.1 ax) (mL ux.le le_rfl) (by linarith)
      have q:=rs (mR (q2F bx) hb.2) (mR le_rfl xv.le) (by linarith)
      simp only[f,tpbConj,if_pos ax,if_neg bx];linarith
  · have ax':=q2E ax;simp only[f,tpbConj,if_neg ax,if_neg (ax'.trans ab).not_ge]
    linarith[rs (mR (ax'.trans ab).le hb.2) (mR ax'.le ha.2) (by linarith)]
 have hm:∀ y∈Icc A.u A.v,f y∈Icc E.u E.v:=fun y hy=>
  ⟨hu▸sm.monotoneOn ⟨le_rfl,(ux.trans xv).le⟩ hy hy.1,
   hv▸sm.monotoneOn hy ⟨(ux.trans xv).le,le_rfl⟩ hy.2⟩
 have gL:∀ (B:ThreePieceBranch) {y},B.u≤y→y≤B.x₀→B.G y=B.u+(if y-B.u≤B.zL-B.u then B.ν*(y-B.u)
      else B.x₀-B.u-B.μ*(B.x₀-B.u-(y-B.u))):=fun B {_} a b=>by
  split_ifs<;>[exact B.haffL _ ⟨a,by linarith⟩;(rw[B.haffM _ ⟨by linarith,b.trans B.hxzR.le⟩];ring)]
 have gR:∀ (B:ThreePieceBranch) {y},B.x₀≤y→y≤B.v→B.G y=B.v - (if B.v-y≤B.v-B.zR then B.ν*(B.v-y)
      else B.v-B.x₀-B.μ*(B.v-B.x₀-(B.v-y))):=fun B {_} a b=>by
  split_ifs
  · rw[B.haffR _ ⟨by linarith,b⟩];ring
  · rw[B.haffM _ ⟨B.hzLx.le.trans a,by linarith⟩];ring
 refine⟨hu,hx,hv,sm,hm,fun y hy=>?_,fun y hy=>?_⟩<;>by_cases yx:y≤A.x₀
 · rw[tpbConj,if_pos (show f y≤E.x₀ from hx▸sm.monotoneOn hy ⟨ux.le,xv.le⟩ yx)]
   dsimp only[f];rw[tpbConj,if_pos yx,q2L,li _ (mL hy.1 yx),add_sub_cancel]
 · rw[tpbConj,if_neg (show E.x₀<f y from hx▸sm ⟨ux.le,xv.le⟩ hy (q2E yx)).not_ge]
   dsimp only[f,A];rw[tpbConj,if_neg yx,q2G,ri _ (mR (q2F yx) hy.2),q2G]
 · obtain⟨gc,_,ge⟩:=lg _ (mL hy.1 yx);have gl:=gL A hy.1 yx
   rw[gL E (hm y hy).1 (hx▸sm.monotoneOn hy ⟨ux.le,xv.le⟩ yx)];dsimp only[f]
   rw[tpbConj,if_pos (show A.G y≤A.x₀ by linarith),gl,q2L,ge];simp only[tpbConj,if_pos yx,q2L]
 · have yx':=q2E yx;obtain⟨_,gc,ge⟩:=rg _ (mR yx'.le hy.2);have gr:=gR A yx'.le hy.2
   rw[gR E (hx▸sm ⟨ux.le,xv.le⟩ hy yx').le (hm y hy).2];dsimp only[f]
   rw[tpbConj,if_neg (show A.x₀<A.G y by linarith[gc (by linarith)]).not_ge,gr,
    q2G,ge];simp only[tpbConj,if_neg yx,q2G]
private theorem tpbConj_twoPiece_of_eq_slopes (B₁ B₂ : ThreePieceBranch)
    (hμ : B₁.μ = B₂.μ) (hν : B₁.ν = B₂.ν) :
    (∀ y ∈ Set.Icc B₁.u B₁.x₀,
      tpbConj B₁ B₂ y = B₂.u + ((B₂.x₀ - B₂.u) / (B₁.x₀ - B₁.u)) * (y - B₁.u)) ∧
    ∀ y ∈ Set.Icc B₁.x₀ B₁.v,
      tpbConj B₁ B₂ y = B₂.x₀ + ((B₂.v - B₂.x₀) / (B₁.v - B₁.x₀)) * (y - B₁.x₀) :=
  ⟨fun y hy=>by rw[tpbConj,if_pos hy.2,(q2aA (sub_pos.2 B₁.huzL) (by linarith[B₁.hzLx])
    B₁.hμ0 B₁.hμ1 B₁.hν1 (q2a_ B₁) (sub_pos.2 B₂.huzL) (by linarith[B₂.hzLx]) B₂.hμ0 B₂.hμ1
    B₂.hν1 (q2a_ B₂)).2.2.2.2.2 hμ hν _ ⟨q2ae.2 hy.1,sub_le_sub_right hy.2 _⟩],
   fun y hy=>(q2r hy.1).elim (fun e=>by simp[←e,(tpbConj_spec B₁ B₂).2.1])
    fun h=>by
     rw[tpbConj,if_neg h.not_ge,(q2aA (sub_pos.2 B₁.hzRv) (by linarith[B₁.hxzR]) B₁.hμ0 B₁.hμ1
      B₁.hν1 (q2aB B₁) (sub_pos.2 B₂.hzRv) (by linarith[B₂.hxzR]) B₂.hμ0 B₂.hμ1 B₂.hν1
      (q2aB B₂)).2.2.2.2.2 hμ hν _ ⟨q2ae.2 hy.2,sub_le_sub_left hy.1 _⟩]
     have ne:=(sub_pos.2 (B₁.hxzR.trans B₁.hzRv)).ne'
     rw[div_mul_eq_mul_div,div_mul_eq_mul_div,eq_comm,add_div' _ _ _ ne,sub_div' ne]
     congr 1;ring⟩
private def geomSum (d : ℤ) (M : ℕ) : ℤ := ∑ i ∈ Finset.range M, d ^ i
private theorem q2a0 (d : ℤ) (M : ℕ) : (d - 1) * geomSum d M = d ^ M - 1 := by
 induction M with
 | zero => simp[geomSum]
 | succ M ih => rw[geomSum,q25,←geomSum,mul_add,ih,pow_succ];ring
private theorem q2aC {d n : ℕ} {k : ℤ} (hp : q2b d n k) (M : ℕ)
  (hd : ((d : ℤ) ^ n - 1) ∣ k * ((d : ℤ) ^ M - 1)) : n ∣ M :=
  Nat.dvd_of_mod_eq_zero (by_contra fun h0=>by
   obtain⟨c,hc⟩:=q23 ((d:ℤ)^n) (M/n);refine hp.2 _ (q2W h0) (Nat.mod_lt M hp.1) ?_
   have e:(d:ℤ)^M=d^(M%n)*(d^n)^(M/n):=by rw[←pow_mul,←pow_add,q2Y]
   have h:k*((d:ℤ)^(M%n)-1)=k*((d:ℤ)^M-1)-((d:ℤ)^n-1)*(k*d^(M%n)*c):=by
    rw[e];linear_combination -k*(d:ℤ)^(M%n)*hc
   exact h▸dvd_sub hd (q2P _ _))
private theorem lift_inv_iter (P : TwoSlopeMap) (M : ℕ) (x : ℝ) :
    P.lift^[M] (((liftOrderIso P).symm : ℝ → ℝ)^[M] x) = x ∧
      ((liftOrderIso P).symm : ℝ → ℝ)^[M] (P.lift^[M] x) = x := by
 induction M generalizing x with
 | zero => exact⟨rfl,rfl⟩
 | succ M ih => exact⟨by rw[q2h,q2ah,(ih _).1];exact
    (liftOrderIso P).apply_symm_apply x,
   by rw[q2h,q2ah,(ih _).2];exact
    (liftOrderIso P).symm_apply_apply x⟩
private alias q2ai := lift_inv_iter
private theorem lift_iter_add_int (P : TwoSlopeMap) (M : ℕ) (x : ℝ) (l : ℤ) :
    P.lift^[M] (x + (l : ℝ)) = P.lift^[M] x + ((P.deg : ℝ) ^ M) * (l : ℝ) := by
 induction M with
 | zero => simp
 | succ M ih =>
   rw[q2h,ih,show P.lift^[M] x+(P.deg :ℝ)^M*l=
    P.lift^[M] x+(((P.deg :ℤ)^M*l:ℤ):ℝ) by push_cast;ring,
    q2T,q2h,pow_succ'];push_cast;ring
private alias q2aj := lift_iter_add_int
end
section
open Set Finset Filter Function
private theorem q2aY (P : TwoSlopeMap) {x : ℝ} {n : ℕ} {k : ℤ} (hn : 1 ≤ n)
  (h : P.lift^[n] x = x + k) : semiconjugacyLift P x = k / ((P.deg : ℝ) ^ n - 1) := by
 have s:=q2o P n x;rw[h,q2k]at s
 rw[eq_div_iff (show(P.deg :ℝ)^n-1≠0 by linarith[deg_pow_ge_two P hn])];linarith
open scoped Classical in
private theorem build_orientPres_lift (P Q : TwoSlopeMap) (hd : P.deg = Q.deg)
    (xf xg : ℝ) (n : ℕ) (k₁ k₂ m : ℤ)
    (hattrP : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n)
    (hattrQ : IsAttractingPeriodicPoint Q.circleMap (xg : AddCircle (1 : ℝ)) n)
    (htf : P.lift^[n] xf = xf + (k₁ : ℝ))
    (htg : Q.lift^[n] xg = xg + (k₂ : ℝ))
    (hrel : (k₂ - k₁) * ((P.deg : ℤ) - 1) = m * ((P.deg : ℤ) ^ n - 1))
    (B₁ B₂ : ThreePieceBranch)
    (hB₁G : B₁.G = returnLift P n k₁)
    (hB₁c : liftedImmediateComponent P xf n k₁ = Set.Ioo B₁.u B₁.v)
    (hB₁s : ∀ x ∈ Set.Icc B₁.u B₁.v, semiconjugacyLift P x = (k₁ : ℝ) / ((P.deg : ℝ) ^ n - 1))
    (hB₂G : B₂.G = returnLift Q n k₂)
    (hB₂c : liftedImmediateComponent Q xg n k₂ = Set.Ioo B₂.u B₂.v)
    (hB₂s : ∀ x ∈ Set.Icc B₂.u B₂.v, semiconjugacyLift Q x = (k₂ : ℝ) / ((Q.deg : ℝ) ^ n - 1)) :
    ∃ Φ : ℝ ≃o ℝ,
      (∀ x : ℝ, Φ (x + 1) = Φ x + 1) ∧
      (∀ x : ℝ, Q.lift (Φ x) = Φ (P.lift x) + (m : ℝ)) ∧
      (∀ x : ℝ, semiconjugacyLift Q (Φ x) =
        semiconjugacyLift P x + (m : ℝ) / ((P.deg : ℝ) - 1)) ∧
      ∀ (x : ℝ) (M : ℕ) (l : ℤ) (t : ℝ), t ∈ Set.Icc B₁.u B₁.v →
        P.lift^[M] x = t + (l : ℝ) →
        Q.lift^[M] (Φ x) =
          tpbConj B₁ B₂ t + ((l + m * geomSum (P.deg : ℤ) M : ℤ) : ℝ) := by
 let T:=tpbConj_spec B₁ B₂;let A:=B₁;let B:=B₂;let u1:=k₁;let u2:=k₂
 have hn:=hattrP.1.1;set d:=P.deg;obtain⟨MP⟩:=exists_markovSystem P xf n u1 hattrP htf
 obtain⟨MQ⟩:=exists_markovSystem Q xg n u2 hattrQ htg
 have hpr:=primitive_of_minimal_period P hattrP.1 htf
 have d2:(2:ℝ)≤d:=by exact_mod_cast P.two_le_deg
 have d1:(0:ℝ)<d-1:=by linarith
 have dn:(0:ℝ)<(d:ℝ)^n-1:=by linarith[deg_pow_ge_two P hn]
 set Y:ℝ:=u1/((d:ℝ)^n-1);set o:ℝ:=m/((d:ℝ)-1)
 have yQ:(u2:ℝ)/((d:ℝ)^n-1)=Y+o:=by
  have r:((u2:ℝ)-u1)*(d-1)=m*((d:ℝ)^n-1):=by exact_mod_cast hrel
  dsimp[Y,o];field_simp;linarith
 have sT:∀ (M:ℕ) (l:ℤ) (y:ℝ),(d:ℝ)^M*y=Y+l↔
     (Q.deg :ℝ)^M*(y+o)=u2/((Q.deg :ℝ)^n-1)+((l+m*geomSum d M:ℤ):ℝ):=
  fun M l y=>by
   have g:=congrArg (fun z:ℤ=>(m:ℝ)*z) (q2a0 d M);push_cast at g
   have gr:((m*geomSum d M:ℤ):ℝ)=((d:ℝ)^M-1)*o:=by
    dsimp[o];push_cast;rw[mul_div_assoc',eq_div_iff d1.ne'];linarith
   rw[←hd,Int.cast_add,gr,yQ];constructor<;>(intro h;linarith)
 have fb:∀ {R:TwoSlopeMap} {xr:ℝ} {kr:ℤ} (MR:MarkovSystem R xr n kr)
     (W:ThreePieceBranch),liftedImmediateComponent R xr n kr=Ioo W.u W.v→
     (∀ z∈Icc W.u W.v,semiconjugacyLift R z=kr/((R.deg :ℝ)^n-1))→
     ∀ {x:ℝ} {M:ℕ} {l:ℤ},(R.deg :ℝ)^M*semiconjugacyLift R x=
       kr/((R.deg :ℝ)^n-1)+l→R.lift^[M] x-l∈Icc W.u W.v:=by
  intro R xr kr MR W Bc Bs x M l ml;have uv:=(W.huzL.trans W.hzLx).trans (W.hxzR.trans W.hzRv)
  have ec:=MR.hcomp.symm.trans Bc;have mv:=MR.hu₀_lt.trans MR.hv₀_gt
  obtain⟨a0,aL,aR⟩:=MR.hmake_idx ⟨0,hn⟩ 0
  simp only[iterate_zero,id_eq,q2y,add_zero,
   show MR.u₀=W.u by simpa[csInf_Ioo mv,csInf_Ioo uv]using congrArg sInf ec,
   show MR.v₀=W.v by simpa[csSup_Ioo mv,csSup_Ioo uv]using congrArg sSup ec]at aL aR
  set w:=R.lift^[M] x-l
  have Hw:semiconjugacyLift R w=kr/((R.deg :ℝ)^n-1):=by
   rw[show w=R.lift^[M] x+((-l:ℤ):ℝ) by simp[w,sub_eq_add_neg],q2k,q2o,ml];push_cast;ring
  have eb:∀ {a b z},z=MR.bL a→z=MR.bR b→False:=fun {a b _} e1 e2=>by
   have h:=(MR.hEta_on a _ ⟨le_rfl,(MR.hb_lt a).le⟩).symm.trans
    ((congrArg (semiconjugacyLift R) (e1.symm.trans e2)).trans (MR.hEta_on b _ ⟨(MR.hb_lt b).le,
      le_rfl⟩))
   cases MR.hEta_strict.injective h;linarith[MR.hb_lt a]
  refine⟨not_lt.1 fun lt=>?_,not_lt.1 fun gt=>?_⟩
  · rcases(ms_semiconj_eq_iff MR lt.le).1 (Hw.trans (Bs _ ⟨le_rfl,uv.le⟩).symm) with
      e|⟨j,b,g1,g2⟩
    · exact lt.ne e
    · rcases q2J g2.2 with h|e
      · exact(ms_liftedBasin_iff MR W.u).2
         ⟨j,b,g1.1.trans_lt (((q22 R).iterate j) lt),h⟩ (aL▸ms_bL_repeller MR a0)
      · exact eb (aL▸ms_F_iter_bL MR j a0) e
  · rcases(ms_semiconj_eq_iff MR gt.le).1 ((Bs _ ⟨uv.le,le_rfl⟩).trans Hw.symm) with
      e|⟨j,b,g1,g2⟩
    · exact gt.ne e
    · rcases q2J g1.1 with h|e
      · exact(ms_liftedBasin_iff MR W.v).2
         ⟨j,b,h,(((q22 R).iterate j) gt).trans_le g2.2⟩ (aR▸ms_bR_repeller MR a0)
      · exact eb e.symm (aR▸ms_F_iter_bR MR j a0)
 let qi:=((liftOrderIso Q).symm:ℝ→ℝ)
 let V:ℝ→ℕ→ℤ→ℝ:=fun x M l=>qi^[M] (tpbConj A B (P.lift^[M] x-l)+((l+m*geomSum d M:ℤ):ℝ))
 have Gi:∀ (R:TwoSlopeMap) (kr:ℤ) (W:ThreePieceBranch),W.G=returnLift R n kr→
     ∀ (s:ℕ) (t:ℝ) (l:ℤ),R.lift^[s*n] (t+l)=W.G^[s] t+
       ((kr*geomSum ((R.deg :ℤ)^n) s+(R.deg :ℤ)^(s*n)*l:ℤ):ℝ):=by
  intro R kr W BG s;induction s with
  | zero => simp[geomSum]
  | succ s ih =>
    intro t l
    have h1:(1:ℝ)+(R.deg :ℝ)^n*(geomSum ((R.deg :ℤ)^n) s:ℝ)=
      (geomSum ((R.deg :ℤ)^n) (s+1):ℝ):=by
     exact_mod_cast (show 1+(R.deg :ℤ)^n*geomSum ((R.deg :ℤ)^n) s=
      geomSum ((R.deg :ℤ)^n) (s+1) by
       symm;simp only[geomSum,sum_range_succ',pow_succ',pow_zero,←mul_sum];ring)
    rw[Nat.succ_mul,add_comm,q2g,ih,q2aj,q2h,
     show R.lift^[n] (W.G^[s] t)=W.G (W.G^[s] t)+kr by simp[BG,returnLift]]
    push_cast;rw[pow_add];linear_combination (kr:ℝ)*h1
 have C:∀ x {I K:ℕ} {u v:ℤ},I≤K→(d:ℝ)^I*semiconjugacyLift P x=Y+u→
     (d:ℝ)^K*semiconjugacyLift P x=Y+v→V x I u=V x K v:=by
  intro x I K u v le h1 h2;obtain⟨D,rfl⟩:=Nat.exists_eq_add_of_le le;rw[add_comm I]at h2 ⊢
  have rD:(u1:ℝ)*((d:ℝ)^D-1)=((d:ℝ)^n-1)*(v-(d:ℝ)^D*u):=by
   have h:(d:ℝ)^D*(Y+u)=Y+v:=by rw[←h1,←mul_assoc,←pow_add,h2]
   dsimp[Y]at h;field_simp at h;linarith
  obtain⟨s,hs⟩:=q2aC hpr D ⟨v-(d:ℤ)^D*u,by exact_mod_cast rD⟩
  rw[mul_comm]at hs;subst hs;set t:=P.lift^[I] x-u
  have el:v=u1*geomSum ((d:ℤ)^n) s+(d:ℤ)^(s*n)*u:=by
   have g:=congrArg (fun z:ℤ=>(u1:ℝ)*z) (q2a0 ((d:ℤ)^n) s)
   push_cast at g;rw[←pow_mul,mul_comm n]at g
   exact_mod_cast mul_left_cancel₀ dn.ne' (show((d:ℝ)^n-1)*v=
    ((d:ℝ)^n-1)*((u1*geomSum ((d:ℤ)^n) s+(d:ℤ)^(s*n)*u:ℤ):ℝ) by
     push_cast;linarith)
  have cs:∀ r,tpbConj A B (A.G^[r] t)=B.G^[r] (tpbConj A B t)∧
      A.G^[r] t∈Icc A.u A.v:=fun r=>by
   induction r with
   | zero => exact⟨rfl,fb MP A hB₁c hB₁s h1⟩
   | succ r ih =>
     have mG:Monotone A.G:=fun a b h=>by
      rw[show A.G=_ from hB₁G];exact sub_le_sub_right (((q22 P).iterate n).monotone h) _
     simp only[q2h]
     exact⟨by rw[T.2.2.2.2.2.2 _ ih.2,ih.1],
      by linarith[mG ih.2.1,A.haffL A.u ⟨le_rfl,A.huzL.le⟩],
      by linarith[mG ih.2.2,A.haffR A.v ⟨A.hzRv.le,le_rfl⟩]⟩
  have se:v+m*geomSum d (s*n+I)=
      u2*geomSum ((Q.deg :ℤ)^n) s+(Q.deg :ℤ)^(s*n)*(u+m*geomSum d I):=by
   rw[←hd,el];apply mul_left_cancel₀ (show(d:ℤ)-1≠0 by have:=P.two_le_deg;omega)
   have g1:=q2a0 d (s*n+I);have g2:=q2a0 ((d:ℤ)^n) s;rw[pow_add]at g1;rw[←pow_mul,mul_comm n]at g2
   linear_combination m*g1-m*(d:ℤ)^(s*n)*q2a0 d I - geomSum ((d:ℤ)^n) s*hrel-m*g2
  apply((q22 Q).iterate (s*n+I)).injective;dsimp[V]
  rw[(q2ai Q _ _).1,show P.lift^[s*n+I] x-v=A.G^[s] t by
    rw[q2g,show P.lift^[I] x=t+u by simp[t],Gi P u1 A hB₁G,el];ring,
   (cs s).1,se,←Gi Q u2 B hB₂G,q2g,(q2ai Q I _).1]
 let E:ℝ→Prop:=fun y=>∃ (M:ℕ) (l:ℤ),(d:ℝ)^M*y=Y+l
 have nQ:∀ y,¬E y→∃ z,semiconjugacyLift Q z=y+o∧∀ w,semiconjugacyLift Q w=y+o→w=z:=fun y hn=>
  (ms_fiber_dichotomy MQ (y+o)).elim (fun⟨⟨M,l,h⟩,_⟩=>
   (hn ⟨M,l-m*geomSum d M,(sT M _ y).2 (by rwa[q2I])⟩).elim)
   fun⟨_,z,hz,_,u⟩=>⟨z,hz,u⟩
 let F:ℝ→ℝ:=fun x=>if h:E (semiconjugacyLift P x) then
  V x h.choose h.choose_spec.choose else(nQ _ h).choose
 have FT:∀ x M (l:ℤ),(d:ℝ)^M*semiconjugacyLift P x=Y+l→F x=V x M l:=
  fun x M l h=>by
   have t:E _:=⟨M,l,h⟩;dsimp[F];rw[dif_pos t];have h0:=t.choose_spec.choose_spec
   exact(le_total t.choose M).elim (fun g=>C x g h0 h) fun g=>(C x g h h0).symm
 have FN:∀ {x w},¬E (semiconjugacyLift P x)→semiconjugacyLift Q w=semiconjugacyLift P x+o→F x=w:=
  fun h e=>(dif_neg h).trans ((nQ _ h).choose_spec.2 _ e).symm
 have FS:∀ x,semiconjugacyLift Q (F x)=semiconjugacyLift P x+o:=fun x=>by
  by_cases t:E (semiconjugacyLift P x)
  · obtain⟨M,l,h⟩:=t;rw[FT x M l h]
    refine mul_left_cancel₀ (pow_ne_zero M (show(Q.deg :ℝ)≠0 by rw[←hd];linarith)) ?_
    rw[←q2o,(q2ai Q M _).1,q2k,hB₂s _ (T.2.2.2.2.1 _ (fb MP A hB₁c hB₁s h)),←(sT M l _).1 h]
  · dsimp[F];rw[dif_neg t];exact(nQ _ t).choose_spec.1
 refine⟨StrictMono.orderIsoOfSurjective F (fun a b ab=>?_) (fun z=>?_),
   fun x=>?_,fun x=>?_,FS,fun x M l t ht Fx=>?_⟩
 · rcases q2J ((q2i P).2.1 ab.le) with lt|eq
   · exact not_le.1 fun ge=>(by linarith[FS a,FS b,(q2i Q).2.1 ge])
   · by_cases t:E (semiconjugacyLift P a)
     · obtain⟨M,l,h⟩:=t;have hb:_=Y+l:=eq▸h;rw[FT a M l h,FT b M l hb]
       exact((liftOrderIso Q).symm.strictMono.iterate M) (add_lt_add_left
        (T.2.2.2.1 (fb MP A hB₁c hB₁s h) (fb MP A hB₁c hB₁s hb)
         (sub_lt_sub_right (((q22 P).iterate M) ab) _)) _)
     · exact(ms_fiber_dichotomy MP _).elim (fun g=>(t g.1).elim)
        fun⟨_,_,_,_,u⟩=>(ab.ne ((u a rfl).trans (u b eq.symm).symm)).elim
 · by_cases t:E (semiconjugacyLift Q z-o)
   · obtain⟨M,l,h⟩:=t;have hQ:=(sT M l _).1 h;rw[q2I]at hQ;have w:=fb MQ B hB₂c hB₂s hQ
     refine⟨((liftOrderIso P).symm:ℝ→ℝ)^[M]
      (tpbConj B A (Q.lift^[M] z-((l+m*geomSum d M:ℤ):ℝ))+l),?_⟩
     rw[FT _ M l (by rw[←q2o,(q2ai P M _).1,q2k,hB₁s _ ((tpbConj_spec B A).2.2.2.2.1 _ w)])]
     dsimp[V];rw[(q2ai P M _).1,q2N,(tpbConj_spec B A).2.2.2.2.2.1 _ w,q2I,(q2ai Q M z).2]
   · exact(ms_fiber_dichotomy MP _).elim (fun g=>(t g.1).elim)
      fun⟨_,x,hx,_,_⟩=>⟨x,FN (hx.symm▸t) (by linarith)⟩
 · change F (x+1)=F x+1;by_cases t:E (semiconjugacyLift P x)
   · obtain⟨M,l,h⟩:=t
     rw[FT _ M (l+d^M) (by rw[(q2i P).2.2.1,mul_add,h];push_cast;ring),
      FT x M l h];apply((q22 Q).iterate M).injective
     have eQ:=q2aj Q M (V x M l) 1;have eP:=q2aj P M x 1;simp only[Int.cast_one,mul_one]at eQ eP
     rw[(q2ai Q M _).1,eQ,(q2ai Q M _).1,eP,
      show P.lift^[M] x+(d:ℝ)^M-((l+(d:ℤ)^M:ℤ):ℝ)=P.lift^[M] x-l by
       push_cast;ring,←hd];push_cast;ring
   · exact FN (fun⟨M,l,h⟩=>t ⟨M,l-d^M,by
      rw[(q2i P).2.2.1]at h;push_cast;linarith⟩)
      (by rw[(q2i Q).2.2.1,FS,(q2i P).2.2.1];ring)
 · change Q.lift (F x)=F (P.lift x)+m;by_cases t:E (semiconjugacyLift P (P.lift x))
   · obtain⟨M,l,h⟩:=t
     rw[FT x (M+1) l (by rwa[pow_succ,mul_assoc,←(q2i P).2.2.2.1]),
      FT _ M l h];apply((q22 Q).iterate M).injective
     rw[←q2ah Q.lift,(q2ai Q (M+1) _).1,q2aj Q M _ m,(q2ai Q M _).1,←q2ah P.lift,←hd,
      show geomSum d (M+1)=geomSum d M+d^M from q25 _ M];push_cast;ring
   · linarith[FN t (w:=Q.lift (F x)-m) (by
      rw[show Q.lift (F x)-m=Q.lift (F x)+((-m:ℤ):ℝ) by simp[sub_eq_add_neg],q2k,(q2i Q).2.2.2.1,FS,
       (q2i P).2.2.2.1,←hd];dsimp[o];push_cast
      field_simp;ring)]
 · change Q.lift^[M] (F x)=_;rw[FT x M l (by rw[←q2o,Fx,q2k,hB₁s t ht]),(q2ai Q M _).1,Fx,q2N]
private theorem q2ax (f : ℝ → ℝ) (hp : ∀ x, f (x + 1) = f x + 1) (x : ℝ) (l : ℤ) :
  f (x + l) = f x + l := by
 have hn:∀ (m:ℕ) y,f (y+m)=f y+m:=fun m=>by
  induction m with
  | zero => simp
  | succ m ih => intro y;rw[Nat.cast_succ,←add_assoc,hp,ih,add_assoc]
 rcases Int.eq_nat_or_neg l with⟨m,rfl|rfl⟩
 · exact hn m x
 · have h:=hn m (x-m);rw[q2I]at h;simp only[Int.cast_neg,Int.cast_natCast,←sub_eq_add_neg];linarith
private theorem q2ay (f : ℝ → ℝ) (hp : ∀ x, f (x + 1) = f x + 1) (x : ℝ) :
  ((f (circleRep (x : AddCircle (1 : ℝ))) : ℝ) : AddCircle (1 : ℝ)) = f x := by
 obtain⟨l,hl⟩:=(q2f _ x).1 (q2x (x:AddCircle (1:ℝ)))
 rw[show circleRep (x:AddCircle (1:ℝ))=x+l by linarith,q2ax f hp];exact(q2f _ _).2 ⟨l,by ring⟩
private theorem q2a6 (Φ : ℝ ≃o ℝ) (hp : ∀ x, Φ (x + 1) = Φ x + 1) (y : ℝ) :
  Φ.symm (y + 1) = Φ.symm y + 1 := Φ.injective (by simp [hp])
private noncomputable def homeoOfOrientPresLift (Φ : ℝ ≃o ℝ)
    (hper : ∀ x : ℝ, Φ (x + 1) = Φ x + 1) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun p:=((Φ (circleRep p):ℝ):AddCircle (1:ℝ))
  invFun q:=((Φ.symm (circleRep q):ℝ):AddCircle (1:ℝ))
  left_inv p:=by dsimp;rw[q2ay _ (q2a6 Φ hper),Φ.symm_apply_apply,q2x]
  right_inv q:=by dsimp;rw[q2ay _ hper,Φ.apply_symm_apply,q2x]
  continuous_toFun:=continuous_coinduced_dom.2 ((QuotientAddGroup.continuous_mk.comp
    Φ.toHomeomorph.continuous).congr fun x=>(q2ay _ hper x).symm)
  continuous_invFun:=continuous_coinduced_dom.2 ((QuotientAddGroup.continuous_mk.comp
    Φ.symm.toHomeomorph.continuous).congr fun y=>(q2ay _ (q2a6 Φ hper) y).symm)
private theorem homeoOfOrientPresLift_spec (Φ : ℝ ≃o ℝ)
    (hper : ∀ x : ℝ, Φ (x + 1) = Φ x + 1) :
    IsCircleLift Φ (homeoOfOrientPresLift Φ hper) ∧
      IsCircleLift Φ.symm (homeoOfOrientPresLift Φ hper).symm ∧
      IsOrientPresHomeo (homeoOfOrientPresLift Φ hper) :=
  ⟨q2ay _ hper,q2ay _ (q2a6 Φ hper),Φ,Φ.toHomeomorph.continuous,Φ.strictMono,hper,q2ay _ hper⟩
private theorem q2aE (P : TwoSlopeMap) (xf : ℝ) (n r : ℕ) (k : ℤ)
  (ha : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n) (ht : P.lift^[n] xf = xf + k) :
  q2a P.circleMap ((P.lift^[r] xf : ℝ) : AddCircle (1 : ℝ)) n ∧
  P.lift^[n] (P.lift^[r] xf) = P.lift^[r] xf + (((P.deg : ℤ) ^ r * k : ℤ) : ℝ) := by
 let C:=AddCircle (1:ℝ);refine⟨⟨?_,?_⟩,by rw[←q2g,add_comm,q2g,ht,q2aj];push_cast;ring⟩
 · rw[←q2l];refine⟨ha.1.1,by rw[←q2g,add_comm,q2g,ha.1.2.1],fun m m1 mn e=>ha.1.2.2 m m1 mn ?_⟩
   have h:=congrArg (P.circleMap^[n*r-r]) e
   rwa[←q2g,←q2g,←q2g,
    show n*r-r+m+r=m+(n*r-r+r) by omega,
    q2t (Nat.le_mul_of_pos_left r ha.1.1),q2g,
    (show IsPeriodicPt P.circleMap n xf from ha.1.2.1).mul_const]at h
 · obtain⟨_,_,_,_,_,_,u,_,_,v,_,_,h1,h2,h3,h4,_,hc,_⟩:=q2n P xf n k ha ht
   have hu:=h1.trans h2;have hv:=h3.trans h4
   refine⟨_,isOpenMap_coe_circle _ isOpen_Ioo,⟨P.lift^[r] xf,⟨((q22 P).iterate r) hu,
     ((q22 P).iterate r) hv⟩,rfl⟩,?_⟩;rintro _ ⟨y,hy,rfl⟩
   obtain⟨w,hw,rfl⟩:=exists_Ioo_eq ((continuous_lift P).iterate r) (hu.trans hv).le hy.1 hy.2
   have h1:Tendsto (fun m=>P.circleMap^[r] (((returnLift P n k)^[m] w:ℝ):C))
     atTop (nhds (P.circleMap^[r] (xf:C))):=
    ((continuous_circleMap P).iterate r).continuousAt.tendsto.comp
     ((continuous_quotient_mk'.tendsto xf).comp (show w∈liftedImmediateComponent P xf n k from
      hc.symm▸hw))
   exact(q2l P r xf▸h1).congr fun m=>by
    dsimp;rw[←coe_iterate_returnLift P n k,←q2g,add_comm,q2g,q2l]
private theorem q2aU (P : TwoSlopeMap) {xf : ℝ} {n : ℕ} {k : ℤ}
  (ha : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n) (ht : P.lift^[n] xf = xf + k) :
  ∃ B : ThreePieceBranch, B.G = returnLift P n k ∧ liftedImmediateComponent P xf n k = Ioo B.u B.v ∧
  ∀ x ∈ Icc B.u B.v, semiconjugacyLift P x = k / ((P.deg : ℝ) ^ n - 1) := by
 obtain⟨_,_,_,_,_,_,u,l,r,v,μ,_,h1,h2,h3,h4,_,c,_,_,g,u1,v1,L,M,R,_,_,_,s,_⟩:=q2n P xf n k ha ht
 exact⟨⟨u,l,xf,r,v,μ,_,_,h1,h2,h3,h4,
  (div_pos P.slopeRight_pos (q2ad.trans P.one_lt_slopeLeft)).trans g,u1,v1,L,M,R⟩,
  rfl,c,s⟩
private theorem q2a4 (P Q : TwoSlopeMap) (hd : P.deg = Q.deg) (xf xg : ℝ) (n : ℕ) (u v : ℤ)
  (aP : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n)
  (aQ : q2a Q.circleMap (xg : AddCircle (1 : ℝ)) n)
  (tf : P.lift^[n] xf = xf + u) (tg : Q.lift^[n] xg = xg + v)
  (eq : q2c P.deg n u v) : AreOrientPresConjugate P.circleMap Q.circleMap := by
 let C:=AddCircle (1:ℝ);obtain⟨r,_,m,l,hl⟩:=eq;obtain⟨aP',tf'⟩:=q2aE P xf n r u aP tf
 have aQ':q2a Q.circleMap ((xg-l:ℝ):C) n:=
  (show((xg-l:ℝ):C)=xg from(q2f _ _).2 ⟨-l,by push_cast;ring⟩).symm▸aQ
 have tg':Q.lift^[n] (xg-l)=xg-l+((v-l*((P.deg :ℤ)^n-1):ℤ):ℝ):=by
  rw[show xg-l=xg+((-l:ℤ):ℝ) by simp[sub_eq_add_neg],q2aj,tg,←hd];push_cast;ring
 obtain⟨A,g1,c1,s1⟩:=q2aU P aP' tf';obtain⟨B,g2,c2,s2⟩:=q2aU Q aQ' tg'
 obtain⟨Φ,hp,hj,_,_⟩:=
  build_orientPres_lift P Q hd _ _ n _ _ m aP' aQ' tf' tg' (by linarith) A B g1 c1 s1 g2 c2 s2
 obtain⟨lf,_,op⟩:=homeoOfOrientPresLift_spec Φ hp;refine⟨_,op,fun p=>?_⟩;obtain⟨x,rfl⟩:=q27 p
 rw[q2p,lf,lf,q2p,hj];exact(q2f _ _).2 ⟨-m,by push_cast;ring⟩
private noncomputable def reflectTwoSlope (P : TwoSlopeMap) : TwoSlopeMap where
  deg:=P.deg
  brk:=P.brk
  slopeLeft:=P.slopeLeft
  slopeRight:=P.slopeRight
  base:=-P.base+P.brk-P.slopeLeft*P.brk
  two_le_deg:=P.two_le_deg
  brk_pos:=P.brk_pos
  brk_lt_one:=P.brk_lt_one
  one_lt_slopeLeft:=P.one_lt_slopeLeft
  slopeRight_pos:=P.slopeRight_pos
  slopeRight_lt_one:=P.slopeRight_lt_one
  slope_balance:=P.slope_balance
private theorem reflectTwoSlope_lift (P : TwoSlopeMap) (x : ℝ) :
    (reflectTwoSlope P).lift (P.brk - x) = P.brk - P.lift x := by
 set u:=Int.fract x;have u0:=q2B x;have u1:=(q2C x).le
 rw[show P.brk-x=P.brk-u+((-⌊x⌋:ℤ):ℝ) by unfold u Int.fract;push_cast;ring,
  q2T];conv_rhs=>rw[←q2D x,q2T]
 change (reflectTwoSlope P).lift (P.brk-u)+P.deg*_=P.brk-(P.lift u+_);by_cases h:u≤P.brk
 · have a:=lift_on_left P 0 (x:=u) ⟨by simp only[q2y];exact u0,by simpa using h⟩
   have b:=lift_on_left (reflectTwoSlope P) 0 (x:=P.brk-u)
    ⟨by simp[h],by change _≤(0:ℤ)+P.brk;linarith[q2y (R:=ℝ)]⟩
   simp only[q2y,mul_zero,add_zero,sub_zero]at a b
   rw[a,b];change -P.base+_-_+P.slopeLeft*_+_=_;push_cast;ring
 · have a:=lift_on_right P 0 (x:=u) ⟨by simp[q2F h],by simpa⟩
   have b:=lift_on_right (reflectTwoSlope P) 0 (x:=P.brk-u+1)
    ⟨by change _+P.brk≤_;simp;linarith,by simp;linarith[P.brk_lt_one]⟩
   have s:(reflectTwoSlope P).lift (P.brk-u+1)=(reflectTwoSlope P).lift (P.brk-u)+P.deg:=by
    simpa[reflectTwoSlope]using q2T (reflectTwoSlope P) (P.brk-u) 1
   simp only[q2y,mul_zero,add_zero,sub_zero]at a b;rw[a]
   rw[b]at s;change -P.base+P.brk-P.slopeLeft*P.brk+P.slopeLeft*P.brk+
    P.slopeRight*(P.brk-u+1-P.brk)=_ at s
   push_cast;linear_combination -s+P.slope_balance
private theorem reflectTwoSlope_iter (P : TwoSlopeMap) (m : ℕ) (x : ℝ) :
    (reflectTwoSlope P).lift^[m] (P.brk - x) = P.brk - P.lift^[m] x := by
 induction m with
 | zero => rfl
 | succ m ih => rw[q2h,ih,reflectTwoSlope_lift,q2h]
private noncomputable def q2as (c : ℝ) : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun p:=(c:AddCircle (1:ℝ))-p
  invFun p:=(c:AddCircle (1:ℝ))-p
  left_inv:=q2G _
  right_inv:=q2G _
  continuous_toFun:=continuous_sub_left _
  continuous_invFun:=continuous_sub_left _
private theorem q2aF {f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} (h : AddCircle (1 : ℝ) ≃ₜ
  AddCircle (1 : ℝ))
  (hc : ∀ p, h (f p) = g (h p)) {p : AddCircle (1 : ℝ)} {n : ℕ} (ha : q2a f p n) :
  q2a g (h p) n := by
 have hi:∀ m q,h (f^[m] q)=g^[m] (h q):=fun m=>by
  induction m with
  | zero => exact fun _=>rfl
  | succ m ih => exact fun q=>by rw[q2h,hc,ih,q2h]
 obtain⟨U,uo,pu,ut⟩:=ha.2
 exact⟨⟨ha.1.1,by rw[←hi,ha.1.2.1],fun m a b e=>ha.1.2.2 m a b (h.injective (by rwa[hi]))⟩,
  h.symm ⁻¹' U,uo.preimage h.symm.continuous,by simpa using pu,
  fun q hq=>((h.continuous.tendsto _).comp (ut _ hq)).congr fun m=>by simp[hi]⟩
private theorem q2a5 (P : TwoSlopeMap) (p : AddCircle (1 : ℝ)) :
  q2as P.brk (P.circleMap p) = (reflectTwoSlope P).circleMap (q2as P.brk p) := by
 obtain⟨x,rfl⟩:=q27 p
 change (P.brk :AddCircle (1:ℝ))-P.circleMap x=(reflectTwoSlope P).circleMap ((P.brk-x:ℝ))
 rw[q2p,q2p,reflectTwoSlope_lift];rfl
private theorem q2aO (P Q : TwoSlopeMap) (hd : P.deg = Q.deg) (xf xg : ℝ) (n : ℕ) (u v : ℤ)
  (aP : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n)
  (aQ : q2a Q.circleMap (xg : AddCircle (1 : ℝ)) n)
  (tf : P.lift^[n] xf = xf + u) (tg : Q.lift^[n] xg = xg + v)
  (eq : q2c P.deg n (-u) v) : AreOrientRevConjugate P.circleMap Q.circleMap := by
 obtain⟨h,⟨F,c,m,p,l⟩,j⟩:=q2a4 (reflectTwoSlope P) Q hd (P.brk-xf) xg n (-u) v
  (q2aF (q2as P.brk) (q2a5 P) aP) aQ (by rw[reflectTwoSlope_iter,tf];push_cast;ring) tg eq
 exact⟨(q2as P.brk).trans h,⟨fun x=>F (P.brk-x),c.comp (continuous_const.sub continuous_id),
   fun _ _ g=>m (sub_lt_sub_left g _),fun x=>by
    have:=p (P.brk-(x+1));rw[show P.brk-(x+1)+1=P.brk-x by ring]at this;linarith,
   fun x=>l (P.brk-x)⟩,fun q=>by simp[q2a5,j]⟩
end
section
open Set Filter Function Metric
private noncomputable def signedCircleRep (r : AddCircle (1 : ℝ)) : ℝ :=
  if circleRep r≤1/2 then circleRep r else circleRep r-1
private theorem q2aW (r : AddCircle (1 : ℝ)) :
  (signedCircleRep r : AddCircle (1 : ℝ)) = r ∧ |signedCircleRep r| ≤ 1 / 2 := by
 have h:=circleRep_mem_Ico r;unfold signedCircleRep;split_ifs with g
 · exact⟨q2x r,by rwa[abs_of_nonneg h.1]⟩
 · exact⟨((q2f _ _).2 ⟨-1,by push_cast;ring⟩).trans (q2x r),
    by rw[abs_of_neg (by linarith[h.2])];linarith[h.2]⟩
private theorem signedCircleRep_spec {r : AddCircle (1 : ℝ)} (hr : dist r 0 < 1 / 4) :
    (signedCircleRep r : AddCircle (1 : ℝ)) = r ∧
      |signedCircleRep r| = dist r 0 ∧ |signedCircleRep r| < 1 / 4 := by
 set s:=signedCircleRep r;obtain⟨hc,ha⟩:=q2aW r
 have hn:|s|=dist r 0:=by
  rw[q2ab,←hc];refine le_antisymm ?_
   (by simpa[Real.norm_eq_abs]using(QuotientAddGroup.norm_mk_le_norm :‖(s:AddCircle (1:ℝ))‖≤‖s‖))
  rw[QuotientAddGroup.norm_eq_infDist]
  refine(le_infDist (s:={m:ℝ|(m:AddCircle (1:ℝ))=(s:AddCircle (1:ℝ))}) ⟨s,rfl⟩).2 fun z hz=>?_
  obtain⟨k,hk⟩:=(q2f z s).1 hz;rw[q2aa,zero_sub,abs_neg];rcases eq_or_ne k 0 with rfl|h0
  · simp[show z=s by rw[q2y]at hk;linarith]
  · have h2:=abs_sub_abs_le_abs_sub (k:ℝ) (-s);rw[abs_neg,show(k:ℝ) - -s=z by linarith]at h2
    linarith[show(1:ℝ)≤|(k:ℝ)| by exact_mod_cast Int.one_le_abs h0]
 exact⟨hc,hn,hn.symm▸hr⟩
private alias q2ao := signedCircleRep_spec
private theorem signedCircleRep_eq_of_abs {r : AddCircle (1 : ℝ)} {t : ℝ}
    (ht : |t| < 1 / 2) (hc : (t : AddCircle (1 : ℝ)) = r) : signedCircleRep r = t := by
 obtain⟨h1,h2⟩:=q2aW r;obtain⟨l,hl⟩:=(q2f _ t).1 (h1.trans hc.symm);rw[abs_le]at h2;rw[abs_lt]at ht
 have:(-1:ℤ)<l:=by exact_mod_cast (show(-1:ℝ)<l by linarith)
 have:l<1:=by exact_mod_cast (show(l:ℝ)<1 by linarith)
 rw[show l=0 by omega,q2y]at hl;linarith
private alias q2ap := signedCircleRep_eq_of_abs
private theorem q2aX {f g : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
  (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (he : f b = g b) :
  ContinuousOn (fun x => if x ≤ b then f x else g x) (Icc a c) := fun x hx => by
 rw[←Icc_union_Icc_eq_Icc ab bc,continuousWithinAt_union];refine⟨?_,?_⟩
 · by_cases h:x≤b
   · exact(hf x ⟨hx.1,h⟩).congr (fun _ y=>if_pos y.2) (if_pos h)
   · exact q2S fun m=>h (by rw[closure_Icc]at m;exact m.2)
 · by_cases h:b≤x
   · have eq:∀ {y},b≤y→(if y≤b then f y else g y)=g y:=
      fun p=>by split_ifs with q<;>[exact le_antisymm q p▸he;rfl]
     exact(hg x ⟨h,hx.2⟩).congr (fun _ y=>eq y.1) (eq h)
   · exact q2S fun m=>h (by rw[closure_Icc]at m;exact m.1)
private theorem q2bb (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hg : Continuous g) :
  ∃ p : ℝ → ℝ, ContinuousOn p (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, (p x : AddCircle (1 : ℝ)) = g x := by
 let Z:=AddCircle (1:ℝ)
 have C:∀ {r:Z},dist r 0<1/4→ContinuousAt signedCircleRep r:=fun {r} hr=>by
  obtain⟨c,_,a⟩:=q2ao hr;refine Metric.continuousAt_iff.2 fun e he=>
   ⟨min e (1/4),lt_min he (by norm_num),fun {q} hq=>?_⟩
  obtain⟨cd,nd,ad⟩:=q2ao (r:=q-r)
   (by rw[q2ab,←dist_eq_norm];exact hq.trans_le (min_le_right _ _))
  rw[q2aa,q2ap (r:=q) (t:=signedCircleRep r+signedCircleRep (q-r))
   (by rw[abs_lt]at a ad;exact abs_lt.2 ⟨by linarith,by linarith⟩)
   (by rw[QuotientAddGroup.mk_add,c,cd,add_sub_cancel]),q2L,nd,
   q2ab,←dist_eq_norm];exact hq.trans_le (min_le_left _ _)
 let c:ℝ→Z:=fun x=>g x;have hc:Continuous c:=hg.comp continuous_quotient_mk'
 obtain⟨d,hd,hu⟩:=Metric.uniformContinuousOn_iff.1
  (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ) 1) hc.continuousOn)
  (1/4) (by norm_num)
 obtain⟨N,hN⟩:=exists_nat_gt (1/d);have Np:=(one_div_pos.2 hd).trans hN
 have st:∀ {x y},x∈Icc (0:ℝ) 1→y∈Icc (0:ℝ) 1→|x-y|≤1/N→
     dist (c x-c y) 0<1/4:=fun x y h=>by
  rw[q2ab,←dist_eq_norm]
  exact hu _ x _ y (h.trans_lt ((div_lt_iff₀ Np).2 (by linarith[(div_lt_iff₀ hd).1 hN])))
 let nd:ℕ→ℝ:=fun j=>circleRep (c 0)+∑ i∈Finset.range j,signedCircleRep (c ((i+1:ℕ)/N)-c (i/N))
 have hI:∀ {j},j≤N→(j:ℝ)/N∈Icc (0:ℝ) 1:=
  fun h=>⟨by positivity,(div_le_one Np).2 (by exact_mod_cast h)⟩
 have hb:∀ k≤N,∃ p:ℝ→ℝ,ContinuousOn p (Icc 0 (k/N))∧p (k/N)=nd k∧
     ∀ x∈Icc (0:ℝ) (k/N),(p x:Z)=c x:=fun k=>by
  induction k with
  | zero => exact fun _=>⟨fun _=>nd 0,q2V,rfl,fun x hx=>by
     simp only[Nat.cast_zero,zero_div]at hx
     simpa[nd,le_antisymm hx.2 hx.1]using q2x (c 0)⟩
  | succ i ih =>
    intro hi;obtain⟨p0,c0,v0,e0⟩:=ih (i.le_succ.trans hi);set a:ℝ:=i/N;set b:ℝ:=(i+1:ℕ)/N
    have ab:a<b:=(q28 Np).2 (by exact_mod_cast i.lt_succ_self)
    have sd:∀ {x},x∈Icc a b→dist (c x-c a) 0<1/4:=fun hx=>
     st ⟨(hI (i.le_succ.trans hi)).1.trans hx.1,hx.2.trans (hI hi).2⟩ (hI (i.le_succ.trans hi))
      (by rw[abs_of_nonneg (q2ae.2 hx.1)];dsimp[a,b]at hx;push_cast at hx;linarith[hx.2,
       show((i:ℝ)+1)/N-i/N=1/N by ring])
    refine⟨fun x=>if x≤a then p0 x else nd i+signedCircleRep (c x-c a),
     q2aX (by positivity) ab.le c0 (fun x hx=>(q2U.add
      (ContinuousAt.comp (f:=fun y=>c y-c a) (C (sd hx))
       (hc.continuousAt.sub q2U))).continuousWithinAt)
      (by simp[v0,q2ap (by norm_num) (QuotientAddGroup.mk_zero _)]),
     by dsimp;rw[if_neg ab.not_ge];simp[nd,q25,add_assoc,a,b],fun x hx=>?_⟩
    dsimp;split_ifs with g
    · exact e0 x ⟨hx.1,g⟩
    · rw[QuotientAddGroup.mk_add,←v0,e0 a ⟨by positivity,le_rfl⟩,
       (q2ao (sd ⟨(q2F g),hx.2⟩)).1,add_sub_cancel]
 obtain⟨p,cp,_,ep⟩:=hb N le_rfl;rw[div_self Np.ne']at cp ep;exact⟨p,cp,ep⟩
private theorem q2aL {p : ℝ → ℝ} (hc : ContinuousOn p (Icc 0 1)) (hi : InjOn p (Ico 0 1))
  {a b c : ℝ} (ha : 0 ≤ a) (ab : a < b) (bc : b < c) (c1 : c < 1) (h1 : p a < p b) : p b < p c :=
  not_le.1 fun h2=>by
   have cb:=lt_of_le_of_ne h2 (hi.ne ⟨by linarith,c1⟩ ⟨by linarith,by linarith⟩ bc.ne')
   rcases le_total (p a) (p c) with g|g
   · obtain⟨w,hw,ew⟩:=intermediate_value_Icc ab.le
      (hc.mono fun _ x=>⟨by linarith[x.1],by linarith[x.2]⟩) ⟨g,cb.le⟩
     exact(hw.2.trans_lt bc).ne (hi ⟨by linarith[hw.1],by linarith[hw.2]⟩ ⟨by linarith,c1⟩ ew)
   · obtain⟨w,hw,ew⟩:=intermediate_value_Icc' bc.le
      (hc.mono fun _ x=>⟨by linarith[x.1],by linarith[x.2]⟩) ⟨g,h1.le⟩
     exact(ab.trans_le hw.1).ne' (hi ⟨by linarith[hw.1],by linarith[hw.2]⟩ ⟨ha,by linarith⟩ ew)
private theorem q2ba {p : ℝ → ℝ} (hc : ContinuousOn p (Icc 0 1)) (hi : InjOn p (Ico 0 1))
  (hl : p 0 < p (1 / 2)) : StrictMonoOn p (Icc 0 1) := by
 have f0:∀ x∈Ioo (0:ℝ) 1,p 0<p x:=fun x hx=>
  (lt_trichotomy x (1/2)).elim (fun g=>not_le.1 fun h=>hl.not_gt ((neg_lt_neg_iff.1
    (q2aL (p:=fun y=>-p y) hc.neg (fun _ a _ b e=>hi a b (neg_inj.1 e)) le_rfl hx.1 g
     (by norm_num) (neg_lt_neg (lt_of_le_of_ne h (hi.ne ⟨hx.1.le,hx.2⟩ ⟨le_rfl,q2ad⟩
      hx.1.ne'))))).trans_le h))
   fun g=>g.elim (·.symm▸hl) fun g=>hl.trans (q2aL hc hi le_rfl (by norm_num) g hx.2 hl)
 have sm:StrictMonoOn p (Ico 0 1):=fun a ha b hb ab=>(q2r ha.1).elim (fun e=>e▸f0 b ⟨e▸ab,hb.2⟩)
   fun h0=>q2aL hc hi le_rfl h0 ab hb.2 (f0 a ⟨h0,ha.2⟩)
 refine fun a ha b hb ab=>(q2J hb.2).elim (fun h1=>sm ⟨ha.1,ab.trans h1⟩ ⟨hb.1,h1⟩ ab) ?_
 rintro rfl;have hm:(a+1)/2∈Ico (0:ℝ) 1:=⟨by linarith[ha.1],by linarith⟩
 have:(nhdsWithin (1:ℝ) (Ioo ((a+1)/2) 1)).NeBot:=mem_closure_iff_nhdsWithin_neBot.1
  (by rw[closure_Ioo hm.2.ne];exact⟨hm.2.le,le_rfl⟩)
 exact(sm ⟨ha.1,ab⟩ hm (by linarith)).trans_le
  (ge_of_tendsto ((hc 1 ⟨q2ac,le_rfl⟩).mono fun _ (x:_∈Ioo _ _)=>⟨hm.1.trans x.1.le,x.2.le⟩)
   (eventually_nhdsWithin_of_forall fun _ (x:_∈Ioo _ _)=>(sm hm ⟨hm.1.trans x.1.le,x.2⟩ x.1).le))
private theorem lift_diff_const_int {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hcoe : ∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = (G x : AddCircle (1 : ℝ))) :
    ∃ m : ℤ, ∀ x : ℝ, F x = G x + (m : ℝ) := by
 obtain⟨m,hm⟩:=(q2f (F 0) (G 0)).1 (hcoe 0);refine⟨m,fun x=>?_⟩
 obtain⟨k,hk⟩:=(q2f (F x) (G x)).1 (hcoe x)
 by_contra ne;have km:k≠m:=fun e=>ne (by subst e;linarith)
 obtain⟨y,_,hy⟩:=intermediate_value_uIcc (a:=0) (b:=x) (f:=fun t=>F t-G t) (hF.sub hG).continuousOn
  (show((min m k:ℤ):ℝ)+1/2∈uIcc _ _ by
   rcases q2K km with h|h
   · have:(k:ℝ)+1≤m:=by exact_mod_cast h
     rw[hm,hk,uIcc_of_ge (by linarith),min_eq_right h.le];exact⟨by linarith,by linarith⟩
   · have:(m:ℝ)+1≤k:=by exact_mod_cast h
     rw[hm,hk,uIcc_of_le (by linarith),min_eq_left h.le];exact⟨by linarith,by linarith⟩)
 obtain⟨j,hj⟩:=(q2f (F y) (G y)).1 (hcoe y)
 have:2*j=2*min m k+1:=by
  exact_mod_cast (show(2:ℝ)*j=2*((min m k:ℤ):ℝ)+1 by dsimp at hy;linarith)
 omega
private alias q2aq := lift_diff_const_int
private theorem q2aZ {p : ℝ → ℝ} {e : ℤ} (hc : ContinuousOn p (Icc 0 1)) (he : p 1 - p 0 = e)
  (h1 : ∀ w ∈ Ioo (0 : ℝ) 1, p w ≠ p 0 + 1) (sm : StrictMonoOn p (Icc 0 1)) :
  let F : ℝ → ℝ := fun x => p (Int.fract x) + ⌊x⌋
  Continuous F ∧ StrictMono F ∧ ∀ x, F (x + 1) = F x + 1 := by
 have ep:0<e:=by
  exact_mod_cast (show(0:ℝ)<e by linarith[sm ⟨le_rfl,q2ac⟩ ⟨q2ac,le_rfl⟩ q2ad])
 obtain rfl:e=1:=by_contra fun hn=>by
  have h2:(2:ℝ)≤e:=by exact_mod_cast (show 2≤e by omega)
  obtain⟨w,hw,ew⟩:=intermediate_value_Ioo q2ac hc
   (show p 0+1∈Ioo _ _ from⟨by linarith,by linarith⟩)
  exact h1 w hw ew
 simp only[Int.cast_one]at he;intro F
 have pc:∀ k:ℤ,ContinuousOn F (Icc (k:ℝ) (k+1)):=fun k=>
  ((hc.comp (continuousOn_id.sub q2V) fun _ y=>
    ⟨q2ae.2 y.1,sub_le_iff_le_add'.2 y.2⟩).add q2V).congr fun y hy=>
   (lt_or_eq_of_le hy.2).elim (fun h=>by dsimp[F];unfold Int.fract;rw[Int.floor_eq_iff.2 ⟨hy.1,h⟩])
    fun r=>by
     rw[r];dsimp only[F,comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
     rw[show(k:ℝ)+1=((k+1:ℤ):ℝ) by push_cast;ring,Int.fract_intCast,Int.floor_intCast]
     push_cast;simp only[q2L];linarith
 have fi:∀ x,Int.fract x∈Icc (0:ℝ) 1:=fun x=>⟨q2B x,(q2C x).le⟩
 refine⟨continuous_iff_continuousAt.2 fun x=>?_,fun a b ab=>?_,
  fun x=>by simp[F,Int.fract_add_one,Int.floor_add_one,add_assoc]⟩
 · set k:=⌊x⌋;have L:=pc (k-1);push_cast at L;rw[q2I]at L
   exact(((q2aX (by linarith) (by linarith) L (pc k) rfl).congr fun _ _=>by split_ifs<;>rfl)
    x ⟨by linarith[Int.floor_le x],(Int.lt_floor_add_one x).le⟩).continuousAt
    (Icc_mem_nhds (by linarith[Int.floor_le x]) (Int.lt_floor_add_one x))
 · rcases q2r (Int.floor_mono ab.le) with ek|lk
   · dsimp[F];rw[ek]
     exact add_lt_add_left (sm (fi a) (fi b) (by unfold Int.fract;rw[ek];linarith)) _
   · have:(⌊a⌋:ℝ)+1≤⌊b⌋:=by exact_mod_cast lk
     dsimp[F];linarith[sm (fi a) ⟨q2ac,le_rfl⟩ (q2C a),sm.monotoneOn ⟨le_rfl,q2ac⟩ (fi b) (q2B b)]
private theorem circle_homeo_dichotomy (h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    (IsOrientPresHomeo h ∨ IsOrientRevHomeo h) ∧ ¬ (IsOrientPresHomeo h ∧ IsOrientRevHomeo h) := by
 let Z:=AddCircle (1:ℝ);refine⟨?_,fun⟨⟨F,cF,_,pF,lF⟩,⟨G,cG,_,pG,lG⟩⟩=>?_⟩
 · obtain⟨p,hc,he⟩:=q2bb h h.continuous
   obtain⟨e,ee⟩:=(q2f (p 1) (p 0)).1 ((he 1 ⟨q2ac,le_rfl⟩).trans
    ((show((1:ℝ):Z)=(0:ℝ) from(q2f 1 0).2 ⟨1,by norm_num⟩).symm▸(he 0 ⟨le_rfl,q2ac⟩).symm))
   have hi:InjOn p (Ico 0 1):=fun a ha b hb ab=>by
    have q:=congrArg circleRep (h.injective ((he a ⟨ha.1,ha.2.le⟩).symm.trans (ab▸he b ⟨hb.1,
      hb.2.le⟩)))
    rwa[q2u ha,q2u hb]at q
   have ne:∀ (s:ℤ) w,w∈Ioo (0:ℝ) 1→p w≠p 0+s:=fun s w hw ew=>by
    have q:=congrArg circleRep (h.injective ((he w ⟨hw.1.le,hw.2.le⟩).symm.trans
     (((q2f _ _).2 ⟨s,by linarith⟩).trans (he 0 ⟨le_rfl,q2ac⟩))))
    rw[q2u ⟨hw.1.le,hw.2⟩,q2u ⟨le_rfl,q2ad⟩]at q;exact hw.1.ne' q
   have lf:∀ (s:ℤ) (x:ℝ),h x=((p (Int.fract x)+s*⌊x⌋:ℝ):Z):=fun s x=>by
    rw[show(x:Z)=(Int.fract x:ℝ) from
      (coe_eq_coe_iff _ _).2 ⟨⌊x⌋,by unfold Int.fract;ring⟩,
     ←he _ ⟨q2B x,(q2C x).le⟩]
    exact(q2f _ _).2 ⟨-(s*⌊x⌋),by push_cast;ring⟩
   rcases q2K (hi.ne (x:=0) (y:=1/2) ⟨le_rfl,q2ad⟩
     ⟨by norm_num,by norm_num⟩ (by norm_num)) with lt|gt
   · obtain⟨c,s,q⟩:=q2aZ hc ee (by simpa using ne 1) (q2ba hc hi lt)
     exact .inl ⟨_,c,s,q,fun x=>by simpa[one_mul]using lf 1 x⟩
   · obtain⟨c,s,q⟩:=q2aZ (p:=fun x=>-p x) (e:=-e) hc.neg (by push_cast;linarith)
      (fun w hw ew=>ne (-1) w hw (by push_cast;linarith))
      (q2ba hc.neg (fun _ a _ b ab=>hi a b (neg_inj.1 ab)) (neg_lt_neg gt))
     exact .inr ⟨_,c.neg,fun _ _ g=>neg_lt_neg (s g),
      fun x=>by have:=q x;dsimp at this ⊢;linarith,
      fun x=>by rw[lf (-1) x];congr 1;dsimp;push_cast;ring⟩
 · obtain⟨m,hm⟩:=q2aq cF cG fun x=>(lF x).symm.trans (lG x)
   have a:=pF 0;have b:=pG 0;rw[zero_add]at a b;linarith[hm 0,hm 1]
private theorem q2aD (P Q : TwoSlopeMap) (xf xg : ℝ) (n i : ℕ) (u v : ℤ)
  (aP : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n)
  (aQ : q2a Q.circleMap (xg : AddCircle (1 : ℝ)) i)
  (tf : P.lift^[n] xf = xf + u) (tg : Q.lift^[i] xg = xg + v)
  (hj : AreOrientPresConjugate P.circleMap Q.circleMap) :
  P.deg = Q.deg ∧ n = i ∧ q2c P.deg n u v := by
 obtain⟨h,⟨F,cF,sF,pF,lF⟩,fg⟩:=hj
 obtain⟨m,hm⟩:=q2aq ((continuous_lift Q).comp cF) (cF.comp (continuous_lift P))
  fun x=>by dsimp;rw[←q2p,←lF,←fg,q2p,lF]
 change ∀ x,Q.lift (F x)=F (P.lift x)+m at hm
 have hd:P.deg=Q.deg:=by
  have e:=hm (0+1);rw[pF,show F 0+1=F 0+(1:ℤ) by simp,q2T,
   show(0:ℝ)+1=0+(1:ℤ) by simp,q2T,Int.cast_one,mul_one,mul_one,
   show F (P.lift 0+P.deg)=F (P.lift 0)+P.deg by simpa using q2ax F pF _ P.deg,hm 0]at e
  exact_mod_cast (show(P.deg :ℝ)=Q.deg by linarith)
 let Fi:ℝ ≃o ℝ:=StrictMono.orderIsoOfSurjective F sF fun y=>by
  obtain⟨K,hK⟩:=exists_nat_gt |y-F 0|;rw[abs_lt]at hK
  have e1:=q2ax F pF 0 (-K);have e2:=q2ax F pF 0 K;simp at e1 e2
  exact(exists_Icc_eq cF (a:=-(K:ℝ)) (b:=K) (by linarith[K.cast_nonneg (α:=ℝ)])
   (by linarith) (by linarith)).imp fun _ g=>g.2
 have ps:=q2a6 Fi pF
 have d1:(0:ℝ)<Q.deg-1:=by linarith[show(2:ℝ)≤Q.deg by exact_mod_cast Q.two_le_deg]
 set sh:ℝ:=m/((Q.deg :ℝ)-1);let H:ℝ→ℝ:=fun z=>semiconjugacyLift P (Fi.symm z)+sh
 have pH:∀ z,H (z+1)=H z+1:=fun z=>by
  simp only[H,ps,(q2i P).2.2.1];ring
 have cH:Continuous fun z=>|H z-z|:=((((q2i P).1.comp Fi.symm.toHomeomorph.continuous).add
   continuous_const).sub continuous_id).abs
 obtain⟨z0,_,hz0⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,q2ac⟩ cH.continuousOn
 have sr:=congrFun ((q2i Q).2.2.2.2.2.2.2 H ⟨|H z0-z0|,fun z=>by
   have e:=q2ax H pH (Int.fract z) ⌊z⌋;rw[q2D]at e
   rw[show H z-z=H (Int.fract z)-Int.fract z by unfold Int.fract at e ⊢;linarith]
   exact hz0 ⟨q2B z,(q2C z).le⟩⟩ fun z=>by
  have e:=hm (Fi.symm z);rw[show F (Fi.symm z)=z from Fi.apply_symm_apply z]at e
  dsimp[H,sh];rw[e,q2ax _ ps,show Fi.symm (F _)=_ from Fi.symm_apply_apply _,q2k,
   (q2i P).2.2.2.1,hd];have:=d1.ne';field_simp;ring) (F xf)
 dsimp[H]at sr;rw[show Fi.symm (F xf)=xf from Fi.symm_apply_apply xf]at sr;have a':=q2aF h fg aP
 obtain⟨j,hj,ej⟩:=(q2n Q xg i v aQ tg).1.2 _ n a'
 obtain rfl:n=i:=by
  have q:=(q2aE Q xg i j v aQ tg).1;rw[←q2l,←ej]at q
  exact le_antisymm (not_lt.1 fun g=>a'.1.2.2 _ q.1.1 g q.1.2.1)
   (not_lt.1 fun g=>q.1.2.2 _ a'.1.1 g a'.1.2.1)
 rw[lF,q2l]at ej;obtain⟨l,hl⟩:=(q2f _ _).1 ej
 have dn:(0:ℝ)<(P.deg :ℝ)^n-1:=by linarith[deg_pow_ge_two P aP.1.1]
 rw[show F xf=Q.lift^[j] xg+l by linarith,q2k,q2o,q2aY Q aQ.1.1 tg,q2aY P aP.1.1 tf]at sr
 dsimp[sh]at sr;rw[←hd]at sr d1
 have hi:((P.deg :ℤ)^j*v-u)*(P.deg-1)-m*((P.deg :ℤ)^n-1)=
     -l*(((P.deg :ℤ)^n-1)*(P.deg-1)):=by
  have e:=congrArg (·*(((P.deg :ℝ)^n-1)*(P.deg-1))) sr;field_simp[dn.ne',d1.ne']at e
  exact_mod_cast (show((P.deg :ℝ)^j*v-u)*(P.deg-1)-m*((P.deg :ℝ)^n-1)=
   -l*(((P.deg :ℝ)^n-1)*(P.deg-1)) by linarith)
 set r:=(n-j)%n
 obtain⟨q,hq⟩:n∣r+j:=by
  rcases eq_or_ne j 0 with rfl|_<;>
   [simp[r];rw[show r=n-j from q2s (by omega),q2t hj.le]]
 obtain⟨c,hc⟩:=q23 ((P.deg :ℤ)^n) q;rw[←pow_mul,←hq,pow_add]at hc
 exact⟨hd,rfl,r,Nat.mod_lt _ aP.1.1,(P.deg :ℤ)^r*m,-v*c-(P.deg :ℤ)^r*l,
  by linear_combination (P.deg :ℤ)^r*hi-v*((P.deg :ℤ)-1)*hc⟩
private theorem q2aN (P Q : TwoSlopeMap) (xf xg : ℝ) (n i : ℕ) (u v : ℤ)
  (aP : q2a P.circleMap (xf : AddCircle (1 : ℝ)) n)
  (aQ : q2a Q.circleMap (xg : AddCircle (1 : ℝ)) i)
  (tf : P.lift^[n] xf = xf + u) (tg : Q.lift^[i] xg = xg + v)
  (hj : AreOrientRevConjugate P.circleMap Q.circleMap) :
  P.deg = Q.deg ∧ n = i ∧ q2c P.deg n (-u) v := by
 obtain⟨h,⟨F,c,a,p,l⟩,fg⟩:=hj
 refine q2aD (reflectTwoSlope P) Q (P.brk-xf) xg n i (-u) v (q2aF (q2as P.brk) (q2a5 P) aP) aQ
  (by rw[reflectTwoSlope_iter,tf];push_cast;ring) tg
  ⟨(q2as P.brk).trans h,⟨fun x=>F (P.brk-x),c.comp (continuous_const.sub continuous_id),
    fun _ _ g=>a (sub_lt_sub_left g _),
    fun x=>by have:=p (P.brk-(x+1));rw[show P.brk-(x+1)+1=P.brk-x by ring]at this;linarith,
    fun x=>l (P.brk-x)⟩,fun q=>?_⟩
 have r:∀ p,q2as P.brk (q2as P.brk p)=p:=(q2as P.brk).left_inv;have e:=q2a5 P (q2as P.brk q)
 rw[r]at e;dsimp only[Homeomorph.trans_apply];rw[←fg,←e,r]
end

/-- Complete orientation-preserving topological conjugacy classification for continuous
orientation-preserving degree-`d` (`d >= 2`) two-slope piecewise linear circle maps with an
attracting periodic orbit: `P.circleMap` and `Q.circleMap` are orientation-preservingly
topologically conjugate if and only if they have the same degree, the same minimal attracting
period, and arithmetically equivalent lift displacements (`OrientPresTypeEquiv`). -/
theorem orientPres_conjugate_iff (P Q : TwoSlopeMap)
    (xf xg : ℝ) (n₁ n₂ : ℕ) (k₁ k₂ : ℤ)
    (hattrP : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n₁)
    (hattrQ : IsAttractingPeriodicPoint Q.circleMap (xg : AddCircle (1 : ℝ)) n₂)
    (htf : P.lift^[n₁] xf = xf + (k₁ : ℝ))
    (htg : Q.lift^[n₂] xg = xg + (k₂ : ℝ)) :
    AreOrientPresConjugate P.circleMap Q.circleMap ↔
      P.deg = Q.deg ∧ n₁ = n₂ ∧ OrientPresTypeEquiv P.deg n₁ k₁ k₂ :=
  ⟨q2aD P Q xf xg n₁ n₂ k₁ k₂ hattrP hattrQ htf htg,
   fun⟨d,n,h⟩=>q2a4 P Q d xf xg n₁ k₁ k₂ hattrP (n▸hattrQ) htf (n▸htg) h⟩

/-- Complete unoriented (orientation-preserving or orientation-reversing) topological conjugacy
classification for continuous orientation-preserving degree-`d` (`d >= 2`) two-slope piecewise
linear circle maps with an attracting periodic orbit: `P.circleMap` and `Q.circleMap` are
topologically conjugate if and only if `P.deg = Q.deg`, `n₁ = n₂`, and
`UnorientedTypeEquiv P.deg n₁ k₁ k₂` holds; orientation-reversing conjugacy is classified by
`OrientPresTypeEquiv P.deg n₁ (-k₁) k₂`. -/
theorem topologically_conjugate_iff (P Q : TwoSlopeMap)
    (xf xg : ℝ) (n₁ n₂ : ℕ) (k₁ k₂ : ℤ)
    (hattrP : IsAttractingPeriodicPoint P.circleMap (xf : AddCircle (1 : ℝ)) n₁)
    (hattrQ : IsAttractingPeriodicPoint Q.circleMap (xg : AddCircle (1 : ℝ)) n₂)
    (htf : P.lift^[n₁] xf = xf + (k₁ : ℝ))
    (htg : Q.lift^[n₂] xg = xg + (k₂ : ℝ)) :
    (AreTopologicallyConjugate P.circleMap Q.circleMap ↔
      P.deg = Q.deg ∧ n₁ = n₂ ∧ UnorientedTypeEquiv P.deg n₁ k₁ k₂) ∧
    (AreOrientRevConjugate P.circleMap Q.circleMap ↔
      P.deg = Q.deg ∧ n₁ = n₂ ∧ OrientPresTypeEquiv P.deg n₁ (-k₁) k₂) :=
  ⟨⟨fun⟨h,g⟩=>(circle_homeo_dichotomy h).1.elim
     (fun o=>let⟨a,b,c⟩:=q2aD P Q xf xg n₁ n₂ k₁ k₂ hattrP hattrQ htf htg ⟨h,o,g⟩
       ⟨a,b,.inl c⟩)
     fun o=>let⟨a,b,c⟩:=q2aN P Q xf xg n₁ n₂ k₁ k₂ hattrP hattrQ htf htg ⟨h,o,g⟩
       ⟨a,b,.inr c⟩,
    fun⟨d,n,u⟩=>u.elim (fun e=>let⟨h,_,g⟩:=q2a4 P Q d xf xg n₁ k₁ k₂ hattrP (n▸hattrQ) htf (n▸htg) e
       ⟨h,g⟩)
     fun e=>let⟨h,_,g⟩:=q2aO P Q d xf xg n₁ k₁ k₂ hattrP (n▸hattrQ) htf (n▸htg) e
       ⟨h,g⟩⟩,
   q2aN P Q xf xg n₁ n₂ k₁ k₂ hattrP hattrQ htf htg,
   fun⟨d,n,e⟩=>q2aO P Q d xf xg n₁ k₁ k₂ hattrP (n▸hattrQ) htf (n▸htg) e⟩
private theorem q2aS {f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)} {F : ℝ → ℝ}
  (hF : IsDegreeTwoPLLift F) (hFf : IsCircleLift F f) :
  ∃ P : TwoSlopeMap, P.deg = 2 ∧ P.lift = F ∧ P.circleMap = f := by
 obtain⟨_,_,hp,a,b,ha,b0,b1,hl,hr⟩:=hF;have h2:=hl (1/2) ⟨by norm_num,le_rfl⟩
 let P:TwoSlopeMap:=⟨2,1/2,a,b,F 0,le_rfl,by norm_num,by norm_num,ha,b0,b1,
  by have p0:=hp 0;norm_num at p0 ⊢;linarith[hr 1 ⟨by norm_num,le_rfl⟩]⟩
 have lf:P.lift=F:=funext fun x=>by
  have hi:=q2ax (fun y=>F y/2) (fun y=>by rw[hp];ring) (Int.fract x) ⌊x⌋
  rw[q2D]at hi;set u:=Int.fract x
  conv_lhs=>rw[←q2D x,q2T]
  rw[show F x=F u+(P.deg :ℝ)*⌊x⌋ by change _=_+2*_;linarith];have u0:=q2B x;have u1:=(q2C x).le
  by_cases g:u≤1/2
  · have e:=lift_on_left P 0 (x:=u) ⟨by simp only[q2y];exact u0,by change _≤(0:ℤ)+(1/2:ℝ);simpa
    using g⟩
    simp only[q2y,mul_zero,add_zero,sub_zero]at e;rw[e,hl u ⟨u0,g⟩]
  · have e:=lift_on_right P 0 (x:=u)
     ⟨by change (0:ℤ)+(1/2:ℝ)≤_;simpa using q2F g,by simpa using u1⟩
    simp only[q2y,mul_zero,add_zero,sub_zero]at e;rw[e,hr u ⟨q2F g,u1⟩,h2]
 exact⟨P,rfl,lf,funext fun p=>by
  obtain⟨x,rfl⟩:=q27 p;rw[q2p,lf,hFf]⟩

/-- Affirmative resolution of MathOverflow Question 482640: any two continuous degree-`2`
piecewise linear circle maps with slope strictly greater than `1` on `[0, 1/2]` and slope in
`(0, 1)` on `[1/2, 1]` having attracting periodic cycles of the same minimal period `n >= 1` and
the same lift displacement `k` are orientation-preservingly topologically conjugate (and hence
topologically conjugate), with neither cycle-uniqueness nor break-point non-preperiodicity needed
as extra assumptions since both hold automatically. -/
theorem mathoverflow_482640
    (f g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
    (F G : ℝ → ℝ) (xf xg : ℝ) (n : ℕ) (k : ℤ)
    (hF : IsDegreeTwoPLLift F) (hG : IsDegreeTwoPLLift G)
    (hFf : IsCircleLift F f) (hGg : IsCircleLift G g)
    (hattrF : IsAttractingPeriodicPoint f (xf : AddCircle (1 : ℝ)) n)
    (hattrG : IsAttractingPeriodicPoint g (xg : AddCircle (1 : ℝ)) n)
    (htf : F^[n] xf = xf + (k : ℝ))
    (htg : G^[n] xg = xg + (k : ℝ)) :
    AreOrientPresConjugate f g ∧ AreTopologicallyConjugate f g := by
 obtain⟨P,dP,rfl,rfl⟩:=q2aS hF hFf;obtain⟨Q,dQ,rfl,rfl⟩:=q2aS hG hGg
 have⟨h,o,e⟩:=q2a4 P Q (dP.trans dQ.symm) xf xg n k k hattrF hattrG htf htg
  ⟨0,hattrF.1.1,0,0,by simp⟩
 exact⟨⟨h,o,e⟩,h,e⟩

end Mathoverflow482640

theorem OMA.solution : type_of% @OMA.S_mo_482640.main :=
  fun f g F G xf xg n k _ _ hF hG hFf hGg _ _ _ huf hug _ _ htf htg =>
    (Mathoverflow482640.mathoverflow_482640 f g F G xf xg n (k : ℤ)
      hF hG hFf hGg huf.1 hug.1 htf htg).2
