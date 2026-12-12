import OMAStatements.S_mo_356818
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

open scoped BigOperators
open Finset

namespace PadicMahler

def q0 (m k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), if m ∣ j then (-1) ^ (j + k) * (k.choose j : ℤ) else 0

theorem q1 {m k : ℕ} (h : k < m) : q0 m k = (-1) ^ k := by
  classical
  unfold q0
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [if_neg]
    intro hd
    exact (not_le_of_gt (show j < m by
      have h' := mem_range.mp hj
      omega)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd)
  · simp

private theorem q2 (p m k : ℕ) :
    ((AddMonoidAlgebra.single (1 : ZMod m) (1 : ZMod p) - 1) ^ k).coeff 0 =
      (q0 m k : ZMod p) := by
  classical
  let u := AddMonoidAlgebra.single (1 : ZMod m) (1 : ZMod p)
  change ((u - 1) ^ k).coeff 0 = _
  rw [sub_pow, q0, Int.cast_sum]
  simp only [one_pow, mul_one, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro j hj
  have hneg : (-1 : AddMonoidAlgebra (ZMod p) (ZMod m)) =
      AddMonoidAlgebra.single 0 (-1) := by
    simpa using (AddMonoidAlgebra.intCast_def (R := ZMod p) (M := ZMod m) (-1))
  rw [show u ^ j = AddMonoidAlgebra.single (j : ZMod m) (1 : ZMod p) by simp [u], hneg]
  rw [AddMonoidAlgebra.single_pow, nsmul_zero, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  simp only [zero_add, add_zero, mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ZMod.natCast_eq_zero_iff]
  split_ifs <;> push_cast <;> rfl

theorem q3 (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (q0 (p ^ n) k : ZMod p) = if k < p ^ n then (-1) ^ k else 0 := by
  split_ifs with h
  · simp [q1 h]
  · rw [← q2]
    let m := p ^ n
    let u := AddMonoidAlgebra.single (1 : ZMod m) (1 : ZMod p)
    change ((u - 1) ^ k).coeff 0 = 0
    have hum : u ^ m = 1 := by
      simp [u, AddMonoidAlgebra.one_def]
    let _ : CharP (AddMonoidAlgebra (ZMod p) (ZMod m)) p :=
      ⟨fun i => by rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero,
        ZMod.natCast_eq_zero_iff]⟩
    have hnil : (u - 1) ^ m = 0 := by
      change (u - 1) ^ p ^ n = 0
      rw [sub_pow_char_pow (p := p) u 1 n, show u ^ p ^ n = 1 from hum, one_pow, sub_self]
    rw [← Nat.sub_add_cancel (Nat.le_of_not_gt h), pow_add, hnil, mul_zero]
    simp

open Polynomial in
theorem q4 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {η : K}
    (hη : IsPrimitiveRoot η m) (j : ℕ) :
    (∑ ζ ∈ nthRootsFinset m (1 : K), ζ ^ j) = if m ∣ j then (m : K) else 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hroots : nthRootsFinset m (1 : K) = (range m).image (η ^ ·) := by
    ext ζ
    simp only [mem_nthRootsFinset hm, mem_image, mem_range]
    constructor
    · exact hη.eq_pow_of_pow_eq_one
    · rintro ⟨i, hi, rfl⟩
      rw [← pow_mul, Nat.mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  rw [hroots, sum_image]
  · have hpow (i : ℕ) : (η ^ i) ^ j = (η ^ j) ^ i := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp_rw [hpow]
    by_cases hj : m ∣ j
    · simp [hj, (hη.pow_eq_one_iff_dvd j).2 hj]
    · rw [if_neg hj]
      apply eq_zero_of_ne_zero_of_mul_left_eq_zero
        (sub_ne_zero_of_ne (Ne.symm ((hη.pow_eq_one_iff_dvd j).not.2 hj)))
      rw [mul_neg_geom_sum, ← pow_mul, Nat.mul_comm, pow_mul, hη.pow_eq_one, one_pow, sub_self]
  · exact hη.injOn_pow

open Polynomial in
theorem q5 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {η : K}
    (hη : IsPrimitiveRoot η m) (k : ℕ) :
    (∑ ζ ∈ nthRootsFinset m (1 : K), (ζ - 1) ^ k) = (m : K) * (q0 m k : K) := by
  classical
  simp only [sub_pow _ _ k, one_pow, mul_one]
  rw [sum_comm, q0, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp_rw [mul_assoc, ← mul_sum, ← sum_mul, q4 hm hη j]
  by_cases hd : m ∣ j
  · simp [hd]
    ring
  · simp [hd]

end PadicMahler

open Filter Finset
open scoped BigOperators NNReal Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

private theorem q6 (x : ℂ_[p]) : ((Valued.v x : ℝ≥0) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm p x, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]

theorem q7 (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p])]
  change ‖(((z : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
  rw [PadicComplex.norm_extends']
  exact Padic.norm_int_le_one z

theorem q8 : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
  change ‖(((p : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ = (p : ℝ)⁻¹
  rw [PadicComplex.norm_extends']
  exact Padic.norm_p

theorem q9 (n : ℕ) {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1) :
    ‖ζ - 1‖ < 1 := by
  have hm : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hnorm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ (p ^ n) = 1 ^ (p ^ n) := by rw [← norm_pow, hζ, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm).mp hpow
  let z : 𝓞_ℂ_[p] := ⟨ζ, by
    change Valued.v ζ ≤ 1
    have h : ((Valued.v ζ : ℝ≥0) : ℝ) ≤ 1 := by rw [q6 p, hnorm]
    exact_mod_cast h⟩
  let residue := IsLocalRing.residue 𝓞_ℂ_[p]
  let R := IsLocalRing.ResidueField 𝓞_ℂ_[p]
  have hp0 : (p : R) = 0 := by
    rw [← map_natCast residue, IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).2
    change Valued.v (p : ℂ_[p]) < 1
    rw [PadicComplex.valuation_p]
    exact (div_lt_iff₀ (by exact_mod_cast hp.out.pos)).2 (by simpa using hp.out.one_lt)
  let _ : CharP R p := Eq.mp (congrArg (CharP R) (CharP.ringChar_of_prime_eq_zero hp.out hp0))
    (inferInstance : CharP R (ringChar R))
  have hz : z ^ p ^ n = 1 := Subtype.ext hζ
  have hres : residue (z - 1) = 0 := by
    apply (pow_eq_zero_iff hm).1
    rw [map_sub, map_one, sub_pow_char_pow (p := p) (residue z) 1 n, ← map_pow, hz,
      map_one, one_pow, sub_self]
  have hzlt := (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).1
    ((IsLocalRing.residue_eq_zero_iff _).1 hres)
  change Valued.v (ζ - 1) < 1 at hzlt
  rw [← q6 p]
  exact_mod_cast hzlt

end PadicMahler

open Filter Finset Polynomial
open scoped BigOperators Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def qa (n : ℕ) (g : ℂ_[p] → ℂ_[p]) : ℂ_[p] :=
  (∑ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), g (ζ - 1)) / ((p ^ n : ℕ) : ℂ_[p])

theorem qb {ι : Type*} (n : ℕ) (s : Finset ι) (g : ι → ℂ_[p] → ℂ_[p]) :
    qa p n (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, qa p n (g i) := by
  simp only [qa, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem qc (n : ℕ) (c : ℂ_[p]) (g : ℂ_[p] → ℂ_[p]) :
    qa p n (fun x => c * g x) = c * qa p n g := by
  simp only [qa, ← mul_sum, mul_div_assoc]

theorem qd (n k : ℕ) :
    qa p n (fun x => x ^ k) = (q0 (p ^ n) k : ℂ_[p]) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos _
  have : NeZero ((p ^ n : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  unfold qa
  rw [q5 hpos hζ, mul_div_cancel_left₀ _ (NeZero.ne _)]

theorem qe (n : ℕ) (q : ℤ[X]) :
    qa p n (fun x => q.eval₂ (Int.castRingHom ℂ_[p]) x) =
      ((∑ k ∈ q.support, q.coeff k * q0 (p ^ n) k : ℤ) : ℂ_[p]) := by
  unfold qa
  simp_rw [eval₂_eq_sum, Polynomial.sum]
  rw [Finset.sum_comm, div_eq_mul_inv, sum_mul, Int.cast_sum]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sum, mul_assoc, Int.cast_mul]
  exact congrArg ((q.coeff k : ℂ_[p]) * ·) (by
    simpa only [qa, div_eq_mul_inv] using qd p n k)

theorem qf (n : ℕ) {g : ℕ → ℂ_[p] → ℂ_[p]} {f : ℂ_[p] → ℂ_[p]}
    (h : ∀ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]),
      Tendsto (fun k => g k (ζ - 1)) atTop (𝓝 (f (ζ - 1)))) :
    Tendsto (fun k => qa p n (g k)) atTop (𝓝 (qa p n f)) := by
  unfold qa
  exact (tendsto_finsetSum _ h).div_const _

theorem qg (n k : ℕ) {q : ℕ → ℤ[X]} {f : ℂ_[p] → ℂ_[p]}
    (h : ∀ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]),
      Tendsto (fun j => (q j).eval₂ (Int.castRingHom ℂ_[p]) (ζ - 1)) atTop
        (𝓝 (f (ζ - 1)))) : ‖qa p n (fun x => f x ^ k)‖ ≤ 1 := by
  have hlim := qf p n
    (g := fun j x => (q j).eval₂ (Int.castRingHom ℂ_[p]) x ^ k)
    (f := fun x => f x ^ k) (fun ζ hζ => (h ζ hζ).pow k)
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto hlim
  filter_upwards with j
  change ‖qa p n (fun x => (q j).eval₂ (Int.castRingHom ℂ_[p]) x ^ k)‖ ≤ 1
  simp_rw [← eval₂_pow]
  rw [qe]
  exact q7 p _

theorem qh (n : ℕ) :
    nthRootsFinset (p ^ n) (1 : ℂ_[p]) ⊆ nthRootsFinset (p ^ (n + 1)) (1 : ℂ_[p]) := by
  intro ζ hζ
  have h := (mem_nthRootsFinset (pow_pos hp.out.pos n) (1 : ℂ_[p])).1 hζ
  apply (mem_nthRootsFinset (pow_pos hp.out.pos (n + 1)) (1 : ℂ_[p])).2
  rw [pow_succ p n, pow_mul, h, one_pow]

open scoped Classical in
theorem qi (n : ℕ) :
    primitiveRoots (p ^ (n + 1)) ℂ_[p] =
      nthRootsFinset (p ^ (n + 1)) (1 : ℂ_[p]) \ nthRootsFinset (p ^ n) 1 := by
  classical
  ext ζ
  simp only [Finset.mem_sdiff, mem_primitiveRoots (pow_pos hp.out.pos (n + 1)),
    mem_nthRootsFinset (pow_pos hp.out.pos _)]
  constructor
  · intro h
    refine ⟨h.pow_eq_one, (h.pow_eq_one_iff_dvd _).not.2 ?_⟩
    intro hd
    exact (not_le_of_gt (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self n)))
      (Nat.le_of_dvd (pow_pos hp.out.pos _) hd)
  · rintro ⟨hm, hn⟩
    apply IsPrimitiveRoot.iff_orderOf.2
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hm)
    have hnot : ¬ j ≤ n := by
      intro hjn
      exact hn (orderOf_dvd_iff_pow_eq_one.1 (by rw [hj']; exact pow_dvd_pow p hjn))
    rwa [show j = n + 1 by omega] at hj'

theorem qj (n : ℕ) (g : ℂ_[p] → ℂ_[p]) :
    (∑ ζ ∈ primitiveRoots (p ^ (n + 1)) ℂ_[p], g (ζ - 1)) / ((p ^ n : ℕ) : ℂ_[p]) =
      (p : ℂ_[p]) * qa p (n + 1) g - qa p n g := by
  classical
  rw [qi]
  have hsum := sum_sdiff (f := fun ζ : ℂ_[p] => g (ζ - 1)) (qh p n)
  unfold qa
  rw [show (∑ ζ ∈ nthRootsFinset (p ^ (n + 1)) (1 : ℂ_[p]) \ nthRootsFinset (p ^ n) 1,
      g (ζ - 1)) = (∑ ζ ∈ nthRootsFinset (p ^ (n + 1)) (1 : ℂ_[p]), g (ζ - 1)) -
        (∑ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), g (ζ - 1)) by exact eq_sub_of_add_eq hsum]
  push_cast
  rw [pow_succ]
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hp0]
  simp only [pow_succ]
  ring

end PadicMahler

open Filter Finset IsUltrametricDist
open scoped BigOperators Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

theorem qk : (p : ℝ)⁻¹ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simpa only [one_div, inv_one] using (one_div_lt_one_div_of_lt zero_lt_one hp1)

theorem ql (k : ℕ) (hk : k ≠ 0) :
    ‖(p : ℂ_[p]) ^ (2 * k) / (k : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hvaluation : padicValNat p k < k :=
    (Nat.lt_pow_self hp.out.one_lt).trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) pow_padicValNat_dvd)
  have hnormk : ‖(k : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p k : ℤ)) := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    change ‖(((k : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ = _
    rw [PadicComplex.norm_extends', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hk),
      Padic.valuation_natCast]
  rw [norm_div, norm_pow, q8, hnormk, inv_pow, inv_pow]
  rw [← zpow_natCast, ← zpow_neg, ← zpow_sub₀ hp0, ← zpow_natCast, ← zpow_neg]
  apply zpow_le_zpow_right₀ hp1.le
  omega

theorem qm {a : ℕ → ℂ_[p]}
    (h : ∀ n : ℕ, ‖a n + (p : ℂ_[p]) ^ 2 * (n : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ 3) :
    ¬ ∃ L : ℂ_[p], Tendsto a atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hr0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hlt : ((p : ℝ)⁻¹) ^ 3 < ((p : ℝ)⁻¹) ^ 2 := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hr0 _) (qk p)
  have hlimit : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hevent : ∀ᶠ n in atTop, ‖a (n + 1) - a n‖ < ((p : ℝ)⁻¹) ^ 2 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.1 hlimit) _ (pow_pos hr0 2)
  obtain ⟨n, hn⟩ := hevent.exists
  have hsmall : ‖a (n + 1) - a n + (p : ℂ_[p]) ^ 2‖ ≤ ((p : ℝ)⁻¹) ^ 3 := by
    rw [show a (n + 1) - a n + (p : ℂ_[p]) ^ 2 =
      (a (n + 1) + (p : ℂ_[p]) ^ 2 * ((n + 1 : ℕ) : ℂ_[p])) -
        (a n + (p : ℂ_[p]) ^ 2 * (n : ℂ_[p])) by push_cast; ring, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le (h (n + 1)) (by simpa only [norm_neg] using h n))
  have hlarge : ‖(p : ℂ_[p]) ^ 2‖ < ((p : ℝ)⁻¹) ^ 2 := by
    let d := a (n + 1) - a n
    change ‖d‖ < _ at hn
    change ‖d + (p : ℂ_[p]) ^ 2‖ ≤ _ at hsmall
    rw [show (p : ℂ_[p]) ^ 2 = d + (p : ℂ_[p]) ^ 2 + (-d) by ring]
    exact (norm_add_le_max _ _).trans_lt (max_lt (hsmall.trans_lt hlt) (by simpa only [norm_neg] using hn))
  rw [norm_pow, q8] at hlarge
  exact (lt_irrefl _) hlarge

end PadicMahler

open Filter Finset Polynomial
open scoped BigOperators Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def qn (k : ℕ) : ℤ := by
  classical
  exact if k ∈ Set.range (p ^ · : ℕ → ℕ) then (-1) ^ k else 0

noncomputable def qo (x : ℂ_[p]) : ℂ_[p] :=
  ∑' j : ℕ, (-1 : ℂ_[p]) ^ (p ^ j) * x ^ (p ^ j)

noncomputable def qp (J : ℕ) : ℤ[X] :=
  ∑ j ∈ range J, monomial (p ^ j) ((-1 : ℤ) ^ (p ^ j))

theorem qq (J : ℕ) (x : ℂ_[p]) :
    (qp p J).eval₂ (Int.castRingHom ℂ_[p]) x =
      ∑ j ∈ range J, (-1 : ℂ_[p]) ^ (p ^ j) * x ^ (p ^ j) := by
  change eval₂RingHom (Int.castRingHom ℂ_[p]) x (qp p J) = _
  rw [qp, map_sum]
  simp only [coe_eval₂RingHom, eval₂_monomial, map_pow, map_neg, map_one]

theorem qr {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Tendsto (fun J => (qp p J).eval₂ (Int.castRingHom ℂ_[p]) x) atTop
      (𝓝 (qo p x)) := by
  have hs : Summable (fun j : ℕ => (-1 : ℂ_[p]) ^ (p ^ j) * x ^ (p ^ j)) := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded ?_
    intro j
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg x) hx.le (j.lt_pow_self hp.out.one_lt).le
  simpa only [qq, qo] using hs.hasSum.tendsto_sum_nat

theorem qs (x : ℂ_[p]) :
    qo p x = ∑' k : ℕ, (qn p k : ℂ_[p]) * x ^ k := by
  classical
  have hi : Function.Injective (p ^ · : ℕ → ℕ) := (pow_right_strictMono₀ hp.out.one_lt).injective
  let F : ℕ → ℂ_[p] := fun k => (qn p k : ℂ_[p]) * x ^ k
  have hs : Function.support F ⊆ Set.range (p ^ · : ℕ → ℕ) := by
    intro j hj
    by_contra hn
    have hz : qn p j = 0 := by
      unfold qn
      exact if_neg hn
    exact hj (by simp [F, hz])
  change qo p x = ∑' k, F k
  rw [← tsum_subtype_eq_of_support_subset hs, tsum_range F hi]
  unfold qo
  apply tsum_congr
  intro j
  simp [F, qn]

theorem qt {x : ℂ_[p]} (hx : ‖x‖ < 1) : ‖qo p x‖ ≤ 1 := by
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto (qr p hx)
  filter_upwards with j
  simp only [qq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i hi
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact pow_le_one₀ (norm_nonneg x) hx.le

theorem qu (n : ℕ) :
    ‖qa p n (qo p) - (n : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have hlim := qf p n
    (g := fun j x => (qp p j).eval₂ (Int.castRingHom ℂ_[p]) x)
    (f := qo p) fun ζ hζ => qr p
      (q9 p n ((mem_nthRootsFinset (pow_pos hp.out.pos n) _).1 hζ))
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto (hlim.sub_const _)
  filter_upwards [eventually_ge_atTop n] with J hJ
  classical
  simp only [qq]
  rw [qb]
  simp_rw [qc, qd]
  let a : ℤ := (∑ j ∈ range J, (-1 : ℤ) ^ (p ^ j) * q0 (p ^ n) (p ^ j)) - n
  have ha : (a : ZMod p) = 0 := by
    simp only [a, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_one,
      Int.cast_pow, Int.cast_natCast, q3]
    have hterm (j : ℕ) : (-1 : ZMod p) ^ (p ^ j) *
        (if p ^ j < p ^ n then (-1 : ZMod p) ^ (p ^ j) else 0) = if j < n then 1 else 0 := by
      by_cases hj : j < n
      · rw [if_pos hj, if_pos ((pow_lt_pow_iff_right₀ hp.out.one_lt).2 hj),
          ← mul_pow, neg_mul_neg, one_mul, one_pow]
      · rw [if_neg hj, if_neg ((pow_lt_pow_iff_right₀ hp.out.one_lt).not.2 hj), mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfilter : (range J).filter (· < n) = range n := by
      ext j
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun hj => ⟨hj.trans_le hJ, hj⟩⟩
    rw [hfilter]
    simp
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 ha
  have hn : ‖(a : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    simpa using (Padic.norm_int_le_pow_iff_dvd (p := p) a 1).2 (by simpa using hd)
  have he : ‖(a : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p])]
    change ‖(((a : ℚ_[p]) : PadicAlgCl p) : ℂ_[p])‖ ≤ _
    rwa [PadicComplex.norm_extends']
  simpa [a] using he

end PadicMahler

open Filter Finset IsUltrametricDist Polynomial
open scoped BigOperators Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def qv (k : ℕ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ k * (p : ℂ_[p]) ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ_[p])

private theorem qw : qv p 0 = (p : ℂ_[p]) ^ 2 := by
  simp [qv]

theorem qx (k : ℕ) : ‖qv p k‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
  rw [qv, mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact ql p (k + 1) (Nat.succ_ne_zero k)

noncomputable def qy (x : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, qv p k * qo p x ^ (k + 1)

theorem qz {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => qv p k * qo p x ^ (k + 1)) := by
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hr1 := qk p
  refine (summable_geometric_of_lt_one hr0 hr1).of_norm_bounded fun k => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖qv p k‖ * ‖qo p x‖ ^ (k + 1) ≤ ‖qv p k‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (qt p hx))
    _ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := qx p k
    _ ≤ ((p : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)

theorem qA (n : ℕ) :
    ‖qa p n (qy p) - (p : ℂ_[p]) ^ 2 * qa p n (qo p)‖ ≤
      ((p : ℝ)⁻¹) ^ 3 := by
  classical
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hr1 := qk p
  have hroot (ζ) (hζ : ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p])) : ‖ζ - 1‖ < 1 :=
    q9 p n ((mem_nthRootsFinset (pow_pos hp.out.pos n) _).1 hζ)
  have hlim := qf p n
    (g := fun J x => ∑ k ∈ range J, qv p k * qo p x ^ (k + 1))
    (f := qy p) (fun ζ hζ => (qz p (hroot ζ hζ)).hasSum.tendsto_sum_nat)
  apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto (hlim.sub_const _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
  rw [qb]
  simp_rw [qc]
  have h0 : 0 ∈ range J := mem_range.2 (by omega)
  have hsplit := sum_erase_add (range J)
    (fun k => qv p k * qa p n (fun x => qo p x ^ (k + 1))) h0
  rw [← hsplit, qw]
  simp only [zero_add, pow_one, add_sub_cancel_right]
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0 _)
  intro k hk
  have hk0 := (mem_erase.1 hk).1
  have hpower : ‖qa p n (fun x => qo p x ^ (k + 1))‖ ≤ 1 :=
    qg p n (k + 1) (q := qp p) (f := qo p)
      (fun ζ hζ => qr p (hroot ζ hζ))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hpower).trans
    ((qx p k).trans (pow_le_pow_of_le_one hr0 hr1.le (by omega)))

theorem qB :
    ¬ ∃ L : ℂ_[p], Tendsto (fun n =>
      (∑ ζ ∈ primitiveRoots (p ^ (n + 1)) ℂ_[p], qy p (ζ - 1)) /
        ((p ^ n : ℕ) : ℂ_[p])) atTop (𝓝 L) := by
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hr1 := qk p
  let c := (p : ℂ_[p]) ^ 2
  let B := fun n => qa p n (qy p)
  let G := fun n => qa p n (qo p)
  have hprec (n : ℕ) : ‖B n - c * (n : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ 3 := by
    rw [show B n - c * (n : ℂ_[p]) = B n - c * G n + c * (G n - (n : ℂ_[p])) by ring]
    apply (norm_add_le_max _ _).trans
    apply max_le (qA p n)
    rw [norm_mul, show ‖c‖ = ((p : ℝ)⁻¹) ^ 2 by simp [c, norm_pow, q8],
      show ((p : ℝ)⁻¹) ^ 3 = ((p : ℝ)⁻¹) ^ 2 * (p : ℝ)⁻¹ by exact pow_succ _ 2]
    exact mul_le_mul_of_nonneg_left (qu p n) (pow_nonneg hr0 _)
  have hB (n : ℕ) : ‖B n‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    rw [show B n = (B n - c * (n : ℂ_[p])) + c * (n : ℂ_[p]) by ring]
    apply (norm_add_le_max _ _).trans
    apply max_le ((hprec n).trans (pow_le_pow_of_le_one hr0 hr1.le (by decide)))
    rw [norm_mul, show ‖c‖ = ((p : ℝ)⁻¹) ^ 2 by simp [c, norm_pow, q8]]
    apply mul_le_of_le_one_right (pow_nonneg hr0 _)
    simpa using q7 p (n : ℤ)
  apply qm p
  intro n
  rw [qj]
  change ‖(p : ℂ_[p]) * B (n + 1) - B n + c * (n : ℂ_[p])‖ ≤ _
  rw [show (p : ℂ_[p]) * B (n + 1) - B n + c * (n : ℂ_[p]) =
    (p : ℂ_[p]) * B (n + 1) + -(B n - c * (n : ℂ_[p])) by ring]
  apply (norm_add_le_max _ _).trans
  apply max_le _ (by simpa only [norm_neg] using hprec n)
  rw [norm_mul, q8, pow_succ']
  exact mul_le_mul_of_nonneg_left (hB (n + 1)) hr0

end PadicMahler

open Filter Finset IsUltrametricDist Polynomial
open scoped BigOperators Topology

namespace PadicMahler

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def qC : PowerSeries ℤ_[p] :=
  1 + PowerSeries.C ((p : ℤ_[p]) ^ 2) * PowerSeries.mk (fun k => (qn p k : ℤ_[p]))

private theorem qD : qn p 0 = 0 := by
  classical
  have h : 0 ∉ Set.range (p ^ · : ℕ → ℕ) := by
    rintro ⟨k, hk⟩
    exact (pow_ne_zero _ hp.out.ne_zero) hk
  simp [qn, h]

theorem qE : (qC p).constantCoeff = 1 := by
  simp [qC, PowerSeries.constantCoeff_mk, qD]

private theorem qF (k : ℕ) : (qC p).coeff k =
    (if k = 0 then 1 else 0) + (p : ℤ_[p]) ^ 2 * (qn p k : ℤ_[p]) := by
  unfold qC
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

theorem qG (k : ℕ) : (p : ℤ_[p]) ^ 2 ∣ (qC p).coeff (k + 1) := by
  rw [qF, if_neg (Nat.succ_ne_zero k), zero_add]
  exact dvd_mul_right _ _

theorem qH {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    OMA.S_mo_356818.evaluate p (qC p) x = 1 + (p : ℂ_[p]) ^ 2 * qo p x := by
  rw [OMA.S_mo_356818.evaluate, qs, ← tsum_mul_left]
  have hcoeff (k : ℕ) : algebraMap ℚ_[p] ℂ_[p]
      (algebraMap ℤ_[p] ℚ_[p] ((qC p).coeff k)) =
        (if k = 0 then 1 else 0) + (p : ℂ_[p]) ^ 2 * (qn p k : ℂ_[p]) := by
    simp only [qF, map_add, map_mul, map_pow, map_natCast, map_intCast]
    split_ifs <;> simp
  simp_rw [hcoeff, add_mul, mul_assoc]
  have hs : Summable (fun k : ℕ => (qn p k : ℂ_[p]) * x ^ k) := by
    refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded fun k => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) (q7 p _)
  have hzero (k : ℕ) : ((if k = 0 then 1 else 0) : ℂ_[p]) * x ^ k = if k = 0 then 1 else 0 := by
    split_ifs with hk <;> simp [hk]
  have h0 : Summable (fun k : ℕ => if k = 0 then (1 : ℂ_[p]) else 0) := by
    apply (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded
    intro k
    split_ifs with hk
    · simp [hk]
    · simpa only [norm_zero] using pow_nonneg (norm_nonneg x) k
  simp_rw [hzero]
  rw [h0.tsum_add (hs.mul_left _), tsum_ite_eq]

theorem qI {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    OMA.S_mo_356818.logOneAdd p (OMA.S_mo_356818.evaluate p (qC p) x - 1) =
      qy p x := by
  rw [qH p hx, add_sub_cancel_left]
  unfold OMA.S_mo_356818.logOneAdd qy
  apply tsum_congr
  intro k
  rw [qv, mul_pow, ← pow_mul]
  ring

theorem qJ :
    ¬ ∃ L : ℂ_[p], Tendsto (OMA.S_mo_356818.primitiveAverage p (qC p)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  apply qB p
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards with n
  unfold OMA.S_mo_356818.primitiveAverage
  push_cast
  congr 1
  apply sum_congr rfl
  intro ζ hζ
  have hprim := (mem_primitiveRoots (pow_pos hp.out.pos (n + 1))).1 hζ
  exact qI p (q9 p (n + 1) hprim.pow_eq_one)

end PadicMahler

theorem OMA.solution : type_of% @OMA.S_mo_356818.main := by
  intro p hp
  refine ⟨PadicMahler.qC p, PadicMahler.qE p,
    PadicMahler.qG p, ?_, PadicMahler.qJ p⟩
  exact PowerSeries.isUnit_iff_constantCoeff.2 (by rw [PadicMahler.qE]; exact isUnit_one)
