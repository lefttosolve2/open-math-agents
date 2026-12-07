import OMAReductions.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1
import Mathlib

-- Parent proof proofs/LatinSquare.growthRateZn.R1.H1.R1.H2.lean by @frank-embleton reused below (OMA.solution renamed
-- OMA.reusedParent; its own modified copy of namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1 renamed
-- OMA.ParentCopyLSQ, since this file imports that reduction).

/-!
# Absolute minor-arc estimate for cyclic Latin squares

We strengthen the signed estimate from PR #121320 to an absolute third-moment estimate.
The spectral estimates and decomposition adapt PR #113170; the sparse and medium bounds
below are extracted from PR #121320.
-/
-- Credit: @frank-embleton, pi / gpt-6.2-astra
section

/-!
# Balanced sparse and medium characters for the minor arcs

For the unnormalized permutation Fourier transform on a cyclic group, translation of the range
annihilates every character whose coordinates have nonzero sum. Parseval and invariance under
permuting coordinates give a finite bound on any union or subset of large frequency orbits.
Their normalized cubic contribution has norm at most 1/n. The remaining two estimates concern
balanced, small-orbit characters, divided at one percent defect from a constant.

The Parseval and orbit argument follows Section 2 of Eberhard, Manners and Mrazović,
*Additive triples of bijections, or the toroidal semiqueens problem*.
https://arxiv.org/abs/1510.05987
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.ParentCopyLSQ.Estimates

end OMA.ParentCopyLSQ.Estimates

open Finset Filter
open scoped BigOperators Topology Classical

namespace OMA.ParentCopyLSQ.Estimates

theorem partitionThird {ι : Type*} [Fintype ι] (M B G S : ι → Prop)
    (w : ι → ℝ) (hz : ∀ i, ¬B i → w i=0) :
    (∑ i ∈ univ.filter M, w i) = (∑ i ∈ univ.filter (fun i => M i ∧ G i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ S i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ ¬S i), w i) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : M i <;> by_cases hb : B i <;> by_cases hg : G i <;> by_cases hs : S i <;>
    simp [hm,hb,hg,hs,hz]

end OMA.ParentCopyLSQ.Estimates

open Finset Filter OMA.ParentCopyLSQ.Estimates
open scoped BigOperators Topology Classical

namespace OMA.ParentCopyLSQ

/-- The absolute cubic mass of balanced characters between logarithmic defect and one percent defect,
after deleting the large permutation orbits. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

section Proof

end Proof

end OMA.ParentCopyLSQ

end

-- Source: .oma/OrbitAverage.lean
section

open Finset
namespace OrbitAverage
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

end OrbitAverage

end

-- Source: .oma/ProfileOrbit.lean
section

open Finset OrbitAverage
namespace ProfileOrbit
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

end ProfileOrbit

end

-- Source: .oma/Sparseval.lean
section

open Finset
namespace Sparseval

/-- A positive-radius bound directly from the support-counting identity, with no
complex integration or alternating sums. Here Q is the normalized L² mass. -/
theorem radius_bound {n m : ℕ} (hm : m ≤ n) (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) {x : ℝ} (hx : 0 ≤ x) :
    Q m * x^m * (1+x)^(n-m) ≤ Real.exp (n*x) := by
  have ht (i : ℕ) (hi : i ≤ n-m) :
      Q m * x^m * (x^i * ((n-m).choose i : ℝ)) ≤ (n*x)^(m+i) / (m+i).factorial := by
    have h := single_le_sum (f := fun k => ((n-k).choose (m+i-k) : ℝ) * Q k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hQ k)) (show m ∈ range (m+i+1) by simp)
    rw [hcount _ (by omega), Nat.add_sub_cancel_left] at h
    calc
      _ = (((n-m).choose i : ℝ) * Q m) * x^(m+i) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hx (m+i))
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = ∑ i ∈ range (n-m+1), Q m * x^m * (x^i * ((n-m).choose i : ℝ)) := by
      rw [add_comm (1:ℝ), add_pow, mul_sum]; simp
    _ ≤ ∑ i ∈ range (n-m+1), (n*x)^(m+i) / (m+i).factorial :=
      sum_le_sum fun i hi => ht _ (by simpa using hi)
    _ ≤ ∑ i ∈ range (m+(n-m+1)), (n*x)^i / i.factorial := by
      rw [sum_range_add (fun i => (n*x)^i / (i.factorial : ℝ)) m (n-m+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

/-- Optimizing the radius gives the correct square-root binomial exponential rate.
The form with x^m on the left avoids negative powers at m = 0. -/
theorem sparse_mass {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Q : ℕ → ℝ)
    (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) :
    let x := Real.sqrt ((m:ℝ)/n)
    Q m * x^m ≤ Real.exp ((m:ℝ)/2 + m*x) := by
  dsimp only
  set x := Real.sqrt ((m:ℝ)/n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hsq : x^2 * n = m := by
    rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ m/n)]; field_simp
  have hl := Real.le_log_one_add_of_nonneg hx
  have hl' : x - x^2/2 ≤ Real.log (1+x) := by
    refine le_trans ?_ hl
    apply (le_div_iff₀ (by linarith : 0 < x + 2)).mpr
    nlinarith [pow_nonneg hx 3]
  have hr := radius_bound hm Q hQ hcount hx
  have he : (1+x)^(n-m) = Real.exp (((n:ℝ)-m)*Real.log (1+x)) := by
    rw [← Nat.cast_sub hm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [he] at hr
  apply (le_div_iff₀ (Real.exp_pos _)).2 at hr
  rw [← Real.exp_sub] at hr
  refine hr.trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hm')
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (sq_nonneg x)]

end Sparseval

end

-- Source: .oma/SparsePointwise.lean
section

open Finset
open scoped BigOperators

namespace LatinSquare.SparsePointwise

variable {n : ℕ} [NeZero n]

noncomputable def coeff (s : Finset (Fin n)) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ZMod.stdAddChar (∑ i ∈ s, r i * ((π i).val : ZMod n))

theorem coeff_actual (r : Fin n → ZMod n) : coeff univ r =
    ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n)) := by
  apply Finset.sum_congr rfl; intro π _
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

def bump (r : Fin n → ZMod n) (j : Fin n) (a : ZMod n) (i : Fin n) :=
  r i + if i = j then a else 0

/-- Eberhard–Manners–Mrazović (6.1), without division. -/
theorem contraction (s : Finset (Fin n)) (r : Fin n → ZMod n) {k : Fin n}
    (hk : k ∉ s) (ha : r k ≠ 0) :
    ((n - s.card : ℕ) : ℂ) * coeff (insert k s) r =
      -(∑ j ∈ s, coeff s (bump r j (r k))) := by
  classical
  let v (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let t (π : Equiv.Perm (Fin n)) (j : Fin n) := ZMod.stdAddChar
    ((∑ i ∈ s, r i * v π i) + r k * v π j)
  let T (j : Fin n) := ∑ π : Equiv.Perm (Fin n), t π j
  have orth (π : Equiv.Perm (Fin n)) : ∑ j, t π j = 0 := by
    simp only [t, AddChar.map_add_eq_mul, ← Finset.mul_sum]
    apply mul_eq_zero_of_right
    have hv (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.natCast_zmod_val (n := n+1) i
    let e := π.trans (ZMod.finEquiv n).toEquiv
    change ∑ i, ZMod.stdAddChar (r k * ((π i).val : ZMod n)) = 0
    simp_rw [hv]
    change ∑ i, ZMod.stdAddChar (r k * e i) = 0
    rw [e.sum_comp (fun x => ZMod.stdAddChar (r k * x))]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ha)
  have zero : ∑ j, T j = 0 := by
    simp only [T]; rw [Finset.sum_comm]; simp [orth]
  have inside (j) (hj : j ∈ s) : T j = coeff s (bump r j (r k)) := by
    unfold T coeff
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold t
    apply congrArg (ZMod.stdAddChar (N := n))
    simp [bump, add_mul, Finset.sum_add_distrib, ite_mul, hj, v]
  have outside (j) (hj : j ∉ s) : T j = coeff (insert k s) r := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => (Equiv.swap k j).trans π
      invFun := fun π => (Equiv.swap k j).trans π
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
    change (∑ π, t π j) = ∑ π, ZMod.stdAddChar (∑ i ∈ insert k s, r i * v π i)
    rw [← e.sum_comp (fun π => ZMod.stdAddChar (∑ i ∈ insert k s, r i * v π i))]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_insert hk, add_comm]
    have eqi (i) (hi : i ∈ s) : v (e π) i = v π i := by
      simp [v, e, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hk) (ne_of_mem_of_not_mem hi hj)]
    rw [show (∑ i ∈ s, r i * v (e π) i) = ∑ i ∈ s, r i * v π i from
      Finset.sum_congr rfl (fun i hi => congrArg (fun x => r i * x) (eqi i hi))]
    simp [t, v, e]
  have h := Finset.sum_add_sum_compl s T
  rw [zero, Finset.sum_congr rfl inside,
    Finset.sum_congr rfl (fun j hj => outside j (mem_compl.mp hj))] at h
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin] at h
  linear_combination h

/-- Odd-order groups admit a pivot cancelling at most half the nonzero frequencies. -/
theorem pivot (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) : ∃ k ∈ s, 2 * (s.filter (fun i => r i = -r k)).card ≤ s.card := by
  classical
  let A (k : Fin n) := s.filter (fun i => r i = -r k)
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun k => (A k).card) hs
  refine ⟨k,hk,?_⟩
  change 2 * (A k).card ≤ s.card
  by_cases he : (A k).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hjs,hjk⟩ := mem_filter.mp hj
    have hneq : -r k ≠ r k := by
      intro hh
      rcases (ZMod.neg_eq_self_iff _).mp hh with hh|hh
      · exact hr k hk hh
      · obtain ⟨x,hx⟩ := hn; omega
    have hd : Disjoint (A k) (A j) := by
      apply Finset.disjoint_left.mpr
      intro i hi hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hij).2
      simp only [hjk, neg_neg] at h2
      exact hneq (h1.symm.trans h2)
    have hsub : A k ∪ A j ⊆ s := union_subset (filter_subset ..) (filter_subset ..)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hd] at hcard
    have := hmin j hjs
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem coeff_erase {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s)
    (r : Fin n → ZMod n) (h : r j = 0) : coeff s r = coeff (s.erase j) r := by
  unfold coeff
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← insert_erase hj, sum_insert (notMem_erase _ _), h, zero_mul, zero_add, erase_insert (notMem_erase _ _)]

/-- A convenient relaxed version of (6.2) for induction. -/
theorem step (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h1 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-1 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ u)
    (h2 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-2 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ w) :
    ((n:ℝ) - s.card + 1) * ‖coeff s r‖ ≤ (s.card:ℝ)*u + (s.card:ℝ)/2*w := by
  classical
  obtain ⟨k,hk,hkcard⟩ := pivot hn s hs r hr
  let t := s.erase k
  have ht : t.card = s.card - 1 := card_erase_of_mem hk
  have hc := contraction t r (k := k) (notMem_erase _ _) (hr k hk)
  rw [show insert k t = s from insert_erase hk] at hc
  have hnorm := congrArg norm hc
  simp only [norm_mul, norm_natCast, norm_neg] at hnorm
  have hcn : s.card ≤ n := by simpa using card_le_univ s
  have hspos := hs.card_pos
  have hc' : ((n-t.card:ℕ):ℝ) = (n:ℝ)-s.card+1 := by
    rw [ht, Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ s.card)]
    push_cast; ring
  rw [hc'] at hnorm
  let p (j : Fin n) := r j = -r k
  have hterm (j) (hj : j ∈ t) : ‖coeff t (bump r j (r k))‖ ≤ u + (if p j then w else 0) := by
    have hjs := (mem_erase.mp hj).2
    by_cases hp : p j
    · rw [if_pos hp, coeff_erase hj _ (by simp [bump, show r j = -r k from hp])]
      apply le_trans (h2 _ _ (by rw [card_erase_of_mem hj, ht]; omega) ?_) (by linarith)
      intro i hi
      obtain ⟨hij,hit⟩ := mem_erase.mp hi
      simpa [bump,hij] using hr i ((mem_erase.mp hit).2)
    · rw [if_neg hp, add_zero]
      apply h1 _ _ ht
      intro i hi
      by_cases hij : i=j
      · subst i; simpa [p, bump, add_eq_zero_iff_eq_neg] using hp
      · simpa [bump,hij] using hr i ((mem_erase.mp hi).2)
  have hsub : t.filter p ⊆ s.filter p := filter_subset_filter _ (erase_subset _ _)
  have hpcard := card_le_card hsub
  have hhalf : ((t.filter p).card:ℝ)*2 ≤ s.card := by
    exact_mod_cast (show (t.filter p).card*2 ≤ s.card by change 2*(s.filter p).card ≤ s.card at hkcard; omega)
  calc
    _ = _ := hnorm
    _ ≤ ∑ j ∈ t, ‖coeff t (bump r j (r k))‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ t, (u + (if p j then w else 0)) := sum_le_sum hterm
    _ = (t.card:ℝ)*u + ((t.filter p).card:ℝ)*w := by
      rw [sum_add_distrib, ← Finset.sum_filter p (fun _ => w)]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card ≤ s.card by omega)) hu)
      (mul_le_mul_of_nonneg_right (by linarith) hw)

noncomputable def B (n : ℕ) : ℕ → ℝ
  | 0 => n.factorial
  | m+1 => B n m * (17/20) * Real.sqrt (((m+1 : ℕ):ℝ)/n)

lemma B_nonneg (n m : ℕ) : 0 ≤ B n m := by
  induction m with
  | zero => simp [B]
  | succ m ih => rw [B]; positivity

private lemma numeric (N M : ℝ) (hN : 0 < N) (hm : 2 ≤ M) (hl : M*100 ≤ N)
    (small : M = 2 ∨ 3 ≤ M) :
    let x := Real.sqrt ((M-1)/N)
    let y := Real.sqrt (M/N)
    M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤
      (N-M+1)*(17/20)^2*x*y := by
  dsimp only
  let x := Real.sqrt ((M-1)/N)
  let y := Real.sqrt (M/N)
  change M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤ (N-M+1)*(17/20)^2*x*y
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have xx : x^2 = (M-1)/N := Real.sq_sqrt (div_nonneg (by linarith) hN.le)
  have yy : y^2 = M/N := Real.sq_sqrt (div_nonneg (by linarith) hN.le)
  have ysmall : y ≤ 1/10 := by
    have : y^2 ≤ 1/100 := by rw [yy]; apply (div_le_iff₀ hN).mpr; linarith
    nlinarith
  suffices goal : y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2) ≤ (99/100)*(17/20)^2*x*y by
    calc
      _ = N*(y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2)) := by rw [yy]; field_simp
      _ ≤ N*((99/100)*(17/20)^2*x*y) := mul_le_mul_of_nonneg_left goal hN.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (show N*(99/100) ≤ N-M+1 by linarith) (show 0 ≤ (17/20:ℝ)^2*x*y by positivity)
        linarith only [this]
  rcases small with he|he
  · rw [if_pos he]
    have hx' : 7/10*y ≤ x := by
      have hs : (7/10)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx' hy]
  · rw [if_neg (by linarith : M ≠ 2)]
    have hx' : 4/5*y ≤ x := by
      have hs : (4/5)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    have hxy := mul_le_mul_of_nonneg_right hx' hy
    have hxy' := mul_le_mul_of_nonneg_right ysmall (mul_nonneg hx hy)
    nlinarith only [hxy,hxy',mul_nonneg hx hy]

theorem singleton_zero (k : Fin n) (r : Fin n → ZMod n) (hr : r k ≠ 0) :
    coeff {k} r = 0 := by
  have h := contraction ∅ r (k:=k) (by simp) hr
  simpa [NeZero.ne n] using h

theorem sparse_aux (hn : Odd n) (m : ℕ) (s : Finset (Fin n)) (hs : s.card = m)
    (r : Fin n → ZMod n) (hr : ∀ i ∈ s, r i ≠ 0) (hl : m*100 ≤ n) : ‖coeff s r‖ ≤ B n m := by
  classical
  induction m using Nat.strong_induction_on generalizing s r with
  | h m ih =>
    match m with
    | 0 => obtain rfl := card_eq_zero.mp hs; simp [coeff,B,Fintype.card_perm]
    | 1 => obtain ⟨k,rfl⟩ := card_eq_one.mp hs; rw [singleton_zero k r (hr k (by simp)), norm_zero]; exact B_nonneg ..
    | k+2 =>
      let M : ℝ := (k:ℝ)+2
      let N : ℝ := n
      let x := Real.sqrt ((M-1)/N)
      let y := Real.sqrt (M/N)
      let c : ℝ := if M=2 then 0 else 1
      have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
      have hm : (s.card:ℝ) = M := by simp [hs,M]
      have hN : 0 < N := by dsimp [N]; exact_mod_cast NeZero.pos n
      have hM : M*100 ≤ N := by dsimp [N,M]; exact_mod_cast hl
      have hstep := step hn s (card_pos.mp (by omega)) r hr (c*B n (k+1)) (B n k)
        (mul_nonneg hc (B_nonneg ..)) (B_nonneg ..) (by
          intro t a ht ha
          have ht' : t.card = k+1 := by omega
          by_cases he : M=2
          · have hk : k=0 := by dsimp [M] at he; exact_mod_cast (show (k:ℝ)=0 by linarith)
            obtain ⟨i,rfl⟩ := card_eq_one.mp (show t.card=1 by omega)
            simp [c,he,singleton_zero i a (ha i (by simp))]
          · simpa [c,he] using ih (k+1) (by omega) t ht' a ha (by omega)) (by
          intro t a ht ha; exact ih k (by omega) t (by omega) a ha (by omega))
      rw [hm] at hstep
      have hnum := numeric N M hN (by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) k]) hM (by
        by_cases hk : k=0
        · left; simp [hk,M]
        · right
          dsimp [M]
          exact_mod_cast (show 3 ≤ k+2 by omega))
      change M*(c*(17/20)*x+1/2) ≤ (N-M+1)*(17/20)^2*x*y at hnum
      have b1 : B n (k+1) = B n k * (17/20) * x := by simp [B,x,M,N]; ring_nf <;> simp
      have b2 : B n (k+2) = B n (k+1) * (17/20) * y := by simp [B,y,M,N,Nat.cast_add]; ring_nf <;> simp
      have pos : 0 < N-M+1 := by linarith
      apply (le_of_mul_le_mul_left _ pos)
      calc
        (N-M+1)*‖coeff s r‖ ≤ _ := hstep
        _ = (M*(c*(17/20)*x+1/2))*B n k := by rw [b1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum (B_nonneg ..)
        _ = (N-M+1)*B n (k+2) := by rw [b2,b1]; ring

lemma B_formula (n m : ℕ) : B n m = (n.factorial:ℝ)*(17/20)^m*
    Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m) := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    rw [B, ih, pow_succ (17/20:ℝ), Nat.factorial_succ, Nat.cast_mul, pow_succ (n:ℝ)]
    have he : (((m+1:ℕ):ℝ)*m.factorial) / ((n:ℝ)^m * n) =
        ((m.factorial:ℝ)/(n:ℝ)^m)*(((m+1:ℕ):ℝ)/n) := by ring
    rw [he, Real.sqrt_mul (by positivity)]
    ring

/-- Normalized pointwise bound for the permutation Fourier coefficient, with no implicit
constant and no lower cutoff on support size. -/
theorem pointwise (hn : Odd n) (r : Fin n → ZMod n) :
    let m := (univ.filter (fun i => r i ≠ 0)).card
    m*100 ≤ n →
    ‖(∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))) /
        (n.factorial:ℂ)‖ ≤ (17/20:ℝ)^m * Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m) := by
  classical
  let s := univ.filter (fun i => r i ≠ 0)
  intro m hl
  have h := sparse_aux hn s.card s rfl r (fun i hi => (mem_filter.mp hi).2) hl
  have he : coeff univ r = coeff s r := by
    unfold coeff
    refine Finset.sum_congr rfl fun π _ => ?_
    apply congrArg (ZMod.stdAddChar (N:=n))
    exact (sum_subset (subset_univ s) (fun i _ hi => by
      have : r i = 0 := by simpa [s] using hi
      simp [this])).symm
  rw [← coeff_actual, he, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [B_formula] at h
  change _ ≤ ((17/20:ℝ)^s.card * Real.sqrt ((s.card.factorial:ℝ)/(n:ℝ)^s.card)) * n.factorial
  linarith only [h]

end LatinSquare.SparsePointwise

end

-- Source: .oma/SupportCount.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace LatinSquare.SupportCount

variable {n : ℕ} [NeZero n]

noncomputable def coeff (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

def supp (r : Fin n → ZMod n) : Finset (Fin n) := univ.filter fun i => r i ≠ 0

noncomputable def Q (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => (supp r).card = k),
    ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2

omit [NeZero n] in
private theorem card_agree (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ => ∀ i ∈ s, π i = τ i)).card = (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i ∈ s, π i = τ i)
  let S : Finset (Fin n) := sᶜ
  let rel (τ : T) : Equiv.Perm (Fin n) := τ.val.trans π.symm
  have hs (τ : T) : (rel τ).support ⊆ S := by
    intro i hi
    apply mem_compl.mpr
    intro his
    have ht := (mem_filter.mp τ.property).2 i his
    exact (Equiv.Perm.mem_support.mp hi) (by simp [rel, ← ht])
  let e : T ≃ Equiv.Perm S :=
    { toFun := fun τ => (rel τ).subtypePerm (Equiv.Perm.isInvariant_of_support_le (hs τ))
      invFun := fun σ => ⟨σ.ofSubtype.trans π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
        rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ (show i ∉ S by simpa [S] using hi)]⟩⟩
      left_inv := fun τ => by
        apply Subtype.ext
        change (Equiv.Perm.ofSubtype ((rel τ).subtypePerm _) : Equiv.Perm (Fin n)).trans π = τ.val
        rw [Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi => hs τ (Equiv.Perm.mem_support.mpr hi))]
        ext i
        simp [rel]
      right_inv := fun σ => by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        simp [rel, Equiv.Perm.subtypePerm_apply, Equiv.Perm.ofSubtype_apply_of_mem σ i.property] }
  change T.card = _
  simpa [Fintype.card_perm, S, Finset.card_compl] using Fintype.card_congr e

private theorem fixed_support (s : Finset (Fin n)) :
    ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s), ‖coeff r‖ ^ 2 =
      (n : ℝ) ^ s.card * n.factorial * (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s)
  let e : (s → ZMod n) ≃ T :=
    { toFun := fun a => ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else 0,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by
          by_contra hn
          simp [supp, hn] at hi⟩⟩
      invFun := fun r i => r.val i
      left_inv := fun a => by funext i; simp [i.property]
      right_inv := fun r => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [dif_neg hi]
          by_contra hn
          exact hi ((mem_filter.mp r.property).2 (by simpa [supp] using Ne.symm hn)) }
  let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let phase (a : s → ZMod n) (v : s → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (a i * v i)
  have hcoeff (a : s → ZMod n) : coeff (e a).val = ∑ π : Equiv.Perm (Fin n), phase a (fun i => V π i) := by
    apply sum_congr rfl
    intro π _
    change (∏ i, ZMod.stdAddChar ((e a).val i * V π i)) = ∏ i : s, ZMod.stdAddChar (a i * V π i)
    calc
      _ = ∏ i ∈ s, ZMod.stdAddChar ((e a).val i * V π i) := by
        symm
        exact Finset.prod_subset (subset_univ _) (fun i _ hi => by simp [e, hi])
      _ = ∏ i : s, ZMod.stdAddChar ((e a).val i * V π i) := (Finset.prod_coe_sort s _).symm
      _ = _ := Finset.prod_congr rfl fun i _ => by simp [e, i.property]
  have phaseSub (a v w : s → ZMod n) :
      phase a v * starRingEnd ℂ (phase a w) = phase a (fun i => v i - w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (a i*v i)*starRingEnd ℂ (ZMod.stdAddChar (a i*w i)) =
      ZMod.stdAddChar (a i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : s → ZMod n) :
      (∑ a : s → ZMod n, phase a v) = if ∀ i, v i=0 then (n:ℂ)^s.card else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have hterm (a : s → ZMod n) : coeff (e a).val * starRingEnd ℂ (coeff (e a).val) =
      ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase a (fun i => V t.1 i - V t.2 i) := by
    rw [hcoeff, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => phaseSub a (fun i => V π i) (fun i => V τ i)
  have agree (π τ : Equiv.Perm (Fin n)) : (∀ i : s, V π i - V τ i = 0) ↔ ∀ i ∈ s, π i = τ i := by
    constructor
    · intro hh i hi
      apply Fin.ext
      have val := congrArg ZMod.val (sub_eq_zero.mp (hh ⟨i, hi⟩))
      simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
    · intro hh i
      simp [V, hh i i.property]
  have hc : (∑ a : s → ZMod n, coeff (e a).val * starRingEnd ℂ (coeff (e a).val)) =
      (n:ℂ)^s.card * n.factorial * (n - s.card).factorial := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [phaseOrthogonal, agree]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_agree]
    simp [Fintype.card_perm, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
  have hr : (∑ a : s → ZMod n, ‖coeff (e a).val‖^2) =
      (n:ℝ)^s.card * n.factorial * (n - s.card).factorial := by exact_mod_cast hc
  rw [e.sum_comp (fun r => ‖coeff r.val‖^2)] at hr
  exact (Finset.sum_coe_sort T (fun r => ‖coeff r‖^2)).symm.trans hr

theorem Q_nonneg (n : ℕ) [NeZero n] (k : ℕ) : 0 ≤ Q n k := by
  unfold Q
  exact Finset.sum_nonneg fun r _ => by positivity

/-- Double-count a frequency of support size `k` once for each containing `j`-set. -/
theorem hcount (n : ℕ) [NeZero n] (j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (j + 1), ((n - k).choose (j - k) : ℝ) * Q n k =
      (n : ℝ) ^ j / j.factorial := by
  classical
  let U : Finset (Fin n → ZMod n) := univ
  let S := (univ : Finset (Fin n)).powersetCard j
  let sz (r : Fin n → ZMod n) := (supp r).card
  let c (k : ℕ) : ℝ := (n - k).choose (j - k)
  let w (r : Fin n → ZMod n) : ℝ := ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2
  calc
    _ = ∑ k ∈ range (j + 1), ∑ r ∈ U.filter (fun r => sz r = k), c (sz r) * w r := by
      apply sum_congr rfl
      intro k _
      change c k * (∑ r ∈ U.filter (fun r => sz r = k), w r) = _
      rw [mul_sum]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    _ = ∑ r ∈ U.filter (fun r => sz r ∈ range (j + 1)), c (sz r) * w r :=
      sum_fiberwise_eq_sum_filter U (range (j + 1)) sz (fun r => c (sz r) * w r)
    _ = ∑ r ∈ U, ∑ s ∈ S, if supp r ⊆ s then w r else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hr : sz r ≤ j
      · rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hr))]
        dsimp [S, c, sz]
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hr]
        simp
      · rw [if_neg (fun h => hr (Nat.le_of_lt_succ (mem_range.mp h)))]
        have he : S.filter (fun s => supp r ⊆ s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hs, hr'⟩ := mem_filter.mp hs
          exact hr ((card_le_card hr').trans (mem_powersetCard.mp hs).2.le)
        simp [he]
    _ = ∑ s ∈ S, ∑ r ∈ U.filter (fun r => supp r ⊆ s), w r := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ∑ _ ∈ S, (n : ℝ) ^ j * n.factorial * (n - j).factorial / (n.factorial : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro s hs
      simp only [w, ← sum_div, U, fixed_support, (mem_powersetCard.mp hs).2]
    _ = _ := by
      have hc : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      simp only [sum_const, S, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      calc
        _ = (n : ℝ) ^ j * ((n.choose j : ℝ) * j.factorial * (n - j).factorial) := by ring
        _ = _ := by rw [hc]

end LatinSquare.SupportCount

end

-- Source: .oma/SparseTail.lean
section

open Finset Filter
open scoped Topology

namespace SparseTail

private theorem factorial_upper {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℝ) ≤ (2 * Real.exp 1 * m)^2 * ((m : ℝ) / Real.exp 1)^m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Stirling.stirlingSeq m ≤ Real.exp 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    change Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 at h
    rw [Stirling.stirlingSeq_one] at h
    have hroot : (1 : ℝ) ≤ √2 := by
      calc
        (1 : ℝ) = √1 := by simp
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
    exact h.trans (div_le_self (Real.exp_nonneg _) hroot)
  unfold Stirling.stirlingSeq at hs
  apply (div_le_iff₀ (by positivity)).mp at hs
  refine hs.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hroot : √(2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show (0:ℝ) ≤ m by positivity)]
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hb : (1 : ℝ) ≤ 2 * Real.exp 1 * m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm1)]
  calc
    _ ≤ Real.exp 1 * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hroot (Real.exp_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2 * Real.exp 1 * (m : ℝ) by positivity)]

/-- Multiplying normalized mass by the pointwise bound leaves only a polynomial
factor and a geometric factor. The exponential parts of Stirling and the mass
bound cancel at the radius `sqrt (m/n)`. -/
theorem scalar_bound {n m : ℕ} (hm : 0 < m) (hsparse : 100 * m ≤ n)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial)
    {C U : ℝ} (hC : 0 ≤ C)
    (hU : U ≤ C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m)) :
    Q m * U ≤ (2 * Real.exp 1 * C) * (m : ℝ) * ((17/20) * Real.exp (1/10))^m := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set x := Real.sqrt ((m:ℝ)/n)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = (m:ℝ)/n := Real.sq_sqrt (by positivity)
  have hxsmall : x ≤ 1/10 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    apply (div_le_iff₀ hn').2
    have h : (100 : ℝ) * m ≤ n := by exact_mod_cast hsparse
    linarith
  let t := x^m * Real.exp (-(m:ℝ)/2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t^2 = ((m : ℝ) / Real.exp 1)^m / (n : ℝ)^m := by
    calc
      t^2 = (x^2)^m * Real.exp (-(m:ℝ)) := by
        dsimp [t]
        rw [mul_pow, ← pow_mul x, Nat.mul_comm m 2, pow_mul x, ← Real.exp_nat_mul]
        rw [show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring]
      _ = _ := by
        rw [hx2, show -(m : ℝ) = (m : ℝ) * (-1) by ring, Real.exp_nat_mul,
          Real.exp_neg, ← mul_pow, ← div_pow]
        congr 1
        ring
  have hf : Real.sqrt ((m.factorial : ℝ)/(n:ℝ)^m) ≤ (2 * Real.exp 1 * m) * t := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, ht2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (factorial_upper hm) (by positivity)
  have hmass : Q m * x^m ≤ Real.exp ((m:ℝ)/2 + m*x) :=
    Sparseval.sparse_mass hn (by omega) Q hQ hcount
  have hprod : Q m * t ≤ Real.exp ((m:ℝ)/10) := by
    calc
      _ = (Q m * x^m) * Real.exp (-(m:ℝ)/2) := by dsimp [t]; ring
      _ ≤ Real.exp ((m:ℝ)/2 + m*x) * Real.exp (-(m:ℝ)/2) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxsmall hm'.le])
  calc
    _ ≤ Q m * (C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m)) :=
      mul_le_mul_of_nonneg_left hU (hQ _)
    _ ≤ Q m * (C * (17/20)^m * ((2 * Real.exp 1 * m) * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (hQ _)
    _ = (2 * Real.exp 1 * C * (m : ℝ) * (17/20)^m) * (Q m * t) := by ring
    _ ≤ (2 * Real.exp 1 * C * (m : ℝ) * (17/20)^m) * Real.exp ((m:ℝ)/10) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf

/-- Base two logarithms give a suitable moving lower cutoff. -/
theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- The sparse portion above any diverging cutoff contributes a vanishing
normalized mass. Bounds are needed only eventually, allowing restriction to odd
orders or hypotheses that hold only once the order is large. -/
theorem sparse_tail_tendsto {l : Filter ℕ} {L : ℕ → ℕ} (hL : Tendsto L l atTop)
    (s : ℕ → Finset ℕ) (Q U : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdata : ∀ᶠ n in l,
      (∀ k, 0 ≤ Q n k) ∧
      (∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q n k =
        (n : ℝ)^j / j.factorial) ∧
      (∀ m ∈ s n, L n ≤ m ∧ 0 < m ∧ 100*m ≤ n ∧ 0 ≤ U n m ∧
        U n m ≤ C * (17/20)^m * Real.sqrt ((m.factorial : ℝ) / (n : ℝ)^m))) :
    Tendsto (fun n => ∑ m ∈ s n, Q n m * U n m) l (𝓝 0) := by
  let r : ℝ := (17/20) * Real.exp (1/10)
  let g (m : ℕ) : ℝ := (2 * Real.exp 1 * C) * ((m : ℝ) * r^m)
  have hg0 (m : ℕ) : 0 ≤ g m := by dsimp [g, r]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/10) (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hg : Summable g := by
    apply Summable.mul_left
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have hgt := (tendsto_sum_nat_add g).comp hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt
  · filter_upwards [hdata] with n ⟨hQ, _, hs⟩
    exact sum_nonneg fun m hm => mul_nonneg (hQ m) (hs m hm).2.2.2.1
  · filter_upwards [hdata] with n ⟨hQ, hc, hs⟩
    calc
      _ ≤ ∑ m ∈ s n, g m := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨_, hmpos, hmn, _, hU⟩ := hs m hm
        simpa only [g, r, ← mul_assoc] using scalar_bound hmpos hmn (Q n) hQ hc hC hU
      _ = ∑ k ∈ (s n).image (fun m => m - L n), g (k + L n) := by
        rw [sum_image (f := fun k => g (k + L n)) (fun a ha b hb hab => by
          have hla := (hs a (Finset.mem_coe.mp ha)).1
          have hlb := (hs b (Finset.mem_coe.mp hb)).1
          omega)]
        exact sum_congr rfl fun m hm => by rw [Nat.sub_add_cancel (hs m hm).1]
      _ ≤ _ := (hg.comp_injective (fun a b hab => by omega)).sum_le_tsum _ (fun k _ => hg0 _)

end SparseTail

end

-- Source: .oma/SparseActual.lean
section

open Finset Filter
open scoped BigOperators Topology

namespace LatinSquare.SparseActual

open SupportCount
variable {n : ℕ} [NeZero n]

/-- Translating every frequency by a constant changes the Fourier coefficient only by
an overall unit phase. -/
theorem norm_shift (r : Fin n → ZMod n) (c : ZMod n) :
    ‖coeff (fun i => r i + c)‖ = ‖coeff r‖ := by
  let g (i : Fin n) := ZMod.stdAddChar (c * (i.val : ZMod n))
  have hg : ‖∏ i, g i‖ = 1 := by simp [g, ZMod.stdAddChar_apply, Circle.norm_coe]
  unfold coeff
  simp_rw [add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]
  have hπ (π : Equiv.Perm (Fin n)) : (∏ i, ZMod.stdAddChar (c * ((π i).val : ZMod n))) = ∏ i, g i := Equiv.prod_comp π g
  simp_rw [hπ, ← sum_mul, norm_mul, hg, mul_one]

noncomputable def U (n m : ℕ) : ℝ := (17/20:ℝ)^m * Real.sqrt ((m.factorial:ℝ)/(n:ℝ)^m)

def sizes (n : ℕ) := Icc (Nat.log 2 n + 1) (n/100)

private noncomputable def weight (r : Fin n → ZMod n) := (‖coeff r‖ / (n.factorial:ℝ))^3

private def defect (r : Fin n → ZMod n) (c : ZMod n) := (univ.filter (fun i => r i ≠ c)).card

private theorem one_center (c : ZMod n) :
    (∑ r ∈ univ.filter (fun r => defect r c ∈ sizes n), weight r) =
      ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let e := Equiv.addRight (fun _ : Fin n => c)
  have hdef (r : Fin n → ZMod n) : defect (e r) c = (supp r).card := by
    simp [e,defect,supp]
  have hw (r : Fin n → ZMod n) : weight (e r) = weight r := by
    unfold weight; rw [show e r = (fun i => r i + c) from rfl, norm_shift]
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e (fun r => if defect r c ∈ sizes n then weight r else 0)]
  simp only [hdef, hw]

/-- Cover by the possible centers (without requiring uniqueness), gaining just the factor
`n` from the diagonal translation orbit. -/
private theorem all_centers (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, ∃ c, defect r c ∈ sizes n) :
    ∑ r ∈ S, weight r ≤ (n:ℝ) * ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let w (c : ZMod n) (r : Fin n → ZMod n) := if defect r c ∈ sizes n then weight r else 0
  have hp (c) (r) : 0 ≤ w c r := by dsimp [w,weight]; split <;> positivity
  calc
    _ ≤ ∑ r ∈ S, ∑ c, w c r := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨c,hc⟩ := hs r hr
      calc
        _ = w c r := (if_pos hc).symm
        _ ≤ _ := single_le_sum (fun i _ => hp i r) (mem_univ c)
    _ ≤ ∑ r, ∑ c, w c r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => sum_nonneg (fun c _ => hp c r))
    _ = ∑ c : ZMod n, ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      simpa only [sum_filter, w] using one_center c
    _ = _ := by simp [nsmul_eq_mul, ZMod.card]

theorem finite_bound (hn : Odd n) (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
      ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100) :
    (∑ r ∈ S, ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ ∑ m ∈ sizes n, Q n m * U n m := by
  classical
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hc := all_centers S (by
    intro r hr
    obtain ⟨hlo,c,hhi⟩ := hs r hr
    exact ⟨c,mem_Icc.mpr ⟨by have h := not_le.mp (fun h => hlo ⟨c,h⟩); exact h,hhi⟩⟩)
  have hmass : (∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r) ≤
      ∑ m ∈ sizes n, Q n m * U n m := by
    rw [← sum_fiberwise_eq_sum_filter univ (sizes n) (fun r : Fin n → ZMod n => (supp r).card) weight]
    refine sum_le_sum fun m hm => ?_
    unfold Q
    rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    have hsupp := (mem_filter.mp hr).2
    have hhi := (mem_Icc.mp hm).2
    have hle : m*100 ≤ n := by omega
    have hu := SparsePointwise.pointwise hn r (by change (supp r).card*100 ≤ n; rwa [hsupp])
    change ‖coeff r / (n.factorial:ℂ)‖ ≤ U n (supp r).card at hu
    rw [hsupp, norm_div, Complex.norm_natCast] at hu
    calc
      _ = (‖coeff r‖^2/(n.factorial:ℝ)^2) * (‖coeff r‖/(n.factorial:ℝ)) := by unfold weight; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  calc
    _ = (∑ r ∈ S, weight r) / n := by simp only [weight, div_pow, ← sum_div]; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hmass hp.le))

private noncomputable def Q' (n m : ℕ) : ℝ := if h : n=0 then 0 else
  haveI : NeZero n := ⟨h⟩
  Q n m

private theorem Q'_eq (n m : ℕ) [NeZero n] : Q' n m = Q n m := by simp [Q', NeZero.ne n]

private theorem tail : Tendsto (fun n => ∑ m ∈ sizes n, Q' n m * U n m) atTop (𝓝 0) := by
  apply SparseTail.sparse_tail_tendsto SparseTail.tendsto_log_two (sizes) Q' U (C:=1) (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  haveI : NeZero n := ⟨by omega⟩
  simp only [Q'_eq]
  refine ⟨Q_nonneg n, hcount n, ?_⟩
  intro m hm
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold U; positivity
  · simp [U]

/-- The absolute cubic sum over *any* subset of the near-constant minor arcs vanishes
on the exact `n (n!)³` normalization. In particular one may impose the balance and
small-orbit filters without needing to prove that they are preserved by our cover. -/
theorem actual_tendsto (S : (k : ℕ) → Finset (Fin (2*k+1) → ZMod (2*k+1)))
    (hs : ∀ k r, r ∈ S k →
      (¬ ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1)) ∧
      ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100) :
    Tendsto (fun k => (∑ r ∈ S k, ‖coeff r‖^3)/(((2*k+1:ℕ):ℝ)*((2*k+1).factorial:ℝ)^3))
      atTop (𝓝 0) := by
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) (tail.comp oddTop)
  simpa only [Function.comp_apply, Q'_eq] using finite_bound (n:=2*k+1) ⟨k,by omega⟩ (S k) (hs k)

open scoped Classical in
/-- The exact `H1` statement (with balanced characters and small orbits). -/
theorem sparse_minor :
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  apply actual_tendsto
  intro k r hr
  obtain ⟨hm,_,_,hn⟩ := (mem_filter.mp hr).2
  exact ⟨hm,hn⟩

end LatinSquare.SparseActual

end

-- Source: .oma/ProfileCount.lean
section

open scoped BigOperators
open Finset Filter

namespace LatinSquare

noncomputable def profileOrbit {n : ℕ} (f : Fin n → Fin (n + 1)) : ℝ :=
  (n.factorial : ℝ) / ∏ i, (Nat.factorial (f i : ℕ) : ℝ)

/-- The finite set of profiles whose permutation orbit has size at most `exp (10*n)`. -/
noncomputable def smallFrequencyProfiles (n : ℕ) : Finset (Fin n → Fin (n + 1)) := by
  classical
  exact univ.filter fun f => (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ))

@[simp] theorem mem_smallFrequencyProfiles {n : ℕ} {f : Fin n → Fin (n + 1)} :
    f ∈ smallFrequencyProfiles n ↔
      (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ Real.exp (10 * (n : ℝ)) := by
  classical
  simp [smallFrequencyProfiles]

end LatinSquare

end

-- Source: .oma/MediumFourier.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace MediumFourier

end MediumFourier

end

-- Source: .oma/EntropyStirling.lean
section

open Finset
open scoped BigOperators

namespace EntropyStirling

end EntropyStirling

end

-- Source: .oma/MediumActual.lean
section

open Finset Filter OrbitAverage LatinSquare
open scoped BigOperators Topology Classical

namespace MediumActual

noncomputable section

private abbrev Frequency (n : ℕ) := Fin n → ZMod n

private def coeff {n : ℕ} [NeZero n] (r : Frequency n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val : ZMod n))

private def orbit {n : ℕ} (r : Frequency n) : Finset (Frequency n) :=
  univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ

end

end MediumActual

end

-- Sparse support-counting identity: Eberhard–Manners–Mrazović, §5.
-- uses note #477253

-- Step LatinSquare.growthRateZn.R1.H1.R1.H2.R1.H1 (reduction by @peters): the parent proof above proves exactly this hypothesis as LatinSquare.SparseActual.sparse_minor
-- (its argument for H1 of its own copy of this reduction's main, renamed OMA.ParentCopyLSQ here).
theorem OMA.solution : OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.H1 := LatinSquare.SparseActual.sparse_minor
