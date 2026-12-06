import FormalConjectures.ErdosProblems.«653»
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Interval.Finset.Fin

section
/-!
The midpoint arrays and encoding by masks are adapted from the construction of
Liam Kruer and Jensen Kohlmeyer, submitted as gus on Conjectures.io.
https://conjectures.io/results/257ce6dd-e3e5-4169-9d7e-2811092977ca/solution

The geometric part computes affine adjustments using full periods of integer
division and implements the remaining adjustments with finite dictionaries on
three projections. This reduction also constructs the coarse degrees, proves
disjointness and projection separation using private inert-prime residues, and
converts bin overflow to integer corrections.
-/

open Finset Filter EuclideanGeometry Polynomial
open scoped BigOperators EuclideanGeometry Polynomial Topology

namespace OMA.R_Erdos653_erdos_653_R2

private def planePoint (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

private theorem point_eq_of_coords {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem sqDist_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

private noncomputable def move (s T : ℝ) (a : ℝ²) : ℝ² :=
  planePoint (a 0 + s * T) (a 1 + s * T ^ 2)

private noncomputable def distancePoly (s : ℝ) (p a : ℝ²) : ℝ[X] :=
  X ^ 4 + C (1 + 2 * s * (a 1 - p 1)) * X ^ 2 + C (2 * s * (a 0 - p 0)) * X +
    C ((a 0 - p 0) ^ 2 + (a 1 - p 1) ^ 2)

private theorem eval_distancePoly (s T : ℝ) (p a : ℝ²) (hs : s ^ 2 = 1) :
    (distancePoly s p a).eval T = dist (move s T a) p ^ 2 := by
  rw [sqDist_coords]
  simp [distancePoly, move]
  linear_combination -(T ^ 4 + T ^ 2) * hs

private theorem distancePoly_injective (s : ℝ) (hs : s ≠ 0) (p : ℝ²) :
    Function.Injective (distancePoly s p) := by
  intro a b h
  have h0 := congrArg (fun f : ℝ[X] => f.coeff 1) h
  have h1 := congrArg (fun f : ℝ[X] => f.coeff 2) h
  norm_num only [distancePoly, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, ite_true, ite_false] at h0 h1
  apply point_eq_of_coords
  · exact mul_left_cancel₀ hs (by linarith only [h0])
  · exact mul_left_cancel₀ hs (by linarith only [h1])

private theorem opposite_eq_iff (p a b : ℝ²) :
    distancePoly 1 p a = distancePoly (-1) p b ↔ b = p + p - a := by
  constructor
  · intro h
    have h0 := congrArg (fun f : ℝ[X] => f.coeff 1) h
    have h1 := congrArg (fun f : ℝ[X] => f.coeff 2) h
    norm_num only [distancePoly, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, ite_true, ite_false] at h0 h1
    apply point_eq_of_coords
    · change b 0 = p 0 + p 0 - a 0
      linarith
    · change b 1 = p 1 + p 1 - a 1
      linarith
  · rintro rfl
    have h0 : (p + p - a) 0 - p 0 = -(a 0 - p 0) := by
      change p 0 + p 0 - a 0 - p 0 = _
      ring
    have h1 : (p + p - a) 1 - p 1 = -(a 1 - p 1) := by
      change p 1 + p 1 - a 1 - p 1 = _
      ring
    unfold distancePoly
    rw [h0, h1]
    ring_nf

private theorem distancePoly_ne_constant (s : ℝ) (p a : ℝ²) (r : ℝ) :
    distancePoly s p a ≠ C r := by
  intro h
  have hh := congrArg (fun f : ℝ[X] => f.coeff 4) h
  norm_num only [distancePoly, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, ite_true, ite_false] at hh

private theorem eventually_eval_imp_eq (f g : ℝ[X]) :
    ∀ᶠ t : ℝ in atTop, f.eval t = g.eval t → f = g := by
  by_cases h : f = g
  · exact Eventually.of_forall fun _ _ => h
  · obtain ⟨m, hm⟩ := (f - g).exists_max_root (sub_ne_zero.mpr h)
    filter_upwards [eventually_gt_atTop m] with t ht he
    exact (not_le_of_gt ht (hm t (by simp [Polynomial.IsRoot, he]))).elim

private noncomputable def oldPolys (P : Finset ℝ²) (p : ℝ²) : Finset ℝ[X] := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  exact (P.erase p).image fun q => C (dist q p ^ 2)

private noncomputable def matched (A B : Finset ℝ²) (p : ℝ²) : Finset ℝ² := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  exact A.filter fun a => p + p - a ∈ B

private theorem card_oldPolys (P : Finset ℝ²) (p : ℝ²) :
    (oldPolys P p).card = distinctDistancesFrom P p := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  unfold oldPolys distinctDistancesFrom
  change ((P.erase p).image ((fun x : ℝ => C (x ^ 2)) ∘ (fun q => dist q p))).card = _
  rw [← Finset.image_image]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hh := Polynomial.C_injective he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).elim id (fun he' =>
    by linarith [dist_nonneg (x := u) (y := p), dist_nonneg (x := v) (y := p)])

private theorem extend_by_midpoints (P A B : Finset ℝ²) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧ Q.card ≤ P.card + A.card + B.card ∧
      ∀ p ∈ P, (distinctDistancesFrom Q p : ℤ) =
        distinctDistancesFrom P p + A.card + B.card -
          (matched A B p).card := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  let polynomials : Finset ℝ[X] :=
    P.biUnion fun p => (P.image fun q => C (dist q p ^ 2)) ∪
        (A.image (distancePoly 1 p) ∪ B.image (distancePoly (-1) p))
  have hAvoid : ∀ᶠ t : ℝ in atTop,
      ∀ f ∈ polynomials, ∀ g ∈ polynomials, f.eval t = g.eval t → f = g :=
    (eventually_all_finset _).2 fun f _ =>
      (eventually_all_finset _).2 fun g _ => eventually_eval_imp_eq f g
  obtain ⟨t, ht⟩ := hAvoid.exists
  let A' := A.image (move 1 t)
  let B' := B.image (move (-1) t)
  let Q := (P ∪ A') ∪ B'
  have hPQ' : P ⊆ P ∪ A' := Finset.subset_union_left
  have hPQ : P ⊆ Q := hPQ'.trans Finset.subset_union_left
  refine ⟨Q, hPQ, ?_, ?_⟩
  · dsimp [Q]
    exact (Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add_right Finset.card_image_le _))
        Finset.card_image_le)
  · intro p hp
    let PA := A.image (distancePoly 1 p)
    let PB := B.image (distancePoly (-1) p)
    let R := oldPolys P p ∪ (PA ∪ PB)
    have hconst (q) (hq : q ∈ P) : C (dist q p ^ 2) ∈ polynomials :=
      Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)⟩
    have ha (f) (hf : f ∈ PA) : f ∈ polynomials :=
      Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ (Finset.mem_union_left _ hf)⟩
    have hb (f) (hf : f ∈ PB) : f ∈ polynomials :=
      Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ (Finset.mem_union_right _ hf)⟩
    have hR : R ⊆ polynomials := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
        exact hconst q (Finset.mem_erase.mp hq).2
      · exact (Finset.mem_union.mp hf).elim (ha f) (hb f)
    have hpA : p ∉ A' := by
      intro h
      obtain ⟨a, hA, he⟩ := Finset.mem_image.mp h
      apply distancePoly_ne_constant 1 p a (dist p p ^ 2)
      apply ht _ (ha _ (Finset.mem_image_of_mem _ hA)) _ (hconst _ hp)
      rw [eval_distancePoly _ _ _ _ (by norm_num), he, eval_C]
    have hpB : p ∉ B' := by
      intro h
      obtain ⟨b, hB, he⟩ := Finset.mem_image.mp h
      apply distancePoly_ne_constant (-1) p b (dist p p ^ 2)
      apply ht _ (hb _ (Finset.mem_image_of_mem _ hB)) _ (hconst _ hp)
      rw [eval_distancePoly _ _ _ _ (by norm_num), he, eval_C]
    have hcount : distinctDistancesFrom Q p = R.card := by
      have hsq : Set.InjOn (fun x : ℝ => x ^ 2)
          ↑((Q.erase p).image (fun q => dist q p)) := by
        intro x hx y hy hh
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).elim id
          (fun h => by linarith [dist_nonneg (x := u) (y := p), dist_nonneg (x := v) (y := p)])
      rw [← Finset.card_image_of_injOn (fun f hf g hg h => ht f (hR hf) g (hR hg) h :
        Set.InjOn (fun f : ℝ[X] => f.eval t) (R : Set ℝ[X]))]
      change ((Q.erase p).image (fun q => dist q p)).card = _
      rw [← Finset.card_image_of_injOn hsq, Finset.image_image]
      congr 1
      have hA'image : A'.image (fun q => dist q p ^ 2) = PA.image (fun f => f.eval t) := by
        rw [Finset.image_image, Finset.image_image]
        apply Finset.image_congr
        intro a _
        exact (eval_distancePoly _ _ _ _ (by norm_num)).symm
      have hB'image : B'.image (fun q => dist q p ^ 2) = PB.image (fun f => f.eval t) := by
        rw [Finset.image_image, Finset.image_image]
        apply Finset.image_congr
        intro a _
        exact (eval_distancePoly _ _ _ _ (by norm_num)).symm
      have hErase : Q.erase p = (P.erase p ∪ A') ∪ B' := by
        change ((P ∪ A') ∪ B').erase p = _
        rw [Finset.erase_union_distrib, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem hpA, Finset.erase_eq_of_notMem hpB]
      have hOld : (oldPolys P p).image (fun f => f.eval t) =
          (P.erase p).image (fun q => dist q p ^ 2) := by
        rw [oldPolys, Finset.image_image]
        simp only [Function.comp_def, Polynomial.eval_C]
      change (Q.erase p).image (fun q => dist q p ^ 2) =
        (oldPolys P p ∪ (PA ∪ PB)).image (fun f => f.eval t)
      rw [hErase, Finset.image_union, Finset.image_union, hA'image, hB'image,
        Finset.image_union, Finset.image_union, hOld, Finset.union_assoc]
    have hdisj : Disjoint (oldPolys P p) (PA ∪ PB) := by
      refine Finset.disjoint_left.mpr ?_
      intro f hf hfg
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
      rcases Finset.mem_union.mp hfg with hg | hg
      · obtain ⟨a, hma, he⟩ := Finset.mem_image.mp hg
        exact distancePoly_ne_constant _ _ _ _ he
      · obtain ⟨b, hmb, he⟩ := Finset.mem_image.mp hg
        exact distancePoly_ne_constant _ _ _ _ he
    have hinter : PA ∩ PB = (matched A B p).image (distancePoly 1 p) := by
      unfold matched
      ext f
      constructor
      · intro hf
        obtain ⟨hfa, hfb⟩ := Finset.mem_inter.mp hf
        obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp hfa
        obtain ⟨b, hmb, he⟩ := Finset.mem_image.mp hfb
        have hb' := (opposite_eq_iff _ _ _).mp he.symm
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hma, hb' ▸ hmb⟩)
      · intro hf
        obtain ⟨a, hma, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨haA, haB⟩ := Finset.mem_filter.mp hma
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haA,
          Finset.mem_image.mpr ⟨_, haB, ((opposite_eq_iff _ _ _).mpr rfl).symm⟩⟩
    have hcard := Finset.card_union_add_card_inter PA PB
    rw [hinter, Finset.card_image_of_injective _ (distancePoly_injective 1 one_ne_zero p)] at hcard
    have hca : PA.card = A.card := Finset.card_image_of_injective _ (distancePoly_injective 1 one_ne_zero p)
    have hcb : PB.card = B.card := Finset.card_image_of_injective _ (distancePoly_injective (-1) (by norm_num) p)
    rw [hca, hcb] at hcard
    rw [hcount, show R.card = (oldPolys P p).card + (PA ∪ PB).card from
      Finset.card_union_of_disjoint hdisj, card_oldPolys]
    omega

private def rowSum (L : ℕ) (k : ℤ) (y : ℕ) : ℤ :=
  ∑ r ∈ range L, (k * ((y : ℤ) - r)) / (L : ℤ)

private theorem rowSum_succ {L : ℕ} (hL : 0 < L) (k : ℤ) (y : ℕ) :
    rowSum L k (y + 1) = rowSum L k y + k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  unfold rowSum
  rw [sum_range_succ', sum_range_succ]
  simp only [Nat.cast_succ, Nat.cast_zero, sub_zero]
  have hmid : (∑ r ∈ range m, k * ((y : ℤ) + 1 - ((r : ℤ) + 1)) / ((m : ℤ) + 1)) =
      ∑ r ∈ range m, k * ((y : ℤ) - r) / ((m : ℤ) + 1) := by
    apply sum_congr rfl
    intro r _
    congr 2
    ring
  have hend : k * ((y : ℤ) + 1) / ((m : ℤ) + 1) =
      k * ((y : ℤ) - m) / ((m : ℤ) + 1) + k := by
    rw [show k * ((y : ℤ) + 1) =
      k * ((y : ℤ) - m) + k * ((m : ℤ) + 1) by ring,
      Int.add_mul_ediv_right _ _ (by positivity)]
  rw [hmid, hend]
  ring

private theorem rowSum_eq {L : ℕ} (hL : 0 < L) (k : ℤ) (y : ℕ) :
    rowSum L k y = rowSum L k 0 + k * y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [rowSum_succ hL, ih]
    push_cast
    ring

private def skewLeft (L : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(4 * (L : ℤ))) (4 * (L : ℤ))).product (Ico 0 (L : ℤ))

private def skewRight (L : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (1 - (L : ℤ)) ((L : ℤ) - 1)).biUnion fun h =>
    (Icc (-(6 * (L : ℤ))) (k * h / (L : ℤ))).image fun j => (j, h)

private def midpointMatches (A B : Finset (ℤ × ℤ)) (x y : ℕ) : Finset (ℤ × ℤ) :=
  A.filter fun a => ((x : ℤ) - a.1, (y : ℤ) - a.2) ∈ B

private theorem midpointMatches_card {L x y : ℕ} (hx : x < L) (hy : y < L) {k : ℤ}
    (hk : |k| ≤ (L : ℤ)) :
    ((midpointMatches (skewLeft L) (skewRight L k) x y).card : ℤ) =
      4 * (L : ℤ) ^ 2 + L + rowSum L k 0 - (L : ℤ) * x + k * y := by
  have hL : 0 < L := Nat.zero_lt_of_lt hx
  have hLz : 0 < (L : ℤ) := by exact_mod_cast hL
  have hxz : (x : ℤ) < (L : ℤ) := by exact_mod_cast hx
  have hyz : (y : ℤ) < (L : ℤ) := by exact_mod_cast hy
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hx0 : (0 : ℤ) ≤ x := by positivity
  let upper (r : ℕ) : ℤ := k * ((y : ℤ) - r) / (L : ℤ)
  have hup (r : ℕ) (hr : r < L) : -(L : ℤ) ≤ upper r ∧ upper r ≤ L := by
    have hrz : (r : ℤ) < (L : ℤ) := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hmul : |k * ((y : ℤ) - r)| ≤ (L : ℤ) * L := by
      rw [abs_mul]
      apply mul_le_mul hk (abs_le.mpr (by omega)) (abs_nonneg _) (by positivity)
    rcases abs_le.mp hmul with ⟨hlo, hhi⟩
    exact ⟨Int.le_ediv_of_mul_le hLz (by simpa only [neg_mul] using hlo),
      Int.ediv_le_of_le_mul hLz hhi⟩
  let I := (range L).sigma fun r => Icc ((x : ℤ) - upper r) (4 * (L : ℤ))
  let emb : (Σ _ : ℕ, ℤ) ↪ ℤ × ℤ :=
    ⟨fun a => (a.2, a.1), by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      have hac : a = c := by
        have hh : (a : ℤ) = c := congrArg Prod.snd h
        exact_mod_cast hh
      subst c
      have hbd : b = d := congrArg Prod.fst h
      subst d
      rfl⟩
  have hI : I.map emb = midpointMatches (skewLeft L) (skewRight L k) x y := by
    ext p
    rcases p with ⟨a, b⟩
    change (a, b) ∈ I.map emb ↔ (a, b) ∈ (skewLeft L).filter _
    rw [Finset.mem_filter]
    change (a, b) ∈ I.map emb ↔ (a, b) ∈ skewLeft L ∧
      ((x : ℤ) - a, (y : ℤ) - b) ∈ skewRight L k
    have hleft : (a,b) ∈ skewLeft L ↔
        (-(4 * (L : ℤ)) ≤ a ∧ a ≤ 4 * (L : ℤ)) ∧ (0 ≤ b ∧ b < L) := by
      unfold skewLeft
      exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Ico)
    rw [hleft]
    simp only [I, skewRight, Finset.mem_map, mem_sigma,
      mem_range, mem_Icc, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨r, v⟩, ⟨hr, hlo, hhi⟩, he⟩
      change (v, (r : ℤ)) = (a, b) at he
      have ha : a = v := (congrArg Prod.fst he).symm
      have hb : b = (r : ℤ) := (congrArg Prod.snd he).symm
      subst a
      subst b
      have hrz : (r : ℤ) < (L : ℤ) := by exact_mod_cast hr
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hh := hup r hr
      change v ≤ 4 * (L : ℤ) at hhi
      change (x : ℤ) - k * ((y : ℤ) - r) / (L : ℤ) ≤ v at hlo
      exact ⟨⟨⟨by dsimp [upper] at hh; omega, hhi⟩, hr0, hrz⟩,
        (y : ℤ) - r, ⟨by omega, by omega⟩, (x : ℤ) - v, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨⟨⟨halo, hahi⟩, hb0, hbL⟩, h, hh, j, hj, hpair⟩
      have hrz : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
      have hr : b.toNat < L := by exact_mod_cast (hrz ▸ hbL)
      have hfst : j = (x : ℤ) - a := congrArg Prod.fst hpair
      have hsnd : h = (y : ℤ) - b := congrArg Prod.snd hpair
      subst j
      subst h
      refine ⟨⟨b.toNat, a⟩, ⟨hr, ?_, hahi⟩, ?_⟩
      · dsimp [upper]
        rw [hrz]
        omega
      · change (a, ((b.toNat : ℕ) : ℤ)) = (a, b)
        rw [hrz]
  rw [← hI, card_map]
  simp only [I, card_sigma, Nat.cast_sum]
  calc
    ∑ r ∈ range L, ((Icc ((x : ℤ) - upper r) (4 * (L : ℤ))).card : ℤ) =
        ∑ r ∈ range L, (4 * (L : ℤ) + 1 - ((x : ℤ) - upper r)) := by
      apply sum_congr rfl
      intro r hr
      have hh := hup r (mem_range.mp hr)
      exact Int.card_Icc_of_le _ _ (by omega)
    _ = 4 * (L : ℤ) ^ 2 + L + rowSum L k 0 - (L : ℤ) * x + k * y := by
      have hterm (r : ℕ) : 4 * (L : ℤ) + 1 - ((x : ℤ) - upper r) =
          (4 * (L : ℤ) + 1 - x) + upper r := by ring
      simp only [hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      change (L : ℤ) * (4 * L + 1 - x) + rowSum L k y = _
      rw [rowSum_eq hL]
      ring

private def intPoint (v : ℤ × ℤ) : ℝ² := planePoint v.1 v.2

private theorem intPoint_injective : Function.Injective intPoint := by
  intro u v h
  apply Prod.ext
  · have hh : (u.1 : ℝ) = v.1 := congrArg (fun p : ℝ² => p 0) h
    exact_mod_cast hh
  · have hh : (u.2 : ℝ) = v.2 := congrArg (fun p : ℝ² => p 1) h
    exact_mod_cast hh

private theorem intPoint_add (u v : ℤ × ℤ) :
    intPoint (u + v) = intPoint u + intPoint v := by
  apply point_eq_of_coords <;> simp [intPoint, PiLp.add_apply]

private theorem intPoint_sub (u v : ℤ × ℤ) :
    intPoint (u - v) = intPoint u - intPoint v := by
  apply point_eq_of_coords <;> simp [intPoint, PiLp.sub_apply]

private def gridPoint (swap : Bool) (v : ℤ × ℤ) : ℝ² :=
  intPoint (if swap then v.swap else v)

private theorem gridPoint_injective (swap : Bool) : Function.Injective (gridPoint swap) := by
  cases swap
  · exact intPoint_injective
  · intro u v h
    exact Prod.swap_injective (intPoint_injective h)

private theorem gridPoint_sub (swap : Bool) (u v : ℤ × ℤ) :
    gridPoint swap (u - v) = gridPoint swap u - gridPoint swap v := by
  cases swap
  · exact intPoint_sub u v
  · exact intPoint_sub u.swap v.swap

private def Separated {t : ℕ} (r c : Fin t → ℝ²) : Prop :=
  ∀ i j i' j' (v : ℤ × ℤ), r i + c j - (r i' + c j') = intPoint v →
    i = i' ∧ j = j'

private noncomputable def tagged {t : ℕ} (r : Fin t → ℝ²) (swap : Bool)
    (A : Finset (ℤ × ℤ)) : Finset ℝ² := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  exact (univ.product A).image (fun u => r u.1 + gridPoint swap u.2)

private theorem tagged_card_le {t : ℕ} (r : Fin t → ℝ²) (swap : Bool)
    (A : Finset (ℤ × ℤ)) : (tagged r swap A).card ≤ t * A.card := by
  let : DecidableEq ℝ² := Classical.decEq _
  exact Finset.card_image_le.trans_eq (by
    change (Finset.univ ×ˢ A).card = _
    rw [Finset.card_product]
    simp)

private theorem taggedMatches {t : ℕ} (r c : Fin t → ℝ²) (hsep : Separated r c)
    (swap : Bool) (A B : Finset (ℤ × ℤ)) (p : ℝ²) (i j : Fin t) (x y : ℕ)
    (hp : p + p = r i + c j + gridPoint swap (x, y)) :
    (matched (tagged r swap A) (tagged c swap B) p).card =
      (midpointMatches A B x y).card := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  let f (a : ℤ × ℤ) := r i + gridPoint swap a
  have hf : Function.Injective f := fun _ _ h =>
    gridPoint_injective swap (add_left_cancel h)
  have mem_tag {s : Fin t → ℝ²} {D : Finset (ℤ × ℤ)} {q : ℝ²} :
      q ∈ tagged s swap D ↔ ∃ i : Fin t, ∃ a ∈ D, s i + gridPoint swap a = q := by
    unfold tagged
    constructor
    · intro h
      obtain ⟨⟨i, a⟩, hia, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i, a, (Finset.mem_product.mp hia).2, rfl⟩
    · rintro ⟨i, a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨(i, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hpair (a b : ℤ × ℤ) (i' j' : Fin t)
      (h : r i' + gridPoint swap a + (c j' + gridPoint swap b) = p + p) :
      i = i' ∧ j = j' ∧ b = ((x : ℤ) - a.1, (y : ℤ) - a.2) := by
    have htags : r i + c j - (r i' + c j') =
        gridPoint swap (a + b - ((x : ℤ), (y : ℤ))) := by
      rw [gridPoint_sub]
      have hadd : gridPoint swap (a + b) = gridPoint swap a + gridPoint swap b := by
        cases swap
        · exact intPoint_add _ _
        · exact intPoint_add a.swap b.swap
      rw [hadd]
      calc
        r i + c j - (r i' + c j') =
            (r i + c j + gridPoint swap ((x : ℤ), (y : ℤ))) -
            (r i' + gridPoint swap a + (c j' + gridPoint swap b)) +
            (gridPoint swap a + gridPoint swap b - gridPoint swap ((x : ℤ), (y : ℤ))) := by
          abel
        _ = _ := by rw [← hp, h]; abel
    have he : i = i' ∧ j = j' := hsep _ _ _ _ _ htags
    refine ⟨he.1, he.2, gridPoint_injective swap ?_⟩
    rw [show ((x : ℤ) - a.1, (y : ℤ) - a.2) = ((x : ℤ), (y : ℤ)) - a from rfl,
      gridPoint_sub]
    rw [← he.1, ← he.2] at h
    calc
      gridPoint swap b =
          (r i + gridPoint swap a + (c j + gridPoint swap b)) -
          (r i + c j + gridPoint swap ((x : ℤ), (y : ℤ))) +
          (gridPoint swap ((x : ℤ), (y : ℤ)) - gridPoint swap a) := by abel
      _ = _ := by rw [h, ← hp]; abel
  have heq : matched (tagged r swap A) (tagged c swap B) p =
      (midpointMatches A B x y).image f := by
    ext q
    constructor
    · intro h
      have hm : q ∈ tagged r swap A ∧ p + p - q ∈ tagged c swap B :=
        Finset.mem_filter.mp h
      obtain ⟨i', a, ha, rfl⟩ := mem_tag.mp hm.1
      obtain ⟨j', b, hb, he⟩ := mem_tag.mp hm.2
      have ht := hpair a b i' j' (by rw [he]; abel)
      refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨ha, ht.2.2 ▸ hb⟩
      · exact ht.1 ▸ rfl
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨mem_tag.mpr ⟨i, a, hm.1, rfl⟩, ?_⟩
      refine mem_tag.mpr ⟨j, ((x : ℤ) - a.1, (y : ℤ) - a.2), hm.2, ?_⟩
      change c j + gridPoint swap (((x : ℤ), (y : ℤ)) - a) = _
      rw [gridPoint_sub, hp]
      dsimp [f]
      abel
  rw [heq, Finset.card_image_of_injective _ hf]

private theorem skewLeft_card_le {L : ℕ} (hL : 0 < L) :
    (skewLeft L).card ≤ 9 * L ^ 2 := by
  change ((Icc (-(4 * (L : ℤ))) (4 * (L : ℤ))) ×ˢ (Ico 0 (L : ℤ))).card ≤ _
  rw [Finset.card_product, Int.card_Icc, Int.card_Ico]
  have hLz : (0 : ℤ) ≤ L := by positivity
  have h1 : (4 * (L : ℤ) + 1 - -(4 * (L : ℤ))).toNat ≤ 9 * L := by omega
  have h2 : ((L : ℤ) - 0).toNat = L := by omega
  rw [h2]
  calc
    _ ≤ (9 * L) * L := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

private theorem skewRight_card_le {L : ℕ} (hL : 0 < L) {k : ℤ}
    (hk : |k| ≤ (L : ℤ)) : (skewRight L k).card ≤ 16 * L ^ 2 := by
  have hLz : 0 < (L : ℤ) := by exact_mod_cast hL
  unfold skewRight
  apply Finset.card_biUnion_le.trans
  have hsum : (∑ h ∈ Icc (1 - (L : ℤ)) ((L : ℤ) - 1),
      ((Icc (-(6 * (L : ℤ))) (k * h / (L : ℤ))).image fun j => (j, h)).card) ≤
      (Icc (1 - (L : ℤ)) ((L : ℤ) - 1)).card * (8 * L) := by
    calc
      _ ≤ ∑ _h ∈ Icc (1 - (L : ℤ)) ((L : ℤ) - 1), 8 * L := by
        apply Finset.sum_le_sum
        intro h hh
        apply Finset.card_image_le.trans
        rw [Int.card_Icc]
        have habs : |h| ≤ (L : ℤ) := abs_le.mpr (by
          have := Finset.mem_Icc.mp hh
          omega)
        have hmul : k * h ≤ (L : ℤ) * L :=
          (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul hk habs (abs_nonneg _) hLz.le)
        have hdiv := Int.ediv_le_of_le_mul hLz hmul
        omega
      _ = _ := by simp
  apply hsum.trans
  have hc : (Icc (1 - (L : ℤ)) ((L : ℤ) - 1)).card ≤ 2 * L := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (2 * L) * (8 * L) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

private theorem extend_skew {t L : ℕ} (hL : 0 < L) (r c : Fin t → ℝ²)
    (hsep : Separated r c) (swap : Bool) (k : ℤ) (hk : |k| ≤ (L : ℤ))
    (P : Finset ℝ²) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧ Q.card ≤ P.card + 25 * t * L ^ 2 ∧
      ∃ C : ℤ, ∀ p ∈ P, ∀ (i j : Fin t) (x y : Fin L),
        p + p = r i + c j + gridPoint swap (x.val, y.val) →
        (distinctDistancesFrom Q p : ℤ) =
          distinctDistancesFrom P p + C + (L : ℤ) * x.val - k * y.val := by
  let A := tagged r swap (skewLeft L)
  let B := tagged c swap (skewRight L k)
  obtain ⟨Q, hPQ, hcard, hd⟩ := extend_by_midpoints P A B
  have hAc : A.card ≤ t * (9 * L ^ 2) :=
    (tagged_card_le _ _ _).trans (Nat.mul_le_mul_left _ (skewLeft_card_le hL))
  have hBc : B.card ≤ t * (16 * L ^ 2) :=
    (tagged_card_le _ _ _).trans (Nat.mul_le_mul_left _ (skewRight_card_le hL hk))
  refine ⟨Q, hPQ, hcard.trans ?_, (A.card : ℤ) + B.card -
    (4 * (L : ℤ) ^ 2 + L + rowSum L k 0), ?_⟩
  · calc
      P.card + A.card + B.card ≤ P.card + t * (9 * L ^ 2) + t * (16 * L ^ 2) := by omega
      _ = _ := by ring
  · intro p hp i j x y he
    rw [hd p hp, taggedMatches r c hsep swap _ _ p i j x.val y.val he,
      midpointMatches_card x.isLt y.isLt hk]
    ring

private theorem extend_affine {t L : ℕ} (hL : 0 < L) (r c : Fin t → ℝ²)
    (hsep : Separated r c) (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ L)
    (hb : (L : ℤ) ≤ b ∧ b ≤ 2 * (L : ℤ)) (P : Finset ℝ²) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧ Q.card ≤ P.card + 50 * t * L ^ 2 ∧
      ∃ C : ℤ, ∀ p ∈ P, ∀ (i j : Fin t) (x y : Fin L),
        p + p = r i + c j + intPoint (x.val, y.val) →
        (distinctDistancesFrom Q p : ℤ) =
          distinctDistancesFrom P p + C + a * x.val + b * y.val := by
  have hk₁ : |(L : ℤ) - b| ≤ (L : ℤ) := abs_le.mpr (by omega)
  have hk₂ : |(L : ℤ) - a| ≤ (L : ℤ) := abs_le.mpr (by omega)
  obtain ⟨P₁, hP₁, hC₁, C₁, h₁⟩ := extend_skew hL r c hsep false _ hk₁ P
  obtain ⟨P₂, hP₂, hC₂, C₂, h₂⟩ := extend_skew hL r c hsep true _ hk₂ P₁
  refine ⟨P₂, hP₁.trans hP₂, ?_, C₁ + C₂, ?_⟩
  · calc
      P₂.card ≤ P₁.card + 25 * t * L ^ 2 := hC₂
      _ ≤ P.card + 25 * t * L ^ 2 + 25 * t * L ^ 2 := Nat.add_le_add_right hC₁ _
      _ = _ := by ring
  · intro p hp i j x y he
    rw [h₂ p (hP₁ hp) i j y x he, h₁ p hp i j x y he]
    ring

private noncomputable def diversity (P : Finset ℝ²) : ℕ :=
  (P.image (distinctDistancesFrom P)).card

private theorem diversity_le (P : Finset ℝ²) : diversity P ≤ P.card :=
  Finset.card_image_le

private theorem diversity_le_max {n : ℕ} (P : Finset ℝ²) (hP : P.card = n) :
    diversity P ≤ maximalDistinctDistancesFrom n := by
  unfold maximalDistinctDistancesFrom
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact (diversity_le A).trans_eq hA
  · exact ⟨P, hP, rfl⟩

private theorem max_le (n : ℕ) : maximalDistinctDistancesFrom n ≤ n := by
  unfold maximalDistinctDistancesFrom
  apply csSup_le'
  rintro _ ⟨P, hP, rfl⟩
  exact (diversity_le P).trans_eq hP

private theorem of_witnesses
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ P : Finset ℝ², P.card = n ∧ (1 - ε) * n ≤ (diversity P : ℝ)) :
    type_of% @Erdos653.erdos_653 := by
  let f (n : ℕ) : ℝ := (maximalDistinctDistancesFrom n : ℝ) / n
  have hf : Tendsto f atTop (𝓝 (1 : ℝ)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [h ((1 - a) / 2) (by linarith), eventually_gt_atTop (0 : ℕ)] with n hn hn0
      obtain ⟨P, hP, hdiv⟩ := hn
      have hmax : (diversity P : ℝ) ≤ (maximalDistinctDistancesFrom n : ℝ) := by
        exact_mod_cast diversity_le_max P hP
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      exact (show a < 1 - (1 - a) / 2 by linarith).trans_le
        ((le_div_iff₀ hnR).2 (hdiv.trans hmax))
    · intro a ha
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hmax : (maximalDistinctDistancesFrom n : ℝ) ≤ n := by exact_mod_cast max_le n
      exact ((div_le_iff₀ hnR).2 (by simpa only [one_mul] using hmax)).trans_lt ha
  refine ⟨fun n => 1 - f n, ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).2
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    change (1 - (1 - (maximalDistinctDistancesFrom n : ℝ) / n)) * n ≤ _
    rw [sub_sub_cancel, div_mul_cancel₀ _ hnR]

private def projection (a b : ℝ) (p : ℝ²) : ℝ := a * p 0 + b * p 1

private noncomputable def linePoint (a b T s : ℝ) : ℝ² :=
  planePoint (a * (s / (a ^ 2 + b ^ 2)) - b * T) (b * (s / (a ^ 2 + b ^ 2)) + a * T)

private theorem sqDist_line (a b T s : ℝ) (p : ℝ²) (h : 0 < a ^ 2 + b ^ 2) :
    (a ^ 2 + b ^ 2) * dist (linePoint a b T s) p ^ 2 =
      (s - projection a b p) ^ 2 + ((a ^ 2 + b ^ 2) * T + b * p 0 - a * p 1) ^ 2 := by
  rw [sqDist_coords]
  simp only [linePoint, planePoint_zero, planePoint_one, projection]
  field_simp [ne_of_gt h]
  ring

private theorem dist_line_eq (a b T s u : ℝ) (p : ℝ²) (h : 0 < a ^ 2 + b ^ 2) :
    dist (linePoint a b T s) p = dist (linePoint a b T u) p ↔
      s = u ∨ s + u = 2 * projection a b p := by
  have hsq₁ := sqDist_line a b T s p h
  have hsq₂ := sqDist_line a b T u p h
  let e := projection a b p
  change _ ↔ s = u ∨ s + u = 2 * e
  constructor
  · intro he
    rw [he, hsq₂] at hsq₁
    have hs : (s - e) ^ 2 = (u - e) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
    · left; linarith
    · right; linarith
  · intro he
    have hs : (s - e) ^ 2 = (u - e) ^ 2 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      rcases he with he | he
      · left; linarith
      · right; linarith
    have hd : dist (linePoint a b T s) p ^ 2 = dist (linePoint a b T u) p ^ 2 := by
      apply mul_left_cancel₀ h.ne'
      rw [hsq₁, hsq₂, hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hh | hh
    · exact hh
    · linarith [dist_nonneg (x := linePoint a b T s) (y := p),
        dist_nonneg (x := linePoint a b T u) (y := p)]

private theorem dist_line_far (P : Finset ℝ²) (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    ∃ T : ℝ, ∀ p ∈ P, ∀ q ∈ P, ∀ s : ℝ, dist q p < dist (linePoint a b T s) p := by
  classical
  have hf : ∀ᶠ T : ℝ in atTop, ∀ p ∈ P, ∀ q ∈ P, ∀ s : ℝ,
      dist q p < dist (linePoint a b T s) p := by
    apply (eventually_all_finset _).mpr
    intro p _
    apply (eventually_all_finset _).mpr
    intro q _
    filter_upwards [eventually_gt_atTop
      ((1 + (a ^ 2 + b ^ 2) * dist q p ^ 2 - (b * p 0 - a * p 1)) / (a ^ 2 + b ^ 2))] with T hT
    intro s
    have hbound := (div_lt_iff₀ h).mp hT
    let U := (a ^ 2 + b ^ 2) * T + b * p 0 - a * p 1
    have hU : 1 + (a ^ 2 + b ^ 2) * dist q p ^ 2 < U := by dsimp [U]; linarith
    have hnon : 0 ≤ (a ^ 2 + b ^ 2) * dist q p ^ 2 := by positivity
    have hU₁ : 1 ≤ U := by linarith
    have hU₀ : 0 ≤ U := by linarith
    have hU₂ : U ≤ U ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU₁) hU₀]
    have he := sqDist_line a b T s p h
    change _ = (s - projection a b p) ^ 2 + U ^ 2 at he
    have hless : (a ^ 2 + b ^ 2) * dist q p ^ 2 <
        (a ^ 2 + b ^ 2) * dist (linePoint a b T s) p ^ 2 := by
      linarith [sq_nonneg (s - projection a b p)]
    have hsq := lt_of_mul_lt_mul_left hless h.le
    by_contra! hn
    exact (not_le_of_gt hsq) (by gcongr)
  exact hf.exists

private theorem extend_by_line (P : Finset ℝ²) (A B : Finset ℝ) (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2)
    (hA : ∀ p ∈ P, ∀ s ∈ A, projection a b p < s) (hB : ∀ p ∈ P, ∀ s ∈ B, s < projection a b p) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧ Q.card ≤ P.card + A.card + B.card ∧
      ∀ p ∈ P, (distinctDistancesFrom Q p : ℤ) =
        distinctDistancesFrom P p + A.card + B.card -
          (A.filter fun s => 2 * projection a b p - s ∈ B).card := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  obtain ⟨T, hT⟩ := dist_line_far P a b h
  let F := linePoint a b T
  let A' := A.image F
  let B' := B.image F
  let Q := (P ∪ A') ∪ B'
  have hPQ' : P ⊆ P ∪ A' := Finset.subset_union_left
  refine ⟨Q, hPQ'.trans Finset.subset_union_left, ?_, ?_⟩
  · calc
      Q.card ≤ (P ∪ A').card + B'.card := card_union_le _ _
      _ ≤ P.card + A'.card + B'.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := by gcongr <;> exact card_image_le
  · intro p hp
    let f (s : ℝ) := dist (F s) p
    let D := (P.erase p).image (fun q => dist q p)
    let DA := A.image f
    let DB := B.image f
    have hpA : p ∉ A' := by
      intro hh
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hh
      exact (lt_irrefl _) (by simpa only [← he] using hT p hp p hp s)
    have hpB : p ∉ B' := by
      intro hh
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hh
      exact (lt_irrefl _) (by simpa only [← he] using hT p hp p hp s)
    have hErase : Q.erase p = (P.erase p ∪ A') ∪ B' := by
      change ((P ∪ A') ∪ B').erase p = _
      rw [erase_union_distrib, erase_union_distrib, erase_eq_of_notMem hpA, erase_eq_of_notMem hpB]
    have hpalette : (Q.erase p).image (fun q => dist q p) = D ∪ (DA ∪ DB) := by
      rw [hErase, Finset.image_union, Finset.image_union, Finset.union_assoc]
      have hDA : A'.image (fun q => dist q p) = DA := Finset.image_image
      have hDB : B'.image (fun q => dist q p) = DB := Finset.image_image
      rw [hDA, hDB]
    have hdisj : Disjoint D (DA ∪ DB) := by
      apply Finset.disjoint_left.mpr
      intro d hd hnew
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      rcases Finset.mem_union.mp hnew with hnew | hnew
      · obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hnew
        exact (hT p hp q (Finset.mem_erase.mp hq).2 s).ne he.symm
      · obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hnew
        exact (hT p hp q (Finset.mem_erase.mp hq).2 s).ne he.symm
    have hfA : Set.InjOn f A := by
      intro s hs u hu he
      exact ((dist_line_eq a b T s u p h).mp he).elim id (fun hbad =>
        by linarith only [hbad, hA p hp s hs, hA p hp u hu])
    have hfB : Set.InjOn f B := by
      intro s hs u hu he
      exact ((dist_line_eq a b T s u p h).mp he).elim id (fun hbad =>
        by linarith only [hbad, hB p hp s hs, hB p hp u hu])
    let M := A.filter fun s => 2 * projection a b p - s ∈ B
    have hM : DA ∩ DB = M.image f := by
      ext d
      constructor
      · intro hd
        obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hb
        have hu' : u = 2 * projection a b p - s := by
          rcases (dist_line_eq a b T s u p h).mp he.symm with he | he
          · linarith only [hA p hp s hs, hB p hp u hu, he]
          · linarith
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs, hu' ▸ hu⟩)
      · intro hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image.mpr
          ⟨_, hb, (dist_line_eq a b T _ _ p h).mpr (Or.inr (by ring))⟩⟩
    have hcard := Finset.card_union_add_card_inter DA DB
    rw [hM, Finset.card_image_of_injOn (hfA.mono (by exact Finset.filter_subset _ _)),
      show DA.card = A.card from Finset.card_image_of_injOn hfA,
      show DB.card = B.card from Finset.card_image_of_injOn hfB] at hcard
    change (((Q.erase p).image (fun q => dist q p)).card : ℤ) =
      D.card + A.card + B.card - M.card
    rw [hpalette, Finset.card_union_of_disjoint hdisj]
    omega

private theorem extend_dictionary {C : Type*} [Fintype C] {d H : ℕ} (P : Finset ℝ²)
    (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) (base : C → ℝ)
    (hbase : Function.Injective (fun u : C × Fin d => base u.1 + u.2.val))
    (q : C → Fin d → ℕ) (hq : ∀ c j, q c j ≤ H) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧
      Q.card ≤ P.card + H * (2 ^ d * d + Fintype.card C) ∧
      ∃ shift : ℤ, ∀ p ∈ P, ∀ c j, 2 * projection a b p = base c + j.val →
        (distinctDistancesFrom Q p : ℤ) = distinctDistancesFrom P p + shift - q c j := by
  classical
  let mask (h : Fin H) (c : C) := univ.filter fun j : Fin d => h.val < q c j
  let I := Fin H × Finset (Fin d)
  let key (i : I) : ℕ := (Fintype.equivFin I i).val
  have hkey : Function.Injective key :=
    fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range (fun c => |base c|)).bddAbove
  let K := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound (c : C) : |base c| ≤ K :=
    (hK₀ (Set.mem_range_self c)).trans (le_max_left _ _)
  let R : ℝ := 4 * K + 4 * d + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨P₀, hP₀⟩ := ((P.image (fun p => |projection a b p|)).finite_toSet).bddAbove
  let T : ℝ := max P₀ 0 + K + 1
  have hT (p : ℝ²) (hp : p ∈ P) : |projection a b p| + K < T := by
    have hP := hP₀ (Finset.mem_image_of_mem _ hp)
    dsimp [T]
    linarith [le_max_left P₀ 0]
  let left (i : I × Fin d) : ℝ := T + R * key i.1 + i.2.val
  let right (u : C × Fin H) : ℝ := -T - R * key (u.2, mask u.2 u.1) + base u.1
  let Aidx : Finset (I × Fin d) := univ.filter fun i => i.2 ∈ i.1.2
  let A := Aidx.image left
  let B := univ.image right
  have hA p (hp : p ∈ P) s (hs : s ∈ A) : projection a b p < s := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    have h := hT p hp
    have hnon : 0 ≤ R * (key i.1 : ℝ) + i.2.val := by positivity
    dsimp [left]
    linarith [le_abs_self (projection a b p)]
  have hB p (hp : p ∈ P) s (hs : s ∈ B) : s < projection a b p := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    have h := hT p hp
    have hnon : 0 ≤ R * (key (u.2, mask u.2 u.1) : ℝ) := by positivity
    have hbu := (abs_le.mp (hbound u.1)).2
    dsimp [right]
    linarith [neg_abs_le (projection a b p)]
  obtain ⟨Q, hPQ, hcard, hQ⟩ := extend_by_line P A B a b hab hA hB
  refine ⟨Q, hPQ, hcard.trans ?_, (A.card : ℤ) + B.card, ?_⟩
  · have hAc : A.card ≤ H * 2 ^ d * d :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
        (by simp [I, Fintype.card_prod, Fintype.card_finset]))
    have hBc : B.card ≤ Fintype.card C * H :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])
    calc
      _ ≤ P.card + (H * 2 ^ d * d) + (Fintype.card C * H) := by omega
      _ = _ := by ring
  · intro p hp c j hproj
    let chosen (h : Fin H) := left ((h, mask h c), j)
    let active := (univ : Finset (Fin H)).filter fun h => h.val < q c j
    have hsep (i k : I) {v w : ℝ} (hv : |v| ≤ K + d) (hw : |w| ≤ K + d)
        (he : R * key i + v = R * key k + w) : i = k := by
      have hdiff : |R * ((key i : ℝ) - key k)| ≤ 2 * (K + d) := by
        rw [show R * ((key i : ℝ) - key k) = w - v by linarith]
        exact (abs_sub_le w 0 v).trans (by
          rw [sub_zero, zero_sub, abs_neg]
          linarith)
      apply hkey
      by_contra hne
      have hne' : (key i : ℝ) - key k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hlarge : 1 ≤ |(key i : ℝ) - key k| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hh : (key i : ℝ) + 1 ≤ key k := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hh : (key k : ℝ) + 1 ≤ key i := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hmul := mul_le_mul_of_nonneg_left hlarge hR.le
      rw [abs_mul, abs_of_pos hR] at hdiff
      dsimp [R] at hmul hdiff
      linarith
    have hchosen : Function.Injective chosen := by
      intro h k he
      have he' : R * (key (h, mask h c) : ℝ) = R * key (k, mask k c) := by
        dsimp [chosen, left] at he
        linarith
      have hh := hkey (by exact_mod_cast mul_left_cancel₀ hR.ne' he')
      exact congrArg Prod.fst hh
    let M := A.filter fun s => 2 * projection a b p - s ∈ B
    have hM : M = active.image chosen := by
      ext s
      constructor
      · intro hs
        obtain ⟨hsA, hsB⟩ := Finset.mem_filter.mp hs
        obtain ⟨⟨i, v⟩, hi, rfl⟩ := Finset.mem_image.mp hsA
        obtain ⟨⟨c', h⟩, hh, hright⟩ := Finset.mem_image.mp hsB
        have he : R * key i + (base c' + v.val) =
            R * key (h, mask h c') + (base c + j.val) := by
          dsimp [left, right] at hright
          linarith
        have hlarge (e : C) (k : Fin d) : |base e + k.val| ≤ K + d := by
          apply (abs_add_le _ _).trans
          have hk : (k.val : ℝ) ≤ d := by exact_mod_cast k.isLt.le
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.val)]
          exact add_le_add (hbound e) hk
        have hik := hsep i (h, mask h c') (hlarge c' v) (hlarge c j) he
        rw [hik] at he hi
        have hcv : (c', v) = (c, j) := hbase (by
          change base c' + (v.val : ℝ) = base c + j.val
          linarith)
        have hc' := congrArg Prod.fst hcv
        have hv' := congrArg Prod.snd hcv
        dsimp at hc' hv'
        subst c'
        subst v
        have hj : j ∈ mask h c := (Finset.mem_filter.mp hi).2
        have hq' : h.val < q c j := (Finset.mem_filter.mp hj).2
        rw [hik]
        exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩, rfl⟩
      · intro hs
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
        have hq' : h.val < q c j := (Finset.mem_filter.mp hh).2
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_image.mpr
          exact ⟨((h, mask h c), j), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨(c, h), Finset.mem_univ _, ?_⟩
          dsimp [right, chosen, left]
          rw [hproj]
          ring
    have hactive : active.card = q c j := by
      let E : Fin (q c j) ↪ Fin H :=
        ⟨fun i => ⟨i.val, i.isLt.trans_le (hq c j)⟩, fun _ _ h =>
          Fin.ext (congrArg (fun a : Fin H => a.val) h)⟩
      have hmap : (univ : Finset (Fin (q c j))).map E = active := by
        ext h
        constructor
        · intro hh
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
        · intro hh
          exact Finset.mem_map.mpr ⟨⟨h.val, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩
      rw [← hmap]
      simp
    have hmc : M.card = q c j := by
      rw [hM, Finset.card_image_of_injective _ hchosen, hactive]
    exact (hQ p hp).trans (by change _ - (M.card : ℤ) = _; rw [hmc]; ring)

private theorem radix_injective {d : ℕ} {i i' : ℕ} {j j' : Fin d}
    (h : d * i + j.val = d * i' + j'.val) : i = i' ∧ j = j' := by
  have he : i = i' := by
    rcases lt_trichotomy i i' with hl | he | hg
    · have hlt := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hl)
      rw [Nat.mul_succ] at hlt
      have hj := j.isLt
      omega
    · exact he
    · have hlt := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hg)
      rw [Nat.mul_succ] at hlt
      have hj' := j'.isLt
      omega
  subst i'
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩

private theorem extend_labelled {ι : Type*} [Fintype ι] {N d H : ℕ} (hd : 0 < d) (P : Finset ℝ²)
    (a b : ℝ) (hab : 0 < a ^ 2 + b ^ 2) (base : ι → ℝ)
    (hb : ∀ i i' z : _, base i - base i' = (z : ℤ) → i = i')
    (q : ι → Fin N → ℕ) (hq : ∀ i w, q i w ≤ H) :
    ∃ Q : Finset ℝ², P ⊆ Q ∧
      Q.card ≤ P.card + H * (2 ^ d * d + Fintype.card ι * (N / d + 1)) ∧
      ∃ shift : ℤ, ∀ p ∈ P, ∀ i (w : Fin N), 2 * projection a b p = base i + w.val →
        (distinctDistancesFrom Q p : ℤ) = distinctDistancesFrom P p + shift - q i w := by
  let C := ι × Fin (N / d + 1)
  let chunk (u : C) : ℝ := base u.1 + (d * u.2.val : ℕ)
  have hinj : Function.Injective (fun u : C × Fin d => chunk u.1 + u.2.val) := by
    rintro ⟨⟨i, k⟩, j⟩ ⟨⟨i', k'⟩, j'⟩ he
    have hblock : i = i' := by
      apply hb i i' ((d : ℤ) * k'.val + j'.val - (d : ℤ) * k.val - j.val)
      dsimp [chunk] at he
      push_cast at he ⊢
      linarith
    subst i'
    have hr : (d : ℝ) * k.val + j.val = (d : ℝ) * k'.val + j'.val := by
      dsimp [chunk] at he
      push_cast at he
      linarith
    have hn : d * k.val + j.val = d * k'.val + j'.val := by exact_mod_cast hr
    obtain ⟨hk, hj⟩ := radix_injective hn
    exact Prod.ext (Prod.ext rfl (Fin.ext hk)) hj
  let q' (u : C) (j : Fin d) : ℕ :=
    if h : d * u.2.val + j.val < N then q u.1 ⟨_, h⟩ else 0
  have hq' (u : C) (j : Fin d) : q' u j ≤ H := by
    dsimp [q']
    split
    · exact hq _ _
    · exact Nat.zero_le _
  obtain ⟨Q, hPQ, hcard, s, hs⟩ := extend_dictionary P a b hab chunk hinj q' hq'
  refine ⟨Q, hPQ, ?_, s, ?_⟩
  · simpa [C, Fintype.card_prod] using hcard
  · intro p hp i w hw
    let k : Fin (N / d + 1) := ⟨w.val / d,
      Nat.lt_succ_of_le (Nat.div_le_div_right w.isLt.le)⟩
    let j : Fin d := ⟨w.val % d, Nat.mod_lt _ hd⟩
    have hkj : d * k.val + j.val = w.val := Nat.div_add_mod _ _
    have hkjR : (d * k.val : ℕ) + (j.val : ℝ) = w.val := by exact_mod_cast hkj
    have hlabel : 2 * projection a b p = chunk (i, k) + j.val := by
      dsimp [chunk]
      linarith
    have hval : q' (i, k) j = q i w := by
      dsimp [q']
      split
      · congr 1
        exact Fin.ext hkj
      · rename_i hn
        exact (hn (hkj ▸ w.isLt)).elim
    rw [hs p hp (i, k) j hlabel, hval]

private theorem row_budget (K : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ L : ℕ in atTop,
      4 * (4 * L * (2 ^ d * d + K * (L / d + 1))) ≤ L ^ 2 := by
  let d := 64 * (K + 1)
  let J := 2 ^ d * d + K
  refine ⟨d, by simp [d], ?_⟩
  filter_upwards [eventually_ge_atTop (32 * J)] with L hL
  have hd : 32 * K ≤ d := by dsimp [d]; omega
  have h₁ : 32 * K * (L / d) ≤ L :=
    (Nat.mul_le_mul_right _ hd).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have h₂ : 32 * (2 ^ d * d + K * (L / d + 1)) ≤ 2 * L := by
    calc
      _ = 32 * J + 32 * K * (L / d) := by unfold J; ring
      _ ≤ L + L := add_le_add hL h₁
      _ = _ := by ring
  calc
    _ = 16 * (2 ^ d * d + K * (L / d + 1)) * L := by ring
    _ ≤ L * L := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem individual_budget (K B : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ L : ℕ in atTop,
      4 * (B * (2 ^ d * d + K * (L ^ 2 / d + 1))) ≤ L ^ 2 := by
  let d := 8 * (B + 1) * (K + 1)
  let J := 2 ^ d * d + K
  refine ⟨d, by simp [d], ?_⟩
  filter_upwards [eventually_ge_atTop (8 * B * J), eventually_gt_atTop 0] with L hL hL0
  have hd : 8 * B * K ≤ d := by dsimp [d]; nlinarith
  have h₁ : 8 * B * K * (L ^ 2 / d) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hd).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have h₂ : 8 * B * J ≤ L ^ 2 := hL.trans (by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hL0)
  have h₃ : 8 * (B * (2 ^ d * d + K * (L ^ 2 / d + 1))) ≤ 2 * L ^ 2 := by
    calc
      _ = 8 * B * J + 8 * B * K * (L ^ 2 / d) := by unfold J; ring
      _ ≤ L ^ 2 + L ^ 2 := add_le_add h₂ h₁
      _ = _ := by ring
  omega

private theorem diversity_le_of_image {ι : Type*} (S : Finset ι) (P : Finset ℝ²)
    (f : ι → ℝ²) (hf : ∀ i ∈ S, f i ∈ P)
    (hi : Set.InjOn (fun i => distinctDistancesFrom P (f i)) S) :
    S.card ≤ diversity P := by
  classical
  rw [← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_image_of_mem _ (hf i hiS)

private theorem extend_one (P : Finset ℝ²) :
    ∃ Q : Finset ℝ², Q.card = P.card + 1 ∧ diversity P ≤ diversity Q := by
  classical
  by_cases hp : P.Nonempty
  · obtain ⟨Q, hPQ, hcard, hd⟩ := extend_by_midpoints P ({0} : Finset ℝ²) ∅
    have hdist p (h : p ∈ P) :
        (distinctDistancesFrom Q p : ℤ) = distinctDistancesFrom P p + 1 := by
      simpa [matched] using hd p h
    have hne : P ≠ Q := by
      intro he
      obtain ⟨p, hp⟩ := hp
      have h := hdist p hp
      rw [← he] at h
      omega
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hPQ hne)
    refine ⟨Q, ?_, ?_⟩
    · simp only [Finset.card_singleton, Finset.card_empty, Nat.add_zero] at hcard
      omega
    · let old := P.image (distinctDistancesFrom P)
      have hmap : (old.image (fun x => x + 1)).card = old.card :=
        Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
      change old.card ≤ diversity Q
      rw [← hmap]
      apply Finset.card_le_card
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨p, hPQ hp, by have := hdist p hp; omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
    exact ⟨{0}, by simp, by simp [diversity]⟩

private theorem pad (P : Finset ℝ²) (n : ℕ) (h : P.card ≤ n) :
    ∃ Q : Finset ℝ², Q.card = n ∧ diversity P ≤ diversity Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => exact ⟨P, by simp, le_rfl⟩
  | succ m ih =>
    obtain ⟨Q, hQ, hd⟩ := ih
    obtain ⟨R, hR, hd'⟩ := extend_one Q
    exact ⟨R, by omega, hd.trans hd'⟩

private theorem eventual_of_squares {A : ℕ} (hA : 0 < A) {b c : ℝ}
    (hc : 0 < c) (hgap : c * A < b)
    (h : ∀ᶠ L : ℕ in atTop, ∃ P : Finset ℝ², P.card ≤ A * L ^ 2 ∧
      b * (L : ℝ) ^ 2 ≤ (diversity P : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset ℝ², P.card = n ∧ c * n ≤ (diversity P : ℝ) := by
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp h
  let e := b - c * A
  have he : 0 < e := sub_pos.mpr hgap
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * (c * A) / e)
  have hMmul : 3 * (c * A) < (M : ℝ) * e := (div_lt_iff₀ he).1 hM
  let N : ℕ := max 1 (max L₀ M)
  apply eventually_atTop.mpr
  refine ⟨A * N ^ 2, ?_⟩
  intro n hn
  let L := (n / A).sqrt
  have hNL : N ≤ L := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hA).mpr
    simpa only [pow_two, Nat.mul_comm A (N * N)] using hn
  have hlo : A * L ^ 2 ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (Nat.sqrt_le' _)
  have hhi : n < A * (L + 1) ^ 2 := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_sqrt' _)
  have hL₀ : L₀ ≤ L := (le_max_left L₀ M).trans ((le_max_right 1 _).trans hNL)
  have hM₀ : M ≤ L := (le_max_right L₀ M).trans ((le_max_right 1 _).trans hNL)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_left 1 (max L₀ M)).trans hNL
  have hM₀r : (M : ℝ) ≤ L := by exact_mod_cast hM₀
  have hLpos : 0 ≤ (L : ℝ) := by positivity
  have hd : 3 * (c * A) ≤ (L : ℝ) * e :=
    hMmul.le.trans (mul_le_mul_of_nonneg_right hM₀r he.le)
  have hAl : 0 ≤ c * (A : ℝ) := mul_nonneg hc.le (by positivity)
  have hsq : ((L : ℝ) + 1) ^ 2 ≤ (L : ℝ) ^ 2 + 3 * L := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hAl
  have hrem := mul_le_mul_of_nonneg_right hd hLpos
  obtain ⟨P, hP, hy⟩ := h₀ L hL₀
  obtain ⟨Q, hQ, hdQ⟩ := pad P n (hP.trans hlo)
  refine ⟨Q, hQ, ?_⟩
  have hhir : (n : ℝ) ≤ (A : ℝ) * ((L : ℝ) + 1) ^ 2 := by exact_mod_cast hhi.le
  have hy' : (diversity P : ℝ) ≤ (diversity Q : ℝ) := by exact_mod_cast hdQ
  calc
    c * (n : ℝ) ≤ c * ((A : ℝ) * ((L : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hhir hc.le
    _ ≤ b * (L : ℝ) ^ 2 := by dsimp [e] at hrem; nlinarith only [hmul, hrem]
    _ ≤ _ := hy.trans hy'

private abbrev Block (t : ℕ) := Fin t × Fin t
private abbrev PinIndex (t L : ℕ) := Block t × Fin L × Fin L

private noncomputable def pin {t L : ℕ} (r c : Fin t → ℝ²) (u : PinIndex t L) : ℝ² :=
  (1 / 2 : ℝ) • (r u.1.1 + c u.1.2 + intPoint (u.2.1.val, u.2.2.val))

private theorem twice_pin {t L : ℕ} (r c : Fin t → ℝ²) (u : PinIndex t L) :
    pin r c u + pin r c u = r u.1.1 + c u.1.2 + intPoint (u.2.1.val, u.2.2.val) := by
  unfold pin
  rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

private noncomputable def configuration {t : ℕ} (L : ℕ) (r c : Fin t → ℝ²) : Finset ℝ² :=
  univ.image (pin (L := L) r c)

private theorem mem_configuration {t L : ℕ} (r c : Fin t → ℝ²) (u : PinIndex t L) :
    pin r c u ∈ configuration L r c := Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem configuration_card_le {t : ℕ} (L : ℕ) (r c : Fin t → ℝ²) :
    (configuration L r c).card ≤ t ^ 2 * L ^ 2 := by
  unfold configuration
  apply Finset.card_image_le.trans_eq
  simp [PinIndex, Block, Fintype.card_prod, pow_two]

private def tags {t : ℕ} (L : ℕ) (r c : Fin t → ℝ²) : Prop :=
  ∀ u v : Block t, u ≠ v → ∀ z : ℤ,
    let d := r u.1 + c u.2 - (r v.1 + c v.2)
    d 0 ≠ z ∧ d 1 ≠ z ∧ d 0 + (L : ℝ) * d 1 ≠ z

private theorem separated_of_tags {t L : ℕ} {r c : Fin t → ℝ²} (h : tags L r c) :
    Separated r c := by
  intro i j i' j' q hq
  have hh : (i, j) = (i', j') := by
    by_contra hn
    exact (h _ _ hn q.1).1 (congrArg (fun p : ℝ² => p 0) hq)
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

-- Each strict row contributes a full row of blocks. The complementary row
-- contributes only its strict columns, giving the two digits of the degree.
private def strong {t : ℕ} (i : Fin t) : Finset (Fin t) :=
  (Ioi i.rev).erase i

private def high {t : ℕ} (u : Block t) : Finset (Block t) :=
  (strong u.1).product univ ∪ ({u.1.rev} : Finset (Fin t)).product (strong u.2)

private theorem mem_strong {t : ℕ} {i j : Fin t} :
    j ∈ strong i ↔ j ≠ i ∧ t - 1 < i.val + j.val := by
  rw [strong, mem_erase, mem_Ioi]
  simp only [Fin.lt_def, Fin.val_rev]
  omega

private theorem mem_high {t : ℕ} {u v : Block t} :
    v ∈ high u ↔ (v.1 ≠ u.1 ∧ t - 1 < u.1.val + v.1.val) ∨
      (u.1.val + v.1.val = t - 1 ∧ v.2 ≠ u.2 ∧ t - 1 < u.2.val + v.2.val) := by
  rw [high]
  rw [mem_union]
  change v ∈ (strong u.1 ×ˢ univ) ∨ v ∈ ({u.1.rev} ×ˢ strong u.2) ↔ _
  simp only [mem_product, mem_univ, and_true, mem_singleton, mem_strong]
  rw [show v.1 = u.1.rev ↔ u.1.val + v.1.val = t - 1 by
    rw [Fin.ext_iff, Fin.val_rev]
    omega]

private theorem card_strong {t : ℕ} (i : Fin t) :
    (strong i).card = i.val - (if t - 1 < 2 * i.val then 1 else 0) := by
  have h₀ : (Ioi i.rev).card = i.val := by
    simp only [Fin.card_Ioi, Fin.val_rev]
    omega
  have h₁ : i ∈ Ioi i.rev ↔ t - 1 < 2 * i.val := by
    simp only [mem_Ioi, Fin.lt_def, Fin.val_rev]
    omega
  by_cases h : i ∈ Ioi i.rev
  · rw [strong, card_erase_of_mem h, h₀, if_pos (h₁.mp h)]
  · rw [strong, erase_eq_of_notMem h, h₀, if_neg (mt h₁.mpr h), Nat.sub_zero]

private theorem card_high {t : ℕ} (u : Block t) :
    (high u).card = (strong u.1).card * t + (strong u.2).card := by
  have hdis : Disjoint ((strong u.1).product (univ : Finset (Fin t)))
      (({u.1.rev} : Finset (Fin t)).product (strong u.2)) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have hrel := (mem_product.mp hv).1
    have heq := mem_singleton.mp (mem_product.mp hw).1
    rw [heq, strong, mem_erase, mem_Ioi] at hrel
    exact (lt_irrefl _ hrel.2)
  rw [high, card_union_of_disjoint hdis]
  simp

private def goodRows (m : ℕ) : Finset (Fin (2 * (m + 1))) :=
  univ.erase ⟨m + 1, by omega⟩

private def goodBlocks (m : ℕ) : Finset (Block (2 * (m + 1))) :=
  (goodRows m).product (goodRows m)

private theorem goodBlocks_card (m : ℕ) :
    (goodBlocks m).card = (2 * (m + 1) - 1) ^ 2 := by
  simp [goodBlocks, goodRows, card_erase_of_mem, pow_two]

private theorem strong_injOn (m : ℕ) :
    Set.InjOn (fun i => (strong i).card) (↑(goodRows m) : Set (Fin (2 * (m + 1)))) := by
  intro i hi j hj h
  have hmi : i.val ≠ m + 1 := by
    intro he
    exact (mem_erase.mp hi).1 (Fin.ext he)
  have hmj : j.val ≠ m + 1 := by
    intro he
    exact (mem_erase.mp hj).1 (Fin.ext he)
  apply Fin.ext
  change (strong i).card = (strong j).card at h
  rw [card_strong, card_strong] at h
  split at h <;> split at h <;> omega

private theorem high_injOn (m : ℕ) :
    Set.InjOn (fun u => (high u).card) (↑(goodBlocks m) : Set (Block (2 * (m + 1)))) := by
  intro u hu v hv h
  have hu₀ := mem_product.mp (show u ∈ goodBlocks m from hu)
  have hv₀ := mem_product.mp (show v ∈ goodBlocks m from hv)
  change (high u).card = (high v).card at h
  rw [card_high, card_high] at h
  have hl (i : Fin (2 * (m + 1))) : (strong i).card < 2 * (m + 1) :=
    (card_strong i).le.trans_lt ((Nat.sub_le ..).trans_lt i.isLt)
  have h₂ : (strong u.2).card = (strong v.2).card := by
    have := congrArg (fun n : ℕ => n % (2 * (m + 1))) h
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (hl _)] using this
  have h₁ : (strong u.1).card = (strong v.1).card := by
    rw [h₂] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)
  exact Prod.ext (strong_injOn m hu₀.1 hv₀.1 h₁) (strong_injOn m hu₀.2 hv₀.2 h₂)

private abbrev Label (t : ℕ) := Fin t ⊕ Fin t

private def mark {t : ℕ} (b : Block t) (k : Label t) : ℤ :=
  match k with
  | .inl i => if b.1 = i then 1 else 0
  | .inr j => if b.2 = j then 1 else 0

private def commonDen {t : ℕ} (p : Label t → ℕ) : ℕ := ∏ k, p k

private def cofactor {t : ℕ} (p : Label t → ℕ) (k : Label t) : ℕ :=
  ∏ i ∈ univ.erase k, p i

private def centerCoord {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ) (b : Block t) : ℤ :=
  ∑ k, mark b k * (cofactor p k : ℤ) * z k

private def shiftedCoord {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u v : Block t) (a : ℤ) : ℤ :=
  centerCoord p z u - centerCoord p z v + (commonDen p : ℤ) * a

private def shiftedNorm {t : ℕ} (p : Label t → ℕ) (x y : Label t → ℤ)
    (u v : Block t) (a : ℤ × ℤ) : ℤ :=
  shiftedCoord p x u v a.1 ^ 2 + shiftedCoord p y u v a.2 ^ 2

private theorem commonDen_pos {t : ℕ} {p : Label t → ℕ} (hp : ∀ k, (p k).Prime) :
    0 < commonDen p :=
  prod_pos fun k _ => (hp k).pos

private theorem cofactor_zero {t : ℕ} (p : Label t → ℕ) {k j : Label t} (h : k ≠ j) :
    (cofactor p j : ZMod (p k)) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_prod_of_mem p (mem_erase.mpr ⟨h, mem_univ _⟩)

private theorem cofactor_ne_zero {t : ℕ} {p : Label t → ℕ} (hp : ∀ k, (p k).Prime)
    (hi : Function.Injective p) (k : Label t) : (cofactor p k : ZMod (p k)) ≠ 0 := by
  have : Fact (p k).Prime := ⟨hp k⟩
  rw [cofactor, Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (hp k) (hp j)]
  exact (mem_erase.mp hj).1 ∘ (fun h => (hi h).symm)

private theorem commonDen_zero {t : ℕ} (p : Label t → ℕ) (k : Label t) :
    (commonDen p : ZMod (p k)) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact dvd_prod_of_mem p (mem_univ k)

private theorem center_mod {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u : Block t) (k : Label t) :
    (centerCoord p z u : ZMod (p k)) =
      (mark u k : ZMod (p k)) * (cofactor p k : ZMod (p k)) * (z k : ZMod (p k)) := by
  simp only [centerCoord, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply sum_eq_single k
  · intro j _ hj
    rw [cofactor_zero p hj.symm, mul_zero, zero_mul]
  · simp

private theorem shifted_mod {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u v : Block t) (k : Label t) (a : ℤ) :
    (shiftedCoord p z u v a : ZMod (p k)) =
      ((mark u k : ZMod (p k)) - (mark v k : ZMod (p k))) *
        (cofactor p k : ZMod (p k)) * (z k : ZMod (p k)) := by
  simp only [shiftedCoord, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    commonDen_zero p k, zero_mul, add_zero, center_mod]
  ring

private theorem mark_sub_ne_zero {t : ℕ} (p : Label t → ℕ) (hp : ∀ k, (p k).Prime)
    {u v : Block t} {k : Label t} (h : mark u k ≠ mark v k) :
    (mark u k : ZMod (p k)) - (mark v k : ZMod (p k)) ≠ 0 := by
  have : Fact (p k).Prime := ⟨hp k⟩
  cases k with
  | inl i =>
    by_cases hu : u.1 = i <;> by_cases hv : v.1 = i <;> simp_all [mark]
  | inr i =>
    by_cases hu : u.2 = i <;> by_cases hv : v.2 = i <;> simp_all [mark]

-- The inert norm vanishes modulo a label prime exactly when the pin and
-- target agree about whether they carry the label.
private theorem norm_mod_iff {t : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ}
    (hp : ∀ k, (p k).Prime ∧ p k % 4 = 3)
    (hi : Function.Injective p) (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (u v : Block t) (a : ℤ × ℤ) (k : Label t) :
    (shiftedNorm p x y u v a : ZMod (p k)) = 0 ↔ mark u k = mark v k := by
  have : Fact (p k).Prime := ⟨(hp k).1⟩
  simp only [shiftedNorm, Int.cast_add, Int.cast_pow, shifted_mod]
  constructor
  · intro h
    by_contra hn
    have hy' : (y k : ZMod (p k)) ≠ 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (hy k)
    have hy'' := mul_ne_zero
      (mul_ne_zero (mark_sub_ne_zero p (fun k => (hp k).1) hn)
        (cofactor_ne_zero (fun k => (hp k).1) hi k)) hy'
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy'' (eq_neg_of_add_eq_zero_left h) (hp k).2
  · intro h
    simp [h]

private theorem recover_label {t : ℕ} {u v w : Block t}
    (h : ∀ k, mark u k = mark v k ↔ mark u k = mark w k) : v = w := by
  apply Prod.ext
  · by_contra hn
    by_cases hv : u.1 = v.1
    · have hw : u.1 ≠ w.1 := fun he => hn (hv.symm.trans he)
      specialize h (.inl w.1)
      simp [mark, hw, hn] at h
    · specialize h (.inl v.1)
      simp [mark, hv, Ne.symm hn] at h
  · by_contra hn
    by_cases hv : u.2 = v.2
    · have hw : u.2 ≠ w.2 := fun he => hn (hv.symm.trans he)
      specialize h (.inr w.2)
      simp [mark, hw, hn] at h
    · specialize h (.inr v.2)
      simp [mark, hv, Ne.symm hn] at h

private theorem shiftedNorm_separates {t : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ}
    (hp : ∀ k, (p k).Prime ∧ p k % 4 = 3)
    (hi : Function.Injective p) (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (u : Block t) {v w : Block t} {a b : ℤ × ℤ}
    (h : shiftedNorm p x y u v a = shiftedNorm p x y u w b) : v = w := by
  apply recover_label (u := u)
  intro k
  rw [← norm_mod_iff hp hi hy u v a k, ← norm_mod_iff hp hi hy u w b k, h]

private theorem exists_label_diff {t : ℕ} {u v : Block t} (h : u ≠ v) :
    ∃ k, mark u k ≠ mark v k := by
  by_contra! hn
  have h' := recover_label (u := u) (v := u) (w := v) (fun k => by rw [hn k])
  exact h h'

private theorem shifted_ne_zero {t : ℕ} {p : Label t → ℕ} {z : Label t → ℤ}
    (hp : ∀ k, (p k).Prime) (hi : Function.Injective p)
    (hz : ∀ k, ¬ (p k : ℤ) ∣ z k) {u v : Block t} (huv : u ≠ v) (a : ℤ) :
    shiftedCoord p z u v a ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_label_diff huv
  have : Fact (p k).Prime := ⟨hp k⟩
  intro he
  have hzmod : (z k : ZMod (p k)) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (hz k)
  have hne := mul_ne_zero (mul_ne_zero (mark_sub_ne_zero p hp hk)
    (cofactor_ne_zero hp hi k)) hzmod
  apply hne
  rw [← shifted_mod p z u v k a, he, Int.cast_zero]

private theorem centerCoord_eq {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u : Block t) :
    centerCoord p z u =
      (cofactor p (.inl u.1) : ℤ) * z (.inl u.1) +
        (cofactor p (.inr u.2) : ℤ) * z (.inr u.2) := by
  rw [centerCoord, Fintype.sum_sum_type]
  simp [mark, ite_mul, eq_comm (a := u.1), eq_comm (a := u.2)]

private noncomputable def offset {t : ℕ} (p : Label t → ℕ) (x y : Label t → ℤ)
    (k : Label t) : ℝ² :=
  planePoint ((cofactor p k : ℝ) * x k / commonDen p)
    ((cofactor p k : ℝ) * y k / commonDen p)

private theorem offset_coord {t : ℕ} {p : Label t → ℕ} (hq : commonDen p ≠ 0)
    (x y : Label t → ℤ) (u : Block t) :
    (commonDen p : ℝ) * (offset p x y (.inl u.1) + offset p x y (.inr u.2)) 0 =
      (centerCoord p x u : ℝ) ∧
    (commonDen p : ℝ) * (offset p x y (.inl u.1) + offset p x y (.inr u.2)) 1 =
      (centerCoord p y u : ℝ) := by
  have hqr : (commonDen p : ℝ) ≠ 0 := by exact_mod_cast hq
  constructor <;> simp only [offset, PiLp.add_apply, planePoint_zero, planePoint_one,
    centerCoord_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add] <;>
    simp only [← mul_div_assoc, mul_div_cancel_left₀ _ hqr]

private theorem offset_tags {t L : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ}
    (hp : ∀ k, (p k).Prime) (hi : Function.Injective p)
    (hx : ∀ k, ¬ (p k : ℤ) ∣ x k) (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (hxy : ∀ k, ¬ (p k : ℤ) ∣ x k + (L : ℤ) * y k) :
    tags L (offset p x y ∘ Sum.inl) (offset p x y ∘ Sum.inr) := by
  intro u v huv z
  have hu := offset_coord (commonDen_pos hp).ne' x y u
  have hv := offset_coord (commonDen_pos hp).ne' x y v
  dsimp [Function.comp_def]
  let Q : ℝ := commonDen p
  have h₀ : Q * ((offset p x y (.inl u.1) + offset p x y (.inr u.2)) 0 -
        (offset p x y (.inl v.1) + offset p x y (.inr v.2)) 0) =
      (centerCoord p x u : ℝ) - centerCoord p x v := by rw [mul_sub, hu.1, hv.1]
  have h₁ : Q * ((offset p x y (.inl u.1) + offset p x y (.inr u.2)) 1 -
        (offset p x y (.inl v.1) + offset p x y (.inr v.2)) 1) =
      (centerCoord p y u : ℝ) - centerCoord p y v := by rw [mul_sub, hu.2, hv.2]
  simp only [PiLp.add_apply] at h₀ h₁
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he] at h₀
    apply shifted_ne_zero hp hi hx huv (-z)
    have hh : (centerCoord p x u - centerCoord p x v + (commonDen p : ℤ) * -z : ℝ) = 0 := by
      push_cast
      change _ - _ + Q * -_ = _
      linarith only [h₀]
    exact_mod_cast hh
  · intro he
    rw [he] at h₁
    apply shifted_ne_zero hp hi hy huv (-z)
    have hh : (centerCoord p y u - centerCoord p y v + (commonDen p : ℤ) * -z : ℝ) = 0 := by
      push_cast
      change _ - _ + Q * -_ = _
      linarith only [h₁]
    exact_mod_cast hh
  · intro he
    apply shifted_ne_zero hp hi hxy huv (-z)
    have he' := congrArg (Q * ·) he
    rw [mul_add, show ∀ a b : ℝ, Q * (a * b) = a * (Q * b) by intros; ring, h₀, h₁] at he'
    have hh : (shiftedCoord p (fun k => x k + (L : ℤ) * y k) u v (-z) : ℝ) = 0 := by
      simp only [shiftedCoord, centerCoord_eq, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, Int.cast_natCast]
      simp only [centerCoord_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast] at he'
      nlinarith only [he']
    exact_mod_cast hh

private def box (L : ℕ) : Finset (ℤ × ℤ) :=
  (Ico (-(L : ℤ)) (L : ℤ)).product (Ico (-(L : ℤ)) (L : ℤ))

private def difference {t L : ℕ} (u : PinIndex t L) (a : Fin L × Fin L) : ℤ × ℤ :=
  ((u.2.1.val : ℤ) - a.1.val, (u.2.2.val : ℤ) - a.2.val)

private theorem difference_mem {t L : ℕ} (u : PinIndex t L) (a : Fin L × Fin L) :
    difference u a ∈ box L := by
  apply mem_product.mpr
  simp only [mem_Ico, difference]
  have := u.2.1.isLt
  have := u.2.2.isLt
  have := a.1.isLt
  have := a.2.isLt
  omega

private theorem difference_injective {t L : ℕ} (u : PinIndex t L) :
    Function.Injective (difference u) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have h₀ := congrArg Prod.fst h
    dsimp [difference] at h₀
    omega
  · have h₁ := congrArg Prod.snd h
    dsimp [difference] at h₁
    omega

-- Restricting the square of grid differences cannot create more collisions.
private theorem card_image_defect {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A B : Finset α} (hAB : A ⊆ B) (f : α → β) :
    B.card - (B.image f).card ≥ A.card - (A.image f).card := by
  have hB : (B.image f).card ≤ (A.image f).card + (B \ A).card := by
    have h := card_union_le (A.image f) ((B \ A).image f)
    rw [← image_union, union_sdiff_of_subset hAB] at h
    exact h.trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset hAB] at hB
  have hA := card_le_card hAB
  omega

private noncomputable def localSpectrum {t L : ℕ} (p : Label t → ℕ) (x y : Label t → ℤ)
    (u : PinIndex t L) (v : Block t) : Finset ℤ :=
  ((univ : Finset (Fin L × Fin L)).image (difference u)).image (shiftedNorm p x y u.1 v)

private theorem card_local_le {t L : ℕ} (p : Label t → ℕ) (x y : Label t → ℤ)
    (u : PinIndex t L) (v : Block t) : (localSpectrum p x y u v).card ≤ L ^ 2 := by
  apply card_image_le.trans
  rw [card_image_of_injective _ (difference_injective u)]
  simp [Fintype.card_prod, pow_two]

private theorem localSpectrum_disjoint {t L : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ}
    (hp : ∀ k, (p k).Prime ∧ p k % 4 = 3)
    (hi : Function.Injective p) (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (u : PinIndex t L) : (↑(univ : Finset (Block t)) : Set (Block t)).PairwiseDisjoint (localSpectrum p x y u) := by
  intro v _ w _ hne
  change Disjoint (localSpectrum p x y u v) (localSpectrum p x y u w)
  rw [Finset.disjoint_left]
  intro n hn hm
  obtain ⟨a, _, ha⟩ := mem_image.mp hn
  obtain ⟨b, _, hb⟩ := mem_image.mp hm
  exact hne (shiftedNorm_separates hp hi hy u.1 (ha.trans hb.symm))

private theorem norm_eq_sqDist {t L : ℕ} {p : Label t → ℕ} (hq : commonDen p ≠ 0)
    (x y : Label t → ℤ) (u : PinIndex t L) (v : Block t) (a : Fin L × Fin L) :
    let r := offset p x y ∘ Sum.inl
    let c := offset p x y ∘ Sum.inr
    (shiftedNorm p x y u.1 v (difference u a) : ℝ) =
      (2 * (commonDen p : ℝ) * dist (pin r c u) (pin r c (v, a))) ^ 2 := by
  dsimp only
  let r := offset p x y ∘ Sum.inl
  let c := offset p x y ∘ Sum.inr
  let Q : ℝ := commonDen p
  have hu := offset_coord hq x y u.1
  have hv := offset_coord hq x y v
  have hcoord (i : Fin 2) :
      2 * Q * (pin r c u i - pin r c (v, a) i) =
        Q * ((r u.1.1 + c u.1.2) i - (r v.1 + c v.2) i +
          (intPoint (u.2.1.val, u.2.2.val) i - intPoint (a.1.val, a.2.val) i)) := by
    have h₀ := congrArg (fun p : ℝ² => p i) (twice_pin r c u)
    have h₁ := congrArg (fun p : ℝ² => p i) (twice_pin r c (v, a))
    simp only [PiLp.add_apply] at h₀ h₁ ⊢
    linear_combination Q * h₀ - Q * h₁
  have h₀ := hcoord 0
  have h₁ := hcoord 1
  change _ = (2 * Q * dist (pin r c u) (pin r c (v, a))) ^ 2
  rw [mul_pow, sqDist_coords, mul_add, ← mul_pow, ← mul_pow, h₀, h₁]
  simp only [shiftedNorm, shiftedCoord, difference, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, intPoint, planePoint_zero, planePoint_one,
    mul_add, mul_sub, r, c, Function.comp_apply, hu.1, hu.2, hv.1, hv.2, Q]

private theorem fullSpectrum_card {t L : ℕ} {p : Label t → ℕ}
    (hp : ∀ k, (p k).Prime ∧ p k % 4 = 3)
    (hi : Function.Injective p) {x y : Label t → ℤ} (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (u : PinIndex t L) :
    let r := offset p x y ∘ Sum.inl
    let c := offset p x y ∘ Sum.inr
    ((configuration L r c).image (dist (pin r c u))).card =
      ∑ v : Block t, (localSpectrum p x y u v).card := by
  dsimp only
  let r := offset p x y ∘ Sum.inl
  let c := offset p x y ∘ Sum.inr
  let Q : ℝ := commonDen p
  let f (d : ℝ) := (2 * Q * d) ^ 2
  let P := configuration L r c
  let E := P.image (dist (pin r c u))
  have hQ : 0 < Q := by
    change (0 : ℝ) < commonDen p
    exact_mod_cast commonDen_pos (fun k => (hp k).1)
  have h₀ : (E.image f).card = E.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' : 0 ≤ a := by obtain ⟨_, _, rfl⟩ := mem_image.mp ha; exact dist_nonneg
    have hb' : 0 ≤ b := by obtain ⟨_, _, rfl⟩ := mem_image.mp hb; exact dist_nonneg
    have he' : (2 * Q * a) ^ 2 = (2 * Q * b) ^ 2 := he
    have hmul : 2 * Q * a = 2 * Q * b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h | h
      · exact h
      · have hnonA := mul_nonneg (show 0 ≤ 2 * Q by positivity) ha'
        have hnonB := mul_nonneg (show 0 ≤ 2 * Q by positivity) hb'
        linarith only [h, hnonA, hnonB]
    exact (mul_left_cancel₀ (by positivity : (2 * Q : ℝ) ≠ 0) hmul)
  have h₁ : E.image f =
      ((univ : Finset (Block t)).biUnion (localSpectrum p x y u)).image (fun n : ℤ => (n : ℝ)) := by
    ext d
    simp only [E, P, configuration, image_image, localSpectrum, mem_image, mem_biUnion, mem_univ,
      true_and, Function.comp_apply]
    constructor
    · rintro ⟨⟨v, a⟩, h⟩
      exact ⟨_, ⟨v, ⟨a, rfl⟩⟩, (norm_eq_sqDist (commonDen_pos (fun k => (hp k).1)).ne' x y u v a).trans h⟩
    · rintro ⟨n, ⟨v, a, ha⟩, hn⟩
      exact ⟨(v, a), (norm_eq_sqDist (commonDen_pos (fun k => (hp k).1)).ne' x y u v a).symm.trans
        ((congrArg (fun n : ℤ => (n : ℝ)) ha).trans hn)⟩
  rw [← h₀, h₁, card_image_of_injective _ Int.cast_injective]
  exact card_biUnion (localSpectrum_disjoint hp hi hy u)

/-- Uniform estimates on the full box of grid differences. In the high regime
we bound the collision deficit, and in the low regime we bound the image. -/
private def boxEstimates {t : ℕ} (L : ℕ) (p : Label t → ℕ) (x y : Label t → ℤ)
    (η : ℝ) : Prop :=
  ∀ u v : Block t,
    let M := ((box L).image (shiftedNorm p x y u v)).card
    if v ∈ high u then
      ((box L).card - M : ℕ) ≤ η * (L : ℝ) ^ 2
    else
      (M : ℝ) ≤ η * (L : ℝ) ^ 2

private theorem localSpectrum_error {t L : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ} {η : ℝ}
    (h : boxEstimates L p x y η) (u : PinIndex t L) (v : Block t) :
    |((localSpectrum p x y u v).card : ℝ) -
      (if v ∈ high u.1 then (L : ℝ) ^ 2 else 0)| ≤ η * (L : ℝ) ^ 2 := by
  let A := (univ : Finset (Fin L × Fin L)).image (difference u)
  let f := shiftedNorm p x y u.1 v
  have hAB : A ⊆ box L := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact difference_mem u b
  have hA : A.card = L ^ 2 := by
    dsimp [A]
    rw [card_image_of_injective _ (difference_injective u)]
    simp [Fintype.card_prod, pow_two]
  have hlocal : (localSpectrum p x y u v).card = (A.image f).card := rfl
  have hle := card_image_le (s := A) (f := f)
  specialize h u.1 v
  dsimp only at h
  rw [hlocal]
  split_ifs with hv
  · rw [if_pos hv] at h
    have hd := card_image_defect hAB f
    have hd' : ((A.card - (A.image f).card : ℕ) : ℝ) ≤ η * (L : ℝ) ^ 2 :=
      (by exact_mod_cast hd : ((A.card - (A.image f).card : ℕ) : ℝ) ≤
        ((#(box L) - #((box L).image f) : ℕ) : ℝ)).trans h
    have hAc : (A.card : ℝ) = (L : ℝ) ^ 2 := by exact_mod_cast hA
    have hle' : ((A.image f).card : ℝ) ≤ A.card := by exact_mod_cast hle
    rw [Nat.cast_sub hle, hAc] at hd'
    rw [abs_of_nonpos (by linarith only [hle', hAc])]
    linarith only [hd']
  · rw [if_neg hv] at h
    have hmono : ((A.image f).card : ℝ) ≤ ((box L).image f).card := by
      exact_mod_cast card_le_card (image_mono f hAB : A.image f ⊆ (box L).image f)
    rw [sub_zero, abs_of_nonneg (by positivity)]
    exact hmono.trans h

private theorem pinned_error {t L : ℕ} {p : Label t → ℕ} {x y : Label t → ℤ} {η : ℝ}
    (hp : ∀ k, (p k).Prime ∧ p k % 4 = 3)
    (hi : Function.Injective p) (hy : ∀ k, ¬ (p k : ℤ) ∣ y k)
    (hb : boxEstimates L p x y η) (u : PinIndex t L) :
    let r := offset p x y ∘ Sum.inl
    let c := offset p x y ∘ Sum.inr
    |(distinctDistancesFrom (configuration L r c) (pin r c u) : ℝ) -
      ((high u.1).card : ℝ) * (L : ℝ) ^ 2| ≤ (t : ℝ) ^ 2 * (η * (L : ℝ) ^ 2) + 1 := by
  classical
  let : DecidableEq ℝ² := Classical.decEq _
  dsimp only
  let r := offset p x y ∘ Sum.inl
  let c := offset p x y ∘ Sum.inr
  let P := configuration L r c
  let a := pin r c u
  let E := P.image (dist a)
  let E' := (P.erase a).image (dist a)
  have ha : a ∈ P := mem_configuration r c u
  have hcount : distinctDistancesFrom P a = E'.card := by
    unfold distinctDistancesFrom
    congr 2
    funext q
    exact dist_comm q a
  have hE : insert (dist a a) E' = E := by
    rw [← image_insert, insert_erase ha]
  have hE₁ : (E'.card : ℝ) ≤ E.card := by
    exact_mod_cast card_le_card (image_mono (dist a) (erase_subset a P) : E' ⊆ E)
  have hE₂ : (E.card : ℝ) ≤ E'.card + 1 := by
    exact_mod_cast hE ▸ card_insert_le (dist a a) E'
  have hdrop : |(E'.card : ℝ) - E.card| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hE₁)]
    linarith
  let target (v : Block t) := if v ∈ high u.1 then (L : ℝ) ^ 2 else 0
  have htarget : (∑ v : Block t, target v) = ((high u.1).card : ℝ) * (L : ℝ) ^ 2 := by
    dsimp [target]
    have hf : (univ.filter (fun v : Block t => v ∈ high u.1)) = high u.1 := by
      ext v
      simp
    rw [← sum_filter, hf]
    simp
  have hfull : (E.card : ℝ) = ∑ v : Block t, ((localSpectrum p x y u v).card : ℝ) := by
    rw [show E.card = _ from fullSpectrum_card hp hi hy u]
    push_cast
    rfl
  have hsum : |(E.card : ℝ) - ((high u.1).card : ℝ) * (L : ℝ) ^ 2| ≤
      (t : ℝ) ^ 2 * (η * (L : ℝ) ^ 2) := by
    rw [hfull, ← htarget, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v : Block t, η * (L : ℝ) ^ 2 :=
        sum_le_sum fun v _ => localSpectrum_error hb u v
      _ = _ := by simp [Block, Fintype.card_prod, pow_two]
  change |(distinctDistancesFrom P a : ℝ) - _| ≤ _
  rw [hcount]
  have hsplit : (E'.card : ℝ) - ((high u.1).card : ℝ) * (L : ℝ) ^ 2 =
      ((E'.card : ℝ) - E.card) +
        ((E.card : ℝ) - ((high u.1).card : ℝ) * (L : ℝ) ^ 2) := by ring
  rw [hsplit]
  linarith only [abs_add_le ((E'.card : ℝ) - E.card)
    ((E.card : ℝ) - ((high u.1).card : ℝ) * (L : ℝ) ^ 2), hdrop, hsum]

/-- The outstanding arithmetic problem involves a box independent of the pin. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ L : ℕ in atTop,
      ∃ (p : Label (2 * (m + 1)) → ℕ) (x y : Label (2 * (m + 1)) → ℤ),
        Function.Injective p ∧ (∀ k, (p k).Prime ∧ p k % 4 = 3) ∧
        (∀ k, ¬ (p k : ℤ) ∣ x k) ∧ (∀ k, ¬ (p k : ℤ) ∣ y k) ∧
        (∀ k, ¬ (p k : ℤ) ∣ x k + (L : ℤ) * y k) ∧ boxEstimates L p x y (η L)

section

/-- Coarse configurations with nearly all block degrees distinct. -/
private def Coarse : Prop :=
  ∀ t : ℕ, 0 < t → Even t →
    ∃ (good : Finset (Block t)) (D : Block t → ℤ) (η : ℕ → ℝ)
      (r c : ℕ → Fin t → ℝ²),
      (t - 1) ^ 2 ≤ good.card ∧ Set.InjOn D good ∧
      (∀ u, 0 ≤ D u ∧ D u ≤ (t : ℤ) ^ 2) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop, tags L (r L) (c L) ∧
        ∀ u : PinIndex t L,
          |(distinctDistancesFrom (configuration L (r L) (c L)) (pin (r L) (c L) u) : ℝ) -
            (D u.1 : ℝ) * (L : ℝ) ^ 2| ≤ η L * (L : ℝ) ^ 2

private theorem coarse_of_box_estimates (h : H1) : Coarse := by
  classical
  intro t ht htEven
  obtain ⟨k, hk⟩ := htEven
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have he : t = 2 * (m + 1) := by omega
  rw [he]
  let t := 2 * (m + 1)
  obtain ⟨η, hη, hL⟩ := h m
  let Valid (L : ℕ) (data : (Label t → ℕ) × (Label t → ℤ) × (Label t → ℤ)) :=
    Function.Injective data.1 ∧ (∀ k, (data.1 k).Prime ∧ data.1 k % 4 = 3) ∧
    (∀ k, ¬ (data.1 k : ℤ) ∣ data.2.1 k) ∧ (∀ k, ¬ (data.1 k : ℤ) ∣ data.2.2 k) ∧
    (∀ k, ¬ (data.1 k : ℤ) ∣ data.2.1 k + (L : ℤ) * data.2.2 k) ∧
    boxEstimates L data.1 data.2.1 data.2.2 (η L)
  have hex : ∀ᶠ L in atTop, ∃ data, Valid L data := by
    filter_upwards [hL] with L hL
    obtain ⟨p, x, y, hh⟩ := hL
    exact ⟨(p, x, y), hh⟩
  let data (L : ℕ) : (Label t → ℕ) × (Label t → ℤ) × (Label t → ℤ) :=
    if hL : ∃ data, Valid L data then hL.choose else (0, 0, 0)
  let r (L : ℕ) : Fin t → ℝ² := offset (data L).1 (data L).2.1 (data L).2.2 ∘ Sum.inl
  let c (L : ℕ) : Fin t → ℝ² := offset (data L).1 (data L).2.1 (data L).2.2 ∘ Sum.inr
  let η' (L : ℕ) : ℝ := η L * (t : ℝ) ^ 2 + 1 / (L : ℝ)
  refine ⟨goodBlocks m, fun u => (high u).card, η', r, c, (goodBlocks_card m).ge, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv hab
    apply high_injOn m hu hv
    change ((high u).card : ℤ) = ((high v).card : ℤ) at hab
    change (high u).card = (high v).card
    exact_mod_cast hab
  · intro u
    have hh : (high u).card ≤ (2 * (m + 1)) ^ 2 :=
      (card_le_univ _).trans_eq (by simp [Block, pow_two])
    change 0 ≤ ((high u).card : ℤ) ∧ ((high u).card : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ^ 2
    exact ⟨by positivity, by exact_mod_cast hh⟩
  · simpa only [zero_mul, zero_add] using
      (hη.mul_const ((t : ℝ) ^ 2)).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · filter_upwards [hex, eventually_gt_atTop 0] with L hL hpos
    have hd : Valid L (data L) := by
      dsimp [data]
      rw [dif_pos hL]
      exact hL.choose_spec
    obtain ⟨hi, hp, hx, hy, hxy, hb⟩ := hd
    refine ⟨offset_tags (fun k => (hp k).1) hi hx hy hxy, fun u => ?_⟩
    have h₀ := pinned_error hp hi hy hb u
    simp only [r, c, η', Int.cast_natCast]
    refine h₀.trans ?_
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hpos
    have hLr' : (L : ℝ) ≠ 0 := by positivity
    have heq : (1 / (L : ℝ)) * (L : ℝ) ^ 2 = L := by field_simp
    rw [add_mul, heq]
    linarith only [hLr, show (t : ℝ) ^ 2 * (η L * (L : ℝ) ^ 2) =
      η L * (t : ℝ) ^ 2 * (L : ℝ) ^ 2 by ring]

end

/-- Integer score separation with coarse errors and strip corrections. -/
private def IntegerSelection : Prop :=
  ∀ (t : ℕ) (δ : ℝ), 0 < t → 0 < δ → δ < 1 →
    ∃ B : ℕ, ∀ (good : Finset (Block t)) (D : Block t → ℤ)
      (Z : (L : ℕ) → PinIndex t L → ℤ) (η : ℕ → ℝ),
      Set.InjOn D good → (∀ u, 0 ≤ D u ∧ D u ≤ (t : ℤ) ^ 2) →
      Tendsto η atTop (𝓝 0) →
      (∀ᶠ L : ℕ in atTop, ∀ u : PinIndex t L,
        |(Z L u : ℝ) - (D u.1 : ℝ) * (L : ℝ) ^ 2| ≤ η L * (L : ℝ) ^ 2) →
      ∀ᶠ L : ℕ in atTop, ∃ (a b : ℤ)
          (qx qy : Block t → Fin L → ℕ) (q : PinIndex t L → ℕ)
          (S : Finset (PinIndex t L)),
        (0 ≤ a ∧ a ≤ L) ∧ ((L : ℤ) ≤ b ∧ b ≤ 2 * (L : ℤ)) ∧
        (∀ u j, qx u j ≤ 4 * L ∧ qy u j ≤ 4 * L) ∧ (∀ u, q u ≤ B) ∧
        Set.InjOn (fun u : PinIndex t L => Z L u + a * u.2.1.val + b * u.2.2.val -
          (qx u.1 u.2.1 : ℤ) - (qy u.1 u.2.2 : ℤ) - (q u : ℤ)) S ∧
        (1 - δ) * good.card * (L : ℝ) ^ 2 ≤ (S.card : ℝ)

private noncomputable def bin {ι : Type*} (B : ℕ) (f : ι → ℝ) (u : ι) : ℤ :=
  ⌊f u / B⌋

private noncomputable def overflow {ι : Type*} (S : Finset ι) (f : ι → ℝ) (B : ℕ) : ℕ :=
  ∑ k ∈ S.image (bin B f), ((S.filter (fun u => bin B f u = k)).card - B)

private theorem assign_bins {ι : Type*} (W : Finset ι) (f : ι → ℝ) {B : ℕ} (hB : 0 < B) :
    ∃ (S : Finset ι) (T : ι → ℤ),
      S.card + overflow W f B = W.card ∧ Set.InjOn T S ∧
      ∀ u ∈ S, |(T u : ℝ) - f u| ≤ B := by
  classical
  let idx := bin B f
  let I := W.image idx
  let bucket (k : ℤ) := W.filter fun u => idx u = k
  have hex (k : ℤ) : ∃ S ⊆ bucket k, S.card = min B (bucket k).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose select hsub hsize using hex
  let S := I.biUnion select
  have hidx {u : ι} {k : ℤ} (hu : u ∈ select k) : idx u = k :=
    (mem_filter.mp (hsub k hu)).2
  have hin {u : ι} (hu : u ∈ S) : u ∈ select (idx u) := by
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hu
    rwa [hidx hk]
  let rank (k : ℤ) := Fintype.equivFin (↑(select k) : Type _)
  let pos (k : ℤ) (u : ι) (hu : u ∈ select k) :=
    (rank k ⟨u, hu⟩).val
  let T (u : ι) : ℤ :=
    if hu : u ∈ select (idx u) then (B : ℤ) * idx u + (pos (idx u) u hu : ℤ) else 0
  have hT {u : ι} (hu : u ∈ S) : T u = (B : ℤ) * idx u + (pos (idx u) u (hin hu) : ℤ) :=
    dif_pos (hin hu)
  have hpos {u : ι} (hu : u ∈ S) : pos (idx u) u (hin hu) < B := by
    have hh := (rank (idx u) ⟨u, hin hu⟩).isLt
    have hc : Fintype.card (↑(select (idx u)) : Type _) ≤ B :=
      ((Fintype.card_coe _).trans (hsize _)).le.trans (min_le_left _ _)
    exact hh.trans_le hc
  have hdiv {u : ι} (hu : u ∈ S) : T u / (B : ℤ) = idx u := by
    have hB' : (B : ℤ) ≠ 0 := by positivity
    have hlt : (pos (idx u) u (hin hu) : ℤ) < B := by exact_mod_cast hpos hu
    rw [hT hu, Int.mul_add_ediv_left _ _ hB',
      Int.ediv_eq_zero_of_lt (by positivity) hlt, add_zero]
  refine ⟨S, T, ?_, ?_, ?_⟩
  · have hdis : (↑I : Set ℤ).PairwiseDisjoint select := by
      intro k _ j _ hkj
      change Disjoint (select k) (select j)
      rw [Finset.disjoint_left]
      intro u hu hv
      exact hkj ((hidx hu).symm.trans (hidx hv))
    rw [show S.card = ∑ k ∈ I, (select k).card from card_biUnion hdis]
    change (∑ k ∈ I, (select k).card) + (∑ k ∈ I, ((bucket k).card - B)) = W.card
    rw [← sum_add_distrib]
    have hs : ∑ k ∈ I, (bucket k).card = W.card := by
      unfold bucket
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      exact filter_eq_self.mpr fun u hu => mem_image_of_mem idx hu
    rw [← hs]
    apply sum_congr rfl
    intro k _
    rw [hsize k]
    omega
  · intro u hu v hv he
    have hu' := hin hu
    have hv' := hin hv
    have hidx' : idx u = idx v := by rw [← hdiv hu, ← hdiv hv, he]
    change T u = T v at he
    rw [hT hu, hT hv] at he
    have hmul : (B : ℤ) * idx u = (B : ℤ) * idx v := congrArg ((B : ℤ) * ·) hidx'
    have he' : pos (idx u) u hu' = pos (idx v) v hv' := by omega
    have hvin : v ∈ select (idx u) := by rwa [hidx']
    have hpos_eq {k j : ℤ} (h : k = j) (w : ι)
        (hk : w ∈ select k) (hj : w ∈ select j) : pos k w hk = pos j w hj := by
      subst j
      rfl
    have hpos' : pos (idx u) u hu' = pos (idx u) v hvin :=
      he'.trans (hpos_eq hidx'.symm v hv' hvin)
    exact congrArg Subtype.val ((rank (idx u)).injective (Fin.ext hpos'))
  · intro u hu
    have hB' : (0 : ℝ) < B := by positivity
    have hfloor : (idx u : ℝ) ≤ f u / B := Int.floor_le _
    have hceil : f u / B < (idx u : ℝ) + 1 := Int.lt_floor_add_one _
    have hleft := (le_div_iff₀ hB').mp hfloor
    have hright := (div_lt_iff₀ hB').mp hceil
    have hpos' : (pos (idx u) u (hin hu) : ℝ) < B := by exact_mod_cast hpos hu
    have hnon : 0 ≤ (pos (idx u) u (hin hu) : ℝ) := by positivity
    rw [hT hu]
    push_cast
    exact abs_le.mpr ⟨by nlinarith only [hright, hnon], by nlinarith only [hleft, hpos']⟩

private def goodPins {t L : ℕ} (good : Finset (Block t)) : Finset (PinIndex t L) :=
  good.product univ

private theorem goodPins_card {t L : ℕ} (good : Finset (Block t)) :
    (goodPins (L := L) good).card = good.card * L ^ 2 := by
  simp [goodPins, Fintype.card_prod, pow_two]

private noncomputable def score {t L : ℕ} (Z : PinIndex t L → ℤ) (a b : ℝ)
    (wx wy : Block t → Fin L → ℕ) (u : PinIndex t L) : ℝ :=
  Z u + a * u.2.1.val + b * u.2.2.val - wx u.1 u.2.1 - wy u.1 u.2.2

/-- The remaining numerical problem is to bound the total overflow of fixed-width
bins in one affine projection, with optional bounded strip shifts. -/
def H2 : Prop :=
  ∀ (t : ℕ) (δ : ℝ), 0 < t → 0 < δ → δ < 1 →
    ∃ B : ℕ, 0 < B ∧ ∀ (good : Finset (Block t)) (D : Block t → ℤ)
      (Z : (L : ℕ) → PinIndex t L → ℤ) (η : ℕ → ℝ),
      Set.InjOn D good → (∀ u, 0 ≤ D u ∧ D u ≤ (t : ℤ) ^ 2) →
      Tendsto η atTop (𝓝 0) →
      (∀ᶠ L : ℕ in atTop, ∀ u : PinIndex t L,
        |(Z L u : ℝ) - (D u.1 : ℝ) * (L : ℝ) ^ 2| ≤ η L * (L : ℝ) ^ 2) →
      ∀ᶠ L : ℕ in atTop, ∃ (a b : ℝ) (wx wy : Block t → Fin L → ℕ),
        (0 ≤ a ∧ a ≤ L) ∧ ((L : ℝ) ≤ b ∧ b ≤ 2 * (L : ℝ)) ∧
        (∀ u j, wx u j ≤ 3 * L ∧ wy u j ≤ 3 * L) ∧
        (overflow (goodPins (L := L) good) (score (Z L) a b wx wy) B : ℝ) ≤
          δ * good.card * (L : ℝ) ^ 2

section

private noncomputable def stripRounding {L : ℕ} (a : ℝ) (j : Fin L) : ℕ :=
  (⌈a⌉ * (j.val : ℤ) - ⌊a * (j.val : ℝ)⌋).toNat

private theorem stripRounding_spec {L : ℕ} (a : ℝ) (j : Fin L) :
    (stripRounding a j : ℤ) = ⌈a⌉ * (j.val : ℤ) - ⌊a * (j.val : ℝ)⌋ ∧
    stripRounding a j ≤ L := by
  have hj : (0 : ℝ) ≤ j.val := by positivity
  have hjL : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast j.isLt
  have hlo := mul_le_mul_of_nonneg_right (Int.le_ceil a) hj
  have hhi := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one a).le hj
  let d : ℤ := ⌈a⌉ * (j.val : ℤ) - ⌊a * (j.val : ℝ)⌋
  have h₀ : (0 : ℝ) ≤ (d : ℝ) := by
    dsimp [d]
    push_cast
    linarith only [hlo, Int.floor_le (a * (j.val : ℝ))]
  have h₁ : (d : ℝ) ≤ L := by
    dsimp [d]
    push_cast
    nlinarith only [hhi, hjL, Int.lt_floor_add_one (a * (j.val : ℝ))]
  have hd : 0 ≤ d := by exact_mod_cast h₀
  constructor
  · exact Int.toNat_of_nonneg hd
  · have hle : d ≤ (L : ℤ) := by exact_mod_cast h₁
    change d.toNat ≤ L
    omega

-- Ceiling the slopes creates separable strip shifts. The two floor errors
-- cost at most two units of extra displacement per selected pin.
private theorem integer_of_bins (h : H2) : IntegerSelection := by
  intro t δ ht hδ hδ₁
  obtain ⟨B, hB, hex⟩ := h t δ ht hδ hδ₁
  refine ⟨2 * B + 4, ?_⟩
  intro good D Z η hi hD hη hZ
  filter_upwards [hex good D Z η hi hD hη hZ] with L hL
  obtain ⟨a, b, wx, wy, ha, hb, hshift, hover⟩ := hL
  let f := score (Z L) a b wx wy
  obtain ⟨S, T, hcard, hinj, hnear⟩ := assign_bins (goodPins (L := L) good) f hB
  let qx (v : Block t) (j : Fin L) := stripRounding a j + wx v j
  let qy (v : Block t) (j : Fin L) := stripRounding b j + wy v j
  let F (u : PinIndex t L) : ℤ := Z L u + ⌊a * (u.2.1.val : ℝ)⌋ +
      ⌊b * (u.2.2.val : ℝ)⌋ - (wx u.1 u.2.1 : ℤ) - (wy u.1 u.2.2 : ℤ)
  let q (u : PinIndex t L) := if u ∈ S then (F u - T u + (B : ℤ) + 2).toNat else 0
  have hround (u : PinIndex t L) :
      Z L u + ⌈a⌉ * u.2.1.val + ⌈b⌉ * u.2.2.val -
        (qx u.1 u.2.1 : ℤ) - (qy u.1 u.2.2 : ℤ) = F u := by
    dsimp only [qx, qy, F]
    rw [Int.natCast_add, Int.natCast_add, (stripRounding_spec a _).1, (stripRounding_spec b _).1]
    ring
  have hcorr {u : PinIndex t L} (hu : u ∈ S) :
      (q u : ℤ) = F u - T u + (B : ℤ) + 2 ∧ q u ≤ 2 * B + 4 := by
    have habs := abs_le.mp (hnear u hu)
    have hax := Int.floor_le (a * (u.2.1.val : ℝ))
    have hay := Int.floor_le (b * (u.2.2.val : ℝ))
    have hbx := Int.lt_floor_add_one (a * (u.2.1.val : ℝ))
    have hby := Int.lt_floor_add_one (b * (u.2.2.val : ℝ))
    let d : ℤ := F u - T u + (B : ℤ) + 2
    have hlo : (0 : ℝ) ≤ (d : ℝ) := by
      dsimp [d, F]
      push_cast
      dsimp [f, score] at habs
      linarith only [habs.2, hbx, hby]
    have hhi : (d : ℝ) ≤ 2 * (B : ℝ) + 4 := by
      dsimp [d, F]
      push_cast
      dsimp [f, score] at habs
      linarith only [habs.1, hax, hay]
    have hnn : 0 ≤ d := by exact_mod_cast hlo
    have hle : d ≤ 2 * (B : ℤ) + 4 := by exact_mod_cast hhi
    simp only [q, if_pos hu]
    change (d.toNat : ℤ) = d ∧ d.toNat ≤ 2 * B + 4
    exact ⟨Int.toNat_of_nonneg hnn, by omega⟩
  refine ⟨⌈a⌉, ⌈b⌉, qx, qy, q, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Int.ceil_nonneg ha.1, Int.ceil_le.mpr (by exact_mod_cast ha.2)⟩
  · refine ⟨?_, Int.ceil_le.mpr (by push_cast; exact hb.2)⟩
    have h := hb.1.trans (Int.le_ceil b)
    exact_mod_cast h
  · intro u j
    have hx := (stripRounding_spec a j).2
    have hy := (stripRounding_spec b j).2
    have hw := hshift u j
    dsimp [qx, qy]
    omega
  · intro u
    by_cases hu : u ∈ S
    · exact (hcorr hu).2
    · simp [q, hu]
  · intro u hu v hv he
    change _ - _ = _ - _ at he
    rw [hround u, hround v, (hcorr hu).1, (hcorr hv).1] at he
    exact hinj hu hv (by omega)
  · have hc : (S.card : ℝ) + (overflow (goodPins (L := L) good) f B : ℝ) =
        (good.card : ℝ) * (L : ℝ) ^ 2 := by
      rw [goodPins_card] at hcard
      exact_mod_cast hcard
    change (overflow (goodPins (L := L) good) f B : ℝ) ≤ _ at hover
    nlinarith only [hc, hover]


end

section

private theorem projection_sub (a b : ℝ) (p q : ℝ²) :
    projection a b (p - q) = projection a b p - projection a b q := by
  simp only [projection, PiLp.sub_apply]
  ring

private theorem projection_pin {t L : ℕ} (r c : Fin t → ℝ²) (u : PinIndex t L) (a b : ℝ) :
    2 * projection a b (pin r c u) =
      projection a b (r u.1.1 + c u.1.2) + a * u.2.1.val + b * u.2.2.val := by
  have h := congrArg (projection a b) (twice_pin r c u)
  simp only [projection, PiLp.add_apply, intPoint, planePoint_zero, planePoint_one,
    Int.cast_natCast] at h ⊢
  linear_combination h

/-- Strip corrections of order L and bounded individual corrections fit within L² new points. -/
private theorem correct_labels (t B : ℕ) :
    ∀ᶠ L : ℕ in atTop,
    ∀ (r c : Fin t → ℝ²), tags L r c →
    ∀ P : Finset ℝ², configuration L r c ⊆ P →
    ∀ (qx qy : Block t → Fin L → ℕ) (q : PinIndex t L → ℕ),
      (∀ u j, qx u j ≤ 4 * L ∧ qy u j ≤ 4 * L) → (∀ u, q u ≤ B) →
      ∃ Q : Finset ℝ², P ⊆ Q ∧ Q.card ≤ P.card + L ^ 2 ∧ ∃ C : ℤ,
        ∀ u : PinIndex t L, (distinctDistancesFrom Q (pin r c u) : ℤ) =
          distinctDistancesFrom P (pin r c u) + C -
          (qx u.1 u.2.1 : ℤ) - (qy u.1 u.2.2 : ℤ) - (q u : ℤ) := by
  classical
  let K := Fintype.card (Block t)
  obtain ⟨d, hd, hrow⟩ := row_budget K
  obtain ⟨e, he, hind⟩ := individual_budget K B
  filter_upwards [hrow, hind, eventually_gt_atTop 0] with L hrow hind hL
  intro r c htags P hP qx qy q hq hq'
  let tag (u : Block t) := r u.1 + c u.2
  have hbase (a b : ℝ) (h : ∀ u v : Block t, u ≠ v → ∀ z : ℤ,
        projection a b (tag u - tag v) ≠ z) :
      ∀ u v : Block t, ∀ z : ℤ, projection a b (tag u) - projection a b (tag v) = z →
        u = v := by
    intro u v z heq
    by_contra! hne
    exact h u v hne z ((projection_sub a b _ _).trans heq)
  have hx := hbase 1 0 (fun u v h z => by
    simpa [projection, tag] using (htags u v h z).1)
  have hy := hbase 0 1 (fun u v h z => by
    simpa [projection, tag] using (htags u v h z).2.1)
  have hxy := hbase 1 L (fun u v h z => by
    simpa [projection, tag] using (htags u v h z).2.2)
  let code (w : Fin L × Fin L) : Fin (L ^ 2) :=
    ⟨L * w.2.val + w.1.val, by
      have hm := Nat.mul_le_mul_left L (Nat.succ_le_of_lt w.2.isLt)
      rw [Nat.mul_succ] at hm
      rw [pow_two]
      have h₁ := w.1.isLt
      omega⟩
  have hcode : Function.Injective code := by
    intro w v h
    have hh : L * w.2.val + w.1.val = L * v.2.val + v.1.val :=
      congrArg (fun j : Fin (L ^ 2) => j.val) h
    exact Prod.ext (radix_injective hh).2 (Fin.ext (radix_injective hh).1)
  let values (u : Block t) (j : Fin (L ^ 2)) : ℕ :=
    if h : ∃ w, code w = j then q (u, Classical.choose h) else 0
  have hvalues (u : Block t) (j : Fin (L ^ 2)) : values u j ≤ B := by
    dsimp [values]
    split
    · exact hq' _
    · omega
  have heval (u : PinIndex t L) : values u.1 (code u.2) = q u := by
    dsimp [values]
    split
    · rename_i h
      rw [hcode (Classical.choose_spec h)]
    · rename_i h
      exact (h ⟨u.2, rfl⟩).elim
  obtain ⟨P₁, hP₁, hcard₁, C₁, h₁⟩ := extend_labelled hd P 1 0 (by norm_num)
    (projection 1 0 ∘ tag) hx qx (fun u j => (hq u j).1)
  obtain ⟨P₂, hP₂, hcard₂, C₂, h₂⟩ := extend_labelled hd P₁ 0 1 (by norm_num)
    (projection 0 1 ∘ tag) hy qy (fun u j => (hq u j).2)
  obtain ⟨Q, hQ, hcard₃, C₃, h₃⟩ := extend_labelled he P₂ 1 L (by positivity)
    (projection 1 L ∘ tag) hxy values hvalues
  refine ⟨Q, hP₁.trans (hP₂.trans hQ), ?_, C₁ + C₂ + C₃, ?_⟩
  · change P₁.card ≤ P.card + 4 * L * (2 ^ d * d + K * (L / d + 1)) at hcard₁
    change P₂.card ≤ P₁.card + 4 * L * (2 ^ d * d + K * (L / d + 1)) at hcard₂
    change Q.card ≤ P₂.card + B * (2 ^ e * e + K * (L ^ 2 / e + 1)) at hcard₃
    omega
  · intro u
    have hp := hP (mem_configuration r c u)
    have hx_pin : 2 * projection 1 0 (pin r c u) =
        (projection 1 0 ∘ tag) u.1 + u.2.1.val := by
      simpa [tag] using projection_pin r c u 1 0
    have hy_pin : 2 * projection 0 1 (pin r c u) =
        (projection 0 1 ∘ tag) u.1 + u.2.2.val := by
      simpa [tag] using projection_pin r c u 0 1
    have hxy_pin : 2 * projection 1 L (pin r c u) =
        (projection 1 L ∘ tag) u.1 + (code u.2).val := by
      unfold code
      push_cast
      have h := projection_pin r c u 1 L
      dsimp [tag, Function.comp_def]
      linarith
    rw [h₃ _ (hP₂ (hP₁ hp)) u.1 _ hxy_pin, h₂ _ (hP₁ hp) u.1 _ hy_pin,
      h₁ _ hp u.1 _ hx_pin, heval]
    ring

private theorem square_configurations (h₁ : Coarse) (h₂ : IntegerSelection) {t : ℕ}
    (ht : 0 < t) (htEven : Even t) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ L : ℕ in atTop, ∃ Q : Finset ℝ²,
      Q.card ≤ (t ^ 2 + 50 * t + 1) * L ^ 2 ∧
      (1 - δ) * ((t - 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (diversity Q : ℝ) := by
  obtain ⟨good, D, η, r, c, hg, hinjD, hD, hη, hcoarse⟩ := h₁ t ht htEven
  obtain ⟨B, hB⟩ := h₂ t δ ht hδ hδ₁
  let Z (L : ℕ) (u : PinIndex t L) : ℤ :=
    distinctDistancesFrom (configuration L (r L) (c L)) (pin (r L) (c L) u)
  have hZ : ∀ᶠ L : ℕ in atTop, ∀ u : PinIndex t L,
      |(Z L u : ℝ) - (D u.1 : ℝ) * (L : ℝ) ^ 2| ≤ η L * (L : ℝ) ^ 2 := by
    filter_upwards [hcoarse] with L hL u
    simpa only [Z, Int.cast_natCast] using hL.2 u
  filter_upwards [hcoarse, hB good D Z η hinjD hD hη hZ, correct_labels t B, eventually_gt_atTop 0]
    with L htags hselection hcorrection hL
  obtain ⟨a, b, qx, qy, q, S, ha, hb, hqx, hq, hS, hy⟩ := hselection
  let P := configuration L (r L) (c L)
  have hsep := separated_of_tags htags.1
  obtain ⟨P₁, hP₁, hcard₁, C₁, hcounts₁⟩ := extend_affine hL (r L) (c L) hsep a b ha hb P
  obtain ⟨Q, hQ, hcard₂, C₂, hcounts₂⟩ := hcorrection (r L) (c L) htags.1 P₁ hP₁ qx qy q hqx hq
  have hcountsᵢ (u : PinIndex t L) :
      (distinctDistancesFrom Q (pin (r L) (c L) u) : ℤ) =
        (Z L u + a * u.2.1.val + b * u.2.2.val - (qx u.1 u.2.1 : ℤ) -
          (qy u.1 u.2.2 : ℤ) - (q u : ℤ)) + (C₁ + C₂) := by
    rw [hcounts₂ u, hcounts₁ _ (mem_configuration (r L) (c L) u)
      u.1.1 u.1.2 u.2.1 u.2.2 (twice_pin (r L) (c L) u)]
    change Z L u + C₁ + a * _ + b * _ + C₂ - _ - _ - _ = _
    ring
  have hdiv : S.card ≤ diversity Q := by
    apply diversity_le_of_image S Q (pin (r L) (c L))
    · intro u _
      exact hQ (hP₁ (mem_configuration (r L) (c L) u))
    · intro u hu v hv he
      apply hS hu hv
      have he' : (distinctDistancesFrom Q (pin (r L) (c L) u) : ℤ) =
          (distinctDistancesFrom Q (pin (r L) (c L) v) : ℤ) := by exact_mod_cast he
      rw [hcountsᵢ, hcountsᵢ] at he'
      exact add_right_cancel he'
  have hgr : ((t - 1 : ℕ) : ℝ) ^ 2 ≤ (good.card : ℝ) := by exact_mod_cast hg
  refine ⟨Q, ?_, ?_⟩
  · have hc := configuration_card_le L (r L) (c L)
    calc
      Q.card ≤ P₁.card + L ^ 2 := hcard₂
      _ ≤ P.card + 50 * t * L ^ 2 + L ^ 2 := Nat.add_le_add_right hcard₁ _
      _ ≤ t ^ 2 * L ^ 2 + 50 * t * L ^ 2 + L ^ 2 :=
        Nat.add_le_add_right (Nat.add_le_add_right hc _) _
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr (by linarith))
      (sq_nonneg _)).trans (hy.trans (by exact_mod_cast hdiv))

private theorem assemble : Coarse → IntegerSelection → type_of% @Erdos653.erdos_653 := by
  intro h₁ h₂
  apply of_witnesses
  intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ' : δ ≤ 1 / 4 := min_le_right _ _
  have hδ₁ : δ < 1 := by linarith
  have hδε : δ ≤ ε / 3 := min_le_left _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (53 / δ)
  let t : ℕ := 2 * (m + 1)
  have ht : 0 < t := by simp [t]
  have htEven : Even t := ⟨m + 1, by unfold t; ring⟩
  have htm : (m : ℝ) ≤ (t : ℝ) := by
    dsimp [t]
    push_cast
    linarith [show 0 ≤ (m : ℝ) by positivity]
  have hlarge : (53 : ℝ) < δ * t := by
    calc
      (53 : ℝ) < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      _ ≤ (t : ℝ) * δ := mul_le_mul_of_nonneg_right htm hδ.le
      _ = _ := mul_comm _ _
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hcast : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
  have hc : 0 < (1 - 2 * δ : ℝ) := by linarith
  have hgap : (1 - 2 * δ) * ((t ^ 2 + 50 * t + 1 : ℕ) : ℝ) <
      (1 - δ) * ((t - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hcast]
    push_cast
    have hlarge' := mul_lt_mul_of_pos_right hlarge htR
    have hdt := mul_nonneg hδ.le htR.le
    nlinarith only [hlarge', hdt, hδ, htR]
  have hev := eventual_of_squares (A := t ^ 2 + 50 * t + 1) (by positivity) hc hgap
    (square_configurations h₁ h₂ ht htEven hδ hδ₁)
  filter_upwards [hev] with n hn
  obtain ⟨P, hp, hy⟩ := hn
  exact ⟨P, hp, (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hy⟩

theorem main : H1 → H2 → type_of% @Erdos653.erdos_653 := by
  intro h₁ h₂
  exact assemble (coarse_of_box_estimates h₁) (integer_of_bins h₂)

end

end OMA.R_Erdos653_erdos_653_R2
end

section
/-!
# Shifted-grid norm estimates for Erdős 653

The Gaussian-integer estimates below are adapted from Liam Kruer and Jensen
Kohlmeyer (gus), Conjectures.io, result 257ce6dd-e3e5-4169-9d7e-2811092977ca,
https://conjectures.io/results/257ce6dd-e3e5-4169-9d7e-2811092977ca/solution.
The SHA-256 of the original Main.lean is
f3b51c0df8d3c8fb5ad2b71b01474345fc3dece2d1bd37c9d60b45acc711fde4.

We strengthen their residue selection by excluding three coordinate lines and
transfer the resulting disk counts to the project's full difference square.
The low palette gains at most one norm from zero. For prime distribution we use the convolution of the character modulo four
with the von Mangoldt function. Its bounded partial sums, together with
Chebyshev's estimate and summation by parts, give both of the required
progression estimates. A fixed multiplicative interval replaces the dyadic
interval in the original prime selection.

The source construction credits Prime Number Theorem and More, organized by
Alex Kontorovich and Terence Tao, https://github.com/AlexKontorovich/PrimeNumberTheoremAnd,
revision a5154676af9aa3095150ee410cdda80555aa0642. We have also consulted
its IEANTN/Mertens.lean for the classical unsigned Mertens estimate.
The applicable Apache License follows.
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- Source: DistanceCounts/Core.lean
section
/-! Positive pinned-distance counts and the epsilon formulation used by the construction. -/

noncomputable section

namespace DistanceCounts


end DistanceCounts
end
end

-- Source: DistanceCounts/GaussianNorm.lean
section
/-! Inert-prime residues and exact denominators of rational squared distances. -/

noncomputable section

namespace DistanceCounts.GaussianNorm

/-- The actual Gaussian residue class, not a coordinatewise surrogate. -/
def residue (p : ℕ) (z : GaussianInt) :
    GaussianInt ⧸ Ideal.span ({(p : GaussianInt)} : Set GaussianInt) :=
  Ideal.Quotient.mk _ z

/-- Being nonzero modulo a rational integer is exactly Gaussian nondivisibility. -/
theorem residue_ne_zero_iff (p : ℕ) (z : GaussianInt) :
    residue p z ≠ 0 ↔ ¬(p : GaussianInt) ∣ z := by
  simp only [residue, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Adding an integer-grid difference to `z/q` preserves every residue at a
prime factor of `q`. This is the arithmetic uniformity over pins in §3.3. -/
theorem residue_add_denominator_mul (p q : ℕ) (hpq : p ∣ q) (z w : GaussianInt) :
    residue p (z + (q : GaussianInt) * w) = residue p z := by
  apply Ideal.Quotient.eq.2
  apply Ideal.mem_span_singleton.2
  have hcast : (p : GaussianInt) ∣ (q : GaussianInt) := by
    obtain ⟨k, hk⟩ := hpq
    exact ⟨(k : GaussianInt), by exact_mod_cast hk⟩
  simpa only [add_sub_cancel_left] using dvd_mul_of_dvd_left hcast w

/-- An inert rational prime divides a Gaussian norm precisely when it divides
its Gaussian argument. The forward implication uses primality and conjugation. -/
theorem inert_dvd_norm_iff (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (z : GaussianInt) : (p : ℤ) ∣ z.norm ↔ (p : GaussianInt) ∣ z := by
  have hprime : Prime (p : GaussianInt) :=
    @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p ⟨hp⟩ hp3
  constructor
  · intro h
    have hc : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by
      simpa only [Int.cast_natCast] using
        (Zsqrtd.intCast_dvd_intCast (p : ℤ) z.norm).2 h
    rw [Zsqrtd.norm_eq_mul_conj] at hc
    rcases hprime.dvd_or_dvd hc with hz | hz
    · exact hz
    · obtain ⟨w, hw⟩ := hz
      refine ⟨star w, ?_⟩
      simpa [mul_comm] using congrArg star hw
  · intro h
    apply (Zsqrtd.intCast_dvd_intCast (p : ℤ) z.norm).1
    change (p : GaussianInt) ∣ (z.norm : GaussianInt)
    rw [Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_of_dvd_left h (star z)

/-- The natural-valued norm version used by rational reduction. -/
theorem inert_dvd_natNorm_iff (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (z : GaussianInt) : p ∣ z.norm.natAbs ↔ (p : GaussianInt) ∣ z := by
  rw [← Int.natCast_dvd, inert_dvd_norm_iff p hp hp3 z]


end DistanceCounts.GaussianNorm
end
end

-- Source: DistanceCounts/OffsetSeparation.lean
section
/-! Prime-denominator separation. Integer arrays are unrestricted; all separation
comes from the fixed rational offsets and their explicit nonzero residues. -/

noncomputable section
open scoped BigOperators

namespace DistanceCounts.OffsetSeparation

/-- The actual rational vector represented by a Gaussian numerator. -/
def rationalOffset (z : GaussianInt) (p : ℕ) : ℚ × ℚ :=
  ((z.re : ℚ) / p, (z.im : ℚ) / p)


/-- Signed multiplicity of an index in the difference of two pairs. -/
def pairCoefficient {I : Type*} [DecidableEq I] (i j a b k : I) : ℤ :=
  (if k = i then 1 else 0) + (if k = j then 1 else 0) -
    (if k = a then 1 else 0) - (if k = b then 1 else 0)


theorem pairCoefficient_sum {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℚ) (i j a b : I) :
    (∑ k, (pairCoefficient i j a b k : ℚ) * r k) =
      r i + r j - r a - r b := by
  simp [pairCoefficient, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul]


end DistanceCounts.OffsetSeparation
end
end

-- Source: DistanceCounts/Geometry.lean
section
/-! Exact Euclidean identities and distant horizontal control lines. -/

noncomputable section

namespace DistanceCounts


end DistanceCounts
end
end

-- Source: DistanceCounts/LineCount.lean
section
/-! Exact midpoint collision counts and the Euclidean line-control extension identity. -/

noncomputable section

namespace DistanceCounts


end DistanceCounts
end
end

-- Source: DistanceCounts/ObliqueLine.lean
section
/-! Arbitrarily oriented Euclidean control lines and their exact extension count. -/

noncomputable section

namespace DistanceCounts


end DistanceCounts
end
end

-- Source: DistanceCounts/GridPairs.lean
section
/-! Exact grid displacement counts and finite maximum-norm kernel estimates. -/

noncomputable section

namespace DistanceCounts
namespace GridPairs

open Finset
open scoped Classical


end GridPairs
end DistanceCounts
end
end

-- Source: DistanceCounts/CoarseGrid.lean
section
noncomputable section

namespace DistanceCounts.CoarseGrid

open OffsetSeparation

/-- The two prime indices present in a coarse block. -/
def blockAxes {t : ℕ} (b : Fin t × Fin t) : Finset (Fin t ⊕ Fin t) :=
  {.inl b.1, .inr b.2}

/-- Shared row and column denominators cancel before a modulus is formed. -/
def pairSupport {t : ℕ} (b c : Fin t × Fin t) : Finset (Fin t ⊕ Fin t) :=
  (blockAxes b \ blockAxes c) ∪ (blockAxes c \ blockAxes b)

/-- Orientation is pin minus target, matching `sqDist` coordinate differences. -/
def pairSign {t : ℕ} (b c : Fin t × Fin t) (i : Fin t ⊕ Fin t) : ℤ :=
  (if i ∈ blockAxes b then 1 else 0) - (if i ∈ blockAxes c then 1 else 0)

theorem blockAxes_card {t : ℕ} (b : Fin t × Fin t) : (blockAxes b).card = 2 := by
  simp [blockAxes]

theorem pairSupport_card_le_four {t : ℕ} (b c : Fin t × Fin t) :
    (pairSupport b c).card ≤ 4 := by
  have h₁ : (blockAxes b \ blockAxes c).card ≤ 2 := by
    calc
      _ ≤ (blockAxes b).card := Finset.card_le_card Finset.sdiff_subset
      _ = 2 := blockAxes_card b
  have h₂ : (blockAxes c \ blockAxes b).card ≤ 2 := by
    calc
      _ ≤ (blockAxes c).card := Finset.card_le_card Finset.sdiff_subset
      _ = 2 := blockAxes_card c
  exact (Finset.card_union_le _ _).trans (by omega)


end DistanceCounts.CoarseGrid
end
end

-- Source: DistanceCounts/GaussianResidues.lean
section
noncomputable section

namespace DistanceCounts.GaussianResidues

abbrev Residue (q : ℕ) :=
  GaussianInt ⧸ Ideal.span ({(q : GaussianInt)} : Set GaussianInt)

/-- Integer coordinates characterize equality in the actual Gaussian quotient. -/
theorem residue_eq_iff (q : ℕ) (z w : GaussianInt) :
    GaussianNorm.residue q z = GaussianNorm.residue q w ↔
      (z.re : ZMod q) = (w.re : ZMod q) ∧
      (z.im : ZMod q) = (w.im : ZMod q) := by
  rw [GaussianNorm.residue, GaussianNorm.residue, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  have h := Zsqrtd.intCast_dvd (q : ℤ) (z - w)
  simp only [Int.cast_natCast, Zsqrtd.re_sub, Zsqrtd.im_sub] at h
  rw [h]
  constructor
  · rintro ⟨hr, hi⟩
    constructor
    · apply sub_eq_zero.mp
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re - w.re) q).2 hr
    · apply sub_eq_zero.mp
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.im - w.im) q).2 hi
  · rintro ⟨hr, hi⟩
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1
      simpa [hr]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1
      simpa [hi]

/-- This is a map of sets, not a map to the coordinatewise product ring. -/
def coordinates (q : ℕ) (a : Residue q) : ZMod q × ZMod q :=
  ((Quotient.out a).re, (Quotient.out a).im)

theorem coordinates_residue (q : ℕ) (z : GaussianInt) :
    coordinates q (GaussianNorm.residue q z) = ((z.re : ZMod q), (z.im : ZMod q)) := by
  apply Prod.ext
  · exact ((residue_eq_iff q _ _).1 (Ideal.Quotient.mk_out _)).1
  · exact ((residue_eq_iff q _ _).1 (Ideal.Quotient.mk_out _)).2

theorem coordinates_injective (q : ℕ) : Function.Injective (coordinates q) := by
  intro a b h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply (residue_eq_iff q z w).2
  change coordinates q (GaussianNorm.residue q z) =
    coordinates q (GaussianNorm.residue q w) at h
  rw [coordinates_residue, coordinates_residue] at h
  exact Prod.mk.inj h

/-- The genuine underlying-set equivalence; multiplication is described below. -/
def coordinateEquiv (q : ℕ) : Residue q ≃ ZMod q × ZMod q where
  toFun := coordinates q
  invFun v := GaussianNorm.residue q ⟨ZMod.cast v.1, ZMod.cast v.2⟩
  left_inv a := by
    apply coordinates_injective q
    change coordinates q
      (GaussianNorm.residue q ⟨ZMod.cast (coordinates q a).1,
        ZMod.cast (coordinates q a).2⟩) = coordinates q a
    rw [coordinates_residue]
    exact Prod.ext (ZMod.intCast_zmod_cast _) (ZMod.intCast_zmod_cast _)
  right_inv v := by
    change coordinates q (GaussianNorm.residue q ⟨ZMod.cast v.1, ZMod.cast v.2⟩) = v
    rw [coordinates_residue]
    exact Prod.ext (ZMod.intCast_zmod_cast _) (ZMod.intCast_zmod_cast _)

theorem finite_residue (q : ℕ) (hq : 0 < q) : Finite (Residue q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact Finite.of_injective (coordinates q) (coordinates_injective q)

theorem card_residue (q : ℕ) : Nat.card (Residue q) = q ^ 2 := by
  rw [Nat.card_congr (coordinateEquiv q)]
  simp [Nat.card_prod, pow_two]

theorem coordinates_zero (q : ℕ) : coordinates q 0 = (0, 0) := by
  simpa [GaussianNorm.residue] using coordinates_residue q 0

theorem coordinates_one (q : ℕ) : coordinates q 1 = (1, 0) := by
  simpa [GaussianNorm.residue] using coordinates_residue q 1

theorem coordinates_mul (q : ℕ) (a b : Residue q) :
    coordinates q (a * b) =
      ((coordinates q a).1 * (coordinates q b).1 -
        (coordinates q a).2 * (coordinates q b).2,
       (coordinates q a).1 * (coordinates q b).2 +
        (coordinates q a).2 * (coordinates q b).1) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  change coordinates q (GaussianNorm.residue q (z * w)) =
    ((coordinates q (GaussianNorm.residue q z)).1 *
        (coordinates q (GaussianNorm.residue q w)).1 -
      (coordinates q (GaussianNorm.residue q z)).2 *
        (coordinates q (GaussianNorm.residue q w)).2,
     (coordinates q (GaussianNorm.residue q z)).1 *
        (coordinates q (GaussianNorm.residue q w)).2 +
      (coordinates q (GaussianNorm.residue q z)).2 *
        (coordinates q (GaussianNorm.residue q w)).1)
  simp [coordinates_residue, Zsqrtd.re_mul, Zsqrtd.im_mul, sub_eq_add_neg]

/-- Conjugation induced by Gaussian conjugation on the quotient. -/
def conjugate (q : ℕ) (a : Residue q) : Residue q :=
  (coordinateEquiv q).symm ((coordinates q a).1, -(coordinates q a).2)

theorem coordinates_conjugate (q : ℕ) (a : Residue q) :
    coordinates q (conjugate q a) = ((coordinates q a).1, -(coordinates q a).2) :=
  (coordinateEquiv q).apply_symm_apply _

theorem conjugate_residue (q : ℕ) (z : GaussianInt) :
    conjugate q (GaussianNorm.residue q z) = GaussianNorm.residue q (star z) := by
  apply coordinates_injective q
  simp [coordinates_conjugate, coordinates_residue]

/-- Reduction of the actual Gaussian norm. -/
def norm (q : ℕ) (a : Residue q) : ZMod q :=
  (coordinates q a).1 ^ 2 + (coordinates q a).2 ^ 2

theorem norm_residue (q : ℕ) (z : GaussianInt) :
    norm q (GaussianNorm.residue q z) = (z.norm : ZMod q) := by
  simp [norm, coordinates_residue, Zsqrtd.norm]
  ring


/-- A counting lemma whose finiteness hypotheses are local to its use. -/
private theorem card_le_fibers {A B : Type*} [Finite A] [Fintype B]
    (f : A → B) (k : ℕ) (h : ∀ b, Nat.card {a // f a = b} ≤ k) :
    Nat.card A ≤ Fintype.card B * k := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    ∑ b, Nat.card {a // f a = b} ≤ ∑ _ : B, k := Finset.sum_le_sum fun b _ => h b
    _ = Fintype.card B * k := by simp

/-- Over a domain, a square has at most two roots, including characteristic two. -/
private theorem card_square_fiber {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    (t : K) : Nat.card {x : K // x ^ 2 = t} ≤ 2 := by
  classical
  by_cases ht : ∃ x : K, x ^ 2 = t
  · obtain ⟨r, hr⟩ := ht
    let f : {x : K // x ^ 2 = t} → Bool := fun x => decide (x.1 = r)
    have hx (x : {x : K // x ^ 2 = t}) : x.1 = r ∨ x.1 = -r := by
      have hm : (x.1 - r) * (x.1 + r) = 0 := by
        calc
          _ = x.1 ^ 2 - r ^ 2 := by ring
          _ = 0 := by rw [x.2, hr, sub_self]
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · right
        linear_combination h
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      have hd : (x.1 = r) ↔ (y.1 = r) := by simpa [f] using h
      rcases hx x with hxr | hxr
      · exact hxr.trans (hd.mp hxr).symm
      · rcases hx y with hy | hy
        · exact (hd.mpr hy).trans hy.symm
        · exact hxr.trans hy.symm
    simpa using Nat.card_le_card_of_injective f hf
  · haveI : IsEmpty {x : K // x ^ 2 = t} := ⟨fun x => ht ⟨x.1, x.2⟩⟩
    simp

/-- Every norm fiber in the real prime quotient has at most `2p` elements. -/
theorem card_norm_fiber_prime (p : ℕ) (hp : p.Prime) (t : ZMod p) :
    Nat.card {a : Residue p // norm p a = t} ≤ 2 * p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (Residue p) := finite_residue p hp.pos
  let f : {a : Residue p // norm p a = t} → ZMod p :=
    fun a => (coordinates p a.1).2
  have hb (y : ZMod p) : Nat.card {a // f a = y} ≤ 2 := by
    let g : {a // f a = y} → {x : ZMod p // x ^ 2 = t - y ^ 2} :=
      fun a => ⟨(coordinates p a.1.1).1, by
        have ha := a.1.2
        change (coordinates p a.1.1).1 ^ 2 + (coordinates p a.1.1).2 ^ 2 = t at ha
        have hy : (coordinates p a.1.1).2 = y := a.2
        rw [hy] at ha
        exact eq_sub_of_add_eq ha⟩
    have hg : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      apply coordinates_injective p
      exact Prod.ext (congrArg Subtype.val h) (a.2.trans b.2.symm)
    exact (Nat.card_le_card_of_injective g hg).trans (card_square_fiber _)
  simpa [ZMod.card, Nat.mul_comm] using card_le_fibers f 2 hb

/-- A nonzero homogeneous linear equation cuts out at most one point above
each value of one coordinate. -/
theorem card_linear_fiber_prime (p : ℕ) (hp : p.Prime) (u v : ZMod p)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    Nat.card {a : Residue p //
      u * (coordinates p a).1 + v * (coordinates p a).2 = 0} ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases huv with hu | hv
  · let f : {a : Residue p //
        u * (coordinates p a).1 + v * (coordinates p a).2 = 0} → ZMod p :=
      fun a => (coordinates p a.1).2
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      apply coordinates_injective p
      apply Prod.ext
      · apply mul_left_cancel₀ hu
        have ha := a.2
        have hb := b.2
        change (coordinates p a.1).2 = (coordinates p b.1).2 at h
        rw [h] at ha
        linear_combination ha - hb
      · exact h
    simpa using Nat.card_le_card_of_injective f hf
  · let f : {a : Residue p //
        u * (coordinates p a).1 + v * (coordinates p a).2 = 0} → ZMod p :=
      fun a => (coordinates p a.1).1
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      apply coordinates_injective p
      apply Prod.ext
      · exact h
      · apply mul_left_cancel₀ hv
        have ha := a.2
        have hb := b.2
        change (coordinates p a.1).1 = (coordinates p b.1).1 at h
        rw [h] at ha
        linear_combination ha - hb
    simpa using Nat.card_le_card_of_injective f hf

theorem ratio_equation_coordinates (p : ℕ) (a b c : Residue p) :
    a * b = conjugate p a * c ↔
      ((coordinates p b).1 - (coordinates p c).1) * (coordinates p a).1 -
        ((coordinates p b).2 + (coordinates p c).2) * (coordinates p a).2 = 0 ∧
      ((coordinates p b).2 - (coordinates p c).2) * (coordinates p a).1 +
        ((coordinates p b).1 + (coordinates p c).1) * (coordinates p a).2 = 0 := by
  rw [← (coordinates_injective p).eq_iff, coordinates_mul, coordinates_mul,
    coordinates_conjugate, Prod.mk.injEq]
  constructor
  · rintro ⟨hr, hi⟩
    constructor
    · linear_combination hr
    · linear_combination hi
  · rintro ⟨hr, hi⟩
    constructor
    · linear_combination hr
    · linear_combination hi

/-- No division by `a` is involved: the bound includes the zero solution. -/
theorem card_ratio_fiber_prime (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (b c : Residue p) (hb : b ≠ 0) :
    Nat.card {a : Residue p // a * b = conjugate p a * c} ≤ p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (Residue p) := finite_residue p hp.pos
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  let u := (coordinates p b).1 - (coordinates p c).1
  let v := -((coordinates p b).2 + (coordinates p c).2)
  let s := (coordinates p b).2 - (coordinates p c).2
  let t := (coordinates p b).1 + (coordinates p c).1
  have hnonzero : (u ≠ 0 ∨ v ≠ 0) ∨ (s ≠ 0 ∨ t ≠ 0) := by
    by_contra h
    have hh : u = 0 ∧ v = 0 ∧ s = 0 ∧ t = 0 := by tauto
    rcases hh with ⟨hu, hv, hs, ht⟩
    apply hb
    apply coordinates_injective p
    rw [coordinates_zero]
    apply Prod.ext
    · have hz : (2 : ZMod p) * (coordinates p b).1 = 0 := by
        dsimp [u] at hu
        dsimp [t] at ht
        linear_combination hu + ht
      exact (mul_eq_zero.mp hz).resolve_left htwo
    · have hz : (2 : ZMod p) * (coordinates p b).2 = 0 := by
        dsimp [v] at hv
        dsimp [s] at hs
        linear_combination hs - hv
      exact (mul_eq_zero.mp hz).resolve_left htwo
  rcases hnonzero with h | h
  · let f : {a : Residue p // a * b = conjugate p a * c} →
        {a : Residue p // u * (coordinates p a).1 + v * (coordinates p a).2 = 0} :=
      fun a => ⟨a.1, by
        have ha := ((ratio_equation_coordinates p a.1 b c).1 a.2).1
        dsimp [u, v]
        linear_combination ha⟩
    have hf : Function.Injective f := by
      intro a a' haa
      apply Subtype.ext
      exact congrArg
        (fun x : {a : Residue p //
          u * (coordinates p a).1 + v * (coordinates p a).2 = 0} => x.1) haa
    exact (Nat.card_le_card_of_injective f hf).trans
      (card_linear_fiber_prime p hp u v h)
  · let f : {a : Residue p // a * b = conjugate p a * c} →
        {a : Residue p // s * (coordinates p a).1 + t * (coordinates p a).2 = 0} :=
      fun a => ⟨a.1, ((ratio_equation_coordinates p a.1 b c).1 a.2).2⟩
    have hf : Function.Injective f := by
      intro a a' haa
      apply Subtype.ext
      exact congrArg
        (fun x : {a : Residue p //
          s * (coordinates p a).1 + t * (coordinates p a).2 = 0} => x.1) haa
    exact (Nat.card_le_card_of_injective f hf).trans
      (card_linear_fiber_prime p hp s t h)

theorem norm_ne_zero_iff_inert (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (a : Residue p) : norm p a ≠ 0 ↔ a ≠ 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  change norm p (GaussianNorm.residue p z) ≠ 0 ↔ GaussianNorm.residue p z ≠ 0
  rw [norm_residue, GaussianNorm.residue_ne_zero_iff,
    ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, GaussianNorm.inert_dvd_norm_iff p hp hp3]

/-- Nonzero classes are precisely the units in an inert prime quotient. -/
theorem isUnit_iff_ne_zero_inert (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3)
    (a : Residue p) : IsUnit a ↔ a ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro ha hz
    obtain ⟨w, hw⟩ := ha.exists_right_inv
    rw [hz, zero_mul] at hw
    have hc := congrArg (fun a => (coordinates p a).1) hw
    simpa [coordinates_zero, coordinates_one] using hc
  · intro ha
    have hn := (norm_ne_zero_iff_inert p hp hp3 a).2 ha
    let w := (coordinateEquiv p).symm
      ((coordinates p a).1 / norm p a, -(coordinates p a).2 / norm p a)
    apply IsUnit.of_mul_eq_one w
    apply coordinates_injective p
    rw [coordinates_mul, coordinates_one]
    have hw : coordinates p w =
        ((coordinates p a).1 / norm p a, -(coordinates p a).2 / norm p a) :=
      (coordinateEquiv p).apply_symm_apply _
    rw [hw]
    apply Prod.ext
    · dsimp
      field_simp [hn]
      simp only [norm]
      ring
    · dsimp
      ring

theorem card_nonzero (q : ℕ) (hq : 0 < q) :
    Nat.card {a : Residue q // a ≠ 0} = q ^ 2 - 1 := by
  classical
  letI : Finite (Residue q) := finite_residue q hq
  letI : Fintype (Residue q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, card_residue]

theorem card_units_inert (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    Nat.card {a : Residue p // IsUnit a} = p ^ 2 - 1 := by
  have h : {a : Residue p // IsUnit a} ≃ {a : Residue p // a ≠ 0} :=
    Equiv.subtypeEquivRight (fun a => isUnit_iff_ne_zero_inert p hp hp3 a)
  rw [Nat.card_congr h, card_nonzero p hp.pos]

theorem card_unit_group_inert (p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    Nat.card (Residue p)ˣ = p ^ 2 - 1 := by
  let f : (Residue p)ˣ → {a : Residue p // IsUnit a} := fun u => ⟨u, u.isUnit⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      apply Units.ext
      exact congrArg Subtype.val h
    · rintro ⟨a, u, rfl⟩
      exact ⟨u, rfl⟩
  rw [Nat.card_eq_of_bijective f hf, card_units_inert p hp hp3]

/-- This is the bad numerator for the oblique projection, on actual classes. -/
theorem card_bad_projection_prime (p : ℕ) (hp : p.Prime) (L : ZMod p) :
    Nat.card {a : Residue p //
      L * (coordinates p a).1 + (coordinates p a).2 = 0} ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa using card_linear_fiber_prime p hp L 1 (Or.inr one_ne_zero)

/-- The canonical reduction between the genuine quotient rings. -/
def reduce {p q : ℕ} (hpq : p ∣ q) : Residue q →+* Residue p :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk _) (by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.2
    apply Ideal.mem_span_singleton.2
    have hpq' : (p : GaussianInt) ∣ (q : GaussianInt) := by
      obtain ⟨k, rfl⟩ := hpq
      exact ⟨(k : GaussianInt), by simp⟩
    exact hpq'.trans (Ideal.mem_span_singleton.1 hz))

theorem reduce_residue {p q : ℕ} (hpq : p ∣ q) (z : GaussianInt) :
    reduce hpq (GaussianNorm.residue q z) = GaussianNorm.residue p z := rfl


theorem norm_reduce {p q : ℕ} (hpq : p ∣ q) (a : Residue q) :
    norm p (reduce hpq a) = ZMod.castHom hpq (ZMod p) (norm q a) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  change norm p (reduce hpq (GaussianNorm.residue q z)) =
    ZMod.castHom hpq (ZMod p) (norm q (GaussianNorm.residue q z))
  rw [reduce_residue, norm_residue, norm_residue, map_intCast]

theorem conjugate_reduce {p q : ℕ} (hpq : p ∣ q) (a : Residue q) :
    conjugate p (reduce hpq a) = reduce hpq (conjugate q a) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  change conjugate p (reduce hpq (GaussianNorm.residue q z)) =
    reduce hpq (conjugate q (GaussianNorm.residue q z))
  rw [reduce_residue, conjugate_residue, conjugate_residue, reduce_residue]

/-- The actual CRT reduction map. Only its injectivity is needed for upper bounds. -/
def crtReduction (S : Finset ℕ) :
    Residue (∏ p ∈ S, p) → ∀ p : S, Residue p.1 :=
  fun a p => reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) a

theorem crtReduction_injective (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    Function.Injective (crtReduction S) := by
  intro a b h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.2
  apply Ideal.mem_span_singleton.2
  have hd : ∀ p ∈ S, (p : GaussianInt) ∣ z - w := by
    intro p hp
    have he := congrFun h ⟨p, hp⟩
    change GaussianNorm.residue p z = GaussianNorm.residue p w at he
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 he)
  have hcop : (S : Set ℕ).Pairwise
      (fun p r => IsCoprime (p : GaussianInt) (r : GaussianInt)) := by
    intro p hp r hr hpr
    exact ((Nat.coprime_primes (hprime p hp) (hprime r hr)).2 hpr).cast
  simpa using (Finset.prod_dvd_of_coprime hcop hd)

/-- CRT bounds the size of any compatible fiber by the product of its local sizes. -/
theorem card_crt_fiber_le (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (P : Residue (∏ p ∈ S, p) → Prop) (Q : ∀ p : S, Residue p.1 → Prop)
    (hPQ : ∀ a, P a → ∀ p : S, Q p (crtReduction S a p)) :
    Nat.card {a // P a} ≤ ∏ p : S, Nat.card {a // Q p a} := by
  letI : ∀ p : S, Finite (Residue p.1) :=
    fun p => finite_residue p.1 (hprime p.1 p.2).pos
  let f : {a // P a} → ∀ p : S, {a // Q p a} :=
    fun a p => ⟨crtReduction S a.1 p, hPQ a.1 a.2 p⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply crtReduction_injective S hprime
    funext p
    exact congrArg Subtype.val (congrFun h p)
  simpa only [Nat.card_pi] using Nat.card_le_card_of_injective f hf

/-- Distinct prime factors give `2^|S| q`; inertness is not needed for this bound. -/
theorem card_norm_fiber_product (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (t : ZMod (∏ p ∈ S, p)) :
    Nat.card {a : Residue (∏ p ∈ S, p) // norm (∏ p ∈ S, p) a = t} ≤
      2 ^ S.card * (∏ p ∈ S, p) := by
  classical
  let Q (p : S) (a : Residue p.1) :=
    norm p.1 a = ZMod.castHom (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) (ZMod p.1) t
  have h := card_crt_fiber_le S hprime
    (fun a => norm (∏ p ∈ S, p) a = t) Q (by
      intro a ha p
      change norm p.1 (reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) a) =
        ZMod.castHom (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) (ZMod p.1) t
      rw [norm_reduce, ha])
  calc
    Nat.card {a : Residue (∏ p ∈ S, p) // norm (∏ p ∈ S, p) a = t}
        ≤ ∏ p : S, Nat.card {a // Q p a} := h
    _ ≤ ∏ p : S, 2 * p.1 := Finset.prod_le_prod' fun p _ =>
      card_norm_fiber_prime p.1 (hprime p.1 p.2) _
    _ = 2 ^ S.card * (∏ p ∈ S, p) := by
      rw [Finset.prod_mul_distrib]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.prod_coe_sort S (fun p : ℕ => p)]

theorem card_norm_fiber_four_primes (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hfour : S.card ≤ 4) (t : ZMod (∏ p ∈ S, p)) :
    Nat.card {a : Residue (∏ p ∈ S, p) // norm (∏ p ∈ S, p) a = t} ≤
      16 * (∏ p ∈ S, p) := by
  have hpow : 2 ^ S.card ≤ 2 ^ 4 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hfour
  exact (card_norm_fiber_product S hprime t).trans
    (Nat.mul_le_mul_right _ (by norm_num at hpow ⊢; exact hpow))

/-- The local ratio equations are imposed on actual CRT projections of `b,c`.
The number of prime factors need not be bounded for this estimate. -/
theorem card_ratio_fiber_product (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hinert : ∀ p ∈ S, p % 4 = 3)
    (b c : Residue (∏ p ∈ S, p))
    (hb : ∀ p : S, crtReduction S b p ≠ 0) :
    Nat.card {a : Residue (∏ p ∈ S, p) //
      a * b = conjugate (∏ p ∈ S, p) a * c} ≤ (∏ p ∈ S, p) := by
  classical
  let Q (p : S) (a : Residue p.1) :=
    a * crtReduction S b p = conjugate p.1 a * crtReduction S c p
  have h := card_crt_fiber_le S hprime
    (fun a => a * b = conjugate (∏ p ∈ S, p) a * c) Q (by
      intro a ha p
      have he := congrArg
        (reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2)) ha
      change reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) a *
          reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) b =
        conjugate p.1 (reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) a) *
          reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2) c
      simpa only [map_mul, ← conjugate_reduce] using he)
  calc
    Nat.card {a : Residue (∏ p ∈ S, p) //
        a * b = conjugate (∏ p ∈ S, p) a * c}
        ≤ ∏ p : S, Nat.card {a // Q p a} := h
    _ ≤ ∏ p : S, p.1 := Finset.prod_le_prod' fun p _ =>
      card_ratio_fiber_prime p.1 (hprime p.1 p.2)
        (by have := hinert p.1 p.2; omega) _ _ (hb p)
    _ = ∏ p ∈ S, p := Finset.prod_coe_sort S (fun p : ℕ => p)

end DistanceCounts.GaussianResidues
end
end

-- Source: DistanceCounts/GaussianUnitCRT.lean
section
noncomputable section

namespace DistanceCounts.GaussianUnitCRT

open GaussianResidues

/-- The canonical quotient reductions, bundled as a ring homomorphism. -/
def crtHom (S : Finset ℕ) :
    Residue (∏ p ∈ S, p) →+* ∀ p : S, Residue p.1 where
  toFun := crtReduction S
  map_one' := by funext p; exact map_one (reduce _)
  map_mul' a b := by funext p; exact map_mul (reduce _) a b
  map_zero' := by funext p; exact map_zero (reduce _)
  map_add' a b := by funext p; exact map_add (reduce _) a b

/-- Surjectivity follows from the exact cardinalities of the genuine rings. -/
theorem crtReduction_bijective (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    Function.Bijective (crtReduction S) := by
  letI : ∀ p : S, Finite (Residue p.1) :=
    fun p => finite_residue p.1 (hprime p.1 p.2).pos
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨crtReduction_injective S hprime, ?_⟩
  rw [card_residue, Nat.card_pi]
  simp_rw [card_residue]
  rw [Finset.prod_pow, Finset.prod_coe_sort S (fun p : ℕ => p)]

/-- CRT for actual Gaussian quotient rings, not for coordinatewise products. -/
def crtEquiv (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    Residue (∏ p ∈ S, p) ≃+* ∀ p : S, Residue p.1 :=
  RingEquiv.ofBijective (crtHom S) (crtReduction_bijective S hprime)


theorem half_square_le_four_fraction (q : ℕ) :
    (q : ℝ) ^ 2 / 2 ≤ (8 / 9 : ℝ) ^ 4 * (q : ℝ) ^ 2 := by
  nlinarith [sq_nonneg (q : ℝ)]


/-- Squarefree cofactors are exactly the products with one prime removed. -/
theorem cofactor_eq_prod_erase (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (p : S) : (∏ r ∈ S, r) / p.1 = ∏ r ∈ S.erase p.1, r := by
  apply Nat.div_eq_of_eq_mul_left (hprime p.1 p.2).pos
  simpa only [mul_comm] using (Finset.mul_prod_erase S (fun r : ℕ => r) p.2).symm

theorem cofactor_coprime (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (p : S) : Nat.Coprime ((∏ r ∈ S, r) / p.1) p.1 := by
  rw [cofactor_eq_prod_erase S hprime p, Nat.coprime_prod_left_iff]
  intro r hr
  obtain ⟨hne, hrS⟩ := Finset.mem_erase.mp hr
  exact (Nat.coprime_primes (hprime r hrS) (hprime p.1 p.2)).2 hne

/-- The cofactor is a unit in the actual local quotient; inertness is unnecessary. -/
theorem cofactor_isUnit (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (p : S) : IsUnit (((∏ r ∈ S, r) / p.1 : ℕ) : Residue p.1) := by
  have h : IsCoprime (((∏ r ∈ S, r) / p.1 : ℕ) : Residue p.1)
      (p.1 : Residue p.1) := (cofactor_coprime S hprime p).cast
  have hpzero : (p.1 : Residue p.1) = 0 := by
    have hz : GaussianNorm.residue p.1 (p.1 : GaussianInt) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_refl _))
    simpa only [GaussianNorm.residue, map_natCast] using hz
  rw [hpzero] at h
  exact isCoprime_zero_right.1 h


end DistanceCounts.GaussianUnitCRT
end
end

-- Source: DistanceCounts/BoundedResidueLift.lean
section
/-! Bounded set-theoretic representatives; no ring-homomorphism property is asserted. -/

noncomputable section

namespace DistanceCounts.BoundedResidueLift

open GaussianResidues OffsetSeparation

/-- Both integer coordinates are canonical representatives from `ZMod.val`. -/
def lift (q : ℕ) (a : Residue q) : GaussianInt :=
  ⟨((coordinates q a).1.val : ℤ), ((coordinates q a).2.val : ℤ)⟩

theorem residue_lift (q : ℕ) (hq : 0 < q) (a : Residue q) :
    GaussianNorm.residue q (lift q a) = a := by
  letI : NeZero q := ⟨ne_of_gt hq⟩
  apply coordinates_injective q
  rw [coordinates_residue]
  apply Prod.ext <;> simp [lift, ZMod.natCast_zmod_val]

theorem coordinate_bounds (q : ℕ) (hq : 0 < q) (a : Residue q) :
    (0 ≤ (lift q a).re ∧ (lift q a).re < (q : ℤ)) ∧
    (0 ≤ (lift q a).im ∧ (lift q a).im < (q : ℤ)) := by
  letI : NeZero q := ⟨ne_of_gt hq⟩
  change (0 ≤ ((coordinates q a).1.val : ℤ) ∧
      ((coordinates q a).1.val : ℤ) < (q : ℤ)) ∧
    (0 ≤ ((coordinates q a).2.val : ℤ) ∧
      ((coordinates q a).2.val : ℤ) < (q : ℤ))
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · exact_mod_cast ZMod.val_lt (coordinates q a).1
  · exact_mod_cast ZMod.val_lt (coordinates q a).2

theorem rationalOffset_bounds (q : ℕ) (hq : 0 < q) (a : Residue q) :
    (0 ≤ (rationalOffset (lift q a) q).1 ∧ (rationalOffset (lift q a) q).1 < 1) ∧
    (0 ≤ (rationalOffset (lift q a) q).2 ∧ (rationalOffset (lift q a) q).2 < 1) := by
  have hb := coordinate_bounds q hq a
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  constructor
  · constructor
    · exact div_nonneg (by exact_mod_cast hb.1.1) hqQ.le
    · apply (div_lt_one hqQ).mpr
      exact_mod_cast hb.1.2
  · constructor
    · exact div_nonneg (by exact_mod_cast hb.2.1) hqQ.le
    · apply (div_lt_one hqQ).mpr
      exact_mod_cast hb.2.2


end DistanceCounts.BoundedResidueLift
end
end

-- Source: DistanceCounts/LatticeCount.lean
section
/-! Uniform Gaussian lattice disk and shifted-coset counts from unit-cell volumes. -/

noncomputable section

namespace DistanceCounts

open Set MeasureTheory
open scoped ENNReal

/-- Coordinate-bounded enumeration of exactly the Gaussian integers in a closed disk. -/
def gaussianDisk (c : ℂ) (r : ℝ) : Finset GaussianInt := by
  classical
  exact (((Finset.Icc ⌊c.re - r⌋ ⌊c.re + r⌋).product
    (Finset.Icc ⌊c.im - r⌋ ⌊c.im + r⌋)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter
        (fun z => dist (z : ℂ) c ≤ r)

lemma mem_gaussianDisk (c : ℂ) (r : ℝ) (z : GaussianInt) :
    z ∈ gaussianDisk c r ↔ dist (z : ℂ) c ≤ r := by
  classical
  constructor
  · intro hz
    exact (Finset.mem_filter.mp hz).2
  · intro hz
    have hx : |(z.re : ℝ) - c.re| ≤ r := by
      have h : |(z.re : ℝ) - c.re| ≤ dist (z : ℂ) c := by
        simpa only [Complex.sub_re, ← GaussianInt.intCast_re, dist_eq_norm] using
          Complex.abs_re_le_norm ((z : ℂ) - c)
      exact h.trans hz
    have hy : |(z.im : ℝ) - c.im| ≤ r := by
      have h : |(z.im : ℝ) - c.im| ≤ dist (z : ℂ) c := by
        simpa only [Complex.sub_im, ← GaussianInt.intCast_im, dist_eq_norm] using
          Complex.abs_im_le_norm ((z : ℂ) - c)
      exact h.trans hz
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(z.re, z.im), ?_, ?_⟩, hz⟩
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        constructor
        · apply Int.floor_le_iff.mpr
          linarith
        · apply Int.le_floor.mpr
          linarith
      · apply Finset.mem_Icc.mpr
        constructor
        · apply Int.floor_le_iff.mpr
          linarith
        · apply Int.le_floor.mpr
          linarith
    · cases z
      rfl

/-- Half-open unit square whose lower-left vertex is the given lattice point. -/
def gaussianCell (z : GaussianInt) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ
     Ico (z.im : ℝ) ((z.im : ℝ) + 1))

lemma mem_gaussianCell (z : GaussianInt) (x : ℂ) :
    x ∈ gaussianCell z ↔
      ((z.re : ℝ) ≤ x.re ∧ x.re < (z.re : ℝ) + 1) ∧
      ((z.im : ℝ) ≤ x.im ∧ x.im < (z.im : ℝ) + 1) := Iff.rfl

lemma measurableSet_gaussianCell (z : GaussianInt) : MeasurableSet (gaussianCell z) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

lemma volume_gaussianCell (z : GaussianInt) : volume (gaussianCell z) = 1 := by
  rw [gaussianCell, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  simp [Measure.volume_eq_prod]

lemma disjoint_gaussianCell {z w : GaussianInt} (h : z ≠ w) :
    Disjoint (gaussianCell z) (gaussianCell w) := by
  apply Set.disjoint_left.mpr
  intro x hz hw
  rw [mem_gaussianCell] at hz hw
  apply h
  apply Zsqrtd.ext
  · exact (Int.floor_eq_iff.mpr hz.1).symm.trans (Int.floor_eq_iff.mpr hw.1)
  · exact (Int.floor_eq_iff.mpr hz.2).symm.trans (Int.floor_eq_iff.mpr hw.2)

lemma dist_lt_two_of_mem_gaussianCell {z : GaussianInt} {x : ℂ}
    (hx : x ∈ gaussianCell z) : dist x (z : ℂ) < 2 := by
  rw [mem_gaussianCell] at hx
  have hre : 0 ≤ (x - (z : ℂ)).re := by
    simpa only [Complex.sub_re, ← GaussianInt.intCast_re] using sub_nonneg.mpr hx.1.1
  have him : 0 ≤ (x - (z : ℂ)).im := by
    simpa only [Complex.sub_im, ← GaussianInt.intCast_im] using sub_nonneg.mpr hx.2.1
  have hre' : (x - (z : ℂ)).re < 1 := by
    have h : x.re - (z.re : ℝ) < 1 := by linarith [hx.1.2]
    simpa only [Complex.sub_re, ← GaussianInt.intCast_re] using h
  have him' : (x - (z : ℂ)).im < 1 := by
    have h : x.im - (z.im : ℝ) < 1 := by linarith [hx.2.2]
    simpa only [Complex.sub_im, ← GaussianInt.intCast_im] using h
  have hn := Complex.norm_le_abs_re_add_abs_im (x - (z : ℂ))
  rw [abs_of_nonneg hre, abs_of_nonneg him] at hn
  rw [dist_eq_norm]
  linarith

lemma exists_mem_gaussianCell (x : ℂ) : ∃ z : GaussianInt, x ∈ gaussianCell z := by
  refine ⟨⟨⌊x.re⌋, ⌊x.im⌋⟩, ?_⟩
  exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

/-- The exact union of the unit cells belonging to a finite collection of lattice points. -/
def gaussianCells (s : Finset GaussianInt) : Set ℂ := ⋃ z ∈ s, gaussianCell z

lemma volume_gaussianCells (s : Finset GaussianInt) :
    volume (gaussianCells s) = (s.card : ℝ≥0∞) := by
  classical
  rw [gaussianCells, measure_biUnion_finset
    (fun _ _ _ _ h => disjoint_gaussianCell h)
    (fun z _ => measurableSet_gaussianCell z)]
  simp [volume_gaussianCell]

lemma gaussianCells_subset_ball (c : ℂ) (r : ℝ) :
    gaussianCells (gaussianDisk c r) ⊆ Metric.ball c (r + 2) := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
  have hz' := (mem_gaussianDisk c r z).mp hz
  have hx' := dist_lt_two_of_mem_gaussianCell hxz
  apply Metric.mem_ball.mpr
  calc
    dist x c ≤ dist x (z : ℂ) + dist (z : ℂ) c := dist_triangle _ _ _
    _ < r + 2 := by linarith

lemma ball_subset_gaussianCells (c : ℂ) (r : ℝ) :
    Metric.ball c (r - 2) ⊆ gaussianCells (gaussianDisk c r) := by
  intro x hx
  obtain ⟨z, hz⟩ := exists_mem_gaussianCell x
  apply Set.mem_iUnion₂.mpr
  refine ⟨z, (mem_gaussianDisk c r z).mpr ?_, hz⟩
  have hx' := Metric.mem_ball.mp hx
  have hz' := dist_lt_two_of_mem_gaussianCell hz
  calc
    dist (z : ℂ) c ≤ dist (z : ℂ) x + dist x c := dist_triangle _ _ _
    _ ≤ r := by rw [dist_comm (z : ℂ) x]; linarith

lemma real_volume_complex_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

lemma gaussianDisk_card_upper (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ((gaussianDisk c r).card : ℝ) ≤ Real.pi * (r + 2) ^ 2 := by
  have h := measureReal_mono (μ := volume) (gaussianCells_subset_ball c r)
    (by rw [Complex.volume_ball]; finiteness)
  rw [real_volume_complex_ball c (r := r + 2) (by linarith)] at h
  simpa [Measure.real, volume_gaussianCells] using h

lemma gaussianDisk_card_lower (c : ℂ) {r : ℝ} (hr : 2 ≤ r) :
    Real.pi * (r - 2) ^ 2 ≤ ((gaussianDisk c r).card : ℝ) := by
  have h := measureReal_mono (μ := volume) (ball_subset_gaussianCells c r)
    (by rw [volume_gaussianCells]; exact ENNReal.natCast_ne_top _)
  rw [real_volume_complex_ball c (r := r - 2) (by linarith)] at h
  simpa [Measure.real, volume_gaussianCells] using h

/-- A uniform, explicit shifted Gauss disk estimate, including radius zero. -/
theorem gaussianDisk_card_error (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    |((gaussianDisk c r).card : ℝ) - Real.pi * r ^ 2| ≤
      (4 * Real.pi) * (r + 1) := by
  apply abs_le.mpr
  constructor
  · by_cases hr' : 2 ≤ r
    · have hl := gaussianDisk_card_lower c hr'
      nlinarith [Real.pi_pos]
    · have hc : 0 ≤ ((gaussianDisk c r).card : ℝ) := Nat.cast_nonneg _
      have hsq : r ^ 2 ≤ 4 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq Real.pi_nonneg
      have hpr := mul_nonneg Real.pi_nonneg hr
      nlinarith
  · have hu := gaussianDisk_card_upper c hr
    nlinarith


/-- Gaussian integers in the affine ideal `a + d ℤ[i]` and in the specified disk.
The membership theorem below identifies this finite enumeration exactly when `d ≠ 0`. -/
def gaussianCosetDisk (a d : GaussianInt) (c : ℂ) (r : ℝ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk ((c - (a : ℂ)) / (d : ℂ)) (r / ‖(d : ℂ)‖)).image
    (fun z => a + d * z)

lemma gaussian_affine_dist (a d z : GaussianInt) (hd : d ≠ 0) (c : ℂ) :
    dist ((a + d * z : GaussianInt) : ℂ) c =
      ‖(d : ℂ)‖ * dist (z : ℂ) ((c - (a : ℂ)) / (d : ℂ)) := by
  have hd' : (d : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hd
  have he :
      ((a + d * z : GaussianInt) : ℂ) - c =
        (d : ℂ) * ((z : ℂ) - (c - (a : ℂ)) / (d : ℂ)) := by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, mul_sub,
      mul_div_cancel₀ _ hd']
    ring
  rw [dist_eq_norm, he, norm_mul, dist_eq_norm]

lemma mem_gaussianCosetDisk (a d w : GaussianInt) (hd : d ≠ 0) (c : ℂ) (r : ℝ) :
    w ∈ gaussianCosetDisk a d c r ↔
      (∃ z : GaussianInt, a + d * z = w) ∧ dist (w : ℂ) c ≤ r := by
  classical
  have hn : 0 < ‖(d : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hd)
  constructor
  · intro hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨⟨z, rfl⟩, ?_⟩
    rw [gaussian_affine_dist a d z hd c]
    have hz' := (mem_gaussianDisk _ _ z).mp hz
    exact (by simpa [mul_comm] using (le_div_iff₀ hn).mp hz')
  · rintro ⟨⟨z, rfl⟩, hz⟩
    apply Finset.mem_image.mpr
    refine ⟨z, (mem_gaussianDisk _ _ z).mpr ?_, rfl⟩
    rw [gaussian_affine_dist a d z hd c] at hz
    exact (le_div_iff₀ hn).mpr (by simpa [mul_comm] using hz)

lemma gaussianCosetDisk_card (a d : GaussianInt) (hd : d ≠ 0) (c : ℂ) (r : ℝ) :
    (gaussianCosetDisk a d c r).card =
      (gaussianDisk ((c - (a : ℂ)) / (d : ℂ)) (r / ‖(d : ℂ)‖)).card := by
  classical
  apply Finset.card_image_of_injective
  intro x y h
  exact mul_left_cancel₀ hd (add_left_cancel h)

/-- Uniform shifted-coset estimate obtained by the genuine similarity `z ↦ a + d*z`. -/
theorem gaussianCosetDisk_card_error (a d : GaussianInt) (hd : d ≠ 0)
    (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    |((gaussianCosetDisk a d c r).card : ℝ) -
      Real.pi * (r / ‖(d : ℂ)‖) ^ 2| ≤
        (4 * Real.pi) * (r / ‖(d : ℂ)‖ + 1) := by
  rw [gaussianCosetDisk_card a d hd c r]
  exact gaussianDisk_card_error _ (div_nonneg hr (norm_nonneg _))

end DistanceCounts
end
end

-- Source: DistanceCounts/PairModulus.lean
section
noncomputable section

namespace DistanceCounts.PairModulus

open CoarseGrid OffsetSeparation GaussianResidues

variable {t : ℕ}

/-- Only the uncancelled row and column primes occur. -/
def primeSet (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t) : Finset ℕ :=
  (pairSupport b c).image p

def modulus (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t) : ℕ :=
  ∏ i ∈ pairSupport b c, p i

def numerator (p : Fin t ⊕ Fin t → ℕ) (z : Fin t ⊕ Fin t → GaussianInt)
    (b c : Fin t × Fin t) : GaussianInt :=
  ∑ i ∈ pairSupport b c,
    (modulus p b c / p i : ℕ) * (pairSign b c i : GaussianInt) * z i


theorem modulus_pos (p : Fin t ⊕ Fin t → ℕ) (hp : ∀ i, (p i).Prime)
    (b c : Fin t × Fin t) : 0 < modulus p b c :=
  Finset.prod_pos fun i _ => (hp i).pos

theorem primeSet_prime (p : Fin t ⊕ Fin t → ℕ) (hp : ∀ i, (p i).Prime)
    (b c : Fin t × Fin t) : ∀ r ∈ primeSet p b c, r.Prime := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  exact hp i

theorem primeSet_card_le_four (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t) :
    (primeSet p b c).card ≤ 4 :=
  (Finset.card_image_le).trans (pairSupport_card_le_four b c)

theorem modulus_eq_primeSet_prod (p : Fin t ⊕ Fin t → ℕ)
    (hd : Function.Injective p) (b c : Fin t × Fin t) :
    modulus p b c = ∏ r ∈ primeSet p b c, r := by
  symm
  exact Finset.prod_image hd.injOn


theorem pairSign_zero_of_not_mem (b c : Fin t × Fin t) (k : Fin t ⊕ Fin t)
    (hk : k ∉ pairSupport b c) : pairSign b c k = 0 := by
  simp only [pairSupport, Finset.mem_union, Finset.mem_sdiff] at hk
  by_cases hb : k ∈ blockAxes b <;> by_cases hc : k ∈ blockAxes c <;>
    simp_all [pairSign]

theorem pairSign_eq_one_or_neg_one (b c : Fin t × Fin t) (k : Fin t ⊕ Fin t)
    (hk : k ∈ pairSupport b c) : pairSign b c k = 1 ∨ pairSign b c k = -1 := by
  rcases Finset.mem_union.mp hk with hk | hk
  · obtain ⟨hb, hc⟩ := Finset.mem_sdiff.mp hk
    simp [pairSign, hb, hc]
  · obtain ⟨hc, hb⟩ := Finset.mem_sdiff.mp hk
    simp [pairSign, hb, hc]

theorem signed_sum (b c : Fin t × Fin t) (r : Fin t ⊕ Fin t → ℚ) :
    (∑ k ∈ pairSupport b c, (pairSign b c k : ℚ) * r k) =
      r (.inl b.1) + r (.inr b.2) - r (.inl c.1) - r (.inr c.2) := by
  classical
  rw [Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
    rw [pairSign_zero_of_not_mem b c k hk]; simp)]
  have hs (k : Fin t ⊕ Fin t) : pairSign b c k =
      pairCoefficient (.inl b.1) (.inr b.2) (.inl c.1) (.inr c.2) k := by
    cases k with
    | inl k => simp [pairSign, blockAxes, pairCoefficient]
    | inr k => simp [pairSign, blockAxes, pairCoefficient]
  simp_rw [hs]
  exact pairCoefficient_sum r _ _ _ _

theorem prime_dvd_modulus (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t)
    (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) : p k ∣ modulus p b c :=
  Finset.dvd_prod_of_mem p hk

theorem cofactor_mul (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t)
    (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    modulus p b c / p k * p k = modulus p b c :=
  Nat.div_mul_cancel (prime_dvd_modulus p b c k hk)

private theorem rationalOffset_sum {I : Type*} (s : Finset I)
    (f : I → GaussianInt) (q : ℕ) :
    rationalOffset (∑ i ∈ s, f i) q = ∑ i ∈ s, rationalOffset (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rationalOffset]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [show rationalOffset (f i + ∑ j ∈ s, f j) q =
      rationalOffset (f i) q + rationalOffset (∑ j ∈ s, f j) q by
        ext <;> simp [rationalOffset, add_div]]
    rw [ih]

private theorem fst_sum {I : Type*} (s : Finset I) (f : I → ℚ × ℚ) :
    (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp [Finset.sum_insert, hk, ih]

private theorem snd_sum {I : Type*} (s : Finset I) (f : I → ℚ × ℚ) :
    (∑ k ∈ s, f k).2 = ∑ k ∈ s, (f k).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp [Finset.sum_insert, hk, ih]

theorem rationalOffset_numerator (p : Fin t ⊕ Fin t → ℕ)
    (z : Fin t ⊕ Fin t → GaussianInt) (hp : ∀ i, (p i).Prime)
    (b c : Fin t × Fin t) :
    rationalOffset (numerator p z b c) (modulus p b c) =
      rationalOffset (z (.inl b.1)) (p (.inl b.1)) +
      rationalOffset (z (.inr b.2)) (p (.inr b.2)) -
      rationalOffset (z (.inl c.1)) (p (.inl c.1)) -
      rationalOffset (z (.inr c.2)) (p (.inr c.2)) := by
  have hq : (modulus p b c : ℚ) ≠ 0 := by
    exact_mod_cast (modulus_pos p hp b c).ne'
  have ht (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) (a : ℤ) :
      ((modulus p b c / p k : ℕ) : ℚ) * pairSign b c k * a / modulus p b c =
        (pairSign b c k : ℚ) * ((a : ℚ) / p k) := by
    have hpk : (p k : ℚ) ≠ 0 := by exact_mod_cast (hp k).ne_zero
    have hm : ((modulus p b c / p k : ℕ) : ℚ) * p k = modulus p b c := by
      exact_mod_cast cofactor_mul p b c k hk
    field_simp [hq, hpk]
    nlinarith [congrArg (fun x : ℚ => (pairSign b c k : ℚ) * (a : ℚ) * x) hm]
  rw [numerator, rationalOffset_sum]
  apply Prod.ext
  · simp only [fst_sum, Prod.fst_add, Prod.fst_sub, rationalOffset,
      Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero,
      Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun k hk => ht k hk (z k).re)]
    exact signed_sum b c (fun k => (z k).re / (p k : ℚ))
  · simp only [snd_sum, Prod.snd_add, Prod.snd_sub, rationalOffset,
      Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero,
      Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun k hk => ht k hk (z k).im)]
    exact signed_sum b c (fun k => (z k).im / (p k : ℚ))


theorem cofactor_eq_prod_erase (p : Fin t ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (b c : Fin t × Fin t)
    (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    modulus p b c / p k = ∏ r ∈ (pairSupport b c).erase k, p r := by
  apply Nat.div_eq_of_eq_mul_left (hp k).pos
  simpa [modulus, mul_comm] using
    (Finset.mul_prod_erase (pairSupport b c) p hk).symm

theorem cofactor_isUnit (p : Fin t ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (b c : Fin t × Fin t) (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    IsUnit ((modulus p b c / p k : ℕ) : Residue (p k)) := by
  rw [modulus_eq_primeSet_prod p hd]
  exact GaussianUnitCRT.cofactor_isUnit (primeSet p b c) (primeSet_prime p hp b c)
    ⟨p k, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩

theorem sign_isUnit (p : Fin t ⊕ Fin t → ℕ)
    (b c : Fin t × Fin t) (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    IsUnit (pairSign b c k : Residue (p k)) := by
  rcases pairSign_eq_one_or_neg_one b c k hk with h | h <;> rw [h] <;> simp

/-- The sign and the cofactor are genuine units, in the prescribed orientation. -/
theorem signed_cofactor_isUnit (p : Fin t ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (b c : Fin t × Fin t) (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    IsUnit (((modulus p b c / p k : ℕ) : Residue (p k)) * pairSign b c k) :=
  (cofactor_isUnit p hp hd b c k hk).mul (sign_isUnit p b c k hk)

theorem numerator_residue (p : Fin t ⊕ Fin t → ℕ)
    (z : Fin t ⊕ Fin t → GaussianInt) (hp : ∀ i, (p i).Prime)
    (hd : Function.Injective p) (b c : Fin t × Fin t)
    (k : Fin t ⊕ Fin t) (hk : k ∈ pairSupport b c) :
    GaussianNorm.residue (p k) (numerator p z b c) =
      ((modulus p b c / p k : ℕ) : Residue (p k)) *
        pairSign b c k * GaussianNorm.residue (p k) (z k) := by
  classical
  change (Ideal.Quotient.mk _ : GaussianInt →+* Residue (p k))
    (∑ r ∈ pairSupport b c, _) = _
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · simp only [map_mul, map_natCast, map_intCast, GaussianNorm.residue]
  · intro r hr hrk
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    have hdvd : p k ∣ modulus p b c / p r := by
      rw [cofactor_eq_prod_erase p hp b c r hr]
      exact Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hrk.symm, hk⟩)
    obtain ⟨a, ha⟩ := hdvd
    have hc : (p k : GaussianInt) ∣ (modulus p b c / p r : ℕ) := by
      exact ⟨(a : GaussianInt), by exact_mod_cast ha⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _
  · exact fun h => (h hk).elim


theorem numerator_isUnit (p : Fin t ⊕ Fin t → ℕ)
    (z : Fin t ⊕ Fin t → GaussianInt) (hp : ∀ i, (p i).Prime)
    (hd : Function.Injective p) (b c : Fin t × Fin t)
    (hz : ∀ k ∈ pairSupport b c, IsUnit (GaussianNorm.residue (p k) (z k))) :
    IsUnit (GaussianNorm.residue (modulus p b c) (numerator p z b c)) := by
  rw [modulus_eq_primeSet_prod p hd]
  let e := GaussianUnitCRT.crtEquiv (primeSet p b c) (primeSet_prime p hp b c)
  have hu : IsUnit (e (GaussianNorm.residue (∏ r ∈ primeSet p b c, r)
      (numerator p z b c))) := by
    apply Pi.isUnit_iff.mpr
    intro r
    change IsUnit (reduce (Finset.dvd_prod_of_mem (fun x : ℕ => x) r.2)
      (GaussianNorm.residue (∏ r ∈ primeSet p b c, r) (numerator p z b c)))
    rw [reduce_residue]
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp r.2
    cases r with
    | mk r hr =>
      dsimp at he ⊢
      subst r
      rw [numerator_residue p z hp hd b c k hk]
      exact (signed_cofactor_isUnit p hp hd b c k hk).mul (hz k hk)
  have hn := hu.map e.symm.toMonoidHom
  change IsUnit (e.symm (e (GaussianNorm.residue (∏ r ∈ primeSet p b c, r)
    (numerator p z b c)))) at hn
  simpa only [RingEquiv.symm_apply_apply] using hn


/-- Independent local unit choices indexed by the actual uncancelled axes. -/
abbrev LocalUnits (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t) :=
  ∀ k : pairSupport b c, (Residue (p k.1))ˣ

def localLift (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t)
    (u : LocalUnits p b c) (k : Fin t ⊕ Fin t) : GaussianInt :=
  if hk : k ∈ pairSupport b c then BoundedResidueLift.lift (p k) (u ⟨k, hk⟩) else 0

theorem localLift_residue (p : Fin t ⊕ Fin t → ℕ) (hp : ∀ i, (p i).Prime)
    (b c : Fin t × Fin t) (u : LocalUnits p b c) (k : pairSupport b c) :
    GaussianNorm.residue (p k.1) (localLift p b c u k.1) =
      (u k : Residue (p k.1)) := by
  simp only [localLift, dif_pos k.2]
  exact BoundedResidueLift.residue_lift _ (hp k.1).pos _

/-- This lands in the actual global Gaussian quotient, not a tuple surrogate. -/
def localChoiceMap (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t)
    (u : LocalUnits p b c) : Residue (modulus p b c) :=
  GaussianNorm.residue (modulus p b c) (numerator p (localLift p b c u) b c)


theorem localChoiceMap_injective (p : Fin t ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) (b c : Fin t × Fin t) :
    Function.Injective (localChoiceMap p b c) := by
  intro u v huv
  funext k
  apply Units.ext
  have h := congrArg (reduce (prime_dvd_modulus p b c k.1 k.2)) huv
  change reduce _ (GaussianNorm.residue _ _) = reduce _ (GaussianNorm.residue _ _) at h
  rw [reduce_residue, reduce_residue, numerator_residue p _ hp hd b c k.1 k.2,
    numerator_residue p _ hp hd b c k.1 k.2,
    localLift_residue p hp b c u k, localLift_residue p hp b c v k] at h
  exact (signed_cofactor_isUnit p hp hd b c k.1 k.2).mul_left_cancel h


/-- The CRT map does not depend on which Gaussian representatives are used. -/
theorem localChoiceMap_eq_numerator (p : Fin t ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (b c : Fin t × Fin t) (u : LocalUnits p b c)
    (z : Fin t ⊕ Fin t → GaussianInt)
    (hz : ∀ k : pairSupport b c, GaussianNorm.residue (p k.1) (z k.1) =
      (u k : Residue (p k.1))) :
    localChoiceMap p b c u = GaussianNorm.residue (modulus p b c) (numerator p z b c) := by
  unfold localChoiceMap
  rw [modulus_eq_primeSet_prod p hd]
  apply crtReduction_injective (primeSet p b c) (primeSet_prime p hp b c)
  funext r
  change reduce _ (GaussianNorm.residue _ _) = reduce _ (GaussianNorm.residue _ _)
  rw [reduce_residue, reduce_residue]
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp r.2
  cases r with
  | mk r hr =>
    dsimp at he ⊢
    subst r
    rw [numerator_residue p _ hp hd b c k hk, numerator_residue p _ hp hd b c k hk,
      localLift_residue p hp b c u ⟨k, hk⟩, hz ⟨k, hk⟩]


/-- The bounded-lift hypothesis is on the physical rational offsets. -/
def BoundedOffsets (p : Fin t ⊕ Fin t → ℕ) (z : Fin t ⊕ Fin t → GaussianInt) : Prop :=
  ∀ k, (0 ≤ (rationalOffset (z k) (p k)).1 ∧
      (rationalOffset (z k) (p k)).1 < 1) ∧
    (0 ≤ (rationalOffset (z k) (p k)).2 ∧
      (rationalOffset (z k) (p k)).2 < 1)

theorem boundedOffsets_lift (p : Fin t ⊕ Fin t → ℕ) (hp : ∀ i, (p i).Prime)
    (u : ∀ k, Residue (p k)) :
    BoundedOffsets p (fun k => BoundedResidueLift.lift (p k) (u k)) :=
  fun k => BoundedResidueLift.rationalOffset_bounds (p k) (hp k).pos (u k)


end DistanceCounts.PairModulus
end
end

-- Source: DistanceCounts/Degrees.lean
section
/-! The exact cancelled-index threshold degrees and their distinct good-block values. -/

noncomputable section

namespace DistanceCounts


/-- The actual high-neighbor rule, with shared row and column indices cancelled. -/
def highTargets (s a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 * s)) ×ˢ (Finset.range (2 * s))).filter fun cd =>
    a ≠ cd.1 ∧
      (if b = cd.2 then 2 * s ≤ a + cd.1
       else (2 * s) ^ 2 ≤ (a + cd.1) * (2 * s) + b + cd.2)

lemma threshold_iff {t a b c d : ℕ} (ht : 0 < t)
    (hb : b < t) (hd : d < t) :
    t ^ 2 ≤ (a + c) * t + b + d ↔
      t ≤ a + c ∨ (a + c + 1 = t ∧ t ≤ b + d) := by
  constructor
  · intro h
    by_cases hlarge : t ≤ a + c
    · exact Or.inl hlarge
    · right
      have hedge : a + c + 1 = t := by
        by_contra hne
        have hgap : a + c + 2 ≤ t := by omega
        have hm := Nat.mul_le_mul_right t hgap
        nlinarith
      constructor
      · exact hedge
      · nlinarith
  · rintro (h | ⟨he, hb⟩)
    · have hm := Nat.mul_le_mul_right t h
      nlinarith
    · nlinarith

lemma high_rule_iff {t a b c d : ℕ} (ht : 0 < t)
    (hb : b < t) (hd : d < t) :
    (if b = d then t ≤ a + c else t ^ 2 ≤ (a + c) * t + b + d) ↔
      t ≤ a + c ∨ (a + c + 1 = t ∧ t ≤ b + d ∧ b ≠ d) := by
  by_cases hbd : b = d
  · simp [hbd]
  · simp only [hbd, if_false, threshold_iff ht hb hd]
    tauto


end DistanceCounts
end
end

-- Source: DistanceCounts/ThresholdWeights.lean
section
noncomputable section

namespace DistanceCounts.ThresholdWeights

/-- The first row and first column deliberately have the same positive weight. -/
def weight {t : ℕ} : Fin t ⊕ Fin t → ℝ
  | .inl a => Real.log 2 * ((a.val : ℝ) * t + 1 / 8) / (t : ℝ) ^ 2
  | .inr b => Real.log 2 * ((b.val : ℝ) + 1 / 8) / (t : ℝ) ^ 2

theorem weight_pos {t : ℕ} (ht : 0 < t) (i : Fin t ⊕ Fin t) :
    0 < weight i := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  cases i with
  | inl a =>
    exact div_pos (mul_pos hlog (by positivity)) (pow_pos ht' 2)
  | inr b =>
    exact div_pos (mul_pos hlog (by positivity)) (pow_pos ht' 2)

/-- Only indices surviving cancellation contribute to the modulus exponent. -/
def pairExponent {t : ℕ} (b c : Fin t × Fin t) : ℝ :=
  ∑ i ∈ CoarseGrid.pairSupport b c, weight i

/-- Row and column cancellations are independent, including the self block. -/
theorem pairExponent_eq {t : ℕ} (b c : Fin t × Fin t) :
    pairExponent b c =
      (if b.1 = c.1 then 0 else weight (.inl b.1) + weight (.inl c.1)) +
      (if b.2 = c.2 then 0 else weight (.inr b.2) + weight (.inr c.2)) := by
  classical
  have hsupport : CoarseGrid.pairSupport b c =
      (if b.1 = c.1 then ∅ else {Sum.inl b.1, Sum.inl c.1}) ∪
      (if b.2 = c.2 then ∅ else {Sum.inr b.2, Sum.inr c.2}) := by
    ext i
    cases i <;> by_cases hr : b.1 = c.1 <;> by_cases hc : b.2 = c.2 <;>
      simp [CoarseGrid.pairSupport, CoarseGrid.blockAxes, hr, hc] <;> aesop
  have hdisj : Disjoint
      (if b.1 = c.1 then (∅ : Finset (Fin t ⊕ Fin t)) else {Sum.inl b.1, Sum.inl c.1})
      (if b.2 = c.2 then ∅ else {Sum.inr b.2, Sum.inr c.2}) := by
    apply Finset.disjoint_left.mpr
    intro i
    cases i <;> by_cases hr : b.1 = c.1 <;> by_cases hc : b.2 = c.2 <;>
      simp [hr, hc]
  unfold pairExponent
  rw [hsupport, Finset.sum_union hdisj]
  by_cases hr : b.1 = c.1 <;> by_cases hc : b.2 = c.2 <;>
    simp [hr, hc, eq_comm]


/-- An integer part plus a quarter for each uncancelled pair of axes. -/
def pairNumerator {t : ℕ} (b c : Fin t × Fin t) : ℝ :=
  (if b.1 = c.1 then 0 else ((b.1.val : ℝ) + c.1.val) * t + 1 / 4) +
  (if b.2 = c.2 then 0 else (b.2.val : ℝ) + c.2.val + 1 / 4)

theorem pairExponent_formula {t : ℕ} (b c : Fin t × Fin t) :
    pairExponent b c = Real.log 2 * pairNumerator b c / (t : ℝ) ^ 2 := by
  rw [pairExponent_eq]
  unfold pairNumerator
  split_ifs <;> simp [weight] <;> ring

private theorem shifted_nat_threshold (n m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) :
    (n : ℝ) + δ ≠ (m : ℝ) ∧ ((m : ℝ) < n + δ ↔ m ≤ n) := by
  by_cases h : m ≤ n
  · have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    constructor
    · linarith
    · constructor
      · intro _; exact h
      · intro _; linarith
  · have hn : n + 1 ≤ m := by omega
    have hn' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
    constructor
    · linarith
    · constructor
      · intro hh; linarith
      · intro hh; exact (h hh).elim

/-- Arithmetic classification, proved from the actual cancelled numerator. -/
theorem pairNumerator_threshold {s : ℕ} (hs : 0 < s)
    (b c : Fin (2 * s) × Fin (2 * s)) :
    pairNumerator b c ≠ ((2 * s : ℕ) : ℝ) ^ 2 ∧
      ((((2 * s : ℕ) : ℝ) ^ 2 < pairNumerator b c) ↔
        (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val) := by
  have ht : 0 < 2 * s := by omega
  have ht' : (2 : ℝ) ≤ (2 * s : ℕ) := by exact_mod_cast (show 2 ≤ 2 * s by omega)
  have hrval : b.1.val = c.1.val ↔ b.1 = c.1 := Fin.val_inj
  have hcval : b.2.val = c.2.val ↔ b.2 = c.2 := Fin.val_inj
  by_cases hr : b.1 = c.1
  · have hlow : pairNumerator b c < ((2 * s : ℕ) : ℝ) ^ 2 := by
      by_cases hc : b.2 = c.2
      · simp only [pairNumerator, hr, hc, if_true, zero_add]
        positivity
      · have hsum : b.2.val + c.2.val + 2 ≤ 2 * (2 * s) := by
          have hb := b.2.isLt
          have hc' := c.2.isLt
          omega
        have hsum' : (b.2.val : ℝ) + c.2.val + 2 ≤ 2 * (2 * s : ℕ) := by
          exact_mod_cast hsum
        simp only [pairNumerator, hr, hc, if_true, if_false, zero_add]
        nlinarith
    refine ⟨ne_of_lt hlow, ?_⟩
    have hnot : (c.1.val, c.2.val) ∉ DistanceCounts.highTargets s b.1.val b.2.val := by
      simp [DistanceCounts.highTargets, hrval, hr]
    exact iff_of_false (not_lt_of_ge hlow.le) hnot
  · by_cases hc : b.2 = c.2
    · have hshift := shifted_nat_threshold
        ((b.1.val + c.1.val) * (2 * s)) ((2 * s) ^ 2)
        (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      have hnum : pairNumerator b c =
          (((b.1.val + c.1.val) * (2 * s) : ℕ) : ℝ) + 1 / 4 := by
        simp [pairNumerator, hr, hc]
      have hmul : (2 * s) ^ 2 ≤ (b.1.val + c.1.val) * (2 * s) ↔
          2 * s ≤ b.1.val + c.1.val := by
        constructor <;> intro h
        · by_contra hn
          have hlt : b.1.val + c.1.val < 2 * s := by omega
          have hm := Nat.mul_lt_mul_of_pos_right hlt ht
          nlinarith
        · have hm := Nat.mul_le_mul_right (2 * s) h
          nlinarith
      have hmem : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val ↔
          2 * s ≤ b.1.val + c.1.val := by
        simp [DistanceCounts.highTargets, c.1.isLt, c.2.isLt, hrval, hcval, hr, hc]
      rw [hnum]
      rw [Nat.cast_pow] at hshift
      exact ⟨hshift.1, hshift.2.trans (hmul.trans hmem.symm)⟩
    · have hshift := shifted_nat_threshold
        ((b.1.val + c.1.val) * (2 * s) + b.2.val + c.2.val) ((2 * s) ^ 2)
        (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have hnum : pairNumerator b c =
          (((b.1.val + c.1.val) * (2 * s) + b.2.val + c.2.val : ℕ) : ℝ) + 1 / 2 := by
        simp only [pairNumerator, hr, hc, if_false, Nat.cast_add, Nat.cast_mul]
        ring
      have hmem : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val ↔
          (2 * s) ^ 2 ≤ (b.1.val + c.1.val) * (2 * s) + b.2.val + c.2.val := by
        simp [DistanceCounts.highTargets, c.1.isLt, c.2.isLt, hrval, hcval, hr, hc]
      rw [hnum]
      rw [Nat.cast_pow] at hshift
      exact ⟨hshift.1, hshift.2.trans hmem.symm⟩

theorem pairExponent_ne_log_two {s : ℕ} (hs : 0 < s)
    (b c : Fin (2 * s) × Fin (2 * s)) : pairExponent b c ≠ Real.log 2 := by
  have hden : (0 : ℝ) < ((2 * s : ℕ) : ℝ) ^ 2 := by positivity
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  intro heq
  rw [pairExponent_formula, div_eq_iff hden.ne'] at heq
  exact (pairNumerator_threshold hs b c).1 ((mul_left_cancel₀ hlog.ne') heq)

/-- Exact high/low classification; no geometric threshold assumption is needed. -/
theorem log_two_lt_pairExponent_iff {s : ℕ} (hs : 0 < s)
    (b c : Fin (2 * s) × Fin (2 * s)) :
    Real.log 2 < pairExponent b c ↔
      (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val := by
  have hden : (0 : ℝ) < ((2 * s : ℕ) : ℝ) ^ 2 := by positivity
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [pairExponent_formula, lt_div_iff₀ hden, mul_lt_mul_iff_right₀ hlog]
  exact (pairNumerator_threshold hs b c).2

theorem pairExponent_lt_log_two_iff {s : ℕ} (hs : 0 < s)
    (b c : Fin (2 * s) × Fin (2 * s)) :
    pairExponent b c < Real.log 2 ↔
      (c.1.val, c.2.val) ∉ DistanceCounts.highTargets s b.1.val b.2.val := by
  rw [← log_two_lt_pairExponent_iff hs b c]
  exact ⟨fun h => not_lt_of_ge h.le, fun h =>
    lt_of_le_of_ne (le_of_not_gt h) (pairExponent_ne_log_two hs b c)⟩


end DistanceCounts.ThresholdWeights
end
end

-- Source: DistanceCounts/RepresentationCount.lean
section
/-! Finite Gaussian norm circles, their unit orbits, and prime-norm reductions. -/

noncomputable section

namespace DistanceCounts

/-- The actual Gaussian integers on a norm circle, enumerated inside a genuine disk. -/
def normCircle (n : ℕ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk 0 (Real.sqrt n)).filter (fun z => z.norm.natAbs = n)

lemma gaussian_complex_norm (z : GaussianInt) :
    ‖(z : ℂ)‖ = Real.sqrt (z.norm.natAbs : ℝ) := by
  rw [Complex.norm_def, ← GaussianInt.intCast_real_norm]
  congr 1
  simpa only [Int.cast_natCast] using
    congrArg (fun n : ℤ => (n : ℝ)) (GaussianInt.abs_natCast_norm z).symm

lemma mem_normCircle (n : ℕ) (z : GaussianInt) :
    z ∈ normCircle n ↔ z.norm.natAbs = n := by
  classical
  constructor
  · exact fun hz => (Finset.mem_filter.mp hz).2
  · intro hz
    apply Finset.mem_filter.mpr
    refine ⟨(mem_gaussianDisk _ _ _).mpr ?_, hz⟩
    simp only [dist_zero_right, gaussian_complex_norm, hz, le_refl]

lemma mem_normCircle_iff_norm (n : ℕ) (z : GaussianInt) :
    z ∈ normCircle n ↔ z.norm = (n : ℤ) := by
  rw [mem_normCircle, ← Int.natCast_inj, GaussianInt.abs_natCast_norm]

lemma self_mem_normCircle (z : GaussianInt) : z ∈ normCircle z.norm.natAbs :=
  (mem_normCircle _ _).mpr rfl


lemma ne_zero_of_mem_normCircle {n : ℕ} (hn : n ≠ 0) {z : GaussianInt}
    (hz : z ∈ normCircle n) : z ≠ 0 := by
  intro h
  subst z
  have := (mem_normCircle n 0).mp hz
  exact hn (by simpa using this.symm)

/-- This transfers the existing sum-of-two-squares theorem to the finite circle,
including its special convention at zero. -/
lemma normCircle_nonempty_iff_sum_two_squares (n : ℕ) :
    (normCircle n).Nonempty ↔ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.re.natAbs, z.im.natAbs, ?_⟩
    rw [← (mem_normCircle _ _).mp hz, GaussianInt.natAbs_norm_eq]
    ring
  · rintro ⟨a, b, hab⟩
    refine ⟨⟨a, b⟩, (mem_normCircle _ _).mpr ?_⟩
    simpa [GaussianInt.natAbs_norm_eq, pow_two] using hab.symm

lemma normCircle_nonempty_iff (n : ℕ) :
    (normCircle n).Nonempty ↔
      ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
  rw [normCircle_nonempty_iff_sum_two_squares, Nat.eq_sq_add_sq_iff]

/-- There are exactly four norm-one elements; no quotient or unit multiplicity
is silently discarded. -/
lemma normCircle_one :
    normCircle 1 = {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} := by
  classical
  ext z
  rcases z with ⟨a, b⟩
  constructor
  · intro hz
    have h : a * a + b * b = 1 := by
      simpa [Zsqrtd.norm] using (mem_normCircle_iff_norm 1 ⟨a, b⟩).mp hz
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    rcases ha with ⟨ha0, ha1⟩
    rcases hb with ⟨hb0, hb1⟩
    interval_cases a <;> interval_cases b <;> norm_num at *
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> cases hz <;>
      apply (mem_normCircle_iff_norm _ _).mpr <;> norm_num [Zsqrtd.norm]

lemma normCircle_one_card : (normCircle 1).card = 4 := by
  classical
  rw [normCircle_one]
  norm_num [Zsqrtd.ext_iff]


lemma mem_normCircle_one_iff (z : GaussianInt) : z ∈ normCircle 1 ↔ IsUnit z := by
  rw [mem_normCircle, Zsqrtd.norm_eq_one_iff]

/-- All four associates of an element, represented as actual Gaussian integers. -/
def normUnitOrbit (z : GaussianInt) : Finset GaussianInt := by
  classical
  exact (normCircle 1).image (fun u => z * u)

lemma mem_normUnitOrbit (z w : GaussianInt) :
    w ∈ normUnitOrbit z ↔ Associated z w := by
  classical
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact associated_mul_unit_right z u ((mem_normCircle_one_iff u).mp hu)
  · rintro ⟨u, hu⟩
    exact Finset.mem_image.mpr
      ⟨u, (mem_normCircle_one_iff _).mpr u.isUnit, hu⟩

lemma normUnitOrbit_card {z : GaussianInt} (hz : z ≠ 0) :
    (normUnitOrbit z).card = 4 := by
  classical
  rw [normUnitOrbit, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hz h),
    normCircle_one_card]


open scoped Classical in


/-- Multiplication by a nonzero Gaussian integer embeds every smaller norm circle. -/
lemma normCircle_mul_image_subset (a : GaussianInt) (n : ℕ) :
    (normCircle n).image (fun w => a * w) ⊆ normCircle (a.norm.natAbs * n) := by
  classical
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  rw [mem_normCircle, Zsqrtd.norm_mul, Int.natAbs_mul, (mem_normCircle _ _).mp hw]


/-- A Gaussian element of rational prime norm is genuinely a Gaussian prime. -/
lemma gaussian_prime_of_prime_norm {z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hz : z.norm.natAbs = p) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · intro hu
    have := (Zsqrtd.norm_eq_one_iff.mpr hu).symm.trans hz
    exact hp.ne_one this.symm
  · intro a b hab
    have hnorm : p = a.norm.natAbs * b.norm.natAbs := by
      rw [← hz, hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hp.isUnit_or_isUnit hnorm with ha | hb
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp ha))
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp hb))

/-- Every representation of a prime norm lies in one of the two conjugate
associate classes. This is a UFD consequence, not a counting assumption. -/
lemma normCircle_prime_eq_orbits {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) :
    normCircle p = normUnitOrbit z ∪ normUnitOrbit (star z) := by
  classical
  ext w
  rw [Finset.mem_union, mem_normUnitOrbit, mem_normUnitOrbit]
  constructor
  · intro hw
    have hw' := (mem_normCircle _ _).mp hw
    have hwp := gaussian_prime_of_prime_norm hp hw'
    have hzp := gaussian_prime_of_prime_norm hp hz
    have hcp := gaussian_prime_of_prime_norm hp (show (star z).norm.natAbs = p by simpa using hz)
    have he : (w.norm : GaussianInt) = (z.norm : GaussianInt) := by
      have he' : w.norm = z.norm := by
        rw [← GaussianInt.abs_natCast_norm w, ← GaussianInt.abs_natCast_norm z, hw', hz]
      rw [he']
    have hd : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← he, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hwp.dvd_or_dvd hd with hd | hd
    · exact Or.inl (hwp.associated_of_dvd hzp hd).symm
    · exact Or.inr (hwp.associated_of_dvd hcp hd).symm
  · intro hw
    apply (mem_normCircle _ _).mpr
    rcases hw with hw | hw
    · exact (congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by norm_num) hw)).symm.trans hz
    · simpa using (congrArg Int.natAbs
        (Zsqrtd.norm_eq_of_associated (by norm_num) hw)).symm.trans
          (show (star z).norm.natAbs = p by simpa using hz)

lemma normCircle_prime_card_le_eight {p : ℕ} (hp : p.Prime) :
    (normCircle p).card ≤ 8 := by
  classical
  by_cases h : (normCircle p).Nonempty
  · obtain ⟨z, hz⟩ := h
    have hz0 := ne_zero_of_mem_normCircle hp.ne_zero hz
    rw [normCircle_prime_eq_orbits hp ((mem_normCircle _ _).mp hz)]
    calc
      _ ≤ (normUnitOrbit z).card + (normUnitOrbit (star z)).card := Finset.card_union_le _ _
      _ = 8 := by rw [normUnitOrbit_card hz0, normUnitOrbit_card (by simpa using hz0)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

lemma prime_norm_re_ne_zero {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) : z.re ≠ 0 := by
  intro hre
  apply hp.prime.not_isSquare
  refine ⟨z.im.natAbs, ?_⟩
  simpa [GaussianInt.natAbs_norm_eq, hre] using hz.symm

lemma prime_norm_im_ne_zero {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) : z.im ≠ 0 := by
  intro him
  apply hp.prime.not_isSquare
  refine ⟨z.re.natAbs, ?_⟩
  simpa [GaussianInt.natAbs_norm_eq, him] using hz.symm

/-- At a split rational prime the two conjugate Gaussian prime classes are
distinct. The four units are checked explicitly, including the axis cases. -/
lemma not_associated_conj_of_split_prime_norm {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) {z : GaussianInt} (hz : z.norm.natAbs = p) :
    ¬Associated z (star z) := by
  rintro ⟨u, hu⟩
  have hunit := (mem_normCircle_one_iff (u : GaussianInt)).mpr u.isUnit
  rw [normCircle_one] at hunit
  simp only [Finset.mem_insert, Finset.mem_singleton] at hunit
  have hnorm : z.re * z.re + z.im * z.im = (p : ℤ) := by
    have h := (mem_normCircle_iff_norm p z).mp ((mem_normCircle p z).mpr hz)
    simpa [Zsqrtd.norm] using h
  have hp4' : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
  rcases hunit with hunit | hunit | hunit | hunit
  · have him := congrArg Zsqrtd.im hu
    simp [hunit] at him
    exact prime_norm_im_ne_zero hp hz (by omega)
  · have hre := congrArg Zsqrtd.re hu
    simp [hunit] at hre
    exact prime_norm_re_ne_zero hp hz (by omega)
  · have hre := congrArg Zsqrtd.re hu
    simp [hunit] at hre
    have him : z.im = -z.re := by omega
    rw [him] at hnorm
    have heven : (p : ℤ) = 2 * (z.re * z.re) := by nlinarith [hnorm]
    omega
  · have hre := congrArg Zsqrtd.re hu
    simp [hunit] at hre
    have him : z.im = z.re := by omega
    rw [him] at hnorm
    have heven : (p : ℤ) = 2 * (z.re * z.re) := by nlinarith [hnorm]
    omega


/-- Removing an inert rational prime from both coordinates is an exact
bijection of norm circles, even when the residual norm is zero. -/
theorem normCircle_inert_square (p n : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    normCircle (p * p * n) = (normCircle n).image (fun w => (p : GaussianInt) * w) := by
  classical
  ext z
  constructor
  · intro hz
    have hz' := (mem_normCircle _ _).mp hz
    have hpd : p ∣ z.norm.natAbs := by
      rw [hz']
      exact ⟨p * n, by ring⟩
    obtain ⟨w, rfl⟩ := (GaussianNorm.inert_dvd_natNorm_iff p hp hp3 z).mp hpd
    refine Finset.mem_image.mpr ⟨w, (mem_normCircle _ _).mpr ?_, rfl⟩
    have hmul : (p * p) * w.norm.natAbs = (p * p) * n := by
      simpa [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, Int.natAbs_mul] using hz'
    exact mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero) hmul
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    apply (mem_normCircle _ _).mpr
    simp [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, Int.natAbs_mul,
      (mem_normCircle _ _).mp hw]

theorem normCircle_inert_square_card (p n : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) :
    (normCircle (p * p * n)).card = (normCircle n).card := by
  classical
  rw [normCircle_inert_square p n hp hp3]
  apply Finset.card_image_of_injective
  have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact fun _ _ h => mul_left_cancel₀ hp0 h


/-- Exact prime-step decomposition before counting overlaps. Unlike the
prime-norm case, the two images can overlap when `p` divides `n`. -/
theorem normCircle_prime_mul (p n : ℕ) (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) :
    normCircle (p * n) =
      (normCircle n).image (fun v => z * v) ∪
      (normCircle n).image (fun v => star z * v) := by
  classical
  have hzp := gaussian_prime_of_prime_norm hp hz
  have hzc : (star z).norm.natAbs = p := by simpa using hz
  have hzn : z.norm = (p : ℤ) :=
    (mem_normCircle_iff_norm _ _).mp ((mem_normCircle _ _).mpr hz)
  have hpcast : (p : GaussianInt) = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hzn]
    simp
  ext w
  constructor
  · intro hw
    have hwn := (mem_normCircle_iff_norm _ _).mp hw
    have hwn' := (mem_normCircle _ _).mp hw
    have hd : z ∣ w * star w := by
      rw [← Zsqrtd.norm_eq_mul_conj, hwn, Int.cast_natCast, Nat.cast_mul, hpcast]
      exact dvd_mul_of_dvd_left (dvd_mul_right z (star z)) _
    have hdiv : z ∣ w ∨ star z ∣ w := by
      rcases hzp.dvd_or_dvd hd with hd | hd
      · exact Or.inl hd
      · right
        obtain ⟨v, hv⟩ := hd
        exact ⟨star v, by simpa using congrArg star hv⟩
    apply Finset.mem_union.mpr
    rcases hdiv with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · left
      apply Finset.mem_image.mpr
      refine ⟨v, (mem_normCircle _ _).mpr ?_, rfl⟩
      have hmul : p * v.norm.natAbs = p * n := by
        simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hz] using hwn'
      exact mul_left_cancel₀ hp.ne_zero hmul
    · right
      apply Finset.mem_image.mpr
      refine ⟨v, (mem_normCircle _ _).mpr ?_, rfl⟩
      have hmul : p * v.norm.natAbs = p * n := by
        simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hzc, hz] using hwn'
      exact mul_left_cancel₀ hp.ne_zero hmul
  · intro hw
    rcases Finset.mem_union.mp hw with hw | hw
    · simpa [hz] using normCircle_mul_image_subset z n hw
    · simpa [hzc, hz] using normCircle_mul_image_subset (star z) n hw

end DistanceCounts
end
end

-- Source: DistanceCounts/GaussianDivisibility.lean
section
/-! Actual Gaussian divisibility populations and their first two split-prime moments. -/

noncomputable section

namespace DistanceCounts.GaussianDivisibility

/-- Squared covolume of multiplication by a Gaussian integer. -/
def normMass (d : GaussianInt) : ℝ := d.norm.natAbs

lemma normMass_mul (a b : GaussianInt) : normMass (a * b) = normMass a * normMass b := by
  simp [normMass, Zsqrtd.norm_mul, Int.natAbs_mul]

lemma normMass_star (d : GaussianInt) : normMass (star d) = normMass d := by
  simp [normMass]

lemma normMass_natCast (n : ℕ) : normMass (n : GaussianInt) = (n : ℝ) ^ 2 := by
  simp [normMass, Zsqrtd.norm_natCast, pow_two]

lemma normMass_eq_sq_norm (d : GaussianInt) : normMass d = ‖(d : ℂ)‖ ^ 2 := by
  rw [gaussian_complex_norm, Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

lemma one_le_normMass {d : GaussianInt} (hd : d ≠ 0) : 1 ≤ normMass d := by
  have h : 0 < d.norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hd)
  change (1 : ℝ) ≤ (d.norm.natAbs : ℝ)
  exact_mod_cast Nat.succ_le_of_lt h

lemma one_le_complex_norm {d : GaussianInt} (hd : d ≠ 0) : 1 ≤ ‖(d : ℂ)‖ := by
  have h := one_le_normMass hd
  rw [normMass_eq_sq_norm] at h
  nlinarith [norm_nonneg (d : ℂ)]

/-- The filtered disk, including zero, of multiples of `d`. -/
def divisorDisk (d : GaussianInt) (R : ℝ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk 0 R).filter (fun z => d ∣ z)

/-- The actual norm-divisibility event, not independent surrogate variables. -/
def primeDisk (p : ℕ) (R : ℝ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk 0 R).filter (fun z => p ∣ z.norm.natAbs)

lemma mem_divisorDisk (d z : GaussianInt) (R : ℝ) :
    z ∈ divisorDisk d R ↔ dist (z : ℂ) 0 ≤ R ∧ d ∣ z := by
  classical
  simp [divisorDisk, mem_gaussianDisk]

lemma mem_primeDisk (p : ℕ) (z : GaussianInt) (R : ℝ) :
    z ∈ primeDisk p R ↔ dist (z : ℂ) 0 ≤ R ∧ p ∣ z.norm.natAbs := by
  classical
  simp [primeDisk, mem_gaussianDisk]

lemma divisorDisk_eq_coset (d : GaussianInt) (hd : d ≠ 0) (R : ℝ) :
    divisorDisk d R = gaussianCosetDisk 0 d 0 R := by
  classical
  ext z
  rw [mem_divisorDisk, mem_gaussianCosetDisk _ _ _ hd]
  simp only [zero_add]
  constructor
  · rintro ⟨hR, w, hw⟩
    exact ⟨⟨w, hw.symm⟩, hR⟩
  · rintro ⟨⟨w, hw⟩, hR⟩
    exact ⟨hR, w, hw.symm⟩

/-- The sharp scale-sensitive error inherited from the genuine ideal lattice. -/
theorem divisorDisk_card_error_scaled (d : GaussianInt) (hd : d ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    |((divisorDisk d R).card : ℝ) - Real.pi * R ^ 2 / normMass d| ≤
      (4 * Real.pi) * (R / ‖(d : ℂ)‖ + 1) := by
  have h := gaussianCosetDisk_card_error 0 d hd 0 hR
  rw [← divisorDisk_eq_coset d hd R] at h
  simpa only [normMass_eq_sq_norm, div_pow, mul_div_assoc] using h

/-- A single constant works simultaneously for every nonzero Gaussian divisor. -/
theorem divisorDisk_card_error (d : GaussianInt) (hd : d ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    |((divisorDisk d R).card : ℝ) - Real.pi * R ^ 2 / normMass d| ≤
      (4 * Real.pi) * (R + 1) := by
  apply (divisorDisk_card_error_scaled d hd hR).trans
  have hn := one_le_complex_norm hd
  have hs : R / ‖(d : ℂ)‖ ≤ R :=
    (div_le_iff₀ (by linarith : 0 < ‖(d : ℂ)‖)).mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left
    (show R / ‖(d : ℂ)‖ + 1 ≤ R + 1 by linarith) (by positivity)

/-- Once zero is removed the count has no additive error, even for very large divisors. -/
theorem divisorDisk_erase_zero_card_upper (d : GaussianInt) (hd : d ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (((divisorDisk d R).erase 0).card : ℝ) ≤ 9 * Real.pi * R ^ 2 / normMass d := by
  classical
  by_cases he : ((divisorDisk d R).erase 0).Nonempty
  · obtain ⟨w, hw⟩ := he
    obtain ⟨hw0, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwr, u, rfl⟩ := (mem_divisorDisk d w R).mp hw
    have hu : u ≠ 0 := by intro h; simp [h] at hw0
    have hn : 0 < ‖(d : ℂ)‖ := by linarith [one_le_complex_norm hd]
    have hr1 : 1 ≤ R / ‖(d : ℂ)‖ := by
      have hu1 := one_le_complex_norm hu
      simp only [dist_zero_right, GaussianInt.toComplex_mul, norm_mul] at hwr
      apply (le_div_iff₀ hn).mpr
      nlinarith
    have hc : (((divisorDisk d R).erase 0).card : ℝ) ≤
        ((gaussianDisk 0 (R / ‖(d : ℂ)‖)).card : ℝ) := by
      have hcard := Finset.card_le_card (Finset.erase_subset (s := divisorDisk d R) 0)
      have heq : (divisorDisk d R).card =
          (gaussianDisk 0 (R / ‖(d : ℂ)‖)).card := by
        rw [divisorDisk_eq_coset d hd, gaussianCosetDisk_card _ _ hd]
        simp
      rw [heq] at hcard
      exact_mod_cast hcard
    have hupp := gaussianDisk_card_upper 0 (div_nonneg hR (norm_nonneg (d : ℂ)))
    have hs : (R / ‖(d : ℂ)‖ + 2) ^ 2 ≤ 9 * (R / ‖(d : ℂ)‖) ^ 2 := by
      nlinarith
    calc
      _ ≤ Real.pi * (R / ‖(d : ℂ)‖ + 2) ^ 2 := hc.trans hupp
      _ ≤ Real.pi * (9 * (R / ‖(d : ℂ)‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hs Real.pi_nonneg
      _ = _ := by rw [normMass_eq_sq_norm, div_pow]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by positivity) (by unfold normMass; positivity)

lemma exists_split_factor (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ z : GaussianInt, z.norm.natAbs = p := by
  obtain ⟨a, b, hab⟩ := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)
  obtain ⟨z, hz⟩ := (normCircle_nonempty_iff_sum_two_squares p).mpr ⟨a, b, hab.symm⟩
  exact ⟨z, (mem_normCircle _ _).mp hz⟩

lemma split_factorization {p : ℕ} {z : GaussianInt} (hz : z.norm.natAbs = p) :
    (p : GaussianInt) = z * star z := by
  have hn : z.norm = (p : ℤ) :=
    (mem_normCircle_iff_norm _ _).mp ((mem_normCircle _ _).mpr hz)
  rw [← Zsqrtd.norm_eq_mul_conj, hn]
  simp

/-- The exact split-prime divisibility disjunction. -/
theorem split_dvd_norm_iff {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) (w : GaussianInt) :
    p ∣ w.norm.natAbs ↔ z ∣ w ∨ star z ∣ w := by
  have hzp := gaussian_prime_of_prime_norm hp hz
  constructor
  · intro h
    have hc : (p : GaussianInt) ∣ (w.norm : GaussianInt) := by
      simpa only [Int.cast_natCast] using
        (Zsqrtd.intCast_dvd_intCast (p : ℤ) w.norm).mpr ((Int.natCast_dvd).mpr h)
    have hzpc : z ∣ (p : GaussianInt) := by
      rw [split_factorization hz]
      exact dvd_mul_right _ _
    have hd := dvd_trans hzpc hc
    rw [Zsqrtd.norm_eq_mul_conj] at hd
    rcases hzp.dvd_or_dvd hd with hw | hw
    · exact Or.inl hw
    · right
      obtain ⟨u, hu⟩ := hw
      refine ⟨star u, ?_⟩
      simpa [mul_comm] using congrArg star hu
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩) <;>
      simp [Zsqrtd.norm_mul, Int.natAbs_mul, hz]

/-- Both conjugate factors divide exactly the rational-prime multiples. -/
theorem split_factor_inter_iff {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {z : GaussianInt} (hz : z.norm.natAbs = p) (w : GaussianInt) :
    z ∣ w ∧ star z ∣ w ↔ (p : GaussianInt) ∣ w := by
  have hzp := gaussian_prime_of_prime_norm hp hz
  have hcp := gaussian_prime_of_prime_norm hp (show (star z).norm.natAbs = p by simpa using hz)
  have hnot : ¬star z ∣ z := by
    intro h
    exact not_associated_conj_of_split_prime_norm hp hp4 hz
      (hcp.associated_of_dvd hzp h).symm
  rw [split_factorization hz]
  constructor
  · rintro ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨v, rfl⟩ := (hcp.dvd_or_dvd hu).resolve_left hnot
    exact ⟨v, by ring⟩
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩

lemma primeDisk_eq_union {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm.natAbs = p) (R : ℝ) :
    primeDisk p R = divisorDisk z R ∪ divisorDisk (star z) R := by
  classical
  ext w
  simp only [Finset.mem_union, mem_primeDisk, mem_divisorDisk, split_dvd_norm_iff hp hz]
  tauto

lemma split_divisorDisk_inter {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {z : GaussianInt} (hz : z.norm.natAbs = p) (R : ℝ) :
    divisorDisk z R ∩ divisorDisk (star z) R = divisorDisk (p : GaussianInt) R := by
  classical
  ext w
  simp only [Finset.mem_inter, mem_divisorDisk]
  have h := split_factor_inter_iff hp hp4 hz w
  tauto

lemma divisorDisk_inter (a b : GaussianInt) (hab : IsCoprime a b) (R : ℝ) :
    divisorDisk a R ∩ divisorDisk b R = divisorDisk (a * b) R := by
  classical
  ext w
  simp only [Finset.mem_inter, mem_divisorDisk]
  constructor
  · rintro ⟨⟨hw, ha⟩, _, hb⟩
    exact ⟨hw, hab.mul_dvd ha hb⟩
  · rintro ⟨hw, h⟩
    exact ⟨⟨hw, dvd_trans (dvd_mul_right _ _) h⟩,
      hw, dvd_trans (dvd_mul_left _ _) h⟩

/-- The three-term inclusion-exclusion estimate, with no probabilistic input. -/
lemma card_union_error (A B : Finset GaussianInt) (a b c E : ℝ)
    (ha : |(A.card : ℝ) - a| ≤ E) (hb : |(B.card : ℝ) - b| ≤ E)
    (hc : |((A ∩ B).card : ℝ) - c| ≤ E) :
    |((A ∪ B).card : ℝ) - (a + b - c)| ≤ 3 * E := by
  classical
  have he : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) =
      (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  apply abs_le.mpr
  constructor <;> linarith

/-- Natural density of the split norm-divisibility event. -/
def splitDensity (p : ℕ) : ℝ := 2 / (p : ℝ) - 1 / (p : ℝ) ^ 2

/-- A divisor coprime to `p` can be imposed without changing the local split density.
This is the three-term building block for the genuine nine-term second moment. -/
theorem divisor_primeDisk_card_error (d : GaussianInt) (hd : d ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hdp : IsCoprime d (p : GaussianInt)) {R : ℝ} (hR : 0 ≤ R) :
    |((divisorDisk d R ∩ primeDisk p R).card : ℝ) -
      Real.pi * R ^ 2 * splitDensity p / normMass d| ≤
      (12 * Real.pi) * (R + 1) := by
  classical
  obtain ⟨z, hz⟩ := exists_split_factor p hp hp4
  have hz0 := (gaussian_prime_of_prime_norm hp hz).ne_zero
  have hzc0 : star z ≠ 0 := by simpa using hz0
  have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdz : IsCoprime d z := hdp.of_isCoprime_of_dvd_right
    (by rw [split_factorization hz]; exact dvd_mul_right _ _)
  have hdc : IsCoprime d (star z) := hdp.of_isCoprime_of_dvd_right
    (by rw [split_factorization hz]; exact dvd_mul_left _ _)
  let A := divisorDisk d R ∩ divisorDisk z R
  let B := divisorDisk d R ∩ divisorDisk (star z) R
  have hA : A = divisorDisk (d * z) R := divisorDisk_inter d z hdz R
  have hB : B = divisorDisk (d * star z) R := divisorDisk_inter d (star z) hdc R
  have hI : A ∩ B = divisorDisk (d * (p : GaussianInt)) R := by
    change (divisorDisk d R ∩ divisorDisk z R) ∩
      (divisorDisk d R ∩ divisorDisk (star z) R) = _
    rw [← Finset.inter_inter_distrib_left, split_divisorDisk_inter hp hp4 hz,
      divisorDisk_inter d (p : GaussianInt) hdp]
  have hU : divisorDisk d R ∩ primeDisk p R = A ∪ B := by
    rw [primeDisk_eq_union hp hz, Finset.inter_union_distrib_left]
  have eA := divisorDisk_card_error (d * z) (mul_ne_zero hd hz0) hR
  have eB := divisorDisk_card_error (d * star z) (mul_ne_zero hd hzc0) hR
  have eI := divisorDisk_card_error (d * (p : GaussianInt)) (mul_ne_zero hd hp0) hR
  rw [← hA] at eA
  rw [← hB] at eB
  rw [← hI] at eI
  have he := card_union_error A B _ _ _ _ eA eB eI
  have hm : Real.pi * R ^ 2 / normMass (d * z) +
      Real.pi * R ^ 2 / normMass (d * star z) -
      Real.pi * R ^ 2 / normMass (d * (p : GaussianInt)) =
      Real.pi * R ^ 2 * splitDensity p / normMass d := by
    have hn : normMass z = (p : ℝ) := by simp [normMass, hz]
    have hdN : normMass d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (one_le_normMass hd))
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [normMass_mul, normMass_mul, normMass_mul, normMass_star, hn, normMass_natCast]
    unfold splitDensity
    field_simp [hdN, hpR] <;> ring
  rw [hm, ← hU] at he
  convert he using 1 <;> ring

/-- First moment for the actual split-prime norm event, uniformly in the prime. -/
theorem primeDisk_card_error (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    |((primeDisk p R).card : ℝ) - Real.pi * R ^ 2 * splitDensity p| ≤
      (12 * Real.pi) * (R + 1) := by
  have he := divisor_primeDisk_card_error 1 one_ne_zero p hp hp4 isCoprime_one_left hR
  have hs : divisorDisk 1 R ∩ primeDisk p R = primeDisk p R := by
    classical
    ext w
    simp only [Finset.mem_inter, mem_divisorDisk, mem_primeDisk, one_dvd, and_true]
    tauto
  simpa [hs, normMass] using he

/-- The two distinct-prime events have the product main term and a universal error.
The proof expands their two three-term union identities into nine genuine ideal counts. -/
theorem primeDisk_inter_card_error (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {R : ℝ} (hR : 0 ≤ R) :
    |((primeDisk p R ∩ primeDisk q R).card : ℝ) -
      Real.pi * R ^ 2 * splitDensity p * splitDensity q| ≤
      (36 * Real.pi) * (R + 1) := by
  classical
  obtain ⟨z, hz⟩ := exists_split_factor q hq hq4
  have hz0 := (gaussian_prime_of_prime_norm hq hz).ne_zero
  have hzc0 : star z ≠ 0 := by simpa using hz0
  have hq0 : (q : GaussianInt) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqp : IsCoprime (q : GaussianInt) (p : GaussianInt) :=
    ((Nat.coprime_primes hq hp).mpr hpq.symm).cast
  have hzp : IsCoprime z (p : GaussianInt) := hqp.of_isCoprime_of_dvd_left
    (by rw [split_factorization hz]; exact dvd_mul_right _ _)
  have hcp : IsCoprime (star z) (p : GaussianInt) := hqp.of_isCoprime_of_dvd_left
    (by rw [split_factorization hz]; exact dvd_mul_left _ _)
  let A := divisorDisk z R ∩ primeDisk p R
  let B := divisorDisk (star z) R ∩ primeDisk p R
  have hI : A ∩ B = divisorDisk (q : GaussianInt) R ∩ primeDisk p R := by
    change (divisorDisk z R ∩ primeDisk p R) ∩
      (divisorDisk (star z) R ∩ primeDisk p R) = _
    rw [Finset.inter_inter_inter_comm, Finset.inter_self,
      split_divisorDisk_inter hq hq4 hz]
  have hU : primeDisk p R ∩ primeDisk q R = A ∪ B := by
    rw [Finset.inter_comm, primeDisk_eq_union hq hz, Finset.union_inter_distrib_right]
  have eA := divisor_primeDisk_card_error z hz0 p hp hp4 hzp hR
  have eB := divisor_primeDisk_card_error (star z) hzc0 p hp hp4 hcp hR
  have eI := divisor_primeDisk_card_error (q : GaussianInt) hq0 p hp hp4 hqp hR
  rw [← hI] at eI
  have he := card_union_error A B _ _ _ _ eA eB eI
  have hm : Real.pi * R ^ 2 * splitDensity p / normMass z +
      Real.pi * R ^ 2 * splitDensity p / normMass (star z) -
      Real.pi * R ^ 2 * splitDensity p / normMass (q : GaussianInt) =
      Real.pi * R ^ 2 * splitDensity p * splitDensity q := by
    have hn : normMass z = (q : ℝ) := by simp [normMass, hz]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [normMass_star, hn, normMass_natCast]
    unfold splitDensity
    field_simp [hpR, hqR] <;> ring
  rw [hm, ← hU] at he
  convert he using 1 <;> ring

/-- Exact population adjustment: zero contributes one to every raw divisibility count. -/
lemma erase_zero_card (S : Finset GaussianInt) (hS : 0 ∈ S) :
    ((S.erase 0).card : ℝ) = (S.card : ℝ) - 1 := by
  classical
  have h := Finset.card_erase_add_one hS
  have hc : ((S.erase 0).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast h
  linarith

lemma primeDisk_zero_mem (p : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ∈ primeDisk p R := by
  rw [mem_primeDisk]
  simpa using hR

lemma erase_zero_card_error (S : Finset GaussianInt) (hS : 0 ∈ S)
    (M C R : ℝ) (hR : 0 ≤ R) (he : |(S.card : ℝ) - M| ≤ C * (R + 1)) :
    |((S.erase 0).card : ℝ) - M| ≤ (C + 1) * (R + 1) := by
  rw [erase_zero_card S hS]
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> nlinarith

/-- First moment in the nonzero population used for point-weighted normal order. -/
theorem primeDisk_erase_zero_card_error (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    |(((primeDisk p R).erase 0).card : ℝ) - Real.pi * R ^ 2 * splitDensity p| ≤
      (12 * Real.pi + 1) * (R + 1) :=
  erase_zero_card_error _ (primeDisk_zero_mem p hR) _ _ _ hR (primeDisk_card_error p hp hp4 hR)

/-- Off-diagonal second moment after removing the common zero vector. -/
theorem primeDisk_inter_erase_zero_card_error (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {R : ℝ} (hR : 0 ≤ R) :
    |(((primeDisk p R ∩ primeDisk q R).erase 0).card : ℝ) -
      Real.pi * R ^ 2 * splitDensity p * splitDensity q| ≤
      (36 * Real.pi + 1) * (R + 1) := by
  classical
  exact erase_zero_card_error _
    (Finset.mem_inter.mpr ⟨primeDisk_zero_mem p hR, primeDisk_zero_mem q hR⟩)
    _ _ _ hR (primeDisk_inter_card_error p q hp hq hp4 hq4 hpq hR)

end DistanceCounts.GaussianDivisibility
end
end

-- Source: DistanceCounts/SieveWeights.lean
section
/-! Exact finite Boolean-divisor Möbius inversion and optimal Selberg square weights. -/

noncomputable section

namespace DistanceCounts.SieveWeights

open Finset

variable {α : Type*} [DecidableEq α]

/-- A finite lower ideal in the Boolean divisor lattice. The prime indices need not be
natural numbers; in particular, conjugate Gaussian primes can have the same norm. -/
structure DivisorFamily (α : Type*) [DecidableEq α] where
  members : Finset (Finset α)
  nonempty : members.Nonempty
  lower : ∀ {S T}, T ∈ members → S ⊆ T → S ∈ members

variable (F : DivisorFamily α)

 def norm (n : α → ℝ) (S : Finset α) : ℝ := ∏ p ∈ S, n p
 def phi (n : α → ℝ) (S : Finset α) : ℝ := ∏ p ∈ S, (n p - 1)
 def mobius (S : Finset α) : ℝ := (-1) ^ S.card

namespace DivisorFamily

 def mass (n : α → ℝ) : ℝ := ∑ S ∈ F.members, 1 / phi n S
 def optimalY (n : α → ℝ) (S : Finset α) : ℝ :=
  if S ∈ F.members then mobius S / (phi n S * F.mass n) else 0
 def inverse (y : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ T ∈ F.members, if S ⊆ T then mobius (T \ S) * y T else 0
 def zeta (f : Finset α → ℝ) (R : Finset α) : ℝ :=
  ∑ S ∈ F.members, if R ⊆ S then f S else 0
 def weight (n : α → ℝ) (S : Finset α) : ℝ :=
  norm n S * F.inverse (F.optimalY n) S

 theorem empty_mem : ∅ ∈ F.members := by
  obtain ⟨T, hT⟩ := F.nonempty
  exact F.lower hT (empty_subset T)

 theorem norm_pos (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (S : Finset α) :
    0 < norm n S := by
  exact prod_pos fun p _ => lt_of_lt_of_le (by norm_num) (hn p)

 theorem phi_one_le (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (S : Finset α) :
    1 ≤ phi n S := by
  apply one_le_prod
  intro p _
  linarith [hn p]

 theorem phi_pos (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (S : Finset α) :
    0 < phi n S := lt_of_lt_of_le zero_lt_one (phi_one_le n hn S)

 theorem mass_pos (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) : 0 < F.mass n := by
  exact sum_pos (fun S _ => one_div_pos.mpr (phi_pos n hn S)) F.nonempty

 theorem mobius_mul_self (S : Finset α) : mobius S * mobius S = 1 := by
  unfold mobius
  rw [← mul_pow]
  norm_num

 theorem abs_mobius (S : Finset α) : |mobius S| = 1 := by
  simp [mobius, abs_pow]

 theorem mobius_sdiff_mul (S T : Finset α) (hST : S ⊆ T) :
    mobius (T \ S) * mobius S = mobius T := by
  unfold mobius
  rw [← pow_add, card_sdiff_add_card_eq_card hST]

 theorem mobius_sdiff_mul_mobius (S T : Finset α) (hST : S ⊆ T) :
    mobius (T \ S) * mobius T = mobius S := by
  rw [← mobius_sdiff_mul S T hST]
  rw [← mul_assoc, mobius_mul_self, one_mul]

 theorem sum_mobius_powerset (T : Finset α) :
    (∑ S ∈ T.powerset, mobius S) = if T = ∅ then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Finset.sum_powerset_neg_one_pow_card (x := T))
  simpa [mobius] using h

/-- Cancellation on a Boolean interval, established by complementation in its top. -/
 theorem interval_cancellation (R T : Finset α) (hT : T ∈ F.members) :
    (∑ S ∈ F.members, if R ⊆ S ∧ S ⊆ T then mobius (T \ S) else 0) =
      if R = T then 1 else 0 := by
  by_cases hRT : R ⊆ T
  · rw [← sum_filter]
    have hsum : (∑ S ∈ F.members.filter (fun S => R ⊆ S ∧ S ⊆ T),
        mobius (T \ S)) = ∑ U ∈ (T \ R).powerset, mobius U := by
      apply sum_bij (fun S _ => T \ S)
      · intro S hS
        simp only [mem_filter] at hS
        rw [mem_powerset]
        intro p hp
        simp only [mem_sdiff] at hp ⊢
        exact ⟨hp.1, fun hpR => hp.2 (hS.2.1 hpR)⟩
      · intro S hS U hU heq
        simp only [mem_filter] at hS hU
        apply Finset.ext
        intro p
        have hh := Finset.ext_iff.mp heq p
        simp only [mem_sdiff] at hh
        have h1 := hS.2.2
        have h2 := hU.2.2
        simp only [Finset.subset_iff] at h1 h2
        aesop
      · intro U hU
        have hu : U ⊆ T \ R := mem_powerset.mp hU
        refine ⟨T \ U, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨F.lower hT sdiff_subset, ?_, sdiff_subset⟩
          intro p hp
          rw [mem_sdiff]
          exact ⟨hRT hp, fun hpU => (mem_sdiff.mp (hu hpU)).2 hp⟩
        · apply Finset.ext
          intro p
          have hsub : U ⊆ T := hu.trans sdiff_subset
          simp only [Finset.subset_iff] at hsub
          simp only [mem_sdiff]
          aesop
      · intro S _
        rfl
    rw [hsum, sum_mobius_powerset]
    have he : T \ R = ∅ ↔ R = T := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => subset_antisymm hRT h, fun h => h ▸ subset_rfl⟩
    simp only [he]
  · have hne : R ≠ T := fun h => hRT (h ▸ subset_rfl)
    rw [if_neg hne]
    apply sum_eq_zero
    intro S _
    have hh : ¬ (R ⊆ S ∧ S ⊆ T) := fun h => hRT (h.1.trans h.2)
    simp [hh]

/-- Finite upper Möbius inversion. No arithmetic-function or ideal axiom is used. -/
 theorem zeta_inverse (y : Finset α → ℝ) (R : Finset α) :
    F.zeta (F.inverse y) R = if R ∈ F.members then y R else 0 := by
  unfold zeta inverse
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  have hterm : ∀ T ∈ F.members,
      (∑ S ∈ F.members,
        if R ⊆ S then (if S ⊆ T then mobius (T \ S) * y T else 0) else 0) =
      (if R = T then 1 else 0) * y T := by
    intro T hT
    rw [← F.interval_cancellation R T hT, sum_mul]
    apply sum_congr rfl
    intro S _
    by_cases hRS : R ⊆ S <;> by_cases hST : S ⊆ T <;> simp [hRS, hST]
  rw [sum_congr rfl hterm]
  by_cases hR : R ∈ F.members
  · simp [hR]
  · simp [hR]


 theorem weight_div_norm (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (S : Finset α) :
    F.weight n S / norm n S = F.inverse (F.optimalY n) S := by
  unfold weight
  exact mul_div_cancel_left₀ _ (norm_pos n hn S).ne'

 theorem transform_weight (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (R : Finset α) :
    (∑ S ∈ F.members, if R ⊆ S then F.weight n S / norm n S else 0) =
      F.optimalY n R := by
  simp_rw [F.weight_div_norm n hn]
  rw [← zeta, F.zeta_inverse]
  by_cases hR : R ∈ F.members <;> simp [optimalY, hR]

 theorem weight_empty (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) :
    F.weight n ∅ = 1 := by
  have hG := (F.mass_pos n hn).ne'
  unfold weight inverse
  simp only [norm, prod_empty, one_mul, empty_subset, sdiff_empty, if_true]
  have hterm : ∀ T ∈ F.members,
      mobius T * F.optimalY n T = (1 / phi n T) / F.mass n := by
    intro T hT
    rw [optimalY, if_pos hT]
    have hp := (phi_pos n hn T).ne'
    have hm := mobius_mul_self T
    field_simp
    nlinarith
  rw [sum_congr rfl hterm, ← sum_div, ← mass, div_self hG]

 theorem phi_divisor_sum (n : α → ℝ) (T : Finset α) :
    (∑ R ∈ T.powerset, phi n R) = norm n T := by
  simpa [phi, norm] using (Finset.prod_add_one (f := fun p => n p - 1) T).symm

 theorem phi_common_divisor_sum (n : α → ℝ) (S T : Finset α)
    (hS : S ∈ F.members) :
    (∑ R ∈ F.members, if R ⊆ S ∧ R ⊆ T then phi n R else 0) =
      norm n (S ∩ T) := by
  rw [← sum_filter]
  have he : F.members.filter (fun R => R ⊆ S ∧ R ⊆ T) = (S ∩ T).powerset := by
    ext R
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    exact ⟨fun h => h.2, fun h => ⟨F.lower hS h.1, h⟩⟩
  rw [he, phi_divisor_sum]

 theorem norm_union_inter (n : α → ℝ) (S T : Finset α) :
    norm n (S ∪ T) * norm n (S ∩ T) = norm n S * norm n T :=
  prod_union_inter

/-- Boolean version of Mathlib's `mainSum_lambdaSquared_eq_sum_mul_sum_sq`.
The two distinct prime ideals above a split prime remain distinct indices. -/
 theorem quadratic_diagonal (n : α → ℝ) (hn : ∀ p, 2 ≤ n p)
    (w : Finset α → ℝ) :
    (∑ S ∈ F.members, ∑ T ∈ F.members, w S * w T / norm n (S ∪ T)) =
      ∑ R ∈ F.members, phi n R *
        (∑ S ∈ F.members, if R ⊆ S then w S / norm n S else 0) ^ 2 := by
  have hkernel : ∀ S ∈ F.members, ∀ T ∈ F.members,
      w S * w T / norm n (S ∪ T) =
        ∑ R ∈ F.members, if R ⊆ S ∧ R ⊆ T then
          phi n R * (w S / norm n S) * (w T / norm n T) else 0 := by
    intro S hS T _
    have hN := norm_union_inter n S T
    have h1 := (norm_pos n hn S).ne'
    have h2 := (norm_pos n hn T).ne'
    have h3 := (norm_pos n hn (S ∪ T)).ne'
    calc
      _ = norm n (S ∩ T) * (w S / norm n S) * (w T / norm n T) := by
        field_simp
        nlinarith [congrArg (fun x : ℝ => w S * w T * x) hN]
      _ = _ := by
        rw [← F.phi_common_divisor_sum n S T hS, sum_mul, sum_mul]
        apply sum_congr rfl
        intro R _
        split_ifs <;> simp
  calc
    _ = ∑ S ∈ F.members, ∑ T ∈ F.members, ∑ R ∈ F.members,
        if R ⊆ S ∧ R ⊆ T then
          phi n R * (w S / norm n S) * (w T / norm n T) else 0 := by
      apply sum_congr rfl
      intro S hS
      exact sum_congr rfl (fun T hT => hkernel S hS T hT)
    _ = ∑ R ∈ F.members, ∑ S ∈ F.members, ∑ T ∈ F.members,
        if R ⊆ S ∧ R ⊆ T then
          phi n R * (w S / norm n S) * (w T / norm n T) else 0 := by
      rw [eq_comm, sum_comm]
      apply sum_congr rfl
      intro S _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro R _
      simp_rw [sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      by_cases hRS : R ⊆ S <;> by_cases hRT : R ⊆ T <;>
        simp [hRS, hRT, mul_assoc]

 theorem optimal_diagonal (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) :
    (∑ R ∈ F.members, phi n R * (F.optimalY n R) ^ 2) = 1 / F.mass n := by
  have hG := (F.mass_pos n hn).ne'
  have hterm : ∀ R ∈ F.members,
      phi n R * (F.optimalY n R) ^ 2 = (1 / phi n R) / F.mass n ^ 2 := by
    intro R hR
    rw [optimalY, if_pos hR]
    have hp := (phi_pos n hn R).ne'
    have hm := mobius_mul_self R
    field_simp
    nlinarith
  rw [sum_congr rfl hterm, ← sum_div, ← mass]
  field_simp

/-- The exact main term (5d). -/
 theorem quadratic_weight (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) :
    (∑ S ∈ F.members, ∑ T ∈ F.members,
      F.weight n S * F.weight n T / norm n (S ∪ T)) = 1 / F.mass n := by
  rw [F.quadratic_diagonal n hn]
  simp_rw [F.transform_weight n hn]
  exact F.optimal_diagonal n hn

 theorem phi_sdiff_mul (n : α → ℝ) (S T : Finset α) (hST : S ⊆ T) :
    phi n (T \ S) * phi n S = phi n T :=
  prod_sdiff hST

/-- Removing a fixed divisor embeds its multiples in the same lower family. -/
 theorem complementary_mass_le (n : α → ℝ) (hn : ∀ p, 2 ≤ n p)
    (S : Finset α) :
    (∑ T ∈ F.members.filter (fun T => S ⊆ T), 1 / phi n (T \ S)) ≤ F.mass n := by
  let H := F.members.filter (fun T => S ⊆ T)
  have hinj : ∀ T ∈ H, ∀ U ∈ H, T \ S = U \ S → T = U := by
    intro T hT U hU he
    have ht : S ⊆ T := (mem_filter.mp hT).2
    have hu : S ⊆ U := (mem_filter.mp hU).2
    have hh := congrArg (fun V : Finset α => V ∪ S) he
    simpa [sdiff_union_of_subset ht, sdiff_union_of_subset hu] using hh
  have hsub : H.image (fun T => T \ S) ⊆ F.members := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hU
    exact F.lower (mem_filter.mp hT).1 sdiff_subset
  calc
    _ = ∑ U ∈ H.image (fun T => T \ S), 1 / phi n U :=
      (sum_image hinj).symm
    _ ≤ F.mass n := sum_le_sum_of_subset_of_nonneg hsub
      (fun U _ _ => (one_div_pos.mpr (phi_pos n hn U)).le)

/-- The explicit positive-sum form of the optimal coefficients. -/
 theorem weight_formula (n : α → ℝ) (hn : ∀ p, 2 ≤ n p) (S : Finset α) :
    F.weight n S =
      norm n S * mobius S / (phi n S * F.mass n) *
        (∑ T ∈ F.members.filter (fun T => S ⊆ T), 1 / phi n (T \ S)) := by
  have hG := (F.mass_pos n hn).ne'
  have hpS := (phi_pos n hn S).ne'
  unfold weight inverse
  rw [← sum_filter, mul_sum, mul_sum]
  apply sum_congr rfl
  intro T hT
  obtain ⟨hT, hST⟩ := mem_filter.mp hT
  rw [optimalY, if_pos hT]
  have hm := mobius_sdiff_mul_mobius S T hST
  have hp := phi_sdiff_mul n S T hST
  have hpT := (phi_pos n hn T).ne'
  have hpD := (phi_pos n hn (T \ S)).ne'
  have he : mobius (T \ S) * (mobius T / (phi n T * F.mass n)) =
      mobius S / (phi n S * F.mass n) * (1 / phi n (T \ S)) := by
    calc
      _ = (mobius (T \ S) * mobius T) / (phi n T * F.mass n) := by ring
      _ = mobius S / (phi n T * F.mass n) := by rw [hm]
      _ = _ := by
        rw [← hp]
        field_simp
        <;> ring
  rw [he]
  ring

/-- The first inequality in (5e), with no arithmetic distribution input. -/
 theorem abs_weight_le_norm_div_phi (n : α → ℝ) (hn : ∀ p, 2 ≤ n p)
    (S : Finset α) : |F.weight n S| ≤ norm n S / phi n S := by
  have hN := norm_pos n hn S
  have hp := phi_pos n hn S
  have hG := F.mass_pos n hn
  have hsum : 0 ≤ ∑ T ∈ F.members.filter (fun T => S ⊆ T),
      1 / phi n (T \ S) :=
    sum_nonneg (fun T _ => (one_div_pos.mpr (phi_pos n hn (T \ S))).le)
  rw [F.weight_formula n hn, abs_mul, abs_div, abs_mul, abs_mobius,
    abs_of_pos hN, abs_of_pos (mul_pos hp hG), abs_of_nonneg hsum, mul_one]
  calc
    _ ≤ norm n S / (phi n S * F.mass n) * F.mass n :=
      mul_le_mul_of_nonneg_left (F.complementary_mass_le n hn S)
        (div_pos hN (mul_pos hp hG)).le
    _ = norm n S / phi n S := by field_simp

 theorem abs_weight_le_norm (n : α → ℝ) (hn : ∀ p, 2 ≤ n p)
    (S : Finset α) : |F.weight n S| ≤ norm n S := by
  apply (F.abs_weight_le_norm_div_phi n hn S).trans
  exact div_le_self (norm_pos n hn S).le (phi_one_le n hn S)


end DivisorFamily
end DistanceCounts.SieveWeights
end
end

-- Source: DistanceCounts/GaussianMass.lean
section
/-! Genuine Gaussian associate classes, finite norm balls, and squarefree mass. -/

noncomputable section

namespace DistanceCounts.GaussianMass

open Finset UniqueFactorizationMonoid
open scoped Classical

/-- The norm descends to the actual quotient by Gaussian units. Zero is retained
in the ambient monoid and explicitly removed from all counting supports. -/
def classNorm : Associates GaussianInt → ℕ :=
  Quotient.lift (fun z : GaussianInt => z.norm.natAbs)
    (fun _ _ h => congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by norm_num) h))

lemma classNorm_mk (z : GaussianInt) : classNorm (Associates.mk z) = z.norm.natAbs := rfl


lemma classNorm_one : classNorm 1 = 1 := by
  change (1 : GaussianInt).norm.natAbs = 1
  simp

lemma classNorm_mul (a b : Associates GaussianInt) :
    classNorm (a * b) = classNorm a * classNorm b := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  obtain ⟨w, rfl⟩ := Associates.mk_surjective b
  change (z * w).norm.natAbs = z.norm.natAbs * w.norm.natAbs
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma classNorm_eq_zero (a : Associates GaussianInt) : classNorm a = 0 ↔ a = 0 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [classNorm_mk, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero, Associates.mk_eq_zero]

lemma classNorm_pos (a : Associates GaussianInt) : 0 < classNorm a ↔ a ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, classNorm_eq_zero]

lemma classNorm_eq_one (a : Associates GaussianInt) : classNorm a = 1 ↔ a = 1 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [classNorm_mk, Zsqrtd.norm_eq_one_iff, Associates.mk_eq_one]

lemma classNorm_prime_two_le {p : Associates GaussianInt} (hp : Prime p) :
    2 ≤ classNorm p := by
  have h0 := (classNorm_pos p).mpr hp.ne_zero
  have h1 : classNorm p ≠ 1 := by
    intro h
    apply hp.not_isUnit
    rw [(classNorm_eq_one p).mp h]
    exact isUnit_one
  omega

lemma classNorm_le_of_dvd {a b : Associates GaussianInt} (hb : b ≠ 0) (hab : a ∣ b) :
    classNorm a ≤ classNorm b := by
  obtain ⟨c, rfl⟩ := hab
  have hc : c ≠ 0 := fun h => hb (by simp [h])
  rw [classNorm_mul]
  exact Nat.le_mul_of_pos_right _ ((classNorm_pos c).mpr hc)

/-- The finite nonzero Gaussian representatives below the norm cutoff. -/
def representatives (D : ℝ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk 0 (Real.sqrt D)).erase 0

/-- Principal nonzero classes, with no representative selected. -/
def classBall (D : ℝ) : Finset (Associates GaussianInt) := by
  classical
  exact (representatives D).image Associates.mk

lemma mem_representatives {D : ℝ} (hD : 0 ≤ D) (z : GaussianInt) :
    z ∈ representatives D ↔ z ≠ 0 ∧ (z.norm.natAbs : ℝ) ≤ D := by
  classical
  rw [representatives, mem_erase, mem_gaussianDisk]
  simp only [dist_zero_right, gaussian_complex_norm]
  rw [Real.sqrt_le_sqrt_iff hD]

lemma mem_classBall {D : ℝ} (hD : 0 ≤ D) (a : Associates GaussianInt) :
    a ∈ classBall D ↔ a ≠ 0 ∧ (classNorm a : ℝ) ≤ D := by
  classical
  constructor
  · intro ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨hz0, hzD⟩ := (mem_representatives hD z).mp hz
    exact ⟨Associates.mk_ne_zero.mpr hz0, hzD⟩
  · obtain ⟨z, rfl⟩ := Associates.mk_surjective a
    rintro ⟨hz0, hzD⟩
    exact mem_image.mpr ⟨z, (mem_representatives hD z).mpr
      ⟨Associates.mk_ne_zero.mp hz0, hzD⟩, rfl⟩

lemma representatives_fiber {D : ℝ} (hD : 0 ≤ D) {z : GaussianInt}
    (hz : z ∈ representatives D) :
    (representatives D).filter (fun w => Associates.mk w = Associates.mk z) =
      normUnitOrbit z := by
  classical
  obtain ⟨hz0, hzD⟩ := (mem_representatives hD z).mp hz
  ext w
  rw [mem_filter, Associates.mk_eq_mk_iff_associated, mem_normUnitOrbit]
  constructor
  · exact fun h => h.2.symm
  · intro h
    have he : w.norm.natAbs = z.norm.natAbs :=
      (congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by norm_num) h)).symm
    refine ⟨(mem_representatives hD w).mpr ⟨?_, by simpa [he] using hzD⟩, h.symm⟩
    intro hw
    have hn : z.norm.natAbs = 0 := by simpa [hw] using he.symm
    exact hz0 (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp hn))

/-- Each nonzero class has exactly four representatives in a norm ball. -/
theorem representatives_card {D : ℝ} (hD : 0 ≤ D) :
    (representatives D).card = 4 * (classBall D).card := by
  classical
  rw [card_eq_sum_card_image Associates.mk (representatives D)]
  have hf : ∀ a ∈ (representatives D).image Associates.mk,
      ((representatives D).filter (fun w => Associates.mk w = a)).card = 4 := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    rw [representatives_fiber hD hz]
    exact normUnitOrbit_card ((mem_representatives hD z).mp hz).1
  rw [sum_congr rfl hf]
  simp [classBall, mul_comm]

/-- The origin contributes one, and is not a nonzero principal ideal. -/
theorem disk_card_eq_four_mul_classBall_add_one {D : ℝ} (hD : 0 ≤ D) :
    (gaussianDisk 0 (Real.sqrt D)).card = 4 * (classBall D).card + 1 := by
  classical
  have hzero : (0 : GaussianInt) ∈ gaussianDisk 0 (Real.sqrt D) := by
    rw [mem_gaussianDisk]
    simpa using Real.sqrt_nonneg D
  have he := card_erase_add_one hzero
  change (representatives D).card + 1 = _ at he
  rw [representatives_card hD] at he
  exact he.symm


/-- Explicit form of the ideal count in (5b). -/
theorem classBall_card_error {D : ℝ} (hD : 0 ≤ D) :
    |((classBall D).card : ℝ) - (Real.pi / 4) * D| ≤
      (Real.pi + 1) * (Real.sqrt D + 1) := by
  have hd := gaussianDisk_card_error (0 : ℂ) (Real.sqrt_nonneg D)
  rw [Real.sq_sqrt hD] at hd
  have hc : ((gaussianDisk 0 (Real.sqrt D)).card : ℝ) =
      4 * ((classBall D).card : ℝ) + 1 := by
    exact_mod_cast disk_card_eq_four_mul_classBall_add_one hD
  rw [hc] at hd
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  apply abs_le.mpr
  constructor <;> nlinarith [Real.sqrt_nonneg D]


/-- The genuine distinct Gaussian prime classes dividing an associate class. -/
def primeSupport (a : Associates GaussianInt) : Finset (Associates GaussianInt) :=
  (normalizedFactors a).toFinset

lemma mem_primeSupport {a p : Associates GaussianInt} (ha : a ≠ 0) :
    p ∈ primeSupport a ↔ Prime p ∧ p ∣ a := by
  rw [primeSupport, Multiset.mem_toFinset, mem_normalizedFactors_iff ha]

lemma prime_of_mem_primeSupport {a p : Associates GaussianInt} (hp : p ∈ primeSupport a) :
    Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)

/-- Squarefree Euler phi; the unit has empty support and phi one. -/
def squarefreePhi (a : Associates GaussianInt) : ℝ :=
  ∏ p ∈ primeSupport a, ((classNorm p : ℝ) - 1)

lemma squarefreePhi_one_le (a : Associates GaussianInt) : 1 ≤ squarefreePhi a := by
  apply one_le_prod
  intro p hp
  have h : (2 : ℝ) ≤ classNorm p := by
    exact_mod_cast classNorm_prime_two_le (prime_of_mem_primeSupport hp)
  linarith

lemma squarefreePhi_pos (a : Associates GaussianInt) : 0 < squarefreePhi a :=
  lt_of_lt_of_le zero_lt_one (squarefreePhi_one_le a)

lemma primeSupport_prod {a : Associates GaussianInt} (ha : Squarefree a) :
    (∏ p ∈ primeSupport a, p) = a := by
  have hn := (squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha
  have he : (primeSupport a).val = normalizedFactors a := Multiset.dedup_eq_self.mpr hn
  simp only [Finset.prod, Multiset.map_id']
  rw [he]
  exact associated_iff_eq.mp (prod_normalizedFactors ha.ne_zero)

lemma classNorm_prod (S : Finset (Associates GaussianInt)) :
    classNorm (∏ p ∈ S, p) = ∏ p ∈ S, classNorm p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [classNorm_one]
  | @insert p S hp ih => rw [prod_insert hp, prod_insert hp, classNorm_mul, ih]


/-- Squarefree support excludes zero even at cutoff zero. -/
def squarefreeBall (D : ℝ) : Finset (Associates GaussianInt) := by
  classical
  exact (classBall D).filter Squarefree

lemma mem_squarefreeBall {D : ℝ} (hD : 0 ≤ D) (a : Associates GaussianInt) :
    a ∈ squarefreeBall D ↔ Squarefree a ∧ (classNorm a : ℝ) ≤ D := by
  classical
  rw [squarefreeBall, mem_filter, mem_classBall hD]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne_zero, h.2⟩, h.1⟩⟩

def squarefreeMass (D : ℝ) : ℝ :=
  ∑ a ∈ squarefreeBall D, 1 / squarefreePhi a

def reciprocalMass (D : ℝ) : ℝ :=
  ∑ a ∈ classBall D, 1 / (classNorm a : ℝ)

lemma classBall_mono {D E : ℝ} (hD : 0 ≤ D) (hDE : D ≤ E) :
    classBall D ⊆ classBall E := by
  intro a ha
  obtain ⟨ha0, haD⟩ := (mem_classBall hD a).mp ha
  exact (mem_classBall (hD.trans hDE) a).mpr ⟨ha0, haD.trans hDE⟩


/-- A finite annulus estimate ready for summation over dyadic annuli. -/
theorem annulus_reciprocal_lower {E D : ℝ} (hE : 0 ≤ E) (hED : E ≤ D) (hD : 0 < D) :
    ((Real.pi / 4) * (D - E) -
      (Real.pi + 1) * (Real.sqrt D + Real.sqrt E + 2)) / D ≤
      ∑ a ∈ classBall D \ classBall E, 1 / (classNorm a : ℝ) := by
  classical
  have hsub := classBall_mono hE hED
  have hc : (((classBall D \ classBall E).card : ℕ) : ℝ) +
      ((classBall E).card : ℝ) = ((classBall D).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hl := (abs_le.mp (classBall_card_error hD.le)).1
  have hu := (abs_le.mp (classBall_card_error hE)).2
  have hcount : (Real.pi / 4) * (D - E) -
      (Real.pi + 1) * (Real.sqrt D + Real.sqrt E + 2) ≤
        ((classBall D \ classBall E).card : ℝ) := by
    nlinarith
  calc
    _ ≤ ((classBall D \ classBall E).card : ℝ) / D :=
      div_le_div_of_nonneg_right hcount hD.le
    _ = ∑ _a ∈ classBall D \ classBall E, 1 / D := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha0, haD⟩ := (mem_classBall hD.le a).mp (mem_sdiff.mp ha).1
      have hn : (0 : ℝ) < classNorm a := by
        exact_mod_cast (classNorm_pos a).mpr ha0
      exact one_div_le_one_div_of_le hn haD


lemma squarefree_prime_prod (S : Finset (Associates GaussianInt))
    (hS : ∀ p ∈ S, Prime p) : Squarefree (∏ p ∈ S, p) := by
  classical
  have hz : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hf : normalizedFactors (∏ p ∈ S, p) = S.val := by
    simpa only [Finset.prod, Multiset.map_id'] using
      (normalizedFactors_prod_of_prime (m := S.val) hS)
  rw [squarefree_iff_nodup_normalizedFactors hz, hf]
  exact S.nodup

lemma primeSupport_prime_prod (S : Finset (Associates GaussianInt))
    (hS : ∀ p ∈ S, Prime p) : primeSupport (∏ p ∈ S, p) = S := by
  have hf : normalizedFactors (∏ p ∈ S, p) = S.val := by
    simpa only [Finset.prod, Multiset.map_id'] using
      (normalizedFactors_prod_of_prime (m := S.val) hS)
  simp [primeSupport, hf]

lemma primeSupport_injective_squarefree {a b : Associates GaussianInt}
    (ha : Squarefree a) (hb : Squarefree b) (h : primeSupport a = primeSupport b) :
    a = b := by
  calc
    a = ∏ p ∈ primeSupport a, p := (primeSupport_prod ha).symm
    _ = ∏ p ∈ primeSupport b, p := by rw [h]
    _ = b := primeSupport_prod hb

lemma primeSupport_subset_norm_le {a : Associates GaussianInt} (ha : Squarefree a)
    {S : Finset (Associates GaussianInt)} (hS : S ⊆ primeSupport a) :
    classNorm (∏ p ∈ S, p) ≤ classNorm a := by
  have hn : classNorm a = ∏ p ∈ primeSupport a, classNorm p := by
    calc
      classNorm a = classNorm (∏ p ∈ primeSupport a, p) :=
        congrArg classNorm (primeSupport_prod ha).symm
      _ = _ := classNorm_prod _
  rw [classNorm_prod, hn]
  apply prod_le_prod_of_subset_of_one_le' hS
  intro p hp _
  exact le_trans (by norm_num) (classNorm_prime_two_le (prime_of_mem_primeSupport hp))


end DistanceCounts.GaussianMass
end
end

-- Source: DistanceCounts/GaussianMoments.lean
section
/-! Finite, point-weighted moments on the actual nonzero Gaussian disk. -/

noncomputable section

namespace DistanceCounts.GaussianMoments

open Finset GaussianDivisibility
open scoped BigOperators Classical

/-- Number of primes in `T` dividing the norm of the actual vector `z`. -/
def splitOmega (T : Finset ℕ) (z : GaussianInt) : ℕ :=
  (T.filter (fun p => p ∣ z.norm.natAbs)).card

/-- The sum of local densities, not an assumed population mean. -/
def center (T : Finset ℕ) : ℝ := ∑ p ∈ T, splitDensity p

lemma splitDensity_nonneg_le_one {p : ℕ} (hp : p.Prime) :
    0 ≤ splitDensity p ∧ splitDensity p ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hi0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hi1 : 1 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp1
  have he : splitDensity p = 1 - (1 - 1 / (p : ℝ)) ^ 2 := by
    unfold splitDensity
    field_simp [ne_of_gt hp0]
    <;> ring
  rw [he]
  constructor <;> nlinarith [sq_nonneg (1 - 1 / (p : ℝ)),
    mul_nonneg hi0 (sub_nonneg.mpr hi1)]


lemma representatives_sq {R : ℝ} (hR : 0 ≤ R) :
    GaussianMass.representatives (R ^ 2) = (gaussianDisk 0 R).erase 0 := by
  simp only [GaussianMass.representatives, Real.sqrt_sq hR]

/-- The population term in centering retains its own boundary error. -/
theorem population_card_error {R : ℝ} (hR : 0 ≤ R) :
    |((GaussianMass.representatives (R ^ 2)).card : ℝ) - Real.pi * R ^ 2| ≤
      (4 * Real.pi + 1) * (R + 1) := by
  rw [representatives_sq hR]
  apply erase_zero_card_error _ _ _ _ _ hR (gaussianDisk_card_error 0 hR)
  simpa only [mem_gaussianDisk, GaussianInt.toComplex_zero, dist_self] using hR

private def indicator (p : ℕ) (z : GaussianInt) : ℝ :=
  if p ∣ z.norm.natAbs then 1 else 0

private lemma splitOmega_cast (T : Finset ℕ) (z : GaussianInt) :
    (splitOmega T z : ℝ) = ∑ p ∈ T, indicator p z := by
  simp [splitOmega, indicator]

private lemma indicator_sum (p : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2), indicator p z) =
      (((primeDisk p R).erase 0).card : ℝ) := by
  rw [representatives_sq hR]
  simp only [indicator, Finset.sum_boole]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase, primeDisk]
  tauto

private lemma indicator_mul_sum (p q : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2), indicator p z * indicator q z) =
      (((primeDisk p R ∩ primeDisk q R).erase 0).card : ℝ) := by
  have hi (z : GaussianInt) : indicator p z * indicator q z =
      if p ∣ z.norm.natAbs ∧ q ∣ z.norm.natAbs then 1 else 0 := by
    unfold indicator
    split_ifs <;> simp_all
  simp_rw [hi]
  rw [representatives_sq hR]
  simp only [Finset.sum_boole]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, primeDisk]
  tauto


private lemma centered_pair_identity (p q : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2),
      (indicator p z - splitDensity p) * (indicator q z - splitDensity q)) =
      (((primeDisk p R ∩ primeDisk q R).erase 0).card : ℝ) -
        splitDensity q * (((primeDisk p R).erase 0).card : ℝ) -
        splitDensity p * (((primeDisk q R).erase 0).card : ℝ) +
        splitDensity p * splitDensity q *
          ((GaussianMass.representatives (R ^ 2)).card : ℝ) := by
  have hi (z : GaussianInt) :
      (indicator p z - splitDensity p) * (indicator q z - splitDensity q) =
        indicator p z * indicator q z - splitDensity q * indicator p z -
          splitDensity p * indicator q z + splitDensity p * splitDensity q := by ring
  simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, indicator_mul_sum p q hR,
    indicator_sum p hR, indicator_sum q hR]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Ordered-pair covariance bound. The diagonal is treated by the first moment;
only distinct primes use the two-prime lattice estimate. -/
private lemma centered_pair_upper (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2),
      (indicator p z - splitDensity p) * (indicator q z - splitDensity q)) ≤
      (if p = q then Real.pi * R ^ 2 * splitDensity p else 0) +
        (64 * Real.pi + 4) * (R + 1) := by
  let A := Real.pi * R ^ 2
  let E₀ := (4 * Real.pi + 1) * (R + 1)
  let E₁ := (12 * Real.pi + 1) * (R + 1)
  let E₂ := (36 * Real.pi + 1) * (R + 1)
  let cp : ℝ := ((primeDisk p R).erase 0).card
  let cq : ℝ := ((primeDisk q R).erase 0).card
  let J : ℝ := ((primeDisk p R ∩ primeDisk q R).erase 0).card
  let N : ℝ := (GaussianMass.representatives (R ^ 2)).card
  obtain ⟨hdp0, hdp1⟩ := splitDensity_nonneg_le_one hp
  obtain ⟨hdq0, hdq1⟩ := splitDensity_nonneg_le_one hq
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hE₁₂ : E₁ ≤ E₂ := by
    dsimp [E₁, E₂]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_nonneg hR]
  have hcp : A * splitDensity p - E₁ ≤ cp := by
    have h := (abs_le.mp (primeDisk_erase_zero_card_error p hp hp4 hR)).1
    change -E₁ ≤ cp - A * splitDensity p at h
    linarith
  have hcq : A * splitDensity q - E₁ ≤ cq := by
    have h := (abs_le.mp (primeDisk_erase_zero_card_error q hq hq4 hR)).1
    change -E₁ ≤ cq - A * splitDensity q at h
    linarith
  have hN : N ≤ A + E₀ := by
    have h := (abs_le.mp (population_card_error hR)).2
    change N - A ≤ E₀ at h
    linarith
  have hJ : J ≤ A * splitDensity p * splitDensity q +
      (if p = q then A * splitDensity p else 0) + E₂ := by
    by_cases hpq : p = q
    · subst q
      have h := (abs_le.mp (primeDisk_erase_zero_card_error p hp hp4 hR)).2
      have hJcp : J = cp := by simp [J, cp]
      rw [hJcp, if_pos rfl]
      change cp - A * splitDensity p ≤ E₁ at h
      nlinarith [mul_nonneg hA (sq_nonneg (splitDensity p))]
    · have h := (abs_le.mp
        (primeDisk_inter_erase_zero_card_error p q hp hq hp4 hq4 hpq hR)).2
      change J - A * splitDensity p * splitDensity q ≤ E₂ at h
      rw [if_neg hpq]
      linarith
  have hprod0 := mul_nonneg hdp0 hdq0
  have hprod1 : splitDensity p * splitDensity q ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hdp1 hdq1 hdq0 (by norm_num)
      _ = _ := by ring
  have hcp' := mul_le_mul_of_nonneg_left hcp hdq0
  have hcq' := mul_le_mul_of_nonneg_left hcq hdp0
  have hN' := mul_le_mul_of_nonneg_left hN hprod0
  have hep := mul_le_mul_of_nonneg_left hdp1 hE₁
  have heq := mul_le_mul_of_nonneg_left hdq1 hE₁
  have heN := mul_le_mul_of_nonneg_left hprod1 hE₀
  rw [centered_pair_identity p q hR]
  change J - splitDensity q * cp - splitDensity p * cq +
    splitDensity p * splitDensity q * N ≤ _
  calc
    _ ≤ (if p = q then A * splitDensity p else 0) + E₂ +
        E₁ * splitDensity q + E₁ * splitDensity p +
        E₀ * (splitDensity p * splitDensity q) := by
      nlinarith [hJ, hcp', hcq', hN']
    _ ≤ (if p = q then A * splitDensity p else 0) + E₂ + E₁ + E₁ + E₀ := by
      linarith
    _ = _ := by dsimp [A, E₀, E₁, E₂]; ring

/-- The genuine finite centered second moment, normalized by disk area.
No assertion that the density center equals the empirical mean is used. -/
theorem centered_second_moment_upper (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 1) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2),
      ((splitOmega T z : ℝ) - center T) ^ 2) ≤
      Real.pi * R ^ 2 * center T +
        (64 * Real.pi + 4) * (R + 1) * (T.card : ℝ) ^ 2 := by
  have hexpand (z : GaussianInt) : ((splitOmega T z : ℝ) - center T) ^ 2 =
      ∑ p ∈ T, ∑ q ∈ T,
        (indicator p z - splitDensity p) * (indicator q z - splitDensity q) := by
    rw [splitOmega_cast, center, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  calc
    _ = ∑ z ∈ GaussianMass.representatives (R ^ 2), ∑ p ∈ T, ∑ q ∈ T,
        (indicator p z - splitDensity p) * (indicator q z - splitDensity q) :=
      Finset.sum_congr rfl (fun z _ => hexpand z)
    _ = ∑ p ∈ T, ∑ q ∈ T, ∑ z ∈ GaussianMass.representatives (R ^ 2),
        (indicator p z - splitDensity p) * (indicator q z - splitDensity q) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ ≤ ∑ p ∈ T, ∑ q ∈ T,
        ((if p = q then Real.pi * R ^ 2 * splitDensity p else 0) +
          (64 * Real.pi + 4) * (R + 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      exact centered_pair_upper p q (hT p hp).1 (hT q hq).1
        (hT p hp).2 (hT q hq).2 hR
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      have hdiag : (∑ p ∈ T, ∑ q ∈ T,
          if p = q then Real.pi * R ^ 2 * splitDensity p else 0) =
          Real.pi * R ^ 2 * center T := by
        simp [center, ← Finset.mul_sum]
      rw [hdiag]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Deterministic Chebyshev inequality on the actual nonzero vector population. -/
theorem exceptional_card_mul_sq_le (T : Finset ℕ) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    (((GaussianMass.representatives (R ^ 2)).filter
      (fun z => a ≤ |(splitOmega T z : ℝ) - center T|)).card : ℝ) * a ^ 2 ≤
      ∑ z ∈ GaussianMass.representatives (R ^ 2),
        ((splitOmega T z : ℝ) - center T) ^ 2 := by
  let S := GaussianMass.representatives (R ^ 2)
  let E := S.filter (fun z => a ≤ |(splitOmega T z : ℝ) - center T|)
  change (E.card : ℝ) * a ^ 2 ≤ _
  calc
    _ = ∑ _z ∈ E, a ^ 2 := by simp
    _ ≤ ∑ z ∈ E, ((splitOmega T z : ℝ) - center T) ^ 2 := by
      apply Finset.sum_le_sum
      intro z hz
      have h := (Finset.mem_filter.mp hz).2
      have hs := sq_abs ((splitOmega T z : ℝ) - center T)
      have hm := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ |(splitOmega T z : ℝ) - center T| + a by positivity)
      nlinarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun z _ _ => sq_nonneg _)

/-- Exceptional-vector cardinal bound with an explicit universal boundary constant. -/
theorem exceptional_card_upper (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 1) {R : ℝ} (hR : 0 ≤ R)
    {a : ℝ} (ha : 0 < a) :
    (((GaussianMass.representatives (R ^ 2)).filter
      (fun z => a ≤ |(splitOmega T z : ℝ) - center T|)).card : ℝ) ≤
      (Real.pi * R ^ 2 * center T +
        (64 * Real.pi + 4) * (R + 1) * (T.card : ℝ) ^ 2) / a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  exact (exceptional_card_mul_sq_le T R ha).trans (centered_second_moment_upper T hT hR)

end DistanceCounts.GaussianMoments
end
end

-- Source: DistanceCounts/GaussianExcess.lean
section
/-! A uniform repeated-factor first moment on the actual nonzero Gaussian disk. -/

noncomputable section

namespace DistanceCounts.GaussianExcess

open Finset GaussianDivisibility

/-- Repeated rational-prime factors of the actual Gaussian norm. -/
def excess (T : Finset ℕ) (z : GaussianInt) : ℕ :=
  ∑ p ∈ T, (z.norm.natAbs.factorization p - 1)

/-- Allocate every factor of a split prime power to one of its two Gaussian factors. -/
theorem split_pow_dvd_norm {p : ℕ} (hp : p.Prime) {a : GaussianInt}
    (ha : a.norm.natAbs = p) (k : ℕ) (z : GaussianInt)
    (h : p ^ k ∣ z.norm.natAbs) :
    ∃ j ≤ k, a ^ j * star a ^ (k - j) ∣ z := by
  induction k generalizing z with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    have hpz : p ∣ z.norm.natAbs := dvd_trans (dvd_pow_self p (by omega)) h
    rcases (split_dvd_norm_iff hp ha z).mp hpz with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hu : p ^ k ∣ u.norm.natAbs := by
        have hh : p * p ^ k ∣ p * u.norm.natAbs := by
          simpa [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ha, mul_comm] using h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hh
      obtain ⟨j, hj, v, hv⟩ := ih u hu
      refine ⟨j + 1, by omega, v, ?_⟩
      rw [hv, show k + 1 - (j + 1) = k - j by omega, pow_succ]
      ring
    · have hu : p ^ k ∣ u.norm.natAbs := by
        have hh : p * p ^ k ∣ p * u.norm.natAbs := by
          simpa [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ha, mul_comm] using h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hh
      obtain ⟨j, hj, v, hv⟩ := ih u hu
      refine ⟨j, by omega, v, ?_⟩
      rw [hv, show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring

lemma allocated_norm {p : ℕ} {a : GaussianInt} (ha : a.norm.natAbs = p)
    {j k : ℕ} (hj : j ≤ k) :
    (a ^ j * star a ^ (k - j)).norm.natAbs = p ^ k := by
  have hpow (b : GaussianInt) (m : ℕ) :
      (b ^ m).norm.natAbs = b.norm.natAbs ^ m := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih]
  simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hpow,
    Zsqrtd.norm_conj, ha]
  rw [← pow_add, Nat.add_sub_of_le hj]

/-- The norm-prime-power event is covered by `k + 1` genuine divisor lattices. -/
theorem pow_event_subset_biUnion {p : ℕ} (hp : p.Prime) {a : GaussianInt}
    (ha : a.norm.natAbs = p) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (GaussianMass.representatives (R ^ 2)).filter (fun z => p ^ k ∣ z.norm.natAbs) ⊆
      (range (k + 1)).biUnion
        (fun j => (divisorDisk (a ^ j * star a ^ (k - j)) R).erase 0) := by
  classical
  intro z hz
  obtain ⟨hz, hdiv⟩ := mem_filter.mp hz
  have hz' : z ∈ (gaussianDisk 0 R).erase 0 := by
    simpa [GaussianMass.representatives, Real.sqrt_sq hR] using hz
  obtain ⟨hz0, hzR⟩ := mem_erase.mp hz'
  obtain ⟨j, hj, hd⟩ := split_pow_dvd_norm hp ha k z hdiv
  exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_erase.mpr
    ⟨hz0, mem_filter.mpr ⟨hzR, hd⟩⟩⟩

/-- Uniform higher-divisibility bound, including prime powers larger than the disk. -/
theorem pow_event_card_upper (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (((GaussianMass.representatives (R ^ 2)).filter
      (fun z => p ^ k ∣ z.norm.natAbs)).card : ℝ) ≤
      9 * Real.pi * R ^ 2 * (k + 1) / (p : ℝ) ^ k := by
  classical
  obtain ⟨a, ha⟩ := exists_split_factor p hp hp4
  have hcard := (card_le_card (pow_event_subset_biUnion hp ha k hR)).trans
    card_biUnion_le
  have hc : (((GaussianMass.representatives (R ^ 2)).filter
      (fun z => p ^ k ∣ z.norm.natAbs)).card : ℝ) ≤
      ∑ j ∈ range (k + 1), (((divisorDisk
        (a ^ j * star a ^ (k - j)) R).erase 0).card : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ ∑ j ∈ range (k + 1), (((divisorDisk
        (a ^ j * star a ^ (k - j)) R).erase 0).card : ℝ) := hc
    _ ≤ ∑ _j ∈ range (k + 1), 9 * Real.pi * R ^ 2 / (p : ℝ) ^ k := by
      apply sum_le_sum
      intro j hj
      have hn := allocated_norm ha (Nat.le_of_lt_succ (mem_range.mp hj))
      have hd : a ^ j * star a ^ (k - j) ≠ 0 := by
        intro he
        have hh : p ^ k = 0 := by simpa [he] using hn.symm
        exact (pow_ne_zero k hp.ne_zero) hh
      have he := divisorDisk_erase_zero_card_upper _ hd hR
      simpa only [normMass, hn, Nat.cast_pow] using he
    _ = _ := by simp; ring

lemma split_prime_five_le {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) : 5 ≤ p := by
  have := hp.two_le
  omega

/-- An elementary finite geometric-tail bound; no infinite sum interchange is needed. -/
lemma power_tail_sum_le (p N : ℕ) (hp : 5 ≤ p) :
    (∑ k ∈ range N, ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2)) ≤ 6 / (p : ℝ) ^ 2 := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hstep (k : ℕ) :
      ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2) ≤
        2 * ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2) -
          2 * ((k : ℝ) + 4) / (p : ℝ) ^ (k + 3) := by
    have hratio : 2 * ((k : ℝ) + 4) ≤ ((k : ℝ) + 3) * (p : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k,
        mul_nonneg (sub_nonneg.mpr hpR) (show 0 ≤ (k : ℝ) + 3 by positivity)]
    have hdec : 2 * ((k : ℝ) + 4) / (p : ℝ) ^ (k + 3) ≤
        ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ,
        mul_comm ((p : ℝ) ^ (k + 2)) (p : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hp0).mpr hratio) (by positivity)
    calc
      _ ≤ ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2) +
          (((k : ℝ) + 3) / (p : ℝ) ^ (k + 2) -
            2 * ((k : ℝ) + 4) / (p : ℝ) ^ (k + 3)) :=
        le_add_of_nonneg_right (sub_nonneg.mpr hdec)
      _ = _ := by ring
  have hsum (n : ℕ) :
      (∑ k ∈ range n, ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2)) ≤
        6 / (p : ℝ) ^ 2 - 2 * ((n : ℝ) + 3) / (p : ℝ) ^ (n + 2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have hs := hstep n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      rw [show (n : ℝ) + 1 + 3 = (n : ℝ) + 4 by ring,
        show n + 1 + 2 = n + 3 by omega]
      linarith only [ih, hs]
  exact (hsum N).trans (sub_le_self _ (by positivity))

/-- Layer-cake identity for one valuation, with a genuinely finite cutoff. -/
lemma valuation_excess_eq_sum {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (N : ℕ) (hN : n.factorization p - 1 ≤ N) :
    ((n.factorization p - 1 : ℕ) : ℝ) =
      ∑ k ∈ range N, if p ^ (k + 2) ∣ n then (1 : ℝ) else 0 := by
  classical
  rw [sum_boole]
  have he : (range N).filter (fun k => p ^ (k + 2) ∣ n) =
      range (n.factorization p - 1) := by
    ext k
    simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [he, card_range]

/-- First moment of one repeated split-prime valuation on actual Gaussian vectors. -/
theorem prime_excess_sum_le (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2),
      ((z.norm.natAbs.factorization p - 1 : ℕ) : ℝ)) ≤
      54 * Real.pi * R ^ 2 / (p : ℝ) ^ 2 := by
  classical
  let S := GaussianMass.representatives (R ^ 2)
  let N := S.sup (fun z => z.norm.natAbs.factorization p - 1)
  have hlayer (z : GaussianInt) (hz : z ∈ S) :
      ((z.norm.natAbs.factorization p - 1 : ℕ) : ℝ) =
        ∑ k ∈ range N, if p ^ (k + 2) ∣ z.norm.natAbs then (1 : ℝ) else 0 := by
    have hz0 := ((GaussianMass.mem_representatives (sq_nonneg R) z).mp hz).1
    have hn : z.norm.natAbs ≠ 0 := by
      intro hn
      exact hz0 (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp hn))
    exact valuation_excess_eq_sum hp hn N
      (le_sup (f := fun z : GaussianInt => z.norm.natAbs.factorization p - 1) hz)
  calc
    _ = ∑ k ∈ range N, ((S.filter (fun z => p ^ (k + 2) ∣ z.norm.natAbs)).card : ℝ) := by
      change (∑ z ∈ S, _) = _
      rw [sum_congr rfl hlayer, sum_comm]
      simp only [sum_boole]
    _ ≤ ∑ k ∈ range N, 9 * Real.pi * R ^ 2 *
        (((k : ℝ) + 3) / (p : ℝ) ^ (k + 2)) := by
      apply sum_le_sum
      intro k hk
      have he := pow_event_card_upper p hp hp4 (k + 2) hR
      have hkcast : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by
        push_cast
        ring
      simpa only [hkcast, mul_div_assoc] using he
    _ = 9 * Real.pi * R ^ 2 *
        (∑ k ∈ range N, ((k : ℝ) + 3) / (p : ℝ) ^ (k + 2)) := by
      rw [mul_sum]
    _ ≤ 9 * Real.pi * R ^ 2 * (6 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (power_tail_sum_le p N (split_prime_five_le hp hp4))
        (by positivity)
    _ = _ := by ring

/-- A deliberately loose, universal reciprocal-square bound for arbitrary finite split sets. -/
lemma reciprocal_square_sum_le (T : Finset ℕ)
    (hT : ∀ p ∈ T, 5 ≤ p) : (∑ p ∈ T, 1 / (p : ℝ) ^ 2) ≤ 2 := by
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hb (n : ℕ) : 0 ≤ b n - b (n + 1) := by
    dsimp [b]
    push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have ht (p : ℕ) (hp : 5 ≤ p) : 1 / (p : ℝ) ^ 2 ≤ 2 * (b p - b (p + 1)) := by
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp [b]
    push_cast
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < p + 1 := by linarith
    have hp2 : (0 : ℝ) < p + 2 := by linarith
    field_simp
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  have htel (n : ℕ) : (∑ k ∈ range n, (b k - b (k + 1))) = 1 - b n := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hsub : T ⊆ range (T.sup id + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hp))
  calc
    _ ≤ ∑ p ∈ T, 2 * (b p - b (p + 1)) := sum_le_sum (fun p hp => ht p (hT p hp))
    _ = 2 * ∑ p ∈ T, (b p - b (p + 1)) := by rw [mul_sum]
    _ ≤ 2 * ∑ p ∈ range (T.sup id + 1), (b p - b (p + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hb p)
    _ = 2 * (1 - b (T.sup id + 1)) := by rw [htel]
    _ ≤ 2 := by
      have : 0 ≤ b (T.sup id + 1) := by
        dsimp [b]
        positivity
      linarith

/-- Uniform repeated split-factor first moment; the constant is independent of the finite
prime set and the radius. All events above count actual nonzero Gaussian integers. -/
theorem excess_sum_le (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 1) {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ GaussianMass.representatives (R ^ 2), (excess T z : ℝ)) ≤
      (108 * Real.pi) * R ^ 2 := by
  classical
  calc
    _ = ∑ z ∈ GaussianMass.representatives (R ^ 2), ∑ p ∈ T,
        ((z.norm.natAbs.factorization p - 1 : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro z _
      change ((∑ p ∈ T, (z.norm.natAbs.factorization p - 1) : ℕ) : ℝ) = _
      exact Nat.cast_sum (R := ℝ) T (fun p => z.norm.natAbs.factorization p - 1)
    _ = ∑ p ∈ T, ∑ z ∈ GaussianMass.representatives (R ^ 2),
        ((z.norm.natAbs.factorization p - 1 : ℕ) : ℝ) := sum_comm
    _ ≤ ∑ p ∈ T, 54 * Real.pi * R ^ 2 / (p : ℝ) ^ 2 :=
      sum_le_sum (fun p hp => prime_excess_sum_le p (hT p hp).1 (hT p hp).2 hR)
    _ = (54 * Real.pi * R ^ 2) * ∑ p ∈ T, 1 / (p : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ (54 * Real.pi * R ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left (reciprocal_square_sum_le T
        (fun p hp => split_prime_five_le (hT p hp).1 (hT p hp).2)) (by positivity)
    _ = _ := by ring

end DistanceCounts.GaussianExcess
end
end

noncomputable section
open Finset Filter
open scoped Topology
namespace DistanceCounts.PrimeProgressions
def splitPrimeReciprocal (N : ℕ) : ℝ :=
  ∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), 1 / (p : ℝ)


end DistanceCounts.PrimeProgressions
namespace DistanceCounts.MertensTransfer
def kernel (x : ℝ) : ℝ := 1 / (x * Real.log x)

lemma kernel_pos {x : ℝ} (hx : 2 ≤ x) : 0 < kernel x := by
  exact one_div_pos.mpr (mul_pos (by linarith) (Real.log_pos (by linarith)))

lemma kernel_antitone : AntitoneOn kernel (Set.Ici 2) := by
  intro x hx y hy hxy
  change 2 ≤ x at hx
  change 2 ≤ y at hy
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith [hx]) (Real.log_pos (by linarith [hx]))
  · exact mul_le_mul hxy (Real.log_le_log (by linarith [hx]) hxy)
      (Real.log_pos (by linarith [hx])).le (by linarith [hy])

lemma integral_kernel {y : ℝ} (hy : 2 ≤ y) :
    (∫ x in (2 : ℝ)..y, kernel x) = Real.log (Real.log y) - Real.log (Real.log 2) := by
  have hanti : AntitoneOn kernel (Set.uIcc 2 y) := by
    rw [Set.uIcc_of_le hy]
    exact kernel_antitone.mono Set.Icc_subset_Ici_self
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hanti.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le hy] at hx
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hx1 : x ≠ 1 := by linarith [hx.1]
  have hxm : x ≠ -1 := by linarith [hx.1]
  simpa [kernel, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm] using
    Real.hasDerivAt_log_log hx0 hx1 hxm

/-- Integral comparison with an error bounded independently of the endpoint. -/
lemma kernel_sum_bounds {N : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.log N) - Real.log (Real.log 2) ≤ ∑ k ∈ Ico 2 N, kernel k ∧
    (∑ k ∈ Ico 2 N, kernel k) ≤
      Real.log (Real.log N) - Real.log (Real.log 2) + kernel 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : AntitoneOn kernel (Set.Icc (2 : ℝ) N) :=
    kernel_antitone.mono Set.Icc_subset_Ici_self
  have hlo := ha.integral_le_sum_Ico hN
  have hhi := ha.sum_le_integral_Ico hN
  norm_num only [Nat.cast_ofNat] at hlo hhi
  rw [integral_kernel hNr] at hlo hhi
  have hshift : (∑ k ∈ Ico 2 N, kernel (k + 1 : ℕ)) =
      (∑ k ∈ Ico 2 N, kernel k) + kernel N - kernel 2 := by
    rw [Finset.sum_Ico_add' (fun k : ℕ => kernel k) 2 N 1]
    have ht := sum_Ico_succ_top hN (fun k : ℕ => kernel k)
    have hb := sum_eq_sum_Ico_succ_bot (show 2 < N + 1 by omega)
      (fun k : ℕ => kernel k)
    norm_num only [Nat.cast_ofNat] at hb
    linarith
  rw [hshift] at hhi
  exact ⟨hlo, by linarith [kernel_pos hNr]⟩

lemma tendsto_loglog :
    Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end DistanceCounts.MertensTransfer
end

/-! The two prime estimates needed for the Gaussian construction, from
the elementary convolution proof of Mertens' first theorem and the real
nonprincipal character modulo four. -/
noncomputable section
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction
namespace DistanceCounts.ElementaryProgressions

def chi (n : ℕ) : ℝ := (ZMod.χ₄ n : ℤ)

private def chiPartial (n : ℕ) : ℝ := if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0

private theorem chiPartial_bounds (n : ℕ) : 0 ≤ chiPartial n ∧ chiPartial n ≤ 1 := by
  unfold chiPartial
  split <;> norm_num

private theorem chi_step (n : ℕ) : chi n = chiPartial (n+1) - chiPartial n := by
  simp only [chi, chiPartial, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> first | norm_num | omega
  all_goals omega

private theorem chi_abs (n : ℕ) : |chi n| ≤ 1 := by
  rw [chi_step,abs_le]
  constructor <;> linarith [(chiPartial_bounds n).1,(chiPartial_bounds n).2,
    (chiPartial_bounds (n+1)).1,(chiPartial_bounds (n+1)).2]

private theorem chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  simp only [chi, Nat.cast_mul, map_mul, Int.cast_mul]

/-- A decreasing nonnegative weight costs at most its first term on any interval. -/
private theorem interval_cancel (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → 0 ≤ f k)
    (hm : ∀ k, a ≤ k → f (k+1) ≤ f k) :
    |∑ k ∈ Ico a b, chi k * f k| ≤ f a := by
  have bounds (n : ℕ) (hn : a ≤ n) :
      f n * chiPartial n - f a * chiPartial a ≤ ∑ k ∈ Ico a n, chi k * f k ∧
      (∑ k ∈ Ico a n, chi k * f k) ≤ f n * chiPartial n - f a * chiPartial a + f a - f n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn,chi_step]
      have hp := chiPartial_bounds (n+1)
      have hd := sub_nonneg.mpr (hm n hn)
      constructor <;> nlinarith only [ih.1,ih.2,mul_nonneg hd hp.1,
        mul_nonneg hd (sub_nonneg.mpr hp.2)]
  have hb := bounds b hab
  have hfa := hf a le_rfl
  have hfb := hf b hab
  have hpa := chiPartial_bounds a
  have hpb := chiPartial_bounds b
  apply abs_le.mpr
  constructor <;> nlinarith only [hb.1,hb.2,mul_nonneg hfa hpa.1,
    mul_nonneg hfa (sub_nonneg.mpr hpa.2),mul_nonneg hfb hpb.1,
    mul_nonneg hfb (sub_nonneg.mpr hpb.2)]

def H (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, chi k / k

private theorem H_tail {m n : ℕ} (hmn : m ≤ n) : |H n - H m| ≤ 1 / ((m:ℝ)+1) := by
  have hI (j : ℕ) : Ioc 0 j = Ico 1 (j+1) := by ext k; simp; omega
  have hi : H n - H m = ∑ k ∈ Ico (m+1) (n+1), chi k * (1 / (k : ℝ)) := by
    unfold H
    simp only [hI, ← sum_Ico_consecutive (fun k : ℕ => chi k / k) (show 1 ≤ m+1 by omega) (show m+1 ≤ n+1 by omega), mul_one_div, add_sub_cancel_left]
  rw [hi]
  have h := interval_cancel (fun k : ℕ => 1/(k:ℝ)) (m+1) (n+1) (by omega)
    (by intros; positivity) (by
      intro k hk
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega))
        (by exact_mod_cast (Nat.le_succ k)))
  simpa using h

private theorem H_lower {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ H n := by
  have h := (abs_le.mp (H_tail hn)).1
  have h1 : H 1 = 1 := by norm_num [H,chi,ZMod.χ₄_nat_eq_if_mod_four]
  rw [h1] at h
  norm_num at h
  linarith

private theorem log_weight_antitone (k : ℕ) (hk : 4 ≤ k) :
    Real.log (k+1 : ℕ) / (k+1 : ℕ) ≤ Real.log k / k := by
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1 ≤ (k : ℝ)
    linarith [Real.exp_one_lt_d9, (show (4:ℝ) ≤ k by exact_mod_cast hk)]
  · change Real.exp 1 ≤ ((k+1 : ℕ) : ℝ)
    linarith [Real.exp_one_lt_d9, (show (4:ℝ) ≤ (k+1 : ℕ) by exact_mod_cast (show 4 ≤ k+1 by omega))]
  · exact_mod_cast Nat.le_succ k

private theorem log_chi_bounded : ∃ C : ℝ, ∀ n,
    |∑ k ∈ Ioc 0 n, chi k * (Real.log k / k)| ≤ C := by
  let f (k : ℕ) := chi k * (Real.log k / k)
  let C := ∑ k ∈ range 4, |f k|
  refine ⟨C + |Real.log 4|, ?_⟩
  intro n
  have hI : Ioc 0 n = Ico 1 (n+1) := by ext k; simp; omega
  rw [hI]
  change |∑ k ∈ Ico 1 (n+1), f k| ≤ _
  have hsmall (S : Finset ℕ) (hS : S ⊆ range 4) :
      |∑ k ∈ S, f k| ≤ C := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity))
  by_cases hn : n+1 ≤ 4
  · exact (hsmall _ (fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hn))).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · rw [← sum_Ico_consecutive f (by decide : 1 ≤ 4) (show 4 ≤ n+1 by omega)]
    have htail := interval_cancel (fun k : ℕ => Real.log k / k) 4 (n+1) (by omega)
      (by intro k hk; exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (by positivity))
      (fun k hk => log_weight_antitone k hk)
    exact (abs_add_le _ _).trans (add_le_add (hsmall _ (fun k hk => mem_range.mpr (mem_Ico.mp hk).2))
      (htail.trans (by norm_num; linarith [le_abs_self (Real.log 4), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])))

private theorem log_convolution (N : ℕ) :
    (∑ n ∈ Ioc 0 N, chi n * (Real.log n / n)) =
       ∑ d ∈ Ioc 0 N, (chi d * Λ d / d) * H (N/d) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => chi d * Λ d / d, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun d => chi d / d, by simp⟩
  have eval (n : ℕ) : (f*g) n = chi n * (Real.log n / n) := by
    rw [ArithmeticFunction.mul_apply]
    calc
      _ = ∑ v ∈ n.divisorsAntidiagonal, chi n / n * Λ v.1 := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨a,b⟩ := v
        have hm : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hv).1
        subst n
        change chi a * Λ a / a * (chi b / b) = _
        rw [chi_mul,Nat.cast_mul]
        ring
      _ = _ := by
        rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => Λ d), vonMangoldt_sum]
        ring
  calc
    _ = ∑ n ∈ Ioc 0 N, (f*g) n := sum_congr rfl (fun n _ => (eval n).symm)
    _ = _ := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g N

private theorem psi_sum (N : ℕ) : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have e : (∑ d ∈ Ioc 0 N, Λ d) = Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp
  rw [e]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

private theorem signed_weight_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ Ioc 0 N, chi d * Λ d / d| ≤ C := by
  obtain ⟨c,hc⟩ := log_chi_bounded
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 1)
  let D := Real.log 4 + 4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨2*(c+D),by positivity,?_⟩
  intro N hN
  let V (d : ℕ) := chi d * Λ d / d
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have herr (d : ℕ) (hd : d ∈ Ioc 0 N) :
      |V d * (H N - H (N/d))| ≤ Λ d / N := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdiv := H_tail (Nat.div_le_self N d)
    have hdN : (N:ℝ) ≤ (d:ℝ) * ((N/d:ℕ) + (1:ℝ)) := by
      exact_mod_cast (show N ≤ d * (N/d+1) by
        have hn := Nat.div_add_mod N d
        have hr := Nat.mod_lt N (mem_Ioc.mp hd).1
        rw [Nat.mul_add, Nat.mul_one]
        omega)
    have hsmall : 1 / ((N/d:ℕ) + (1:ℝ)) ≤ (d:ℝ) / N := by
      apply (div_le_div_iff₀ (by positivity) hNr).mpr
      linarith only [hdN]
    have h1 : |V d| ≤ Λ d / d := by
      rw [show V d = chi d * (Λ d / d) by dsimp [V]; ring, abs_mul,
        abs_of_nonneg (div_nonneg vonMangoldt_nonneg hd0.le)]
      simpa using mul_le_mul_of_nonneg_right (chi_abs d) (div_nonneg vonMangoldt_nonneg hd0.le)
    rw [abs_mul]
    calc
      _ ≤ (Λ d / d) * ((d:ℝ)/N) :=
        mul_le_mul h1 (hdiv.trans hsmall) (abs_nonneg _) (div_nonneg vonMangoldt_nonneg hd0.le)
      _ = _ := by field_simp
  have eh : |(∑ d ∈ Ioc 0 N, V d) * H N - (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n))| ≤ D := by
    rw [log_convolution, sum_mul, ← sum_sub_distrib]
    change |∑ d ∈ Ioc 0 N, (V d * H N - V d * H (N/d))| ≤ D
    simp_rw [← mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum herr).trans
    rw [← sum_div, div_le_iff₀ hNr]
    exact psi_sum N
  have eb := abs_add_le ((∑ d ∈ Ioc 0 N, V d) * H N - (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n)))
    (∑ n ∈ Ioc 0 N, chi n * (Real.log n/n))
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith [H_lower hN] : 0 ≤ H N)] at eb
  change |∑ d ∈ Ioc 0 N, V d| ≤ _
  nlinarith only [eb,eh,hc N,mul_nonneg (abs_nonneg (∑ d ∈ Ioc 0 N, V d)) (sub_nonneg.mpr (H_lower hN))]

private theorem all_weight_bound (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Ioc 0 N, Λ d / d) - Real.log N| ≤ Real.log 4 + 5 := by
  let S := ∑ n ∈ Ioc 0 N, Real.log n
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have conv : S = ∑ d ∈ Ioc 0 N, Λ d * (N / d : ℕ) := by
    have h := sum_Ioc_mul_zeta_eq_sum (Λ : ArithmeticFunction ℝ) N
    simpa only [vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] using h
  have upper : S ≤ (N:ℝ)*Real.log N := by
    calc
      _ ≤ ∑ _d ∈ Ioc 0 N, Real.log N :=
        sum_le_sum (fun n hn => Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
          (by exact_mod_cast (mem_Ioc.mp hn).2))
      _ = _ := by simp
  have lower : (N:ℝ)*Real.log N - N ≤ S := by
    have h := MonotoneOn.integral_le_sum_Ico (f := Real.log) hN
      (Real.strictMonoOn_log.monotoneOn.mono (by intro x hx; exact lt_of_lt_of_le (by norm_num) hx.1))
    rw [integral_log] at h
    have he : (∑ i ∈ Ico 1 N, Real.log (i+1 : ℕ)) = S := by
      dsimp [S]
      rw [sum_Ico_add' (fun i : ℕ => Real.log i) 1 N 1]
      have hset : Ioc 0 N = insert 1 (Ico 2 (N+1)) := by ext i; simp; omega
      rw [hset,sum_insert (by simp)]
      simp
    rw [he] at h
    norm_num at h
    linarith
  have lowerS : S ≤ (∑ d ∈ Ioc 0 N, Λ d/d) * N := by
    rw [conv,sum_mul]
    apply sum_le_sum
    intro d hd
    have hdn : (d:ℝ) > 0 := by exact_mod_cast (mem_Ioc.mp hd).1
    have hh : ((N/d:ℕ):ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
    simpa only [div_mul_eq_mul_div, mul_comm (Λ d) (N:ℝ)] using
      (show Λ d * ((N/d:ℕ):ℝ) ≤ Λ d / d * N by
        rw [div_mul_eq_mul_div, le_div_iff₀ hdn, mul_assoc]
        exact mul_le_mul_of_nonneg_left hh vonMangoldt_nonneg)
  have upperS : (∑ d ∈ Ioc 0 N, Λ d/d) * N ≤ S + (Real.log 4+4)*N := by
    rw [conv,sum_mul]
    apply le_trans _ (add_le_add_right (psi_sum N) _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hdn : (d:ℝ) > 0 := by exact_mod_cast (mem_Ioc.mp hd).1
    have hh : (N:ℝ) ≤ ((N/d:ℕ) + (1:ℝ))*d := by
      exact_mod_cast (show N ≤ (N/d+1)*d by
        have hm := Nat.div_add_mod N d
        have hr := Nat.mod_lt N (mem_Ioc.mp hd).1
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/d) d]
        omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hdn]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (vonMangoldt_nonneg (n := d))]
  have hL : -1 ≤ (∑ d ∈ Ioc 0 N, Λ d/d) - Real.log N := by
    by_contra! bad
    nlinarith only [lower,lowerS,mul_neg_of_neg_of_pos (sub_neg.mpr bad) hNr]
  have hU : (∑ d ∈ Ioc 0 N, Λ d/d) - Real.log N ≤ Real.log 4 + 4 := by
    by_contra! bad
    nlinarith only [upper,upperS,mul_pos (sub_pos.mpr bad) hNr]
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]


def primeTerm (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

def classWeight (r N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, if n % 4 = r then primeTerm n else 0

private def remainderTerm (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n

private theorem rem_nonneg (n : ℕ) : 0 ≤ remainderTerm n := by
  unfold remainderTerm
  split_ifs <;> positivity

private theorem rem_sum : Summable remainderTerm := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  apply h.congr
  intro n
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [remainderTerm, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, hz]

private theorem mangoldt_div_eq (n : ℕ) : Λ n / n = primeTerm n + remainderTerm n := by
  by_cases h : n.Prime
  · simp [primeTerm,remainderTerm,h,vonMangoldt_apply_prime h]
  · simp [primeTerm,remainderTerm,h]

private theorem primeTerm_nonneg (n : ℕ) : 0 ≤ primeTerm n := by
  unfold primeTerm
  split_ifs with h
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) (by positivity)
  · rfl

private theorem split_term (n : ℕ) :
    primeTerm n + chi n * primeTerm n =
      2*(if n%4=1 then primeTerm n else 0) + (if n=2 then primeTerm 2 else 0) ∧
    primeTerm n - chi n * primeTerm n =
      2*(if n%4=3 then primeTerm n else 0) + (if n=2 then primeTerm 2 else 0) := by
  by_cases hp : n.Prime
  · by_cases hn : n=2
    · subst n
      norm_num [chi,ZMod.χ₄_nat_eq_if_mod_four]
    · have ho := hp.odd_of_ne_two hn
      have ht := ho.not_two_dvd_nat
      rcases (show n%4=1 ∨ n%4=3 by omega) with h|h
      · simp [chi,ZMod.χ₄_nat_one_mod_four h,h,hn,two_mul]
      · simp [chi,ZMod.χ₄_nat_three_mod_four h,h,hn,two_mul]
  · have hn : n ≠ 2 := by rintro rfl; exact hp Nat.prime_two
    simp [primeTerm,hp,hn]

theorem classWeight_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ r : ℕ, r = 1 ∨ r = 3 →
    |classWeight r N - (1/2:ℝ)*Real.log N| ≤ C := by
  obtain ⟨D,hD,hs⟩ := signed_weight_bounded
  let R := ∑' n, remainderTerm n
  have hR : 0 ≤ R := tsum_nonneg rem_nonneg
  let C := Real.log 4 + 5 + D + 2*R + primeTerm 2
  have hC : 0 ≤ C := by dsimp [C]; positivity [primeTerm_nonneg 2]
  refine ⟨C,hC,?_⟩
  intro N hN r hr
  let A := ∑ n ∈ Ioc 0 N, primeTerm n
  let B := ∑ n ∈ Ioc 0 N, chi n * primeTerm n
  let T := ∑ n ∈ Ioc 0 N, if n=2 then primeTerm 2 else 0
  have hT : 0 ≤ T ∧ T ≤ primeTerm 2 := by
    dsimp [T]
    simp only [sum_ite_eq', mem_Ioc, Nat.zero_lt_succ, true_and]
    split_ifs <;> simp [primeTerm_nonneg]
  have rem_le : (∑ n ∈ Ioc 0 N, remainderTerm n) ≤ R :=
    rem_sum.sum_le_tsum _ (fun n _ => rem_nonneg n)
  have rem_ge : 0 ≤ ∑ n ∈ Ioc 0 N, remainderTerm n := sum_nonneg fun n _ => rem_nonneg n
  have hu := abs_le.mp (all_weight_bound N hN)
  simp_rw [mangoldt_div_eq, sum_add_distrib] at hu
  have hA : |A-Real.log N| ≤ Real.log 4+5+R := by
    apply abs_le.mpr
    constructor <;> dsimp [A] <;> linarith only [hu.1,hu.2,rem_le,rem_ge,hR]
  have hB' : |∑ n ∈ Ioc 0 N, chi n * remainderTerm n| ≤ R := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ rem_le
    apply sum_le_sum
    intro n _
    rw [abs_mul,abs_of_nonneg (rem_nonneg n)]
    simpa using mul_le_mul_of_nonneg_right (chi_abs n) (rem_nonneg n)
  have hB : |B| ≤ D+R := by
    have hv := hs N hN
    simp_rw [mul_div_assoc,mangoldt_div_eq,mul_add,sum_add_distrib] at hv
    have h := abs_le.mp hv
    have h' := abs_le.mp hB'
    apply abs_le.mpr
    constructor <;> dsimp [B] <;> linarith only [h.1,h.2,h'.1,h'.2]
  have h1 : A+B = 2 * classWeight 1 N + T := by
    dsimp [A,B,classWeight,T]
    rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun n _ => (split_term n).1)
  have h3 : A-B = 2 * classWeight 3 N + T := by
    dsimp [A,B,classWeight,T]
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun n _ => (split_term n).2)
  have a := abs_le.mp hA
  have b := abs_le.mp hB
  rcases hr with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> dsimp [C] at * <;>
    linarith only [a.1,a.2,b.1,b.2,hT.1,hT.2,h1,h3,hC]

/-- One fixed multiplicative interval suffices to find an inert prime. -/
theorem inert_interval : ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ N ≤ p ∧ p < B * N := by
  obtain ⟨C,hC,h⟩ := classWeight_bound
  obtain ⟨K,hK⟩ := exists_nat_gt (max 2 (Real.exp (4*C+2)))
  have hk : (2:ℝ) < K := (le_max_left _ _).trans_lt hK
  have hk' : Real.exp (4*C+2) < K := (le_max_right _ _).trans_lt hK
  have hl : 4*C+2 < Real.log K := (Real.lt_log_iff_exp_lt (by linarith)).mpr hk'
  have hk2 : 2 ≤ K := by exact_mod_cast hk.le
  refine ⟨K+1,by omega,?_⟩
  intro N hN
  have hKN : 1 ≤ K*N := Nat.mul_pos (by omega) hN
  have ha := (abs_le.mp (h N hN 3 (Or.inr rfl))).2
  have hb := (abs_le.mp (h (K*N) hKN 3 (Or.inr rfl))).1
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast (show N ≠ 0 by omega))] at hb
  have hg : classWeight 3 N < classWeight 3 (K*N) := by linarith only [ha,hb,hl]
  by_contra! hn
  have hsub : Ioc 0 N ⊆ Ioc 0 (K*N) :=
    Ioc_subset_Ioc_right (by simpa using Nat.mul_le_mul_right N (show 1 ≤ K by omega))
  apply hg.ne
  apply sum_subset hsub
  intro n hn' hnN
  have lo : N < n := by have hh := mem_Ioc.mp hn'; by_contra! he; exact hnN (mem_Ioc.mpr ⟨hh.1,he⟩)
  by_cases hp : n.Prime
  · by_cases hr : n%4=3
    · have hh := hn n hp hr lo.le
      have hu := (mem_Ioc.mp hn').2
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    · simp [hr]
  · simp [primeTerm,hp]


private theorem weighted_partial_bound (f u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ n : ℕ, |∑ k ∈ range n, u k| ≤ M) (a b : ℕ) (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → 0 ≤ f k) (hm : ∀ k, a ≤ k → f (k+1) ≤ f k) :
    |∑ k ∈ Ico a b, f k * u k| ≤ 2 * M * f a := by
  let U (n : ℕ) := ∑ k ∈ range n, u k
  have step (n : ℕ) : u n = U (n+1)-U n := by simp [U,Finset.sum_range_succ]
  have bounds (n : ℕ) (hn : a ≤ n) :
      f n * U n - f a * U a - M*(f a-f n) ≤ ∑ k ∈ Ico a n, f k * u k ∧
      (∑ k ∈ Ico a n, f k * u k) ≤ f n * U n - f a * U a + M*(f a-f n) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn,step n]
      have h := abs_le.mp (hU (n+1))
      change -M ≤ U (n+1) ∧ U (n+1) ≤ M at h
      have hd := sub_nonneg.mpr (hm n hn)
      constructor <;> nlinarith only [ih.1,ih.2,
        mul_nonneg hd (sub_nonneg.mpr h.1),mul_nonneg hd (sub_nonneg.mpr h.2)]
  have h := bounds b hab
  have hp (k : ℕ) (hk : a ≤ k) : -(M*f k) ≤ f k * U k ∧ f k * U k ≤ M*f k := by
    have hh := abs_le.mp (hU k)
    change -M ≤ U k ∧ U k ≤ M at hh
    constructor <;> nlinarith only [mul_nonneg (hf k hk) (sub_nonneg.mpr hh.1),
      mul_nonneg (hf k hk) (sub_nonneg.mpr hh.2)]
  have p := hp a le_rfl
  have q := hp b hab
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,p.1,p.2,q.1,q.2]

private def centered (k : ℕ) : ℝ :=
  (if k%4=1 then primeTerm k else 0) - (1/2:ℝ)*(1/(k:ℝ))

private theorem centered_sums : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |∑ k ∈ range n, centered k| ≤ M := by
  obtain ⟨C,hC,h⟩ := classWeight_bound
  refine ⟨C+1,by positivity,?_⟩
  rintro (_|n)
  · simp; linarith
  have he : (∑ k ∈ range (n+1), centered k) = classWeight 1 n - (1/2:ℝ) * harmonic n := by
    rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp only [centered, sum_sub_distrib, ← mul_sum, classWeight]
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    have hI : Ioc 0 n = Icc 1 n := by ext k; simp; omega
    simp [hI,one_div]
  rw [he]
  rcases n with _|n
  · simp [classWeight]; linarith
  have hlogle : Real.log (n+1 : ℕ) ≤ harmonic (n+1) :=
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (n+1))).trans (log_add_one_le_harmonic _)
  have hhar := harmonic_le_one_add_log (n+1)
  have ha := abs_le.mp (h (n+1) (by omega) 1 (Or.inl rfl))
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,hlogle,hhar]

private def reciprocalTerm (k : ℕ) : ℝ :=
  if k.Prime ∧ k%4=1 then 1/(k:ℝ) else 0

private theorem reciprocal_limit_bound : ∃ D : ℝ, ∀ N : ℕ, 2 ≤ N →
    |PrimeProgressions.splitPrimeReciprocal N - (1/2:ℝ)*Real.log (Real.log N)| ≤ D := by
  obtain ⟨M,hM,hU⟩ := centered_sums
  let w (k : ℕ) : ℝ := 1 / Real.log k
  let C := 2*M*w 2
  refine ⟨C + |Real.log (Real.log 2)| + |MertensTransfer.kernel 2| + 1,?_⟩
  intro N hN
  have hw (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hsum := weighted_partial_bound w centered hM hU 2 N hN (fun k hk => (one_div_pos.mpr (hw k hk)).le)
    (fun k hk => one_div_le_one_div_of_le (hw k hk)
      (Real.log_le_log (by exact_mod_cast (show 0<k by omega)) (by exact_mod_cast Nat.le_succ k)))
  have hiden (k : ℕ) (hk : 2 ≤ k) : w k * centered k =
      reciprocalTerm k - (1/2:ℝ)*MertensTransfer.kernel k := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
    by_cases hp : k.Prime <;> by_cases hr : k%4=1 <;>
      simp only [w,centered,primeTerm,reciprocalTerm,MertensTransfer.kernel,hp,hr,
        and_self, false_and, and_false, true_and, if_true, if_false] <;>
      field_simp [hk'.ne',(hw k hk).ne'] <;> ring
  rw [sum_congr rfl (fun k hk => hiden k (mem_Ico.mp hk).1),sum_sub_distrib,← mul_sum] at hsum
  have hproj : PrimeProgressions.splitPrimeReciprocal N = (∑ k ∈ Ico 2 N, reciprocalTerm k) + reciprocalTerm N := by
    have hs := sum_Ico_consecutive reciprocalTerm (Nat.zero_le 2) hN
    simp only [Nat.Ico_zero_eq_range] at hs
    have hr2 : ∑ k ∈ range 2, reciprocalTerm k = 0 := by
      norm_num [Finset.sum_range_succ,reciprocalTerm]
    rw [hr2,zero_add] at hs
    rw [PrimeProgressions.splitPrimeReciprocal,sum_filter,Finset.sum_range_succ]
    exact congrArg (· + reciprocalTerm N) hs.symm
  have hr : 0 ≤ reciprocalTerm N ∧ reciprocalTerm N ≤ 1 := by
    have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
    dsimp [reciprocalTerm]
    split_ifs
    · exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
    · norm_num
  have hk := MertensTransfer.kernel_sum_bounds hN
  have hC := abs_le.mp hsum
  change -C ≤ _ ∧ _ ≤ C at hC
  rw [hproj,abs_le]
  constructor <;> linarith only [hC.1,hC.2,hk.1,hk.2,hr.1,hr.2,
    le_abs_self (Real.log (Real.log 2)), neg_abs_le (Real.log (Real.log 2)),
    le_abs_self (MertensTransfer.kernel 2),abs_nonneg (MertensTransfer.kernel 2)]

theorem reciprocal_limit :
    Tendsto (fun N : ℕ => PrimeProgressions.splitPrimeReciprocal N / Real.log (Real.log N))
      atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨D,hD⟩ := reciprocal_limit_bound
  have ht := MertensTransfer.tendsto_loglog
  have hinv := (tendsto_const_nhds (x := D)).div_atTop ht
  have hlow : Tendsto (fun N : ℕ => (1/2:ℝ) - D / Real.log (Real.log N)) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).sub hinv
  have hupp : Tendsto (fun N : ℕ => (1/2:ℝ) + D / Real.log (Real.log N)) atTop (𝓝 (1/2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).add hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_gt_atTop (0:ℝ))] with N hN hp
    have h := (abs_le.mp (hD N hN)).1
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_gt_atTop (0:ℝ))] with N hN hp
    have h := (abs_le.mp (hD N hN)).2
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

end DistanceCounts.ElementaryProgressions
end
namespace DistanceCounts.MertensTransfer

open Filter
open scoped Topology

theorem tendsto_splitPrimeReciprocal :
    Tendsto (fun N : ℕ => PrimeProgressions.splitPrimeReciprocal N / Real.log (Real.log N))
      atTop (𝓝 (1 / 2 : ℝ)) := ElementaryProgressions.reciprocal_limit

end DistanceCounts.MertensTransfer

-- Source: DistanceCounts/GaussianCutoff.lean
section
/-! Real-radius truncation, its actual density center, and its boundary error. -/

noncomputable section

namespace DistanceCounts.GaussianCutoff

open Filter Finset
open scoped Topology Classical

/-- The cutoff is taken at every real radius, not only at integral radii. -/
def cutoff (R : ℝ) : ℕ := ⌊R ^ (1 / 10 : ℝ)⌋₊

/-- The inclusive split-prime truncation used by the AP reciprocal sum. -/
def smallPrimes (R : ℝ) : Finset ℕ :=
  (range (cutoff R + 1)).filter (fun p => p.Prime ∧ p % 4 = 1)

lemma mem_smallPrimes {R : ℝ} {p : ℕ} (hp : p ∈ smallPrimes R) :
    p ≤ cutoff R ∧ p.Prime ∧ p % 4 = 1 := by
  simpa [smallPrimes, Nat.lt_succ_iff] using hp

lemma smallPrimes_five_le {R : ℝ} {p : ℕ} (hp : p ∈ smallPrimes R) : 5 ≤ p :=
  GaussianExcess.split_prime_five_le (mem_smallPrimes hp).2.1 (mem_smallPrimes hp).2.2

lemma cutoff_le {R : ℝ} (hR : 0 ≤ R) : (cutoff R : ℝ) ≤ R ^ (1 / 10 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg hR _)

/-- The lower power absorbs the absolute floor error. -/
theorem eventually_cutoff_bounds :
    ∀ᶠ R : ℝ in atTop,
      R ^ (1 / 20 : ℝ) ≤ (cutoff R : ℝ) ∧
        (cutoff R : ℝ) ≤ R ^ (1 / 10 : ℝ) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (eventually_ge_atTop 2)] with R hR hpow
  have hsquare : R ^ (1 / 10 : ℝ) = (R ^ (1 / 20 : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hR]
    norm_num
  have hfloor : R ^ (1 / 10 : ℝ) - 1 < (cutoff R : ℝ) :=
    Nat.sub_one_lt_floor _
  exact ⟨by rw [hsquare] at hfloor; nlinarith, cutoff_le hR⟩

theorem tendsto_cutoff : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_cutoff_bounds,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (eventually_ge_atTop (n : ℝ))] with R hR hn
  exact_mod_cast hn.trans hR.1

lemma tendsto_loglog :
    Tendsto (fun R : ℝ => Real.log (Real.log R)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma tendsto_cutoff_loglog :
    Tendsto (fun R : ℝ => Real.log (Real.log (cutoff R : ℝ))) atTop atTop :=
  MertensTransfer.tendsto_loglog.comp tendsto_cutoff

/-- Positivity and the associated nonvanishing conditions required by divisions. -/
lemma eventually_positive :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ 1 < (cutoff R : ℝ) ∧
      0 < Real.log R ∧ 0 < Real.log (cutoff R : ℝ) ∧
      0 < Real.log (Real.log R) ∧ 0 < Real.log (Real.log (cutoff R : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_cutoff.eventually (eventually_ge_atTop 2),
    tendsto_loglog.eventually (eventually_gt_atTop 0),
    tendsto_cutoff_loglog.eventually (eventually_gt_atTop 0)] with R hR hc hl hlc
  have hc' : (1 : ℝ) < cutoff R := by exact_mod_cast (show 1 < cutoff R by omega)
  exact ⟨by linarith, hc', Real.log_pos hR, Real.log_pos hc', hl, hlc⟩

lemma eventually_nonzero :
    ∀ᶠ R : ℝ in atTop, R ≠ 0 ∧ (cutoff R : ℝ) ≠ 0 ∧
      Real.log R ≠ 0 ∧ Real.log (cutoff R : ℝ) ≠ 0 ∧
      Real.log (Real.log R) ≠ 0 ∧ Real.log (Real.log (cutoff R : ℝ)) ≠ 0 := by
  filter_upwards [eventually_positive] with R h
  exact ⟨h.1.ne', (lt_trans zero_lt_one h.2.1).ne', h.2.2.1.ne',
    h.2.2.2.1.ne', h.2.2.2.2.1.ne', h.2.2.2.2.2.ne'⟩

lemma loglog_rpow {R a : ℝ} (hR : 1 < R) (ha : 0 < a) :
    Real.log (Real.log (R ^ a)) = Real.log (Real.log R) + Real.log a := by
  rw [Real.log_rpow (by linarith), Real.log_mul ha.ne' (Real.log_pos hR).ne']
  ring

/-- Two explicit translates of log-log squeeze the floor cutoff. -/
lemma eventually_loglog_bounds :
    ∀ᶠ R : ℝ in atTop,
      Real.log (Real.log R) + Real.log (1 / 20 : ℝ) ≤
        Real.log (Real.log (cutoff R : ℝ)) ∧
      Real.log (Real.log (cutoff R : ℝ)) ≤
        Real.log (Real.log R) + Real.log (1 / 10 : ℝ) := by
  filter_upwards [eventually_cutoff_bounds, eventually_positive,
    eventually_gt_atTop (1 : ℝ)] with R hb hp hR
  constructor
  · rw [← loglog_rpow hR (by norm_num : (0 : ℝ) < 1 / 20)]
    apply Real.log_le_log
    · exact Real.log_pos (Real.one_lt_rpow hR (by norm_num))
    · exact Real.log_le_log (Real.rpow_pos_of_pos hp.1 _) hb.1
  · rw [← loglog_rpow hR (by norm_num : (0 : ℝ) < 1 / 10)]
    apply Real.log_le_log hp.2.2.2.1
    exact Real.log_le_log (lt_trans zero_lt_one hp.2.1) hb.2

lemma tendsto_const_div_loglog (C : ℝ) :
    Tendsto (fun R : ℝ => C / Real.log (Real.log R)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_loglog) :
      Tendsto (fun R : ℝ => C * (Real.log (Real.log R))⁻¹) atTop (𝓝 (C * 0)))

theorem tendsto_loglog_cutoff_div_loglog :
    Tendsto (fun R : ℝ => Real.log (Real.log (cutoff R : ℝ)) /
      Real.log (Real.log R)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun R : ℝ =>
      1 + Real.log (1 / 20 : ℝ) / Real.log (Real.log R)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_loglog (Real.log (1 / 20 : ℝ)))
  have hhi : Tendsto (fun R : ℝ =>
      1 + Real.log (1 / 10 : ℝ) / Real.log (Real.log R)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_loglog (Real.log (1 / 10 : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_loglog_bounds, eventually_positive] with R hb hp
    apply (le_div_iff₀ hp.2.2.2.2.1).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.2.2.2.2.1.ne']
    exact hb.1
  · filter_upwards [eventually_loglog_bounds, eventually_positive] with R hb hp
    apply (div_le_iff₀ hp.2.2.2.2.1).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.2.2.2.2.1.ne']
    exact hb.2

lemma center_eq (R : ℝ) :
    GaussianMoments.center (smallPrimes R) =
      2 * PrimeProgressions.splitPrimeReciprocal (cutoff R) -
        ∑ p ∈ smallPrimes R, 1 / (p : ℝ) ^ 2 := by
  simp only [GaussianMoments.center, GaussianDivisibility.splitDensity,
    sum_sub_distrib, PrimeProgressions.splitPrimeReciprocal, ← mul_sum]
  congr 1
  unfold smallPrimes
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

lemma reciprocal_square_sum_bounds (R : ℝ) :
    0 ≤ (∑ p ∈ smallPrimes R, 1 / (p : ℝ) ^ 2) ∧
      (∑ p ∈ smallPrimes R, 1 / (p : ℝ) ^ 2) ≤ 2 :=
  ⟨sum_nonneg (fun p _ => by positivity),
    GaussianExcess.reciprocal_square_sum_le _ (fun _ hp => smallPrimes_five_le hp)⟩

lemma tendsto_reciprocal_square_sum_div_loglog :
    Tendsto (fun R : ℝ => (∑ p ∈ smallPrimes R, 1 / (p : ℝ) ^ 2) /
      Real.log (Real.log R)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_div_loglog 2)
  · filter_upwards [eventually_positive] with R hR
    exact div_nonneg (reciprocal_square_sum_bounds R).1 hR.2.2.2.2.1.le
  · filter_upwards [eventually_positive] with R hR
    exact div_le_div_of_nonneg_right (reciprocal_square_sum_bounds R).2 hR.2.2.2.2.1.le

/-- Composition uses the actual inclusive AP Mertens sum. -/
theorem tendsto_splitPrimeReciprocal_div_loglog :
    Tendsto (fun R : ℝ => PrimeProgressions.splitPrimeReciprocal (cutoff R) /
      Real.log (Real.log R)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := (MertensTransfer.tendsto_splitPrimeReciprocal.comp tendsto_cutoff).mul
    tendsto_loglog_cutoff_div_loglog
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_nonzero] with R hR
  dsimp only [Function.comp_apply]
  field_simp [hR.2.2.2.2.2, hR.2.2.2.2.1]

theorem tendsto_center_div_loglog :
    Tendsto (fun R : ℝ => GaussianMoments.center (smallPrimes R) /
      Real.log (Real.log R)) atTop (𝓝 1) := by
  have h := (tendsto_splitPrimeReciprocal_div_loglog.const_mul 2).sub
    tendsto_reciprocal_square_sum_div_loglog
  norm_num only at h
  convert h using 1
  ext R
  rw [center_eq, sub_div, mul_div_assoc]

lemma card_smallPrimes_le (R : ℝ) : (smallPrimes R).card ≤ cutoff R + 1 := by
  exact (card_filter_le _ _).trans_eq (card_range _)

lemma eventually_card_smallPrimes_le :
    ∀ᶠ R : ℝ in atTop,
      ((smallPrimes R).card : ℝ) ≤ (cutoff R : ℝ) + 1 ∧
      (cutoff R : ℝ) + 1 ≤ R ^ (1 / 10 : ℝ) + 1 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact ⟨by exact_mod_cast card_smallPrimes_le R, by linarith [cutoff_le hR]⟩

/-- A power majorant for the actual finite-set boundary term. -/
lemma eventually_boundary_le :
    ∀ᶠ R : ℝ in atTop,
      0 ≤ ((R + 1) * ((smallPrimes R).card : ℝ) ^ 2) / R ^ 2 ∧
      ((R + 1) * ((smallPrimes R).card : ℝ) ^ 2) / R ^ 2 ≤
        8 * R ^ (-(4 / 5 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_card_smallPrimes_le]
    with R hR hc
  have hR0 : 0 < R := by linarith
  have hx : 1 ≤ R ^ (1 / 10 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hc' : ((smallPrimes R).card : ℝ) ≤ 2 * R ^ (1 / 10 : ℝ) := by
    linarith [hc.1.trans hc.2]
  have hsquare : (R ^ (1 / 10 : ℝ)) ^ (2 : ℕ) = R ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hR0.le]
    norm_num
  have hcsquare : ((smallPrimes R).card : ℝ) ^ 2 ≤ 4 * R ^ (1 / 5 : ℝ) := by
    have hn : 0 ≤ ((smallPrimes R).card : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_self_le_mul_self hn hc']
  have hnum : (R + 1) * ((smallPrimes R).card : ℝ) ^ 2 ≤
      8 * R * R ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ (2 * R) * (4 * R ^ (1 / 5 : ℝ)) :=
        mul_le_mul (by linarith) hcsquare (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have heq : (8 * R * R ^ (1 / 5 : ℝ)) / R ^ 2 =
      8 * R ^ (-(4 / 5 : ℝ)) := by
    have hrpow : R ^ (-(4 / 5 : ℝ)) = R ^ (1 / 5 : ℝ) / R := by
      convert Real.rpow_sub hR0 (1 / 5) 1 using 1 <;> norm_num
    rw [hrpow]
    field_simp [hR0.ne']
    <;> ring
  exact ⟨by positivity,
    (div_le_div_of_nonneg_right hnum (sq_nonneg R)).trans_eq heq⟩

theorem tendsto_boundary_error :
    Tendsto (fun R : ℝ => ((R + 1) * ((smallPrimes R).card : ℝ) ^ 2) / R ^ 2)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun R : ℝ => 8 * R ^ (-(4 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul 8
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (eventually_boundary_le.mono fun _ h => h.1)
    (eventually_boundary_le.mono fun _ h => h.2)

end DistanceCounts.GaussianCutoff
end
end

-- Source: DistanceCounts/RepresentationFormula.lean
section
/-! Exact overlaps and prime-step recurrences for the genuine finite norm circles. -/

noncomputable section

namespace DistanceCounts

/-- The common elements of the two split-prime images have a unique common
rational-prime factor. The norm equation records divisibility without division,
so this statement also treats the zero circle correctly. -/
lemma mem_normCircle_split_inter (p n : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    {z : GaussianInt} (hz : z.norm.natAbs = p) (w : GaussianInt) :
    w ∈ (normCircle n).image (fun v => z * v) ∩
      (normCircle n).image (fun v => star z * v) ↔
      ∃ c : GaussianInt, p * c.norm.natAbs = n ∧ (p : GaussianInt) * c = w := by
  classical
  have hzp := gaussian_prime_of_prime_norm hp hz
  have hzc : (star z).norm.natAbs = p := by simpa using hz
  have hcp := gaussian_prime_of_prime_norm hp hzc
  have hnot : ¬star z ∣ z := by
    intro hd
    exact not_associated_conj_of_split_prime_norm hp hp4 hz
      (hcp.associated_of_dvd hzp hd).symm
  have hzn : z.norm = (p : ℤ) :=
    (mem_normCircle_iff_norm _ _).mp ((mem_normCircle _ _).mpr hz)
  have hpcast : (p : GaussianInt) = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hzn]
    simp
  constructor
  · intro hw
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hw
    obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, hbw⟩ := Finset.mem_image.mp hb
    have hd : star z ∣ z * a := ⟨b, haw.trans hbw.symm⟩
    have hda : star z ∣ a := (hcp.dvd_or_dvd hd).resolve_left hnot
    obtain ⟨c, rfl⟩ := hda
    refine ⟨c, ?_, ?_⟩
    · simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hzc, hz] using
        (mem_normCircle _ _).mp ha
    · simpa only [hpcast, mul_assoc] using haw
  · rintro ⟨c, hc, rfl⟩
    apply Finset.mem_inter.mpr
    constructor
    · refine Finset.mem_image.mpr ⟨star z * c, ?_, ?_⟩
      · apply (mem_normCircle _ _).mpr
        simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hzc, hz] using hc
      · rw [hpcast, mul_assoc]
    · refine Finset.mem_image.mpr ⟨z * c, ?_, ?_⟩
      · apply (mem_normCircle _ _).mpr
        simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hz] using hc
      · rw [hpcast]
        ring

/-- When the residual norm is divisible by the split prime, the overlap is
exactly the rational-prime multiple of the quotient circle. -/
theorem normCircle_split_inter_of_dvd (p n : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) {z : GaussianInt} (hz : z.norm.natAbs = p) (hd : p ∣ n) :
    (normCircle n).image (fun v => z * v) ∩
      (normCircle n).image (fun v => star z * v) =
      (normCircle (n / p)).image (fun c => (p : GaussianInt) * c) := by
  classical
  ext w
  rw [mem_normCircle_split_inter p n hp hp4 hz]
  constructor
  · rintro ⟨c, hc, hcw⟩
    refine Finset.mem_image.mpr ⟨c, (mem_normCircle _ _).mpr ?_, hcw⟩
    apply mul_left_cancel₀ hp.ne_zero
    exact hc.trans (Nat.mul_div_cancel' hd).symm
  · intro hw
    obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hw
    refine ⟨c, ?_, hcw⟩
    rw [(mem_normCircle _ _).mp hc, Nat.mul_div_cancel' hd]

/-- If the split prime does not divide the residual norm, the images are
disjoint. This excludes overlap by actual Gaussian prime cancellation. -/
theorem normCircle_split_inter_of_not_dvd (p n : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) {z : GaussianInt} (hz : z.norm.natAbs = p) (hd : ¬p ∣ n) :
    (normCircle n).image (fun v => z * v) ∩
      (normCircle n).image (fun v => star z * v) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨c, hc, _⟩ := (mem_normCircle_split_inter p n hp hp4 hz w).mp hw
  exact hd ⟨c.norm.natAbs, hc.symm⟩

/-- Inclusion-exclusion gives the exact additive recurrence, including at zero.
There is no subtraction of natural cardinalities and no multiplicativity input. -/
theorem normCircle_split_mul_card (p n : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    (normCircle (p * n)).card + (if p ∣ n then (normCircle (n / p)).card else 0) =
      2 * (normCircle n).card := by
  classical
  obtain ⟨a, b, hab⟩ := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)
  obtain ⟨z, hzmem⟩ := (normCircle_nonempty_iff_sum_two_squares p).mpr
    ⟨a, b, hab.symm⟩
  have hz := (mem_normCircle _ _).mp hzmem
  have hz0 := ne_zero_of_mem_normCircle hp.ne_zero hzmem
  have hzc0 : star z ≠ 0 := by simpa using hz0
  have hp0 : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcard := Finset.card_union_add_card_inter
    ((normCircle n).image (fun v => z * v))
    ((normCircle n).image (fun v => star z * v))
  rw [← normCircle_prime_mul p n hp hz,
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hz0 h),
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hzc0 h)] at hcard
  by_cases hd : p ∣ n
  · rw [normCircle_split_inter_of_dvd p n hp hp4 hz hd,
      Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hp0 h)] at hcard
    simpa only [if_pos hd, two_mul] using hcard
  · rw [normCircle_split_inter_of_not_dvd p n hp hp4 hz hd,
      Finset.card_empty] at hcard
    simpa only [if_neg hd, two_mul] using hcard

/-- The unramified first step doubles the number of representations. -/
theorem normCircle_split_mul_card_of_not_dvd (p n : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hd : ¬p ∣ n) :
    (normCircle (p * n)).card = 2 * (normCircle n).card := by
  simpa only [if_neg hd, add_zero] using normCircle_split_mul_card p n hp hp4

/-- The second-order recurrence solves to a linear factor along every split
prime-power direction, with an arbitrary coprime residual norm. -/
theorem normCircle_split_pow_mul_card (p k n : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hd : ¬p ∣ n) :
    (normCircle (p ^ k * n)).card = (k + 1) * (normCircle n).card := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa only [pow_one] using normCircle_split_mul_card_of_not_dvd p n hp hp4 hd
  | more k ih₀ ih₁ =>
    have hd' : p ∣ p ^ (k + 1) * n := by
      rw [pow_succ', mul_assoc]
      exact dvd_mul_right _ _
    have hdiv : p ^ (k + 1) * n / p = p ^ k * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hstep := normCircle_split_mul_card p (p ^ (k + 1) * n) hp hp4
    rw [if_pos hd', hdiv, ih₀, ih₁] at hstep
    have hpow : p * (p ^ (k + 1) * n) = p ^ (k + 2) * n := by
      simpa only [mul_assoc] using
        congrArg (fun a : ℕ => a * n) (pow_succ' p (k + 1)).symm
    rw [hpow] at hstep
    nlinarith


/-- Multiplication by `1+i` parametrizes the entire doubled norm circle. The
conjugate image is the same image, because `1-i = (1+i)(-i)`. -/
theorem normCircle_two_mul (n : ℕ) :
    normCircle (2 * n) =
      (normCircle n).image (fun v => (⟨1, 1⟩ : GaussianInt) * v) := by
  classical
  let z : GaussianInt := ⟨1, 1⟩
  let u : GaussianInt := ⟨0, -1⟩
  have hz : z.norm.natAbs = 2 := by norm_num [z, Zsqrtd.norm]
  have hu : u.norm.natAbs = 1 := by norm_num [u, Zsqrtd.norm]
  have hconj : star z = z * u := by
    ext <;> norm_num [z, u]
  change normCircle (2 * n) = (normCircle n).image (fun v => z * v)
  rw [normCircle_prime_mul 2 n Nat.prime_two hz]
  apply Finset.union_eq_left.mpr
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  refine Finset.mem_image.mpr ⟨u * v, ?_, ?_⟩
  · apply (mem_normCircle _ _).mpr
    simp [Zsqrtd.norm_mul, Int.natAbs_mul, hu, (mem_normCircle _ _).mp hv]
  · rw [hconj, mul_assoc]

/-- The ramified prime does not change the representation count. -/
theorem normCircle_two_mul_card (n : ℕ) :
    (normCircle (2 * n)).card = (normCircle n).card := by
  classical
  rw [normCircle_two_mul]
  apply Finset.card_image_of_injective
  have hz0 : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    norm_num at this
  exact fun _ _ h => mul_left_cancel₀ hz0 h

/-- Removing any power of the ramified prime is exact, not merely an estimate. -/
theorem normCircle_two_pow_mul_card (k n : ℕ) :
    (normCircle (2 ^ k * n)).card = (normCircle n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, normCircle_two_mul_card, ih]


/-- Repeated inert-square removal handles every even inert exponent. -/
theorem normCircle_inert_even_pow_mul_card (p k n : ℕ) (hp : p.Prime)
    (hp3 : p % 4 = 3) :
    (normCircle (p ^ (2 * k) * n)).card = (normCircle n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : p ^ (2 * (k + 1)) * n = p * p * (p ^ (2 * k) * n) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_two]
      ring
    rw [he, normCircle_inert_square_card p _ hp hp3, ih]


/-- Independent prime-power removals give the representation count of a genuine
finite product. No multiplicativity of representation counts is assumed. -/
theorem normCircle_prod_primePowers_card (S : Finset ℕ) (k : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (heven : ∀ p ∈ S, p % 4 = 3 → Even (k p)) :
    (normCircle (∏ p ∈ S, p ^ k p)).card =
      4 * ∏ p ∈ S, if p % 4 = 1 then k p + 1 else 1 := by
  classical
  revert hprime heven
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp [normCircle_one_card]
  | @insert p S hpS ih =>
    intro hprime heven
    have hpp := hprime p (Finset.mem_insert_self p S)
    have hprimeS : ∀ q ∈ S, q.Prime :=
      fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hevenS : ∀ q ∈ S, q % 4 = 3 → Even (k q) :=
      fun q hq => heven q (Finset.mem_insert_of_mem hq)
    have ih' := ih hprimeS hevenS
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    rcases hpp.eq_two_or_odd with htwo | hodd
    · subst p
      rw [normCircle_two_pow_mul_card, ih']
      norm_num
    · have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · have hcop : Nat.Coprime p (∏ q ∈ S, q ^ k q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          apply Nat.Coprime.pow_right
          apply (Nat.coprime_primes hpp (hprimeS q hq)).mpr
          rintro rfl
          exact hpS hq
        have hd := hpp.coprime_iff_not_dvd.mp hcop
        rw [normCircle_split_pow_mul_card p (k p) _ hpp hp1 hd, ih']
        simp only [if_pos hp1]
        ring
      · obtain ⟨r, hr⟩ := heven p (Finset.mem_insert_self p S) hp3
        have hk : k p = 2 * r := by omega
        rw [hk, normCircle_inert_even_pow_mul_card p r _ hpp hp3, ih']
        norm_num [hp3]

/-- The classical product formula for the actual Gaussian norm circle. The
positive-norm and representability hypotheses account for every inert factor. -/
theorem normCircle_card_factorization (n : ℕ) (hn : n ≠ 0)
    (hrep : (normCircle n).Nonempty) :
    (normCircle n).card =
      4 * ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), (n.factorization p + 1) := by
  classical
  have heven : ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (n.factorization p) := by
    intro p hp hp3
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
    exact (normCircle_nonempty_iff n).mp hrep p hp hp3
  calc
    (normCircle n).card =
        (normCircle (∏ p ∈ n.primeFactors, p ^ n.factorization p)).card :=
      congrArg (fun m => (normCircle m).card) (Nat.prod_primeFactors_pow_factorization hn)
    _ = 4 * ∏ p ∈ n.primeFactors,
        if p % 4 = 1 then n.factorization p + 1 else 1 :=
      normCircle_prod_primePowers_card n.primeFactors n.factorization
        (fun p hp => Nat.prime_of_mem_primeFactors hp) heven
    _ = _ := by simp only [Finset.prod_filter]

end DistanceCounts
end
end

-- Source: DistanceCounts/RepresentationLog.lean
section
noncomputable section

namespace DistanceCounts.RepresentationLog

/-- The exact representation product gives a logarithmic sandwich. The error
is precisely the excess of split-prime exponents over their first occurrence. -/
theorem normCircle_log_bounds (n : ℕ) (hn : n ≠ 0)
    (hrep : (normCircle n).Nonempty) :
    let S := n.primeFactors.filter (fun p => p % 4 = 1)
    Real.log 4 + Real.log 2 * (S.card : ℝ) ≤ Real.log ((normCircle n).card : ℝ) ∧
      Real.log ((normCircle n).card : ℝ) ≤
        Real.log 4 + Real.log 2 *
          ((S.card : ℝ) + ((∑ p ∈ S, (n.factorization p - 1) : ℕ) : ℝ)) := by
  classical
  dsimp only
  let S := n.primeFactors.filter (fun p => p % 4 = 1)
  change Real.log 4 + Real.log 2 * (S.card : ℝ) ≤
      Real.log ((normCircle n).card : ℝ) ∧
    Real.log ((normCircle n).card : ℝ) ≤
      Real.log 4 + Real.log 2 *
        ((S.card : ℝ) + ((∑ p ∈ S, (n.factorization p - 1) : ℕ) : ℝ))
  have hpos : ∀ p ∈ S, 0 < n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    exact (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp')
  have hsum : (∑ p ∈ S, n.factorization p) =
      S.card + ∑ p ∈ S, (n.factorization p - 1) := by
    calc
      (∑ p ∈ S, n.factorization p) =
          ∑ p ∈ S, (1 + (n.factorization p - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have := hpos p hp
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlop : 2 ^ S.card ≤ ∏ p ∈ S, (n.factorization p + 1) := by
    calc
      2 ^ S.card = ∏ _p ∈ S, (2 : ℕ) := (Finset.prod_const 2).symm
      _ ≤ _ := Finset.prod_le_prod' fun p hp => by
        have := hpos p hp
        omega
  have hhip : (∏ p ∈ S, (n.factorization p + 1)) ≤
      2 ^ (S.card + ∑ p ∈ S, (n.factorization p - 1)) := by
    calc
      (∏ p ∈ S, (n.factorization p + 1)) ≤
          ∏ p ∈ S, 2 ^ n.factorization p :=
        Finset.prod_le_prod' fun p _ =>
          (show n.factorization p < 2 ^ n.factorization p from Nat.lt_two_pow_self).succ_le
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hformula : (normCircle n).card =
      4 * ∏ p ∈ S, (n.factorization p + 1) :=
    normCircle_card_factorization n hn hrep
  have hloNat : 4 * 2 ^ S.card ≤ (normCircle n).card := by
    rw [hformula]
    exact Nat.mul_le_mul_left 4 hlop
  have hhiNat : (normCircle n).card ≤
      4 * 2 ^ (S.card + ∑ p ∈ S, (n.factorization p - 1)) := by
    rw [hformula]
    exact Nat.mul_le_mul_left 4 hhip
  have hlo : Real.log ((4 : ℝ) * 2 ^ S.card) ≤
      Real.log ((normCircle n).card : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hloNat)
  have hhi : Real.log ((normCircle n).card : ℝ) ≤
      Real.log ((4 : ℝ) * 2 ^ (S.card + ∑ p ∈ S, (n.factorization p - 1))) :=
    Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hrep)
      (by exact_mod_cast hhiNat)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlo hhi
  constructor
  · simpa only [mul_comm] using hlo
  · simpa only [Nat.cast_add, mul_comm] using hhi

/-- Every nonzero Gaussian integer supplies both hypotheses of the pointwise
representation estimate at its actual natural-valued norm. -/
theorem normCircle_log_bounds_natNorm (z : GaussianInt) (hz : z ≠ 0) :
    let n := z.norm.natAbs
    let S := n.primeFactors.filter (fun p => p % 4 = 1)
    Real.log 4 + Real.log 2 * (S.card : ℝ) ≤ Real.log ((normCircle n).card : ℝ) ∧
      Real.log ((normCircle n).card : ℝ) ≤
        Real.log 4 + Real.log 2 *
          ((S.card : ℝ) + ((∑ p ∈ S, (n.factorization p - 1) : ℕ) : ℝ)) := by
  have hn : z.norm.natAbs ≠ 0 := by
    simpa only [Ne, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero] using hz
  exact normCircle_log_bounds z.norm.natAbs hn
    ⟨z, (mem_normCircle _ _).mpr rfl⟩

/-- Distinct prime divisors above the explicit cutoff occupy at most forty
places when the integer has size at most the square of the radius. -/
theorem large_primeFactors_card_le (R : ℝ) (hR : 1 < R) (n M : ℕ)
    (hn : n ≠ 0) (hnR : (n : ℝ) ≤ R ^ (2 : ℕ))
    (hM : R ^ (1 / 20 : ℝ) ≤ (M : ℝ)) :
    (n.primeFactors.filter (fun p => M < p)).card ≤ 40 := by
  classical
  let T := n.primeFactors.filter (fun p => M < p)
  have hT : T ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod_dvd : (∏ p ∈ T, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset T n.primeFactors id hT).trans
      (Nat.prod_primeFactors_dvd n)
  have hprod_le : (∏ p ∈ T, p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod_dvd
  have hRpos : 0 < R := lt_trans zero_lt_one hR
  have hrootpos : 0 < R ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hRpos _
  have hroot_le : ∀ p ∈ T, R ^ (1 / 20 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hMp : M < p := (Finset.mem_filter.mp hp).2
    exact hM.trans (by exact_mod_cast hMp.le)
  have hpow_le : (R ^ (1 / 20 : ℝ)) ^ T.card ≤ R ^ (2 : ℕ) := by
    calc
      (R ^ (1 / 20 : ℝ)) ^ T.card = ∏ _p ∈ T, R ^ (1 / 20 : ℝ) :=
        (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ T, (p : ℝ) :=
        Finset.prod_le_prod (fun _ _ => hrootpos.le) hroot_le
      _ ≤ (n : ℝ) := by
        have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ n := by exact_mod_cast hprod_le
        simpa only [Nat.cast_prod] using hcast
      _ ≤ R ^ (2 : ℕ) := hnR
  have hlog := Real.log_le_log (pow_pos hrootpos T.card) hpow_le
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hRpos] at hlog
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hcard : (T.card : ℝ) ≤ 40 := by
    nlinarith
  exact_mod_cast hcard

/-- Restricting the omitted prime divisors to the split primes preserves the
same deterministic bound; no distribution hypothesis is needed. -/
theorem large_splitPrimeFactors_card_le (R : ℝ) (hR : 1 < R) (n M : ℕ)
    (hn : n ≠ 0) (hnR : (n : ℝ) ≤ R ^ (2 : ℕ))
    (hM : R ^ (1 / 20 : ℝ) ≤ (M : ℝ)) :
    ((n.primeFactors.filter (fun p => p % 4 = 1)).filter (fun p => M < p)).card ≤ 40 := by
  classical
  apply le_trans (Finset.card_le_card ?_) (large_primeFactors_card_le R hR n M hn hnR hM)
  intro p hp
  obtain ⟨hpS, hpM⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, hpM⟩

end DistanceCounts.RepresentationLog
end
end

-- Source: DistanceCounts/GaussianNormalOrder.lean
section
/-! Finite comparisons for point-weighted Gaussian representation normal order. -/

noncomputable section

namespace DistanceCounts.GaussianNormalOrder

open Finset Filter GaussianMoments GaussianCutoff
open scoped Classical Topology

/-- All split primes that can divide the norm of a vector in the radius-R population. -/
def allPrimes (R : ℝ) : Finset ℕ :=
  (range (⌊R ^ 2⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 4 = 1)

/-- The actual split prime divisors of a vector's norm. -/
def normPrimes (z : GaussianInt) : Finset ℕ :=
  z.norm.natAbs.primeFactors.filter (fun p => p % 4 = 1)

lemma allPrimes_spec (R : ℝ) : ∀ p ∈ allPrimes R, p.Prime ∧ p % 4 = 1 := by
  intro p hp
  exact (mem_filter.mp hp).2

lemma natNorm_ne_zero {z : GaussianInt} (hz : z ≠ 0) : z.norm.natAbs ≠ 0 := by
  simpa only [Ne, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero] using hz

lemma normPrimes_subset_all {R : ℝ} {z : GaussianInt}
    (hz : z ∈ GaussianMass.representatives (R ^ 2)) : normPrimes z ⊆ allPrimes R := by
  obtain ⟨hz0, hnR⟩ := (GaussianMass.mem_representatives (sq_nonneg R) z).mp hz
  have hn0 := natNorm_ne_zero hz0
  have hn : z.norm.natAbs ≤ ⌊R ^ 2⌋₊ := (Nat.le_floor_iff (sq_nonneg R)).mpr hnR
  intro p hp
  obtain ⟨hpS, hp4⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv := Nat.dvd_of_mem_primeFactors hpS
  have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdiv
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, hp4⟩

lemma omega_eq_small_normPrimes (R : ℝ) {z : GaussianInt} (hz : z ≠ 0) :
    splitOmega (smallPrimes R) z =
      ((normPrimes z).filter (fun p => p ≤ cutoff R)).card := by
  have hn0 := natNorm_ne_zero hz
  unfold splitOmega
  congr 1
  ext p
  simp only [smallPrimes, normPrimes, mem_filter, mem_range, Nat.lt_succ_iff,
    Nat.mem_primeFactors]
  tauto

lemma normPrimes_card_bounds {R : ℝ} (hR : 1 < R)
    (hM : R ^ (1 / 20 : ℝ) ≤ (cutoff R : ℝ)) {z : GaussianInt}
    (hz : z ∈ GaussianMass.representatives (R ^ 2)) :
    splitOmega (smallPrimes R) z ≤ (normPrimes z).card ∧
      (normPrimes z).card ≤ splitOmega (smallPrimes R) z + 40 := by
  obtain ⟨hz0, hnR⟩ := (GaussianMass.mem_representatives (sq_nonneg R) z).mp hz
  have hω := omega_eq_small_normPrimes R hz0
  have hpart : ((normPrimes z).filter (fun p => p ≤ cutoff R)).card +
      ((normPrimes z).filter (fun p => cutoff R < p)).card = (normPrimes z).card := by
    simpa only [not_le] using
      (card_filter_add_card_filter_not (s := normPrimes z) (fun p => p ≤ cutoff R))
  have hlarge : ((normPrimes z).filter (fun p => cutoff R < p)).card ≤ 40 := by
    simpa only [normPrimes, Finset.filter_filter] using
      RepresentationLog.large_splitPrimeFactors_card_le R hR z.norm.natAbs (cutoff R)
        (natNorm_ne_zero hz0) hnR hM
  omega

/-- The truncation loses at most forty distinct primes; all multiplicity loss
is dominated by the actual full excess statistic on the same population. -/
theorem logarithm_pointwise_error {R : ℝ} (hR : 1 < R)
    (hM : R ^ (1 / 20 : ℝ) ≤ (cutoff R : ℝ)) {z : GaussianInt}
    (hz : z ∈ GaussianMass.representatives (R ^ 2)) :
    |Real.log ((normCircle z.norm.natAbs).card : ℝ) -
      Real.log 2 * (splitOmega (smallPrimes R) z : ℝ)| ≤
        Real.log 4 + 40 * Real.log 2 +
          Real.log 2 * (GaussianExcess.excess (allPrimes R) z : ℝ) := by
  have hz0 := ((GaussianMass.mem_representatives (sq_nonneg R) z).mp hz).1
  have hcounts := normPrimes_card_bounds hR hM hz
  have hlog := RepresentationLog.normCircle_log_bounds_natNorm z hz0
  change Real.log 4 + Real.log 2 * ((normPrimes z).card : ℝ) ≤
      Real.log ((normCircle z.norm.natAbs).card : ℝ) ∧
    Real.log ((normCircle z.norm.natAbs).card : ℝ) ≤
      Real.log 4 + Real.log 2 *
        (((normPrimes z).card : ℝ) +
          ((∑ p ∈ normPrimes z, (z.norm.natAbs.factorization p - 1) : ℕ) : ℝ)) at hlog
  have hexcess : (∑ p ∈ normPrimes z, (z.norm.natAbs.factorization p - 1)) ≤
      GaussianExcess.excess (allPrimes R) z := by
    exact sum_le_sum_of_subset_of_nonneg (normPrimes_subset_all hz)
      (fun _ _ _ => Nat.zero_le _)
  have hlogTwo : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlo : Real.log 2 * (splitOmega (smallPrimes R) z : ℝ) ≤
      Real.log ((normCircle z.norm.natAbs).card : ℝ) := by
    have hc : (splitOmega (smallPrimes R) z : ℝ) ≤ (normPrimes z).card := by
      exact_mod_cast hcounts.1
    have hh := mul_le_mul_of_nonneg_left hc hlogTwo
    linarith [hlog.1]
  have hsum : ((normPrimes z).card : ℝ) +
      ((∑ p ∈ normPrimes z, (z.norm.natAbs.factorization p - 1) : ℕ) : ℝ) ≤
        (splitOmega (smallPrimes R) z : ℝ) + 40 +
          (GaussianExcess.excess (allPrimes R) z : ℝ) := by
    exact_mod_cast Nat.add_le_add hcounts.2 hexcess
  have hupper : Real.log ((normCircle z.norm.natAbs).card : ℝ) ≤
      Real.log 4 + Real.log 2 * ((splitOmega (smallPrimes R) z : ℝ) + 40 +
        (GaussianExcess.excess (allPrimes R) z : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hsum hlogTwo
    linarith [hlog.2]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  nlinarith

/-- Deterministic Markov bound for the actual repeated-factor statistic. -/
theorem excess_exceptional_card_upper (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p % 4 = 1) {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 < a) :
    (((GaussianMass.representatives (R ^ 2)).filter
      (fun z => a ≤ (GaussianExcess.excess T z : ℝ))).card : ℝ) ≤
        (108 * Real.pi) * R ^ 2 / a := by
  let B := (GaussianMass.representatives (R ^ 2)).filter
    (fun z => a ≤ (GaussianExcess.excess T z : ℝ))
  apply (le_div_iff₀ ha).mpr
  change (B.card : ℝ) * a ≤ _
  calc
    (B.card : ℝ) * a = ∑ _z ∈ B, a := by simp
    _ ≤ ∑ z ∈ B, (GaussianExcess.excess T z : ℝ) :=
      sum_le_sum (fun z hz => (mem_filter.mp hz).2)
    _ ≤ ∑ z ∈ GaussianMass.representatives (R ^ 2),
        (GaussianExcess.excess T z : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := GaussianExcess.excess_sum_le T hT hR

/-- Strict failure of the logarithmic normal-order window. -/
def logarithmBad (R ε : ℝ) : Finset GaussianInt :=
  (GaussianMass.representatives (R ^ 2)).filter (fun z =>
    ε * Real.log (Real.log R) <
      |Real.log ((normCircle z.norm.natAbs).card : ℝ) -
        Real.log 2 * Real.log (Real.log R)|)

/-- The two genuine exceptional populations used in the final comparison. -/
def exceptional (R k : ℝ) : Finset GaussianInt :=
  ((GaussianMass.representatives (R ^ 2)).filter (fun z =>
    k * Real.log (Real.log R) ≤ |(splitOmega (smallPrimes R) z : ℝ) -
      center (smallPrimes R)|)) ∪
  ((GaussianMass.representatives (R ^ 2)).filter (fun z =>
    k * Real.log (Real.log R) ≤ (GaussianExcess.excess (allPrimes R) z : ℝ)))

/-- This explicit upper bound tends to zero using the already proved
density-center and lattice-boundary limits. -/
def errorBound (R k : ℝ) : ℝ :=
  (Real.pi / k ^ 2) *
      (center (smallPrimes R) / Real.log (Real.log R)) *
      (Real.log (Real.log R))⁻¹ +
    ((64 * Real.pi + 4) / k ^ 2) *
      (((R + 1) * ((smallPrimes R).card : ℝ) ^ 2) / R ^ 2) *
      ((Real.log (Real.log R))⁻¹) ^ 2 +
    ((108 * Real.pi) / k) * (Real.log (Real.log R))⁻¹

lemma tendsto_errorBound (k : ℝ) :
    Tendsto (fun R : ℝ => errorBound R k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun R : ℝ => (Real.log (Real.log R))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp GaussianCutoff.tendsto_loglog
  have h1 := (GaussianCutoff.tendsto_center_div_loglog.mul hinv).const_mul
    (Real.pi / k ^ 2)
  have h2 := (GaussianCutoff.tendsto_boundary_error.mul (hinv.pow 2)).const_mul
    ((64 * Real.pi + 4) / k ^ 2)
  have h3 := hinv.const_mul ((108 * Real.pi) / k)
  simpa only [errorBound, mul_assoc, mul_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
    zero_add] using (h1.add h2).add h3

lemma exceptional_card_bound {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hlog : 0 < Real.log (Real.log R)) :
    ((exceptional R k).card : ℝ) / R ^ 2 ≤ errorBound R k := by
  have ha : 0 < k * Real.log (Real.log R) := mul_pos hk hlog
  have hT : ∀ p ∈ smallPrimes R, p.Prime ∧ p % 4 = 1 :=
    fun p hp => (mem_smallPrimes hp).2
  have hw := exceptional_card_upper (smallPrimes R) hT hR.le ha
  have he := excess_exceptional_card_upper (allPrimes R) (allPrimes_spec R) hR.le ha
  have hu : ((exceptional R k).card : ℝ) ≤
      (((GaussianMass.representatives (R ^ 2)).filter (fun z =>
        k * Real.log (Real.log R) ≤ |(splitOmega (smallPrimes R) z : ℝ) -
          center (smallPrimes R)|)).card : ℝ) +
      (((GaussianMass.representatives (R ^ 2)).filter (fun z =>
        k * Real.log (Real.log R) ≤ (GaussianExcess.excess (allPrimes R) z : ℝ))).card : ℝ) := by
    unfold exceptional
    exact_mod_cast card_union_le _ _
  have hh := div_le_div_of_nonneg_right (hu.trans (add_le_add hw he)) (sq_nonneg R)
  have heq :
      ((Real.pi * R ^ 2 * center (smallPrimes R) +
          (64 * Real.pi + 4) * (R + 1) * ((smallPrimes R).card : ℝ) ^ 2) /
          (k * Real.log (Real.log R)) ^ 2 +
        (108 * Real.pi) * R ^ 2 / (k * Real.log (Real.log R))) / R ^ 2 =
        errorBound R k := by
    unfold errorBound
    field_simp [ne_of_gt hR, ne_of_gt hk, ne_of_gt hlog]
  exact hh.trans_eq heq

lemma logarithmBad_subset_exceptional {R ε k : ℝ} (hR : 1 < R)
    (hM : R ^ (1 / 20 : ℝ) ≤ (cutoff R : ℝ))
    (hbudget : Real.log 4 + 40 * Real.log 2 +
      Real.log 2 * |center (smallPrimes R) - Real.log (Real.log R)| +
      2 * Real.log 2 * k * Real.log (Real.log R) ≤ ε * Real.log (Real.log R)) :
    logarithmBad R ε ⊆ exceptional R k := by
  intro z hz
  have hzP := (mem_filter.mp hz).1
  have hzbad := (mem_filter.mp hz).2
  by_contra hzex
  have hw : |(splitOmega (smallPrimes R) z : ℝ) - center (smallPrimes R)| <
      k * Real.log (Real.log R) := by
    apply lt_of_not_ge
    intro hw
    exact hzex (mem_union_left _ (mem_filter.mpr ⟨hzP, hw⟩))
  have he : (GaussianExcess.excess (allPrimes R) z : ℝ) <
      k * Real.log (Real.log R) := by
    apply lt_of_not_ge
    intro he
    exact hzex (mem_union_right _ (mem_filter.mpr ⟨hzP, he⟩))
  have hp := logarithm_pointwise_error hR hM hzP
  have hlogTwo : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have ht := abs_sub_le
    (Real.log ((normCircle z.norm.natAbs).card : ℝ))
    (Real.log 2 * (splitOmega (smallPrimes R) z : ℝ))
    (Real.log 2 * Real.log (Real.log R))
  have ht' := abs_sub_le (splitOmega (smallPrimes R) z : ℝ)
    (center (smallPrimes R)) (Real.log (Real.log R))
  have hm := mul_le_mul_of_nonneg_left ht' hlogTwo
  have hw' := mul_le_mul_of_nonneg_left hw.le hlogTwo
  have he' := mul_le_mul_of_nonneg_left he.le hlogTwo
  have habs : |Real.log 2 * (splitOmega (smallPrimes R) z : ℝ) -
      Real.log 2 * Real.log (Real.log R)| =
        Real.log 2 * |(splitOmega (smallPrimes R) z : ℝ) - Real.log (Real.log R)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hlogTwo]
  nlinarith

lemma tendsto_deterministic_error :
    Tendsto (fun R : ℝ =>
      (Real.log 4 + 40 * Real.log 2) / Real.log (Real.log R) +
        Real.log 2 * |center (smallPrimes R) / Real.log (Real.log R) - 1|)
      atTop (𝓝 0) := by
  have h1 := GaussianCutoff.tendsto_const_div_loglog (Real.log 4 + 40 * Real.log 2)
  have h2 := (GaussianCutoff.tendsto_center_div_loglog.sub
    (tendsto_const_nhds (x := (1 : ℝ)))).abs
  simpa only [sub_self, abs_zero, mul_zero, add_zero] using
    h1.add (h2.const_mul (Real.log 2))

/-- Outside o(R²) actual nonzero vectors, the logarithm of the norm-circle
cardinality is `(log 2 + o(1))*log(log R)`. -/
theorem tendsto_logarithmBad_card {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => ((logarithmBad R ε).card : ℝ) / R ^ 2)
      atTop (𝓝 0) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := ε / (4 * Real.log 2)
  have hk : 0 < k := by dsimp [k]; positivity
  have hsmall := tendsto_deterministic_error.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_errorBound k)
  · exact Eventually.of_forall fun R => div_nonneg (Nat.cast_nonneg _) (sq_nonneg R)
  · filter_upwards [hsmall, eventually_cutoff_bounds, eventually_gt_atTop (1 : ℝ),
      GaussianCutoff.tendsto_loglog.eventually (eventually_gt_atTop 0)] with
      R hsmall hM hR hlog
    have hscale :
        ((Real.log 4 + 40 * Real.log 2) / Real.log (Real.log R) +
          Real.log 2 * |center (smallPrimes R) / Real.log (Real.log R) - 1|) *
            Real.log (Real.log R) =
        Real.log 4 + 40 * Real.log 2 +
          Real.log 2 * |center (smallPrimes R) - Real.log (Real.log R)| := by
      have heq : center (smallPrimes R) / Real.log (Real.log R) - 1 =
          (center (smallPrimes R) - Real.log (Real.log R)) / Real.log (Real.log R) := by
        field_simp
      rw [heq, abs_div, abs_of_pos hlog]
      field_simp
    have hdet := mul_le_mul_of_nonneg_right hsmall.le hlog.le
    rw [hscale] at hdet
    have hkEq : 2 * Real.log 2 * k = ε / 2 := by
      dsimp [k]
      field_simp
      ring
    have hbudget : Real.log 4 + 40 * Real.log 2 +
        Real.log 2 * |center (smallPrimes R) - Real.log (Real.log R)| +
        2 * Real.log 2 * k * Real.log (Real.log R) ≤ ε * Real.log (Real.log R) := by
      rw [hkEq]
      nlinarith
    have hsub := logarithmBad_subset_exceptional hR hM.1 hbudget
    have hc : ((logarithmBad R ε).card : ℝ) ≤ (exceptional R k).card := by
      exact_mod_cast card_le_card hsub
    exact (div_le_div_of_nonneg_right hc (sq_nonneg R)).trans
      (exceptional_card_bound (lt_trans zero_lt_one hR) hk hlog)

/-- Failure of the exact power window in the point-weighted statement. -/
def normalBad (R ε : ℝ) : Finset GaussianInt :=
  (GaussianMass.representatives (R ^ 2)).filter (fun z =>
    ((normCircle z.norm.natAbs).card : ℝ) < (Real.log R) ^ (Real.log 2 - ε) ∨
      (Real.log R) ^ (Real.log 2 + ε) < ((normCircle z.norm.natAbs).card : ℝ))

lemma normalBad_subset_logarithmBad {R ε : ℝ} (hR : 1 < R) :
    normalBad R ε ⊆ logarithmBad R ε := by
  intro z hz
  obtain ⟨hzP, hzbad⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hzP, ?_⟩
  have hc : (0 : ℝ) < (normCircle z.norm.natAbs).card := by
    exact_mod_cast card_pos.mpr
      (show (normCircle z.norm.natAbs).Nonempty from ⟨z, self_mem_normCircle z⟩)
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have habs1 := le_abs_self
    (Real.log ((normCircle z.norm.natAbs).card : ℝ) - Real.log 2 * Real.log (Real.log R))
  have habs2 := neg_le_abs
    (Real.log ((normCircle z.norm.natAbs).card : ℝ) - Real.log 2 * Real.log (Real.log R))
  rcases hzbad with hlo | hhi
  · have hl := (Real.log_lt_log_iff hc (Real.rpow_pos_of_pos hlogR _)).mpr hlo
    rw [Real.log_rpow hlogR] at hl
    nlinarith
  · have hh := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hlogR _) hc).mpr hhi
    rw [Real.log_rpow hlogR] at hh
    nlinarith

/-- Point-weighted normal order, at every real radius, with the genuine
representation count and no external normal-order assumption. -/
theorem tendsto_normalBad_card {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => ((normalBad R ε).card : ℝ) / R ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_logarithmBad_card hε)
  · exact Eventually.of_forall fun R => div_nonneg (Nat.cast_nonneg _) (sq_nonneg R)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hc : ((normalBad R ε).card : ℝ) ≤ (logarithmBad R ε).card := by
      exact_mod_cast card_le_card (normalBad_subset_logarithmBad (ε := ε) hR)
    exact div_le_div_of_nonneg_right hc (sq_nonneg R)

end DistanceCounts.GaussianNormalOrder
end
end

-- Source: DistanceCounts/LowPalette.lean
section
noncomputable section

namespace DistanceCounts.LowPalette

open Finset Filter
open scoped Classical Topology

abbrev population (R : ℝ) := GaussianMass.representatives (R ^ 2)

def norms (R : ℝ) : Finset ℕ :=
  (population R).image (fun z => z.norm.natAbs)

/-- Norms of the actual vectors in one canonical Gaussian quotient class. -/
def normPalette {q : ℕ} (a : GaussianResidues.Residue q) (R : ℝ) : Finset ℕ :=
  ((population R).filter (fun z => GaussianNorm.residue q z = a)).image
    (fun z => z.norm.natAbs)

/-- Every class of the quotient, including the zero class. -/
def allResidues (q : ℕ) (hq : 0 < q) : Finset (GaussianResidues.Residue q) :=
  @Finset.univ _ (@Fintype.ofFinite _ (GaussianResidues.finite_residue q hq))

lemma mem_allResidues (q : ℕ) (hq : 0 < q) (a : GaussianResidues.Residue q) :
    a ∈ allResidues q hq := by
  letI : Fintype (GaussianResidues.Residue q) :=
    @Fintype.ofFinite _ (GaussianResidues.finite_residue q hq)
  exact Finset.mem_univ a

def aggregate (q : ℕ) (hq : 0 < q) (R : ℝ) : ℝ :=
  ∑ a ∈ allResidues q hq, ((normPalette a R).card : ℝ)

def circleResidues (q n : ℕ) : Finset (GaussianResidues.Residue q) :=
  (normCircle n).image (GaussianNorm.residue q)

lemma mem_norms_bounds {R : ℝ} {n : ℕ} (hn : n ∈ norms R) :
    0 < n ∧ (n : ℝ) ≤ R ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
  obtain ⟨hz0, hzR⟩ := (GaussianMass.mem_representatives (sq_nonneg R) z).mp hz
  exact ⟨Nat.pos_of_ne_zero (GaussianNormalOrder.natNorm_ne_zero hz0), hzR⟩

/-- A positive norm below the cutoff has its entire circle in the population. -/
theorem population_norm_fiber {R : ℝ} {n : ℕ} (hn : 0 < n)
    (hnR : (n : ℝ) ≤ R ^ 2) :
    (population R).filter (fun z => z.norm.natAbs = n) = normCircle n := by
  ext z
  rw [mem_filter, mem_normCircle]
  constructor
  · exact fun h => h.2
  · intro hz
    refine ⟨(GaussianMass.mem_representatives (sq_nonneg R) z).mpr ⟨?_, ?_⟩, hz⟩
    · exact ne_zero_of_mem_normCircle hn.ne' ((mem_normCircle n z).mpr hz)
    · simpa only [hz] using hnR

lemma population_norm_fiber_of_mem {R : ℝ} {n : ℕ} (hn : n ∈ norms R) :
    (population R).filter (fun z => z.norm.natAbs = n) = normCircle n :=
  population_norm_fiber (mem_norms_bounds hn).1 (mem_norms_bounds hn).2


lemma normPalette_eq_filter {q : ℕ} (a : GaussianResidues.Residue q) (R : ℝ) :
    normPalette a R = (norms R).filter (fun n => a ∈ circleResidues q n) := by
  ext n
  constructor
  · intro hn
    obtain ⟨z, hz, hzn⟩ := mem_image.mp hn
    obtain ⟨hzP, hza⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z, hzP, hzn⟩,
      mem_image.mpr ⟨z, (mem_normCircle n z).mpr hzn, hza⟩⟩
  · intro hn
    obtain ⟨hn, ha⟩ := mem_filter.mp hn
    obtain ⟨z, hz, hza⟩ := mem_image.mp ha
    have hzP : z ∈ population R := by
      have : z ∈ (population R).filter (fun z => z.norm.natAbs = n) := by
        rw [population_norm_fiber_of_mem hn]
        exact hz
      exact (mem_filter.mp this).1
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzP, hza⟩,
      (mem_normCircle n z).mp hz⟩

/-- Exact double counting of norm/residue incidences, not vectors. -/
theorem aggregate_eq_sum_circleResidues (q : ℕ) (hq : 0 < q) (R : ℝ) :
    aggregate q hq R = ∑ n ∈ norms R, ((circleResidues q n).card : ℝ) := by
  unfold aggregate
  simp only [normPalette_eq_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hsub : circleResidues q n ⊆ allResidues q hq :=
    fun a _ => mem_allResidues q hq a
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_filter]
  have heq : (allResidues q hq).filter (fun a => a ∈ circleResidues q n) =
      circleResidues q n := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [heq]

/-- Actual circle residues inject into the corresponding quotient norm fiber. -/
theorem circleResidues_card_le (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hfour : P.card ≤ 4) (n : ℕ) :
    (circleResidues (∏ p ∈ P, p) n).card ≤ 16 * (∏ p ∈ P, p) := by
  let q := ∏ p ∈ P, p
  have hq : 0 < q := prod_pos (fun p hp => (hprime p hp).pos)
  letI : Finite (GaussianResidues.Residue q) := GaussianResidues.finite_residue q hq
  let f : {a // a ∈ circleResidues q n} →
      {a : GaussianResidues.Residue q // GaussianResidues.norm q a = (n : ZMod q)} :=
    fun a => ⟨a.1, by
      obtain ⟨z, hz, hza⟩ := mem_image.mp a.2
      rw [← hza, GaussianResidues.norm_residue,
        (mem_normCircle_iff_norm n z).mp hz]
      simp⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hab' : a.1 = b.1 := congrArg
      (fun x : {a : GaussianResidues.Residue q //
        GaussianResidues.norm q a = (n : ZMod q)} => x.1) hab
    exact Subtype.ext hab'
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at hh
  exact hh.trans (GaussianResidues.card_norm_fiber_four_primes P hprime hfour _)

lemma sum_circle_card (R : ℝ) :
    ∑ n ∈ norms R, ((normCircle n).card : ℝ) = (population R).card := by
  have h := card_eq_sum_card_image (fun z : GaussianInt => z.norm.natAbs) (population R)
  change (population R).card = ∑ n ∈ norms R,
    ((population R).filter (fun z => z.norm.natAbs = n)).card at h
  rw [sum_congr rfl (fun n hn => congrArg Finset.card
    (population_norm_fiber_of_mem hn))] at h
  exact_mod_cast h.symm

/-- The error is point-weighted once: bad incidences are bounded by the
actual bad vectors, with no factor depending on the modulus. -/
theorem aggregate_le (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hfour : P.card ≤ 4) {R ε : ℝ} (hR : 1 < R) :
    aggregate (∏ p ∈ P, p) (prod_pos (fun p hp => (hprime p hp).pos)) R ≤
      (16 * ((∏ p ∈ P, p : ℕ) : ℝ) / (Real.log R) ^ (Real.log 2 - ε)) *
        (population R).card + (GaussianNormalOrder.normalBad R ε).card := by
  let q := ∏ p ∈ P, p
  let T := (Real.log R) ^ (Real.log 2 - ε)
  let B := GaussianNormalOrder.normalBad R ε
  have hT : 0 < T := Real.rpow_pos_of_pos (Real.log_pos hR) _
  have hK : 0 ≤ (16 * (q : ℝ) / T) := by positivity
  have hB : B ⊆ population R := filter_subset _ _
  have hBsum : ∑ n ∈ norms R,
      (((B.filter (fun z => z.norm.natAbs = n)).card) : ℝ) = B.card := by
    have h := card_eq_sum_card_fiberwise (f := fun z : GaussianInt => z.norm.natAbs)
      (s := B) (t := norms R) (fun z hz => mem_image_of_mem _ (hB hz))
    exact_mod_cast h.symm
  rw [aggregate_eq_sum_circleResidues]
  calc
    ∑ n ∈ norms R, ((circleResidues q n).card : ℝ) ≤
        ∑ n ∈ norms R, ((16 * (q : ℝ) / T) * (normCircle n).card +
          ((B.filter (fun z => z.norm.natAbs = n)).card : ℝ)) := by
      apply sum_le_sum
      intro n hn
      by_cases hgood : T ≤ ((normCircle n).card : ℝ)
      · have hc : ((circleResidues q n).card : ℝ) ≤ 16 * (q : ℝ) := by
          exact_mod_cast circleResidues_card_le P hprime hfour n
        have hscale := mul_le_mul_of_nonneg_left hgood hK
        have hcancel : (16 * (q : ℝ) / T) * T = 16 * (q : ℝ) :=
          div_mul_cancel₀ _ hT.ne'
        rw [hcancel] at hscale
        exact (hc.trans hscale).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · have hbad : ((normCircle n).card : ℝ) < T := lt_of_not_ge hgood
        have hf : B.filter (fun z => z.norm.natAbs = n) = normCircle n := by
          change (GaussianNormalOrder.normalBad R ε).filter
            (fun z => z.norm.natAbs = n) = normCircle n
          ext z
          rw [mem_filter, GaussianNormalOrder.normalBad, mem_filter,
            mem_normCircle]
          constructor
          · exact fun h => h.2
          · intro hzn
            have hzP : z ∈ population R := by
              have hz : z ∈ (population R).filter (fun z => z.norm.natAbs = n) := by
                rw [population_norm_fiber_of_mem hn]
                exact (mem_normCircle n z).mpr hzn
              exact (mem_filter.mp hz).1
            exact ⟨⟨hzP, Or.inl (by simpa only [hzn] using hbad)⟩, hzn⟩
        rw [hf]
        have hc : ((circleResidues q n).card : ℝ) ≤ (normCircle n).card := by
          exact_mod_cast card_image_le (f := GaussianNorm.residue q) (s := normCircle n)
        exact hc.trans (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg _)))
    _ = (16 * (q : ℝ) / T) * (population R).card + B.card := by
      rw [sum_add_distrib, ← mul_sum, sum_circle_card, hBsum]

/-- The original nonzero radius-R population has density pi. -/
theorem tendsto_population_card :
    Tendsto (fun R : ℝ => ((population R).card : ℝ) / R ^ 2) atTop (𝓝 Real.pi) := by
  let b : ℝ → ℝ := fun R => 4 * (Real.pi + 1) * (R⁻¹ + (R⁻¹) ^ 2)
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (hi.add (hi.pow 2)).const_mul (4 * (Real.pi + 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := Real.pi)).sub hb)
    (by simpa using (tendsto_const_nhds (x := Real.pi)).add hb)
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hc := GaussianMass.classBall_card_error (sq_nonneg R)
    rw [Real.sqrt_sq hR.le] at hc
    have hp : ((population R).card : ℝ) =
        4 * ((GaussianMass.classBall (R ^ 2)).card : ℝ) := by
      exact_mod_cast GaussianMass.representatives_card (sq_nonneg R)
    have hlo := (abs_le.mp hc).1
    have hhi := (abs_le.mp hc).2
    have hbR : b R * R ^ 2 = 4 * (Real.pi + 1) * (R + 1) := by
      dsimp [b]
      field_simp [hR.ne']
      <;> ring
    first
    | apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      rw [hp]
      nlinarith
    | apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
      rw [hp]
      nlinarith

/-- Explicit radius-only error; no modulus appears in the exceptional term. -/
def error (c R : ℝ) : ℝ :=
  16 * (Real.log R) ^ (-((Real.log 2 - c) / 2)) *
      (((population R).card : ℝ) / R ^ 2) +
    ((GaussianNormalOrder.normalBad R ((Real.log 2 - c) / 2)).card : ℝ) / R ^ 2

theorem tendsto_error {c : ℝ} (hc : c < Real.log 2) :
    Tendsto (error c) atTop (𝓝 0) := by
  unfold error
  have hε : 0 < (Real.log 2 - c) / 2 := by linarith
  have hp := (tendsto_rpow_neg_atTop hε).comp Real.tendsto_log_atTop
  have h := ((hp.const_mul 16).mul tendsto_population_card).add
    (GaussianNormalOrder.tendsto_normalBad_card hε)
  simpa only [Function.comp_def, mul_zero, zero_mul, zero_add] using h

/-- Uniform low-denominator transition. Inertness is unnecessary: the bound
holds for every product of at most four distinct primes, hence for inert ones. -/
theorem aggregate_div_sq_le_error {c R : ℝ} (hc : c < Real.log 2) (hR : 1 < R)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime) (hfour : P.card ≤ 4)
    (hq : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log R) ^ c) :
    aggregate (∏ p ∈ P, p) (prod_pos (fun p hp => (hprime p hp).pos)) R / R ^ 2 ≤
      error c R := by
  let ε := (Real.log 2 - c) / 2
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hT : 0 < (Real.log R) ^ (Real.log 2 - ε) := Real.rpow_pos_of_pos hlog _
  have hratio : (16 * ((∏ p ∈ P, p : ℕ) : ℝ)) /
      (Real.log R) ^ (Real.log 2 - ε) ≤ 16 * (Real.log R) ^ (-ε) := by
    calc
      _ ≤ (16 * (Real.log R) ^ c) / (Real.log R) ^ (Real.log 2 - ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) hT.le
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub hlog]
        congr 2
        dsimp [ε]
        ring
  have h := div_le_div_of_nonneg_right
    (aggregate_le P hprime hfour (ε := ε) hR) (sq_nonneg R)
  have hm := mul_le_mul_of_nonneg_right hratio
    (div_nonneg (Nat.cast_nonneg (population R).card) (sq_nonneg R))
  rw [add_div, mul_div_assoc] at h
  apply h.trans
  change (16 * ((∏ p ∈ P, p : ℕ) : ℝ) /
      (Real.log R) ^ (Real.log 2 - ε)) *
      (((population R).card : ℝ) / R ^ 2) +
      ((GaussianNormalOrder.normalBad R ε).card : ℝ) / R ^ 2 ≤
    16 * (Real.log R) ^ (-ε) * (((population R).card : ℝ) / R ^ 2) +
      ((GaussianNormalOrder.normalBad R ε).card : ℝ) / R ^ 2
  linarith only [hm]

theorem eventually_uniform_low {c : ℝ} (hc : c < Real.log 2) :
    ∀ᶠ R : ℝ in atTop, ∀ P : Finset ℕ,
      ∀ hprime : ∀ p ∈ P, p.Prime, P.card ≤ 4 →
      ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log R) ^ c →
      aggregate (∏ p ∈ P, p) (prod_pos (fun p hp => (hprime p hp).pos)) R / R ^ 2 ≤
        error c R := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  exact fun P hprime hfour hq => aggregate_div_sq_le_error hc hR P hprime hfour hq

end DistanceCounts.LowPalette
end
end

-- Source: DistanceCounts/PrimitiveNormPairs.lean
section
/-! Gcd-based primitive equal-norm pairs and their exact transverse congruences. -/

noncomputable section

namespace DistanceCounts.PrimitiveNormPairs

/-- Coprime equal-norm Gaussian integers are conjugate up to an actual unit. -/
theorem coprime_equal_norm_conjugate {v t : GaussianInt} (hv : v ≠ 0)
    (hcop : IsCoprime v t) (hn : v.norm = t.norm) :
    ∃ u : GaussianIntˣ, t = (u : GaussianInt) * star v := by
  have hd : v ∣ t * star t := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← hn, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨a, ha⟩ := hcop.dvd_of_dvd_mul_left hd
  have hvN : v.norm ≠ 0 := GaussianInt.norm_eq_zero.not.mpr hv
  have haN : a.norm = 1 := by
    have he := congrArg Zsqrtd.norm ha
    rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, ← hn] at he
    apply mul_left_cancel₀ hvN
    simpa only [mul_one] using he.symm
  have hau : IsUnit (star a) :=
    (Zsqrtd.norm_eq_one_iff.mp (show a.norm.natAbs = 1 by simp [haN])).star
  obtain ⟨u, hu⟩ := hau
  refine ⟨u, ?_⟩
  have he := congrArg star ha
  simpa only [star_star, star_mul, ← hu] using he

/-- The common factor is the actual gcd, and the primitive vector is its actual
Euclidean quotient. Coprimality with the conjugate is derived, not assumed. -/
theorem gcd_decomposition {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0)
    (hn : z.norm = w.norm) :
    ∃ (g v : GaussianInt) (u : GaussianIntˣ),
      g = EuclideanDomain.gcd z w ∧ v = z / EuclideanDomain.gcd z w ∧
      g ≠ 0 ∧ v ≠ 0 ∧ z = g * v ∧ w = g * (u : GaussianInt) * star v ∧
      IsCoprime v (star v) := by
  letI : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  let g := GCDMonoid.gcd z w
  let v := z / g
  let t := w / g
  have hg : g ≠ 0 := gcd_ne_zero_of_left hz
  have hv : v ≠ 0 := left_div_gcd_ne_zero hz
  have hzv : z = g * v :=
    (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left z w)).symm
  have hwt : w = g * t :=
    (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right z w)).symm
  have hcop : IsCoprime v t := isCoprime_div_gcd_div_gcd hw
  have hvt : v.norm = t.norm := by
    rw [hzv, hwt, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hn
    exact mul_left_cancel₀ (GaussianInt.norm_eq_zero.not.mpr hg) hn
  obtain ⟨u, hu⟩ := coprime_equal_norm_conjugate hv hcop hvt
  refine ⟨g, v, u, rfl, rfl, hg, hv, hzv, ?_, ?_⟩
  · rw [hwt, hu, mul_assoc]
  · apply hcop.of_isCoprime_of_dvd_right
    rw [hu]
    exact dvd_mul_left _ _

/-- Cancelling the gcd preserves the exact Gaussian congruence. Neither oddness
nor positivity is needed for cancellation itself. -/
theorem cancel_common_factor {q : ℕ} {z w g v : GaussianInt} {u : GaussianIntˣ}
    (hz : z = g * v) (hw : w = g * (u : GaussianInt) * star v)
    (hcop : IsCoprime (q : GaussianInt) g) (hd : (q : GaussianInt) ∣ z - w) :
    (q : GaussianInt) ∣ v - (u : GaussianInt) * star v := by
  apply hcop.dvd_of_dvd_mul_left
  simpa only [hz, hw, mul_sub, mul_assoc] using hd

/-- Exhaustive enumeration of the four actual Gaussian units. -/
theorem unit_values (u : GaussianIntˣ) :
    (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have h := (mem_normCircle_one_iff (u : GaussianInt)).mpr u.isUnit
  rw [normCircle_one] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

/-- The exact transverse coefficients, with no unit or rational factor dropped. -/
theorem transverse_differences (v : GaussianInt) :
    v - (⟨1, 0⟩ : GaussianInt) * star v = ⟨0, 2 * v.im⟩ ∧
    v - (⟨-1, 0⟩ : GaussianInt) * star v = ⟨2 * v.re, 0⟩ ∧
    v - (⟨0, 1⟩ : GaussianInt) * star v = ⟨v.re - v.im, -(v.re - v.im)⟩ ∧
    v - (⟨0, -1⟩ : GaussianInt) * star v = ⟨v.re + v.im, v.re + v.im⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

private theorem odd_dvd_two_mul_iff {q a : ℤ} (hq : Odd q) :
    q ∣ 2 * a ↔ q ∣ a := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hq
    have he : q * a - k * (2 * a) = a := by rw [hk]; ring
    rw [← he]
    exact dvd_sub (dvd_mul_right q a) (dvd_mul_of_dvd_right h k)
  · intro h
    exact dvd_mul_of_dvd_right h 2

private theorem rational_dvd_iff (q : ℕ) (v : GaussianInt) :
    (q : GaussianInt) ∣ v ↔ (q : ℤ) ∣ v.re ∧ (q : ℤ) ∣ v.im := by
  simpa only [Int.cast_natCast] using Zsqrtd.intCast_dvd (q : ℤ) v

/-- For odd rational moduli, the four congruences are equivalences. The axis
cases cancel precisely the factor two; the diagonal cases have coefficient one. -/
theorem transverse_congruences (q : ℕ) (hq : Odd q) (v : GaussianInt) :
    ((q : GaussianInt) ∣ v - (⟨1, 0⟩ : GaussianInt) * star v ↔ (q : ℤ) ∣ v.im) ∧
    ((q : GaussianInt) ∣ v - (⟨-1, 0⟩ : GaussianInt) * star v ↔ (q : ℤ) ∣ v.re) ∧
    ((q : GaussianInt) ∣ v - (⟨0, 1⟩ : GaussianInt) * star v ↔
      (q : ℤ) ∣ v.re - v.im) ∧
    ((q : GaussianInt) ∣ v - (⟨0, -1⟩ : GaussianInt) * star v ↔
      (q : ℤ) ∣ v.re + v.im) := by
  have hqZ : Odd (q : ℤ) := by
    obtain ⟨k, hk⟩ := hq
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := transverse_differences v
  rw [h₁, h₂, h₃, h₄]
  simp [rational_dvd_iff, odd_dvd_two_mul_iff hqZ]
  intro hd
  simpa only [neg_sub] using (dvd_neg.mpr hd)

/-- A nonidentity equal-norm collision forces a nonzero transverse coordinate
in the appropriate one of the four unit directions. -/
theorem nonzero_transverse {q : ℕ} (hq : Odd q) {v : GaussianInt} {u : GaussianIntˣ}
    (hd : (q : GaussianInt) ∣ v - (u : GaussianInt) * star v)
    (hne : v ≠ (u : GaussianInt) * star v) :
    ((q : ℤ) ∣ v.im ∧ v.im ≠ 0) ∨
    ((q : ℤ) ∣ v.re ∧ v.re ≠ 0) ∨
    ((q : ℤ) ∣ v.re - v.im ∧ v.re - v.im ≠ 0) ∨
    ((q : ℤ) ∣ v.re + v.im ∧ v.re + v.im ≠ 0) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := transverse_congruences q hq v
  rcases unit_values u with hu | hu | hu | hu
  · left
    refine ⟨h₁.mp (by simpa only [hu] using hd), ?_⟩
    intro h
    apply hne
    ext <;> simp [hu, h]
  · right; left
    refine ⟨h₂.mp (by simpa only [hu] using hd), ?_⟩
    intro h
    apply hne
    ext <;> simp [hu, h]
  · right; right; left
    refine ⟨h₃.mp (by simpa only [hu] using hd), ?_⟩
    intro h
    apply hne
    ext <;> simp [hu] <;> omega
  · right; right; right
    refine ⟨h₄.mp (by simpa only [hu] using hd), ?_⟩
    intro h
    apply hne
    ext <;> simp [hu] <;> omega

/-- The gcd decomposition together with the transverse conclusion, for a
positive odd modulus coprime to the actual common factor. -/
theorem collision_decomposition {q : ℕ} (_hq : 0 < q) (hqodd : Odd q)
    {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) (hn : z.norm = w.norm)
    (hne : w ≠ z) (hd : (q : GaussianInt) ∣ z - w)
    (hcop : IsCoprime (q : GaussianInt) (EuclideanDomain.gcd z w)) :
    ∃ (g v : GaussianInt) (u : GaussianIntˣ),
      g = EuclideanDomain.gcd z w ∧ v = z / EuclideanDomain.gcd z w ∧
      g ≠ 0 ∧ v ≠ 0 ∧ z = g * v ∧ w = g * (u : GaussianInt) * star v ∧
      IsCoprime v (star v) ∧
      (((q : ℤ) ∣ v.im ∧ v.im ≠ 0) ∨
       ((q : ℤ) ∣ v.re ∧ v.re ≠ 0) ∨
       ((q : ℤ) ∣ v.re - v.im ∧ v.re - v.im ≠ 0) ∨
       ((q : ℤ) ∣ v.re + v.im ∧ v.re + v.im ≠ 0)) := by
  obtain ⟨g, v, u, hgcd, hvdiv, hg, hv, hzv, hwv, hprim⟩ := gcd_decomposition hz hw hn
  refine ⟨g, v, u, hgcd, hvdiv, hg, hv, hzv, hwv, hprim, ?_⟩
  apply nonzero_transverse hqodd
  · exact cancel_common_factor hzv hwv (hgcd.symm ▸ hcop) hd
  · intro he
    apply hne
    calc
      w = g * ((u : GaussianInt) * star v) := by rw [hwv, mul_assoc]
      _ = g * v := by rw [← he]
      _ = z := hzv.symm


end DistanceCounts.PrimitiveNormPairs
end
end

-- Source: DistanceCounts/GaussianPrimeWeight.lean
section
/-! A Chebyshev bound for the logarithmic first moment of genuine Gaussian primes. -/

noncomputable section

namespace DistanceCounts.GaussianPrimeWeight

open Finset GaussianMass
open scoped Classical

/-- All prime associate classes, with no choice of sign or conjugate. -/
def primeClassesY (Y : ℝ) : Finset (Associates GaussianInt) :=
  (classBall Y).filter Prime

lemma mem_primeClassesY {Y : ℝ} (hY : 0 ≤ Y) (a : Associates GaussianInt) :
    a ∈ primeClassesY Y ↔ Prime a ∧ (classNorm a : ℝ) ≤ Y := by
  rw [primeClassesY, mem_filter, mem_classBall hY]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.ne_zero, h.2⟩, h.1⟩⟩

lemma classNorm_natCast (n : ℕ) :
    classNorm (Associates.mk (n : GaussianInt)) = n ^ 2 := by
  simp [classNorm_mk, Zsqrtd.norm_natCast, pow_two, Int.natAbs_mul]

/-- Primality detects a rational prime factor of a nonzero integer. -/
lemma prime_dvd_natCast_exists {a : Associates GaussianInt} (ha : Prime a)
    (n : ℕ) (hn : n ≠ 0) (hd : a ∣ Associates.mk (n : GaussianInt)) :
    ∃ p : ℕ, p.Prime ∧ a ∣ Associates.mk (p : GaussianInt) := by
  revert hn hd
  induction n using Nat.recOnMul with
  | zero => exact fun hn _ => (hn rfl).elim
  | one => exact fun _ hd => (ha.not_dvd_one (by simpa using hd)).elim
  | prime p hp => exact fun _ hd => ⟨p, hp, hd⟩
  | mul m n hm ih =>
      intro hn hd
      rw [Nat.cast_mul, ← Associates.mk_mul_mk] at hd
      rcases ha.dvd_or_dvd hd with hd | hd
      · exact hm (fun h => hn (by simp [h])) hd
      · exact ih (fun h => hn (by simp [h])) hd

/-- Every Gaussian prime lies over a rational prime: use the actual identity
`z * conjugate z = norm z`, rather than a prime-distribution hypothesis. -/
lemma prime_lies_over {a : Associates GaussianInt} (ha : Prime a) :
    ∃ p : ℕ, p.Prime ∧ a ∣ Associates.mk (p : GaussianInt) := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  apply prime_dvd_natCast_exists ha z.norm.natAbs
  · exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (classNorm_prime_two_le ha))
  · apply Associates.mk_dvd_mk.mpr
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _

/-- A divisor of a rational prime either has that prime as its norm or is the
entire rational prime class. The latter case includes inert primes. -/
lemma prime_over_classification {a : Associates GaussianInt} (ha : Prime a)
    {p : ℕ} (hp : p.Prime) (hd : a ∣ Associates.mk (p : GaussianInt)) :
    classNorm a = p ∨ a = Associates.mk (p : GaussianInt) := by
  obtain ⟨b, hb⟩ := hd
  by_cases hb1 : b = 1
  · exact Or.inr (by simpa [hb1] using hb.symm)
  · have ha1 : classNorm a ≠ 1 := fun h => ha.ne_one ((classNorm_eq_one a).mp h)
    have hb1' : classNorm b ≠ 1 := fun h => hb1 ((classNorm_eq_one b).mp h)
    have he : classNorm a * classNorm b = p ^ 2 := by
      rw [← classNorm_mul, ← hb, classNorm_natCast]
    exact Or.inl ((hp.mul_eq_prime_sq_iff ha1 hb1').mp he).1


/-- The prime-norm fiber is an image of the full norm circle, including both
conjugate unit orbits. Eight is a deliberately loose bound on its cardinality. -/
def primeNormClasses (p : ℕ) : Finset (Associates GaussianInt) :=
  (normCircle p).image Associates.mk

lemma mem_primeNormClasses (p : ℕ) (a : Associates GaussianInt) :
    a ∈ primeNormClasses p ↔ classNorm a = p := by
  constructor
  · rintro ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    exact (mem_normCircle p z).mp hz
  · intro ha
    obtain ⟨z, rfl⟩ := Associates.mk_surjective a
    exact mem_image.mpr ⟨z, (mem_normCircle p z).mpr ha, rfl⟩

lemma primeNormClasses_card_le_eight {p : ℕ} (hp : p.Prime) :
    (primeNormClasses p).card ≤ 8 :=
  (card_image_le).trans (normCircle_prime_card_le_eight hp)

/-- This cover includes the ramified class, both split classes, and the inert
class. It is allowed to contain a composite rational class in the split case. -/
def rationalPrimeCover (p : ℕ) : Finset (Associates GaussianInt) :=
  primeNormClasses p ∪ {Associates.mk (p : GaussianInt)}

lemma primeClassesY_subset_cover {Y : ℝ} (hY : 0 ≤ Y) :
    primeClassesY Y ⊆ (Nat.primesLE ⌊Y⌋₊).biUnion rationalPrimeCover := by
  intro a ha
  obtain ⟨hap, haY⟩ := (mem_primeClassesY hY a).mp ha
  obtain ⟨p, hp, hd⟩ := prime_lies_over hap
  obtain hn | he := prime_over_classification hap hp hd
  · apply mem_biUnion.mpr
    refine ⟨p, Nat.mem_primesLE.mpr ⟨?_, hp⟩, mem_union.mpr (Or.inl ?_)⟩
    · apply (Nat.le_floor_iff hY).mpr
      simpa [hn] using haY
    · exact (mem_primeNormClasses p a).mpr hn
  · subst a
    apply mem_biUnion.mpr
    refine ⟨p, Nat.mem_primesLE.mpr ⟨?_, hp⟩, mem_union.mpr (Or.inr (mem_singleton_self _))⟩
    apply (Nat.le_floor_iff hY).mpr
    have hpp : p ≤ p ^ 2 := by nlinarith [hp.two_le]
    exact (by exact_mod_cast hpp : (p : ℝ) ≤ (p ^ 2 : ℕ)).trans
      (by simpa [classNorm_natCast] using haY)

def weight (a : Associates GaussianInt) : ℝ :=
  Real.log (classNorm a) / classNorm a

lemma weight_nonneg (a : Associates GaussianInt) : 0 ≤ weight a := by
  unfold weight
  by_cases h : classNorm a = 0
  · simp [h]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
      (Nat.cast_nonneg _)

private lemma weight_union_le (s t : Finset (Associates GaussianInt)) :
    (∑ a ∈ s ∪ t, weight a) ≤ (∑ a ∈ s, weight a) + ∑ a ∈ t, weight a := by
  have he := sum_union_inter (s₁ := s) (s₂ := t) (f := weight)
  have hn : 0 ≤ ∑ a ∈ s ∩ t, weight a := sum_nonneg (fun a _ => weight_nonneg a)
  linarith

private lemma weight_biUnion_le (s : Finset ℕ) :
    (∑ a ∈ s.biUnion rationalPrimeCover, weight a) ≤
      ∑ p ∈ s, ∑ a ∈ rationalPrimeCover p, weight a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [biUnion_insert, sum_insert hp]
      have hu := weight_union_le (rationalPrimeCover p) (s.biUnion rationalPrimeCover)
      linarith

lemma rationalPrimeCover_weight_le {p : ℕ} (hp : p.Prime) :
    (∑ a ∈ rationalPrimeCover p, weight a) ≤ 10 * (Real.log p / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hcircle : (∑ a ∈ primeNormClasses p, weight a) ≤ 8 * (Real.log p / p) := by
    calc
      _ = (primeNormClasses p).card * (Real.log p / p) := by
        rw [sum_congr rfl (fun a ha => show weight a = Real.log p / p by
          rw [weight, (mem_primeNormClasses p a).mp ha])]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast primeNormClasses_card_le_eight hp) (div_nonneg hl hp0.le)
  have hrat : weight (Associates.mk (p : GaussianInt)) ≤ 2 * (Real.log p / p) := by
    rw [weight, classNorm_natCast, Nat.cast_pow, Real.log_pow]
    have hpp : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    calc
      _ ≤ (2 * Real.log p) / p := div_le_div_of_nonneg_left (by positivity) hp0 hpp
      _ = _ := by ring
  have hcover := weight_union_le (primeNormClasses p) {Associates.mk (p : GaussianInt)}
  simp only [sum_singleton] at hcover
  unfold rationalPrimeCover
  linarith

/-- Discrete partial summation of the ordinary Chebyshev estimate. Only one
harmonic sum occurs, so the result is logarithmic, not squared-logarithmic. -/
lemma rationalPrime_weight_le {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log p / p) ≤
      (2 * Real.log 4) * (1 + Real.log Y) := by
  let n := ⌊Y⌋₊
  let c : ℕ → ℝ := fun i => if i.Prime then Real.log i else 0
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hn : 0 < n := Nat.floor_pos.mpr hY
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have htheta (k : ℕ) : (∑ i ∈ range (k + 1), c i) = Chebyshev.theta k := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    simp [Nat.primesLE, Nat.primesBelow_eq_filter_range, sum_filter, c]
  have hsum : (∑ p ∈ Nat.primesLE n, Real.log p / p) =
      ∑ i ∈ range (n + 1), (1 / (i : ℝ)) * c i := by
    simp only [Nat.primesLE, Nat.primesBelow_eq_filter_range, sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [c]
    split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  have hab : (∑ p ∈ Nat.primesLE n, Real.log p / p) =
      Chebyshev.theta n / n +
        ∑ i ∈ range n, Chebyshev.theta i / ((i : ℝ) * (i + 1)) := by
    rw [hsum]
    change (∑ i ∈ range (n + 1), (1 / (i : ℝ)) • c i) = _
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel, smul_eq_mul, htheta, Nat.cast_add, Nat.cast_one]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · ring
    · apply sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · simp [hi, Chebyshev.theta]
      · have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast hi
        have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hi0, hi1]
        <;> ring
  have hK : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hhead : Chebyshev.theta n / n ≤ Real.log 4 :=
    (div_le_iff₀ hn0).mpr (Chebyshev.theta_le_log4_mul_x hn0.le)
  have hterm (i : ℕ) : Chebyshev.theta i / ((i : ℝ) * (i + 1)) ≤
      Real.log 4 / (i + 1) := by
    by_cases hi : i = 0
    · simp [hi, hK]
    · have hi0 : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
      calc
        _ ≤ (Real.log 4 * i) / ((i : ℝ) * (i + 1)) :=
          div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x hi0.le) (by positivity)
        _ = _ := by
          have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
          field_simp [ne_of_gt hi0, hi1]
          <;> ring
  have hhar : (∑ i ∈ range n, Real.log 4 / ((i : ℝ) + 1)) =
      Real.log 4 * (harmonic n : ℝ) := by
    simp [harmonic, div_eq_mul_inv, mul_sum]
  calc
    _ = Chebyshev.theta n / n +
        ∑ i ∈ range n, Chebyshev.theta i / ((i : ℝ) * (i + 1)) := hab
    _ ≤ Real.log 4 + ∑ i ∈ range n, Real.log 4 / (i + 1) :=
      add_le_add hhead (sum_le_sum (fun i _ => hterm i))
    _ = Real.log 4 * (1 + (harmonic n : ℝ)) := by rw [hhar]; ring
    _ ≤ Real.log 4 * (1 + (1 + Real.log Y)) :=
      mul_le_mul_of_nonneg_left (by
        dsimp [n]
        linarith [harmonic_floor_le_one_add_log Y hY]) hK
    _ ≤ _ := by nlinarith [mul_nonneg hK (Real.log_nonneg hY)]

/-- Uniform logarithmic Gaussian-prime weight, with an absolute explicit
constant. No congruence-class prime theorem is used. -/
theorem primeClassesY_weight_le {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ a ∈ primeClassesY Y, Real.log (classNorm a) / classNorm a) ≤
      (20 * Real.log 4) * (1 + Real.log Y) := by
  change (∑ a ∈ primeClassesY Y, weight a) ≤ _
  calc
    _ ≤ ∑ a ∈ (Nat.primesLE ⌊Y⌋₊).biUnion rationalPrimeCover, weight a :=
      sum_le_sum_of_subset_of_nonneg (primeClassesY_subset_cover (zero_le_one.trans hY))
        (fun a _ _ => weight_nonneg a)
    _ ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, ∑ a ∈ rationalPrimeCover p, weight a :=
      weight_biUnion_le _
    _ ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, 10 * (Real.log p / p) :=
      sum_le_sum (fun p hp => rationalPrimeCover_weight_le (Nat.mem_primesLE.mp hp).2)
    _ = 10 * ∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log p / p := by rw [mul_sum]
    _ ≤ 10 * ((2 * Real.log 4) * (1 + Real.log Y)) :=
      mul_le_mul_of_nonneg_left (rationalPrime_weight_le hY) (by norm_num)
    _ = _ := by ring


end DistanceCounts.GaussianPrimeWeight
end
end

-- Source: DistanceCounts/GaussianMassGrowth.lean
section
/-! Logarithmic mass growth for the actual nonzero Gaussian associate classes. -/

namespace DistanceCounts.GaussianMass

open Finset UniqueFactorizationMonoid
open scoped Classical

lemma reciprocalMass_nonneg (D : ℝ) : 0 ≤ reciprocalMass D := by
  exact sum_nonneg fun _ _ => by positivity

lemma reciprocalMass_mono {D E : ℝ} (hD : 0 ≤ D) (hDE : D ≤ E) :
    reciprocalMass D ≤ reciprocalMass E := by
  exact sum_le_sum_of_subset_of_nonneg (classBall_mono hD hDE)
    (fun _ _ _ => by positivity)

lemma reciprocalMass_double {D : ℝ} (hD : 10000 ≤ D) :
    reciprocalMass D + 1 / 4 ≤ reciprocalMass (2 * D) := by
  have hD0 : 0 ≤ D := by linarith
  have hs : 100 ≤ Real.sqrt D :=
    (Real.le_sqrt (by norm_num) hD0).mpr (by norm_num; exact hD)
  have hs2 : Real.sqrt (2 * D) ≤ 2 * Real.sqrt D := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hD0]
  have herr : (Real.pi + 1) * (Real.sqrt (2 * D) + Real.sqrt D + 2) ≤
      20 * Real.sqrt D := by
    calc
      _ ≤ 5 * (3 * Real.sqrt D + 2) := by
        gcongr
        · linarith [Real.pi_lt_four]
        · linarith
      _ ≤ _ := by nlinarith
  have hmain : D / 2 ≤ (Real.pi / 4) * (2 * D - D) -
      (Real.pi + 1) * (Real.sqrt (2 * D) + Real.sqrt D + 2) := by
    have hpi : 3 * D ≤ Real.pi * D :=
      mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) hD0
    have hsq : 80 * Real.sqrt D ≤ D := by
      nlinarith [Real.sq_sqrt hD0, mul_nonneg (by linarith : 0 ≤ Real.sqrt D)
        (by linarith : 0 ≤ Real.sqrt D - 80)]
    nlinarith
  have hann : (1 / 4 : ℝ) ≤
      ∑ a ∈ classBall (2 * D) \ classBall D, 1 / (classNorm a : ℝ) := by
    have hpos : 0 < 2 * D := by linarith
    have h := annulus_reciprocal_lower hD0 (by linarith : D ≤ 2 * D) hpos
    exact (by
      apply (le_div_iff₀ hpos).mpr
      nlinarith : (1 / 4 : ℝ) ≤
        ((Real.pi / 4) * (2 * D - D) -
          (Real.pi + 1) * (Real.sqrt (2 * D) + Real.sqrt D + 2)) / (2 * D)).trans h
  have heq := sum_sdiff (f := fun a => 1 / (classNorm a : ℝ))
    (classBall_mono hD0 (show D ≤ 2 * D by linarith))
  change (∑ a ∈ classBall D, 1 / (classNorm a : ℝ)) + 1 / 4 ≤
    ∑ a ∈ classBall (2 * D), 1 / (classNorm a : ℝ)
  linarith

lemma reciprocalMass_dyadic (n : ℕ) :
    (n : ℝ) / 4 ≤ reciprocalMass (10000 * (2 : ℝ) ^ n) := by
  induction n with
  | zero => simpa using reciprocalMass_nonneg 10000
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hd := reciprocalMass_double (D := 10000 * (2 : ℝ) ^ n) (by nlinarith)
    have heq : 2 * (10000 * (2 : ℝ) ^ n) = 10000 * 2 ^ (n + 1) := by ring
    rw [heq] at hd
    push_cast
    linarith

lemma reciprocalMass_log_lower {D : ℝ} (hD : 10000 ≤ D) :
    (Real.log (D / 10000) / Real.log 2 - 1) / 4 ≤ reciprocalMass D := by
  have hDpos : 0 < D := by linarith
  have hratio : 1 ≤ D / 10000 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n := ⌊Real.log (D / 10000) / Real.log 2⌋₊
  have hn : (n : ℝ) ≤ Real.log (D / 10000) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hratio) hlog2.le)
  have hn' : Real.log (D / 10000) / Real.log 2 < (n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : (2 : ℝ) ^ n ≤ D / 10000 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog2).mp hn
  have hcut : 10000 * (2 : ℝ) ^ n ≤ D := by linarith
  have hm := (reciprocalMass_dyadic n).trans
    (reciprocalMass_mono (by positivity) hcut)
  linarith

/-- A uniform positive logarithmic lower bound, with explicit finite cutoff. -/
theorem reciprocalMass_log_growth :
    ∃ c D₀ : ℝ, 0 < c ∧ 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      c * Real.log D ≤ reciprocalMass D := by
  refine ⟨1 / (8 * Real.log 2), (20000 : ℝ) ^ 2, by positivity, by positivity, ?_⟩
  intro D hD
  have hDlarge : 10000 ≤ D := by nlinarith
  have hDpos : 0 < D := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : 2 * Real.log 20000 ≤ Real.log D := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 20000 ^ 2) hD
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have h20000 : Real.log (20000 : ℝ) = Real.log 10000 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (10000 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hbound := reciprocalMass_log_lower hDlarge
  rw [Real.log_div hDpos.ne' (by norm_num : (10000 : ℝ) ≠ 0)] at hbound
  have halg : 1 / (8 * Real.log 2) * Real.log D ≤
      ((Real.log D - Real.log 10000) / Real.log 2 - 1) / 4 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 8 * Real.log 2 by positivity)).mp
    field_simp
    nlinarith
  exact halg.trans hbound

lemma factors_reconstruct {a : Associates GaussianInt} (ha : a ≠ 0) :
    (∏ p ∈ primeSupport a, p ^ (normalizedFactors a).count p) = a := by
  rw [primeSupport, ← Finset.prod_multiset_count]
  exact associated_iff_eq.mp (prod_normalizedFactors ha)

lemma support_prod_dvd {a : Associates GaussianInt} (ha : a ≠ 0) :
    (∏ p ∈ primeSupport a, p) ∣ a := by
  conv_rhs => rw [← factors_reconstruct ha]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hcount : 0 < (normalizedFactors a).count p :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcount)
  rw [hk, pow_succ]
  exact dvd_mul_left p (p ^ k)

lemma support_prod_mem_squarefreeBall {D : ℝ} (hD : 0 ≤ D)
    {a : Associates GaussianInt} (ha : a ∈ classBall D) :
    (∏ p ∈ primeSupport a, p) ∈ squarefreeBall D := by
  obtain ⟨ha0, haD⟩ := (mem_classBall hD a).mp ha
  apply (mem_squarefreeBall hD _).mpr
  constructor
  · exact squarefree_prime_prod _ (fun _ hp => prime_of_mem_primeSupport hp)
  · have hn := classNorm_le_of_dvd ha0 (support_prod_dvd ha0)
    exact (by exact_mod_cast hn :
      (classNorm (∏ p ∈ primeSupport a, p) : ℝ) ≤ classNorm a).trans haD

lemma shifted_geometric_sum_le {x : ℝ} (hx : 1 < x) (M : ℕ) :
   (∑ k : Fin M, (1 / x) ^ (k.val + 1)) ≤ 1 / (x - 1) := by
 have hx0 : 0 < x := by linarith
 have hr : 0 ≤ 1 / x := by positivity
 have hr1 : 1 / x < 1 := (div_lt_one hx0).mpr hx
 have hg := hasSum_geometric_of_lt_one hr hr1
 have hs : (∑ k ∈ range M, (1 / x) ^ k) ≤ (1 - 1 / x)⁻¹ :=
   (hg.summable.sum_le_tsum (range M) (fun _ _ => pow_nonneg hr _)).trans_eq hg.tsum_eq
 rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 / x) ^ (k + 1)) M]
 calc
   (∑ k ∈ range M, (1 / x) ^ (k + 1)) =
       (1 / x) * ∑ k ∈ range M, (1 / x) ^ k := by
     rw [mul_sum]
     exact sum_congr rfl (fun _ _ => pow_succ' _ _)
   _ ≤ (1 / x) * (1 - 1 / x)⁻¹ := mul_le_mul_of_nonneg_left hs hr
   _ = 1 / (x - 1) := by
     have hx1 : x - 1 ≠ 0 := by linarith
     have hr0 : 1 - 1 / x ≠ 0 := by linarith
     field_simp

/-- Grouping integers by their radical, then summing each finite exponent box,
is bounded by the exact geometric Euler weight of that radical. -/
lemma support_fiber_mass_le {D : ℝ} (hD : 0 ≤ D)
   (S : Finset (Associates GaussianInt)) (hS : ∀ p ∈ S, Prime p) :
   (∑ a ∈ (classBall D).filter (fun a => primeSupport a = S),
     1 / (classNorm a : ℝ)) ≤ 1 / ∏ p ∈ S, ((classNorm p : ℝ) - 1) := by
 let F := (classBall D).filter (fun a => primeSupport a = S)
 let M := F.sup (fun a => (normalizedFactors a).card) + 1
 let code (a : F) (p : S) : Fin M :=
   ⟨(normalizedFactors a.val).count p.val - 1, by
     have hc := Multiset.count_le_card p.val (normalizedFactors a.val)
     have hs := Finset.le_sup (f := fun a => (normalizedFactors a).card) a.property
     dsimp [M]
     omega⟩
 have ha0 (a : F) : a.val ≠ 0 :=
   ((mem_classBall hD a.val).mp (mem_filter.mp a.property).1).1
 have hsupport (a : F) : primeSupport a.val = S :=
   (mem_filter.mp a.property).2
 have hexp (a : F) (p : S) :
     (code a p).val + 1 = (normalizedFactors a.val).count p.val := by
   have hp : p.val ∈ primeSupport a.val := (hsupport a).symm ▸ p.property
   have hc : 0 < (normalizedFactors a.val).count p.val :=
     Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
   dsimp [code]
   omega
 have hreconstruct (a : F) :
     (∏ p : S, p.val ^ ((code a p).val + 1)) = a.val := by
   simp_rw [hexp a]
   rw [Finset.prod_coe_sort S (fun p => p ^ (normalizedFactors a.val).count p)]
   simpa only [hsupport a] using factors_reconstruct (ha0 a)
 have hinj : Function.Injective code := by
   intro a b hab
   apply Subtype.ext
   rw [← hreconstruct a, ← hreconstruct b, hab]
 let weight (f : S → Fin M) : ℝ :=
   ∏ p : S, (1 / (classNorm p.val : ℝ)) ^ ((f p).val + 1)
 have hweight (a : F) : 1 / (classNorm a.val : ℝ) = weight (code a) := by
   let N : Associates GaussianInt →* ℕ :=
      { toFun := classNorm
        map_one' := classNorm_one
        map_mul' := classNorm_mul }
   have hn : classNorm a.val =
       ∏ p : S, classNorm p.val ^ ((code a p).val + 1) := by
     change N a.val = ∏ p : S, N p.val ^ ((code a p).val + 1)
     simpa only [map_prod, map_pow] using congrArg N (hreconstruct a).symm
   have hnr : (classNorm a.val : ℝ) =
       ∏ p : S, (classNorm p.val : ℝ) ^ ((code a p).val + 1) := by
     exact_mod_cast hn
   rw [hnr]
   simp only [weight, one_div, inv_pow, ← Finset.prod_inv_distrib]
 change (∑ a ∈ F, 1 / (classNorm a : ℝ)) ≤ _
 calc
   (∑ a ∈ F, 1 / (classNorm a : ℝ)) = ∑ a : F, weight (code a) := by
     rw [← Finset.sum_coe_sort F (fun a => 1 / (classNorm a : ℝ))]
     exact sum_congr rfl fun a _ => hweight a
   _ = ∑ f ∈ (univ : Finset F).image code, weight f :=
     (sum_image (fun _ _ _ _ h => hinj h)).symm
   _ ≤ ∑ f : S → Fin M, weight f :=
     sum_le_univ_sum_of_nonneg (fun f => prod_nonneg (fun _ _ => by positivity))
   _ = ∏ p : S, ∑ k : Fin M, (1 / (classNorm p.val : ℝ)) ^ (k.val + 1) :=
     (Fintype.prod_sum (fun (p : S) (k : Fin M) =>
       (1 / (classNorm p.val : ℝ)) ^ (k.val + 1))).symm
   _ ≤ ∏ p : S, 1 / ((classNorm p.val : ℝ) - 1) := by
     apply prod_le_prod
     · intro p _
       exact sum_nonneg fun _ _ => by positivity
     · intro p _
       apply shifted_geometric_sum_le
       have hp := classNorm_prime_two_le (hS p.val p.property)
       have hp' : (2 : ℝ) ≤ classNorm p.val := by exact_mod_cast hp
       linarith
   _ = 1 / ∏ p ∈ S, ((classNorm p : ℝ) - 1) := by
      simp only [one_div, Finset.prod_inv_distrib]
      rw [Finset.prod_coe_sort S (fun p => (classNorm p : ℝ) - 1)]

/-- The finite Euler product comparison is stronger than the squarefree-times-
square comparison: no reciprocal-square summability constant is needed. -/
theorem reciprocalMass_le_squarefreeMass {D : ℝ} (hD : 0 ≤ D) :
   reciprocalMass D ≤ squarefreeMass D := by
 have hmap : ∀ a ∈ classBall D,
     primeSupport a ∈ (squarefreeBall D).image primeSupport := by
   intro a ha
   refine mem_image.mpr ⟨∏ p ∈ primeSupport a, p,
     support_prod_mem_squarefreeBall hD ha, ?_⟩
   exact primeSupport_prime_prod _ (fun _ hp => prime_of_mem_primeSupport hp)
 calc
   reciprocalMass D =
       ∑ S ∈ (squarefreeBall D).image primeSupport,
         ∑ a ∈ (classBall D).filter (fun a => primeSupport a = S),
           1 / (classNorm a : ℝ) :=
     (sum_fiberwise_of_maps_to hmap _).symm
   _ ≤ ∑ S ∈ (squarefreeBall D).image primeSupport,
       1 / ∏ p ∈ S, ((classNorm p : ℝ) - 1) := by
     apply sum_le_sum
     intro S hS
     obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
     exact support_fiber_mass_le hD _ (fun _ hp => prime_of_mem_primeSupport hp)
   _ = squarefreeMass D := by
     rw [sum_image]
     · rfl
     · intro a ha b hb heq
       exact primeSupport_injective_squarefree (mem_filter.mp ha).2
         (mem_filter.mp hb).2 heq

/-- The Selberg denominator grows logarithmically for genuine Gaussian classes. -/
theorem squarefreeMass_log_growth :
   ∃ c D₀ : ℝ, 0 < c ∧ 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
     c * Real.log D ≤ squarefreeMass D := by
 obtain ⟨c, D₀, hc, hD₀, h⟩ := reciprocalMass_log_growth
 exact ⟨c, D₀, hc, hD₀, fun D hD =>
   (h D hD).trans (reciprocalMass_le_squarefreeMass (hD₀.le.trans hD))⟩

end DistanceCounts.GaussianMass
end

-- Source: DistanceCounts/GaussianSmoothPart.lean
section
/-! The actual Gaussian small-prime factor, its first moment, and the original
manuscript cutoffs. All populations consist of nonzero Gaussian vectors. -/

noncomputable section

namespace DistanceCounts.GaussianSmoothPart

open Finset Filter GaussianMass GaussianPrimeWeight
open scoped Classical Topology

/-- The finite multiplicity in the unique factorization of the actual class. -/
def valuation (p : Associates GaussianInt) (z : GaussianInt) : ℕ :=
  p.count (Associates.mk z).factors

/-- Both split conjugate classes and the ramified class retain their actual
multiplicities; this is a factor of `Associates.mk z`, not a norm surrogate. -/
def smallPartY (Y : ℝ) (z : GaussianInt) : Associates GaussianInt :=
  ∏ p ∈ primeClassesY Y, p ^ valuation p z

private def normHom : Associates GaussianInt →* ℕ where
  toFun := classNorm
  map_one' := classNorm_one
  map_mul' := classNorm_mul

lemma classNorm_pow (a : Associates GaussianInt) (k : ℕ) :
    classNorm (a ^ k) = classNorm a ^ k := normHom.map_pow a k

lemma prime_of_mem {Y : ℝ} {p : Associates GaussianInt}
    (hp : p ∈ primeClassesY Y) : Prime p := (mem_filter.mp hp).2

lemma smallPartY_ne_zero (Y : ℝ) (z : GaussianInt) : smallPartY Y z ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (prime_of_mem hp).ne_zero

lemma log_smallPartY_nonneg (Y : ℝ) (z : GaussianInt) :
    0 ≤ Real.log (classNorm (smallPartY Y z)) := by
  apply Real.log_nonneg
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    ((classNorm_eq_zero _).not.mpr (smallPartY_ne_zero Y z))

/-- The logarithm of the genuine product is exactly the weighted valuation sum. -/
theorem log_smallPartY (Y : ℝ) (z : GaussianInt) :
    Real.log (classNorm (smallPartY Y z)) =
      ∑ p ∈ primeClassesY Y, (valuation p z : ℝ) * Real.log (classNorm p) := by
  have hn : classNorm (smallPartY Y z) =
      ∏ p ∈ primeClassesY Y, classNorm p ^ valuation p z := by
    change normHom (∏ p ∈ primeClassesY Y, p ^ valuation p z) =
      ∏ p ∈ primeClassesY Y, normHom p ^ valuation p z
    simp only [map_prod, map_pow]
  rw [hn, Nat.cast_prod, Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast
      (ne_of_gt ((classNorm_pos p).mpr (prime_of_mem hp).ne_zero)))

lemma pow_dvd_iff_le_valuation {p : Associates GaussianInt} (hp : Prime p)
    {z : GaussianInt} (hz : z ≠ 0) (k : ℕ) :
    p ^ k ∣ Associates.mk z ↔ k ≤ valuation p z := by
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hz) hp.irreducible

/-- Exact finite layer cake, with any upper bound on the actual multiplicity. -/
lemma valuation_layer_cake {p : Associates GaussianInt} (hp : Prime p)
    {z : GaussianInt} (hz : z ≠ 0) {M : ℕ} (hM : valuation p z ≤ M) :
    (valuation p z : ℝ) =
      ∑ k ∈ range M, if p ^ (k + 1) ∣ Associates.mk z then (1 : ℝ) else 0 := by
  simp_rw [pow_dvd_iff_le_valuation hp hz]
  have he : (range M).filter (fun k => k + 1 ≤ valuation p z) =
      range (valuation p z) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he]
  simp

/-- Transfer an actual associate divisor back to its Gaussian ideal lattice. -/
lemma divisor_population_le {a : Associates GaussianInt} (ha : a ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (((representatives (R ^ 2)).filter (fun z => a ∣ Associates.mk z)).card : ℝ) ≤
      9 * Real.pi * R ^ 2 / classNorm a := by
  obtain ⟨d, rfl⟩ := Associates.mk_surjective a
  have hd : d ≠ 0 := Associates.mk_ne_zero.mp ha
  have he : (representatives (R ^ 2)).filter (fun z => Associates.mk d ∣ Associates.mk z) =
      (GaussianDivisibility.divisorDisk d R).erase 0 := by
    ext z
    simp only [representatives, Real.sqrt_sq hR, mem_filter, mem_erase,
      mem_gaussianDisk, GaussianDivisibility.mem_divisorDisk, Associates.mk_dvd_mk]
    tauto
  rw [he]
  exact GaussianDivisibility.divisorDisk_erase_zero_card_upper d hd hR

/-- Sum of the multiplicity of one genuine Gaussian prime over the disk. The
finite layer cake needs no truncation hypothesis on its prime powers. -/
theorem valuation_sum_le {p : Associates GaussianInt} (hp : Prime p)
    {R : ℝ} (hR : 0 ≤ R) :
    (∑ z ∈ representatives (R ^ 2), (valuation p z : ℝ)) ≤
      (18 * Real.pi) * R ^ 2 / classNorm p := by
  let A := representatives (R ^ 2)
  let M := A.sup (valuation p)
  have hN : (2 : ℝ) ≤ classNorm p := by exact_mod_cast classNorm_prime_two_le hp
  have hN0 : (0 : ℝ) < classNorm p := by linarith
  have hgeom : (∑ k ∈ range M, (1 / (classNorm p : ℝ)) ^ (k + 1)) ≤
      2 / classNorm p := by
    have hg := shifted_geometric_sum_le (x := (classNorm p : ℝ)) (by linarith) M
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (1 / (classNorm p : ℝ)) ^ (k + 1)) M] at hg
    apply hg.trans
    apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < classNorm p - 1) hN0).mpr
    linarith
  calc
    (∑ z ∈ A, (valuation p z : ℝ)) =
        ∑ z ∈ A, ∑ k ∈ range M,
          if p ^ (k + 1) ∣ Associates.mk z then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro z hz
      exact valuation_layer_cake hp ((mem_representatives (sq_nonneg R) z).mp hz).1
        (Finset.le_sup (f := valuation p) hz)
    _ = ∑ k ∈ range M,
        (((representatives (R ^ 2)).filter (fun z => p ^ (k + 1) ∣ Associates.mk z)).card : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, A]
    _ ≤ ∑ k ∈ range M, 9 * Real.pi * R ^ 2 / (classNorm p : ℝ) ^ (k + 1) := by
      apply sum_le_sum
      intro k _
      simpa only [classNorm_pow, Nat.cast_pow] using
        divisor_population_le (pow_ne_zero (k + 1) hp.ne_zero) hR
    _ = (9 * Real.pi * R ^ 2) *
        ∑ k ∈ range M, (1 / (classNorm p : ℝ)) ^ (k + 1) := by
      simp only [mul_sum, div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow]
    _ ≤ (9 * Real.pi * R ^ 2) * (2 / classNorm p) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

/-- Absolute first moment at every real radius, using the proved prime weight
bound rather than a smoothness or independence assumption. -/
theorem log_smallPartY_sum_le {R Y : ℝ} (hR : 0 ≤ R) (hY : 1 ≤ Y) :
    (∑ z ∈ representatives (R ^ 2), Real.log (classNorm (smallPartY Y z))) ≤
      (360 * Real.pi * Real.log 4) * R ^ 2 * (1 + Real.log Y) := by
  simp_rw [log_smallPartY]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ primeClassesY Y,
        (∑ z ∈ representatives (R ^ 2), (valuation p z : ℝ)) * Real.log (classNorm p) := by
      simp only [sum_mul]
    _ ≤ ∑ p ∈ primeClassesY Y,
        ((18 * Real.pi) * R ^ 2 / classNorm p) * Real.log (classNorm p) := by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right (valuation_sum_le (prime_of_mem hp) hR)
      apply Real.log_nonneg
      exact_mod_cast (le_trans (by decide : 1 ≤ 2)
        (classNorm_prime_two_le (prime_of_mem hp)))
    _ = ((18 * Real.pi) * R ^ 2) *
        ∑ p ∈ primeClassesY Y, Real.log (classNorm p) / classNorm p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ((18 * Real.pi) * R ^ 2) * ((20 * Real.log 4) * (1 + Real.log Y)) :=
      mul_le_mul_of_nonneg_left (primeClassesY_weight_le hY) (by positivity)
    _ = _ := by ring


/-- Vectors whose genuine small-prime factor is larger than `S`. -/
def exceptional (R Y S : ℝ) : Finset GaussianInt :=
  (representatives (R ^ 2)).filter (fun z => S < (classNorm (smallPartY Y z) : ℝ))

/-- Deterministic Markov inequality, before specializing either cutoff. -/
theorem exceptional_card_le {R Y S : ℝ} (hR : 0 ≤ R) (hY : 1 ≤ Y) (hS : 1 < S) :
    ((exceptional R Y S).card : ℝ) ≤
      (360 * Real.pi * Real.log 4) * R ^ 2 * (1 + Real.log Y) / Real.log S := by
  apply (le_div_iff₀ (Real.log_pos hS)).mpr
  calc
    _ = ∑ _z ∈ exceptional R Y S, Real.log S := by simp
    _ ≤ ∑ z ∈ exceptional R Y S, Real.log (classNorm (smallPartY Y z)) := by
      apply sum_le_sum
      intro z hz
      exact (Real.log_lt_log (zero_lt_one.trans hS) (mem_filter.mp hz).2).le
    _ ≤ ∑ z ∈ representatives (R ^ 2), Real.log (classNorm (smallPartY Y z)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun z _ _ => log_smallPartY_nonneg Y z)
    _ ≤ _ := log_smallPartY_sum_le hR hY

/-- The manuscript's original small-prime scale, without changing its exponent. -/
def manuscriptY (R κ : ℝ) : ℝ := Real.exp ((Real.log R) ^ κ)

/-- The manuscript's original smooth-part cutoff. -/
def manuscriptS (R κ : ℝ) : ℝ := Real.exp ((Real.log R) ^ (2 * κ))

/-- Vanishing exceptional density through all real radii, at exactly
`Y = exp((log R)^κ)` and `S = exp((log R)^(2κ))`. -/
theorem tendsto_exceptional_card {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℝ =>
      ((exceptional R (manuscriptY R κ) (manuscriptS R κ)).card : ℝ) / R ^ 2)
      atTop (𝓝 0) := by
  let C : ℝ := 360 * Real.pi * Real.log 4
  let t : ℝ → ℝ := fun R => (Real.log R) ^ κ
  have ht : Tendsto t atTop atTop := (tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop
  have hi : Tendsto (fun R => (t R)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp ht
  have hb : Tendsto (fun R => C * ((t R)⁻¹ ^ 2 + (t R)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa using ((hi.pow 2).add hi).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun R => div_nonneg (Nat.cast_nonneg _) (sq_nonneg R)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans hR
    have hl : 0 < Real.log R := Real.log_pos hR
    have ht0 : 0 < t R := Real.rpow_pos_of_pos hl κ
    have hY : 1 ≤ manuscriptY R κ := Real.one_le_exp_iff.mpr ht0.le
    have hpower : (Real.log R) ^ (2 * κ) = (t R) ^ 2 := by
      rw [mul_comm (2 : ℝ) κ, Real.rpow_mul hl.le, Real.rpow_two]
    have hS : 1 < manuscriptS R κ := by
      apply Real.one_lt_exp_iff.mpr
      exact Real.rpow_pos_of_pos hl _
    have hc := exceptional_card_le hR0.le hY hS
    have hlogY : Real.log (manuscriptY R κ) = t R := Real.log_exp _
    have hlogS : Real.log (manuscriptS R κ) = (t R) ^ 2 := by
      rw [manuscriptS, Real.log_exp, hpower]
    rw [hlogY, hlogS] at hc
    calc
      _ ≤ (C * R ^ 2 * (1 + t R) / (t R) ^ 2) / R ^ 2 :=
        div_le_div_of_nonneg_right hc (sq_nonneg R)
      _ = C * ((t R)⁻¹ ^ 2 + (t R)⁻¹) := by
        field_simp [ne_of_gt hR0, ne_of_gt ht0]
        <;> ring

end DistanceCounts.GaussianSmoothPart
end
end

-- Source: DistanceCounts/SmallFlipLattice.lean
section
/-! Finite reciprocal estimates for the four small-flip lattice directions. -/

noncomputable section

namespace DistanceCounts.SmallFlipLattice

open GaussianDivisibility

private lemma sum_le_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (g : β → α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (h : A ⊆ B.image g) :
    ∑ x ∈ A, f x ≤ ∑ y ∈ B, f (g y) := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hf x)).trans
    (Finset.sum_image_le_of_nonneg (fun x _ => hf x))

private lemma sum_biUnion_upper {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (A : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I.biUnion A, f x ≤ ∑ i ∈ I, ∑ x ∈ A i, f x := by
  classical
  have h := sum_le_cover (I.biUnion A) (I.sigma A)
    (fun p => p.2) f hf (by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_image.mpr ⟨⟨i, x⟩, Finset.mem_sigma.mpr ⟨hi, hx⟩, rfl⟩)
  simpa only [Finset.sum_sigma] using h

/-- A telescoping majorant, valid even at the origin of the longitudinal axis. -/
lemma reciprocal_quadratic_majorant {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    1 / (a ^ 2 + b ^ 2) ≤ 4 * (1 / (a + b) - 1 / (a + b + 1)) := by
  have hb0 : 0 < b := by linarith
  have hab : 0 < a + b := by positivity
  have hab1 : 0 < a + b + 1 := by positivity
  have hd : 0 < a ^ 2 + b ^ 2 := by positivity
  have hpoly : (a + b) * (a + b + 1) ≤ 4 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b),
      mul_nonneg hab.le (by linarith : 0 ≤ a + b - 1)]
  have he : 4 * (1 / (a + b) - 1 / (a + b + 1)) =
      4 / ((a + b) * (a + b + 1)) := by
    field_simp [ne_of_gt hab, ne_of_gt hab1] <;> ring
  rw [he]
  exact (div_le_div_iff₀ hd (mul_pos hab hab1)).mpr (by simpa using hpoly)

private lemma sum_reciprocal_quadratic_nat (M : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∑ a ∈ Finset.range M, 1 / ((a : ℝ) ^ 2 + b ^ 2) ≤ 4 / b := by
  have ht : ∑ a ∈ Finset.range M,
      (1 / ((a : ℝ) + b) - 1 / ((a : ℝ) + b + 1)) =
      1 / b - 1 / ((M : ℝ) + b) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    _ ≤ ∑ a ∈ Finset.range M,
        4 * (1 / ((a : ℝ) + b) - 1 / ((a : ℝ) + b + 1)) :=
      Finset.sum_le_sum (fun a _ => reciprocal_quadratic_majorant (Nat.cast_nonneg a) hb)
    _ = 4 * (1 / b - 1 / ((M : ℝ) + b)) := by rw [← Finset.mul_sum, ht]
    _ ≤ 4 / b := by
      have : 0 ≤ 1 / ((M : ℝ) + b) := by positivity
      simp only [div_eq_mul_inv, one_mul] at *
      linarith

private def signed (e : Bool) (n : ℕ) : ℤ := if e then n else -(n : ℤ)

private lemma exists_signed (z : ℤ) : ∃ e, signed e z.natAbs = z := by
  by_cases hz : 0 ≤ z
  · exact ⟨true, by simpa [signed, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · exact ⟨false, by simp [signed, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hz)]⟩

private lemma signed_sq (e : Bool) (n : ℕ) : ((signed e n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
  cases e <;> simp [signed]

private def integerRange (M : ℕ) : Finset ℤ :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.range (M + 1)).image (fun p => signed p.1 p.2)

private lemma mem_integerRange {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    z ∈ integerRange M := by
  obtain ⟨e, he⟩ := exists_signed z
  exact Finset.mem_image.mpr ⟨(e, z.natAbs),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, he⟩

/-- The finite lattice-line bound. The longitudinal interval may be arbitrarily long. -/
lemma integer_line_reciprocal_upper (M : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∑ a ∈ integerRange M, 1 / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤
      8 / (b.natAbs : ℝ) := by
  have hb1 : (1 : ℝ) ≤ b.natAbs := by
    exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hb)
  have hbsq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by
    have h : (b.natAbs : ℤ) ^ 2 = b ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℝ)) h.symm
  have h := sum_le_cover (integerRange M)
    ((Finset.univ : Finset Bool) ×ˢ Finset.range (M + 1))
    (fun p => signed p.1 p.2)
    (fun a => 1 / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))
    (fun a => by positivity) (by intro x hx; exact hx)
  simp only [Finset.sum_product, signed_sq, hbsq] at h
  have hs := sum_reciprocal_quadratic_nat (M + 1) hb1
  simpa only [hbsq] using h.trans (show
    (∑ e : Bool, ∑ a ∈ Finset.range (M + 1),
      1 / ((a : ℝ) ^ 2 + (b.natAbs : ℝ) ^ 2)) ≤ 8 / (b.natAbs : ℝ) by
        simp only [Fintype.sum_bool]
        linarith [show (8 : ℝ) / b.natAbs = 2 * (4 / b.natAbs) by ring])

private def multiples (q K : ℕ) : Finset ℤ :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 K).image (fun p => signed p.1 (q * p.2))

private lemma mem_multiples {q K : ℕ} (hq : 1 ≤ q) {b : ℤ}
    (hb : b ≠ 0) (hqb : (q : ℤ) ∣ b) (hK : b.natAbs ≤ K) : b ∈ multiples q K := by
  obtain ⟨k, hk⟩ := hqb
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; exact hb hk
  have ha : b.natAbs = q * k.natAbs := by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hkK : k.natAbs ≤ K := by
    calc k.natAbs = 1 * k.natAbs := by simp
         _ ≤ q * k.natAbs := Nat.mul_le_mul_right _ hq
         _ ≤ K := ha ▸ hK
  obtain ⟨e, he⟩ := exists_signed b
  apply Finset.mem_image.mpr
  refine ⟨(e, k.natAbs), Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hk0, hkK⟩⟩, ?_⟩
  simpa only [← ha] using he

/-- A finite rectangular enlargement of the nonzero transverse multiples. -/
lemma reciprocal_rectangle_upper (q M K : ℕ) (hq : 1 ≤ q) :
    ∑ p ∈ integerRange M ×ˢ multiples q K,
      1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤
      16 / (q : ℝ) * (harmonic K : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [Finset.sum_product, Finset.sum_comm]
  calc
    _ ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 K,
        ∑ a ∈ integerRange M, 1 / ((a : ℝ) ^ 2 + (signed p.1 (q * p.2) : ℝ) ^ 2) := by
      apply sum_le_cover _ _ _ _ (fun b => Finset.sum_nonneg (fun a _ => by positivity))
      intro b hb
      exact hb
    _ ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 K,
        8 / ((q : ℝ) * (p.2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
      have hn : signed p.1 (q * p.2) ≠ 0 := by
        cases h : p.1 <;> simp [signed, h, Nat.ne_of_gt (show 0 < q by omega),
          Nat.ne_of_gt (show 0 < p.2 by omega)]
      have hs := integer_line_reciprocal_upper M hn
      cases he : p.1 <;> simpa [signed, he, Nat.cast_mul] using hs
    _ = 16 / (q : ℝ) * (harmonic K : ℝ) := by
      simp only [Finset.sum_product, Fintype.sum_bool]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      simp_rw [div_mul_eq_div_mul_one_div, one_div]
      simp only [← Finset.mul_sum]
      ring

/-- Longitudinal and transverse coordinates for the horizontal, vertical,
and the two diagonal directions, respectively. -/
def coordinates (i : Fin 4) (z : GaussianInt) : ℤ × ℤ :=
  ![(z.re, z.im), (z.im, z.re), (z.re + z.im, z.re - z.im),
    (z.re - z.im, z.re + z.im)] i

/-- Actual vectors; in particular the transverse coordinate zero is excluded. -/
def directionVectors (i : Fin 4) (q : ℕ) (S : ℝ) : Finset GaussianInt := by
  classical
  exact ((gaussianDisk 0 (Real.sqrt S)).erase 0).filter
    (fun z => (q : ℤ) ∣ (coordinates i z).2 ∧ (coordinates i z).2 ≠ 0)

/-- The union of all four genuine small-flip directions. -/
def smallFlipVectors (q : ℕ) (S : ℝ) : Finset GaussianInt := by
  classical
  exact Finset.univ.biUnion (fun i : Fin 4 => directionVectors i q S)

lemma mem_directionVectors (i : Fin 4) (q : ℕ) (S : ℝ) (z : GaussianInt) :
    z ∈ directionVectors i q S ↔ z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ Real.sqrt S ∧
      (q : ℤ) ∣ (coordinates i z).2 ∧ (coordinates i z).2 ≠ 0 := by
  classical
  simp [directionVectors, mem_gaussianDisk, and_assoc]

lemma mem_smallFlipVectors (q : ℕ) (S : ℝ) (z : GaussianInt) :
    z ∈ smallFlipVectors q S ↔ z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ Real.sqrt S ∧
      (((q : ℤ) ∣ z.im ∧ z.im ≠ 0) ∨ ((q : ℤ) ∣ z.re ∧ z.re ≠ 0) ∨
        ((q : ℤ) ∣ z.re - z.im ∧ z.re - z.im ≠ 0) ∨
        ((q : ℤ) ∣ z.re + z.im ∧ z.re + z.im ≠ 0)) := by
  classical
  simp only [smallFlipVectors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_directionVectors]
  simp [Fin.exists_fin_succ, coordinates, and_or_left, and_assoc]

private lemma coordinates_injective (i : Fin 4) : Function.Injective (coordinates i) := by
  intro z w h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  apply Zsqrtd.ext <;> fin_cases i <;> simp [coordinates] at ha hb ⊢ <;> omega

private lemma normMass_coordinates (z : GaussianInt) :
    normMass z = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
  have hn := congrArg (fun n : ℤ => (n : ℝ)) (GaussianInt.abs_natCast_norm z)
  simpa [normMass, Zsqrtd.norm, pow_two] using hn

private lemma coordinates_sq_upper (i : Fin 4) (z : GaussianInt) :
    ((coordinates i z).1 : ℝ) ^ 2 + ((coordinates i z).2 : ℝ) ^ 2 ≤ 2 * normMass z := by
  rw [normMass_coordinates]
  fin_cases i <;> simp [coordinates] <;> nlinarith [sq_nonneg (z.re : ℝ), sq_nonneg (z.im : ℝ)]

private lemma coordinates_abs_le {S : ℝ} (hS : 1 ≤ S) (i : Fin 4) (z : GaussianInt)
    (hz : ‖(z : ℂ)‖ ≤ Real.sqrt S) :
    ((coordinates i z).1.natAbs : ℝ) ≤ 2 * S ∧
      ((coordinates i z).2.natAbs : ℝ) ≤ 2 * S := by
  have hN : normMass z ≤ S := by
    rw [normMass_eq_sq_norm]
    have h := (sq_le_sq₀ (norm_nonneg (z : ℂ)) (Real.sqrt_nonneg S)).mpr hz
    simpa only [Real.sq_sqrt (show 0 ≤ S by linarith)] using h
  have hcoord := (coordinates_sq_upper i z).trans (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hsq (a : ℤ) : (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
    have h : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ℝ)) h
  have h₁ := Nat.cast_nonneg (α := ℝ) (coordinates i z).1.natAbs
  have h₂ := Nat.cast_nonneg (α := ℝ) (coordinates i z).2.natAbs
  rw [← hsq (coordinates i z).1, ← hsq (coordinates i z).2] at hcoord
  constructor <;> nlinarith [sq_nonneg ((coordinates i z).1.natAbs : ℝ),
    sq_nonneg ((coordinates i z).2.natAbs : ℝ),
    sq_nonneg (((coordinates i z).1.natAbs : ℝ) - 1),
    sq_nonneg (((coordinates i z).2.natAbs : ℝ) - 1)]

/-- Each of the four actual directions has reciprocal mass at most
`64 (1 + log S) / q`. The diagonal image is enlarged without any parity premise. -/
theorem directionVectors_reciprocal_upper (i : Fin 4) (q : ℕ) (hq : 1 ≤ q)
    {S : ℝ} (hS : 1 ≤ S) :
    ∑ z ∈ directionVectors i q S, 1 / normMass z ≤
      64 * (1 + Real.log S) / (q : ℝ) := by
  classical
  let M : ℕ := ⌊2 * S⌋₊
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmaps : (directionVectors i q S).image (coordinates i) ⊆
      integerRange M ×ˢ multiples q M := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hz0, hzR, hqz, hzt⟩ := (mem_directionVectors i q S z).mp hz
    obtain ⟨ha, hb⟩ := coordinates_abs_le hS i z hzR
    exact Finset.mem_product.mpr
      ⟨mem_integerRange (Nat.le_floor ha), mem_multiples hq hzt hqz (Nat.le_floor hb)⟩
  have hrec : ∑ z ∈ directionVectors i q S, 1 / normMass z ≤
      2 * (∑ p ∈ integerRange M ×ˢ multiples q M,
        1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    calc
      _ ≤ ∑ z ∈ directionVectors i q S,
          2 * (1 / (((coordinates i z).1 : ℝ) ^ 2 + ((coordinates i z).2 : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hz0, _, _, hzt⟩ := (mem_directionVectors i q S z).mp hz
        have hN : 0 < normMass z := lt_of_lt_of_le zero_lt_one (one_le_normMass hz0)
        have ht : (0 : ℝ) < ((coordinates i z).1 : ℝ) ^ 2 +
            ((coordinates i z).2 : ℝ) ^ 2 := by
          have hcast : ((coordinates i z).2 : ℝ) ≠ 0 := by exact_mod_cast hzt
          positivity
        have hh := coordinates_sq_upper i z
        rw [mul_one_div]
        exact (div_le_div_iff₀ hN ht).mpr (by simpa using hh)
      _ = 2 * (∑ p ∈ (directionVectors i q S).image (coordinates i),
          1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
        rw [Finset.sum_image (fun x _ y _ h => coordinates_injective i h), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun p _ _ => by positivity)) (by norm_num)
  have hh : (harmonic M : ℝ) ≤ 2 * (1 + Real.log S) := by
    have h := harmonic_floor_le_one_add_log (2 * S) (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlogS := Real.log_nonneg hS
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : S ≠ 0)] at h
    dsimp [M]
    linarith
  calc
    _ ≤ 2 * (16 / (q : ℝ) * (harmonic M : ℝ)) :=
      hrec.trans (mul_le_mul_of_nonneg_left (reciprocal_rectangle_upper q M M hq) (by norm_num))
    _ ≤ 2 * (16 / (q : ℝ) * (2 * (1 + Real.log S))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)
    _ = _ := by ring

/-- Quantitative reciprocal mass of the four-direction union, counting a vector once. -/
theorem smallFlipVectors_reciprocal_upper (q : ℕ) (hq : 1 ≤ q)
    {S : ℝ} (hS : 1 ≤ S) :
    ∑ z ∈ smallFlipVectors q S, 1 / normMass z ≤
      256 * (1 + Real.log S) / (q : ℝ) := by
  classical
  calc
    _ ≤ ∑ i : Fin 4, ∑ z ∈ directionVectors i q S, 1 / normMass z :=
      sum_biUnion_upper _ _ _ (fun z => by unfold normMass; positivity)
    _ ≤ ∑ _i : Fin 4, 64 * (1 + Real.log S) / (q : ℝ) :=
      Finset.sum_le_sum (fun i _ => directionVectors_reciprocal_upper i q hq hS)
    _ = _ := by simp; ring

/-- Actual nonzero Gaussian vectors in radius `R` divisible by a small-flip vector. -/
def smallFlipDivisibleVectors (q : ℕ) (S R : ℝ) : Finset GaussianInt := by
  classical
  exact (smallFlipVectors q S).biUnion (fun v => (divisorDisk v R).erase 0)

lemma mem_smallFlipDivisibleVectors (q : ℕ) (S R : ℝ) (z : GaussianInt) :
    z ∈ smallFlipDivisibleVectors q S R ↔ z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ R ∧
      ∃ v ∈ smallFlipVectors q S, v ∣ z := by
  classical
  simp only [smallFlipDivisibleVectors, Finset.mem_biUnion, Finset.mem_erase,
    mem_divisorDisk, dist_zero_right]
  aesop

/-- The small-flip union count; no independence or equidistribution input is used. -/
theorem smallFlipDivisibleVectors_card_upper (q : ℕ) (hq : 1 ≤ q)
    {S R : ℝ} (hS : 1 ≤ S) (hR : 0 ≤ R) :
    ((smallFlipDivisibleVectors q S R).card : ℝ) ≤
      (2304 * Real.pi) * R ^ 2 * (1 + Real.log S) / (q : ℝ) := by
  classical
  calc
    _ ≤ ∑ v ∈ smallFlipVectors q S, (((divisorDisk v R).erase 0).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := smallFlipVectors q S)
        (t := fun v => (divisorDisk v R).erase 0))
    _ ≤ ∑ v ∈ smallFlipVectors q S, 9 * Real.pi * R ^ 2 / normMass v := by
      apply Finset.sum_le_sum
      intro v hv
      exact divisorDisk_erase_zero_card_upper v ((mem_smallFlipVectors q S v).mp hv).1 hR
    _ = (9 * Real.pi * R ^ 2) * (∑ v ∈ smallFlipVectors q S, 1 / normMass v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ ≤ (9 * Real.pi * R ^ 2) * (256 * (1 + Real.log S) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (smallFlipVectors_reciprocal_upper q hq hS) (by positivity)
    _ = _ := by ring

end DistanceCounts.SmallFlipLattice
end
end

-- Source: DistanceCounts/GaussianMassExclusions.lean
section
/-! Removing finitely many genuine Gaussian prime classes from squarefree mass. -/

noncomputable section

namespace DistanceCounts.GaussianMass

open Finset
open scoped Classical

/-- Squarefree classes below the original norm cutoff avoiding the excluded primes. -/
def excludedBall (D : ℝ) (E : Finset (Associates GaussianInt)) :
    Finset (Associates GaussianInt) :=
  (squarefreeBall D).filter (fun a => Disjoint (primeSupport a) E)

/-- The actual reciprocal-phi mass, with no alteration of the Gaussian norm. -/
def excludedMass (D : ℝ) (E : Finset (Associates GaussianInt)) : ℝ :=
  ∑ a ∈ excludedBall D E, 1 / squarefreePhi a

/-- Delete the excluded prime classes from a squarefree support. -/
def exclusionRemainder (E : Finset (Associates GaussianInt))
    (a : Associates GaussianInt) : Associates GaussianInt :=
  ∏ p ∈ primeSupport a \ E, p

lemma primeSupport_exclusionRemainder (E : Finset (Associates GaussianInt))
    (a : Associates GaussianInt) :
    primeSupport (exclusionRemainder E a) = primeSupport a \ E := by
  apply primeSupport_prime_prod
  intro p hp
  exact prime_of_mem_primeSupport (mem_sdiff.mp hp).1

lemma squarefree_exclusionRemainder (E : Finset (Associates GaussianInt))
    (a : Associates GaussianInt) : Squarefree (exclusionRemainder E a) := by
  apply squarefree_prime_prod
  intro p hp
  exact prime_of_mem_primeSupport (mem_sdiff.mp hp).1

lemma exclusionRemainder_mem {D : ℝ} (hD : 0 ≤ D)
    (E : Finset (Associates GaussianInt)) {a : Associates GaussianInt}
    (ha : a ∈ squarefreeBall D) : exclusionRemainder E a ∈ excludedBall D E := by
  obtain ⟨haSq, haD⟩ := (mem_squarefreeBall hD a).mp ha
  apply mem_filter.mpr
  constructor
  · apply (mem_squarefreeBall hD _).mpr
    refine ⟨squarefree_exclusionRemainder E a, ?_⟩
    have hn : (classNorm (exclusionRemainder E a) : ℝ) ≤ classNorm a := by
      exact_mod_cast primeSupport_subset_norm_le haSq
        (show primeSupport a \ E ⊆ primeSupport a from sdiff_subset)
    exact hn.trans haD
  · rw [primeSupport_exclusionRemainder]
    exact disjoint_sdiff_self_left

/-- The retained class and the removed support reconstruct the original class. -/
lemma exclusion_reconstruct (E : Finset (Associates GaussianInt))
    {a : Associates GaussianInt} (ha : Squarefree a) :
    exclusionRemainder E a * (∏ p ∈ primeSupport a ∩ E, p) = a := by
  unfold exclusionRemainder
  rw [← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter, primeSupport_prod ha]

lemma exclusion_split_injective (E : Finset (Associates GaussianInt))
    {a b : Associates GaussianInt} (ha : Squarefree a) (hb : Squarefree b)
    (h : (exclusionRemainder E a, primeSupport a ∩ E) =
      (exclusionRemainder E b, primeSupport b ∩ E)) : a = b := by
  have hfirst : exclusionRemainder E a = exclusionRemainder E b :=
    congrArg Prod.fst h
  have hsecond : primeSupport a ∩ E = primeSupport b ∩ E :=
    congrArg Prod.snd h
  calc
    a = exclusionRemainder E a * (∏ p ∈ primeSupport a ∩ E, p) :=
      (exclusion_reconstruct E ha).symm
    _ = exclusionRemainder E b * (∏ p ∈ primeSupport b ∩ E, p) := by
      rw [hfirst, hsecond]
    _ = b := exclusion_reconstruct E hb

lemma squarefreePhi_exclusion_factor (E : Finset (Associates GaussianInt))
    (a : Associates GaussianInt) :
    squarefreePhi a = squarefreePhi (exclusionRemainder E a) *
      ∏ p ∈ primeSupport a ∩ E, ((classNorm p : ℝ) - 1) := by
  unfold squarefreePhi
  rw [primeSupport_exclusionRemainder,
    ← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

lemma reciprocalPhi_exclusion_factor (E : Finset (Associates GaussianInt))
    (a : Associates GaussianInt) :
    1 / squarefreePhi a = (1 / squarefreePhi (exclusionRemainder E a)) *
      ∏ p ∈ primeSupport a ∩ E, (1 / ((classNorm p : ℝ) - 1)) := by
  rw [squarefreePhi_exclusion_factor E a]
  simp only [one_div, mul_inv_rev, prod_inv_distrib]
  ring

/-- Expanding the finite Euler factor includes every possible removed support. -/
lemma exclusion_powerset_sum (E : Finset (Associates GaussianInt)) :
    (∑ T ∈ E.powerset, ∏ p ∈ T, (1 / ((classNorm p : ℝ) - 1))) =
      ∏ p ∈ E, (1 + 1 / ((classNorm p : ℝ) - 1)) := by
  simpa only [prod_const_one, mul_one, add_comm] using
    (prod_add (fun p : Associates GaussianInt => 1 / ((classNorm p : ℝ) - 1))
      (fun _ => (1 : ℝ)) E).symm

/-- Splitting supports injects the original mass into the retained classes times
all subsets of the excluded primes. Only the retained class keeps the cutoff. -/
theorem squarefreeMass_le_excludedMass_mul {D : ℝ} (hD : 1 ≤ D)
    (E : Finset (Associates GaussianInt)) (hE : ∀ p ∈ E, Prime p) :
    squarefreeMass D ≤ excludedMass D E *
      ∏ p ∈ E, (1 + 1 / ((classNorm p : ℝ) - 1)) := by
  let split : Associates GaussianInt →
      Associates GaussianInt × Finset (Associates GaussianInt) :=
    fun a => (exclusionRemainder E a, primeSupport a ∩ E)
  let weight : Associates GaussianInt × Finset (Associates GaussianInt) → ℝ :=
    fun x => (1 / squarefreePhi x.1) *
      ∏ p ∈ x.2, (1 / ((classNorm p : ℝ) - 1))
  have hsub : (squarefreeBall D).image split ⊆ (excludedBall D E).product E.powerset := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    apply mem_product.mpr
    exact ⟨exclusionRemainder_mem (by linarith) E ha,
      mem_powerset.mpr inter_subset_right⟩
  have hinj : ∀ a ∈ squarefreeBall D, ∀ b ∈ squarefreeBall D,
      split a = split b → a = b := by
    intro a ha b hb hab
    exact exclusion_split_injective E (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  have hnonneg : ∀ x ∈ (excludedBall D E).product E.powerset, 0 ≤ weight x := by
    intro x hx
    obtain ⟨_, hxE⟩ := mem_product.mp hx
    apply mul_nonneg (le_of_lt (one_div_pos.mpr (squarefreePhi_pos x.1)))
    apply prod_nonneg
    intro p hp
    have hn : (2 : ℝ) ≤ classNorm p := by
      exact_mod_cast classNorm_prime_two_le (hE p ((mem_powerset.mp hxE) hp))
    exact le_of_lt (one_div_pos.mpr (by linarith))
  calc
    squarefreeMass D = ∑ x ∈ (squarefreeBall D).image split, weight x := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro a _
      exact reciprocalPhi_exclusion_factor E a
    _ ≤ ∑ x ∈ (excludedBall D E).product E.powerset, weight x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
    _ = excludedMass D E *
        (∑ T ∈ E.powerset, ∏ p ∈ T, (1 / ((classNorm p : ℝ) - 1))) := by
      exact (Finset.sum_product (excludedBall D E) E.powerset weight).trans
        (Finset.sum_mul_sum (excludedBall D E) E.powerset
          (fun a : Associates GaussianInt => 1 / squarefreePhi a)
          (fun T : Finset (Associates GaussianInt) =>
            ∏ p ∈ T, (1 / ((classNorm p : ℝ) - 1)))).symm
    _ = _ := by rw [exclusion_powerset_sum]

lemma excludedMass_nonneg (D : ℝ) (E : Finset (Associates GaussianInt)) :
    0 ≤ excludedMass D E := by
  exact sum_nonneg (fun a _ => le_of_lt (one_div_pos.mpr (squarefreePhi_pos a)))

/-- Four Gaussian prime classes of norm at least nine cost at most `(9/8)^4`. -/
theorem exclusion_factor_le_four (E : Finset (Associates GaussianInt))
    (hcard : E.card ≤ 4) (hnorm : ∀ p ∈ E, 9 ≤ classNorm p) :
    (∏ p ∈ E, (1 + 1 / ((classNorm p : ℝ) - 1))) ≤ (9 / 8 : ℝ) ^ 4 := by
  calc
    _ ≤ ∏ _p ∈ E, (9 / 8 : ℝ) := by
      apply prod_le_prod
      · intro p hp
        have hn : (9 : ℝ) ≤ classNorm p := by exact_mod_cast hnorm p hp
        have hi : 0 ≤ 1 / ((classNorm p : ℝ) - 1) :=
          le_of_lt (one_div_pos.mpr (by linarith))
        linarith
      · intro p hp
        have hn : (9 : ℝ) ≤ classNorm p := by exact_mod_cast hnorm p hp
        have hi : 1 / ((classNorm p : ℝ) - 1) ≤ (1 / 8 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
    _ = (9 / 8 : ℝ) ^ E.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard


/-- A rational inert prime has genuine Gaussian norm `p²`, not `p`. -/
lemma classNorm_mk_natCast (p : ℕ) :
    classNorm (Associates.mk (p : GaussianInt)) = p ^ 2 := by
  simp [classNorm_mk, Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]

/-- Uniform exclusion for any finite set of at most four distinct inert primes. -/
theorem inert_exclusion_factor_le_four (P : Finset ℕ) (hcard : P.card ≤ 4)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    (∏ q ∈ P.image (fun p : ℕ => Associates.mk (p : GaussianInt)),
      (1 + 1 / ((classNorm q : ℝ) - 1))) ≤ (9 / 8 : ℝ) ^ 4 := by
  apply exclusion_factor_le_four
  · exact (Finset.card_image_le
      (s := P) (f := fun p : ℕ => Associates.mk (p : GaussianInt))).trans hcard
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := (Finset.mem_image
      (s := P) (f := fun p : ℕ => Associates.mk (p : GaussianInt))).mp hq
    rw [classNorm_mk_natCast]
    have hp3 := (hP p hp).2
    have hpmin : 3 ≤ p := by omega
    nlinarith

theorem squarefreeMass_le_inert_excludedMass_four {D : ℝ} (hD : 1 ≤ D)
    (P : Finset ℕ) (hcard : P.card ≤ 4)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    squarefreeMass D ≤
      excludedMass D (P.image (fun p : ℕ => Associates.mk (p : GaussianInt))) *
        (9 / 8 : ℝ) ^ 4 := by
  have hprime :
      ∀ q ∈ P.image (fun p : ℕ => Associates.mk (p : GaussianInt)), Prime q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := (Finset.mem_image
      (s := P) (f := fun p : ℕ => Associates.mk (p : GaussianInt))).mp hq
    exact Associates.prime_mk.mpr
      (@GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p ⟨(hP p hp).1⟩ (hP p hp).2)
  exact (squarefreeMass_le_excludedMass_mul hD _ hprime).trans
    (mul_le_mul_of_nonneg_left (inert_exclusion_factor_le_four P hcard hP)
      (excludedMass_nonneg D _))

end DistanceCounts.GaussianMass
end
end

-- Source: DistanceCounts/GaussianSieveFamily.lean
section
/-! Selberg weights indexed by genuine Gaussian prime classes, with actual lcm divisors. -/

noncomputable section

namespace DistanceCounts.GaussianSieveFamily

open Finset GaussianMass
open scoped Classical

/-- Distinct conjugate Gaussian primes remain distinct indices. -/
abbrev PrimeClass := {p : Associates GaussianInt // Prime p}

def primeNorm (p : PrimeClass) : ℝ := classNorm p.val

lemma primeNorm_two_le (p : PrimeClass) : 2 ≤ primeNorm p := by
  change (2 : ℝ) ≤ (classNorm p.val : ℝ)
  exact_mod_cast classNorm_prime_two_le p.property

/-- Lift the actual finite prime support, without adding any artificial primes. -/
def support (a : Associates GaussianInt) : Finset PrimeClass :=
  (primeSupport a).subtype Prime

lemma mem_support (a : Associates GaussianInt) (p : PrimeClass) :
    p ∈ support a ↔ p.val ∈ primeSupport a := Finset.mem_subtype

def underlying (S : Finset PrimeClass) : Finset (Associates GaussianInt) :=
  S.map (Function.Embedding.subtype Prime)

lemma underlying_support (a : Associates GaussianInt) :
    underlying (support a) = primeSupport a :=
  Finset.subtype_map_of_mem (fun _ hp => prime_of_mem_primeSupport hp)

lemma prime_underlying (S : Finset PrimeClass) : ∀ p ∈ underlying S, Prime p := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := mem_map.mp hp
  exact q.property

/-- The squarefree class attached to a finite set of genuine primes. -/
def classProduct (S : Finset PrimeClass) : Associates GaussianInt := ∏ p ∈ S, p.val

lemma classProduct_eq (S : Finset PrimeClass) :
    classProduct S = ∏ p ∈ underlying S, p := by
  simp [classProduct, underlying]

lemma squarefree_classProduct (S : Finset PrimeClass) : Squarefree (classProduct S) := by
  rw [classProduct_eq]
  exact squarefree_prime_prod _ (prime_underlying S)

lemma primeSupport_classProduct (S : Finset PrimeClass) :
    primeSupport (classProduct S) = underlying S := by
  rw [classProduct_eq]
  exact primeSupport_prime_prod _ (prime_underlying S)

lemma support_classProduct (S : Finset PrimeClass) : support (classProduct S) = S := by
  ext p
  rw [mem_support, primeSupport_classProduct]
  simp [underlying, p.property]

lemma classProduct_support {a : Associates GaussianInt} (ha : Squarefree a) :
    classProduct (support a) = a := by
  rw [classProduct_eq, underlying_support, primeSupport_prod ha]

lemma support_injective_squarefree {a b : Associates GaussianInt}
    (ha : Squarefree a) (hb : Squarefree b) (h : support a = support b) : a = b := by
  rw [← classProduct_support ha, ← classProduct_support hb, h]

lemma classProduct_injective : Function.Injective classProduct := by
  intro S T h
  simpa only [support_classProduct] using congrArg support h

lemma classProduct_norm (S : Finset PrimeClass) :
    (classNorm (classProduct S) : ℝ) = SieveWeights.norm primeNorm S := by
  rw [classProduct_eq, classNorm_prod, Nat.cast_prod]
  simp [underlying, SieveWeights.norm, primeNorm]

lemma support_phi (a : Associates GaussianInt) :
    SieveWeights.phi primeNorm (support a) = squarefreePhi a := by
  unfold SieveWeights.phi primeNorm support squarefreePhi
  exact prod_subtype_of_mem (fun p => (classNorm p : ℝ) - 1)
    (fun _ hp => prime_of_mem_primeSupport hp)

lemma underlying_mono {S T : Finset PrimeClass} (h : S ⊆ T) :
    underlying S ⊆ underlying T := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  exact mem_map.mpr ⟨q, h hq, rfl⟩

/-- The lower family is precisely the actual squarefree norm ball avoiding `E`. -/
def family (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    SieveWeights.DivisorFamily PrimeClass where
  members := (excludedBall D E).image support
  nonempty := by
    refine ⟨support 1, mem_image.mpr ⟨1, ?_, rfl⟩⟩
    apply mem_filter.mpr
    constructor
    · exact (mem_squarefreeBall (by linarith) 1).mpr
        ⟨squarefree_one, by simpa [classNorm_one] using hD⟩
    · simp [primeSupport]
  lower := by
    intro S T hT hST
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hT
    obtain ⟨haBall, haE⟩ := mem_filter.mp ha
    obtain ⟨haSq, haD⟩ := (mem_squarefreeBall (by linarith) a).mp haBall
    have hsub : underlying S ⊆ primeSupport a := by
      simpa only [underlying_support] using underlying_mono hST
    refine mem_image.mpr ⟨classProduct S, mem_filter.mpr ⟨?_, ?_⟩,
      support_classProduct S⟩
    · apply (mem_squarefreeBall (by linarith) _).mpr
      refine ⟨squarefree_classProduct S, ?_⟩
      have hn : (classNorm (classProduct S) : ℝ) ≤ classNorm a := by
        rw [classProduct_eq]
        exact_mod_cast primeSupport_subset_norm_le haSq hsub
      exact hn.trans haD
    · rw [primeSupport_classProduct]
      exact haE.mono_left hsub

lemma mem_family_iff (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt))
    (S : Finset PrimeClass) :
    S ∈ (family D hD E).members ↔ classProduct S ∈ excludedBall D E := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    have haSq : Squarefree a := (mem_filter.mp (mem_filter.mp ha).1).2
    simpa only [classProduct_support haSq] using ha
  · intro h
    exact mem_image.mpr ⟨classProduct S, h, support_classProduct S⟩

lemma family_mass (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    (family D hD E).mass primeNorm = excludedMass D E := by
  unfold SieveWeights.DivisorFamily.mass family
  rw [sum_image]
  · simp only [support_phi, excludedMass]
  · intro a ha b hb hab
    exact support_injective_squarefree
      (mem_filter.mp (mem_filter.mp ha).1).2
      (mem_filter.mp (mem_filter.mp hb).1).2 hab


/-- The actual normalized Selberg coefficients, zero off the norm-cutoff family. -/
def weight (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt))
    (S : Finset PrimeClass) : ℝ := (family D hD E).weight primeNorm S

lemma weight_empty (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    weight D hD E ∅ = 1 :=
  (family D hD E).weight_empty primeNorm primeNorm_two_le


/-- The denominator uses the union (lcm) of prime sets, not their product. -/
theorem quadratic_weight (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    (∑ S ∈ (family D hD E).members, ∑ T ∈ (family D hD E).members,
      weight D hD E S * weight D hD E T / SieveWeights.norm primeNorm (S ∪ T)) =
        1 / excludedMass D E := by
  rw [← family_mass D hD E]
  exact (family D hD E).quadratic_weight primeNorm primeNorm_two_le

lemma supported_norm_le (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt))
    {S : Finset PrimeClass} (hS : S ∈ (family D hD E).members) :
    SieveWeights.norm primeNorm S ≤ D := by
  have hm := (mem_family_iff D hD E S).mp hS
  rw [← classProduct_norm]
  exact ((mem_squarefreeBall (by linarith) _).mp (mem_filter.mp hm).1).2

lemma abs_weight_le (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt))
    {S : Finset PrimeClass} (hS : S ∈ (family D hD E).members) :
    |weight D hD E S| ≤ D :=
  ((family D hD E).abs_weight_le_norm primeNorm primeNorm_two_le S).trans
    (supported_norm_le D hD E hS)

lemma family_card_le (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    (family D hD E).members.card ≤ (classBall D).card := by
  exact (card_image_le).trans (card_le_card (fun _ ha =>
    (mem_filter.mp (mem_filter.mp ha).1).1))

lemma classBall_card_le_twelve {D : ℝ} (hD : 1 ≤ D) :
    ((classBall D).card : ℝ) ≤ 12 * D := by
  have hD0 : 0 ≤ D := by linarith
  have hc := (abs_le.mp (classBall_card_error hD0)).2
  have hs : Real.sqrt D ≤ D := by
    nlinarith [Real.sq_sqrt hD0, Real.sqrt_nonneg D]
  have hm : Real.pi / 4 * D ≤ D := by
    have := mul_le_mul_of_nonneg_right (show Real.pi / 4 ≤ 1 by
      linarith [Real.pi_lt_four]) hD0
    simpa using this
  have he : (Real.pi + 1) * (Real.sqrt D + 1) ≤ 5 * (2 * D) :=
    mul_le_mul (by linarith [Real.pi_lt_four]) (by linarith)
      (by positivity) (by norm_num)
  linarith

/-- A uniform total coefficient budget obtained from the genuine class count. -/
theorem sum_abs_weight_le (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    (∑ S ∈ (family D hD E).members, |weight D hD E S|) ≤ 12 * D ^ 2 := by
  have hc : ((family D hD E).members.card : ℝ) ≤ 12 * D :=
    (Nat.cast_le.mpr (family_card_le D hD E)).trans (classBall_card_le_twelve hD)
  calc
    _ ≤ ∑ _S ∈ (family D hD E).members, D :=
      sum_le_sum (fun _ hS => abs_weight_le D hD E hS)
    _ = ((family D hD E).members.card : ℝ) * D := by simp
    _ ≤ (12 * D) * D := mul_le_mul_of_nonneg_right hc (by linarith)
    _ = _ := by ring

/-- A representative of the actual associate product, chosen only at this bridge. -/
def representative (S : Finset PrimeClass) : GaussianInt :=
  Classical.choose (Associates.mk_surjective (classProduct S))

lemma mk_representative (S : Finset PrimeClass) :
    Associates.mk (representative S) = classProduct S :=
  Classical.choose_spec (Associates.mk_surjective (classProduct S))

lemma representative_ne_zero (S : Finset PrimeClass) : representative S ≠ 0 := by
  apply Associates.mk_ne_zero.mp
  rw [mk_representative]
  exact (squarefree_classProduct S).ne_zero


lemma representative_norm (S : Finset PrimeClass) :
    GaussianDivisibility.normMass (representative S) = SieveWeights.norm primeNorm S := by
  rw [← classProduct_norm, ← mk_representative, classNorm_mk]
  rfl

lemma classProduct_dvd_iff (S : Finset PrimeClass) (a : Associates GaussianInt) :
    classProduct S ∣ a ↔ ∀ p ∈ S, p.val ∣ a := by
  induction S using Finset.induction_on with
  | empty => simp [classProduct]
  | @insert p S hp ih =>
    have hs : Squarefree (p.val * classProduct S) := by
      simpa only [classProduct, prod_insert hp] using squarefree_classProduct (insert p S)
    have hrel := IsRelPrime.of_squarefree_mul hs
    rw [show classProduct (insert p S) = p.val * classProduct S by
      simp [classProduct, hp]]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact dvd_trans (dvd_mul_right _ _) h
      · exact (ih.mp (dvd_trans (dvd_mul_left _ _) h)) q hq
    · intro h
      exact hrel.mul_dvd (h p (mem_insert_self _ _))
        (ih.mpr (fun q hq => h q (mem_insert_of_mem hq)))

lemma representative_dvd_iff (S : Finset PrimeClass) (z : GaussianInt) :
    representative S ∣ z ↔ ∀ p ∈ S, p.val ∣ Associates.mk z := by
  rw [← Associates.mk_dvd_mk, mk_representative, classProduct_dvd_iff]

/-- Simultaneous divisibility is exactly the squarefree union, even with overlap. -/
theorem representative_union_dvd (S T : Finset PrimeClass) (z : GaussianInt) :
    representative (S ∪ T) ∣ z ↔ representative S ∣ z ∧ representative T ∣ z := by
  simp only [representative_dvd_iff, mem_union, or_imp, forall_and]


/-- The exact quadratic main term expressed with genuine Gaussian lcm norms. -/
theorem quadratic_representative (D : ℝ) (hD : 1 ≤ D)
    (E : Finset (Associates GaussianInt)) :
    (∑ S ∈ (family D hD E).members, ∑ T ∈ (family D hD E).members,
      weight D hD E S * weight D hD E T /
        GaussianDivisibility.normMass (representative (S ∪ T))) =
          1 / excludedMass D E := by
  simp only [representative_norm]
  exact quadratic_weight D hD E

end DistanceCounts.GaussianSieveFamily
end
end

-- Source: DistanceCounts/GaussianProgressions.lean
section
/-! Exact Gaussian congruence populations and coprime divisibility lattice counts. -/

noncomputable section

namespace DistanceCounts.GaussianProgressions

open GaussianDivisibility

/-- The actual closed disk restricted to one rational-modulus Gaussian congruence. -/
def progression (a : GaussianInt) (q : ℕ) (R : ℝ) : Finset GaussianInt := by
  classical
  exact (gaussianDisk 0 R).filter (fun z => (q : GaussianInt) ∣ z - a)

/-- The same progression with genuine Gaussian divisibility imposed. -/
def divisibleProgression (a : GaussianInt) (q : ℕ) (d : GaussianInt)
    (R : ℝ) : Finset GaussianInt := by
  classical
  exact (progression a q R).filter (fun z => d ∣ z)

lemma mem_progression (a z : GaussianInt) (q : ℕ) (R : ℝ) :
    z ∈ progression a q R ↔
      dist (z : ℂ) 0 ≤ R ∧ (q : GaussianInt) ∣ z - a := by
  classical
  simp [progression, mem_gaussianDisk]


/-- Bezout coefficients give an actual simultaneous residue, with no condition on `a`. -/
theorem exists_crt_residue (a m d : GaussianInt) (hmd : IsCoprime m d) :
    ∃ b : GaussianInt, m ∣ b - a ∧ d ∣ b := by
  obtain ⟨u, v, huv⟩ := hmd
  refine ⟨v * d * a, ?_, ?_⟩
  · refine ⟨-(u * a), ?_⟩
    calc
      v * d * a - a = ((u * m + v * d) - 1) * a + m * (-(u * a)) := by ring
      _ = m * (-(u * a)) := by rw [huv]; ring
  · exact ⟨v * a, by ring⟩

/-- Once a simultaneous residue is fixed, the two congruences are exactly one ideal coset. -/
lemma crt_dvd_iff (a b m d z : GaussianInt) (hmd : IsCoprime m d)
    (hb : m ∣ b - a) (hdb : d ∣ b) :
    (m ∣ z - a ∧ d ∣ z) ↔ m * d ∣ z - b := by
  constructor
  · rintro ⟨hza, hdz⟩
    apply hmd.mul_dvd
    · have he : z - b = (z - a) - (b - a) := by ring
      rw [he]
      exact dvd_sub hza hb
    · exact dvd_sub hdz hdb
  · intro hz
    have hmz : m ∣ z - b := dvd_trans (dvd_mul_right m d) hz
    have hdz : d ∣ z - b := dvd_trans (dvd_mul_left d m) hz
    constructor
    · have he : z - a = (z - b) + (b - a) := by ring
      rw [he]
      exact dvd_add hmz hb
    · have he : z = (z - b) + b := by ring
      rw [he]
      exact dvd_add hdz hdb

open scoped Classical in
/-- The CRT identity is an equality of finite sets, for every centre and every radius.
In particular the boundary is closed and zero is never silently discarded. -/
theorem disk_filter_eq_coset (a b m d : GaussianInt) (hm : m ≠ 0) (hd : d ≠ 0)
    (hmd : IsCoprime m d) (hb : m ∣ b - a) (hdb : d ∣ b)
    (c : ℂ) (R : ℝ) :
    ((gaussianDisk c R).filter (fun z => m ∣ z - a ∧ d ∣ z)) =
      gaussianCosetDisk b (m * d) c R := by
  classical
  ext z
  rw [Finset.mem_filter, mem_gaussianDisk,
    mem_gaussianCosetDisk _ _ _ (mul_ne_zero hm hd), crt_dvd_iff a b m d z hmd hb hdb]
  constructor
  · rintro ⟨hR, w, hw⟩
    refine ⟨⟨w, ?_⟩, hR⟩
    rw [← hw]
    ring
  · rintro ⟨⟨w, hw⟩, hR⟩
    refine ⟨hR, w, ?_⟩
    rw [← hw]
    ring

/-- Any Bezout residue identifies the actual filtered progression with its ideal lattice. -/
theorem divisibleProgression_eq_coset (a b : GaussianInt) (q : ℕ) (hq : 0 < q)
    (d : GaussianInt) (hd : d ≠ 0) (hqd : IsCoprime (q : GaussianInt) d)
    (hb : (q : GaussianInt) ∣ b - a) (hdb : d ∣ b) (R : ℝ) :
    divisibleProgression a q d R = gaussianCosetDisk b ((q : GaussianInt) * d) 0 R := by
  classical
  have hq0 : (q : GaussianInt) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simpa only [divisibleProgression, progression, Finset.filter_filter] using
    disk_filter_eq_coset a b (q : GaussianInt) d hq0 hd hqd hb hdb 0 R

/-- Both the residue and the finite-set CRT identity are constructed, not assumed. -/
theorem exists_divisibleProgression_eq_coset (a : GaussianInt) (q : ℕ) (hq : 0 < q)
    (d : GaussianInt) (hd : d ≠ 0) (hqd : IsCoprime (q : GaussianInt) d) (R : ℝ) :
    ∃ b : GaussianInt, (q : GaussianInt) ∣ b - a ∧ d ∣ b ∧
      divisibleProgression a q d R = gaussianCosetDisk b ((q : GaussianInt) * d) 0 R := by
  obtain ⟨b, hb, hdb⟩ := exists_crt_residue a (q : GaussianInt) d hqd
  exact ⟨b, hb, hdb, divisibleProgression_eq_coset a b q hq d hd hqd hb hdb R⟩

lemma complex_norm_natCast (q : ℕ) : ‖((q : GaussianInt) : ℂ)‖ = (q : ℝ) := by
  have h : ‖((q : GaussianInt) : ℂ)‖ ^ 2 = (q : ℝ) ^ 2 := by
    rw [← normMass_eq_sq_norm, normMass_natCast]
  nlinarith [norm_nonneg ((q : GaussianInt) : ℂ), Nat.cast_nonneg (α := ℝ) q]

/-- The quantitative CRT count at its exact lattice scale. -/
theorem divisibleProgression_card_error_scaled (a : GaussianInt) (q : ℕ) (hq : 0 < q)
    (d : GaussianInt) (hd : d ≠ 0) (hqd : IsCoprime (q : GaussianInt) d)
    {R : ℝ} (hR : 0 ≤ R) :
    |((divisibleProgression a q d R).card : ℝ) -
      Real.pi * R ^ 2 / ((q : ℝ) ^ 2 * normMass d)| ≤
      (4 * Real.pi) * (R / ((q : ℝ) * ‖(d : ℂ)‖) + 1) := by
  obtain ⟨b, hb, hdb, heq⟩ := exists_divisibleProgression_eq_coset a q hq d hd hqd R
  have hq0 : (q : GaussianInt) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have he := gaussianCosetDisk_card_error b ((q : GaussianInt) * d)
    (mul_ne_zero hq0 hd) 0 hR
  rw [← heq, GaussianInt.toComplex_mul, norm_mul, complex_norm_natCast] at he
  simpa only [normMass_eq_sq_norm, div_pow, mul_pow, mul_div_assoc] using he


/-- Uniformity in the nonzero divisor preserves the rational progression scale `R/q`. -/
theorem divisibleProgression_card_error (a : GaussianInt) (q : ℕ) (hq : 0 < q)
    (d : GaussianInt) (hd : d ≠ 0) (hqd : IsCoprime (q : GaussianInt) d)
    {R : ℝ} (hR : 0 ≤ R) :
    |((divisibleProgression a q d R).card : ℝ) -
      Real.pi * R ^ 2 / ((q : ℝ) ^ 2 * normMass d)| ≤
      (4 * Real.pi) * (R / (q : ℝ) + 1) := by
  apply (divisibleProgression_card_error_scaled a q hq d hd hqd hR).trans
  have hn := one_le_complex_norm hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hden : (q : ℝ) ≤ (q : ℝ) * ‖(d : ℂ)‖ := by nlinarith
  have hs : R / ((q : ℝ) * ‖(d : ℂ)‖) ≤ R / (q : ℝ) :=
    div_le_div_of_nonneg_left hR hqR hden
  exact mul_le_mul_of_nonneg_left
    (show R / ((q : ℝ) * ‖(d : ℂ)‖) + 1 ≤ R / (q : ℝ) + 1 by linarith)
    (by positivity)


end DistanceCounts.GaussianProgressions
end
end

-- Source: DistanceCounts/GaussianSieve.lean
section
/-! The finite Selberg upper bound for actual Gaussian primes in a congruence class. -/

noncomputable section

namespace DistanceCounts.GaussianSieve

open Finset GaussianMass GaussianSieveFamily GaussianDivisibility GaussianProgressions
open scoped Classical

/-- Exclude exactly the associate classes of the rational primes in the modulus. -/
def excludedClasses (P : Finset ℕ) : Finset (Associates GaussianInt) :=
  P.image (fun p : ℕ => Associates.mk (p : GaussianInt))

/-- All Gaussian prime elements in the actual progression, including every associate. -/
def primeProgression (a : GaussianInt) (q : ℕ) (R : ℝ) : Finset GaussianInt :=
  (progression a q R).filter Prime

lemma supported_disjoint (D : ℝ) (hD : 1 ≤ D)
    (E : Finset (Associates GaussianInt)) {S : Finset PrimeClass}
    (hS : S ∈ (family D hD E).members) : Disjoint (underlying S) E := by
  have h := (mem_filter.mp ((mem_family_iff D hD E S).mp hS)).2
  rwa [primeSupport_classProduct] at h

lemma representative_not_dvd_of_disjoint (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hinert : ∀ p ∈ P, p % 4 = 3)
    (S : Finset PrimeClass) (hS : Disjoint (underlying S) (excludedClasses P))
    {p : ℕ} (hp : p ∈ P) : ¬(p : GaussianInt) ∣ representative S := by
  intro hd
  have hpG : Prime (p : GaussianInt) :=
    @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p ⟨hprime p hp⟩ (hinert p hp)
  have hd' : Associates.mk (p : GaussianInt) ∣ classProduct S := by
    rw [← mk_representative]
    exact Associates.mk_dvd_mk.mpr hd
  have hm : Associates.mk (p : GaussianInt) ∈ underlying S := by
    rw [← primeSupport_classProduct]
    exact (mem_primeSupport (squarefree_classProduct S).ne_zero).mpr
      ⟨Associates.prime_mk.mpr hpG, hd'⟩
  exact Finset.disjoint_left.mp hS hm (mem_image.mpr ⟨p, hp, rfl⟩)

/-- Exclusion proves Bezout coprimality for the actual chosen Gaussian divisor. -/
lemma representative_coprime_of_disjoint (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hinert : ∀ p ∈ P, p % 4 = 3)
    (S : Finset PrimeClass) (hS : Disjoint (underlying S) (excludedClasses P)) :
    IsCoprime ((∏ p ∈ P, p : ℕ) : GaussianInt) (representative S) := by
  rw [Nat.cast_prod]
  apply IsCoprime.prod_left
  intro p hp
  have hpG : Prime (p : GaussianInt) :=
    @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p ⟨hprime p hp⟩ (hinert p hp)
  exact hpG.coprime_iff_not_dvd.mpr
    (representative_not_dvd_of_disjoint P hprime hinert S hS hp)


/-- Lcm divisors remain coprime, although their norms need not remain below `D`. -/
lemma supported_union_representative_coprime (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hinert : ∀ p ∈ P, p % 4 = 3)
    (D : ℝ) (hD : 1 ≤ D) {S T : Finset PrimeClass}
    (hS : S ∈ (family D hD (excludedClasses P)).members)
    (hT : T ∈ (family D hD (excludedClasses P)).members) :
    IsCoprime ((∏ p ∈ P, p : ℕ) : GaussianInt) (representative (S ∪ T)) := by
  apply representative_coprime_of_disjoint P hprime hinert
  apply Finset.disjoint_left.mpr
  intro p hp hpE
  obtain ⟨s, hs, rfl⟩ := mem_map.mp hp
  rcases mem_union.mp hs with hs | hs
  · exact Finset.disjoint_left.mp (supported_disjoint D hD _ hS)
      (mem_map.mpr ⟨s, hs, rfl⟩) hpE
  · exact Finset.disjoint_left.mp (supported_disjoint D hD _ hT)
      (mem_map.mpr ⟨s, hs, rfl⟩) hpE

/-- The Selberg score uses genuine element divisibility, not a surrogate indicator. -/
def sieveScore (D : ℝ) (hD : 1 ≤ D) (E : Finset (Associates GaussianInt))
    (z : GaussianInt) : ℝ :=
  ∑ S ∈ (family D hD E).members,
    if representative S ∣ z then weight D hD E S else 0

lemma supported_dvd_large_prime_iff (D : ℝ) (hD : 1 ≤ D)
    (E : Finset (Associates GaussianInt)) {S : Finset PrimeClass}
    (hS : S ∈ (family D hD E).members) {z : GaussianInt}
    (hz : Prime z) (hDz : D < normMass z) : representative S ∣ z ↔ S = ∅ := by
  constructor
  · intro hd
    rcases hz.irreducible.dvd_iff.mp hd with hu | ha
    · apply classProduct_injective
      rw [← mk_representative, Associates.mk_eq_one.mpr hu]
      simp [classProduct]
    · have hn : normMass z = normMass (representative S) := by
        unfold normMass
        exact_mod_cast congrArg Int.natAbs
          (Zsqrtd.norm_eq_of_associated (by norm_num) ha)
      have hbound := supported_norm_le D hD E hS
      rw [← representative_norm, ← hn] at hbound
      exact False.elim (not_lt_of_ge hbound hDz)
  · rintro rfl
    simp [representative_dvd_iff]

/-- Every prime beyond the cutoff has score exactly one. -/
theorem sieveScore_large_prime (D : ℝ) (hD : 1 ≤ D)
    (E : Finset (Associates GaussianInt)) {z : GaussianInt}
    (hz : Prime z) (hDz : D < normMass z) : sieveScore D hD E z = 1 := by
  unfold sieveScore
  have he : (∑ S ∈ (family D hD E).members,
      if representative S ∣ z then weight D hD E S else 0) =
      ∑ S ∈ (family D hD E).members, if S = ∅ then weight D hD E S else 0 := by
    apply sum_congr rfl
    intro S hS
    rw [supported_dvd_large_prime_iff D hD E hS hz hDz]
    by_cases heq : S = ∅ <;> simp only [heq, ite_true, ite_false]
  rw [he]
  simp [(family D hD E).empty_mem, weight_empty]

/-- Even the entire small norm ball, not just its primes, costs at most `9πD`. -/
lemma smallProgression_card_le (a : GaussianInt) (q : ℕ) (R D : ℝ) (hD : 1 ≤ D) :
    (((progression a q R).filter (fun z => normMass z ≤ D)).card : ℝ) ≤
      9 * Real.pi * D := by
  have hD0 : 0 ≤ D := by linarith
  have hsub : (progression a q R).filter (fun z => normMass z ≤ D) ⊆
      gaussianDisk 0 (Real.sqrt D) := by
    intro z hz
    apply (mem_gaussianDisk _ _ _).mpr
    have hn := (mem_filter.mp hz).2
    simpa only [dist_zero_right, gaussian_complex_norm, normMass] using Real.sqrt_le_sqrt hn
  have hc : (((progression a q R).filter (fun z => normMass z ≤ D)).card : ℝ) ≤
      ((gaussianDisk 0 (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hs : 1 ≤ Real.sqrt D := by
    nlinarith [Real.sq_sqrt hD0, Real.sqrt_nonneg D]
  have he := gaussianDisk_card_upper (0 : ℂ) (Real.sqrt_nonneg D)
  have hs2 : (Real.sqrt D + 2) ^ 2 ≤ 9 * D := by
    nlinarith [Real.sq_sqrt hD0]
  apply hc.trans (he.trans _)
  calc
    Real.pi * (Real.sqrt D + 2) ^ 2 ≤ Real.pi * (9 * D) :=
      mul_le_mul_of_nonneg_left hs2 Real.pi_nonneg
    _ = 9 * Real.pi * D := by ring

/-- Pointwise prime majorization, separating only the actual small norm population. -/
lemma primeProgression_card_le_score (a : GaussianInt) (q : ℕ) (R D : ℝ)
    (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    ((primeProgression a q R).card : ℝ) ≤ 9 * Real.pi * D +
      ∑ z ∈ progression a q R, sieveScore D hD E z ^ 2 := by
  have hpoint : ∀ z ∈ progression a q R,
      (if Prime z then (1 : ℝ) else 0) ≤
        (if normMass z ≤ D then (1 : ℝ) else 0) + sieveScore D hD E z ^ 2 := by
    intro z _
    by_cases hz : Prime z
    · by_cases hs : normMass z ≤ D
      · simp only [hz, hs, ite_true]
        nlinarith [sq_nonneg (sieveScore D hD E z)]
      · rw [sieveScore_large_prime D hD E hz (lt_of_not_ge hs)]
        simp [hz, hs]
    · simp only [hz, ite_false]
      split_ifs <;> nlinarith [sq_nonneg (sieveScore D hD E z)]
  have he := sum_le_sum hpoint
  have hsmall := smallProgression_card_le a q R D hD
  have hc : ((primeProgression a q R).card : ℝ) =
      ∑ z ∈ progression a q R, if Prime z then (1 : ℝ) else 0 := by
    simp [primeProgression, ← sum_filter]
  have hs : (((progression a q R).filter (fun z => normMass z ≤ D)).card : ℝ) =
      ∑ z ∈ progression a q R, if normMass z ≤ D then (1 : ℝ) else 0 := by
    simp [← sum_filter]
  rw [sum_add_distrib, ← hc, ← hs] at he
  linarith

/-- Exact expansion over the real progression into its genuine lcm count matrix. -/
theorem sieveScore_second_moment (a : GaussianInt) (q : ℕ) (R D : ℝ)
    (hD : 1 ≤ D) (E : Finset (Associates GaussianInt)) :
    (∑ z ∈ progression a q R, sieveScore D hD E z ^ 2) =
      ∑ S ∈ (family D hD E).members, ∑ T ∈ (family D hD E).members,
        weight D hD E S * weight D hD E T *
          ((divisibleProgression a q (representative (S ∪ T)) R).card : ℝ) := by
  unfold sieveScore
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  have hterm : ∀ z : GaussianInt,
      (if representative S ∣ z then weight D hD E S else 0) *
          (if representative T ∣ z then weight D hD E T else 0) =
        if representative (S ∪ T) ∣ z then weight D hD E S * weight D hD E T else 0 := by
    intro z
    rw [representative_union_dvd]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [← sum_filter]
  simp [divisibleProgression, mul_comm]

/-- Signed coefficients are handled by absolute errors before summation. -/
lemma weighted_card_upper (w c m e : ℝ) (he : |c - m| ≤ e) :
    w * c ≤ w * m + |w| * e := by
  have hh : w * (c - m) ≤ |w| * e := calc
    w * (c - m) ≤ |w * (c - m)| := le_abs_self _
    _ = |w| * |c - m| := abs_mul _ _
    _ ≤ |w| * e := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  nlinarith

/-- The finite sieve bound has no residue, coprimality, or mass-growth hypothesis.
The constant counts all prime elements rather than quotienting out their four units. -/
theorem primeProgression_card_upper (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hinert : ∀ p ∈ P, p % 4 = 3)
    (a : GaussianInt) (D : ℝ) (hD : 1 ≤ D) {R : ℝ} (hR : 0 ≤ R) :
    ((primeProgression a (∏ p ∈ P, p) R).card : ℝ) ≤
      9 * Real.pi * D +
      Real.pi * R ^ 2 /
        (((∏ p ∈ P, p : ℕ) : ℝ) ^ 2 * excludedMass D (excludedClasses P)) +
      576 * Real.pi * (R / ((∏ p ∈ P, p : ℕ) : ℝ) + 1) * D ^ 4 := by
  let q : ℕ := ∏ p ∈ P, p
  let E := excludedClasses P
  let F := (family D hD E).members
  let w := weight D hD E
  let A : ℝ := Real.pi * R ^ 2 / (q : ℝ) ^ 2
  let e : ℝ := 4 * Real.pi * (R / (q : ℝ) + 1)
  have hq : 0 < q := prod_pos (fun p hp => (hprime p hp).pos)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hterm : ∀ S ∈ F, ∀ T ∈ F,
      w S * w T * ((divisibleProgression a q (representative (S ∪ T)) R).card : ℝ) ≤
        A * (w S * w T / normMass (representative (S ∪ T))) +
          e * (|w S| * |w T|) := by
    intro S hS T hT
    have hc := divisibleProgression_card_error a q hq (representative (S ∪ T))
      (representative_ne_zero _) (supported_union_representative_coprime
        P hprime hinert D hD hS hT) hR
    have hh := weighted_card_upper (w S * w T) _ _ e hc
    convert hh using 1 <;> simp only [abs_mul, A, div_eq_mul_inv, mul_inv_rev] <;> ring
  have hmatrix := sum_le_sum (fun S hS => sum_le_sum (fun T hT => hterm S hS T hT))
  have hmain : (∑ S ∈ F, ∑ T ∈ F,
      A * (w S * w T / normMass (representative (S ∪ T)))) = A / excludedMass D E := by
    simp_rw [← mul_sum]
    rw [quadratic_representative D hD E]
    ring
  have herr : (∑ S ∈ F, ∑ T ∈ F, e * (|w S| * |w T|)) =
      e * (∑ S ∈ F, |w S|) ^ 2 := by
    simp_rw [← mul_sum]
    rw [← sum_mul]
    ring
  simp_rw [sum_add_distrib] at hmatrix
  rw [hmain, herr] at hmatrix
  have hbudget := sum_abs_weight_le D hD E
  have hsum0 : 0 ≤ ∑ S ∈ F, |w S| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hbudget2 : (∑ S ∈ F, |w S|) ^ 2 ≤ 144 * D ^ 4 := by
    have hsq := (sq_le_sq₀ hsum0 (show 0 ≤ 12 * D ^ 2 by positivity)).mpr hbudget
    nlinarith
  have herrbound := mul_le_mul_of_nonneg_left hbudget2 he0
  have hscore := primeProgression_card_le_score a q R D hD E
  rw [sieveScore_second_moment] at hscore
  have hm : A / excludedMass D E =
      Real.pi * R ^ 2 / ((q : ℝ) ^ 2 * excludedMass D E) := by
    dsimp [A]
    rw [div_div]
  have he : e * (144 * D ^ 4) =
      576 * Real.pi * (R / (q : ℝ) + 1) * D ^ 4 := by dsimp [e]; ring
  rw [hm] at hmatrix
  rw [he] at herrbound
  change ((primeProgression a q R).card : ℝ) ≤
    9 * Real.pi * D + Real.pi * R ^ 2 / ((q : ℝ) ^ 2 * excludedMass D E) +
      576 * Real.pi * (R / (q : ℝ) + 1) * D ^ 4
  linarith

end DistanceCounts.GaussianSieve
end
end

-- Source: DistanceCounts/GaussianPrimeBounds.lean
section
/-! Uniform polylogarithmic-modulus bounds from the finite Gaussian Selberg sieve. -/

noncomputable section

namespace DistanceCounts.GaussianPrimeBounds

open Filter Finset GaussianMass GaussianSieve
open scoped Topology Classical

/-- The normalized boundary and small-prime errors, independently of the modulus. -/
def normalizedError (A Z : ℝ) : ℝ :=
  9 * Real.pi * ((Real.log Z) ^ (2 * A + 1) / Z ^ (15 / 16 : ℝ)) +
    576 * Real.pi * ((Real.log Z) ^ (A + 1) / Z ^ (1 / 4 : ℝ) +
      (Real.log Z) ^ (2 * A + 1) / Z ^ (3 / 4 : ℝ))

theorem normalizedError_tendsto (A : ℝ) :
    Tendsto (normalizedError A) atTop (𝓝 0) := by
  unfold normalizedError
  have h₁ := (isLittleO_log_rpow_rpow_atTop (2 * A + 1)
    (by norm_num : (0 : ℝ) < 15 / 16)).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_rpow_atTop (A + 1)
    (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h₃ := (isLittleO_log_rpow_rpow_atTop (2 * A + 1)
    (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero
  simpa only [normalizedError, mul_zero, zero_add] using
    (h₁.const_mul (9 * Real.pi)).add ((h₂.add h₃).const_mul (576 * Real.pi))

/-- Four excluded inert classes lose only a fixed factor in the logarithmic mass. -/
theorem eventually_excludedMass_log_lower :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ Z : ℝ in atTop,
      1 ≤ Z ^ (1 / 16 : ℝ) ∧
      ∀ P : Finset ℕ, P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        k * Real.log Z ≤ excludedMass (Z ^ (1 / 16 : ℝ)) (excludedClasses P) := by
  obtain ⟨c, D₀, hc, _, hgrowth⟩ := squarefreeMass_log_growth
  let k : ℝ := c / (16 * (9 / 8 : ℝ) ^ 4)
  refine ⟨k, by dsimp [k]; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually
      (eventually_ge_atTop (max D₀ 1))] with Z hZ hD
  have hD₁ : 1 ≤ Z ^ (1 / 16 : ℝ) := (le_max_right _ _).trans hD
  refine ⟨hD₁, fun P hcard hP => ?_⟩
  have hm := (hgrowth _ ((le_max_left _ _).trans hD)).trans
    (squarefreeMass_le_inert_excludedMass_four hD₁ P hcard hP)
  rw [Real.log_rpow (by linarith : 0 < Z)] at hm
  change k * Real.log Z ≤
    excludedMass (Z ^ (1 / 16 : ℝ))
      (P.image (fun p : ℕ => Associates.mk (p : GaussianInt)))
  dsimp [k]
  norm_num at hm ⊢
  nlinarith

/-- Exact normalization before the modulus is bounded; in particular no `q` is dropped. -/
lemma sieve_error_normalization {Z q : ℝ} (hZ : 0 < Z) (hq : 0 < q) :
    (9 * Real.pi * Z ^ (1 / 16 : ℝ) +
      576 * Real.pi * (Real.sqrt Z / q + 1) * (Z ^ (1 / 16 : ℝ)) ^ 4) *
        (q ^ 2 * Real.log Z / Z) =
      9 * Real.pi * (q ^ 2 * Real.log Z / Z ^ (15 / 16 : ℝ)) +
        576 * Real.pi * (q * Real.log Z / Z ^ (1 / 4 : ℝ) +
          q ^ 2 * Real.log Z / Z ^ (3 / 4 : ℝ)) := by
  let t := Z ^ (1 / 16 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hZ _
  have h16 : t ^ (16 : ℕ) = Z := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  have h8 : t ^ (8 : ℕ) = Real.sqrt Z := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hZ.le, Real.sqrt_eq_rpow]
    norm_num
  have h15 : t ^ (15 : ℕ) = Z ^ (15 / 16 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  have h4 : t ^ (4 : ℕ) = Z ^ (1 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  have h12 : t ^ (12 : ℕ) = Z ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hZ.le]
    norm_num
  change (9 * Real.pi * t + 576 * Real.pi * (Real.sqrt Z / q + 1) * t ^ 4) *
      (q ^ 2 * Real.log Z / Z) = _
  rw [← h8, ← h15, ← h4, ← h12]
  conv_lhs => arg 2; arg 2; rw [← h16]
  field_simp [ne_of_gt ht, ne_of_gt hq]
  <;> ring

lemma sieve_error_le_normalizedError {A Z q : ℝ} (hZ : 1 < Z) (hq : 0 < q)
    (hqlog : q ≤ (Real.log Z) ^ A) :
    (9 * Real.pi * Z ^ (1 / 16 : ℝ) +
      576 * Real.pi * (Real.sqrt Z / q + 1) * (Z ^ (1 / 16 : ℝ)) ^ 4) *
        (q ^ 2 * Real.log Z / Z) ≤ normalizedError A Z := by
  have hZ₀ : 0 < Z := lt_trans zero_lt_one hZ
  have hL : 0 < Real.log Z := Real.log_pos hZ
  have hqL : q * Real.log Z ≤ (Real.log Z) ^ (A + 1) := by
    rw [Real.rpow_add_one (ne_of_gt hL)]
    exact mul_le_mul_of_nonneg_right hqlog hL.le
  have hq₂L : q ^ 2 * Real.log Z ≤ (Real.log Z) ^ (2 * A + 1) := by
    rw [Real.rpow_add_one (ne_of_gt hL)]
    have he : (Real.log Z) ^ (2 * A) = ((Real.log Z) ^ A) ^ (2 : ℕ) := by
      rw [← Real.rpow_mul_natCast hL.le]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hq.le (Real.rpow_pos_of_pos hL A).le).mpr hqlog) hL.le
  rw [sieve_error_normalization hZ₀ hq]
  unfold normalizedError
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hq₂L (Real.rpow_pos_of_pos hZ₀ _).le)
      (by positivity))
    (mul_le_mul_of_nonneg_left
      (add_le_add
        (div_le_div_of_nonneg_right hqL (Real.rpow_pos_of_pos hZ₀ _).le)
        (div_le_div_of_nonneg_right hq₂L (Real.rpow_pos_of_pos hZ₀ _).le))
      (by positivity))

/-- Uniform in the residue and in every product of at most four inert rational primes.
The cutoff and constant depend only on `A`, not on the modulus or its prime factors. -/
theorem primeProgression_card_polylog (A : ℝ) (_hA : 0 < A) :
    ∃ C Z₀ : ℝ, 0 < C ∧ 1 < Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z → ∀ P : Finset ℕ, P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        (((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log Z) ^ A) →
        ∀ a : GaussianInt,
          ((primeProgression a (∏ p ∈ P, p) (Real.sqrt Z)).card : ℝ) ≤
            C * Z / (((∏ p ∈ P, p : ℕ) : ℝ) ^ 2 * Real.log Z) := by
  obtain ⟨k, hk, hmass⟩ := eventually_excludedMass_log_lower
  have herr : ∀ᶠ Z : ℝ in atTop, normalizedError A Z < 1 :=
    (normalizedError_tendsto A).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.mp (hmass.and herr)
  refine ⟨Real.pi / k + 1, max Z₁ 2, by positivity,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro Z hZ P hcard hP hqlog a
  have hZ₁' := hZ₁ Z ((le_max_left _ _).trans hZ)
  have hZ₂ : 1 < Z := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right _ _).trans hZ)
  have hZ₀ : 0 < Z := lt_trans zero_lt_one hZ₂
  have hL : 0 < Real.log Z := Real.log_pos hZ₂
  let q : ℝ := ((∏ p ∈ P, p : ℕ) : ℝ)
  have hq : 0 < q := by
    change (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ)
    exact_mod_cast (Finset.prod_pos (fun p hp => (hP p hp).1.pos) :
      0 < ∏ p ∈ P, p)
  let M := excludedMass (Z ^ (1 / 16 : ℝ)) (excludedClasses P)
  have hM : k * Real.log Z ≤ M := hZ₁'.1.2 P hcard hP
  have hM₀ : 0 < M := lt_of_lt_of_le (mul_pos hk hL) hM
  let N := q ^ 2 * Real.log Z / Z
  have hN : 0 < N := by dsimp [N]; positivity
  have hfinite := primeProgression_card_upper P (fun p hp => (hP p hp).1)
    (fun p hp => (hP p hp).2) a (Z ^ (1 / 16 : ℝ)) hZ₁'.1.1
    (Real.sqrt_nonneg Z)
  rw [Real.sq_sqrt hZ₀.le] at hfinite
  have hfiniteN := mul_le_mul_of_nonneg_right hfinite hN.le
  have hmain : (Real.pi * Z / (q ^ 2 * M)) * N ≤ Real.pi / k := by
    have he : (Real.pi * Z / (q ^ 2 * M)) * N = Real.pi * Real.log Z / M := by
      dsimp [N]
      field_simp [ne_of_gt hq, ne_of_gt hZ₀, ne_of_gt hM₀]
      <;> ring
    rw [he]
    apply (div_le_iff₀ hM₀).mpr
    have hh := mul_le_mul_of_nonneg_left hM (le_of_lt (div_pos Real.pi_pos hk))
    calc
      Real.pi * Real.log Z = (Real.pi / k) * (k * Real.log Z) := by
        field_simp [ne_of_gt hk]
        <;> ring
      _ ≤ Real.pi / k * M := hh
  have herror := (sieve_error_le_normalizedError hZ₂ hq hqlog).trans hZ₁'.2.le
  have hnormalized :
      ((primeProgression a (∏ p ∈ P, p) (Real.sqrt Z)).card : ℝ) * N ≤
        Real.pi / k + 1 := by
    change _ ≤ (9 * Real.pi * Z ^ (1 / 16 : ℝ) +
      Real.pi * Z / (q ^ 2 * M) +
      576 * Real.pi * (Real.sqrt Z / q + 1) * (Z ^ (1 / 16 : ℝ)) ^ 4) * N
      at hfiniteN
    change (9 * Real.pi * Z ^ (1 / 16 : ℝ) +
      576 * Real.pi * (Real.sqrt Z / q + 1) * (Z ^ (1 / 16 : ℝ)) ^ 4) * N ≤ 1
      at herror
    nlinarith [hfiniteN, hmain, herror]
  have hfinal := (le_div_iff₀ hN).mpr hnormalized
  change _ ≤ (Real.pi / k + 1) * Z / (q ^ 2 * Real.log Z)
  have heq : (Real.pi / k + 1) / N =
      (Real.pi / k + 1) * Z / (q ^ 2 * Real.log Z) := by
    dsimp [N]
    field_simp [ne_of_gt hq, ne_of_gt hL, ne_of_gt hZ₀]
    <;> ring
  exact hfinal.trans_eq heq

/-- A finite residue family costs at most its cardinality; overlaps only improve the bound. -/
theorem primeProgression_biUnion_card_polylog (A : ℝ) (hA : 0 < A) :
    ∃ C Z₀ : ℝ, 0 < C ∧ 1 < Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z → ∀ P : Finset ℕ, P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        (((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log Z) ^ A) →
        ∀ F : Finset GaussianInt,
          ((F.biUnion (fun a => primeProgression a (∏ p ∈ P, p)
            (Real.sqrt Z))).card : ℝ) ≤
            (F.card : ℝ) * (C * Z /
              (((∏ p ∈ P, p : ℕ) : ℝ) ^ 2 * Real.log Z)) := by
  obtain ⟨C, Z₀, hC, hZ₀, hbound⟩ := primeProgression_card_polylog A hA
  refine ⟨C, Z₀, hC, hZ₀, fun Z hZ P hcard hP hq F => ?_⟩
  calc
    _ ≤ ∑ a ∈ F, ((primeProgression a (∏ p ∈ P, p) (Real.sqrt Z)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        (F.biUnion (fun a => primeProgression a (∏ p ∈ P, p) (Real.sqrt Z))).card ≤
          ∑ a ∈ F, (primeProgression a (∏ p ∈ P, p) (Real.sqrt Z)).card)
    _ ≤ ∑ _a ∈ F, C * Z /
        (((∏ p ∈ P, p : ℕ) : ℝ) ^ 2 * Real.log Z) :=
      Finset.sum_le_sum (fun a _ => hbound Z hZ P hcard hP hq a)
    _ = _ := by simp

end DistanceCounts.GaussianPrimeBounds
end
end

-- Source: DistanceCounts/LargeFlipCount.lean
section
/-! A finite prime sieve for actual large conjugate-prime flips. -/

noncomputable section

namespace DistanceCounts.LargeFlipCount

open Finset GaussianMass GaussianDivisibility GaussianNorm GaussianResidues
open GaussianProgressions GaussianSieve
open scoped Classical

/-- Actual nonzero vectors, with genuine prime and equal-norm flip witnesses.
The witness is allowed to be the vector itself. -/
def largeFlipVectors (q : ℕ) (R Y T : ℝ) : Finset GaussianInt :=
  ((gaussianDisk 0 R).erase 0).filter fun z =>
    IsUnit (residue q z) ∧ ((normCircle z.norm.natAbs).card : ℝ) ≤ T ∧
    ∃ π : GaussianInt, Prime π ∧ Y ≤ normMass π ∧ π ∣ z ∧
      ∃ w ∈ normCircle z.norm.natAbs, (q : GaussianInt) ∣ z - w ∧ star π ∣ w

lemma mem_largeFlipVectors (q : ℕ) (R Y T : ℝ) (z : GaussianInt) :
    z ∈ largeFlipVectors q R Y T ↔
      z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ R ∧ IsUnit (residue q z) ∧
      ((normCircle z.norm.natAbs).card : ℝ) ≤ T ∧
      ∃ π : GaussianInt, Prime π ∧ Y ≤ normMass π ∧ π ∣ z ∧
        ∃ w ∈ normCircle z.norm.natAbs, (q : GaussianInt) ∣ z - w ∧ star π ∣ w := by
  simp [largeFlipVectors, mem_gaussianDisk, and_assoc]

/-- Multiplication injects the smaller genuine norm circle into the larger one. -/
theorem normCircle_card_mul_le (π u : GaussianInt) (hπ : π ≠ 0) :
    (normCircle u.norm.natAbs).card ≤ (normCircle (π * u).norm.natAbs).card := by
  apply Finset.card_le_card_of_injOn (fun v => π * v)
  · intro v hv
    apply (mem_normCircle _ _).mpr
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, (mem_normCircle _ _).mp hv]
  · intro v _ w _ h
    exact mul_left_cancel₀ hπ h

/-- The finite solutions of one ratio equation in the actual quotient. -/
def ratioResidues (q : ℕ) (hq : 0 < q) (u v : GaussianInt) : Finset (Residue q) := by
  letI : Finite (Residue q) := finite_residue q hq
  letI : Fintype {a : Residue q //
      a * residue q u = conjugate q a * residue q v} := Fintype.ofFinite _
  exact (Finset.univ : Finset {a : Residue q //
    a * residue q u = conjugate q a * residue q v}).image Subtype.val

lemma mem_ratioResidues (q : ℕ) (hq : 0 < q) (u v : GaussianInt) (a : Residue q) :
    a ∈ ratioResidues q hq u v ↔
      a * residue q u = conjugate q a * residue q v := by
  letI : Finite (Residue q) := finite_residue q hq
  letI : Fintype {a : Residue q //
      a * residue q u = conjugate q a * residue q v} := Fintype.ofFinite _
  dsimp only [ratioResidues]
  simp

lemma ratioResidues_card (q : ℕ) (hq : 0 < q) (u v : GaussianInt) :
    (ratioResidues q hq u v).card =
      Nat.card {a : Residue q // a * residue q u = conjugate q a * residue q v} := by
  letI : Finite (Residue q) := finite_residue q hq
  letI : Fintype {a : Residue q //
      a * residue q u = conjugate q a * residue q v} := Fintype.ofFinite _
  dsimp only [ratioResidues]
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  exact Nat.card_eq_fintype_card.symm

/-- Actual Gaussian lifts of the union of the equal-norm ratio fibers. -/
def ratioLifts (q : ℕ) (hq : 0 < q) (u : GaussianInt) : Finset GaussianInt :=
  ((normCircle u.norm.natAbs).biUnion (ratioResidues q hq u)).image Quotient.out

lemma ratioLifts_card_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    (hq : 0 < ∏ p ∈ P, p) (u : GaussianInt)
    (hu : IsUnit (residue (∏ p ∈ P, p) u)) :
    (ratioLifts (∏ p ∈ P, p) hq u).card ≤
      (∏ p ∈ P, p) * (normCircle u.norm.natAbs).card := by
  have hlocal (p : P) :
      crtReduction P (residue (∏ p ∈ P, p) u) p ≠ 0 := by
    have hunit := hu.map (reduce (Finset.dvd_prod_of_mem (fun p : ℕ => p) p.2))
    exact (isUnit_iff_ne_zero_inert p.1 (hP p.1 p.2).1 (hP p.1 p.2).2 _).mp hunit
  calc
    _ ≤ ((normCircle u.norm.natAbs).biUnion
        (ratioResidues (∏ p ∈ P, p) hq u)).card := Finset.card_image_le
    _ ≤ ∑ v ∈ normCircle u.norm.natAbs,
        (ratioResidues (∏ p ∈ P, p) hq u v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ normCircle u.norm.natAbs, (∏ p ∈ P, p) := by
      apply Finset.sum_le_sum
      intro v _
      rw [ratioResidues_card]
      exact card_ratio_fiber_product P (fun p hp => (hP p hp).1)
        (fun p hp => (hP p hp).2) _ _ hlocal
    _ = _ := by simp [Nat.mul_comm]

/-- Cofactors retain the unit and representation-count restrictions of the vector. -/
def cofactors (q : ℕ) (R Y T : ℝ) : Finset GaussianInt :=
  (representatives (R ^ 2 / Y)).filter fun u =>
    IsUnit (residue q u) ∧ ((normCircle u.norm.natAbs).card : ℝ) ≤ T

/-- Each prime is counted in genuine lifted progressions at its exact norm scale. -/
def primeCandidates (q : ℕ) (hq : 0 < q) (R : ℝ) (u : GaussianInt) : Finset GaussianInt :=
  (ratioLifts q hq u).biUnion fun a =>
    primeProgression a q (Real.sqrt (R ^ 2 / normMass u))

/-- All cofactor, norm, radius, representation, and quotient facts follow from
an actual flip. No residue family is supplied as a hypothesis. -/
theorem largeFlip_factorization {q : ℕ} {R Y T : ℝ} (hR : 0 ≤ R) (hY : 0 < Y)
    {z : GaussianInt} (hz : z ∈ largeFlipVectors q R Y T) :
    ∃ π u v : GaussianInt, Prime π ∧ z = π * u ∧
      u ∈ cofactors q R Y T ∧ v ∈ normCircle u.norm.natAbs ∧
      normMass π ≤ R ^ 2 / normMass u ∧
      residue q π * residue q u = conjugate q (residue q π) * residue q v := by
  obtain ⟨hz0, hzR, hzunit, hzT, π, hπ, hYπ, ⟨u, hzu⟩,
    w, hw, hzw, ⟨v, hwv⟩⟩ := (mem_largeFlipVectors q R Y T z).mp hz
  have hu0 : u ≠ 0 := by intro h; simp [h] at hzu; exact hz0 hzu
  have huN : 0 < normMass u := lt_of_lt_of_le zero_lt_one (one_le_normMass hu0)
  have hπN : 0 < π.norm.natAbs :=
    Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hπ.ne_zero)
  have hnorm : π.norm.natAbs * v.norm.natAbs = π.norm.natAbs * u.norm.natAbs := by
    have h := (mem_normCircle _ _).mp hw
    simpa only [hwv, hzu, Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.natAbs_mul] using h
  have hvu : v.norm.natAbs = u.norm.natAbs := Nat.eq_of_mul_eq_mul_left hπN hnorm
  have hzN : normMass z ≤ R ^ 2 := by
    rw [normMass_eq_sq_norm]
    exact (sq_le_sq₀ (norm_nonneg (z : ℂ)) hR).mpr hzR
  have hprod : normMass π * normMass u ≤ R ^ 2 := by
    simpa only [hzu, normMass_mul] using hzN
  have huY : normMass u ≤ R ^ 2 / Y := by
    apply (le_div_iff₀ hY).mpr
    exact (by nlinarith [mul_le_mul_of_nonneg_right hYπ huN.le] :
      normMass u * Y ≤ R ^ 2)
  have huunit : IsUnit (residue q u) := by
    apply isUnit_of_mul_isUnit_right (x := residue q π)
    simpa only [hzu, residue, map_mul] using hzunit
  have huT : ((normCircle u.norm.natAbs).card : ℝ) ≤ T := by
    have hh : ((normCircle u.norm.natAbs).card : ℝ) ≤
        (normCircle (π * u).norm.natAbs).card := by
      exact_mod_cast normCircle_card_mul_le π u hπ.ne_zero
    exact hh.trans (by simpa only [hzu] using hzT)
  refine ⟨π, u, v, hπ, hzu, ?_, (mem_normCircle _ _).mpr hvu,
    (le_div_iff₀ huN).mpr hprod, ?_⟩
  · exact Finset.mem_filter.mpr
      ⟨(mem_representatives (div_nonneg (sq_nonneg R) hY.le) u).mpr
        ⟨hu0, huY⟩, huunit, huT⟩
  · have he : residue q z = residue q w :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hzw)
    rw [conjugate_residue]
    simpa only [hzu, hwv, residue, map_mul] using he

/-- Explicit incidence inclusion into products of actual prime progression populations. -/
theorem largeFlipVectors_subset (q : ℕ) (hq : 0 < q) {R Y T : ℝ}
    (hR : 0 ≤ R) (hY : 0 < Y) :
    largeFlipVectors q R Y T ⊆
      (cofactors q R Y T).biUnion fun u =>
        (primeCandidates q hq R u).image (fun π => π * u) := by
  intro z hz
  obtain ⟨π, u, v, hπ, rfl, hu, hv, hπR, he⟩ := largeFlip_factorization hR hY hz
  apply Finset.mem_biUnion.mpr
  refine ⟨u, hu, Finset.mem_image.mpr ⟨π, ?_, rfl⟩⟩
  apply Finset.mem_biUnion.mpr
  let a : GaussianInt := Quotient.out (residue q π)
  have ha : a ∈ ratioLifts q hq u := by
    letI : DecidableEq (Residue q) := fun a b => Classical.propDecidable (a = b)
    apply Finset.mem_image.mpr
    refine ⟨residue q π, Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩, rfl⟩
    exact (mem_ratioResidues q hq u v _).mpr he
  refine ⟨a, ha, Finset.mem_filter.mpr ⟨?_, hπ⟩⟩
  apply (mem_progression a π q _).mpr
  constructor
  · simp only [dist_zero_right, gaussian_complex_norm]
    exact Real.sqrt_le_sqrt hπR
  · apply Ideal.mem_span_singleton.1
    apply Ideal.Quotient.eq.1
    exact (Ideal.Quotient.mk_out (residue q π)).symm

/-- Uniform finite sieve bound, prior to any estimate of the logarithmic sum. -/
theorem largeFlipVectors_card_polylog (A : ℝ) (hA : 0 < A) :
    ∃ C Z₀ : ℝ, 0 < C ∧ 1 < Z₀ ∧
      ∀ P : Finset ℕ, P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        ∀ R Y T : ℝ, 0 ≤ R → max Z₀ 2 ≤ Y → 0 ≤ T →
        (((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log Y) ^ A) →
        ((largeFlipVectors (∏ p ∈ P, p) R Y T).card : ℝ) ≤
          C * (T / ((∏ p ∈ P, p : ℕ) : ℝ)) * R ^ 2 *
            ∑ u ∈ representatives (R ^ 2 / Y),
              1 / (normMass u * Real.log (R ^ 2 / normMass u)) := by
  obtain ⟨C, Z₀, hC, hZ₀, hbound⟩ :=
    GaussianPrimeBounds.primeProgression_biUnion_card_polylog A hA
  refine ⟨C, Z₀, hC, hZ₀, ?_⟩
  intro P hfour hP R Y T hR hY hT hqlog
  let q : ℕ := ∏ p ∈ P, p
  have hq : 0 < q := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hY₁ : 1 < Y := lt_of_lt_of_le hZ₀ ((le_max_left _ _).trans hY)
  have hY₀ : 0 < Y := zero_lt_one.trans hY₁
  have hscale (u : GaussianInt) (hu : u ∈ representatives (R ^ 2 / Y)) :
      0 < normMass u ∧ Y ≤ R ^ 2 / normMass u := by
    obtain ⟨hu0, huR⟩ :=
      (mem_representatives (div_nonneg (sq_nonneg R) hY₀.le) u).mp hu
    have huN : 0 < normMass u := lt_of_lt_of_le zero_lt_one (one_le_normMass hu0)
    refine ⟨huN, (le_div_iff₀ huN).mpr ?_⟩
    have hh := (le_div_iff₀ hY₀).mp huR
    have normMass_eq_natNorm : normMass u = (u.norm.natAbs : ℝ) := rfl
    simpa only [normMass_eq_natNorm, mul_comm] using hh
  have hprime (u : GaussianInt) (hu : u ∈ cofactors q R Y T) :
      ((primeCandidates q hq R u).card : ℝ) ≤
        C * (T / (q : ℝ)) * R ^ 2 *
          (1 / (normMass u * Real.log (R ^ 2 / normMass u))) := by
    obtain ⟨huR, huunit, huT⟩ := Finset.mem_filter.mp hu
    obtain ⟨huN, huY⟩ := hscale u huR
    have hZ : Z₀ ≤ R ^ 2 / normMass u :=
      ((le_max_left _ _).trans hY).trans huY
    have hlog : 0 < Real.log (R ^ 2 / normMass u) := Real.log_pos (hY₁.trans_le huY)
    have hqZ : (q : ℝ) ≤ (Real.log (R ^ 2 / normMass u)) ^ A :=
      hqlog.trans (Real.rpow_le_rpow (Real.log_pos hY₁).le
        (Real.log_le_log hY₀ huY) hA.le)
    have hf : ((ratioLifts q hq u).card : ℝ) ≤ (q : ℝ) * T := by
      have hh : ((ratioLifts q hq u).card : ℝ) ≤
          (q : ℝ) * ((normCircle u.norm.natAbs).card : ℝ) := by
        exact_mod_cast ratioLifts_card_le P hP hq u huunit
      exact hh.trans (mul_le_mul_of_nonneg_left huT hqR.le)
    calc
      _ ≤ ((ratioLifts q hq u).card : ℝ) *
          (C * (R ^ 2 / normMass u) / ((q : ℝ) ^ 2 * Real.log (R ^ 2 / normMass u))) :=
        hbound _ hZ P hfour hP hqZ (ratioLifts q hq u)
      _ ≤ ((q : ℝ) * T) *
          (C * (R ^ 2 / normMass u) / ((q : ℝ) ^ 2 * Real.log (R ^ 2 / normMass u))) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by
        field_simp [ne_of_gt hqR, ne_of_gt huN, ne_of_gt hlog]
        <;> ring
  have hnonneg (u : GaussianInt) (hu : u ∈ representatives (R ^ 2 / Y)) :
      0 ≤ C * (T / (q : ℝ)) * R ^ 2 *
        (1 / (normMass u * Real.log (R ^ 2 / normMass u))) := by
    obtain ⟨huN, huY⟩ := hscale u hu
    have : 0 < Real.log (R ^ 2 / normMass u) := Real.log_pos (hY₁.trans_le huY)
    positivity
  calc
    _ ≤ (((cofactors q R Y T).biUnion fun u =>
        (primeCandidates q hq R u).image (fun π => π * u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (largeFlipVectors_subset q hq hR hY₀)
    _ ≤ ∑ u ∈ cofactors q R Y T,
        (((primeCandidates q hq R u).image (fun π => π * u)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le :
        ((cofactors q R Y T).biUnion fun u =>
          (primeCandidates q hq R u).image (fun π => π * u)).card ≤ _)
    _ ≤ ∑ u ∈ cofactors q R Y T, ((primeCandidates q hq R u).card : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      exact_mod_cast (Finset.card_image_le :
        ((primeCandidates q hq R u).image (fun π => π * u)).card ≤ _)
    _ ≤ ∑ u ∈ cofactors q R Y T, C * (T / (q : ℝ)) * R ^ 2 *
        (1 / (normMass u * Real.log (R ^ 2 / normMass u))) :=
      Finset.sum_le_sum hprime
    _ ≤ ∑ u ∈ representatives (R ^ 2 / Y), C * (T / (q : ℝ)) * R ^ 2 *
        (1 / (normMass u * Real.log (R ^ 2 / normMass u))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun u hu _ => hnonneg u hu)
    _ = _ := by rw [← Finset.mul_sum]

end DistanceCounts.LargeFlipCount
end
end

-- Source: DistanceCounts/HighCollisionCover.lean
section
/-! The exact arithmetic cover of genuine unit-residue collisions. -/

noncomputable section

namespace DistanceCounts.HighCollisionCover

open Finset GaussianMass GaussianDivisibility GaussianNorm GaussianPrimeWeight
open GaussianSmoothPart SmallFlipLattice LargeFlipCount
open scoped Classical

/-- Actual nonzero vectors with a distinct equal-norm partner in the same disk
and the same unit residue class. -/
def collisionVectors (q : ℕ) (R : ℝ) : Finset GaussianInt :=
  ((gaussianDisk 0 R).erase 0).filter fun z =>
    IsUnit (residue q z) ∧ ∃ w ∈ gaussianDisk 0 R,
      w ≠ z ∧ z.norm = w.norm ∧ residue q z = residue q w

lemma mem_collisionVectors (q : ℕ) (R : ℝ) (z : GaussianInt) :
    z ∈ collisionVectors q R ↔ z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ R ∧
      IsUnit (residue q z) ∧ ∃ w ∈ gaussianDisk 0 R,
        w ≠ z ∧ z.norm = w.norm ∧ residue q z = residue q w := by
  simp [collisionVectors, mem_gaussianDisk, and_assoc]

/-- The actual excessive-representation population, with a strict cutoff. -/
def excessiveRepresentations (R T : ℝ) : Finset GaussianInt :=
  (representatives (R ^ 2)).filter fun z =>
    T < ((normCircle z.norm.natAbs).card : ℝ)

/-- A lifted inverse gives Bezout coefficients with the actual modulus. -/
theorem isCoprime_of_unit_residue {q : ℕ} {z : GaussianInt}
    (hz : IsUnit (residue q z)) : IsCoprime (q : GaussianInt) z := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv'.mp hz
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  have he : residue q (b * z) = residue q 1 := by
    simpa only [residue, map_mul, map_one, hb] using ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  refine ⟨-c, b, ?_⟩
  linear_combination hc

/-- Unit residues are coprime to the genuine common factor, not merely to an
assumed primitive cofactor. -/
theorem isCoprime_gcd_of_unit_residue {q : ℕ} {z w : GaussianInt}
    (hz : IsUnit (residue q z)) :
    IsCoprime (q : GaussianInt) (EuclideanDomain.gcd z w) :=
  (isCoprime_of_unit_residue hz).of_isCoprime_of_dvd_right
    (EuclideanDomain.gcd_dvd_left z w)

/-- Inert prime products are positive and odd, including the empty product. -/
theorem inert_product_pos_odd (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) :
    0 < ∏ p ∈ P, p ∧ Odd (∏ p ∈ P, p) := by
  refine ⟨Finset.prod_pos (fun p hp => (hP p hp).1.pos), ?_⟩
  revert hP
  induction P using Finset.induction_on with
  | empty => intro _; simp
  | @insert p P hp ih =>
    intro hP
    rw [Finset.prod_insert hp]
    have hpodd : Odd p := Nat.odd_iff.mpr (by
      have := (hP p (Finset.mem_insert_self p P)).2
      omega)
    exact hpodd.mul (ih (fun r hr => hP r (Finset.mem_insert_of_mem hr)))

/-- Divisibility of nonzero associate classes is detected by every actual
prime multiplicity. -/
private lemma dvd_of_counts_le {a b : Associates GaussianInt}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : Associates GaussianInt, Irreducible p →
      p.count a.factors ≤ p.count b.factors) : a ∣ b := by
  apply Associates.factors_le.mp
  obtain ⟨sa, hsa⟩ := Associates.factors_eq_some_iff_ne_zero.mpr ha
  obtain ⟨sb, hsb⟩ := Associates.factors_eq_some_iff_ne_zero.mpr hb
  rw [hsa, hsb, WithTop.coe_le_coe]
  apply Multiset.le_iff_count.mpr
  intro p
  have hp := h p.1 p.2
  simpa only [hsa, hsb, Associates.count_some p.2] using hp

/-- Full prime-power multiplicities are retained: any actual divisor supported
on the cutoff classes divides the genuine small-prime part. -/
theorem divisor_dvd_smallPartY {Y : ℝ} {v z : GaussianInt}
    (hv : v ≠ 0) (hz : z ≠ 0) (hvz : v ∣ z)
    (hsupport : ∀ p : Associates GaussianInt, Prime p →
      p ∣ Associates.mk v → p ∈ primeClassesY Y) :
    Associates.mk v ∣ smallPartY Y z := by
  apply dvd_of_counts_le (Associates.mk_ne_zero.mpr hv) (smallPartY_ne_zero Y z)
  intro p hp
  by_cases hc : p.count (Associates.mk v).factors = 0
  · rw [hc]
    exact Nat.zero_le _
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hmem : p ∈ primeClassesY Y :=
    hsupport p hprime (Associates.le_of_count_ne_zero (Associates.mk_ne_zero.mpr hv) hp hc)
  have hcount : p.count (Associates.mk v).factors ≤ valuation p z :=
    Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr hz) hp
      (Associates.mk_dvd_mk.mpr hvz)
  have hpow : p ^ valuation p z ∣ smallPartY Y z :=
    Finset.dvd_prod_of_mem (fun r => r ^ valuation r z) hmem
  have hbound : valuation p z ≤ p.count (smallPartY Y z).factors :=
    (Associates.prime_pow_dvd_iff_le (smallPartY_ne_zero Y z) hp).mp hpow
  exact hcount.trans hbound

/-- If the primitive factor exceeds the actual smooth part, it has an actual
large Gaussian prime divisor. No squarefree restriction occurs. -/
theorem exists_large_prime_divisor {Y S : ℝ} (hY : 0 ≤ Y)
    {v z : GaussianInt} (hv : v ≠ 0) (hz : z ≠ 0) (hvz : v ∣ z)
    (hSv : S < normMass v) (hzS : (classNorm (smallPartY Y z) : ℝ) ≤ S) :
    ∃ π : GaussianInt, Prime π ∧ Y < normMass π ∧ π ∣ v := by
  have hex : ∃ p : Associates GaussianInt,
      Prime p ∧ p ∣ Associates.mk v ∧ p ∉ primeClassesY Y := by
    by_contra h
    have hs : ∀ p : Associates GaussianInt, Prime p →
        p ∣ Associates.mk v → p ∈ primeClassesY Y := by
      intro p hp hd
      by_contra hn
      exact h ⟨p, hp, hd, hn⟩
    have hd := divisor_dvd_smallPartY hv hz hvz hs
    have hn : normMass v ≤ (classNorm (smallPartY Y z) : ℝ) := by
      have hn' := classNorm_le_of_dvd (smallPartY_ne_zero Y z) hd
      rw [classNorm_mk] at hn'
      change (v.norm.natAbs : ℝ) ≤ _
      exact_mod_cast hn'
    exact (not_lt_of_ge (hn.trans hzS)) hSv
  obtain ⟨p, hp, hd, hnot⟩ := hex
  obtain ⟨π, rfl⟩ := Associates.mk_surjective p
  refine ⟨π, Associates.prime_mk.mp hp, ?_, Associates.mk_dvd_mk.mp hd⟩
  have hlarge : Y < (classNorm (Associates.mk π) : ℝ) := by
    by_contra h
    exact hnot ((mem_primeClassesY hY _).mpr ⟨hp, le_of_not_gt h⟩)
  exact hlarge

/-- The concrete four-set cover follows solely from collision, gcd, unit,
valuation, and norm facts. The modulus may have any number of inert prime
factors; in particular this applies to the at-most-four-prime sieve moduli. -/
theorem collisionVectors_subset (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {R Y S T : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y) :
    collisionVectors (∏ p ∈ P, p) R ⊆
      excessiveRepresentations R T ∪ GaussianSmoothPart.exceptional R Y S ∪
        smallFlipDivisibleVectors (∏ p ∈ P, p) S R ∪
          largeFlipVectors (∏ p ∈ P, p) R Y T := by
  intro z hz
  obtain ⟨hz0, hzR, hzunit, w, _hwR, hwz, hn, hres⟩ :=
    (mem_collisionVectors _ _ _).mp hz
  have hzN : normMass z ≤ R ^ 2 := by
    rw [normMass_eq_sq_norm]
    exact (sq_le_sq₀ (norm_nonneg (z : ℂ)) hR).mpr hzR
  have hzrep : z ∈ representatives (R ^ 2) :=
    (mem_representatives (sq_nonneg R) z).mpr ⟨hz0, hzN⟩
  by_cases hzT : T < ((normCircle z.norm.natAbs).card : ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzrep, hzT⟩)))
  by_cases hzS : S < (classNorm (smallPartY Y z) : ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzrep, hzS⟩)))
  obtain ⟨hq, hqodd⟩ := inert_product_pos_odd P hP
  have hw0 : w ≠ 0 := by
    intro hw
    apply hz0
    apply GaussianInt.norm_eq_zero.mp
    simpa only [hw, Zsqrtd.norm_zero] using hn
  have hd : ((∏ p ∈ P, p : ℕ) : GaussianInt) ∣ z - w :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  obtain ⟨g, v, u, _hgcd, _hvdiv, _hg, hv, hzv, hwv, _hprim, htrans⟩ :=
    PrimitiveNormPairs.collision_decomposition hq hqodd hz0 hw0 hn hwz hd
      (isCoprime_gcd_of_unit_residue hzunit)
  have hvz : v ∣ z := by
    rw [hzv]
    exact dvd_mul_left v g
  by_cases hvS : normMass v ≤ S
  · have hvr : ‖(v : ℂ)‖ ≤ Real.sqrt S := by
      rw [normMass_eq_sq_norm] at hvS
      exact (Real.le_sqrt (norm_nonneg _) (le_trans (sq_nonneg _) hvS)).mpr hvS
    have hvsmall : v ∈ smallFlipVectors (∏ p ∈ P, p) S :=
      (mem_smallFlipVectors _ _ _).mpr ⟨hv, hvr, htrans⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_smallFlipDivisibleVectors _ _ _ _).mpr ⟨hz0, hzR, v, hvsmall, hvz⟩))
  · obtain ⟨π, hπ, hYπ, hπv⟩ := exists_large_prime_divisor hY hv hz0 hvz
      (lt_of_not_ge hvS) (le_of_not_gt hzS)
    have hstar : star π ∣ star v := by
      obtain ⟨a, ha⟩ := hπv
      exact ⟨star a, by simp only [ha, star_mul, mul_comm]⟩
    have hπw : star π ∣ w := by
      rw [hwv]
      exact dvd_mul_of_dvd_right hstar (g * (u : GaussianInt))
    apply Finset.mem_union_right
    apply (mem_largeFlipVectors _ _ _ _ _).mpr
    refine ⟨hz0, hzR, hzunit, le_of_not_gt hzT, π, hπ, hYπ.le,
      hπv.trans hvz, w, ?_, hd, hπw⟩
    exact (mem_normCircle _ _).mpr (congrArg Int.natAbs hn.symm)

end DistanceCounts.HighCollisionCover
end
end

-- Source: DistanceCounts/ResidueExceptions.lean
section
noncomputable section

namespace DistanceCounts.ResidueExceptions

open Finset
open scoped Classical

/-- The actual colliding vectors in one canonical quotient class. -/
def collisionFiber (q : ℕ) (R : ℝ) (a : GaussianResidues.Residue q) :
    Finset GaussianInt :=
  (HighCollisionCover.collisionVectors q R).filter
    (fun z => GaussianNorm.residue q z = a)

lemma mem_collisionFiber (q : ℕ) (R : ℝ) (a : GaussianResidues.Residue q)
    (z : GaussianInt) :
    z ∈ collisionFiber q R a ↔
      z ∈ HighCollisionCover.collisionVectors q R ∧ GaussianNorm.residue q z = a := by
  exact mem_filter

/-- Every actual collision belongs to exactly one residue fiber. -/
theorem sum_collisionFiber_card (q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∑ a ∈ LowPalette.allResidues q hq, (collisionFiber q R a).card =
      (HighCollisionCover.collisionVectors q R).card := by
  exact (card_eq_sum_card_fiberwise
    (f := GaussianNorm.residue q)
    (s := HighCollisionCover.collisionVectors q R)
    (t := LowPalette.allResidues q hq)
    (fun z _ => LowPalette.mem_allResidues q hq (GaussianNorm.residue q z))).symm

theorem sum_collisionFiber_card_real (q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∑ a ∈ LowPalette.allResidues q hq, ((collisionFiber q R a).card : ℝ) =
      ((HighCollisionCover.collisionVectors q R).card : ℝ) := by
  exact_mod_cast sum_collisionFiber_card q hq R


/-- Low residues are exceptional for their actual distinct-norm palette. -/
def badLow (q : ℕ) (hq : 0 < q) (R H : ℝ) : Finset (GaussianResidues.Residue q) :=
  (LowPalette.allResidues q hq).filter
    (fun a => H < ((LowPalette.normPalette a R).card : ℝ))

/-- High residues are exceptional for their actual colliding-vector population. -/
def badHigh (q : ℕ) (hq : 0 < q) (R H : ℝ) : Finset (GaussianResidues.Residue q) :=
  (LowPalette.allResidues q hq).filter
    (fun a => H < ((collisionFiber q R a).card : ℝ))

lemma mem_badLow (q : ℕ) (hq : 0 < q) (R H : ℝ)
    (a : GaussianResidues.Residue q) :
    a ∈ badLow q hq R H ↔ H < ((LowPalette.normPalette a R).card : ℝ) := by
  simp [badLow, LowPalette.mem_allResidues]

lemma mem_badHigh (q : ℕ) (hq : 0 < q) (R H : ℝ)
    (a : GaussianResidues.Residue q) :
    a ∈ badHigh q hq R H ↔ H < ((collisionFiber q R a).card : ℝ) := by
  simp [badHigh, LowPalette.mem_allResidues]

lemma palette_card_le_of_not_badLow {q : ℕ} {hq : 0 < q} {R H : ℝ}
    {a : GaussianResidues.Residue q} (ha : a ∉ badLow q hq R H) :
    ((LowPalette.normPalette a R).card : ℝ) ≤ H :=
  le_of_not_gt (fun h => ha ((mem_badLow q hq R H a).mpr h))

lemma collisionFiber_card_le_of_not_badHigh {q : ℕ} {hq : 0 < q} {R H : ℝ}
    {a : GaussianResidues.Residue q} (ha : a ∉ badHigh q hq R H) :
    ((collisionFiber q R a).card : ℝ) ≤ H :=
  le_of_not_gt (fun h => ha ((mem_badHigh q hq R H a).mpr h))

/-- Finite Markov inequality, proved directly from the actual nonnegative sum. -/
private theorem card_filter_mul_le_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (H : ℝ) :
    ((s.filter (fun a => H < f a)).card : ℝ) * H ≤ ∑ a ∈ s, f a := by
  calc
    _ = ∑ _a ∈ s.filter (fun a => H < f a), H := by simp
    _ ≤ ∑ a ∈ s.filter (fun a => H < f a), f a :=
      sum_le_sum (fun a ha => (mem_filter.mp ha).2.le)
    _ ≤ ∑ a ∈ s, f a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a ha _ => hf a ha)

/-- No distribution premise is needed; even the threshold need not be positive. -/
theorem badLow_card_mul_le (q : ℕ) (hq : 0 < q) (R H : ℝ) :
    ((badLow q hq R H).card : ℝ) * H ≤ LowPalette.aggregate q hq R := by
  exact card_filter_mul_le_sum (LowPalette.allResidues q hq)
    (fun a => ((LowPalette.normPalette a R).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) H

theorem badHigh_card_mul_le (q : ℕ) (hq : 0 < q) (R H : ℝ) :
    ((badHigh q hq R H).card : ℝ) * H ≤
      ((HighCollisionCover.collisionVectors q R).card : ℝ) := by
  have h := card_filter_mul_le_sum (LowPalette.allResidues q hq)
    (fun a => ((collisionFiber q R a).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) H
  rw [sum_collisionFiber_card_real] at h
  exact h

/-- Cancellation uses the positive threshold, never the error rate. -/
private theorem normalized_markov {B A C Q L τ R : ℝ}
    (hC : 0 < C) (hQ : 0 < Q) (hL : 0 < L) (hτ : 0 < τ)
    (hR : R = C * Q * L) (h : B * (τ * L ^ 2) ≤ A) :
    B / Q ^ 2 ≤ C ^ 2 * A / R ^ 2 / τ := by
  have hH : 0 < τ * L ^ 2 := mul_pos hτ (sq_pos_of_pos hL)
  calc
    B / Q ^ 2 ≤ (A / (τ * L ^ 2)) / Q ^ 2 :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hH).mpr h) (sq_nonneg Q)
    _ = C ^ 2 * A / R ^ 2 / τ := by
      rw [hR]
      field_simp [hC.ne', hQ.ne', hL.ne', hτ.ne']
      <;> ring

/-- The precise low-residue fraction at the actual coarse radius. -/
theorem badLow_normalized (q : ℕ) (hq : 0 < q) {C L τ R : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hτ : 0 < τ)
    (hR : R = C * (q : ℝ) * L) :
    ((badLow q hq R (τ * L ^ 2)).card : ℝ) / (q : ℝ) ^ 2 ≤
      C ^ 2 * LowPalette.aggregate q hq R / R ^ 2 / τ := by
  exact normalized_markov hC (by exact_mod_cast hq) hL hτ hR
    (badLow_card_mul_le q hq R (τ * L ^ 2))

/-- The precise high-residue fraction, using the actual collision population. -/
theorem badHigh_normalized (q : ℕ) (hq : 0 < q) {C L τ R : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hτ : 0 < τ)
    (hR : R = C * (q : ℝ) * L) :
    ((badHigh q hq R (τ * L ^ 2)).card : ℝ) / (q : ℝ) ^ 2 ≤
      C ^ 2 * ((HighCollisionCover.collisionVectors q R).card : ℝ) / R ^ 2 / τ := by
  exact normalized_markov hC (by exact_mod_cast hq) hL hτ hR
    (badHigh_card_mul_le q hq R (τ * L ^ 2))

/-- Actual unit classes whose oblique projection vanishes. -/
def badProjectedUnits (q : ℕ) (hq : 0 < q) (L : ZMod q) :
    Finset (GaussianResidues.Residue q) :=
  (LowPalette.allResidues q hq).filter fun a =>
    IsUnit a ∧ L * (GaussianResidues.coordinates q a).1 +
      (GaussianResidues.coordinates q a).2 = 0

lemma mem_badProjectedUnits (q : ℕ) (hq : 0 < q) (L : ZMod q)
    (a : GaussianResidues.Residue q) :
    a ∈ badProjectedUnits q hq L ↔ IsUnit a ∧
      L * (GaussianResidues.coordinates q a).1 +
        (GaussianResidues.coordinates q a).2 = 0 := by
  simp [badProjectedUnits, LowPalette.mem_allResidues]

/-- The unit restriction can only reduce the actual linear-fiber cardinality. -/
theorem badProjectedUnits_card_le (p : ℕ) (hp : p.Prime) (L : ZMod p) :
    (badProjectedUnits p hp.pos L).card ≤ p := by
  letI : Finite (GaussianResidues.Residue p) :=
    GaussianResidues.finite_residue p hp.pos
  let f : {a // a ∈ badProjectedUnits p hp.pos L} →
      {a : GaussianResidues.Residue p //
        L * (GaussianResidues.coordinates p a).1 +
          (GaussianResidues.coordinates p a).2 = 0} :=
    fun a => ⟨a.1, ((mem_badProjectedUnits p hp.pos L a.1).mp a.2).2⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : {a : GaussianResidues.Residue p //
      L * (GaussianResidues.coordinates p a).1 +
        (GaussianResidues.coordinates p a).2 = 0} => x.1) hab)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at h
  exact h.trans (GaussianResidues.card_bad_projection_prime p hp L)

end DistanceCounts.ResidueExceptions
end
end

-- Source: DistanceCounts/CoarseConditions.lean
section
/-! Actual finite arithmetic conditions used by the geometric coarse configuration. -/

noncomputable section

namespace DistanceCounts.CoarseConditions

open CoarseGrid PairModulus

/-- One disk contains every scaled difference for a fixed pair of blocks. -/
def pairRadius {t : ℕ} (L : ℕ) (p : Fin t ⊕ Fin t → ℕ) (b c : Fin t × Fin t) : ℝ :=
  6 * (modulus p b c : ℝ) * L

/-- The canonical class of the signed offset numerator; grid terms do not affect it. -/
def pairResidue {t : ℕ} (p : Fin t ⊕ Fin t → ℕ) (z : Fin t ⊕ Fin t → GaussianInt)
    (b c : Fin t × Fin t) : GaussianResidues.Residue (modulus p b c) :=
  GaussianNorm.residue (modulus p b c) (numerator p z b c)

/-- These are actual palette and collision-fiber cardinalities, not a coarse-count assumption. -/
def PaletteBounds (s L : ℕ) (p : Fin (2 * s) ⊕ Fin (2 * s) → ℕ)
    (z : Fin (2 * s) ⊕ Fin (2 * s) → GaussianInt) (ε : ℝ) : Prop :=
  ∀ b c : Fin (2 * s) × Fin (2 * s),
    if (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val then
      ((ResidueExceptions.collisionFiber (modulus p b c) (pairRadius L p b c)
        (pairResidue p z b c)).card : ℝ) ≤ ε * (L : ℝ) ^ 2
    else
      ((LowPalette.normPalette (pairResidue p z b c) (pairRadius L p b c)).card : ℝ) ≤
        ε * (L : ℝ) ^ 2


end DistanceCounts.CoarseConditions
end
end

-- Inert primes with the prescribed logarithmic scales.
section

noncomputable section

open Filter Finset
open scoped Topology Classical

namespace DistanceCounts.PrimeScaleFamilies

lemma tendsto_log_nat : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_loglog_nat :
    Tendsto (fun L : ℕ => Real.log (Real.log L)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private def radix : ℕ := Classical.choose ElementaryProgressions.inert_interval

private theorem radix_ge_two : 2 ≤ radix :=
  (Classical.choose_spec ElementaryProgressions.inert_interval).1

private theorem radix_pos : 0 < radix := by have := radix_ge_two; omega

private def primeThreshold : ℕ := 1

private lemma prime_interval (n : ℕ) (hn : primeThreshold ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n ≤ p ∧ p < radix * n :=
  (Classical.choose_spec ElementaryProgressions.inert_interval).2 n hn

/-- One fixed injective rank is used even when several requested exponents coincide. -/
def rank {I : Type*} [Fintype I] (i : I) : ℕ := (Fintype.equivFin I i).val

lemma rank_injective {I : Type*} [Fintype I] :
    Function.Injective (rank (I := I)) := by
  intro i j h
  apply (Fintype.equivFin I).injective
  exact Fin.ext h

private def base (w : ℝ) (L : ℕ) : ℕ :=
  max primeThreshold ⌊(Real.log L) ^ w⌋₊

private def endpoint {I : Type*} [Fintype I] (w : I → ℝ) (L : ℕ) (i : I) : ℕ :=
  radix ^ rank i * base (w i) L

private lemma endpoint_large {I : Type*} [Fintype I]
    (w : I → ℝ) (L : ℕ) (i : I) : primeThreshold ≤ endpoint w L i := by
  have hp : 1 ≤ radix ^ rank i := by
    have : 0 < radix ^ rank i := pow_pos radix_pos _
    omega
  have hb : primeThreshold ≤ base (w i) L := le_max_left _ _
  apply hb.trans
  change base (w i) L ≤ radix ^ rank i * base (w i) L
  simpa only [one_mul] using (Nat.mul_le_mul_right (base (w i) L) hp)

/-- Every value, including at the finitely many small inputs, is an actual inert prime. -/
def primeFamily {I : Type*} [Fintype I] (w : I → ℝ) (L : ℕ) (i : I) : ℕ :=
  Classical.choose (prime_interval (endpoint w L i) (endpoint_large w L i))

lemma primeFamily_spec {I : Type*} [Fintype I] (w : I → ℝ) (L : ℕ) (i : I) :
    (primeFamily w L i).Prime ∧ primeFamily w L i % 4 = 3 ∧
      endpoint w L i ≤ primeFamily w L i ∧
      primeFamily w L i < radix * endpoint w L i :=
  Classical.choose_spec (prime_interval (endpoint w L i) (endpoint_large w L i))

lemma primeFamily_prime {I : Type*} [Fintype I] (w : I → ℝ) (L : ℕ) (i : I) :
    (primeFamily w L i).Prime := (primeFamily_spec w L i).1

lemma primeFamily_mod_four {I : Type*} [Fintype I] (w : I → ℝ) (L : ℕ) (i : I) :
    primeFamily w L i % 4 = 3 := (primeFamily_spec w L i).2.1

private lemma eventually_base_bounds {w : ℝ} (hw : 0 < w) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log L) ^ w / 2 ≤ (base w L : ℝ) ∧
        (base w L : ℝ) ≤ (Real.log L) ^ w := by
  have ht := (tendsto_rpow_atTop hw).comp tendsto_log_nat
  filter_upwards [ht.eventually (eventually_ge_atTop
    (max (primeThreshold : ℝ) 2))] with L hL
  have hN : (primeThreshold : ℝ) ≤ (Real.log L) ^ w := (le_max_left _ _).trans hL
  have htwo : (2 : ℝ) ≤ (Real.log L) ^ w := (le_max_right _ _).trans hL
  have hfloor : primeThreshold ≤ ⌊(Real.log L) ^ w⌋₊ := Nat.le_floor hN
  rw [base, max_eq_right hfloor]
  constructor
  · have := Nat.lt_floor_add_one ((Real.log L) ^ w)
    linarith
  · exact Nat.floor_le (by linarith)

private lemma log_power_limit (a w : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℕ => Real.log (a * (Real.log L) ^ w) /
      Real.log (Real.log L)) atTop (𝓝 w) := by
  have h : Tendsto (fun L : ℕ => Real.log a / Real.log (Real.log L) + w)
      atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_loglog_nat).add_const w
  apply h.congr'
  filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))] with L hl hll
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hl w).ne', Real.log_rpow hl]
  field_simp
  <;> ring

lemma tendsto_primeFamily_log {I : Type*} [Fintype I] (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (i : I) :
    Tendsto (fun L : ℕ => Real.log (primeFamily w L i) /
      Real.log (Real.log L)) atTop (𝓝 (w i)) := by
  have hrad : 0 < (radix : ℝ) := by exact_mod_cast radix_pos
  have hb : ∀ᶠ L : ℕ in atTop,
      ((radix : ℝ) ^ rank i / 2) * (Real.log L) ^ w i ≤ (primeFamily w L i : ℝ) ∧
      (primeFamily w L i : ℝ) ≤ ((radix : ℝ) * (radix : ℝ) ^ rank i) * (Real.log L) ^ w i := by
    filter_upwards [eventually_base_bounds (hw i)] with L hL
    have hp := primeFamily_spec w L i
    dsimp [endpoint] at hp
    have hlo : (radix : ℝ) ^ rank i * (base (w i) L : ℝ) ≤ primeFamily w L i := by
      exact_mod_cast hp.2.2.1
    have hhi : (primeFamily w L i : ℝ) < (radix : ℝ) * ((radix : ℝ) ^ rank i * (base (w i) L : ℝ)) := by
      exact_mod_cast hp.2.2.2
    constructor
    · have := mul_le_mul_of_nonneg_left hL.1 (show 0 ≤ (radix : ℝ) ^ rank i by positivity)
      nlinarith
    · have hbound := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL.2 (pow_nonneg hrad.le (rank i))) hrad.le
      exact (hhi.le.trans hbound).trans_eq (by ring)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_power_limit ((radix : ℝ) ^ rank i / 2) (w i) (by positivity))
    (log_power_limit ((radix : ℝ) * (radix : ℝ) ^ rank i) (w i) (by positivity))
  · filter_upwards [hb, tendsto_log_nat.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hl hll
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hL.1) hll.le
  · filter_upwards [hb, tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL hll
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (primeFamily_prime w L i).pos) hL.2) hll.le

private lemma primeFamily_lt_of_equal_weight {I : Type*} [Fintype I]
    (w : I → ℝ) (L : ℕ) {i j : I} (hw : w i = w j) (hr : rank i < rank j) :
    primeFamily w L i < primeFamily w L j := by
  have hp : radix ^ (rank i + 1) ≤ radix ^ rank j :=
    pow_le_pow_right₀ radix_pos (by omega)
  have he : radix * endpoint w L i ≤ endpoint w L j := by
    simpa [endpoint, hw, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      using Nat.mul_le_mul_right (base (w j) L) hp
  exact (primeFamily_spec w L i).2.2.2.trans_le
    (he.trans (primeFamily_spec w L j).2.2.1)

lemma eventually_primeFamily_injective {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ᶠ L : ℕ in atTop, Function.Injective (primeFamily w L) := by
  have hpair : ∀ i j : I, ∀ᶠ L : ℕ in atTop,
      primeFamily w L i = primeFamily w L j → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    by_cases hw' : w i = w j
    · have hr : rank i ≠ rank j := fun h => hij (rank_injective h)
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact Eventually.of_forall fun L h =>
          False.elim ((primeFamily_lt_of_equal_weight w L hw' hr).ne h)
      · exact Eventually.of_forall fun L h =>
          False.elim ((primeFamily_lt_of_equal_weight w L hw'.symm hr).ne h.symm)
    · have h := ((tendsto_primeFamily_log w hw i).sub
        (tendsto_primeFamily_log w hw j)).eventually_ne (sub_ne_zero.mpr hw')
      filter_upwards [h] with L hL heq
      exact False.elim (hL (by rw [heq, sub_self]))
  simpa only [Function.Injective, eventually_all] using hpair

/-- A fixed subset product, retaining its indexing even before eventual distinctness. -/
def subsetModulus {I : Type*} [Fintype I] (w : I → ℝ) (s : Finset I) (L : ℕ) : ℕ :=
  ∏ i ∈ s, primeFamily w L i

lemma subsetModulus_pos {I : Type*} [Fintype I] (w : I → ℝ) (s : Finset I) (L : ℕ) :
    0 < subsetModulus w s L :=
  Finset.prod_pos fun i _ => (primeFamily_prime w L i).pos

lemma tendsto_subsetModulus_log {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) :
    Tendsto (fun L : ℕ => Real.log (subsetModulus w s L) /
      Real.log (Real.log L)) atTop (𝓝 (∑ i ∈ s, w i)) := by
  have h := tendsto_finset_sum s (fun i _ => tendsto_primeFamily_log w hw i)
  convert h using 1
  ext L
  rw [subsetModulus, Nat.cast_prod, Real.log_prod, Finset.sum_div]
  intro i _
  exact_mod_cast (primeFamily_prime w L i).ne_zero

/-- Exponent convergence implies both power windows, including when the exponent is zero. -/
lemma eventually_power_window {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ L : ℕ in atTop, 0 < f L)
    (h : Tendsto (fun L : ℕ => Real.log (f L) / Real.log (Real.log L))
      atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log L) ^ (a - ε) ≤ f L ∧ f L ≤ (Real.log L) ^ (a + ε) := by
  filter_upwards [hf, h.eventually (lt_mem_nhds (show a - ε < a by linarith)),
    h.eventually (gt_mem_nhds (show a < a + ε by linarith)),
    tendsto_log_nat.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))]
    with L hf hl hu hx hxx
  constructor
  · exact (Real.rpow_le_iff_le_log hx hf).2 ((lt_div_iff₀ hxx).1 hl).le
  · exact (Real.le_rpow_iff_log_le hf hx).2 ((div_lt_iff₀ hxx).1 hu).le

lemma eventually_subsetModulus_window {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log L) ^ ((∑ i ∈ s, w i) - ε) ≤ (subsetModulus w s L : ℝ) ∧
      (subsetModulus w s L : ℝ) ≤ (Real.log L) ^ ((∑ i ∈ s, w i) + ε) :=
  eventually_power_window (Eventually.of_forall fun L => by
    exact_mod_cast subsetModulus_pos w s L) (tendsto_subsetModulus_log w hw s) hε

/-- The radius used to place a full modulus-scaled lattice box in a disk. -/
def radius {I : Type*} [Fintype I] (w : I → ℝ) (s : Finset I) (C : ℝ) (L : ℕ) : ℝ :=
  C * subsetModulus w s L * L

lemma tendsto_radius {I : Type*} [Fintype I] (w : I → ℝ)
    (s : Finset I) {C : ℝ} (hC : 0 < C) :
    Tendsto (radius w s C) atTop atTop := by
  apply tendsto_atTop_mono _ (Tendsto.const_mul_atTop hC
    (tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop))
  intro L
  have hq : (1 : ℝ) ≤ subsetModulus w s L := by
    exact_mod_cast (Nat.succ_le_iff.mpr (subsetModulus_pos w s L))
  dsimp [radius]
  exact mul_le_mul_of_nonneg_right (show C ≤ C * (subsetModulus w s L : ℝ) by
    nlinarith) (Nat.cast_nonneg L)

lemma tendsto_radius_log {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun L : ℕ => Real.log (radius w s C L) / Real.log L)
      atTop (𝓝 1) := by
  have hsmall : Tendsto (fun L : ℕ => Real.log (Real.log L) / Real.log L)
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_nat
  have hq : Tendsto (fun L : ℕ => Real.log (subsetModulus w s L) / Real.log L)
      atTop (𝓝 0) := by
    have h := (tendsto_subsetModulus_log w hw s).mul hsmall
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))]
      with L hL
    exact div_mul_div_cancel₀ hL.ne'
  have h := ((tendsto_const_nhds.div_atTop tendsto_log_nat
    (a := Real.log C)).add hq).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_log_nat.eventually (eventually_gt_atTop (0 : ℝ))] with L hL hl
  have hq0 : (subsetModulus w s L : ℝ) ≠ 0 := by
    exact_mod_cast (subsetModulus_pos w s L).ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [radius, Real.log_mul (mul_ne_zero hC.ne' hq0) hL0,
    Real.log_mul hC.ne' hq0]
  field_simp
  <;> ring

private lemma tendsto_log_ratio {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun L => f L / g L) atTop (𝓝 1)) :
    Tendsto (fun L => Real.log (f L) / Real.log (g L)) atTop (𝓝 1) := by
  have hl := h.log one_ne_zero
  simp only [Real.log_one] at hl
  have hh := (hl.div_atTop (Real.tendsto_log_atTop.comp hg)).add_const 1
  simp only [Function.comp_def, zero_add] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop (0 : ℝ)),
    hg.eventually (eventually_gt_atTop (1 : ℝ))] with L hfL hgL
  rw [Real.log_div hfL.ne' (zero_lt_one.trans hgL).ne']
  have := (Real.log_pos hgL).ne'
  field_simp
  <;> ring

lemma tendsto_radius_loglog {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun L : ℕ => Real.log (Real.log (radius w s C L)) /
      Real.log (Real.log L)) atTop (𝓝 1) :=
  tendsto_log_ratio (Real.tendsto_log_atTop.comp (tendsto_radius w s hC))
    tendsto_log_nat (tendsto_radius_log w hw s hC)

lemma tendsto_subsetModulus_log_radius {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun L : ℕ => Real.log (subsetModulus w s L) /
      Real.log (Real.log (radius w s C L))) atTop (𝓝 (∑ i ∈ s, w i)) := by
  have h := (tendsto_subsetModulus_log w hw s).div
    (tendsto_radius_loglog w hw s hC) one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [tendsto_loglog_nat.eventually (eventually_gt_atTop (0 : ℝ))]
    with L hL
  exact div_div_div_cancel_right₀ hL.ne' _ _

lemma eventually_subsetModulus_radius_window {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s : Finset I) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      (Real.log (radius w s C L)) ^ ((∑ i ∈ s, w i) - ε) ≤
        (subsetModulus w s L : ℝ) ∧
      (subsetModulus w s L : ℝ) ≤
        (Real.log (radius w s C L)) ^ ((∑ i ∈ s, w i) + ε) := by
  have h := tendsto_subsetModulus_log_radius w hw s hC
  have hl := Real.tendsto_log_atTop.comp (tendsto_radius w s hC)
  have hll := Real.tendsto_log_atTop.comp hl
  filter_upwards [
    h.eventually (lt_mem_nhds (show (∑ i ∈ s, w i) - ε < ∑ i ∈ s, w i by linarith)),
    h.eventually (gt_mem_nhds (show (∑ i ∈ s, w i) < (∑ i ∈ s, w i) + ε by linarith)),
    hl.eventually (eventually_gt_atTop (0 : ℝ)),
    hll.eventually (eventually_gt_atTop (0 : ℝ))] with L hlo hhi hx hxx
  have hq : (0 : ℝ) < subsetModulus w s L := by
    exact_mod_cast subsetModulus_pos w s L
  exact ⟨(Real.rpow_le_iff_le_log hx hq).2 ((lt_div_iff₀ hxx).1 hlo).le,
    (Real.le_rpow_iff_log_le hq hx).2 ((div_lt_iff₀ hxx).1 hhi).le⟩

/-- The finite-type form needs no preselected enumeration and no distinctness of weights. -/
theorem exists_prime_family {I : Type*} [Finite I] (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ P : ℕ → I → ℕ,
      (∀ L i, (P L i).Prime ∧ P L i % 4 = 3) ∧
      (∀ᶠ L : ℕ in atTop, Function.Injective (P L)) ∧
      ∀ i, Tendsto (fun L : ℕ => Real.log (P L i) / Real.log (Real.log L))
        atTop (𝓝 (w i)) := by
  letI := Fintype.ofFinite I
  exact ⟨primeFamily w, fun L i => ⟨primeFamily_prime w L i, primeFamily_mod_four w L i⟩,
    eventually_primeFamily_injective w hw, tendsto_primeFamily_log w hw⟩

end DistanceCounts.PrimeScaleFamilies
end
end


-- Source: DistanceCounts/GaussianLogWeight.lean
section
/-! Reciprocal logarithmic weights on the actual nonzero Gaussian lattice.
The finite dyadic cover includes the final shell and the norm-one units. -/

noncomputable section

namespace DistanceCounts.GaussianLogWeight

open Finset GaussianMass
open scoped Classical

/-- The summand, with the squared outer radius as parameter. -/
def weight (X : ℝ) (z : GaussianInt) : ℝ :=
  1 / ((z.norm.natAbs : ℝ) * Real.log (X / z.norm.natAbs))

lemma norm_one_le {z : GaussianInt} (hz : z ≠ 0) :
    (1 : ℝ) ≤ z.norm.natAbs := by
  have h : 0 < z.norm.natAbs :=
    Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz)
  exact_mod_cast Nat.succ_le_of_lt h

/-- Removing the origin gives a population bound valid even below norm one. -/
lemma representatives_card_le {D : ℝ} (hD : 0 ≤ D) :
    ((representatives D).card : ℝ) ≤ 9 * Real.pi * D := by
  have h := GaussianDivisibility.divisorDisk_erase_zero_card_upper
    (1 : GaussianInt) one_ne_zero (Real.sqrt_nonneg D)
  simpa [GaussianDivisibility.divisorDisk, GaussianDivisibility.normMass,
    representatives, Real.sq_sqrt hD] using h

lemma denominator_pos {X : ℝ} (hX : 0 < X) {z : GaussianInt}
    (hz : z ∈ representatives (X / 2)) :
    0 < (z.norm.natAbs : ℝ) * Real.log (X / z.norm.natAbs) := by
  obtain ⟨hz0, hzX⟩ := (mem_representatives (by positivity) z).mp hz
  have hn : (0 : ℝ) < z.norm.natAbs := lt_of_lt_of_le zero_lt_one (norm_one_le hz0)
  apply mul_pos hn (Real.log_pos _)
  apply (lt_div_iff₀ hn).mpr
  linarith

lemma weight_nonneg {X : ℝ} (hX : 0 < X) {z : GaussianInt}
    (hz : z ∈ representatives (X / 2)) : 0 ≤ weight X z :=
  (one_div_pos.mpr (denominator_pos hX hz)).le

/-- Shell `k` has norms in `(X/2^(k+1), X/2^k]`. Restricting to
`representatives (X/2)` makes positivity uniform in every finite sum. -/
def shell (X : ℝ) (k : ℕ) : Finset GaussianInt :=
  (representatives (X / 2)).filter (fun z =>
    X / (2 : ℝ) ^ (k + 1) < z.norm.natAbs ∧
      (z.norm.natAbs : ℝ) ≤ X / (2 : ℝ) ^ k)

/-- Genuine finite shell coverage: the norm lower bound one supplies the
upper index, so there is no discarded tail or exceptional unit contribution. -/
lemma shell_cover {X : ℝ} (hX : 0 < X) {z : GaussianInt}
    (hz : z ∈ representatives (X / 2)) :
    ∃ k ∈ Icc 1 ⌊Real.log X / Real.log 2⌋₊, z ∈ shell X k := by
  obtain ⟨hz0, hzX⟩ := (mem_representatives (by positivity) z).mp hz
  have hn1 := norm_one_le hz0
  have hn : (0 : ℝ) < z.norm.natAbs := by linarith
  have hratio : (2 : ℝ) ≤ X / z.norm.natAbs := by
    apply (le_div_iff₀ hn).mpr
    linarith
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ X / z.norm.natAbs by linarith) (show (1 : ℝ) < 2 by norm_num)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp only [hk0, zero_add, pow_one] at hkhi
    linarith
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hp' : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hrX : X / z.norm.natAbs ≤ X := by
    apply (div_le_iff₀ hn).mpr
    nlinarith
  have hlog := Real.log_le_log hp (hklo.trans hrX)
  rw [Real.log_pow] at hlog
  have hkN : k ≤ ⌊Real.log X / Real.log 2⌋₊ :=
    Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog)
  refine ⟨k, mem_Icc.mpr ⟨hk1, hkN⟩, mem_filter.mpr ⟨hz, ?_, ?_⟩⟩
  · apply (div_lt_iff₀ hp').mpr
    have ht := (div_lt_iff₀ hn).mp hkhi
    nlinarith
  · apply (le_div_iff₀ hp).mpr
    have ht := (le_div_iff₀ hn).mp hklo
    nlinarith

/-- Every nonempty dyadic shell costs at most a constant times `1/k`.
The lattice bound remains valid if its upper radius falls below norm one. -/
lemma shell_sum_le {X : ℝ} (hX : 0 < X) {k : ℕ} (hk : 1 ≤ k) :
    (∑ z ∈ shell X k, weight X z) ≤
      (18 * Real.pi / Real.log 2) / k := by
  let D : ℝ := X / (2 : ℝ) ^ k
  let L : ℝ := (k : ℝ) * Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL : 0 < L := mul_pos hk0 (Real.log_pos (by norm_num))
  have hterm (z : GaussianInt) (hz : z ∈ shell X k) :
      weight X z ≤ 2 / (D * L) := by
    obtain ⟨hzA, hzlo, hzhi⟩ := mem_filter.mp hz
    have hn : (0 : ℝ) < z.norm.natAbs := by
      have hz0 := ((mem_representatives (by positivity) z).mp hzA).1
      linarith [norm_one_le hz0]
    have hlo : D / 2 ≤ (z.norm.natAbs : ℝ) := by
      have he : X / (2 : ℝ) ^ (k + 1) = D / 2 := by
        dsimp [D]
        rw [pow_succ, div_mul_eq_div_div]
      rw [he] at hzlo
      exact hzlo.le
    have hratio : (2 : ℝ) ^ k ≤ X / z.norm.natAbs := by
      apply (le_div_iff₀ hn).mpr
      have ht := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp hzhi
      nlinarith
    have hlog : L ≤ Real.log (X / z.norm.natAbs) := by
      have ht := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hratio
      simpa only [Real.log_pow] using ht
    have hden : D * L / 2 ≤
        (z.norm.natAbs : ℝ) * Real.log (X / z.norm.natAbs) := by
      calc
        D * L / 2 = (D / 2) * L := by ring
        _ ≤ (z.norm.natAbs : ℝ) * Real.log (X / z.norm.natAbs) :=
          mul_le_mul hlo hlog hL.le (le_of_lt hn)
    calc
      weight X z ≤ 1 / (D * L / 2) :=
        one_div_le_one_div_of_le (by positivity) hden
      _ = 2 / (D * L) := by field_simp
  have hsub : shell X k ⊆ representatives D := by
    intro z hz
    obtain ⟨hzA, _, hzhi⟩ := mem_filter.mp hz
    exact (mem_representatives hD.le z).mpr
      ⟨((mem_representatives (by positivity) z).mp hzA).1, hzhi⟩
  have hc : ((shell X k).card : ℝ) ≤ 9 * Real.pi * D := by
    calc
      _ ≤ ((representatives D).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ _ := representatives_card_le hD.le
  calc
    (∑ z ∈ shell X k, weight X z) ≤ ∑ _z ∈ shell X k, 2 / (D * L) :=
      sum_le_sum hterm
    _ = ((shell X k).card : ℝ) * (2 / (D * L)) := by simp
    _ ≤ (9 * Real.pi * D) * (2 / (D * L)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (18 * Real.pi / Real.log 2) / k := by
      dsimp [L]
      field_simp [ne_of_gt hD, ne_of_gt hk0,
        ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      <;> ring

/-- The lattice estimate at squared radius `X`, before rescaling its logarithms. -/
theorem sum_le_log_log_quotient {X : ℝ} (hX : 2 ≤ X) :
    (∑ z ∈ representatives (X / 2), weight X z) ≤
      (18 * Real.pi / Real.log 2) *
        (1 + Real.log (Real.log X / Real.log 2)) := by
  have hX0 : 0 < X := by linarith
  let N := ⌊Real.log X / Real.log 2⌋₊
  have hcover : (∑ z ∈ representatives (X / 2), weight X z) ≤
      ∑ k ∈ Icc 1 N, ∑ z ∈ shell X k, weight X z := by
    simp only [shell, sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro z hz
    obtain ⟨k, hk, hzk⟩ := shell_cover hX0 hz
    have hp := (mem_filter.mp hzk).2
    calc
      weight X z = (if X / (2 : ℝ) ^ (k + 1) < z.norm.natAbs ∧
          (z.norm.natAbs : ℝ) ≤ X / (2 : ℝ) ^ k then weight X z else 0) := by
        rw [if_pos hp]
      _ ≤ _ := single_le_sum (s := Icc 1 N) (a := k)
        (f := fun i : ℕ => if X / (2 : ℝ) ^ (i + 1) < z.norm.natAbs ∧
          (z.norm.natAbs : ℝ) ≤ X / (2 : ℝ) ^ i then weight X z else 0)
        (fun i _ => by
          split_ifs <;> first | exact weight_nonneg hX0 hz | exact le_rfl) hk
  have hL : 1 ≤ Real.log X / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  have hhar : (∑ k ∈ Icc 1 N, (18 * Real.pi / Real.log 2) / k) =
      (18 * Real.pi / Real.log 2) * (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      mul_sum, div_eq_mul_inv]
  calc
    _ ≤ ∑ k ∈ Icc 1 N, (18 * Real.pi / Real.log 2) / k :=
      hcover.trans (sum_le_sum fun k hk => shell_sum_le hX0 (mem_Icc.mp hk).1)
    _ = _ := hhar
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (harmonic_floor_le_one_add_log _ hL) (by positivity)

/-- An absolute constant for the actual-vector reciprocal logarithmic sum. -/
theorem reciprocal_log_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      (∑ z ∈ representatives (R ^ 2 / 2),
        1 / ((z.norm.natAbs : ℝ) * Real.log (R ^ 2 / z.norm.natAbs))) ≤
          C * (1 + Real.log (Real.log R)) := by
  let K : ℝ := 18 * Real.pi / Real.log 2
  let B : ℝ := 2 + |Real.log (2 / Real.log 2)|
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨K * B, mul_pos hK hB, ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hR0 : 0 < R := by linarith
  have hlogR : 1 ≤ Real.log R := by
    have h := Real.log_le_log (Real.exp_pos 1) hR
    simpa using h
  have hlogR0 : 0 < Real.log R := by linarith
  have hll : 0 ≤ Real.log (Real.log R) := Real.log_nonneg hlogR
  have hX : 2 ≤ R ^ 2 := by nlinarith
  have he : Real.log (Real.log (R ^ 2) / Real.log 2) =
      Real.log (2 / Real.log 2) + Real.log (Real.log R) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show 2 * Real.log R / Real.log 2 =
      (2 / Real.log 2) * Real.log R by ring,
      Real.log_mul (ne_of_gt (div_pos (by norm_num) hl2)) (ne_of_gt hlogR0)]
  have habs := le_abs_self (Real.log (2 / Real.log 2))
  have hbnd : 1 + Real.log (2 / Real.log 2) + Real.log (Real.log R) ≤
      B * (1 + Real.log (Real.log R)) := by
    dsimp [B]
    nlinarith [abs_nonneg (Real.log (2 / Real.log 2)),
      mul_nonneg (abs_nonneg (Real.log (2 / Real.log 2))) hll]
  have hs := sum_le_log_log_quotient hX
  rw [he] at hs
  change (∑ z ∈ representatives (R ^ 2 / 2), weight (R ^ 2) z) ≤ _
  calc
    _ ≤ K * (1 + (Real.log (2 / Real.log 2) + Real.log (Real.log R))) := hs
    _ ≤ K * (B * (1 + Real.log (Real.log R))) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_assoc] using hbnd) hK.le
    _ = _ := by ring

/-- Positive-sum enlargement, on the actual supports, handles every `Y ≥ 2`. -/
theorem reciprocal_log_sum_bound_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ Y : ℝ, 2 ≤ Y →
      (∑ z ∈ representatives (R ^ 2 / Y),
        1 / ((z.norm.natAbs : ℝ) * Real.log (R ^ 2 / z.norm.natAbs))) ≤
          C * (1 + Real.log (Real.log R)) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_log_sum_bound
  refine ⟨C, hC, ?_⟩
  intro R hR Y hY
  have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR
  have hY0 : 0 < Y := by linarith
  have hcut : R ^ 2 / Y ≤ R ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg R) (by norm_num) hY
  have hsub : representatives (R ^ 2 / Y) ⊆ representatives (R ^ 2 / 2) := by
    intro z hz
    obtain ⟨hz0, hzn⟩ := (mem_representatives (by positivity) z).mp hz
    exact (mem_representatives (by positivity) z).mpr ⟨hz0, hzn.trans hcut⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) (hbound R hR)
  intro z hz _
  exact weight_nonneg (sq_pos_of_pos hR0) hz

end DistanceCounts.GaussianLogWeight
end
end

-- Source: DistanceCounts/HighTransitionRates.lean
section
/-! Radius-only decay for the four actual high-transition populations. -/

noncomputable section

namespace DistanceCounts.HighTransitionRates

open Filter Finset
open scoped Topology Classical

/-- Half the strict gap above the transition exponent. -/
def epsilon (c : ℝ) : ℝ := (c - Real.log 2) / 2

/-- The manuscript scales, safely below both the modulus and radius exponents. -/
def kappa (c : ℝ) : ℝ := min c 1 / 8

/-- The actual normal-order upper cutoff. -/
def threshold (R c : ℝ) : ℝ := (Real.log R) ^ (Real.log 2 + epsilon c)

lemma parameters {c : ℝ} (hc : Real.log 2 < c) :
    0 < epsilon c ∧ 0 < kappa c ∧ 0 < 2 * kappa c ∧
      2 * kappa c < min c 1 := by
  have hc0 : 0 < c := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hc
  have hm : 0 < min c 1 := lt_min hc0 zero_lt_one
  dsimp [epsilon, kappa]
  constructor
  · linarith
  constructor
  · positivity
  constructor <;> linarith

/-- The precise exponent conversion needed by the proved prime bound. -/
lemma log_manuscriptY_rpow {R κ : ℝ} (hR : 1 < R) (hκ : 0 < κ) (A : ℝ) :
    (Real.log (GaussianSmoothPart.manuscriptY R κ)) ^ (A / κ) =
      (Real.log R) ^ A := by
  rw [GaussianSmoothPart.manuscriptY, Real.log_exp,
    ← Real.rpow_mul (Real.log_pos hR).le]
  congr 1
  field_simp [ne_of_gt hκ]
  <;> ring

lemma tendsto_manuscriptY {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R => GaussianSmoothPart.manuscriptY R κ) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)

private lemma tendsto_power_ratio {a b : ℝ} (hab : a < b) :
    Tendsto (fun x : ℝ => x ^ a / x ^ b) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx]
  congr 1
  ring

private lemma tendsto_power_ratio_log {a b : ℝ} (hab : a < b) :
    Tendsto (fun x : ℝ => x ^ a / x ^ b * (1 + Real.log x)) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => 1 / x ^ (b - a)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero] using
      (tendsto_power_ratio (a := 0) (b := b - a) (sub_pos.mpr hab))
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr hab)).tendsto_div_nhds_zero
  have h : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (b - a)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, add_div, zero_add] using hi.add hl
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx, show a - b = -(b - a) by ring, Real.rpow_neg hx.le]
  ring

/-- The small-flip majorant retains exactly the manuscript's `log S`. -/
def smallRate (c R : ℝ) : ℝ :=
  (2304 * Real.pi) * (1 + Real.log (GaussianSmoothPart.manuscriptS R (kappa c))) /
    (Real.log R) ^ c

/-- The large-flip majorant uses the genuine reciprocal-log sum, not a harmonic substitute. -/
def largeRate (c C R : ℝ) : ℝ :=
  C * threshold R c / (Real.log R) ^ c * (1 + Real.log (Real.log R))

lemma tendsto_smallRate {c : ℝ} (hc : Real.log 2 < c) :
    Tendsto (smallRate c) atTop (𝓝 0) := by
  unfold smallRate
  have hp := parameters hc
  have hc0 : 0 < c := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hc
  have hk : 2 * kappa c < c := hp.2.2.2.trans_le (min_le_left _ _)
  have h0 := (tendsto_power_ratio (a := 0) hc0).comp Real.tendsto_log_atTop
  have hs := (tendsto_power_ratio hk).comp Real.tendsto_log_atTop
  simpa only [Function.comp_def, Real.rpow_zero, smallRate,
    GaussianSmoothPart.manuscriptS, Real.log_exp, add_div, mul_add,
    mul_div_assoc, zero_add, mul_zero] using (h0.add hs).const_mul (2304 * Real.pi)

lemma tendsto_largeRate {c : ℝ} (hc : Real.log 2 < c) (C : ℝ) :
    Tendsto (largeRate c C) atTop (𝓝 0) := by
  unfold largeRate
  have hexp : Real.log 2 + epsilon c < c := by dsimp [epsilon]; linarith
  have h := (tendsto_power_ratio_log hexp).comp Real.tendsto_log_atTop
  simpa only [Function.comp_def, largeRate, threshold, mul_div_assoc,
    mul_assoc, mul_zero] using h.const_mul C

/-- An explicit error depending only on the radius and fixed constants. Its
first two terms are the actual exceptional densities, not assumed rates. -/
def errorBound (c C R : ℝ) : ℝ :=
  ((GaussianNormalOrder.normalBad R (epsilon c)).card : ℝ) / R ^ 2 +
  ((GaussianSmoothPart.exceptional R (GaussianSmoothPart.manuscriptY R (kappa c))
    (GaussianSmoothPart.manuscriptS R (kappa c))).card : ℝ) / R ^ 2 +
  smallRate c R + largeRate c C R

lemma tendsto_errorBound {c : ℝ} (hc : Real.log 2 < c) (C : ℝ) :
    Tendsto (errorBound c C) atTop (𝓝 0) := by
  unfold errorBound
  have hp := parameters hc
  simpa only [errorBound, zero_add] using
    (((GaussianNormalOrder.tendsto_normalBad_card hp.1).add
      (GaussianSmoothPart.tendsto_exceptional_card hp.2.1)).add
      (tendsto_smallRate hc)).add (tendsto_largeRate hc C)

/-- The complete actual upper bound, with no squarefreeness exclusion. The
small-flip API takes its cutoff before its radius. -/
def upperDensity (q : ℕ) (R c : ℝ) : ℝ :=
  (((GaussianNormalOrder.normalBad R (epsilon c)).card : ℝ) +
    ((GaussianSmoothPart.exceptional R (GaussianSmoothPart.manuscriptY R (kappa c))
      (GaussianSmoothPart.manuscriptS R (kappa c))).card : ℝ) +
    ((SmallFlipLattice.smallFlipDivisibleVectors q
      (GaussianSmoothPart.manuscriptS R (kappa c)) R).card : ℝ) +
    ((LargeFlipCount.largeFlipVectors q R
      (GaussianSmoothPart.manuscriptY R (kappa c)) (threshold R c)).card : ℝ)) / R ^ 2

/-- Uniformity is simultaneous over all real radii and all products of at most
four inert primes in the stated window. The prime bound and reciprocal-log
estimate are proved inputs instantiated here, never hypotheses of this result. -/
theorem exists_uniform_error {c A : ℝ} (hc : Real.log 2 < c) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (errorBound c C) atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop, ∀ q : ℕ, ∀ P : Finset ℕ,
        q = ∏ p ∈ P, p → P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        (Real.log R) ^ c ≤ (q : ℝ) → (q : ℝ) ≤ (Real.log R) ^ A →
        upperDensity q R c ≤ errorBound c C R := by
  have hp := parameters hc
  obtain ⟨C₁, Z₀, hC₁, _hZ₀, hfinite⟩ :=
    LargeFlipCount.largeFlipVectors_card_polylog (A / kappa c) (div_pos hA hp.2.1)
  obtain ⟨C₂, hC₂, hweight⟩ := GaussianLogWeight.reciprocal_log_sum_bound_uniform
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, tendsto_errorBound hc _, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 1),
    (tendsto_manuscriptY hp.2.1).eventually (eventually_ge_atTop (max Z₀ 2))]
    with R hR hRexp hY
  intro q P hqeq hfour hP hqlow hqhigh
  subst q
  let q : ℕ := ∏ p ∈ P, p
  have hq : 0 < q := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hl : 0 < Real.log R := Real.log_pos hR
  have hpow : 0 < (Real.log R) ^ c := Real.rpow_pos_of_pos hl _
  have hT : 0 ≤ threshold R c := (Real.rpow_pos_of_pos hl _).le
  have hS : 1 ≤ GaussianSmoothPart.manuscriptS R (kappa c) :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg hl.le _)
  have hY2 : 2 ≤ GaussianSmoothPart.manuscriptY R (kappa c) :=
    (le_max_right _ _).trans hY
  have hlog1 : 1 ≤ Real.log R := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hRexp
  have hloglog : 0 ≤ 1 + Real.log (Real.log R) := by
    have := Real.log_nonneg hlog1
    linarith
  have hqY : (q : ℝ) ≤
      (Real.log (GaussianSmoothPart.manuscriptY R (kappa c))) ^ (A / kappa c) := by
    rw [log_manuscriptY_rpow hR hp.2.1]
    exact hqhigh
  have hsmall : ((SmallFlipLattice.smallFlipDivisibleVectors q
      (GaussianSmoothPart.manuscriptS R (kappa c)) R).card : ℝ) / R ^ 2 ≤
      smallRate c R := by
    have hb := SmallFlipLattice.smallFlipDivisibleVectors_card_upper q
      (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hq)) hS hR0.le
    have hn : 0 ≤ (2304 * Real.pi) *
        (1 + Real.log (GaussianSmoothPart.manuscriptS R (kappa c))) := by
      have := Real.log_nonneg hS
      positivity
    calc
      _ ≤ ((2304 * Real.pi) * R ^ 2 *
          (1 + Real.log (GaussianSmoothPart.manuscriptS R (kappa c))) / (q : ℝ)) /
          R ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg R)
      _ = (2304 * Real.pi) *
          (1 + Real.log (GaussianSmoothPart.manuscriptS R (kappa c))) / (q : ℝ) := by
        field_simp [ne_of_gt hR0, ne_of_gt hq0]
        <;> ring
      _ ≤ smallRate c R := div_le_div_of_nonneg_left hn hpow hqlow
  have hlarge : ((LargeFlipCount.largeFlipVectors q R
      (GaussianSmoothPart.manuscriptY R (kappa c)) (threshold R c)).card : ℝ) /
      R ^ 2 ≤ largeRate c (C₁ * C₂) R := by
    have hb := hfinite P hfour hP R _ _ hR0.le hY hT hqY
    have hw := hweight R hRexp (GaussianSmoothPart.manuscriptY R (kappa c)) hY2
    have hw' : (∑ u ∈ GaussianMass.representatives
        (R ^ 2 / GaussianSmoothPart.manuscriptY R (kappa c)),
        1 / (GaussianDivisibility.normMass u *
          Real.log (R ^ 2 / GaussianDivisibility.normMass u))) ≤
        C₂ * (1 + Real.log (Real.log R)) := hw
    have hcoef : 0 ≤ C₁ * (threshold R c / (q : ℝ)) * R ^ 2 := by positivity
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hw' hcoef)
    have hn : 0 ≤ (C₁ * C₂) * threshold R c * (1 + Real.log (Real.log R)) := by
      positivity
    calc
      _ ≤ (C₁ * (threshold R c / (q : ℝ)) * R ^ 2 *
          (C₂ * (1 + Real.log (Real.log R)))) / R ^ 2 :=
        div_le_div_of_nonneg_right hb' (sq_nonneg R)
      _ = ((C₁ * C₂) * threshold R c * (1 + Real.log (Real.log R))) / (q : ℝ) := by
        field_simp [ne_of_gt hR0, ne_of_gt hq0]
        <;> ring
      _ ≤ ((C₁ * C₂) * threshold R c * (1 + Real.log (Real.log R))) /
          (Real.log R) ^ c := div_le_div_of_nonneg_left hn hpow hqlow
      _ = largeRate c (C₁ * C₂) R := by unfold largeRate; ring
  unfold upperDensity errorBound
  rw [add_div, add_div, add_div]
  linarith [hsmall, hlarge]

end DistanceCounts.HighTransitionRates
end
end

-- Source: DistanceCounts/HighTransition.lean
section
/-! Uniform high-denominator collision decay for the actual Gaussian populations. -/

noncomputable section

namespace DistanceCounts.HighTransition

open Filter Finset HighCollisionCover HighTransitionRates
open scoped Topology Classical

theorem excessive_subset_normalBad (R c : ℝ) :
    excessiveRepresentations R (threshold R c) ⊆ GaussianNormalOrder.normalBad R (epsilon c) := by
  intro z hz
  obtain ⟨hz, he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, Or.inr he⟩

theorem collision_density_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3) {R c : ℝ} (hR : 0 ≤ R) :
    ((collisionVectors (∏ p ∈ P, p) R).card : ℝ) / R ^ 2 ≤
      upperDensity (∏ p ∈ P, p) R c := by
  let Y := GaussianSmoothPart.manuscriptY R (kappa c)
  let S := GaussianSmoothPart.manuscriptS R (kappa c)
  let A := GaussianNormalOrder.normalBad R (epsilon c)
  let B := GaussianSmoothPart.exceptional R Y S
  let C := SmallFlipLattice.smallFlipDivisibleVectors (∏ p ∈ P, p) S R
  let D := LargeFlipCount.largeFlipVectors (∏ p ∈ P, p) R Y (threshold R c)
  have hY : 0 ≤ Y := by unfold Y GaussianSmoothPart.manuscriptY; positivity
  have he := excessive_subset_normalBad R c
  have hcover : collisionVectors (∏ p ∈ P, p) R ⊆ A ∪ B ∪ C ∪ D := by
    intro z hz
    have hz' := collisionVectors_subset P hP (S := S) (T := threshold R c) hR hY hz
    simp only [mem_union] at hz' ⊢
    rcases hz' with ((hz' | hz') | hz') | hz'
    · exact Or.inl (Or.inl (Or.inl (he hz')))
    · exact Or.inl (Or.inl (Or.inr hz'))
    · exact Or.inl (Or.inr hz')
    · exact Or.inr hz'
  have hcard := card_le_card hcover
  have h₁ := card_union_le (A ∪ B ∪ C) D
  have h₂ := card_union_le (A ∪ B) C
  have h₃ := card_union_le A B
  have hn : ((collisionVectors (∏ p ∈ P, p) R).card : ℝ) ≤
      (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast (show (collisionVectors (∏ p ∈ P, p) R).card ≤
      A.card + B.card + C.card + D.card by omega)
  exact div_le_div_of_nonneg_right hn (sq_nonneg R)

/-- This bounds actual collisions, not an assumed high-transition property. -/
theorem exists_uniform_collision_error {c A : ℝ}
    (hc : Real.log 2 < c) (hA : 0 < A) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ R : ℝ in atTop, ∀ P : Finset ℕ, P.card ≤ 4 →
        (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        (Real.log R) ^ c ≤ ((∏ p ∈ P, p : ℕ) : ℝ) →
        ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (Real.log R) ^ A →
        ((collisionVectors (∏ p ∈ P, p) R).card : ℝ) / R ^ 2 ≤ e R := by
  obtain ⟨C, hC, ht, hu⟩ := HighTransitionRates.exists_uniform_error hc hA
  refine ⟨errorBound c C, ht, ?_⟩
  filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with R hRu hR
  intro P hcard hP hlo hhi
  exact (collision_density_le P hP hR).trans (hRu _ P rfl hcard hP hlo hhi)

end DistanceCounts.HighTransition
end
end

-- Source: DistanceCounts/FiniteCoordinateSelection.lean
section
/-! Finite-coordinate avoidance by counting restriction fibers and taking a union bound.
The bad events may overlap arbitrarily; no independence hypothesis is used. -/

noncomputable section

open scoped BigOperators

namespace DistanceCounts.FiniteCoordinateSelection

variable {I : Type*} [Fintype I] [DecidableEq I]
  (Ω : I → Type*) [∀ i, Fintype (Ω i)]

/-- Splitting a full assignment into its specified coordinates and all remaining
coordinates. This also applies when either coordinate set is empty. -/
def restrictionEquiv (S : Finset I) :
    (∀ i, Ω i) ≃ (∀ i : S, Ω i) × (∀ i : {i // i ∉ S}, Ω i) := by
  classical
  exact Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) Ω

/-- The number of local tuples is the product of the coordinate cardinalities. -/
theorem card_localTuple (S : Finset I) :
    Fintype.card (∀ i : S, Ω i) = ∏ i ∈ S, Fintype.card (Ω i) := by
  classical
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort S (fun i => Fintype.card (Ω i))

/-- The same complement factor occurs in the total count and in every restriction
fiber. -/
theorem card_assignments_eq (S : Finset I) :
    Fintype.card (∀ i, Ω i) =
      Fintype.card (∀ i : S, Ω i) * Fintype.card (∀ i : {i // i ∉ S}, Ω i) := by
  classical
  simpa only [Fintype.card_prod] using Fintype.card_congr (restrictionEquiv Ω S)

/-- Local tuples whose injective encoding is forbidden. -/
def localBad (S : Finset I) {R : Type*} (ψ : (∀ i : S, Ω i) → R)
    (B : Finset R) : Finset (∀ i : S, Ω i) := by
  classical
  exact Finset.univ.filter (fun x => ψ x ∈ B)

/-- Full assignments whose restriction has a forbidden encoding. -/
def badAssignments (S : Finset I) {R : Type*} (ψ : (∀ i : S, Ω i) → R)
    (B : Finset R) : Finset (∀ i, Ω i) := by
  classical
  exact Finset.univ.filter (fun ω => ψ (fun i : S => ω i) ∈ B)

/-- Injectivity, not any distributional assumption, bounds the local bad count. -/
theorem card_localBad_le (S : Finset I) {R : Type*}
    (ψ : (∀ i : S, Ω i) → R) (hψ : Function.Injective ψ) (B : Finset R) :
    (localBad Ω S ψ B).card ≤ B.card := by
  classical
  apply Finset.card_le_card_of_injOn ψ
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    exact hψ hxy

/-- Exact counting of bad full assignments: each bad local tuple has one extension
for every tuple on the complementary coordinates. -/
theorem card_badAssignments_eq (S : Finset I) {R : Type*}
    (ψ : (∀ i : S, Ω i) → R) (B : Finset R) :
    (badAssignments Ω S ψ B).card =
      (localBad Ω S ψ B).card * Fintype.card (∀ i : {i // i ∉ S}, Ω i) := by
  classical
  let e : {ω : (∀ i, Ω i) // ψ (fun i : S => ω i) ∈ B} ≃
      {x : (∀ i : S, Ω i) × (∀ i : {i // i ∉ S}, Ω i) // ψ x.1 ∈ B} :=
    (restrictionEquiv Ω S).subtypeEquiv (fun _ => Iff.rfl)
  let f : {x : (∀ i : S, Ω i) × (∀ i : {i // i ∉ S}, Ω i) // ψ x.1 ∈ B} ≃
      {x : (∀ i : S, Ω i) // ψ x ∈ B} × (∀ i : {i // i ∉ S}, Ω i) :=
    Equiv.prodSubtypeFstEquivSubtypeProd
      (α := ∀ i : S, Ω i) (β := ∀ i : {i // i ∉ S}, Ω i)
      (p := fun x => ψ x ∈ B)
  simpa only [Fintype.card_prod, Fintype.card_subtype, badAssignments, localBad]
    using Fintype.card_congr (e.trans f)

/-- The forbidden-image count times the unrestricted complement count bounds the
actual number of bad full assignments. -/
theorem card_badAssignments_le (S : Finset I) {R : Type*}
    (ψ : (∀ i : S, Ω i) → R) (hψ : Function.Injective ψ) (B : Finset R) :
    (badAssignments Ω S ψ B).card ≤
      B.card * Fintype.card (∀ i : {i // i ∉ S}, Ω i) := by
  rw [card_badAssignments_eq]
  exact Nat.mul_le_mul_right _ (card_localBad_le Ω S ψ hψ B)

/-- Cancelling the complement factor gives the exact finite-coordinate fraction
bound. Nonempty coordinate spaces ensure that neither denominator vanishes. -/
theorem bad_assignment_fraction_le [∀ i, Nonempty (Ω i)]
    (S : Finset I) {R : Type*} (ψ : (∀ i : S, Ω i) → R)
    (hψ : Function.Injective ψ) (B : Finset R) :
    ((badAssignments Ω S ψ B).card : ℝ) / Fintype.card (∀ i, Ω i) ≤
      (B.card : ℝ) / (∏ i ∈ S, Fintype.card (Ω i) : ℕ) := by
  classical
  have hL : 0 < (Fintype.card (∀ i : S, Ω i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (∀ i : S, Ω i))
  have hC : 0 < (Fintype.card (∀ i : {i // i ∉ S}, Ω i) : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos : 0 < Fintype.card (∀ i : {i // i ∉ S}, Ω i))
  calc
    ((badAssignments Ω S ψ B).card : ℝ) / Fintype.card (∀ i, Ω i) =
        ((badAssignments Ω S ψ B).card : ℝ) /
          ((Fintype.card (∀ i : S, Ω i) : ℝ) *
            Fintype.card (∀ i : {i // i ∉ S}, Ω i)) := by
      rw [card_assignments_eq Ω S, Nat.cast_mul]
    _ ≤ ((B.card : ℝ) * Fintype.card (∀ i : {i // i ∉ S}, Ω i)) /
          ((Fintype.card (∀ i : S, Ω i) : ℝ) *
            Fintype.card (∀ i : {i // i ∉ S}, Ω i)) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hL.le hC.le)
      exact_mod_cast card_badAssignments_le Ω S ψ hψ B
    _ = (B.card : ℝ) / Fintype.card (∀ i : S, Ω i) :=
      mul_div_mul_right _ _ (ne_of_gt hC)
    _ = (B.card : ℝ) / (∏ i ∈ S, Fintype.card (Ω i) : ℕ) := by
      rw [card_localTuple]

variable {E : Type*} [Fintype E]

/-- The union of the actual bad events in the full function space. -/
def badUnion (S : E → Finset I) (R : E → Type*)
    (ψ : ∀ e, (∀ i : S e, Ω i) → R e) (B : ∀ e, Finset (R e)) :
    Finset (∀ i, Ω i) := by
  classical
  exact Finset.univ.biUnion (fun e => badAssignments Ω (S e) (ψ e) (B e))

/-- A quantitative union bound, valid even when different events share all their
coordinates or their bad assignments. -/
theorem bad_union_fraction_le [∀ i, Nonempty (Ω i)]
    (S : E → Finset I) (R : E → Type*)
    (ψ : ∀ e, (∀ i : S e, Ω i) → R e)
    (hψ : ∀ e, Function.Injective (ψ e)) (B : ∀ e, Finset (R e)) :
    ((badUnion Ω S R ψ B).card : ℝ) / Fintype.card (∀ i, Ω i) ≤
      ∑ e, ((B e).card : ℝ) / (∏ i ∈ S e, Fintype.card (Ω i) : ℕ) := by
  classical
  have htotal : 0 ≤ (Fintype.card (∀ i, Ω i) : ℝ) := Nat.cast_nonneg _
  have hcount : (badUnion Ω S R ψ B).card ≤
      ∑ e, (badAssignments Ω (S e) (ψ e) (B e)).card :=
    Finset.card_biUnion_le
  calc
    ((badUnion Ω S R ψ B).card : ℝ) / Fintype.card (∀ i, Ω i) ≤
        ((∑ e, (badAssignments Ω (S e) (ψ e) (B e)).card : ℕ) : ℝ) /
          Fintype.card (∀ i, Ω i) := by
      apply div_le_div_of_nonneg_right _ htotal
      exact_mod_cast hcount
    _ = ∑ e, ((badAssignments Ω (S e) (ψ e) (B e)).card : ℝ) /
          Fintype.card (∀ i, Ω i) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      bad_assignment_fraction_le Ω (S e) (ψ e) (hψ e) (B e)

/-- Simultaneous avoidance in the genuine finite dependent function space.
Only injectivity of the local encodings and the numerical union bound are
required; no independence between events or prior good assignment is assumed.
Empty event sets and empty coordinate sets are included. -/
theorem exists_avoiding [∀ i, Nonempty (Ω i)]
    (S : E → Finset I) (R : E → Type*)
    (ψ : ∀ e, (∀ i : S e, Ω i) → R e)
    (hψ : ∀ e, Function.Injective (ψ e)) (B : ∀ e, Finset (R e))
    (hsmall : (∑ e, ((B e).card : ℝ) /
      (∏ i ∈ S e, Fintype.card (Ω i) : ℕ) : ℝ) < 1) :
    ∃ ω : ∀ i, Ω i, ∀ e, ψ e (fun i : S e => ω i) ∉ B e := by
  classical
  have htotal : 0 < (Fintype.card (∀ i, Ω i) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (∀ i, Ω i))
  have hfrac := (bad_union_fraction_le Ω S R ψ hψ B).trans_lt hsmall
  have hltReal : ((badUnion Ω S R ψ B).card : ℝ) <
      (Fintype.card (∀ i, Ω i) : ℝ) := (div_lt_one htotal).mp hfrac
  have hlt : (badUnion Ω S R ψ B).card < (Finset.univ : Finset (∀ i, Ω i)).card := by
    exact_mod_cast hltReal
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, fun e he => hω ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨e, Finset.mem_univ _, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩

end DistanceCounts.FiniteCoordinateSelection
end
end

-- Source: DistanceCounts/OffsetSelection.lean
section
noncomputable section

open Filter Finset
open scoped Topology Classical BigOperators

namespace DistanceCounts.OffsetSelection

open CoarseGrid PairModulus CoarseConditions GaussianResidues

abbrev Axis (s : ℕ) := Fin (2 * s) ⊕ Fin (2 * s)
abbrev Block (s : ℕ) := Fin (2 * s) × Fin (2 * s)
abbrev Event (s : ℕ) := (Block s × Block s) ⊕ Axis s

def primes (s L : ℕ) : Axis s → ℕ :=
  PrimeScaleFamilies.primeFamily ThresholdWeights.weight L

lemma primes_prime (s L : ℕ) (i : Axis s) : (primes s L i).Prime :=
  PrimeScaleFamilies.primeFamily_prime _ _ _

lemma primes_inert (s L : ℕ) (i : Axis s) : primes s L i % 4 = 3 :=
  PrimeScaleFamilies.primeFamily_mod_four _ _ _

lemma primes_injective {s : ℕ} (hs : 0 < s) :
    ∀ᶠ L in atTop, Function.Injective (primes s L) :=
  PrimeScaleFamilies.eventually_primeFamily_injective _
    (ThresholdWeights.weight_pos (by omega))

lemma primes_tendsto {s : ℕ} (hs : 0 < s) (i : Axis s) :
    Tendsto (fun L => (primes s L i : ℝ)) atTop atTop := by
  have hw := ThresholdWeights.weight_pos (show 0 < 2 * s by omega) i
  have hwin := PrimeScaleFamilies.eventually_power_window
    (Eventually.of_forall fun L => show (0 : ℝ) < primes s L i by
      exact_mod_cast (primes_prime s L i).pos)
    (PrimeScaleFamilies.tendsto_primeFamily_log ThresholdWeights.weight
      (ThresholdWeights.weight_pos (show 0 < 2 * s by omega)) i)
    (show 0 < ThresholdWeights.weight i / 2 by positivity)
  apply tendsto_atTop_mono' _ _
    ((tendsto_rpow_atTop (show 0 < ThresholdWeights.weight i -
      ThresholdWeights.weight i / 2 by linarith)).comp PrimeScaleFamilies.tendsto_log_nat)
  exact hwin.mono fun _ h => h.1

lemma radius_tendsto (s : ℕ) (b c : Block s) :
    Tendsto (fun L => pairRadius L (primes s L) b c) atTop atTop :=
  PrimeScaleFamilies.tendsto_radius ThresholdWeights.weight (pairSupport b c)
    (show (0 : ℝ) < 6 by norm_num)

/-- The error is the actual normalized population relevant to this ordered pair. -/
def pairError (s L : ℕ) (b c : Block s) : ℝ :=
  if (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val then
    ((HighCollisionCover.collisionVectors (modulus (primes s L) b c)
      (pairRadius L (primes s L) b c)).card : ℝ) /
      (pairRadius L (primes s L) b c) ^ 2
  else
    LowPalette.aggregate (modulus (primes s L) b c)
      (modulus_pos _ (primes_prime s L) b c) (pairRadius L (primes s L) b c) /
      (pairRadius L (primes s L) b c) ^ 2

lemma pairError_nonneg (s L : ℕ) (b c : Block s) : 0 ≤ pairError s L b c := by
  unfold pairError LowPalette.aggregate
  split_ifs <;> positivity

lemma pairError_tendsto {s : ℕ} (hs : 0 < s) (b c : Block s) :
    Tendsto (fun L => pairError s L b c) atTop (𝓝 0) := by
  let a := ThresholdWeights.pairExponent b c
  have hw := ThresholdWeights.weight_pos (show 0 < 2 * s by omega)
  have hr := radius_tendsto s b c
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => (hw i).le
  by_cases hh : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val
  · have hgap : Real.log 2 < a :=
      (ThresholdWeights.log_two_lt_pairExponent_iff hs b c).mpr hh
    let δ := (a - Real.log 2) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hc : Real.log 2 < a - δ := by dsimp [δ]; linarith
    obtain ⟨e, he, hu⟩ := HighTransition.exists_uniform_collision_error hc
      (show 0 < a + δ by linarith)
    have hwin := PrimeScaleFamilies.eventually_subsetModulus_radius_window
      ThresholdWeights.weight hw (pairSupport b c) (show (0 : ℝ) < 6 by norm_num) hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he.comp hr)
      (Eventually.of_forall fun L => pairError_nonneg s L b c)
    filter_upwards [hr.eventually hu, hwin, primes_injective hs] with L hU hW hd
    have h := hU (primeSet (primes s L) b c) (primeSet_card_le_four _ b c)
      (fun r hr => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨primes_prime s L i, primes_inert s L i⟩)
    have hq := modulus_eq_primeSet_prod (primes s L) hd b c
    have hlo : (Real.log (pairRadius L (primes s L) b c)) ^ (a - δ) ≤
        (modulus (primes s L) b c : ℝ) := hW.1
    have hhi : (modulus (primes s L) b c : ℝ) ≤
        (Real.log (pairRadius L (primes s L) b c)) ^ (a + δ) := hW.2
    rw [hq] at hlo hhi
    simpa only [Function.comp_def, pairError, if_pos hh, hq] using h hlo hhi
  · have hgap : a < Real.log 2 :=
      (ThresholdWeights.pairExponent_lt_log_two_iff hs b c).mpr hh
    let δ := (Real.log 2 - a) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hc : a + δ < Real.log 2 := by dsimp [δ]; linarith
    have hwin := PrimeScaleFamilies.eventually_subsetModulus_radius_window
      ThresholdWeights.weight hw (pairSupport b c) (show (0 : ℝ) < 6 by norm_num) hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((LowPalette.tendsto_error hc).comp hr)
      (Eventually.of_forall fun L => pairError_nonneg s L b c)
    filter_upwards [hr.eventually (LowPalette.eventually_uniform_low hc),
      hwin, primes_injective hs] with L hU hW hd
    have hq := modulus_eq_primeSet_prod (primes s L) hd b c
    have hhi : (modulus (primes s L) b c : ℝ) ≤
        (Real.log (pairRadius L (primes s L) b c)) ^ (a + δ) := hW.2
    rw [hq] at hhi
    simpa only [Function.comp_def, pairError, if_neg hh, hq] using hU (primeSet (primes s L) b c)
      (primeSet_prime _ (primes_prime s L) b c) (primeSet_card_le_four _ b c) hhi

/-- All ordered block pairs remain in this sum, including self pairs. -/
def totalError (s L : ℕ) : ℝ := ∑ bc : Block s × Block s, max 0 (pairError s L bc.1 bc.2)

def tolerance (s L : ℕ) : ℝ := Real.sqrt (totalError s L) + 1 / ((L : ℝ) + 1)

lemma totalError_nonneg (s L : ℕ) : 0 ≤ totalError s L :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma pairError_le_total (s L : ℕ) (b c : Block s) : pairError s L b c ≤ totalError s L :=
  (le_max_right _ _).trans (Finset.single_le_sum
    (f := fun bc : Block s × Block s => max 0 (pairError s L bc.1 bc.2))
    (fun _ _ => le_max_left _ _)
    (Finset.mem_univ (b, c)))

lemma totalError_tendsto {s : ℕ} (hs : 0 < s) :
    Tendsto (totalError s) atTop (𝓝 0) := by
  unfold totalError
  have h := tendsto_finset_sum (Finset.univ : Finset (Block s × Block s))
    (fun bc _ => (tendsto_const_nhds (x := (0 : ℝ))).max
      (pairError_tendsto hs bc.1 bc.2))
  simpa [totalError] using h

lemma tolerance_pos (s L : ℕ) : 0 < tolerance s L :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)

lemma tolerance_tendsto {s : ℕ} (hs : 0 < s) :
    Tendsto (tolerance s) atTop (𝓝 0) := by
  unfold tolerance
  have hL : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun L => by linarith) tendsto_natCast_atTop_atTop
  have h := ((totalError_tendsto hs).sqrt).add
    (tendsto_inv_atTop_zero.comp hL)
  simpa only [Function.comp_def, one_div, Real.sqrt_zero, zero_add] using h

lemma error_div_tolerance (s L : ℕ) (b c : Block s) :
    pairError s L b c / tolerance s L ≤ Real.sqrt (totalError s L) := by
  apply (div_le_iff₀ (tolerance_pos s L)).mpr
  have hs := Real.sq_sqrt (totalError_nonneg s L)
  have hp : 0 ≤ Real.sqrt (totalError s L) * (1 / ((L : ℝ) + 1)) := by positivity
  have h := pairError_le_total s L b c
  dsimp [tolerance]
  nlinarith

/-- The denominator counts the genuine local unit tuples. -/
def localCard {s : ℕ} (p : Axis s → ℕ) (S : Finset (Axis s)) : ℕ :=
  ∏ i ∈ S, Nat.card (Residue (p i))ˣ

lemma unitCard_lower (p : ℕ) (hp : p.Prime) (hi : p % 4 = 3) :
    (8 / 9 : ℝ) * (p : ℝ) ^ 2 ≤ (Nat.card (Residue p)ˣ : ℝ) := by
  rw [card_unit_group_inert p hp hi]
  have hp3 : 3 ≤ p := by omega
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  rw [Nat.cast_sub hp2, Nat.cast_pow, Nat.cast_one]
  nlinarith [sq_nonneg ((p : ℝ) - 3)]

lemma localCard_lower {s : ℕ} (p : Axis s → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : ∀ i, p i % 4 = 3)
    (S : Finset (Axis s)) (hS : S.card ≤ 4) :
    ((∏ i ∈ S, p i : ℕ) : ℝ) ^ 2 / 2 ≤ (localCard p S : ℝ) := by
  have hprod : (8 / 9 : ℝ) ^ S.card * ((∏ i ∈ S, p i : ℕ) : ℝ) ^ 2 ≤
      (localCard p S : ℝ) := by
    rw [localCard, Nat.cast_prod, Nat.cast_prod]
    calc
      _ = ∏ i ∈ S, ((8 / 9 : ℝ) * (p i : ℝ) ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => unitCard_lower (p i) (hp i) (hi i))
  have hpow : (8 / 9 : ℝ) ^ 4 ≤ (8 / 9 : ℝ) ^ S.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
  exact (GaussianUnitCRT.half_square_le_four_fraction _).trans
    ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans hprod)

def eventSupport {s : ℕ} : Event s → Finset (Axis s)
  | .inl bc => pairSupport bc.1 bc.2
  | .inr i => {i}

def eventResidue {s : ℕ} (p : Axis s → ℕ) : Event s → Type
  | .inl bc => Residue (modulus p bc.1 bc.2)
  | .inr i => Residue (p i)

def eventMap {s : ℕ} (p : Axis s → ℕ) :
    ∀ e : Event s, (∀ i : eventSupport e, (Residue (p i.1))ˣ) → eventResidue p e
  | .inl bc => localChoiceMap p bc.1 bc.2
  | .inr i => fun u => (u ⟨i, Finset.mem_singleton_self i⟩ : Residue (p i))

lemma eventMap_injective {s : ℕ} (p : Axis s → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) (e : Event s) :
    Function.Injective (eventMap p e) := by
  cases e with
  | inl bc => exact localChoiceMap_injective p hp hd bc.1 bc.2
  | inr i =>
    intro u v h
    funext j
    obtain ⟨j, hj⟩ := j
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    exact Units.ext h

def eventBad (s L : ℕ) : ∀ e : Event s, Finset (eventResidue (primes s L) e)
  | .inl bc =>
    if (bc.2.1.val, bc.2.2.val) ∈ DistanceCounts.highTargets s bc.1.1.val bc.1.2.val then
      ResidueExceptions.badHigh (modulus (primes s L) bc.1 bc.2)
        (modulus_pos _ (primes_prime s L) bc.1 bc.2)
        (pairRadius L (primes s L) bc.1 bc.2) (tolerance s L * (L : ℝ) ^ 2)
    else
      ResidueExceptions.badLow (modulus (primes s L) bc.1 bc.2)
        (modulus_pos _ (primes_prime s L) bc.1 bc.2)
        (pairRadius L (primes s L) bc.1 bc.2) (tolerance s L * (L : ℝ) ^ 2)
  | .inr i => ResidueExceptions.badProjectedUnits (primes s L i)
      (primes_prime s L i).pos (L : ZMod (primes s L i))

private theorem eventBad_pair_high (s L : ℕ) (b c : Block s)
    (hh : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val) :
    eventBad s L (.inl (b, c)) =
      ResidueExceptions.badHigh (modulus (primes s L) b c)
        (modulus_pos _ (primes_prime s L) b c)
        (pairRadius L (primes s L) b c) (tolerance s L * (L : ℝ) ^ 2) := by
  unfold eventBad
  exact if_pos hh

private theorem eventBad_pair_low (s L : ℕ) (b c : Block s)
    (hh : (c.1.val, c.2.val) ∉ DistanceCounts.highTargets s b.1.val b.2.val) :
    eventBad s L (.inl (b, c)) =
      ResidueExceptions.badLow (modulus (primes s L) b c)
        (modulus_pos _ (primes_prime s L) b c)
        (pairRadius L (primes s L) b c) (tolerance s L * (L : ℝ) ^ 2) := by
  unfold eventBad
  exact if_neg hh

lemma bad_pair_fraction (s L : ℕ) (hL : 0 < L) (b c : Block s) :
    ((eventBad s L (.inl (b, c))).card : ℝ) /
      (modulus (primes s L) b c : ℝ) ^ 2 ≤ 36 * Real.sqrt (totalError s L) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hnorm : ((eventBad s L (.inl (b, c))).card : ℝ) /
      (modulus (primes s L) b c : ℝ) ^ 2 ≤ 36 * (pairError s L b c / tolerance s L) := by
    by_cases hh : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val
    · rw [eventBad_pair_high s L b c hh]
      have h := ResidueExceptions.badHigh_normalized
        (modulus (primes s L) b c) (modulus_pos _ (primes_prime s L) b c)
        (show (0 : ℝ) < 6 by norm_num) hLr (tolerance_pos s L)
        (show pairRadius L (primes s L) b c =
          6 * (modulus (primes s L) b c : ℝ) * L from rfl)
      convert h using 1 <;> norm_num [pairError, hh, mul_div_assoc]
      rfl
    · rw [eventBad_pair_low s L b c hh]
      have h := ResidueExceptions.badLow_normalized
        (modulus (primes s L) b c) (modulus_pos _ (primes_prime s L) b c)
        (show (0 : ℝ) < 6 by norm_num) hLr (tolerance_pos s L)
        (show pairRadius L (primes s L) b c =
          6 * (modulus (primes s L) b c : ℝ) * L from rfl)
      convert h using 1 <;> norm_num [pairError, hh, mul_div_assoc]
      rfl
  exact hnorm.trans (mul_le_mul_of_nonneg_left (error_div_tolerance s L b c) (by norm_num))

private lemma fraction_le_twice {B Q D : ℝ} (hB : 0 ≤ B) (hQ : 0 < Q)
    (hD : Q ^ 2 / 2 ≤ D) : B / D ≤ 2 * (B / Q ^ 2) := by
  calc
    _ ≤ B / (Q ^ 2 / 2) :=
      div_le_div_of_nonneg_left hB (by positivity) hD
    _ = _ := by ring

def eventBound (s L : ℕ) : Event s → ℝ
  | .inl _ => 72 * Real.sqrt (totalError s L)
  | .inr i => 2 / (primes s L i : ℝ)

lemma event_fraction_le (s L : ℕ) (hL : 0 < L) (e : Event s) :
    ((eventBad s L e).card : ℝ) / (localCard (primes s L) (eventSupport e) : ℝ) ≤
      eventBound s L e := by
  cases e with
  | inl bc =>
    have hd := localCard_lower (primes s L) (primes_prime s L) (primes_inert s L)
      (pairSupport bc.1 bc.2) (pairSupport_card_le_four bc.1 bc.2)
    have hq : (0 : ℝ) < modulus (primes s L) bc.1 bc.2 := by
      exact_mod_cast modulus_pos _ (primes_prime s L) bc.1 bc.2
    have h := (fraction_le_twice (Nat.cast_nonneg _) hq hd).trans
      (mul_le_mul_of_nonneg_left (bad_pair_fraction s L hL bc.1 bc.2) (by norm_num))
    simpa only [eventSupport, eventBound, ← mul_assoc, show (2 : ℝ) * 36 = 72 by norm_num]
      using h
  | inr i =>
    have hp : (0 : ℝ) < primes s L i := by
      exact_mod_cast (primes_prime s L i).pos
    have hd := localCard_lower (primes s L) (primes_prime s L) (primes_inert s L)
      {i} (by simp)
    simp only [Finset.prod_singleton] at hd
    have hcard : ((eventBad s L (.inr i)).card : ℝ) ≤ primes s L i := by
      exact_mod_cast ResidueExceptions.badProjectedUnits_card_le (primes s L i)
        (primes_prime s L i) (L : ZMod (primes s L i))
    calc
      _ ≤ 2 * (((eventBad s L (.inr i)).card : ℝ) / (primes s L i : ℝ) ^ 2) :=
        fraction_le_twice (Nat.cast_nonneg _) hp hd
      _ ≤ 2 * ((primes s L i : ℝ) / (primes s L i : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard (sq_nonneg _))
          (by norm_num)
      _ = eventBound s L (.inr i) := by
        dsimp [eventBound]
        field_simp [hp.ne']
        <;> ring

lemma eventBound_tendsto {s : ℕ} (hs : 0 < s) (e : Event s) :
    Tendsto (fun L => eventBound s L e) atTop (𝓝 0) := by
  cases e with
  | inl bc =>
    simpa [eventBound] using ((totalError_tendsto hs).sqrt).const_mul 72
  | inr i =>
    exact tendsto_const_nhds.div_atTop (primes_tendsto hs i)


end DistanceCounts.OffsetSelection
end
end


open Finset

namespace OMA.GridOffsets

/-- Among all pairs of residues, at most `3 * q` lie on one of the three forbidden lines. -/
theorem bad_coordinate_card (q : ℕ) [NeZero q] (l : ZMod q) :
    ((univ : Finset (ZMod q × ZMod q)).filter (fun z =>
      z.1 = 0 ∨ z.2 = 0 ∨ z.1 + l * z.2 = 0)).card ≤ 3 * q := by
  classical
  let X := (univ : Finset (ZMod q)).image (fun v => ((0 : ZMod q), v))
  let Y := (univ : Finset (ZMod q)).image (fun u => (u, (0 : ZMod q)))
  let D := (univ : Finset (ZMod q)).image (fun v => (-l * v, v))
  have hsub : univ.filter (fun z : ZMod q × ZMod q =>
      z.1 = 0 ∨ z.2 = 0 ∨ z.1 + l * z.2 = 0) ⊆ (X ∪ Y) ∪ D := by
    rintro ⟨u,v⟩ h
    rcases (mem_filter.mp h).2 with hu | hv | hd
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨v, mem_univ _, Prod.ext hu.symm rfl⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨u, mem_univ _, Prod.ext rfl hv.symm⟩))
    · apply mem_union_right _
      refine mem_image.mpr ⟨v, mem_univ _, Prod.ext ?_ rfl⟩
      change u + l * v = 0 at hd
      linear_combination -hd
  have hX : X.card ≤ q := (card_image_le).trans_eq (by simp)
  have hY : Y.card ≤ q := (card_image_le).trans_eq (by simp)
  have hD : D.card ≤ q := (card_image_le).trans_eq (by simp)
  have hXY := card_union_le X Y
  have hU := card_union_le (X ∪ Y) D
  exact (card_le_card hsub).trans (by omega)

end OMA.GridOffsets

noncomputable section
open Filter Finset
open scoped Topology Classical
namespace DistanceCounts.ThreeProjections
open GaussianResidues CoarseConditions OffsetSelection PairModulus CoarseGrid

def badLines (q : ℕ) (hq : 0 < q) (l : ZMod q) : Finset (Residue q) :=
  (LowPalette.allResidues q hq).filter fun a => (coordinates q a).1 = 0 ∨
    (coordinates q a).2 = 0 ∨ (coordinates q a).1 + l * (coordinates q a).2 = 0

theorem badLines_card (q : ℕ) (hq : 0 < q) (l : ZMod q) : (badLines q hq l).card ≤ 3 * q := by
  letI : NeZero q := ⟨hq.ne'⟩
  apply le_trans _ (OMA.GridOffsets.bad_coordinate_card q l)
  apply card_le_card_of_injOn (coordinates q)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · exact (coordinates_injective q).injOn

def bad (s L : ℕ) : (e : Event s) → Finset (eventResidue (primes s L) e)
  | .inl bc => eventBad s L (.inl bc)
  | .inr i => badLines (primes s L i) (primes_prime s L i).pos L

theorem fraction {s L : ℕ} (hL : 0 < L) (e : Event s) :
    ((bad s L e).card : ℝ) / (localCard (primes s L) (eventSupport e) : ℝ) ≤
      3 * eventBound s L e := by
  cases e with
  | inl bc =>
    have hp : 0 ≤ eventBound s L (.inl bc) := by simp only [eventBound]; positivity
    exact (event_fraction_le s L hL (.inl bc)).trans (by linarith)
  | inr i =>
    let p := primes s L i
    have hp : 0 < (p : ℝ) := by exact_mod_cast (primes_prime s L i).pos
    have hd := localCard_lower (primes s L) (primes_prime s L) (primes_inert s L) {i} (by simp)
    simp only [prod_singleton] at hd
    have hD : 0 < (localCard (primes s L) {i} : ℝ) :=
      (show 0 < (p : ℝ)^2 / 2 by positivity).trans_le hd
    have hc : ((bad s L (.inr i)).card : ℝ) ≤ 3 * p := by
      exact_mod_cast badLines_card p (primes_prime s L i).pos L
    change _ / (localCard (primes s L) {i} : ℝ) ≤ 3 * (2 / (p : ℝ))
    apply (div_le_iff₀ hD).mpr
    apply hc.trans
    calc
      3 * (p : ℝ) = (3 * (2 / (p : ℝ))) * ((p : ℝ)^2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem eventually_units {s : ℕ} (hs : 0 < s) :
    ∀ᶠ L : ℕ in atTop, ∃ ω : ∀ i : Axis s, (Residue (primes s L i))ˣ,
      ∀ e : Event s, eventMap (primes s L) e (fun i : eventSupport e => ω i.1) ∉ bad s L e := by
  have ht := tendsto_finsetSum (univ : Finset (Event s))
    (fun e _ => (eventBound_tendsto hs e).const_mul 3)
  simp only [mul_zero, sum_const_zero] at ht
  filter_upwards [primes_injective hs, ht.eventually (gt_mem_nhds (zero_lt_one' ℝ)),
    eventually_gt_atTop (0 : ℕ)] with L hd hsmall hL
  letI : ∀ i : Axis s, Finite (Residue (primes s L i)) :=
    fun i => finite_residue _ (primes_prime s L i).pos
  letI : ∀ i : Axis s, Fintype (Residue (primes s L i))ˣ := fun _ => Fintype.ofFinite _
  apply FiniteCoordinateSelection.exists_avoiding
    (fun i : Axis s => (Residue (primes s L i))ˣ) eventSupport
    (eventResidue (primes s L)) (eventMap (primes s L))
    (eventMap_injective _ (primes_prime s L) hd) (bad s L)
  have h := (Finset.sum_le_sum (fun e (_ : e ∈ (univ : Finset (Event s))) => fraction hL e)).trans_lt hsmall
  simpa only [localCard, Nat.card_eq_fintype_card] using h

private theorem eventBad_pair_high (s L : ℕ) (b c : Block s)
    (hh : (c.1.val, c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val) :
    eventBad s L (.inl (b, c)) =
      ResidueExceptions.badHigh (modulus (primes s L) b c)
        (modulus_pos _ (primes_prime s L) b c)
        (pairRadius L (primes s L) b c) (tolerance s L * (L : ℝ) ^ 2) := by
  unfold eventBad
  exact if_pos hh

private theorem eventBad_pair_low (s L : ℕ) (b c : Block s)
    (hh : (c.1.val, c.2.val) ∉ DistanceCounts.highTargets s b.1.val b.2.val) :
    eventBad s L (.inl (b, c)) =
      ResidueExceptions.badLow (modulus (primes s L) b c)
        (modulus_pos _ (primes_prime s L) b c)
        (pairRadius L (primes s L) b c) (tolerance s L * (L : ℝ) ^ 2) := by
  unfold eventBad
  exact if_neg hh


/-- In the same choice, retain the disk norm estimates and avoid all three projections. -/
theorem eventually_lifts {s : ℕ} (hs : 0 < s) :
    ∀ᶠ L : ℕ in atTop, ∃ z : Axis s → GaussianInt,
      BoundedOffsets (primes s L) z ∧ (∀ i, IsUnit (GaussianNorm.residue (primes s L i) (z i))) ∧
      (∀ i, ¬ (primes s L i : ℤ) ∣ (z i).re) ∧ (∀ i, ¬ (primes s L i : ℤ) ∣ (z i).im) ∧
      (∀ i, ¬ (primes s L i : ℤ) ∣ (z i).re + (L : ℤ) * (z i).im) ∧
      PaletteBounds s L (primes s L) z (tolerance s L) := by
  filter_upwards [eventually_units hs, primes_injective hs] with L ⟨ω,hω⟩ hd
  let z (i : Axis s) := BoundedResidueLift.lift (primes s L i) (ω i)
  have hr i : GaussianNorm.residue (primes s L i) (z i) = (ω i : Residue (primes s L i)) :=
    BoundedResidueLift.residue_lift _ (primes_prime s L i).pos _
  have hc (i) : ¬ ((primes s L i : ℤ) ∣ (z i).re ∨ (primes s L i : ℤ) ∣ (z i).im ∨
      (primes s L i : ℤ) ∣ (z i).re + (L : ℤ) * (z i).im) := by
    intro he
    apply hω (.inr i)
    change (ω i : Residue _) ∈ badLines (primes s L i) _ _
    apply mem_filter.mpr
    refine ⟨(LowPalette.mem_allResidues _ _ _), ?_⟩
    rw [← hr i, coordinates_residue]
    rcases he with hr | hi | ho
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr)
    · exact Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi))
    · right; right
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ho
  refine ⟨z, boundedOffsets_lift _ (primes_prime s L) _,
    fun i => hr i ▸ (ω i).isUnit, fun i h => hc i (Or.inl h),
    fun i h => hc i (Or.inr (Or.inl h)), fun i h => hc i (Or.inr (Or.inr h)), ?_⟩
  intro b c
  have he := localChoiceMap_eq_numerator (primes s L) (primes_prime s L) hd b c
    (fun i : pairSupport b c => ω i.1) z (fun i => hr i.1)
  let T : Finset (Residue (modulus (primes s L) b c)) := eventBad s L (.inl (b,c))
  have h0 : localChoiceMap (primes s L) b c (fun i : pairSupport b c => ω i.1) ∉ T :=
    hω (.inl (b,c))
  have h : GaussianNorm.residue (modulus (primes s L) b c) (numerator (primes s L) z b c) ∉ T := by
    rw [← he]
    exact h0
  change pairResidue (primes s L) z b c ∉ eventBad s L (.inl (b,c)) at h
  by_cases hh : (c.1.val,c.2.val) ∈ DistanceCounts.highTargets s b.1.val b.2.val
  · rw [eventBad_pair_high s L b c hh] at h
    simpa only [if_pos hh] using ResidueExceptions.collisionFiber_card_le_of_not_badHigh h
  · rw [eventBad_pair_low s L b c hh] at h
    simpa only [if_neg hh] using ResidueExceptions.palette_card_le_of_not_badLow h

end DistanceCounts.ThreeProjections
end


noncomputable section
open Finset Filter
open scoped Topology
namespace DistanceCounts.GridNorms
open PairModulus CoarseConditions OffsetSeparation

private abbrev Block (t : ℕ) := Fin t × Fin t

private def strong {t : ℕ} (i : Fin t) : Finset (Fin t) :=
  (Ioi i.rev).erase i

private def high {t : ℕ} (u : Block t) : Finset (Block t) :=
  (strong u.1).product univ ∪ ({u.1.rev} : Finset (Fin t)).product (strong u.2)

private theorem mem_strong {t : ℕ} {i j : Fin t} :
    j ∈ strong i ↔ j ≠ i ∧ t - 1 < i.val + j.val := by
  rw [strong, mem_erase, mem_Ioi]
  simp only [Fin.lt_def, Fin.val_rev]
  omega

private theorem mem_high {t : ℕ} {u v : Block t} :
    v ∈ high u ↔ (v.1 ≠ u.1 ∧ t - 1 < u.1.val + v.1.val) ∨
      (u.1.val + v.1.val = t - 1 ∧ v.2 ≠ u.2 ∧ t - 1 < u.2.val + v.2.val) := by
  rw [high]
  rw [mem_union]
  change v ∈ (strong u.1 ×ˢ univ) ∨ v ∈ ({u.1.rev} ×ˢ strong u.2) ↔ _
  simp only [mem_product, mem_univ, and_true, mem_singleton, mem_strong]
  rw [show v.1 = u.1.rev ↔ u.1.val + v.1.val = t - 1 by
    rw [Fin.ext_iff, Fin.val_rev]
    omega]

private abbrev Label (t : ℕ) := Fin t ⊕ Fin t

private def mark {t : ℕ} (b : Block t) (k : Label t) : ℤ :=
  match k with
  | .inl i => if b.1 = i then 1 else 0
  | .inr j => if b.2 = j then 1 else 0

private def commonDen {t : ℕ} (p : Label t → ℕ) : ℕ := ∏ k, p k

private def cofactor {t : ℕ} (p : Label t → ℕ) (k : Label t) : ℕ :=
  ∏ i ∈ univ.erase k, p i

private def centerCoord {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ) (b : Block t) : ℤ :=
  ∑ k, mark b k * (cofactor p k : ℤ) * z k

private def shiftedCoord {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u v : Block t) (a : ℤ) : ℤ :=
  centerCoord p z u - centerCoord p z v + (commonDen p : ℤ) * a

private def shiftedNorm {t : ℕ} (p : Label t → ℕ) (x y : Label t → ℤ)
    (u v : Block t) (a : ℤ × ℤ) : ℤ :=
  shiftedCoord p x u v a.1 ^ 2 + shiftedCoord p y u v a.2 ^ 2

private theorem commonDen_pos {t : ℕ} {p : Label t → ℕ} (hp : ∀ k, (p k).Prime) :
    0 < commonDen p :=
  prod_pos fun k _ => (hp k).pos

private theorem centerCoord_eq {t : ℕ} (p : Label t → ℕ) (z : Label t → ℤ)
    (u : Block t) :
    centerCoord p z u =
      (cofactor p (.inl u.1) : ℤ) * z (.inl u.1) +
        (cofactor p (.inr u.2) : ℤ) * z (.inr u.2) := by
  rw [centerCoord, Fintype.sum_sum_type]
  simp [mark, ite_mul, eq_comm (a := u.1), eq_comm (a := u.2)]

private def box (L : ℕ) : Finset (ℤ × ℤ) :=
  (Ico (-(L : ℤ)) (L : ℤ)).product (Ico (-(L : ℤ)) (L : ℤ))

private theorem high_iff {s : ℕ} (hs : 0 < s) (b c : Block (2*s)) :
    c ∈ high b ↔ (c.1.val,c.2.val) ∈ highTargets s b.1.val b.2.val := by
  rw [mem_high]
  simp only [highTargets, mem_filter, mem_product, mem_range, c.1.isLt, c.2.isLt,
    and_self, true_and]
  rw [high_rule_iff (by omega) b.2.isLt c.2.isLt]
  have hb := b.1.isLt
  have hc := c.1.isLt
  simp only [ne_eq, Fin.ext_iff]
  omega

private def vec {t : ℕ} (p : Label t → ℕ) (z : Label t → GaussianInt)
    (b c : Block t) (a : ℤ × ℤ) : GaussianInt :=
  numerator p z b c + (modulus p b c : GaussianInt) * ⟨a.1,a.2⟩

private theorem vec_injective {t : ℕ} (p : Label t → ℕ) (z : Label t → GaussianInt)
    (hp : ∀ k, (p k).Prime) (b c : Block t) : Function.Injective (vec p z b c) := by
  rintro ⟨a₁,a₂⟩ ⟨b₁,b₂⟩ h
  have hq : (modulus p b c : GaussianInt) ≠ 0 := by exact_mod_cast (modulus_pos _ hp b c).ne'
  have e := mul_left_cancel₀ hq (add_left_cancel (a := numerator p z b c) h)
  exact Prod.ext (congrArg Zsqrtd.re e) (congrArg Zsqrtd.im e)

private def normalized {t : ℕ} (p : Label t → ℕ) (u : Label t → ℤ)
    (b c : Block t) (a : ℤ) : ℚ :=
  (u (.inl b.1) : ℚ) / p (.inl b.1) + (u (.inr b.2) : ℚ) / p (.inr b.2) -
  (u (.inl c.1) : ℚ) / p (.inl c.1) - (u (.inr c.2) : ℚ) / p (.inr c.2) + a

private theorem norm_global_coord {t : ℕ} (p : Label t → ℕ) (u : Label t → ℤ)
    (hp : ∀ k, (p k).Prime) (b c : Block t) (a : ℤ) :
    (shiftedCoord p u b c a : ℚ) = (commonDen p : ℚ) * normalized p u b c a := by
  have h (k : Label t) : (cofactor p k : ℚ) * u k = (commonDen p : ℚ) * (u k / (p k : ℚ)) := by
    have hc : cofactor p k * p k = commonDen p := prod_erase_mul univ p (mem_univ k)
    have hn : (p k : ℚ) ≠ 0 := by exact_mod_cast (hp k).ne_zero
    rw [← hc, Nat.cast_mul]
    field_simp
  simp only [shiftedCoord, centerCoord_eq, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, h, normalized]
  ring

private theorem norm_pair_coord {t : ℕ} (p : Label t → ℕ) (z : Label t → GaussianInt)
    (hp : ∀ k, (p k).Prime) (b c : Block t) (a : ℤ × ℤ) :
    ((vec p z b c a).re : ℚ) = (modulus p b c : ℚ) * normalized p (fun k => (z k).re) b c a.1 ∧
    ((vec p z b c a).im : ℚ) = (modulus p b c : ℚ) * normalized p (fun k => (z k).im) b c a.2 := by
  have h := rationalOffset_numerator p z hp b c
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have hq : (modulus p b c : ℚ) ≠ 0 := by exact_mod_cast (modulus_pos p hp b c).ne'
  simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, rationalOffset] at hx hy
  have hx' := (div_eq_iff hq).mp hx
  have hy' := (div_eq_iff hq).mp hy
  simp only [vec, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, zero_add, mul_zero, add_zero,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, normalized]
  constructor <;> linarith only [hx',hy']

private theorem same_norm_card {t : ℕ} (p : Label t → ℕ) (z : Label t → GaussianInt)
    (hp : ∀ k, (p k).Prime) (b c : Block t) (A : Finset (ℤ × ℤ)) :
    (A.image (shiftedNorm p (fun k => (z k).re) (fun k => (z k).im) b c)).card =
      ((A.image (vec p z b c)).image (fun v => v.norm)).card := by
  let encode (d : ℕ) (n : ℤ) : ℚ := (n : ℚ) / (d : ℚ)^2
  have hinj (d : ℕ) (hd : 0 < d) : Function.Injective (encode d) := by
    intro x y he
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have e := (div_left_inj' (pow_ne_zero 2 hd')).mp he
    exact_mod_cast e
  rw [← card_image_of_injective _ (hinj _ (commonDen_pos hp)),
    ← card_image_of_injective _ (hinj _ (modulus_pos p hp b c))]
  simp only [image_image]
  congr 1
  apply Finset.image_congr
  intro a _
  have hh := norm_pair_coord p z hp b c a
  have hQ : (commonDen p : ℚ) ≠ 0 := by exact_mod_cast (commonDen_pos hp).ne'
  have hq : (modulus p b c : ℚ) ≠ 0 := by exact_mod_cast (modulus_pos p hp b c).ne'
  simp only [Function.comp_apply, encode, shiftedNorm, Zsqrtd.norm, Int.cast_sub, Int.cast_neg, Int.cast_one,
    Int.cast_add, Int.cast_mul, Int.cast_pow, norm_global_coord p _ hp, hh.1, hh.2]
  field_simp [hQ,hq]
  <;> ring

private theorem vec_disk {t L : ℕ} (hL : 0 < L) (p : Label t → ℕ) (z : Label t → GaussianInt)
    (hp : ∀ k, (p k).Prime) (hb : BoundedOffsets p z) (b c : Block t)
    {a : ℤ × ℤ} (ha : a ∈ box L) :
    ‖(vec p z b c a : ℂ)‖ ≤ pairRadius L p b c := by
  have bound (u : Label t → ℤ) (hu : ∀ k, 0 ≤ (u k : ℚ) / p k ∧ (u k : ℚ) / p k < 1)
      (v : ℤ) (hv : v ∈ Ico (-(L : ℤ)) (L : ℤ)) :
      |normalized p u b c v| ≤ (L : ℚ) + 2 := by
    have hv' := mem_Ico.mp hv
    have hlo : -(L : ℚ) ≤ v := by exact_mod_cast hv'.1
    have hhi : (v : ℚ) < L := by exact_mod_cast hv'.2
    unfold normalized
    apply abs_le.mpr
    constructor <;> linarith [(hu (.inl b.1)).1,(hu (.inl b.1)).2,(hu (.inr b.2)).1,
      (hu (.inr b.2)).2,(hu (.inl c.1)).1,(hu (.inl c.1)).2,(hu (.inr c.2)).1,(hu (.inr c.2)).2]
  have hh := norm_pair_coord p z hp b c a
  have hq : 0 ≤ (modulus p b c : ℚ) := by positivity
  have coord (v : ℤ) (u : ℚ) (h : (v : ℚ) = (modulus p b c : ℚ)*u)
      (hu : |u| ≤ (L : ℚ) + 2) : |(v : ℝ)| ≤ (modulus p b c : ℝ) * ((L : ℝ) + 2) := by
    have h' : |(v : ℚ)| ≤ (modulus p b c : ℚ) * ((L : ℚ) + 2) := by
      rw [h, abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left hu hq
    have hi : |v| ≤ (modulus p b c : ℤ) * ((L : ℤ) + 2) := by exact_mod_cast h'
    exact_mod_cast hi
  have hx := coord _ _ hh.1 (bound _ (fun k => (hb k).1) _ (mem_product.mp ha).1)
  have hy := coord _ _ hh.2 (bound _ (fun k => (hb k).2) _ (mem_product.mp ha).2)
  have hn := Complex.norm_le_abs_re_add_abs_im (vec p z b c a : ℂ)
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at hn
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold pairRadius
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (modulus p b c)) (sub_nonneg.mpr h1)]

private theorem count_high {q : ℕ} {R : ℝ} {r : GaussianResidues.Residue q}
    (A : Finset GaussianInt) (hur : IsUnit r)
    (hA : ∀ v ∈ A, ‖(v : ℂ)‖ ≤ R ∧ GaussianNorm.residue q v = r) :
    A.card - (A.image (fun v => v.norm)).card ≤ (ResidueExceptions.collisionFiber q R r).card := by
  let C := ResidueExceptions.collisionFiber q R r
  have hi : Set.InjOn (fun v : GaussianInt => v.norm) (↑(A \ C) : Set GaussianInt) := by
    intro v hv w hw he
    have hv' := mem_sdiff.mp hv
    have hw' := mem_sdiff.mp hw
    by_contra hne
    have hv0 : v ≠ 0 := by
      intro h0
      apply hne
      exact h0.trans (GaussianInt.norm_eq_zero.mp (by simpa [h0] using he.symm)).symm
    obtain ⟨hdr,hvr⟩ := hA v hv'.1
    obtain ⟨hdw,hwr⟩ := hA w hw'.1
    apply hv'.2
    apply (ResidueExceptions.mem_collisionFiber _ _ _ _).mpr
    refine ⟨(HighCollisionCover.mem_collisionVectors _ _ _).mpr
      ⟨hv0,hdr,hvr ▸ hur,w,?_,Ne.symm hne,he,hvr.trans hwr.symm⟩,hvr⟩
    simpa only [mem_gaussianDisk,dist_zero_right] using hdw
  have hcard : (A \ C).card ≤ (A.image (fun v => v.norm)).card := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_subset_image sdiff_subset)
  have hcover : A.card ≤ (A \ C).card + C.card := card_le_card_sdiff_add_card
  change _ ≤ C.card
  omega

private theorem count_low {q : ℕ} {R : ℝ} {r : GaussianResidues.Residue q} (hR : 0 ≤ R)
    (A : Finset GaussianInt) (hA : ∀ v ∈ A, ‖(v : ℂ)‖ ≤ R ∧ GaussianNorm.residue q v = r) :
    (A.image (fun v => v.norm)).card ≤ (LowPalette.normPalette r R).card + 1 := by
  classical
  let P := (LowPalette.normPalette r R).image (fun n : ℕ => (n : ℤ))
  have hsub : A.image (fun v => v.norm) ⊆ insert 0 P := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    by_cases hz : v = 0
    · simp [hz]
    · apply mem_insert_of_mem
      obtain ⟨hvr,hres⟩ := hA v hv
      refine mem_image.mpr ⟨v.norm.natAbs,?_,GaussianInt.natCast_natAbs_norm v⟩
      refine mem_image.mpr ⟨v,mem_filter.mpr ⟨?_,hres⟩,rfl⟩
      apply (GaussianMass.mem_representatives (sq_nonneg R) v).mpr
      refine ⟨hz,?_⟩
      change GaussianDivisibility.normMass v ≤ _
      rw [GaussianDivisibility.normMass_eq_sq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) hR).mpr hvr
  exact (card_le_card hsub).trans ((card_insert_le 0 P).trans (Nat.add_le_add_right card_image_le 1))
end DistanceCounts.GridNorms
end

noncomputable section
open Filter Finset DistanceCounts
open scoped Topology
namespace DistanceCounts.GridNorms

private theorem grid_estimates {s L : ℕ} (hs : 0 < s) (hL : 0 < L)
    (p : Label (2*s) → ℕ) (z : Label (2*s) → GaussianInt) {η : ℝ}
    (hp : ∀ k, (p k).Prime) (hd : Function.Injective p)
    (hb : PairModulus.BoundedOffsets p z) (hu : ∀ k, IsUnit (GaussianNorm.residue (p k) (z k)))
    (he : CoarseConditions.PaletteBounds s L p z η) (b c : Block (2*s)) :
    let M := ((box L).image (shiftedNorm p (fun k => (z k).re) (fun k => (z k).im) b c)).card
    if c ∈ high b then ((box L).card - M : ℕ) ≤ (η + 1 / (L : ℝ)) * (L : ℝ)^2
    else (M : ℝ) ≤ (η + 1 / (L : ℝ)) * (L : ℝ)^2 := by
  dsimp only
  let A := (box L).image (vec p z b c)
  let q := PairModulus.modulus p b c
  let r := CoarseConditions.pairResidue p z b c
  let R := CoarseConditions.pairRadius L p b c
  have hA : ∀ v ∈ A, ‖(v : ℂ)‖ ≤ R ∧ GaussianNorm.residue q v = r := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact ⟨vec_disk hL p z hp hb b c ha, GaussianNorm.residue_add_denominator_mul _ _ (dvd_refl _) _ _⟩
  have hcard : A.card = (box L).card := card_image_of_injective _ (vec_injective p z hp b c)
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hl1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsum : (η + 1 / (L : ℝ)) * (L : ℝ)^2 = η*(L : ℝ)^2 + L := by field_simp
  rw [same_norm_card p z hp, ← hcard, hsum]
  have e := he b c
  by_cases hh : c ∈ high b
  · rw [if_pos hh]
    rw [if_pos ((high_iff hs b c).mp hh)] at e
    have hc := count_high A (PairModulus.numerator_isUnit p z hp hd b c (fun k _ =>hu k)) hA
    exact (show ((A.card - (A.image (fun v => v.norm)).card : ℕ) : ℝ) ≤
      ((ResidueExceptions.collisionFiber q R r).card : ℝ) by exact_mod_cast hc).trans (by linarith only [e,hl])
  · rw [if_neg hh]
    rw [if_neg (fun h => hh ((high_iff hs b c).mpr h))] at e
    have hc := count_low (show 0 ≤ R by dsimp [R,CoarseConditions.pairRadius]; positivity) A hA
    have hc' : ((A.image (fun v => v.norm)).card : ℝ) ≤ (LowPalette.normPalette r R).card + 1 := by
      exact_mod_cast hc
    exact hc'.trans (by linarith only [e,hl1])

end DistanceCounts.GridNorms

theorem proof_H1 : OMA.R_Erdos653_erdos_653_R2.H1 := by
  intro m
  let s := m+1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨fun L => OffsetSelection.tolerance s L + 1 / (L : ℝ), ?_, ?_⟩
  · simpa only [add_zero] using (OffsetSelection.tolerance_tendsto hs).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  · filter_upwards [ThreeProjections.eventually_lifts hs, OffsetSelection.primes_injective hs,
      eventually_gt_atTop (0 : ℕ)] with L ⟨z,hb,hu,hx,hy,hxy,he⟩ hd hL
    refine ⟨OffsetSelection.primes s L,fun k => (z k).re,fun k => (z k).im,hd,
      fun k => ⟨OffsetSelection.primes_prime _ _ _,OffsetSelection.primes_inert _ _ _⟩,hx,hy,hxy,?_⟩
    exact GridNorms.grid_estimates hs hL _ z (OffsetSelection.primes_prime s L) hd hb hu he
end
end

section
/-!
# A fixed bin width for the distance-count construction of Erdős 653

The grid, projection estimates and finite jitter inequalities below are adapted from
Liam Kruer and Jensen Kohlmeyer (gus), Conjectures.io, verified submission
257ce6dd-e3e5-4169-9d7e-2811092977ca, Main.lean, SHA-256
f3b51c0df8d3c8fb5ad2b71b01474345fc3dece2d1bd37c9d60b45acc711fde4.
https://conjectures.io/results/257ce6dd-e3e5-4169-9d7e-2811092977ca/solution

We use two rounded affine slopes directly, which makes both rounding errors
uniformly bounded. We choose the variance tolerance and the bin width before
the grid size, then realize the integer scores by bounded strip shifts.
-/

/-! Exact grid displacement counts and finite maximum-norm kernel estimates. -/

noncomputable section

namespace DistanceCounts
namespace GridPairs

open Finset
open scoped Classical

abbrev Grid (L : ℕ) := Fin L × Fin L

def displacement {L : ℕ} (p : Grid L × Grid L) : ℤ × ℤ :=
  ((p.2.1 : ℤ) - p.1.1, (p.2.2 : ℤ) - p.1.2)

def radius (d : ℤ × ℤ) : ℕ := max d.1.natAbs d.2.natAbs

def rho (L : ℕ) (d : ℤ × ℤ) : ℝ := (radius d : ℝ) / L

def multiplicity (L : ℕ) (d : ℤ × ℤ) : ℕ :=
  (L - d.1.natAbs) * (L - d.2.natAbs)

def coordinateFiber (L : ℕ) (d : ℤ) : Finset (Fin L × Fin L) :=
  univ.filter (fun p => (p.2 : ℤ) - p.1 = d)

lemma coordinateFiber_card (L : ℕ) (d : ℤ) :
    (coordinateFiber L d).card = L - d.natAbs := by
  classical
  have hcount : (coordinateFiber L d).card =
      (Ico (max 0 (-d)) (min (L : ℤ) (L - d))).card := by
    apply card_bij (fun p _ => (p.1 : ℤ))
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      simp only [mem_Ico]
      omega
    · intro p hp q hq hpq
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      apply Prod.ext <;> apply Fin.ext <;> omega
    · intro x hx
      simp only [mem_Ico] at hx
      have hx0 : 0 ≤ x := by omega
      have hy0 : 0 ≤ x + d := by omega
      let p : Fin L × Fin L :=
        (⟨x.toNat, by omega⟩, ⟨(x + d).toNat, by omega⟩)
      have hp : p ∈ coordinateFiber L d := by
        simp only [coordinateFiber, mem_filter, mem_univ, true_and]
        dsimp [p]
        omega
      exact ⟨p, hp, by dsimp [p]; omega⟩
  rw [hcount, Int.card_Ico]
  have hd := Int.natCast_natAbs d
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h] at hd
    omega
  · rw [abs_of_neg (lt_of_not_ge h)] at hd
    omega

/-- The histogram is derived from actual ordered pairs of grid points. -/
lemma multiplicity_eq_card (L : ℕ) (d : ℤ × ℤ) :
    multiplicity L d =
      (univ.filter (fun p : Grid L × Grid L => displacement p = d)).card := by
  classical
  have h : (univ.filter (fun p : Grid L × Grid L => displacement p = d)).card =
      ((coordinateFiber L d.1) ×ˢ (coordinateFiber L d.2)).card := by
    apply card_bij (fun p _ => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    · intro p hp
      have h := (mem_filter.mp hp).2
      simpa [coordinateFiber, displacement] using (Prod.ext_iff.mp h)
    · intro p hp q hq h
      rcases p with ⟨⟨a,b⟩,⟨c,e⟩⟩
      rcases q with ⟨⟨a',b'⟩,⟨c',e'⟩⟩
      simpa only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h
    · intro p hp
      refine ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), ?_, rfl⟩
      simpa [coordinateFiber, displacement, Prod.ext_iff] using hp
  rw [h, card_product, coordinateFiber_card, coordinateFiber_card]
  rfl

def displacements (L : ℕ) : Finset (ℤ × ℤ) :=
  univ.image (@displacement L)

/-- Exact finite summation by displacement, with both diagonal and boundary multiplicities. -/
lemma sum_by_displacement (L : ℕ) (f : ℤ × ℤ → ℝ) :
    (∑ p : Grid L × Grid L, f (displacement p)) =
      ∑ d ∈ displacements L, (multiplicity L d : ℝ) * f d := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (show Set.MapsTo (@displacement L) (univ : Finset (Grid L × Grid L))
      (displacements L) from fun p hp => mem_image_of_mem _ hp)]
  apply sum_congr rfl
  intro d hd
  rw [multiplicity_eq_card]
  calc
    (∑ p ∈ univ.filter (fun p : Grid L × Grid L => displacement p = d),
      f (displacement p)) =
        ∑ _p ∈ univ.filter (fun p : Grid L × Grid L => displacement p = d), f d := by
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
    _ = _ := by simp

lemma multiplicity_le (L : ℕ) (d : ℤ × ℤ) : multiplicity L d ≤ L ^ 2 := by
  unfold multiplicity
  calc
    (L - d.1.natAbs) * (L - d.2.natAbs) ≤ L * L :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = _ := by ring

lemma radius_pos_iff (d : ℤ × ℤ) : 0 < radius d ↔ d ≠ 0 := by
  rcases d with ⟨x,y⟩
  simp [radius, Int.natAbs_pos, Prod.ext_iff]
  tauto

lemma radius_le_iff (d : ℤ × ℤ) (k : ℕ) :
    radius d ≤ k ↔ -(k : ℤ) ≤ d.1 ∧ d.1 ≤ k ∧ -(k : ℤ) ≤ d.2 ∧ d.2 ≤ k := by
  have hx := Int.natCast_natAbs d.1
  have hy := Int.natCast_natAbs d.2
  rw [abs_eq_max_neg] at hx hy
  simp only [radius, max_le_iff]
  omega

def square (k : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(k : ℤ)) k) ×ˢ (Icc (-(k : ℤ)) k)

lemma mem_square (d : ℤ × ℤ) (k : ℕ) : d ∈ square k ↔ radius d ≤ k := by
  simp only [square, mem_product, mem_Icc, radius_le_iff]
  tauto

lemma square_card (k : ℕ) : (square k).card = (2 * k + 1) ^ 2 := by
  have h : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
  simp only [square, card_product, Int.card_Icc, h, pow_two]

lemma square_mono {j k : ℕ} (h : j ≤ k) : square j ⊆ square k := by
  intro d hd
  rw [mem_square] at hd ⊢
  omega

def shell (k : ℕ) : Finset (ℤ × ℤ) :=
  (square k).filter (fun d => radius d = k ∧ d ≠ 0)

lemma mem_shell (d : ℤ × ℤ) (k : ℕ) :
    d ∈ shell k ↔ radius d = k ∧ d ≠ 0 := by
  simp only [shell, mem_filter, mem_square]
  exact ⟨fun h => h.2, fun h => ⟨h.1.le, h⟩⟩

lemma shell_eq_sdiff {k : ℕ} (hk : 0 < k) :
    shell k = square k \ square (k - 1) := by
  ext d
  rw [mem_shell, mem_sdiff, mem_square, mem_square, ← radius_pos_iff]
  omega

/-- The exact maximum-norm shell count. -/
lemma shell_card (k : ℕ) : (shell k).card = 8 * k := by
  by_cases hk : k = 0
  · subst k
    have h : shell 0 = ∅ := by
      ext d
      simp only [mem_shell, notMem_empty, iff_false]
      rintro ⟨hd, hd0⟩
      have hpos := (radius_pos_iff d).mpr hd0
      omega
    simp [h]
  · rw [shell_eq_sdiff (Nat.pos_of_ne_zero hk), card_sdiff_of_subset
      (square_mono (Nat.sub_le _ _)), square_card, square_card]
    have h : k - 1 + 1 = k := by omega
    have heq : (2 * k + 1) ^ 2 = (2 * (k - 1) + 1) ^ 2 + 8 * k := by
      nlinarith
    omega

/-- Normalized singular sum over an arbitrary finite collection of displacements.
The value at zero is defined to be zero; all estimates below exclude zero explicitly. -/
def kernelSum (L : ℕ) (s : Finset (ℤ × ℤ)) : ℝ :=
  (∑ d ∈ s, (multiplicity L d : ℝ) / rho L d) / (L : ℝ) ^ 4


lemma kernelSum_mono (L : ℕ) {s t : Finset (ℤ × ℤ)} (h : s ⊆ t) :
    kernelSum L s ≤ kernelSum L t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg h (fun d hd hs => by unfold rho; positivity)

lemma kernelSum_le_unweighted (L : ℕ) (hL : 0 < L) (s : Finset (ℤ × ℤ)) :
    kernelSum L s ≤ (∑ d ∈ s, (radius d : ℝ)⁻¹) / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold kernelSum rho
  calc
    (∑ d ∈ s, (multiplicity L d : ℝ) / ((radius d : ℝ) / L)) / (L : ℝ)^4 ≤
        (∑ d ∈ s, (L : ℝ)^2 / ((radius d : ℝ) / L)) / (L : ℝ)^4 := by
      gcongr with d hd
      exact_mod_cast multiplicity_le L d
    _ = (∑ d ∈ s, (radius d : ℝ)⁻¹) / L := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      rw [← mul_sum, ← mul_sum]
      field_simp [hL'.ne']
      <;> ring


def inStrip (m : ℕ) (d : ℤ × ℤ) : Prop :=
  d.1.natAbs ≤ m ∨ d.2.natAbs ≤ m

def strips (N m : ℕ) : Finset (ℤ × ℤ) :=
  ((square N).erase 0).filter (inStrip m)

lemma mem_strips (N m : ℕ) (d : ℤ × ℤ) :
    d ∈ strips N m ↔ d ≠ 0 ∧ radius d ≤ N ∧ inStrip m d := by
  simp only [strips, mem_filter, mem_erase, mem_square]
  tauto

lemma abs_le_interval (z : ℤ) (m : ℕ) :
    z.natAbs ≤ m ↔ z ∈ Icc (-(m : ℤ)) m := by
  have hz := Int.natCast_natAbs z
  rw [abs_eq_max_neg] at hz
  simp only [mem_Icc]
  omega

lemma natAbs_eq_endpoints (z : ℤ) (k : ℕ) :
    z.natAbs = k ↔ z = -(k : ℤ) ∨ z = k := by
  have hz := Int.natCast_natAbs z
  rw [abs_eq_max_neg] at hz
  omega

/-- Outside the small square, each of the two strips has at most
`4 m + 2` points in a shell; their union has at most `8 m + 4`. -/
lemma strip_shell_card (m k : ℕ) :
    ((shell k).filter (inStrip m)).card ≤ 8 * min k m + 4 := by
  classical
  by_cases hkm : k ≤ m
  · rw [min_eq_left hkm]
    exact (card_filter_le _ _).trans (by rw [shell_card]; omega)
  · have hmk : m < k := by omega
    rw [min_eq_right (by omega)]
    let v : Finset (ℤ × ℤ) :=
      (Icc (-(m : ℤ)) m) ×ˢ {-(k : ℤ), (k : ℤ)}
    let h : Finset (ℤ × ℤ) :=
      ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ (Icc (-(m : ℤ)) m)
    have hsub : (shell k).filter (inStrip m) ⊆ v ∪ h := by
      intro d hd
      obtain ⟨hd, hs⟩ := mem_filter.mp hd
      have hk := ((mem_shell d k).mp hd).1
      dsimp [radius] at hk
      rcases hs with hx | hy
      · have hyk : d.2.natAbs = k := by omega
        apply mem_union.mpr
        left
        apply mem_product.mpr
        refine ⟨(abs_le_interval _ _).mp hx, ?_⟩
        simpa only [mem_insert, mem_singleton] using (natAbs_eq_endpoints _ _).mp hyk
      · have hxk : d.1.natAbs = k := by omega
        apply mem_union.mpr
        right
        apply mem_product.mpr
        refine ⟨?_, (abs_le_interval _ _).mp hy⟩
        simpa only [mem_insert, mem_singleton] using (natAbs_eq_endpoints _ _).mp hxk
    have hint : (Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    have hp : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := card_le_two
    calc
      ((shell k).filter (inStrip m)).card ≤ (v ∪ h).card := card_le_card hsub
      _ ≤ v.card + h.card := card_union_le _ _
      _ ≤ (2 * m + 1) * 2 + 2 * (2 * m + 1) := by
        dsimp [v, h]
        rw [card_product, card_product, hint]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_right _ hp)
      _ = 8 * m + 4 := by ring

def harmonicR (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹

lemma harmonicR_eq (N : ℕ) : harmonicR N = (harmonic N : ℝ) := by
  simp only [harmonicR, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma harmonicR_upper (N : ℕ) : harmonicR N ≤ 1 + Real.log N := by
  rw [harmonicR_eq]
  exact harmonic_le_one_add_log N

lemma harmonicR_lower (N : ℕ) : Real.log (N + 1 : ℕ) ≤ harmonicR N := by
  rw [harmonicR_eq]
  exact log_add_one_le_harmonic N

lemma sum_min_div (N m : ℕ) (hm : m ≤ N) :
    (∑ k ∈ Icc 1 N, ((min k m : ℕ) : ℝ) / k) =
      m + (m : ℝ) * (harmonicR N - harmonicR m) := by
  classical
  have hs : Icc 1 m ⊆ Icc 1 N := by
    intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  rw [← sum_sdiff hs]
  have hsmall : (∑ k ∈ Icc 1 m, ((min k m : ℕ) : ℝ) / k) = m := by
    calc
      (∑ k ∈ Icc 1 m, ((min k m : ℕ) : ℝ) / k) = ∑ _k ∈ Icc 1 m, (1 : ℝ) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_Icc.mp hk
        rw [min_eq_left hk'.2, div_self (by exact_mod_cast (show k ≠ 0 by omega))]
      _ = _ := by simp
  have hlarge : (∑ k ∈ Icc 1 N \ Icc 1 m, ((min k m : ℕ) : ℝ) / k) =
      (m : ℝ) * (harmonicR N - harmonicR m) := by
    calc
      (∑ k ∈ Icc 1 N \ Icc 1 m, ((min k m : ℕ) : ℝ) / k) =
          ∑ k ∈ Icc 1 N \ Icc 1 m, (m : ℝ) * (k : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro k hk
        simp only [mem_sdiff, mem_Icc] at hk
        rw [min_eq_right (by omega), div_eq_mul_inv]
      _ = (m : ℝ) * (harmonicR N - harmonicR m) := by
        rw [← mul_sum, sum_sdiff_eq_sub hs]
        rfl
  rw [hsmall, hlarge]
  ring

lemma strip_inverse_bound (N m : ℕ) (hm : m ≤ N) :
    (∑ d ∈ strips N m, (radius d : ℝ)⁻¹) ≤
      8 * (m + (m : ℝ) * (harmonicR N - harmonicR m)) + 4 * harmonicR N := by
  classical
  have hmap : Set.MapsTo radius (strips N m : Finset (ℤ × ℤ)) (Icc 1 N) := by
    intro d hd
    obtain ⟨hd0, hdN, hdm⟩ := (mem_strips N m d).mp hd
    exact mem_Icc.mpr ⟨(radius_pos_iff d).mpr hd0, hdN⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    (∑ k ∈ Icc 1 N, ∑ d ∈ (strips N m).filter (fun d => radius d = k),
        (radius d : ℝ)⁻¹) ≤
        ∑ k ∈ Icc 1 N, (8 * ((min k m : ℕ) : ℝ) + 4) / k := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_Icc.mp hk
      have hf : (strips N m).filter (fun d => radius d = k) =
          (shell k).filter (inStrip m) := by
        ext d
        simp only [mem_filter, mem_strips, mem_shell]
        constructor
        · rintro ⟨⟨hd0, hdN, hdm⟩, hdk⟩
          exact ⟨⟨hdk, hd0⟩, hdm⟩
        · rintro ⟨⟨hdk, hd0⟩, hdm⟩
          exact ⟨⟨hd0, hdk.trans_le hk'.2, hdm⟩, hdk⟩
      rw [hf]
      calc
        (∑ d ∈ (shell k).filter (inStrip m), (radius d : ℝ)⁻¹) =
            (((shell k).filter (inStrip m)).card : ℝ) / k := by
          calc
            (∑ d ∈ (shell k).filter (inStrip m), (radius d : ℝ)⁻¹) =
                ∑ _d ∈ (shell k).filter (inStrip m), (k : ℝ)⁻¹ := by
              apply sum_congr rfl
              intro d hd
              rw [((mem_shell d k).mp (mem_filter.mp hd).1).1]
            _ = _ := by simp [div_eq_mul_inv]
        _ ≤ (8 * ((min k m : ℕ) : ℝ) + 4) / k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast strip_shell_card m k
    _ = 8 * (m + (m : ℝ) * (harmonicR N - harmonicR m)) + 4 * harmonicR N := by
      calc
        (∑ k ∈ Icc 1 N, (8 * ((min k m : ℕ) : ℝ) + 4) / k) =
            8 * (∑ k ∈ Icc 1 N, ((min k m : ℕ) : ℝ) / k) + 4 * harmonicR N := by
          unfold harmonicR
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro k hk
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [sum_min_div N m hm]


lemma harmonic_tail_log_bound (L m : ℕ) (hL : 0 < L) (r : ℝ)
    (hr : 0 < r) (hm : r * L < m + 1) :
    harmonicR L - harmonicR m ≤ 1 + |Real.log r| := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp : 0 < r * (L : ℝ) := mul_pos hr hL'
  have hlog : Real.log (r * L) ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log hp hm.le
  rw [Real.log_mul hr.ne' hL'.ne'] at hlog
  have hup := harmonicR_upper L
  have hlo := harmonicR_lower m
  push_cast at hlo
  have habs := neg_le_abs (Real.log r)
  linarith

/-- Uniform finite strip domination. No limiting hypothesis or assumed histogram
enters the bound. The constant `20` is independent of both `L` and `r`. -/
lemma strips_bound (L : ℕ) (hL : 0 < L) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    kernelSum L (strips L ⌊r * L⌋₊) ≤
      20 * (r * (1 + |Real.log r|) + (1 + Real.log L) / L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let m := ⌊r * L⌋₊
  have hm0 : (m : ℝ) ≤ r * L := Nat.floor_le (mul_nonneg hr.le hL'.le)
  have hm1 : r * L < (m : ℝ) + 1 := Nat.lt_floor_add_one (r * L)
  have hmL : m ≤ L := by
    have h : (m : ℝ) ≤ L := hm0.trans (by nlinarith)
    exact_mod_cast h
  have ht := harmonic_tail_log_bound L m hL r hr hm1
  have hlogL : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hL)
  have hH := harmonicR_upper L
  have habs := abs_nonneg (Real.log r)
  have hmcast : (0 : ℝ) ≤ m := by positivity
  have hcoeff : (m : ℝ) * (harmonicR L - harmonicR m) ≤
      (m : ℝ) * (1 + |Real.log r|) := mul_le_mul_of_nonneg_left ht hmcast
  have hscale : (m : ℝ) * (1 + |Real.log r|) ≤
      (r * L) * (1 + |Real.log r|) :=
    mul_le_mul_of_nonneg_right hm0 (by positivity)
  calc
    kernelSum L (strips L m) ≤ (∑ d ∈ strips L m, (radius d : ℝ)⁻¹) / L :=
      kernelSum_le_unweighted L hL _
    _ ≤ (8 * (m + (m : ℝ) * (harmonicR L - harmonicR m)) +
        4 * harmonicR L) / L :=
      div_le_div_of_nonneg_right (strip_inverse_bound L m hmL) hL'.le
    _ ≤ 20 * (r * (1 + |Real.log r|) + (1 + Real.log L) / L) := by
      apply (div_le_iff₀ hL').mpr
      have heq : (20 * (r * (1 + |Real.log r|) + (1 + Real.log L) / L)) * L =
          20 * (r * L * (1 + |Real.log r|) + (1 + Real.log L)) := by
        field_simp [hL'.ne']
        <;> ring
      rw [heq]
      nlinarith [mul_nonneg hr.le habs, mul_nonneg (mul_nonneg hr.le habs) hL'.le]

lemma displacements_subset_square (L : ℕ) : displacements L ⊆ square L := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
  rw [mem_square]
  unfold radius displacement
  exact max_le
    (Int.natAbs_coe_sub_coe_le_of_le p.2.1.isLt.le p.1.1.isLt.le)
    (Int.natAbs_coe_sub_coe_le_of_le p.2.2.isLt.le p.1.2.isLt.le)


lemma coordinate_cutoff_iff (L : ℕ) (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) (z : ℤ) :
    (z.natAbs : ℝ) / L ≤ r ↔ z.natAbs ≤ ⌊r * L⌋₊ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_iff₀ hL', Nat.le_floor_iff (mul_nonneg hr hL'.le)]

/-- The two coordinate strips in the requested normalized coordinates. -/
lemma actual_strips_bound (L : ℕ) (hL : 0 < L) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    kernelSum L ((displacements L).filter (fun d => d ≠ 0 ∧
      ((d.1.natAbs : ℝ) / L ≤ r ∨ (d.2.natAbs : ℝ) / L ≤ r))) ≤
      20 * (r * (1 + |Real.log r|) + (1 + Real.log L) / L) := by
  apply (kernelSum_mono L ?_).trans (strips_bound L hL r hr hr1)
  intro d hd
  obtain ⟨hd, hd0, hdr⟩ := mem_filter.mp hd
  apply (mem_strips L ⌊r * L⌋₊ d).mpr
  refine ⟨hd0, (mem_square d L).mp (displacements_subset_square L hd), ?_⟩
  unfold inStrip
  simpa only [coordinate_cutoff_iff L hL r hr.le] using hdr


end GridPairs
end DistanceCounts
end

/-! Finite witness indices inside the unchanged full block/grid index space. -/

noncomputable section

namespace DistanceCounts.FineIndex

open scoped Classical

/-- This only reindexes possible witnesses; it does not modify the ambient configuration. -/
def witnessEquiv {K L : ℕ} (good : Finset (Fin K)) :
    Fin (good.card * L ^ 2) ≃ good × GridPairs.Grid L :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_coe, GridPairs.Grid, Fintype.card_fin, pow_two])).symm

def ambient {K L : ℕ} (good : Finset (Fin K)) (i : Fin (good.card * L ^ 2)) :
    Fin K × GridPairs.Grid L :=
  ⟨(witnessEquiv good i).1.val, (witnessEquiv good i).2⟩

theorem ambient_injective {K L : ℕ} (good : Finset (Fin K)) :
    Function.Injective (ambient (L := L) good) := by
  intro i j hij
  apply (witnessEquiv good).injective
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun x : Fin K × GridPairs.Grid L => x.1) hij
  · exact congrArg (fun x : Fin K × GridPairs.Grid L => x.2) hij

theorem ambient_mem {K L : ℕ} (good : Finset (Fin K)) (i : Fin (good.card * L ^ 2)) :
    (ambient good i).1 ∈ good := (witnessEquiv good i).1.property

def group {K L : ℕ} (good : Finset (Fin K)) (i : Fin (good.card * L ^ 2)) : Fin K × Fin L :=
  ⟨(ambient good i).1, (ambient good i).2.2⟩

end DistanceCounts.FineIndex
end

/-! Lebesgue interval laws, their convolution density, and finite integer periodization. -/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace DistanceCounts.ProjectionDensity

/-- Lebesgue density of normalized restricted volume on `[0,a)`, for `a > 0`. -/
def box (a : ℝ) : ℝ → ℝ := (Ico 0 a).indicator (fun _ => 1 / a)

/-- The underlying continuous law: scaled restricted Lebesgue measure, not counting measure. -/
def uniformIntervalMeasure (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal a)⁻¹ • volume.restrict (Ico 0 a)

theorem uniformIntervalMeasure_probability {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformIntervalMeasure a) := by
  constructor
  simp [uniformIntervalMeasure, Measure.smul_apply, ha.ne',
    ENNReal.inv_mul_cancel, ENNReal.ofReal_ne_zero_iff.mpr ha]

/-- Integration against the continuous uniform law is integration against `box`. -/
theorem integral_uniformIntervalMeasure {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂uniformIntervalMeasure a = ∫ x, box a x * f x := by
  have he : (fun x => box a x * f x) =
      (Ico 0 a).indicator (fun x => (1 / a) * f x) := by
    funext x
    exact (Set.indicator_mul_left (Ico 0 a) (fun _ => 1 / a) f).symm
  rw [he, integral_indicator measurableSet_Ico, integral_const_mul]
  simp [uniformIntervalMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal ha.le, smul_eq_mul, one_div]

/-- The explicit convolution of two interval densities. -/
def density (a b x : ℝ) : ℝ :=
  max 0 (min (min a b) (min x (a + b - x))) / (a * b)

theorem measurable_box (a : ℝ) : Measurable (box a) :=
  measurable_const.indicator measurableSet_Ico

theorem box_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ box a x := by
  by_cases hx : x ∈ Ico 0 a <;> simp [box, hx, le_of_lt ha]

theorem box_le {a : ℝ} (ha : 0 < a) (x : ℝ) : box a x ≤ 1 / a := by
  by_cases hx : x ∈ Ico 0 a <;> simp [box, hx, le_of_lt ha]

theorem integrable_box (a : ℝ) : Integrable (box a) := by
  exact (integrableOn_const (by simp : volume (Ico (0 : ℝ) a) ≠ ⊤)).integrable_indicator
    measurableSet_Ico

theorem integral_box {a : ℝ} (ha : 0 < a) : ∫ x, box a x = 1 := by
  simp [box, integral_indicator_const, Real.volume_real_Ico, max_eq_left ha.le,
    ha.ne', smul_eq_mul]


/-- Endpoint choices disappear only almost everywhere, not pointwise. -/
theorem box_product_ae (a b x : ℝ) :
    (fun t => box a t * box b (x - t)) =ᵐ[volume]
      (Ioo (max 0 (x - b)) (min a x)).indicator (fun _ => 1 / (a * b)) := by
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    apply ae_iff.mpr
    simp
  have hx : ∀ᵐ t : ℝ, t ≠ x := by
    apply ae_iff.mpr
    simp
  filter_upwards [h0, hx] with t ht0 htx
  have hm : (t ∈ Ico 0 a ∧ x - t ∈ Ico 0 b) ↔
      t ∈ Ioo (max 0 (x - b)) (min a x) := by
    simp only [mem_Ico, mem_Ioo, max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨lt_of_le_of_ne h1 (Ne.symm ht0), by linarith⟩,
        h2, lt_of_le_of_ne (by linarith) htx⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1.le, h3⟩, by linarith, by linarith⟩
  by_cases h1 : t ∈ Ico 0 a <;> by_cases h2 : x - t ∈ Ico 0 b <;>
    simp [box, ← hm, h1, h2, one_div, mul_inv, mul_comm]


theorem overlap_length (a b x : ℝ) :
    min a x - max 0 (x - b) = min (min a b) (min x (a + b - x)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem density_eq_integral (a b x : ℝ) :
    density a b x = ∫ t, box a t * box b (x - t) := by
  rw [integral_congr_ae (box_product_ae a b x), integral_indicator_const,
    Real.volume_real_Ioo, overlap_length]
  · simp only [density, smul_eq_mul, div_eq_mul_inv, one_mul, max_comm]
  · exact measurableSet_Ioo

theorem density_eq_convolution (a b : ℝ) :
    density a b = convolution (box a) (box b) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  exact density_eq_integral a b x

theorem density_eq_integral_swap (a b x : ℝ) :
    density a b x = ∫ t, box a (x - t) * box b t := by
  rw [density_eq_convolution]
  exact convolution_mul_swap

theorem integrable_density (a b : ℝ) : Integrable (density a b) := by
  rw [density_eq_convolution]
  exact (integrable_box a).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_box b)

theorem integral_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, density a b x = 1 := by
  rw [density_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_box a) (integrable_box b), integral_box ha, integral_box hb]
  simp

theorem density_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ density a b x := by
  exact div_nonneg (le_max_left _ _) (mul_pos ha hb).le

theorem density_eq_zero_of_notMem (a b x : ℝ) (hx : x ∉ Icc 0 (a + b)) :
    density a b x = 0 := by
  have h : min (min a b) (min x (a + b - x)) ≤ 0 := by
    have h1 := min_le_right (min a b) (min x (a + b - x))
    have h2 := min_le_left x (a + b - x)
    have h3 := min_le_right x (a + b - x)
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx <;> linarith
  simp [density, max_eq_left h]


theorem continuous_density (a b : ℝ) : Continuous (density a b) := by
  unfold density
  fun_prop

/-- The sharp spatial Lipschitz bound, rather than the also sufficient `2/(a*b)`. -/
theorem density_abs_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    |density a b x - density a b y| ≤ |x - y| / (a * b) := by
  have h1 : |min x (a + b - x) - min y (a + b - y)| ≤ |x - y| := by
    have he : a + b - x - (a + b - y) = -(x - y) := by ring
    simpa only [he, abs_neg, max_self] using
      abs_min_sub_min_le_max x (a + b - x) y (a + b - y)
  have h2 : |min (min a b) (min x (a + b - x)) -
      min (min a b) (min y (a + b - y))| ≤ |x - y| := by
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa using abs_nonneg (x - y)) h1)
  have h3 : |max 0 (min (min a b) (min x (a + b - x))) -
      max 0 (min (min a b) (min y (a + b - y)))| ≤ |x - y| := by
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simpa using abs_nonneg (x - y)) h2)
  unfold density
  rw [← sub_div, abs_div, abs_of_pos (mul_pos ha hb)]
  exact div_le_div_of_nonneg_right h3 (mul_pos ha hb).le

theorem lipschitzWith_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    LipschitzWith (NNReal.mk (a * b)⁻¹ (by positivity)) (density a b) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_mk, div_eq_mul_inv, mul_comm] using
    density_abs_sub_le ha hb x y

/-- Distinct integer translates of an interval of length at most one are disjoint. -/
theorem integer_translate_unique {a s : ℝ} (ha : a ≤ 1) {j k : ℤ}
    (hj : s - (j : ℝ) ∈ Ico 0 a) (hk : s - (k : ℝ) ∈ Ico 0 a) : j = k := by
  have hjk : (j : ℝ) < (k : ℝ) + 1 := by
    have := hj.1
    have := hk.2
    linarith
  have hkj : (k : ℝ) < (j : ℝ) + 1 := by
    have := hk.1
    have := hj.2
    linarith
  have h1 : j < k + 1 := by exact_mod_cast hjk
  have h2 : k < j + 1 := by exact_mod_cast hkj
  omega

theorem sum_box_integer_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (D : Finset ℤ) (s : ℝ) : ∑ k ∈ D, box a (s - (k : ℝ)) ≤ 1 / a := by
  classical
  by_cases h : ∃ k ∈ D, s - (k : ℝ) ∈ Ico 0 a
  · obtain ⟨k, hk, hks⟩ := h
    rw [Finset.sum_eq_single k]
    · exact box_le ha _
    · intro j hj hjk
      have hjs : s - (j : ℝ) ∉ Ico 0 a :=
        fun hjs => hjk (integer_translate_unique ha1 hjs hks)
      simp [box, hjs]
    · exact fun hnot => (hnot hk).elim
  · have hz : ∀ k ∈ D, box a (s - (k : ℝ)) = 0 := by
      intro k hk
      have hks : s - (k : ℝ) ∉ Ico 0 a := fun hks => h ⟨k, hk, hks⟩
      simp [box, hks]
    rw [Finset.sum_eq_zero hz]
    positivity

theorem integrable_box_product_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Integrable (fun t => box a (x - t) * box b t) := by
  apply ((integrable_box b).const_mul (1 / a)).mono'
  · exact (((measurable_box a).comp (measurable_const.sub measurable_id)).mul
      (measurable_box b)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (box_nonneg ha _) (box_nonneg hb _))]
    exact mul_le_mul_of_nonneg_right (box_le ha _) (box_nonneg hb _)

/-- Finite periodization needs no consecutiveness assumption on the integer shifts. -/
theorem sum_density_integer_le {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (D : Finset ℤ) (s : ℝ) : ∑ k ∈ D, density a b (s - (k : ℝ)) ≤ 1 / a := by
  have hi : ∀ k ∈ D, Integrable
      (fun t => box a (s - (k : ℝ) - t) * box b t) :=
    fun k _ => integrable_box_product_swap ha hb _
  calc
    ∑ k ∈ D, density a b (s - (k : ℝ)) =
        ∑ k ∈ D, ∫ t, box a (s - (k : ℝ) - t) * box b t := by
      apply Finset.sum_congr rfl
      intro k hk
      exact density_eq_integral_swap a b _
    _ = ∫ t, ∑ k ∈ D, box a (s - (k : ℝ) - t) * box b t :=
      (integral_finsetSum D hi).symm
    _ ≤ ∫ t, (1 / a) * box b t := by
      apply integral_mono (integrable_finsetSum D hi) ((integrable_box b).const_mul _)
      intro t
      dsimp only
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (box_nonneg hb t)
      simpa only [sub_right_comm] using sum_box_integer_le ha ha1 D (s - t)
    _ = 1 / a := by rw [integral_const_mul, integral_box hb, mul_one]

end DistanceCounts.ProjectionDensity
end

/-! Continuous parameter laws and their averaged pair kernels. No empirical measure or
Riemann-sum assertion is made in this file. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DistanceCounts.ParameterKernel

open ProjectionDensity

/-- The coordinates are `r ∈ [0,δ)` and `s ∈ [0,1)`, with normalized Lebesgue laws. -/
def parameterMeasure (δ : ℝ) : Measure (ℝ × ℝ) :=
  (uniformIntervalMeasure δ).prod (uniformIntervalMeasure 1)

def projection (δ u v : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - δ + p.1) * u + (1 + p.2) * v

theorem parameterMeasure_probability {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (parameterMeasure δ) := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  unfold parameterMeasure
  infer_instance

/-- The normalized triangular approximate identity. -/
def kernel (h x : ℝ) : ℝ := h⁻¹ * max 0 (1 - |x| / h)

theorem kernel_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ kernel h x := by
  exact mul_nonneg (inv_nonneg.mpr hh.le) (le_max_left _ _)

theorem kernel_le {h : ℝ} (hh : 0 < h) (x : ℝ) : kernel h x ≤ h⁻¹ := by
  unfold kernel
  calc
    h⁻¹ * max 0 (1 - |x| / h) ≤ h⁻¹ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
      exact max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg x) hh.le])
    _ = h⁻¹ := mul_one _

theorem kernel_eq_zero {h x : ℝ} (hh : 0 < h) (hx : h ≤ |x|) :
    kernel h x = 0 := by
  have : 1 ≤ |x| / h := (le_div_iff₀ hh).mpr (by simpa using hx)
  simp [kernel, max_eq_left (by linarith : 1 - |x| / h ≤ 0)]

theorem continuous_kernel (h : ℝ) : Continuous (kernel h) := by
  unfold kernel
  fun_prop

theorem kernel_hasCompactSupport {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (kernel h) := by
  apply HasCompactSupport.intro (K := Icc (-h) h) isCompact_Icc
  intro x hx
  apply kernel_eq_zero hh
  by_contra hn
  exact hx (abs_le.mp (le_of_lt (lt_of_not_ge hn)))

theorem integrable_kernel {h : ℝ} (hh : 0 < h) : Integrable (kernel h) :=
  (continuous_kernel h).integrable_of_hasCompactSupport (kernel_hasCompactSupport hh)

/-- Reuse the already computed convolution, rather than integrate a new tent function. -/
theorem kernel_eq_density {h : ℝ} (hh : 0 < h) (x : ℝ) :
    kernel h x = density h h (x + h) := by
  have hm : min (min h h) (min (x + h) (h + h - (x + h))) = h - |x| := by
    rw [min_self]
    rcases le_total 0 x with hx | hx
    · have hi : min (x + h) (h + h - (x + h)) = h + h - (x + h) :=
        min_eq_right (by linarith)
      have ho : min h (h + h - (x + h)) = h + h - (x + h) :=
        min_eq_right (by linarith)
      rw [hi, ho, abs_of_nonneg hx]
      ring
    · have hi : min (x + h) (h + h - (x + h)) = x + h :=
        min_eq_left (by linarith)
      have ho : min h (x + h) = x + h :=
        min_eq_right (by linarith)
      rw [hi, ho, abs_of_nonpos hx]
      ring
  unfold kernel density
  rw [hm]
  by_cases hx : |x| ≤ h
  · rw [max_eq_right (by apply sub_nonneg.mpr; exact (div_le_one hh).mpr hx),
      max_eq_right (sub_nonneg.mpr hx)]
    field_simp [hh.ne']
    <;> ring
  · have h1 : 1 - |x| / h ≤ 0 := by
      have : 1 ≤ |x| / h := (le_div_iff₀ hh).mpr (by simpa using le_of_not_ge hx)
      linarith
    simp [max_eq_left h1, max_eq_left (by linarith : h - |x| ≤ 0)]

theorem integral_kernel {h : ℝ} (hh : 0 < h) : ∫ x, kernel h x = 1 := by
  simp_rw [kernel_eq_density hh]
  rw [integral_add_right_eq_self, integral_density hh hh]

theorem integral_kernel_translate {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∫ x, kernel h (x - z) = 1 := by
  rw [integral_sub_right_eq_self, integral_kernel hh]

/-- Interval-integral version of the continuous uniform law. -/
theorem integral_uniform_eq_interval {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂uniformIntervalMeasure a = a⁻¹ * ∫ x in (0 : ℝ)..a, f x := by
  rw [integral_uniformIntervalMeasure ha]
  have he : (fun x => box a x * f x) = (Ico 0 a).indicator (fun x => a⁻¹ * f x) := by
    funext x
    simp [box, Set.indicator, one_div]
  rw [he, integral_indicator measurableSet_Ico, integral_const_mul,
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le ha.le]

/-- An affine image of a continuous uniform law, including negative slopes. -/
theorem integral_uniform_affine {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0)
    (c : ℝ) (f : ℝ → ℝ) :
    (∫ r, f (c + u * r) ∂uniformIntervalMeasure a) =
      ∫ x, box (a * |u|) x * f (c + min (a * u) 0 + x) := by
  have hw : 0 < a * |u| := mul_pos ha (abs_pos.mpr hu)
  rw [← integral_uniformIntervalMeasure hw, integral_uniform_eq_interval ha,
    integral_uniform_eq_interval hw, intervalIntegral.integral_comp_add_mul _ hu,
    intervalIntegral.integral_comp_add_left]
  simp only [mul_zero, add_zero, smul_eq_mul]
  rcases lt_or_gt_of_ne hu with hu | hu
  · rw [abs_of_neg hu, min_eq_left (mul_neg_of_pos_of_neg ha hu).le]
    have he : c + a * u + a * -u = c := by ring
    rw [he, intervalIntegral.integral_symm]
    have he' : c + u * a = c + a * u := by ring
    rw [he']
    field_simp [ha.ne', hu.ne]
    <;> ring
  · rw [abs_of_pos hu, min_eq_right (mul_pos ha hu).le]
    simp only [add_zero]
    have he : c + u * a = c + a * u := by ring
    rw [he]
    field_simp [ha.ne', hu.ne']
    <;> ring

/-- The lower endpoint of the projection interval. -/
def leftEndpoint (δ u v : ℝ) : ℝ :=
  (1 - δ) * u + v + min (δ * u) 0 + min v 0

/-- The density when neither displacement coordinate vanishes. -/
def pairDensity (δ u v x : ℝ) : ℝ :=
  density (δ * |u|) |v| (x - leftEndpoint δ u v)


theorem integrable_pairDensity (δ u v : ℝ) : Integrable (pairDensity δ u v) :=
  (integrable_density _ _).comp_sub_right _


/-- Joint regularity holds on the entire open nondegenerate parameter region. -/
theorem continuousAt_pairDensity {δ u v x : ℝ} (hδ : 0 < δ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => pairDensity p.1 p.2.1 p.2.2.1 p.2.2.2)
      (δ, u, v, x) := by
  have hden : δ * |u| * |v| ≠ 0 :=
    (mul_pos (mul_pos hδ (abs_pos.mpr hu)) (abs_pos.mpr hv)).ne'
  unfold pairDensity density leftEndpoint
  fun_prop (disch := exact hden)

/-- A spatial error estimate that is uniform when the two widths are bounded below. -/
theorem pairDensity_abs_sub_le {δ u v : ℝ} (hδ : 0 < δ) (hu : u ≠ 0) (hv : v ≠ 0)
    (x y : ℝ) :
    |pairDensity δ u v x - pairDensity δ u v y| ≤ |x - y| / (δ * |u| * |v|) := by
  unfold pairDensity
  simpa only [sub_sub_sub_cancel_right] using density_abs_sub_le
    (mul_pos hδ (abs_pos.mpr hu)) (abs_pos.mpr hv)
    (x - leftEndpoint δ u v) (y - leftEndpoint δ u v)

/-- Fubini and translation identify convolution against every bounded continuous test function. -/
theorem integral_boxes_add (a b c : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ x, box a x * ∫ y, box b y * f (c + x + y)) =
      ∫ z, density a b (z - c) * f z := by
  have hi : Integrable (fun p : ℝ × ℝ =>
      box a p.2 * box b (p.1 - p.2) * f (c + p.1)) (volume.prod volume) := by
    exact ((integrable_box a).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_box b)).mul_bdd
      (hf.comp (continuous_const.add continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => hM _)
  symm
  calc
    (∫ z, density a b (z - c) * f z) =
        ∫ z, density a b z * f (c + z) := by
      rw [← integral_add_left_eq_self (f := fun z => density a b (z - c) * f z) c]
      simp only [add_sub_cancel_left]
    _ = ∫ z, ∫ t, box a t * box b (z - t) * f (c + z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [density_eq_integral, integral_mul_const]
    _ = ∫ t, ∫ z, box a t * box b (z - t) * f (c + z) :=
      integral_integral_swap hi
    _ = ∫ t, box a t * ∫ y, box b y * f (c + t + y) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_add_right_eq_self
        (fun z => box a t * box b (z - t) * f (c + z)) t]
      simp only [add_sub_cancel_right]
      rw [← integral_const_mul]
      congr 1
      funext y
      have he : c + (y + t) = c + t + y := by ring
      rw [he, mul_assoc]

/-- The actual projection law, tested against arbitrary bounded continuous real functions. -/
theorem integral_projection {δ u v : ℝ} (hδ : 0 < δ) (hu : u ≠ 0) (hv : v ≠ 0)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ p, f (projection δ u v p) ∂parameterMeasure δ) =
      ∫ x, pairDensity δ u v x * f x := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have hi : Integrable (fun p => f (projection δ u v p)) (parameterMeasure δ) := by
    letI := parameterMeasure_probability hδ
    apply Integrable.of_bound (C := M)
    · exact (hf.comp (by unfold projection; fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => hM _
  rw [parameterMeasure, integral_prod _ hi]
  let c := (1 - δ) * u + v
  have houter :
      (∫ r, ∫ s, f (projection δ u v (r, s)) ∂uniformIntervalMeasure 1
          ∂uniformIntervalMeasure δ) =
      ∫ x, box (δ * |u|) x *
        ∫ s, f (c + (min (δ * u) 0 + x) + v * s) ∂uniformIntervalMeasure 1 := by
    convert integral_uniform_affine hδ hu 0
      (fun t => ∫ s, f (c + t + v * s) ∂uniformIntervalMeasure 1) using 1
    · congr 1
      funext r
      congr 1
      funext s
      congr 1
      dsimp [projection, c]
      ring
    · simp only [zero_add]
  rw [houter]
  calc
    (∫ x, box (δ * |u|) x *
        ∫ s, f (c + (min (δ * u) 0 + x) + v * s) ∂uniformIntervalMeasure 1) =
      ∫ x, box (δ * |u|) x *
        ∫ y, box |v| y * f (leftEndpoint δ u v + x + y) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_uniform_affine (by norm_num : (0 : ℝ) < 1) hv]
      simp only [one_mul]
      congr 2
      funext y
      congr 2
      dsimp [leftEndpoint, c]
      ring
    _ = ∫ x, pairDensity δ u v x * f x :=
      integral_boxes_add _ _ _ hf hM

theorem integrable_projection_test {δ : ℝ} (hδ : 0 < δ) (u v : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun p => f (projection δ u v p)) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  exact Integrable.of_bound (hf.comp (by unfold projection; fun_prop)).aestronglyMeasurable
    M (Eventually.of_forall fun p => hM _)


theorem integral_uniform_kernel_le {a u h : ℝ} (ha : 0 < a) (hu : u ≠ 0)
    (hh : 0 < h) (c z : ℝ) :
    (∫ r, kernel h (c + u * r - z) ∂uniformIntervalMeasure a) ≤ 1 / (a * |u|) := by
  rw [integral_uniform_affine ha hu c (fun t => kernel h (t - z))]
  let d := c + min (a * u) 0 - z
  have he : ∀ x, c + min (a * u) 0 + x - z = d + x := by
    intro x
    dsimp [d]
    ring
  simp_rw [he]
  have hw : 0 < a * |u| := mul_pos ha (abs_pos.mpr hu)
  have hi : Integrable (fun x => box (a * |u|) x * kernel h (d + x)) :=
    (integrable_box _).mul_bdd
      ((continuous_kernel h).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
        exact kernel_le hh _)
  calc
    (∫ x, box (a * |u|) x * kernel h (d + x)) ≤
        ∫ x, (1 / (a * |u|)) * kernel h (d + x) :=
      integral_mono hi ((integrable_kernel hh).comp_add_left d |>.const_mul _)
        (fun x => mul_le_mul_of_nonneg_right (box_le hw _) (kernel_nonneg hh _))
    _ = 1 / (a * |u|) := by
      rw [integral_const_mul, integral_add_left_eq_self, integral_kernel hh, mul_one]

def averagedKernel (δ u v h z : ℝ) : ℝ :=
  ∫ p, kernel h (projection δ u v p - z) ∂parameterMeasure δ

theorem averagedKernel_nonneg {h : ℝ} (hh : 0 < h) (δ u v z : ℝ) :
    0 ≤ averagedKernel δ u v h z :=
  integral_nonneg fun p => kernel_nonneg hh _

theorem integrable_parameter_kernel {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (u v z : ℝ) :
    Integrable (fun p => kernel h (projection δ u v p - z)) (parameterMeasure δ) :=
  integrable_projection_test hδ u v
    ((continuous_kernel h).comp (continuous_id.sub continuous_const))
    (fun x => by
      change ‖kernel h (x - z)‖ ≤ h⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
      exact kernel_le hh _)

/-- Conditioning on the first coordinate; no hypothesis on the second displacement. -/
theorem averagedKernel_le_left {δ u h : ℝ} (hδ : 0 < δ) (hu : u ≠ 0)
    (hh : 0 < h) (v z : ℝ) :
    averagedKernel δ u v h z ≤ 1 / (δ * |u|) := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have hi := integrable_parameter_kernel hδ hh u v z
  unfold averagedKernel parameterMeasure
  rw [integral_prod_symm _ hi]
  calc
    (∫ s, ∫ r, kernel h (projection δ u v (r, s) - z)
        ∂uniformIntervalMeasure δ ∂uniformIntervalMeasure 1) ≤
        ∫ _ : ℝ, 1 / (δ * |u|) ∂uniformIntervalMeasure 1 := by
      apply integral_mono hi.integral_prod_right (integrable_const _)
      intro s
      change (∫ r, kernel h (projection δ u v (r, s) - z)
        ∂uniformIntervalMeasure δ) ≤ 1 / (δ * |u|)
      calc
        (∫ r, kernel h (projection δ u v (r, s) - z) ∂uniformIntervalMeasure δ) =
            ∫ r, kernel h ((1 - δ) * u + (1 + s) * v + u * r - z)
              ∂uniformIntervalMeasure δ := by
          apply integral_congr_ae
          filter_upwards with r
          apply congrArg (kernel h)
          dsimp [projection]
          ring
        _ ≤ 1 / (δ * |u|) :=
          integral_uniform_kernel_le hδ hu hh ((1 - δ) * u + (1 + s) * v) z
    _ = 1 / (δ * |u|) := by simp

/-- Conditioning on the second coordinate; no hypothesis on the first displacement. -/
theorem averagedKernel_le_right {δ v h : ℝ} (hδ : 0 < δ) (hv : v ≠ 0)
    (hh : 0 < h) (u z : ℝ) :
    averagedKernel δ u v h z ≤ 1 / |v| := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have hi := integrable_parameter_kernel hδ hh u v z
  unfold averagedKernel parameterMeasure
  rw [integral_prod _ hi]
  calc
    (∫ r, ∫ s, kernel h (projection δ u v (r, s) - z)
        ∂uniformIntervalMeasure 1 ∂uniformIntervalMeasure δ) ≤
        ∫ _ : ℝ, 1 / |v| ∂uniformIntervalMeasure δ := by
      apply integral_mono hi.integral_prod_left (integrable_const _)
      intro r
      change (∫ s, kernel h (projection δ u v (r, s) - z)
        ∂uniformIntervalMeasure 1) ≤ 1 / |v|
      calc
        (∫ s, kernel h (projection δ u v (r, s) - z) ∂uniformIntervalMeasure 1) =
            ∫ s, kernel h ((1 - δ + r) * u + v + v * s - z)
              ∂uniformIntervalMeasure 1 := by
          apply integral_congr_ae
          filter_upwards with s
          apply congrArg (kernel h)
          dsimp [projection]
          ring
        _ ≤ 1 / |v| := by
          simpa only [one_mul] using
            integral_uniform_kernel_le (by norm_num : (0 : ℝ) < 1) hv hh
              ((1 - δ + r) * u + v) z
    _ = 1 / |v| := by simp

/-- Uniform in the bandwidth and in an arbitrary real translation, including axial pairs. -/
theorem averagedKernel_le {δ u v h : ℝ} (hδ : 0 < δ) (huv : u ≠ 0 ∨ v ≠ 0)
    (hh : 0 < h) (z : ℝ) :
    averagedKernel δ u v h z ≤ (1 + δ⁻¹) / max |u| |v| := by
  rcases le_total |u| |v| with hcmp | hcmp
  · have hv : v ≠ 0 := by
      intro hv
      simp only [hv, abs_zero, abs_nonpos_iff] at hcmp
      exact huv.elim (fun hu => hu hcmp) (fun hv' => hv' hv)
    rw [max_eq_right hcmp]
    exact (averagedKernel_le_right hδ hv hh u z).trans
      (div_le_div_of_nonneg_right (by have := inv_nonneg.mpr hδ.le; linarith)
        (abs_nonneg v))
  · have hu : u ≠ 0 := by
      intro hu
      simp only [hu, abs_zero, abs_nonpos_iff] at hcmp
      exact huv.elim (fun hu' => hu' hu) (fun hv => hv hcmp)
    rw [max_eq_left hcmp]
    calc
      averagedKernel δ u v h z ≤ 1 / (δ * |u|) := averagedKernel_le_left hδ hu hh v z
      _ = δ⁻¹ / |u| := by simp only [div_eq_mul_inv, mul_inv, one_mul]
      _ ≤ (1 + δ⁻¹) / |u| :=
        div_le_div_of_nonneg_right (by linarith) (abs_nonneg u)

/-- In the non-axial case the parameter average is convolution against the explicit law. -/
theorem averagedKernel_eq_integral {δ u v h : ℝ} (hδ : 0 < δ) (hu : u ≠ 0)
    (hv : v ≠ 0) (hh : 0 < h) (z : ℝ) :
    averagedKernel δ u v h z = ∫ x, pairDensity δ u v x * kernel h (x - z) :=
  integral_projection hδ hu hv
    ((continuous_kernel h).comp (continuous_id.sub continuous_const))
    (fun x => by
      change ‖kernel h (x - z)‖ ≤ h⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
      exact kernel_le hh _)

/-- A quantitative approximate-identity estimate, uniform in the target. -/
theorem averagedKernel_error {δ u v h : ℝ} (hδ : 0 < δ) (hu : u ≠ 0)
    (hv : v ≠ 0) (hh : 0 < h) (z : ℝ) :
    |averagedKernel δ u v h z - pairDensity δ u v z| ≤ h / (δ * |u| * |v|) := by
  have hD : 0 < δ * |u| * |v| :=
    mul_pos (mul_pos hδ (abs_pos.mpr hu)) (abs_pos.mpr hv)
  have hk : Integrable (fun x => kernel h (x - z)) := (integrable_kernel hh).comp_sub_right z
  have hp : Integrable (fun x => pairDensity δ u v x * kernel h (x - z)) :=
    (integrable_pairDensity _ _ _).mul_bdd
      ((continuous_kernel h).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
        exact kernel_le hh _)
  have he : (∫ x, (pairDensity δ u v x - pairDensity δ u v z) * kernel h (x - z)) =
      averagedKernel δ u v h z - pairDensity δ u v z := by
    simp_rw [sub_mul]
    rw [integral_sub hp (hk.const_mul _), integral_const_mul, integral_kernel_translate hh,
      mul_one, ← averagedKernel_eq_integral hδ hu hv hh]
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖∫ x, (pairDensity δ u v x - pairDensity δ u v z) * kernel h (x - z)‖ ≤
        ∫ x, (h / (δ * |u| * |v|)) * kernel h (x - z) := by
      apply norm_integral_le_of_norm_le (hk.const_mul _)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hh _)]
      by_cases hx : |x - z| ≤ h
      · exact mul_le_mul_of_nonneg_right
          ((pairDensity_abs_sub_le hδ hu hv x z).trans
            (div_le_div_of_nonneg_right hx hD.le)) (kernel_nonneg hh _)
      · rw [kernel_eq_zero hh (le_of_not_ge hx)]
        simp
    _ = h / (δ * |u| * |v|) := by
      rw [integral_const_mul, integral_kernel_translate hh, mul_one]

/-- Perturbations and smoothing errors are simultaneous, not iterated limits. -/
theorem averagedKernel_perturbed_error {δ u v h : ℝ} (hδ : 0 < δ) (hu : u ≠ 0)
    (hv : v ≠ 0) (hh : 0 < h) (z e : ℝ) :
    |averagedKernel δ u v h (z + e) - pairDensity δ u v z| ≤
      (h + |e|) / (δ * |u| * |v|) := by
  calc
    |averagedKernel δ u v h (z + e) - pairDensity δ u v z| ≤
        |averagedKernel δ u v h (z + e) - pairDensity δ u v (z + e)| +
          |pairDensity δ u v (z + e) - pairDensity δ u v z| := abs_sub_le _ _ _
    _ ≤ h / (δ * |u| * |v|) + |e| / (δ * |u| * |v|) := by
      apply add_le_add (averagedKernel_error hδ hu hv hh _)
      simpa only [add_sub_cancel_left] using pairDensity_abs_sub_le hδ hu hv (z + e) z
    _ = (h + |e|) / (δ * |u| * |v|) := (add_div _ _ _).symm

/-- Uniform error on every region a positive distance from either coordinate axis.
No upper bound on the displacements or target is necessary for this estimate. -/
theorem averagedKernel_uniform_error {δ η u v h : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hu : η ≤ |u|) (hv : η ≤ |v|) (hh : 0 < h) (z e : ℝ) :
    |averagedKernel δ u v h (z + e) - pairDensity δ u v z| ≤
      (h + |e|) / (δ * η * η) := by
  have hu0 : u ≠ 0 := abs_pos.mp (hη.trans_le hu)
  have hv0 : v ≠ 0 := abs_pos.mp (hη.trans_le hv)
  have hD : δ * η * η ≤ δ * |u| * |v| :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu hδ.le) hv hη.le
      (mul_nonneg hδ.le (abs_nonneg u))
  exact (averagedKernel_perturbed_error hδ hu0 hv0 hh z e).trans
    (div_le_div_of_nonneg_left (add_nonneg hh.le (abs_nonneg e))
      (mul_pos (mul_pos hδ hη) hη) hD)

/-- Joint limit in bandwidth and translation perturbation for a nondegenerate fixed pair. -/
theorem tendsto_averagedKernel {ι : Type*} {l : Filter ι} {δ u v : ℝ}
    (hδ : 0 < δ) (hu : u ≠ 0) (hv : v ≠ 0) (z : ℝ)
    {h e : ι → ℝ} (hh : ∀ᶠ i in l, 0 < h i)
    (hh0 : Tendsto h l (𝓝 0)) (he0 : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => averagedKernel δ u v (h i) (z + e i)) l
      (𝓝 (pairDensity δ u v z)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
  · filter_upwards [hh] with i hi
    simpa only [Real.norm_eq_abs] using averagedKernel_perturbed_error hδ hu hv hi z (e i)
  · have habs : Tendsto (fun i => |e i|) l (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using he0.abs
    simpa only [zero_add, zero_div] using
      (hh0.add habs).div_const (δ * |u| * |v|)

/- The remaining mesoscopic theorem must connect these continuous parameter averages to
the empirical pair measures, justify the off-axis Riemann sums, and control the discarded
near-diagonal/near-axis pairs. No such empirical convergence or final L² assertion is
included among the conclusions above. -/

end DistanceCounts.ParameterKernel
end

/-! Finite empirical box smoothing with Lebesgue measure. -/

noncomputable section

open Set MeasureTheory

namespace DistanceCounts.EmpiricalEnergy

open ProjectionDensity

/-- Translate a half-open box without changing its endpoint convention. -/
theorem box_translate (h a t : ℝ) :
    box h (t - a) = (Ico a (a + h)).indicator (fun _ => 1 / h) t := by
  have hm : t - a ∈ Ico 0 h ↔ t ∈ Ico a (a + h) := by
    simp only [mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [box, Set.indicator, hm]

/-- Actual interval intersection: no reflection of a half-open interval is used.
Thus this identity is even pointwise, and does not identify differing endpoints. -/
theorem box_overlap (h a b t : ℝ) :
    box h (t - a) * box h (t - b) =
      (Ico (max a b) (min (a + h) (b + h))).indicator (fun _ => 1 / (h * h)) t := by
  have hm : (t ∈ Ico a (a + h) ∧ t ∈ Ico b (b + h)) ↔
      t ∈ Ico (max a b) (min (a + h) (b + h)) := by
    simp only [mem_Ico, max_le_iff, lt_min_iff]
    tauto
  rw [box_translate, box_translate]
  by_cases ha : t ∈ Ico a (a + h) <;> by_cases hb : t ∈ Ico b (b + h) <;>
    simp [Set.indicator, ← hm, ha, hb, one_div, mul_inv]

theorem integrable_box_translate (h a : ℝ) : Integrable (fun t => box h (t - a)) :=
  (integrable_box h).comp_sub_right a

theorem integral_box_translate {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ t, box h (t - a) = 1 := by
  rw [integral_sub_right_eq_self, integral_box hh]

theorem integrable_box_overlap (h a b : ℝ) :
    Integrable (fun t => box h (t - a) * box h (t - b)) := by
  simp_rw [box_overlap]
  exact (integrableOn_const (by simp :
    volume (Ico (max a b) (min (a + h) (b + h))) ≠ ⊤)).integrable_indicator
    measurableSet_Ico

theorem overlap_length (h a b : ℝ) :
    min (a + h) (b + h) - max a b = h - |a - b| := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left (by linarith), max_eq_right hab, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left hba, abs_of_nonneg (by linarith)]
    ring

/-- The exact overlap is the existing normalized triangular kernel. -/
theorem integral_box_overlap {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    (∫ t, box h (t - a) * box h (t - b)) = ParameterKernel.kernel h (a - b) := by
  simp_rw [box_overlap]
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, overlap_length]
  simp only [smul_eq_mul, ParameterKernel.kernel]
  by_cases hab : |a - b| ≤ h
  · rw [max_eq_left (sub_nonneg.mpr hab),
      max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr hab))]
    field_simp [hh.ne']
    <;> ring
  · have h₁ : h - |a - b| ≤ 0 := by linarith
    have h₂ : 1 - |a - b| / h ≤ 0 := by
      have := (le_div_iff₀ hh).mpr (show 1 * h ≤ |a - b| by linarith)
      linarith
    simp [max_eq_right h₁, max_eq_left h₂]

theorem integrable_box_sub_abs (h a b : ℝ) :
    Integrable (fun t => |box h (t - a) - box h (t - b)|) :=
  ((integrable_box_translate h a).sub (integrable_box_translate h b)).abs

/-- The symmetric difference formula uses the actual half-open intervals. -/
theorem box_sub_abs {h : ℝ} (hh : 0 < h) (a b t : ℝ) :
    |box h (t - a) - box h (t - b)| =
      box h (t - a) + box h (t - b) - 2 * h * (box h (t - a) * box h (t - b)) := by
  by_cases ha : t - a ∈ Ico 0 h <;> by_cases hb : t - b ∈ Ico 0 h <;>
    simp [box, ha, hb, abs_of_pos hh, abs_neg] <;>
    field_simp [hh.ne'] <;> ring

theorem integral_box_sub_abs {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    (∫ t, |box h (t - a) - box h (t - b)|) =
      2 - 2 * h * ParameterKernel.kernel h (a - b) := by
  simp_rw [box_sub_abs hh]
  rw [integral_sub
    (f := fun t : ℝ => box h (t - a) + box h (t - b))
    (g := fun t : ℝ => 2 * h * (box h (t - a) * box h (t - b)))
    ((integrable_box_translate h a).add (integrable_box_translate h b))
    ((integrable_box_overlap h a b).const_mul (2 * h)),
    integral_add (f := fun t : ℝ => box h (t - a))
      (g := fun t : ℝ => box h (t - b))
      (integrable_box_translate h a) (integrable_box_translate h b),
    integral_const_mul, integral_box_translate hh, integral_box_translate hh,
    integral_box_overlap hh]
  ring

theorem integral_box_sub_abs_le {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    (∫ t, |box h (t - a) - box h (t - b)|) ≤ 2 * |a - b| / h := by
  rw [integral_box_sub_abs hh]
  have hk : 1 - h * ParameterKernel.kernel h (a - b) ≤ |a - b| / h := by
    unfold ParameterKernel.kernel
    rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    linarith [le_max_right (0 : ℝ) (1 - |a - b| / h)]
  calc
    2 - 2 * h * ParameterKernel.kernel h (a - b) =
        2 * (1 - h * ParameterKernel.kernel h (a - b)) := by ring
    _ ≤ 2 * (|a - b| / h) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = 2 * |a - b| / h := by ring

section Finite

variable {I : Type*} [Fintype I]

/-- The actual finite empirical density, with one box of mass one per center. -/
def smoothed (z : I → ℝ) (h t : ℝ) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, box h (t - z i)

theorem smoothed_nonneg (z : I → ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ smoothed z h t := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ => box_nonneg hh _

theorem integrable_smoothed (z : I → ℝ) (h : ℝ) : Integrable (smoothed z h) := by
  exact (integrable_finsetSum Finset.univ
    (fun i _ => integrable_box_translate h (z i))).const_mul _

theorem integral_smoothed [Nonempty I] (z : I → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t, smoothed z h t = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty I)).ne'
  unfold smoothed
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ => integrable_box_translate h (z i))]
  simp [integral_box_translate hh, hn]

/-- Finite expansion, before taking any integral. -/
theorem smoothed_sq (z : I → ℝ) (h t : ℝ) :
    smoothed z h t ^ 2 = (Fintype.card I : ℝ)⁻¹ ^ 2 *
      ∑ i, ∑ j, box h (t - z i) * box h (t - z j) := by
  classical
  unfold smoothed
  rw [mul_pow]
  congr 1
  rw [pow_two, Finset.sum_mul_sum]

theorem integrable_smoothed_sq (z : I → ℝ) (h : ℝ) :
    Integrable (fun t => smoothed z h t ^ 2) := by
  simp_rw [smoothed_sq]
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_box_overlap h (z i) (z j)))).const_mul _

/-- Exact Lebesgue self-energy, including the diagonal pairs. -/
theorem integral_smoothed_sq (z : I → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t, smoothed z h t ^ 2) = (Fintype.card I : ℝ)⁻¹ ^ 2 *
      ∑ i, ∑ j, ParameterKernel.kernel h (z i - z j) := by
  simp_rw [smoothed_sq]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => integrable_box_overlap h (z i) (z j)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_box_overlap h (z i) (z j))]
  simp_rw [integral_box_overlap hh]

theorem integrable_smoothed_sub_abs (z w : I → ℝ) (h : ℝ) :
    Integrable (fun t => |smoothed z h t - smoothed w h t|) :=
  ((integrable_smoothed z h).sub (integrable_smoothed w h)).abs

/-- A sharper version retaining the mean displacement rather than its maximum. -/
theorem integral_smoothed_sub_abs_le_mean (z w : I → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t, |smoothed z h t - smoothed w h t|) ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, 2 * |z i - w i| / h := by
  classical
  calc
    (∫ t, |smoothed z h t - smoothed w h t|) ≤
        ∫ t, (Fintype.card I : ℝ)⁻¹ * ∑ i, |box h (t - z i) - box h (t - w i)| := by
      apply integral_mono (integrable_smoothed_sub_abs z w h)
        ((integrable_finsetSum Finset.univ
          (fun i _ => integrable_box_sub_abs h (z i) (w i))).const_mul _)
      intro t
      simp only [smoothed, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (Fintype.card I : ℝ)⁻¹ * ∑ i, ∫ t, |box h (t - z i) - box h (t - w i)| := by
      rw [integral_const_mul, integral_finsetSum Finset.univ
        (fun i _ => integrable_box_sub_abs h (z i) (w i))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => integral_box_sub_abs_le hh (z i) (w i)) (by positivity)

theorem integral_smoothed_sub_abs_le [Nonempty I] (z w : I → ℝ)
    {h τ : ℝ} (hh : 0 < h) (hz : ∀ i, |z i - w i| ≤ τ) :
    (∫ t, |smoothed z h t - smoothed w h t|) ≤ 2 * τ / h := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty I)).ne'
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, 2 * |z i - w i| / h :=
      integral_smoothed_sub_abs_le_mean z w hh
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, 2 * τ / h := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hz i) (by norm_num)) hh.le
    _ = _ := by simp [hn, mul_assoc]

end Finite

/-- Integrability of the actual cross-term; global boundedness of the test is unnecessary. -/
theorem integrable_box_test {f : ℝ → ℝ} (hf : Integrable f) {h : ℝ}
    (hh : 0 < h) (a : ℝ) : Integrable (fun t => box h (t - a) * f t) := by
  exact hf.bdd_mul
    ((measurable_box h).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg hh _)]
      exact box_le hh _)

/-- Testing a box against a Lipschitz function costs at most its width times the constant. -/
theorem integral_box_test_error {f : ℝ → ℝ} (hf : Integrable f)
    {K : NNReal} (hLip : LipschitzWith K f) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    |(∫ t, box h (t - a) * f t) - f a| ≤ (K : ℝ) * h := by
  have he : (∫ t, box h (t - a) * (f t - f a)) =
      (∫ t, box h (t - a) * f t) - f a := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun t : ℝ => box h (t - a) * f t)
      (g := fun t : ℝ => box h (t - a) * f a)
      (integrable_box_test hf hh a)
      ((integrable_box_translate h a).mul_const (f a)), integral_mul_const,
      integral_box_translate hh, one_mul]
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖∫ t, box h (t - a) * (f t - f a)‖ ≤
        ∫ t, box h (t - a) * ((K : ℝ) * h) := by
      apply norm_integral_le_of_norm_le ((integrable_box_translate h a).mul_const _)
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (box_nonneg hh _)]
      by_cases ht : t - a ∈ Ico 0 h
      · apply mul_le_mul_of_nonneg_left _ (box_nonneg hh _)
        calc
          |f t - f a| ≤ (K : ℝ) * |t - a| := by
            simpa only [Real.dist_eq] using hLip.dist_le_mul t a
          _ ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg ht.1]; exact ht.2.le) K.coe_nonneg
      · simp [box, ht]
    _ = (K : ℝ) * h := by rw [integral_mul_const, integral_box_translate hh, one_mul]

section FiniteTest

variable {I : Type*} [Fintype I]

theorem integrable_smoothed_test (z : I → ℝ) {f : ℝ → ℝ} (hf : Integrable f)
    {h : ℝ} (hh : 0 < h) : Integrable (fun t => smoothed z h t * f t) := by
  simp only [smoothed, mul_assoc, Finset.sum_mul]
  exact (integrable_finsetSum Finset.univ (fun i _ => integrable_box_test hf hh (z i))).const_mul _

theorem integral_smoothed_test (z : I → ℝ) {f : ℝ → ℝ} (hf : Integrable f)
    {h : ℝ} (hh : 0 < h) :
    (∫ t, smoothed z h t * f t) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ∫ t, box h (t - z i) * f t := by
  simp only [smoothed, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ => integrable_box_test hf hh (z i))]

/-- The cross-term estimate for the actual finite empirical average. -/
theorem integral_smoothed_test_error [Nonempty I] (z : I → ℝ)
    {f : ℝ → ℝ} (hf : Integrable f) {K : NNReal} (hLip : LipschitzWith K f)
    {h : ℝ} (hh : 0 < h) :
    |(∫ t, smoothed z h t * f t) - (Fintype.card I : ℝ)⁻¹ * ∑ i, f (z i)| ≤
      (K : ℝ) * h := by
  classical
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty I)).ne'
  rw [integral_smoothed_test z hf hh, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity)]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ *
        ∑ i, |(∫ t, box h (t - z i) * f t) - f (z i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, (K : ℝ) * h :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => integral_box_test_error hf hLip hh (z i)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end FiniteTest

end DistanceCounts.EmpiricalEnergy
end

/-! Continuous cubature of the actual half-open square grid.  All distances in this file
are product-metric distances, not Euclidean distances on the plane. -/

noncomputable section

open Set MeasureTheory Filter Finset
open scoped Topology

namespace DistanceCounts.GridQuadrature

abbrev Point := ℝ × ℝ

/-- The actual grid, including the lower and excluding the upper endpoints. -/
def sample (L : ℕ) (p : GridPairs.Grid L) : Point :=
  ((p.1 : ℝ) / L, (p.2 : ℝ) / L)

def gridAverage (L : ℕ) (F : Point → ℝ) : ℝ :=
  (∑ p : GridPairs.Grid L, F (sample L p)) / (L : ℝ) ^ 2

/-- Ordered differences are `q - p`; the diagonal pairs are retained. -/
def gridPairAverage (L : ℕ) (F : Point → ℝ) : ℝ :=
  (∑ p : GridPairs.Grid L × GridPairs.Grid L,
    F (sample L p.2 - sample L p.1)) / (L : ℝ) ^ 4

def unitSquare : Set Point := Set.Icc 0 1 ×ˢ Set.Icc 0 1

def cellCoordinate (L : ℕ) (i : Fin L) (x : ℝ) : ℝ := ((i : ℝ) + x) / L

def cell (L : ℕ) (p : GridPairs.Grid L) (x : Point) : Point :=
  (cellCoordinate L p.1 x.1, cellCoordinate L p.2 x.2)

def pairCell (L : ℕ) (p : GridPairs.Grid L × GridPairs.Grid L)
    (x : Point × Point) : Point × Point := (cell L p.1 x.1, cell L p.2 x.2)

lemma isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

lemma uniform_one_eq_restrict : ProjectionDensity.uniformIntervalMeasure 1 =
    volume.restrict (Icc (0 : ℝ) 1) := by
  simp [ProjectionDensity.uniformIntervalMeasure, restrict_Ico_eq_restrict_Icc]

lemma parameter_one_eq_restrict : ParameterKernel.parameterMeasure 1 =
    volume.restrict unitSquare := by
  rw [ParameterKernel.parameterMeasure, uniform_one_eq_restrict, Measure.prod_restrict]
  rfl

lemma parameter_pair_eq_restrict :
    (ParameterKernel.parameterMeasure 1).prod (ParameterKernel.parameterMeasure 1) =
      volume.restrict (unitSquare ×ˢ unitSquare) := by
  rw [parameter_one_eq_restrict, Measure.prod_restrict]
  rfl

lemma integrable_square {F : Point → ℝ} (hF : Continuous F) :
    Integrable F (ParameterKernel.parameterMeasure 1) := by
  rw [parameter_one_eq_restrict]
  exact hF.continuousOn.integrableOn_compact isCompact_unitSquare

lemma integrable_square_pair {G : Point × Point → ℝ} (hG : Continuous G) :
    Integrable G ((ParameterKernel.parameterMeasure 1).prod
      (ParameterKernel.parameterMeasure 1)) := by
  rw [parameter_pair_eq_restrict]
  exact hG.continuousOn.integrableOn_compact
    (isCompact_unitSquare.prod isCompact_unitSquare)

lemma integrable_difference {F : Point → ℝ} (hF : Continuous F) :
    Integrable (fun x : Point × Point => F (x.2 - x.1))
      ((ParameterKernel.parameterMeasure 1).prod (ParameterKernel.parameterMeasure 1)) :=
  integrable_square_pair (hF.comp (continuous_snd.sub continuous_fst))

/-- A change of variables in each of the `L` adjacent intervals.  This is an exact
partition identity, not a quadrature hypothesis. -/
lemma coordinate_cells (L : ℕ) (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in Icc (0 : ℝ) 1, f x) =
      (∑ i : Fin L, ∫ x in Icc (0 : ℝ) 1, f (cellCoordinate L i x)) / L := by
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hi (i : Fin L) :
      (∫ x in Icc (0 : ℝ) 1, f (cellCoordinate L i x)) =
        L * ∫ x in (i : ℝ) / L..((i : ℝ) + 1) / L, f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num :
      (0 : ℝ) ≤ 1)]
    have he : (fun x => f (cellCoordinate L i x)) =
        (fun x => f (x / L + (i : ℝ) / L)) := by
      funext x
      congr 1
      simp [cellCoordinate, add_div, add_comm]
    rw [he, intervalIntegral.integral_comp_div_add f hLr]
    simp only [zero_div, zero_add, smul_eq_mul]
    rw [show (1 : ℝ) / L + (i : ℝ) / L = ((i : ℝ) + 1) / L by ring]
  have hs : (∑ i : Fin L,
      ∫ x in (i : ℝ) / L..((i : ℝ) + 1) / L, f x) =
        ∫ x in (0 : ℝ)..1, f x := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ∫ x in (i : ℝ) / L..((i : ℝ) + 1) / L, f x)]
    have ht := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) / L) (n := L)
      (fun k hk => hf.intervalIntegrable (μ := volume) _ _)
    simpa only [Nat.cast_zero, zero_div, Nat.cast_add, Nat.cast_one, div_self hLr] using ht
  simp_rw [hi]
  rw [← Finset.mul_sum, hs, mul_div_cancel_left₀ _ hLr,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

section Tensor

variable {A B I J : Type*}
  [MetricSpace A] [MeasureSpace A] [BorelSpace A] [SecondCountableTopology A]
  [LocallyCompactSpace A] [IsLocallyFiniteMeasure (volume : Measure A)]
  [SigmaFinite (volume : Measure A)]
  [MetricSpace B] [MeasureSpace B] [BorelSpace B] [SecondCountableTopology B]
  [LocallyCompactSpace B] [IsLocallyFiniteMeasure (volume : Measure B)]
  [SigmaFinite (volume : Measure B)] [Fintype I] [Fintype J]

/-- Exact cell decompositions tensorize.  Only compactly supported restrictions of
Lebesgue measure are used by its applications below. -/
private lemma tensor_cells {s : Set A} {t : Set B} (hs : IsCompact s) (ht : IsCompact t)
    {a b : ℝ} {c : I → A → A} {d : J → B → B}
    (hc : ∀ i, Continuous (c i)) (hd : ∀ j, Continuous (d j))
    (hca : ∀ f : A → ℝ, Continuous f →
      (∫ x in s, f x) = (∑ i, ∫ x in s, f (c i x)) / a)
    (hdb : ∀ f : B → ℝ, Continuous f →
      (∫ y in t, f y) = (∑ j, ∫ y in t, f (d j y)) / b)
    {F : A × B → ℝ} (hF : Continuous F) :
    (∫ z in s ×ˢ t, F z ∂(volume : Measure A).prod (volume : Measure B)) =
      (∑ p : I × J, ∫ z in s ×ˢ t, F (c p.1 z.1, d p.2 z.2)
        ∂(volume : Measure A).prod (volume : Measure B)) / (a * b) := by
  classical
  have hparam : Continuous (fun x => ∫ y in t, F (x, y)) :=
    continuous_parametric_integral_of_continuous
      (f := fun (x : A) (y : B) => F (x, y)) (μ := volume) hF ht
  have hparam' (i : I) (j : J) :
      Continuous (fun x => ∫ y in t, F (c i x, d j y)) :=
    continuous_parametric_integral_of_continuous
      (f := fun (x : A) (y : B) => F (c i x, d j y)) (μ := volume)
      (hF.comp (((hc i).comp continuous_fst).prodMk ((hd j).comp continuous_snd))) ht
  rw [setIntegral_prod _ (hF.continuousOn.integrableOn_compact (hs.prod ht)), hca _ hparam]
  have hinner (i : I) :
      (∫ x in s, ∫ y in t, F (c i x, y)) =
        (∑ j, ∫ z in s ×ˢ t, F (c i z.1, d j z.2)
          ∂(volume : Measure A).prod (volume : Measure B)) / b := by
    have he (x : A) := hdb (fun y => F (c i x, y))
      (hF.comp (continuous_const.prodMk continuous_id))
    simp_rw [he]
    rw [integral_div, integral_finsetSum _ (fun j hj =>
      (hparam' i j).continuousOn.integrableOn_compact hs)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    symm
    apply setIntegral_prod
    exact (hF.comp (((hc i).comp continuous_fst).prodMk
      ((hd j).comp continuous_snd))).continuousOn.integrableOn_compact (hs.prod ht)
  simp_rw [hinner]
  rw [← Finset.sum_div, div_div, mul_comm b a, Fintype.sum_prod_type]

end Tensor

lemma square_cells (L : ℕ) (hL : 0 < L) {F : Point → ℝ} (hF : Continuous F) :
    (∫ x, F x ∂ParameterKernel.parameterMeasure 1) =
      (∑ p : GridPairs.Grid L, ∫ x, F (cell L p x)
        ∂ParameterKernel.parameterMeasure 1) / (L : ℝ) ^ 2 := by
  simp_rw [parameter_one_eq_restrict]
  have hμ : (volume : Measure Point) = (volume : Measure ℝ).prod volume := rfl
  simpa only [← hμ, unitSquare, cell, pow_two] using
    tensor_cells isCompact_Icc isCompact_Icc
      (c := cellCoordinate L) (d := cellCoordinate L)
      (fun i => by unfold cellCoordinate; fun_prop)
      (fun i => by unfold cellCoordinate; fun_prop)
      (fun f hf => coordinate_cells L hL hf)
      (fun f hf => coordinate_cells L hL hf) hF

lemma square_pair_cells (L : ℕ) (hL : 0 < L) {G : Point × Point → ℝ}
    (hG : Continuous G) :
    (∫ x, G x ∂(ParameterKernel.parameterMeasure 1).prod
      (ParameterKernel.parameterMeasure 1)) =
      (∑ p : GridPairs.Grid L × GridPairs.Grid L,
        ∫ x, G (pairCell L p x) ∂(ParameterKernel.parameterMeasure 1).prod
          (ParameterKernel.parameterMeasure 1)) / (L : ℝ) ^ 4 := by
  have hd (f : Point → ℝ) (hf : Continuous f) := square_cells L hL hf
  simp_rw [parameter_one_eq_restrict] at hd
  rw [parameter_pair_eq_restrict]
  have hp : (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = (L : ℝ) ^ 4 := by ring
  have hμ : (volume : Measure (Point × Point)) = (volume : Measure Point).prod volume := rfl
  simpa only [← hμ, pairCell, hp] using
    tensor_cells isCompact_unitSquare isCompact_unitSquare
      (c := cell L) (d := cell L)
      (fun p => by unfold cell cellCoordinate; fun_prop)
      (fun p => by unfold cell cellCoordinate; fun_prop) hd hd hG

lemma cellCoordinate_mem {L : ℕ} (hL : 0 < L) (i : Fin L) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : cellCoordinate L i x ∈ Icc (0 : ℝ) 1 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hi : (i : ℝ) + 1 ≤ L := by
    exact_mod_cast (Nat.succ_le_iff.mpr i.isLt)
  constructor
  · exact div_nonneg (add_nonneg (by positivity) hx.1) hLr.le
  · apply (div_le_one hLr).mpr
    linarith [hx.2]

lemma sample_mem {L : ℕ} (hL : 0 < L) (p : GridPairs.Grid L) : sample L p ∈ unitSquare := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  simpa [sample, unitSquare, cellCoordinate, and_assoc, and_left_comm, and_comm] using
    And.intro (cellCoordinate_mem hL p.1 h0) (cellCoordinate_mem hL p.2 h0)

lemma cell_mem {L : ℕ} (hL : 0 < L) (p : GridPairs.Grid L) {x : Point}
    (hx : x ∈ unitSquare) : cell L p x ∈ unitSquare :=
  ⟨cellCoordinate_mem hL p.1 hx.1, cellCoordinate_mem hL p.2 hx.2⟩

lemma cellCoordinate_dist {L : ℕ} (hL : 0 < L) (i : Fin L) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    dist ((i : ℝ) / L) (cellCoordinate L i x) ≤ (L : ℝ)⁻¹ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Real.dist_eq, cellCoordinate, ← sub_div, show (i : ℝ) - (i + x) = -x by ring,
    abs_div, abs_neg, abs_of_nonneg hx.1, abs_of_pos hLr, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hx.2 hLr.le

/-- The product metric is the maximum of the two coordinate distances. -/
lemma sample_cell_dist {L : ℕ} (hL : 0 < L) (p : GridPairs.Grid L) {x : Point}
    (hx : x ∈ unitSquare) : dist (sample L p) (cell L p x) ≤ (L : ℝ)⁻¹ := by
  rw [Prod.dist_eq]
  exact max_le (cellCoordinate_dist hL p.1 hx.1) (cellCoordinate_dist hL p.2 hx.2)

lemma pair_sample_cell_dist {L : ℕ} (hL : 0 < L)
    (p : GridPairs.Grid L × GridPairs.Grid L) {x : Point × Point}
    (hx : x ∈ unitSquare ×ˢ unitSquare) :
    dist (sample L p.1, sample L p.2) (pairCell L p x) ≤ (L : ℝ)⁻¹ := by
  rw [Prod.dist_eq]
  exact max_le (sample_cell_dist hL p.1 hx.1) (sample_cell_dist hL p.2 hx.2)

section Error

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

/-- The elementary coupling estimate for a finite exact cell decomposition. -/
private lemma cell_error {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {z : I → X} {c : I → X → X} {D E : ℝ}
    (hD : 0 < D) (hcard : (Fintype.card I : ℝ) = D)
    (hc : ∀ i, Integrable (fun x => f (c i x)) μ)
    (hdecomp : (∫ x, f x ∂μ) = (∑ i, ∫ x, f (c i x) ∂μ) / D)
    (herror : ∀ i, ∀ᵐ x ∂μ, |f (z i) - f (c i x)| ≤ E) :
    |(∑ i, f (z i)) / D - ∫ x, f x ∂μ| ≤ E := by
  classical
  have he (i : I) : |f (z i) - ∫ x, f (c i x) ∂μ| ≤ E := by
    have hi := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => f (z i) - f (c i x))
      (by simpa only [Real.norm_eq_abs] using herror i)
    simpa only [integral_sub (integrable_const _) (hc i), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      Real.norm_eq_abs, mul_one] using hi
  rw [hdecomp, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  calc
    |∑ i, (f (z i) - ∫ x, f (c i x) ∂μ)| ≤
        ∑ i, |f (z i) - ∫ x, f (c i x) ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, E := Finset.sum_le_sum (fun i hi => he i)
    _ = E * D := by simp [hcard, mul_comm]

end Error

lemma square_ae_mem : ∀ᵐ x ∂ParameterKernel.parameterMeasure 1, x ∈ unitSquare := by
  rw [parameter_one_eq_restrict]
  exact ae_restrict_mem isCompact_unitSquare.measurableSet

lemma square_pair_ae_mem : ∀ᵐ x ∂(ParameterKernel.parameterMeasure 1).prod
    (ParameterKernel.parameterMeasure 1), x ∈ unitSquare ×ˢ unitSquare := by
  rw [parameter_pair_eq_restrict]
  exact ae_restrict_mem (isCompact_unitSquare.prod isCompact_unitSquare).measurableSet

/-- A modulus-of-continuity error bound; useful also for uniformly controlled families. -/
lemma gridAverage_error (L : ℕ) (hL : 0 < L) {F : Point → ℝ} (hF : Continuous F)
    {E : ℝ} (hE : ∀ u ∈ unitSquare, ∀ v ∈ unitSquare,
      dist u v ≤ (L : ℝ)⁻¹ → |F u - F v| ≤ E) :
    |gridAverage L F - ∫ x, F x ∂ParameterKernel.parameterMeasure 1| ≤ E := by
  letI := ParameterKernel.parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  apply cell_error (μ := ParameterKernel.parameterMeasure 1)
    (c := cell L) (z := sample L) (by positivity)
    (by simp [GridPairs.Grid, Fintype.card_prod, pow_two])
    (fun p => integrable_square (hF.comp (by unfold cell cellCoordinate; fun_prop)))
    (square_cells L hL hF)
  intro p
  filter_upwards [square_ae_mem] with x hx
  exact hE _ (sample_mem hL p) _ (cell_mem hL p hx) (sample_cell_dist hL p hx)

lemma gridProduct_error (L : ℕ) (hL : 0 < L) {G : Point × Point → ℝ}
    (hG : Continuous G) {E : ℝ}
    (hE : ∀ u ∈ unitSquare ×ˢ unitSquare, ∀ v ∈ unitSquare ×ˢ unitSquare,
      dist u v ≤ (L : ℝ)⁻¹ → |G u - G v| ≤ E) :
    |(∑ p : GridPairs.Grid L × GridPairs.Grid L,
        G (sample L p.1, sample L p.2)) / (L : ℝ) ^ 4 -
      ∫ x, G x ∂(ParameterKernel.parameterMeasure 1).prod
        (ParameterKernel.parameterMeasure 1)| ≤ E := by
  letI := ParameterKernel.parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  apply cell_error (μ := (ParameterKernel.parameterMeasure 1).prod
    (ParameterKernel.parameterMeasure 1))
    (c := pairCell L) (z := fun p => (sample L p.1, sample L p.2))
    (by positivity) (by simp [GridPairs.Grid, Fintype.card_prod]; ring)
    (fun p => integrable_square_pair (hG.comp (by unfold pairCell cell cellCoordinate; fun_prop)))
    (square_pair_cells L hL hG)
  intro p
  filter_upwards [square_pair_ae_mem] with x hx
  exact hE _ ⟨sample_mem hL p.1, sample_mem hL p.2⟩
    _ ⟨cell_mem hL p.1 hx.1, cell_mem hL p.2 hx.2⟩ (pair_sample_cell_dist hL p hx)


/-- The four-coordinate cubature theorem keeps every ordered pair. -/
theorem tendsto_gridProduct {G : Point × Point → ℝ} (hG : Continuous G) :
    Tendsto (fun L : ℕ => (∑ p : GridPairs.Grid L × GridPairs.Grid L,
      G (sample L p.1, sample L p.2)) / (L : ℝ) ^ 4) atTop
      (𝓝 (∫ x, G x ∂(ParameterKernel.parameterMeasure 1).prod
        (ParameterKernel.parameterMeasure 1))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_unitSquare.prod isCompact_unitSquare).uniformContinuousOn_of_continuous
      hG.continuousOn) (ε / 2) (half_pos hε)
  have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds hδ))
  refine ⟨max N 1, fun L hL => ?_⟩
  have hpos : 0 < L := by omega
  have he := gridProduct_error L hpos hG (E := ε / 2)
    (fun u hu v hv huv => by
      simpa only [Real.dist_eq] using hmod u hu v hv (huv.trans (hN L (by omega)).le))
  exact lt_of_le_of_lt (by simpa only [Real.dist_eq] using he) (half_lt_self hε)

/-- In particular the ordered grid differences converge to the double-square law,
with orientation `v - u` and with no diagonal removed. -/
theorem tendsto_gridPairAverage {F : Point → ℝ} (hF : Continuous F) :
    Tendsto (fun L : ℕ => gridPairAverage L F) atTop
      (𝓝 (∫ u, ∫ v, F (v - u) ∂ParameterKernel.parameterMeasure 1
        ∂ParameterKernel.parameterMeasure 1)) := by
  letI := ParameterKernel.parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have h := tendsto_gridProduct (hF.comp (continuous_snd.sub continuous_fst))
  simp only [Function.comp_def, Pi.sub_apply] at h
  rw [integral_prod _ (integrable_difference hF)] at h
  exact h

/-- Lipschitz constants refer to the product metric. -/
theorem gridAverage_lipschitz_error (L : ℕ) (hL : 0 < L) {F : Point → ℝ}
    {K : NNReal} (hF : LipschitzWith K F) :
    |gridAverage L F - ∫ x, F x ∂ParameterKernel.parameterMeasure 1| ≤ (K : ℝ) / L := by
  apply gridAverage_error L hL hF.continuous
  intro u hu v hv huv
  calc
    |F u - F v| ≤ (K : ℝ) * dist u v := by
      simpa only [Real.dist_eq] using hF.dist_le_mul u v
    _ ≤ (K : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left huv K.coe_nonneg
    _ = (K : ℝ) / L := (div_eq_mul_inv _ _).symm


end DistanceCounts.GridQuadrature
end

/-! Integrable near-axis domination in displacement coordinates.  The product norm
below is only an analytic device; pinned distances retain their Euclidean metric. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DistanceCounts.ProjectionSingularity

/-- The displacement square, equipped with actual planar Lebesgue measure. -/
def differenceSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- Lean's inverse is zero at the origin; changing this single value does not
change any Lebesgue integral. -/
def invRadius (z : ℝ × ℝ) : ℝ := 1 / max |z.1| |z.2|

theorem invRadius_eq_inv_norm (z : ℝ × ℝ) : invRadius z = ‖z‖⁻¹ := by
  simp [invRadius, Prod.norm_def, Real.norm_eq_abs, one_div]

theorem invRadius_nonneg (z : ℝ × ℝ) : 0 ≤ invRadius z := by
  rw [invRadius_eq_inv_norm]
  exact inv_nonneg.mpr (norm_nonneg z)

theorem measurable_invRadius : Measurable invRadius := by
  have h : invRadius = fun z : ℝ × ℝ => ‖z‖⁻¹ := funext invRadius_eq_inv_norm
  rw [h]
  exact measurable_norm.inv

/-- The singularity is genuinely locally integrable in dimension two, by the
Haar-measure power theorem with exponent one and constant one. -/
theorem locallyIntegrable_invRadius : LocallyIntegrable invRadius := by
  apply locallyIntegrable_of_norm_le_rpow (C := (1 : ℝ)) (α := (1 : ℝ))
    (by simp : 1 ≤ Module.finrank ℝ (ℝ × ℝ))
    (by norm_num : (1 : ℝ) < Module.finrank ℝ (ℝ × ℝ))
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (invRadius_nonneg z),
        invRadius_eq_inv_norm, Real.rpow_neg_one, one_mul]
  · exact measurable_invRadius.aestronglyMeasurable

theorem isCompact_differenceSquare : IsCompact differenceSquare :=
  isCompact_Icc.prod isCompact_Icc

theorem measurableSet_differenceSquare : MeasurableSet differenceSquare :=
  isCompact_differenceSquare.measurableSet

theorem integrableOn_invRadius : IntegrableOn invRadius differenceSquare :=
  locallyIntegrable_invRadius.integrableOn_isCompact isCompact_differenceSquare

/-- The exceptional axes are the actual coordinate axes, not abstract null sets. -/
def axes : Set (ℝ × ℝ) := {z | z.1 = 0 ∨ z.2 = 0}

theorem volume_fst_axis : volume {z : ℝ × ℝ | z.1 = 0} = 0 := by
  have hs : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by
    ext z
    simp
  rw [hs, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_snd_axis : volume {z : ℝ × ℝ | z.2 = 0} = 0 := by
  have hs : {z : ℝ × ℝ | z.2 = 0} = univ ×ˢ ({0} : Set ℝ) := by
    ext z
    simp
  rw [hs, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_axes : volume axes = 0 := by
  change volume ({z : ℝ × ℝ | z.1 = 0} ∪ {z : ℝ × ℝ | z.2 = 0}) = 0
  exact measure_union_null volume_fst_axis volume_snd_axis


/-- The union of the two closed coordinate strips of half-width `r`. -/
def nearAxes (r : ℝ) : Set (ℝ × ℝ) := {z | |z.1| ≤ r ∨ |z.2| ≤ r}


/-- One-dimensional continuous transition from zero at `r` to one at `2*r`. -/
def coordinateCutoff (r u : ℝ) : ℝ := min 1 (max 0 ((|u| - r) / r))

/-- The explicit continuous cutoff away from both coordinate axes. -/
def cutoff (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  coordinateCutoff r z.1 * coordinateCutoff r z.2

theorem continuous_coordinateCutoff (r : ℝ) : Continuous (coordinateCutoff r) := by
  unfold coordinateCutoff
  fun_prop

theorem continuous_cutoff (r : ℝ) : Continuous (cutoff r) :=
  ((continuous_coordinateCutoff r).comp continuous_fst).mul
    ((continuous_coordinateCutoff r).comp continuous_snd)

theorem coordinateCutoff_nonneg (r u : ℝ) : 0 ≤ coordinateCutoff r u :=
  le_min (by norm_num) (le_max_left _ _)

theorem coordinateCutoff_le_one (r u : ℝ) : coordinateCutoff r u ≤ 1 :=
  min_le_left _ _

theorem cutoff_nonneg (r : ℝ) (z : ℝ × ℝ) : 0 ≤ cutoff r z :=
  mul_nonneg (coordinateCutoff_nonneg r z.1) (coordinateCutoff_nonneg r z.2)

theorem cutoff_le_one (r : ℝ) (z : ℝ × ℝ) : cutoff r z ≤ 1 :=
  mul_le_one₀ (coordinateCutoff_le_one r z.1) (coordinateCutoff_nonneg r z.2)
    (coordinateCutoff_le_one r z.2)

theorem coordinateCutoff_eq_zero {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r) :
    coordinateCutoff r u = 0 := by
  have h : (|u| - r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hr.le
  simp [coordinateCutoff, max_eq_left h]

theorem coordinateCutoff_eq_one {r u : ℝ} (hr : 0 < r) (hu : 2 * r ≤ |u|) :
    coordinateCutoff r u = 1 := by
  have h : 1 ≤ (|u| - r) / r := (le_div_iff₀ hr).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

theorem cutoff_eq_zero {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∈ nearAxes r) :
    cutoff r z = 0 := by
  rcases hz with hu | hv
  · simp [cutoff, coordinateCutoff_eq_zero hr hu]
  · simp [cutoff, coordinateCutoff_eq_zero hr hv]

theorem cutoff_eq_one {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ}
    (hu : 2 * r ≤ |z.1|) (hv : 2 * r ≤ |z.2|) : cutoff r z = 1 := by
  simp [cutoff, coordinateCutoff_eq_one hr hu, coordinateCutoff_eq_one hr hv]

/-- Every nonzero value of the cutoff error lies in the strips of width `2*r`. -/
theorem support_one_sub_cutoff_subset {r : ℝ} (hr : 0 < r) :
    Function.support (fun z : ℝ × ℝ => 1 - cutoff r z) ⊆ nearAxes (2 * r) := by
  intro z hz
  change 1 - cutoff r z ≠ 0 at hz
  by_contra hn
  have hu : 2 * r ≤ |z.1| := le_of_lt (lt_of_not_ge (fun h => hn (Or.inl h)))
  have hv : 2 * r ≤ |z.2| := le_of_lt (lt_of_not_ge (fun h => hn (Or.inr h)))
  exact hz (by rw [cutoff_eq_one hr hu hv, sub_self])

end DistanceCounts.ProjectionSingularity
end

noncomputable section

open Set MeasureTheory Filter Finset
open scoped Topology

namespace DistanceCounts.EmpiricalPairKernel

open ParameterKernel GridQuadrature ProjectionSingularity

/-- The perturbation is a fixed grid function, not a function of the parameters. -/
def center (L : ℕ) (δ : ℝ) (η : GridPairs.Grid L → ℝ)
    (a : ℝ × ℝ) (p : GridPairs.Grid L) : ℝ :=
  projection δ (sample L p).1 (sample L p).2 a + η p

def pairValue (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ)
    (p : GridPairs.Grid L × GridPairs.Grid L) : ℝ :=
  averagedKernel δ (sample L p.2 - sample L p.1).1
    (sample L p.2 - sample L p.1).2 h (η p.1 - η p.2)

/-- The actual parameter average of the normalized ordered pair energy. -/
def energy (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) : ℝ :=
  ∫ a, (∑ p : GridPairs.Grid L × GridPairs.Grid L,
    kernel h (center L δ η a p.2 - center L δ η a p.1)) / (L : ℝ)^4
    ∂parameterMeasure δ

/-- Cutoff is applied to the unperturbed spatial displacement, before averaging. -/
def cutoffEnergy (L : ℕ) (δ h r : ℝ) (η : GridPairs.Grid L → ℝ) : ℝ :=
  ∫ a, (∑ p : GridPairs.Grid L × GridPairs.Grid L,
    cutoff r (sample L p.2 - sample L p.1) *
      kernel h (center L δ η a p.2 - center L δ η a p.1)) / (L : ℝ)^4
    ∂parameterMeasure δ

def cutoffLimit (δ r : ℝ) (d : ℝ × ℝ) : ℝ :=
  cutoff r d * pairDensity δ d.1 d.2 0

lemma center_sub (L : ℕ) (δ : ℝ) (η : GridPairs.Grid L → ℝ)
    (a : ℝ × ℝ) (p : GridPairs.Grid L × GridPairs.Grid L) :
    center L δ η a p.2 - center L δ η a p.1 =
      projection δ (sample L p.2 - sample L p.1).1
        (sample L p.2 - sample L p.1).2 a - (η p.1 - η p.2) := by
  simp only [center, projection, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Every ordered pair, including every diagonal pair, is retained. -/
theorem energy_formula (L : ℕ) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) :
    energy L δ h η = (∑ p, pairValue L δ h η p) / (L : ℝ)^4 := by
  unfold energy
  simp_rw [center_sub]
  rw [integral_div, integral_finsetSum _ (fun p hp =>
    integrable_parameter_kernel hδ hh _ _ _)]
  rfl

theorem cutoffEnergy_formula (L : ℕ) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (r : ℝ) (η : GridPairs.Grid L → ℝ) :
    cutoffEnergy L δ h r η = (∑ p : GridPairs.Grid L × GridPairs.Grid L,
      cutoff r (sample L p.2 - sample L p.1) * pairValue L δ h η p) /
        (L : ℝ)^4 := by
  unfold cutoffEnergy
  simp_rw [center_sub]
  rw [integral_div, integral_finsetSum _ (fun p hp =>
    (integrable_parameter_kernel hδ hh _ _ _).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

/-- This pair energy is precisely the parameter-averaged empirical Lebesgue L² energy. -/
theorem energy_eq_integral_smoothed_sq (L : ℕ) {δ h : ℝ} (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) :
    energy L δ h η = ∫ a : ℝ × ℝ,
      (∫ t : ℝ, EmpiricalEnergy.smoothed (center L δ η a) h t ^ 2 ∂volume)
        ∂parameterMeasure δ := by
  unfold energy
  apply integral_congr_ae
  filter_upwards with a
  rw [EmpiricalEnergy.integral_smoothed_sq _ hh, Fintype.sum_prod_type]
  have hs : (∑ p : GridPairs.Grid L, ∑ q : GridPairs.Grid L,
      kernel h (center L δ η a q - center L δ η a p)) =
      ∑ p : GridPairs.Grid L, ∑ q : GridPairs.Grid L,
        kernel h (center L δ η a p - center L δ η a q) := Finset.sum_comm
  rw [hs]
  simp only [GridPairs.Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    div_eq_mul_inv, mul_pow, mul_inv, inv_pow]
  ring

theorem continuous_cutoffLimit {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    Continuous (cutoffLimit δ r) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  by_cases hu : d.1 = 0
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    have he : ∀ᶠ z : ℝ × ℝ in 𝓝 d, |z.1| < r :=
      (continuous_fst.abs.continuousAt).eventually (gt_mem_nhds (by simpa [hu] using hr))
    filter_upwards [he] with z hz
    simp [cutoffLimit, cutoff_eq_zero hr (Or.inl hz.le)]
  · by_cases hv : d.2 = 0
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have he : ∀ᶠ z : ℝ × ℝ in 𝓝 d, |z.2| < r :=
        (continuous_snd.abs.continuousAt).eventually (gt_mem_nhds (by simpa [hv] using hr))
      filter_upwards [he] with z hz
      simp [cutoffLimit, cutoff_eq_zero hr (Or.inr hz.le)]
    · have hp := (continuousAt_pairDensity (x := 0) hδ hu hv).comp
        (f := fun z : ℝ × ℝ => (δ, z.1, z.2, (0 : ℝ)))
        (show ContinuousAt (fun z : ℝ × ℝ => (δ, z.1, z.2, (0 : ℝ))) d by fun_prop)
      exact (continuous_cutoff r).continuousAt.mul hp

lemma pairValue_nonneg (L : ℕ) (δ : ℝ) {h : ℝ} (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) (p : GridPairs.Grid L × GridPairs.Grid L) :
    0 ≤ pairValue L δ h η p := averagedKernel_nonneg hh _ _ _ _

lemma perturbation_sub_le {L : ℕ} {η : GridPairs.Grid L → ℝ} {τ : ℝ}
    (hη : ∀ p, |η p| ≤ τ) (p : GridPairs.Grid L × GridPairs.Grid L) :
    |η p.1 - η p.2| ≤ 2 * τ := by
  have ha := abs_sub_le (η p.1) 0 (η p.2)
  simp only [sub_zero, zero_sub, abs_neg] at ha
  linarith [hη p.1, hη p.2]

/-- Quantitative off-axis estimate with no perturbation hypotheses hidden in a bound. -/
theorem cutoff_pair_error {L : ℕ} {δ h r τ : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hr : 0 < r) (hτ : 0 ≤ τ) {η : GridPairs.Grid L → ℝ}
    (hη : ∀ p, |η p| ≤ τ) (p : GridPairs.Grid L × GridPairs.Grid L) :
    |cutoff r (sample L p.2 - sample L p.1) * pairValue L δ h η p -
      cutoffLimit δ r (sample L p.2 - sample L p.1)| ≤
      (h + 2 * τ) / (δ * r^2) := by
  let d := sample L p.2 - sample L p.1
  change |cutoff r d * pairValue L δ h η p - cutoff r d * pairDensity δ d.1 d.2 0| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (cutoff_nonneg r d)]
  by_cases hz : d ∈ nearAxes r
  · rw [cutoff_eq_zero hr hz, zero_mul]
    positivity
  · have hu : r ≤ |d.1| := le_of_lt (lt_of_not_ge (fun hu => hz (Or.inl hu)))
    have hv : r ≤ |d.2| := le_of_lt (lt_of_not_ge (fun hv => hz (Or.inr hv)))
    have he : |pairValue L δ h η p - pairDensity δ d.1 d.2 0| ≤
        (h + 2 * τ) / (δ * r^2) := by
      calc
        _ ≤ (h + |η p.1 - η p.2|) / (δ * r * r) := by
          simpa only [pairValue, d, zero_add] using
            averagedKernel_uniform_error hδ hr hu hv hh 0 (η p.1 - η p.2)
        _ ≤ (h + 2 * τ) / (δ * r^2) := by
          rw [pow_two, ← mul_assoc]
          exact div_le_div_of_nonneg_right
            (show h + |η p.1 - η p.2| ≤ h + 2 * τ by
              linarith [perturbation_sub_le hη p]) (by positivity)
    exact (mul_le_mul_of_nonneg_left he (cutoff_nonneg r d)).trans
      (mul_le_of_le_one_left (by positivity) (cutoff_le_one r d))

theorem cutoffEnergy_error {L : ℕ} (hL : 0 < L) {δ h r τ : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hr : 0 < r)
    {η : GridPairs.Grid L → ℝ} (hη : ∀ p, |η p| ≤ τ) :
    |cutoffEnergy L δ h r η - gridPairAverage L (cutoffLimit δ r)| ≤
      (h + 2 * τ) / (δ * r^2) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hη (⟨0, hL⟩, ⟨0, hL⟩))
  rw [cutoffEnergy_formula L hδ hh, gridPairAverage, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos (pow_pos hLr 4)]
  apply (div_le_iff₀ (pow_pos hLr 4)).mpr
  calc
    _ ≤ ∑ p : GridPairs.Grid L × GridPairs.Grid L,
        |cutoff r (sample L p.2 - sample L p.1) * pairValue L δ h η p -
          cutoffLimit δ r (sample L p.2 - sample L p.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : GridPairs.Grid L × GridPairs.Grid L, (h + 2 * τ) / (δ * r^2) :=
      Finset.sum_le_sum fun p hp => cutoff_pair_error hδ hh hr hτ hη p
    _ = _ := by simp [GridPairs.Grid, Fintype.card_prod]; ring

/-- Closed strips of width `2*r`, on the actual displacement support. -/
def stripDisplacements (L : ℕ) (r : ℝ) : Finset (ℤ × ℤ) :=
  (GridPairs.displacements L).filter (fun d => d ≠ 0 ∧
    ((d.1.natAbs : ℝ) / L ≤ 2 * r ∨ (d.2.natAbs : ℝ) / L ≤ 2 * r))

def stripWeight (L : ℕ) (r : ℝ) (d : ℤ × ℤ) : ℝ :=
  if d ≠ 0 ∧ ((d.1.natAbs : ℝ) / L ≤ 2 * r ∨
    (d.2.natAbs : ℝ) / L ≤ 2 * r) then (GridPairs.rho L d)⁻¹ else 0

lemma sample_sub_abs {L : ℕ} (hL : 0 < L)
    (p : GridPairs.Grid L × GridPairs.Grid L) :
    |(sample L p.2 - sample L p.1).1| =
        ((GridPairs.displacement p).1.natAbs : ℝ) / L ∧
    |(sample L p.2 - sample L p.1).2| =
        ((GridPairs.displacement p).2.natAbs : ℝ) / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs z)
  constructor <;>
    simp [sample, ← sub_div, abs_div, abs_of_pos hLr,
      GridPairs.displacement, hc]

lemma sample_sub_radius {L : ℕ} (hL : 0 < L)
    (p : GridPairs.Grid L × GridPairs.Grid L) :
    max |(sample L p.2 - sample L p.1).1| |(sample L p.2 - sample L p.1).2| =
      GridPairs.rho L (GridPairs.displacement p) := by
  rw [(sample_sub_abs hL p).1, (sample_sub_abs hL p).2,
    max_div_div_right (by positivity)]
  simp [GridPairs.rho, GridPairs.radius, Nat.cast_max]

lemma displacement_eq_zero_iff {L : ℕ} (p : GridPairs.Grid L × GridPairs.Grid L) :
    GridPairs.displacement p = 0 ↔ p.1 = p.2 := by
  constructor
  · intro hp
    have h₁ : (p.2.1 : ℤ) - (p.1.1 : ℤ) = 0 := congrArg Prod.fst hp
    have h₂ : (p.2.2 : ℤ) - (p.1.2 : ℤ) = 0 := congrArg Prod.snd hp
    apply Prod.ext
    · apply Fin.ext
      exact (Int.natCast_inj.mp (Int.sub_eq_zero.mp h₁)).symm
    · apply Fin.ext
      exact (Int.natCast_inj.mp (Int.sub_eq_zero.mp h₂)).symm
  · intro hp
    change ((p.2.1 : ℤ) - p.1.1, (p.2.2 : ℤ) - p.1.2) = 0
    rw [hp]
    exact Prod.ext (Int.sub_self _) (Int.sub_self _)

lemma stripWeight_nonneg (L : ℕ) (r : ℝ) (d : ℤ × ℤ) : 0 ≤ stripWeight L r d := by
  unfold stripWeight GridPairs.rho
  split_ifs <;> positivity

lemma stripWeight_sum (L : ℕ) (r : ℝ) :
    (∑ p : GridPairs.Grid L × GridPairs.Grid L,
      stripWeight L r (GridPairs.displacement p)) / (L : ℝ)^4 =
      GridPairs.kernelSum L (stripDisplacements L r) := by
  rw [GridPairs.sum_by_displacement]
  unfold GridPairs.kernelSum stripDisplacements
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  unfold stripWeight
  split_ifs <;> simp [div_eq_mul_inv]

lemma pairValue_diagonal (L : ℕ) {δ h : ℝ} (hδ : 0 < δ)
    (η : GridPairs.Grid L → ℝ) (p : GridPairs.Grid L) :
    pairValue L δ h η (p,p) = h⁻¹ := by
  letI := parameterMeasure_probability hδ
  simp [pairValue, averagedKernel, projection, kernel]

/-- Pointwise diagonal/strip domination, including axial displacements and arbitrary jitter. -/
lemma pair_remainder_le {L : ℕ} (hL : 0 < L) {δ h r : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hr : 0 < r)
    (η : GridPairs.Grid L → ℝ) (p : GridPairs.Grid L × GridPairs.Grid L) :
    (1 - cutoff r (sample L p.2 - sample L p.1)) * pairValue L δ h η p ≤
      (if p.1 = p.2 then h⁻¹ else 0) +
        (1 + δ⁻¹) * stripWeight L r (GridPairs.displacement p) := by
  have hC : 0 ≤ 1 + δ⁻¹ := by positivity
  have hK := pairValue_nonneg L δ hh η p
  by_cases hp : p.1 = p.2
  · have he : p = (p.1,p.1) := Prod.ext rfl hp.symm
    rw [he, pairValue_diagonal L hδ]
    simp [stripWeight, GridPairs.displacement, cutoff_eq_zero hr
      (show (0 : ℝ × ℝ) ∈ nearAxes r from Or.inl (by simpa using hr.le))]
  · rw [if_neg hp, zero_add]
    by_cases hc : 1 - cutoff r (sample L p.2 - sample L p.1) = 0
    · rw [hc, zero_mul]
      exact mul_nonneg hC (stripWeight_nonneg _ _ _)
    · have hd : GridPairs.displacement p ≠ 0 :=
        fun hd => hp ((displacement_eq_zero_iff p).mp hd)
      have hs := support_one_sub_cutoff_subset hr hc
      have hs' : ((GridPairs.displacement p).1.natAbs : ℝ) / L ≤ 2 * r ∨
          ((GridPairs.displacement p).2.natAbs : ℝ) / L ≤ 2 * r := by
        simpa only [nearAxes, Set.mem_setOf_eq, (sample_sub_abs hL p).1,
          (sample_sub_abs hL p).2] using hs
      rw [stripWeight, if_pos ⟨hd, hs'⟩]
      have huv : (sample L p.2 - sample L p.1).1 ≠ 0 ∨
          (sample L p.2 - sample L p.1).2 ≠ 0 := by
        by_contra hn
        push_neg at hn
        have hz := sample_sub_radius hL p
        rw [hn.1, hn.2, abs_zero, max_self] at hz
        have hrad : 0 < GridPairs.rho L (GridPairs.displacement p) := by
          unfold GridPairs.rho
          exact div_pos (by exact_mod_cast (GridPairs.radius_pos_iff _).mpr hd)
            (by exact_mod_cast hL)
        linarith
      have hc1 : 1 - cutoff r (sample L p.2 - sample L p.1) ≤ 1 :=
        sub_le_self _ (cutoff_nonneg r (sample L p.2 - sample L p.1))
      calc
        _ ≤ pairValue L δ h η p :=
          mul_le_of_le_one_left hK hc1
        _ ≤ (1 + δ⁻¹) / max |(sample L p.2 - sample L p.1).1|
            |(sample L p.2 - sample L p.1).2| := averagedKernel_le hδ huv hh _
        _ = _ := by rw [sample_sub_radius hL p]; rfl

theorem energy_sub_cutoff_nonneg (L : ℕ) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (r : ℝ) (η : GridPairs.Grid L → ℝ) :
    0 ≤ energy L δ h η - cutoffEnergy L δ h r η := by
  rw [energy_formula L hδ hh, cutoffEnergy_formula L hδ hh, ← sub_div,
    ← Finset.sum_sub_distrib]
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro p hp
  have := mul_nonneg (sub_nonneg.mpr (cutoff_le_one r (sample L p.2 - sample L p.1)))
    (pairValue_nonneg L δ hh η p)
  nlinarith

/-- The genuine diagonal contributes exactly `1/(L²*h)`; all other error is in actual strips. -/
theorem energy_sub_cutoff_le {L : ℕ} (hL : 0 < L) {δ h r : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hr : 0 < r) (η : GridPairs.Grid L → ℝ) :
    energy L δ h η - cutoffEnergy L δ h r η ≤
      1 / ((L : ℝ)^2 * h) +
        (1 + δ⁻¹) * GridPairs.kernelSum L (stripDisplacements L r) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [energy_formula L hδ hh, cutoffEnergy_formula L hδ hh, ← sub_div,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ p : GridPairs.Grid L × GridPairs.Grid L,
        ((if p.1 = p.2 then h⁻¹ else 0) +
          (1 + δ⁻¹) * stripWeight L r (GridPairs.displacement p))) / (L : ℝ)^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro p hp
      simpa only [sub_mul, one_mul] using pair_remainder_le hL hδ hh hr η p
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc,
        stripWeight_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, GridPairs.Grid, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      field_simp [hLr.ne', hh.ne']
      <;> ring

/-- Explicit uniform finite remainder. Closed width `2*r` allows exactly `r ≤ 1/2`. -/
theorem energy_sub_cutoff_le_explicit {L : ℕ} (hL : 0 < L) {δ h r : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (η : GridPairs.Grid L → ℝ) :
    energy L δ h η - cutoffEnergy L δ h r η ≤
      1 / ((L : ℝ)^2 * h) + (1 + δ⁻¹) *
        (20 * ((2 * r) * (1 + |Real.log (2 * r)|) + (1 + Real.log L) / L)) := by
  apply (energy_sub_cutoff_le hL hδ hh hr η).trans
  have hs : (1 + δ⁻¹) * GridPairs.kernelSum L (stripDisplacements L r) ≤
      (1 + δ⁻¹) *
        (20 * ((2 * r) * (1 + |Real.log (2 * r)|) + (1 + Real.log L) / L)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact GridPairs.actual_strips_bound L hL (2 * r) (by positivity) (by linarith)
  linarith

end DistanceCounts.EmpiricalPairKernel
end

/-! The actual difference law of independent uniform points of the unit square. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DistanceCounts.SquareDifferenceLaw

open ParameterKernel ProjectionDensity ProjectionSingularity

/-- The probability space consists of two independent uniform square points. -/
def doubleSquareMeasure : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (parameterMeasure 1).prod (parameterMeasure 1)

/-- The actual displacement, with the order matching the ordered grid pairs. -/
def difference (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := pq.2 - pq.1

theorem measurable_difference : Measurable difference := by
  unfold difference
  fun_prop

def differenceMeasure : Measure (ℝ × ℝ) :=
  Measure.map difference doubleSquareMeasure

def weight (d : ℝ × ℝ) : ℝ := kernel 1 d.1 * kernel 1 d.2

theorem doubleSquareMeasure_probability : IsProbabilityMeasure doubleSquareMeasure := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  unfold doubleSquareMeasure
  infer_instance

theorem differenceMeasure_probability : IsProbabilityMeasure differenceMeasure := by
  letI := doubleSquareMeasure_probability
  exact Measure.isProbabilityMeasure_map measurable_difference.aemeasurable

theorem continuous_weight : Continuous weight :=
  ((continuous_kernel 1).comp continuous_fst).mul
    ((continuous_kernel 1).comp continuous_snd)

theorem weight_nonneg (d : ℝ × ℝ) : 0 ≤ weight d :=
  mul_nonneg (kernel_nonneg (by norm_num) _) (kernel_nonneg (by norm_num) _)

theorem weight_le_one (d : ℝ × ℝ) : weight d ≤ 1 := by
  apply mul_le_one₀
  · simpa using kernel_le (by norm_num : (0 : ℝ) < 1) d.1
  · exact kernel_nonneg (by norm_num) _
  · simpa using kernel_le (by norm_num : (0 : ℝ) < 1) d.2

theorem weight_eq_zero_of_not_mem {d : ℝ × ℝ} (hd : d ∉ differenceSquare) :
    weight d = 0 := by
  have h : ¬ (|d.1| ≤ 1 ∧ |d.2| ≤ 1) := by
    intro hh
    exact hd ⟨abs_le.mp hh.1, abs_le.mp hh.2⟩
  rcases not_and_or.mp h with h | h
  · rw [weight, kernel_eq_zero (by norm_num) (le_of_not_ge h), zero_mul]
  · rw [weight, kernel_eq_zero (by norm_num) (le_of_not_ge h), mul_zero]


/-- The one-dimensional law is extracted from the previously proved projection
formula. Its common translation by one is removed on both sides. -/
theorem integral_scalar_difference {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ p, f (p.2 - p.1) ∂parameterMeasure 1) = ∫ x, kernel 1 x * f x := by
  have hp := integral_projection (δ := 1) (u := -1) (v := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (f := fun x => f (x - 1)) (hf.comp (continuous_id.sub continuous_const))
    (fun x => hM (x - 1))
  have he (p : ℝ × ℝ) : projection 1 (-1) 1 p - 1 = p.2 - p.1 := by
    dsimp [projection]
    ring
  simp only [he] at hp
  have hd (x : ℝ) : pairDensity 1 (-1) 1 x = density 1 1 x := by
    norm_num [pairDensity, leftEndpoint]
  simp only [hd] at hp
  rw [hp, ← integral_add_right_eq_self (fun x => density 1 1 x * f (x - 1)) 1]
  simp only [add_sub_cancel_right, ← kernel_eq_density (by norm_num : (0 : ℝ) < 1)]

theorem scalar_differenceMeasure_eq :
    Measure.map (fun p : ℝ × ℝ => p.2 - p.1) (parameterMeasure 1) =
      volume.withDensity (fun x => ENNReal.ofReal (kernel 1 x)) := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  letI := isFiniteMeasure_withDensity_ofReal
    (integrable_kernel (by norm_num : (0 : ℝ) < 1)).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (by fun_prop) f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_kernel 1).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal
    (kernel_nonneg (by norm_num : (0 : ℝ) < 1) _), smul_eq_mul]
  exact integral_scalar_difference f.continuous (fun x => f.norm_coe_le_norm x)

/-- Regrouping the four original coordinates is a measure-preserving operation;
this is proved by Tonelli, not by assuming transformed independence. -/
def regroup (pq : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))

private theorem lintegral_four (μ : Measure ℝ) [SFinite μ]
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ENNReal) (hf : Measurable f) :
    (∫⁻ z, f z ∂(μ.prod μ).prod (μ.prod μ)) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, f ((a, b), (c, d)) ∂μ ∂μ ∂μ ∂μ := by
  rw [lintegral_prod _ hf.aemeasurable]
  calc
    _ = ∫⁻ a, ∫⁻ b, ∫⁻ q, f ((a, b), q) ∂μ.prod μ ∂μ ∂μ :=
      lintegral_prod _ hf.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

theorem map_regroup : Measure.map regroup doubleSquareMeasure = doubleSquareMeasure := by
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  apply Measure.ext_of_lintegral _
  intro f hf
  rw [lintegral_map hf (by unfold regroup; fun_prop)]
  change (∫⁻ z, f (regroup z)
      ∂((uniformIntervalMeasure 1).prod (uniformIntervalMeasure 1)).prod
        ((uniformIntervalMeasure 1).prod (uniformIntervalMeasure 1))) = _
  rw [lintegral_four (uniformIntervalMeasure 1) (fun z => f (regroup z))
    (hf.comp (by unfold regroup; fun_prop))]
  change _ = ∫⁻ z, f z
    ∂((uniformIntervalMeasure 1).prod (uniformIntervalMeasure 1)).prod
      ((uniformIntervalMeasure 1).prod (uniformIntervalMeasure 1))
  rw [lintegral_four _ _ hf]
  apply lintegral_congr
  intro a
  change (∫⁻ b, ∫⁻ c, ∫⁻ d, f ((a, c), (b, d))
      ∂uniformIntervalMeasure 1 ∂uniformIntervalMeasure 1 ∂uniformIntervalMeasure 1) = _
  have hg : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      f ((a, z.1.2), (z.1.1, z.2))) := hf.comp (by fun_prop)
  exact lintegral_lintegral_swap hg.lintegral_prod_right'.aemeasurable

/-- The joint difference law is the product of the two scalar difference laws. -/
theorem differenceMeasure_eq_prod : differenceMeasure =
    (Measure.map (fun p : ℝ × ℝ => p.2 - p.1) (parameterMeasure 1)).prod
      (Measure.map (fun p : ℝ × ℝ => p.2 - p.1) (parameterMeasure 1)) := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change Measure.map difference doubleSquareMeasure =
    Measure.map (Prod.map (fun p : ℝ × ℝ => p.2 - p.1)
      (fun p : ℝ × ℝ => p.2 - p.1)) doubleSquareMeasure
  nth_rw 2 [← map_regroup]
  rw [Measure.map_map (by fun_prop) (by unfold regroup; fun_prop)]
  rfl

/-- Exact planar pushforward density of two independent uniform square points. -/
theorem differenceMeasure_eq_withDensity :
    differenceMeasure = volume.withDensity (fun d => ENNReal.ofReal (weight d)) := by
  rw [differenceMeasure_eq_prod, scalar_differenceMeasure_eq,
    prod_withDensity (continuous_kernel 1).measurable.ennreal_ofReal
      (continuous_kernel 1).measurable.ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1
  funext d
  exact (ENNReal.ofReal_mul (kernel_nonneg (by norm_num) _)).symm


theorem integrable_weight_invRadius : Integrable (fun d => weight d * invRadius d) := by
  have hi : Integrable (differenceSquare.indicator invRadius) :=
    (integrable_indicator_iff measurableSet_differenceSquare).mpr integrableOn_invRadius
  apply hi.mono' (continuous_weight.measurable.mul measurable_invRadius).aestronglyMeasurable
  apply ae_of_all
  intro d
  change ‖weight d * invRadius d‖ ≤ differenceSquare.indicator invRadius d
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg d) (invRadius_nonneg d))]
  by_cases hd : d ∈ differenceSquare
  · rw [indicator_of_mem hd]
    exact mul_le_of_le_one_left (invRadius_nonneg d) (weight_le_one d)
  · simp [indicator_of_notMem hd, weight_eq_zero_of_not_mem hd]

theorem integrable_invRadius_differenceMeasure : Integrable invRadius differenceMeasure := by
  rw [differenceMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' continuous_weight.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (weight_nonneg _), smul_eq_mul] using
    integrable_weight_invRadius


theorem differenceMeasure_axes : differenceMeasure axes = 0 := by
  rw [differenceMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ volume_axes


end DistanceCounts.SquareDifferenceLaw
end

/-! The genuine square projection law and its triangular-kernel energy. -/

noncomputable section

open Set MeasureTheory Filter

namespace DistanceCounts.ContinuumEnergy

open ProjectionDensity ParameterKernel

/-- The ordinary linear projection of the uniform unit square. -/
def dot (a b : ℝ) (u : ℝ × ℝ) : ℝ := a * u.1 + b * u.2

theorem continuous_dot (a b : ℝ) : Continuous (dot a b) := by
  unfold dot
  fun_prop

/-- Removing the common translation from the actual parameter projection law. -/
theorem integral_dot {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    (∫ u, f (dot a b u) ∂parameterMeasure 1) =
      ∫ t, density a b t * f t := by
  have hshift (u : ℝ × ℝ) : projection 1 a b u - b = dot a b u := by
    dsimp [projection, dot]
    ring
  have hpair : pairDensity 1 a b = fun t => density a b (t - b) := by
    funext t
    simp [pairDensity, leftEndpoint, abs_of_pos ha, abs_of_pos hb,
      min_eq_right ha.le, min_eq_right hb.le]
  calc
    (∫ u, f (dot a b u) ∂parameterMeasure 1) =
        ∫ u, f (projection 1 a b u - b) ∂parameterMeasure 1 := by
      simp_rw [hshift]
    _ = ∫ t, pairDensity 1 a b t * f (t - b) :=
      integral_projection (by norm_num) ha.ne' hb.ne'
        (hf.comp (continuous_id.sub continuous_const)) (fun t => hM (t - b))
    _ = ∫ t, density a b t * f t := by
      rw [hpair]
      exact integral_sub_right_eq_self (fun t => density a b t * f t) b


/-- The density bound does not require either side length to be at most one. -/
theorem density_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    density a b t ≤ 1 / a := by
  rw [density_eq_integral_swap]
  calc
    (∫ s, box a (t - s) * box b s) ≤ ∫ s, (1 / a) * box b s :=
      integral_mono (integrable_box_product_swap ha hb t)
        ((integrable_box b).const_mul _) (fun s =>
          mul_le_mul_of_nonneg_right (box_le ha _) (box_nonneg hb _))
    _ = 1 / a := by rw [integral_const_mul, integral_box hb, mul_one]

theorem integrable_density_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t => density a b t ^ 2) := by
  simpa only [pow_two] using (integrable_density a b).mul_bdd
    (continuous_density a b).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg ha hb t)]
      exact density_le ha hb t)

/-- Uniform domination for the later parameter integral. -/
theorem integral_density_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t, density a b t ^ 2) ≤ 1 / a := by
  calc
    (∫ t, density a b t ^ 2) ≤ ∫ t, density a b t * (1 / a) := by
      apply integral_mono (integrable_density_sq ha hb) ((integrable_density a b).mul_const _)
      intro t
      change density a b t ^ 2 ≤ density a b t * (1 / a)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (density_le ha hb t) (density_nonneg ha hb t)
    _ = 1 / a := by rw [integral_mul_const, integral_density ha hb, one_mul]

/-- The density tested against the actual triangular kernel. -/
def densityKernel (a b h z : ℝ) : ℝ := ∫ t, density a b t * kernel h (t - z)

theorem integrable_density_kernel (a b : ℝ) {h : ℝ} (hh : 0 < h) (z : ℝ) :
    Integrable (fun t => density a b t * kernel h (t - z)) := by
  exact (integrable_density a b).mul_bdd
    ((continuous_kernel h).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
      exact kernel_le hh _)

theorem densityKernel_eq_convolution (a b h : ℝ) :
    densityKernel a b h =
      convolution (density a b) (kernel h) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext z
  rw [convolution_mul]
  unfold densityKernel
  apply integral_congr_ae
  filter_upwards with t
  simp only [kernel, abs_sub_comm]

theorem continuous_densityKernel (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    Continuous (densityKernel a b h) := by
  rw [densityKernel_eq_convolution]
  exact (kernel_hasCompactSupport hh).continuous_convolution_right
    (L := ContinuousLinearMap.mul ℝ ℝ) (integrable_density a b).locallyIntegrable
    (continuous_kernel h)

theorem densityKernel_nonneg {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (z : ℝ) : 0 ≤ densityKernel a b h z :=
  integral_nonneg fun t => mul_nonneg (density_nonneg ha hb t) (kernel_nonneg hh _)

theorem densityKernel_le {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (z : ℝ) : densityKernel a b h z ≤ h⁻¹ := by
  calc
    densityKernel a b h z ≤ ∫ t, density a b t * h⁻¹ :=
      integral_mono (integrable_density_kernel a b hh z)
        ((integrable_density a b).mul_const _) (fun t =>
          mul_le_mul_of_nonneg_left (kernel_le hh _) (density_nonneg ha hb t))
    _ = h⁻¹ := by rw [integral_mul_const, integral_density ha hb, one_mul]

/-- Kernel support, mass one, and the sharp density Lipschitz estimate. -/
theorem densityKernel_error {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (z : ℝ) :
    |densityKernel a b h z - density a b z| ≤ h / (a * b) := by
  have hk : Integrable (fun t => kernel h (t - z)) :=
    (integrable_kernel hh).comp_sub_right z
  have he : (∫ t, (density a b t - density a b z) * kernel h (t - z)) =
      densityKernel a b h z - density a b z := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_density_kernel a b hh z) (hk.const_mul _),
      integral_const_mul, integral_kernel_translate hh, mul_one]
    rfl
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖∫ t, (density a b t - density a b z) * kernel h (t - z)‖ ≤
        ∫ t, (h / (a * b)) * kernel h (t - z) := by
      apply norm_integral_le_of_norm_le (hk.const_mul _)
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hh _)]
      by_cases ht : |t - z| ≤ h
      · exact mul_le_mul_of_nonneg_right
          ((density_abs_sub_le ha hb t z).trans
            (div_le_div_of_nonneg_right ht (mul_pos ha hb).le)) (kernel_nonneg hh _)
      · rw [kernel_eq_zero hh (le_of_not_ge ht)]
        simp
    _ = h / (a * b) := by
      rw [integral_const_mul, integral_kernel_translate hh, mul_one]

/-- The genuine double unit-square energy, not a density-side definition. -/
def continuumEnergy (a b h : ℝ) : ℝ :=
  ∫ p, ∫ q, kernel h (dot a b q - dot a b p)
    ∂parameterMeasure 1 ∂parameterMeasure 1

theorem integrable_square_kernel (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
      kernel h (dot a b pq.2 - dot a b pq.1))
      ((parameterMeasure 1).prod (parameterMeasure 1)) := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  apply Integrable.of_bound (C := h⁻¹)
  · exact ((continuous_kernel h).comp
      (((continuous_dot a b).comp continuous_snd).sub
        ((continuous_dot a b).comp continuous_fst))).aestronglyMeasurable
  · filter_upwards with pq
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
    exact kernel_le hh _


theorem continuumEnergy_eq_prod (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    continuumEnergy a b h =
      ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), kernel h (dot a b pq.2 - dot a b pq.1)
        ∂(parameterMeasure 1).prod (parameterMeasure 1) := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  exact (integral_prod _ (integrable_square_kernel a b hh)).symm

theorem integrable_density_energy {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) : Integrable (fun t => density a b t * densityKernel a b h t) := by
  exact (integrable_density a b).mul_bdd (continuous_densityKernel a b hh).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (densityKernel_nonneg ha hb hh t)]
      exact densityKernel_le ha hb hh t)

/-- Both square projections are performed against bounded continuous test functions. -/
theorem continuumEnergy_eq_integral {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) :
    continuumEnergy a b h = ∫ t, density a b t * densityKernel a b h t := by
  have hinner (p : ℝ × ℝ) :
      (∫ q, kernel h (dot a b q - dot a b p) ∂parameterMeasure 1) =
        densityKernel a b h (dot a b p) :=
    integral_dot ha hb ((continuous_kernel h).comp (continuous_id.sub continuous_const))
      (fun t => by
        change ‖kernel h (t - dot a b p)‖ ≤ h⁻¹
        rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hh _)]
        exact kernel_le hh _)
  unfold continuumEnergy
  simp_rw [hinner]
  exact integral_dot ha hb (continuous_densityKernel a b hh) (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (densityKernel_nonneg ha hb hh t)]
    exact densityKernel_le ha hb hh t)


/-- Quantitative continuum approximation, with no density-law or energy-identity hypothesis. -/
theorem continuumEnergy_error {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) :
    |continuumEnergy a b h - ∫ t, density a b t ^ 2| ≤ h / (a * b) := by
  rw [continuumEnergy_eq_integral ha hb hh,
    ← integral_sub (integrable_density_energy ha hb hh) (integrable_density_sq ha hb),
    ← Real.norm_eq_abs]
  calc
    ‖∫ t, density a b t * densityKernel a b h t - density a b t ^ 2‖ ≤
        ∫ t, density a b t * (h / (a * b)) := by
      apply norm_integral_le_of_norm_le ((integrable_density a b).mul_const _)
      filter_upwards with t
      rw [show density a b t * densityKernel a b h t - density a b t ^ 2 =
        density a b t * (densityKernel a b h t - density a b t) by ring,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg ha hb t)]
      exact mul_le_mul_of_nonneg_left (densityKernel_error ha hb hh t)
        (density_nonneg ha hb t)
    _ = h / (a * b) := by rw [integral_mul_const, integral_density ha hb, one_mul]

end DistanceCounts.ContinuumEnergy
end

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DistanceCounts.ProjectionContinuumLimit

open ParameterKernel ProjectionDensity ProjectionSingularity SquareDifferenceLaw ContinuumEnergy

/-- The limiting pair density is the actual parameter projection density at zero. -/
def limitDensity (δ : ℝ) (d : ℝ × ℝ) : ℝ := pairDensity δ d.1 d.2 0

def limitEnergy (δ : ℝ) : ℝ := ∫ d, limitDensity δ d ∂differenceMeasure

/-- The canonical reference energy, without any alternative density convention. -/
def referenceEnergy (δ : ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ t, density (1 - δ + a.1) (1 + a.2) t ^ 2

theorem measurable_limitDensity (δ : ℝ) : Measurable (limitDensity δ) := by
  unfold limitDensity pairDensity density leftEndpoint
  fun_prop

theorem limitDensity_nonneg {δ : ℝ} (hδ : 0 < δ) (d : ℝ × ℝ) :
    0 ≤ limitDensity δ d := by
  unfold limitDensity pairDensity density
  exact div_nonneg (le_max_left _ _)
    (mul_nonneg (mul_nonneg hδ.le (abs_nonneg _)) (abs_nonneg _))

theorem ae_difference_coordinates_ne_zero :
    ∀ᵐ d ∂differenceMeasure, d.1 ≠ 0 ∧ d.2 ≠ 0 := by
  have h : ∀ᵐ d ∂differenceMeasure, d ∉ axes := by
    rw [ae_iff]
    simpa using differenceMeasure_axes
  filter_upwards [h] with d hd
  simpa only [axes, mem_setOf_eq, not_or] using hd

private theorem eventually_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h :=
  self_mem_nhdsWithin

theorem tendsto_averagedKernel_zero {δ : ℝ} (hδ : 0 < δ)
    {d : ℝ × ℝ} (hu : d.1 ≠ 0) (hv : d.2 ≠ 0) :
    Tendsto (fun h => averagedKernel δ d.1 d.2 h 0) (𝓝[>] 0)
      (𝓝 (limitDensity δ d)) := by
  simpa only [add_zero, limitDensity] using
    tendsto_averagedKernel (h := fun h : ℝ => h) (e := fun _ : ℝ => 0)
      hδ hu hv 0 eventually_pos
      (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds

theorem limitDensity_le {δ : ℝ} (hδ : 0 < δ) {d : ℝ × ℝ}
    (hu : d.1 ≠ 0) (hv : d.2 ≠ 0) :
    limitDensity δ d ≤ (1 + δ⁻¹) * invRadius d := by
  apply le_of_tendsto (tendsto_averagedKernel_zero hδ hu hv)
  filter_upwards [eventually_pos] with h hh
  simpa only [invRadius, div_eq_mul_inv, one_mul] using
    averagedKernel_le hδ (Or.inl hu) hh (0 : ℝ)

theorem ae_limitDensity_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ d ∂differenceMeasure, limitDensity δ d ≤ (1 + δ⁻¹) * invRadius d := by
  filter_upwards [ae_difference_coordinates_ne_zero] with d hd
  exact limitDensity_le hδ hd.1 hd.2

theorem integrable_limitDensity {δ : ℝ} (hδ : 0 < δ) :
    Integrable (limitDensity δ) differenceMeasure := by
  apply (integrable_invRadius_differenceMeasure.const_mul (1 + δ⁻¹)).mono'
    (measurable_limitDensity δ).aestronglyMeasurable
  filter_upwards [ae_limitDensity_le hδ] with d hd
  simpa only [Real.norm_of_nonneg (limitDensity_nonneg hδ d)] using hd


theorem tendsto_cutoff {d : ℝ × ℝ} (hu : d.1 ≠ 0) (hv : d.2 ≠ 0) :
    Tendsto (fun r => cutoff r d) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_pos,
    (eventually_lt_nhds (half_pos (abs_pos.mpr hu))).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (half_pos (abs_pos.mpr hv))).filter_mono nhdsWithin_le_nhds]
    with r hr hru hrv
  exact (cutoff_eq_one hr (by linarith) (by linarith)).symm

theorem tendsto_integral_cutoff_limitDensity {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => ∫ d, cutoff r d * limitDensity δ d ∂differenceMeasure)
      (𝓝[>] 0) (𝓝 (limitEnergy δ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (limitDensity δ)
  · exact Eventually.of_forall fun r =>
      ((continuous_cutoff r).measurable.mul (measurable_limitDensity δ)).aestronglyMeasurable
  · exact Eventually.of_forall fun r => ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg r d) (limitDensity_nonneg hδ d))]
      exact mul_le_of_le_one_left (limitDensity_nonneg hδ d) (cutoff_le_one r d)
  · exact integrable_limitDensity hδ
  · filter_upwards [ae_difference_coordinates_ne_zero] with d hd
    simpa only [one_mul] using (tendsto_cutoff hd.1 hd.2).mul_const (limitDensity δ d)

/-- Joint measurability uses the actual bounded triangular kernel. -/
theorem measurable_joint_kernel (δ h : ℝ) :
    Measurable (fun da : (ℝ × ℝ) × (ℝ × ℝ) =>
      kernel h (projection δ da.1.1 da.1.2 da.2)) := by
  apply (continuous_kernel h).measurable.comp
  unfold projection
  fun_prop

theorem measurable_averagedKernel {δ : ℝ} (hδ : 0 < δ) (h : ℝ) :
    Measurable (fun d : ℝ × ℝ => averagedKernel δ d.1 d.2 h 0) := by
  letI := parameterMeasure_probability hδ
  simpa only [averagedKernel, sub_zero] using
    (measurable_joint_kernel δ h).stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_joint_kernel {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    Integrable (fun da : (ℝ × ℝ) × (ℝ × ℝ) =>
      kernel h (projection δ da.1.1 da.1.2 da.2))
      (differenceMeasure.prod (parameterMeasure δ)) := by
  letI := differenceMeasure_probability
  letI := parameterMeasure_probability hδ
  apply Integrable.of_bound (measurable_joint_kernel δ h).aestronglyMeasurable (h⁻¹)
  exact ae_of_all _ fun da => by
    rw [Real.norm_of_nonneg (kernel_nonneg hh _)]
    exact kernel_le hh _


theorem tendsto_integral_averagedKernel {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun h => ∫ d, averagedKernel δ d.1 d.2 h 0 ∂differenceMeasure)
      (𝓝[>] 0) (𝓝 (limitEnergy δ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun d => (1 + δ⁻¹) * invRadius d)
  · exact Eventually.of_forall fun h => (measurable_averagedKernel hδ h).aestronglyMeasurable
  · filter_upwards [eventually_pos] with h hh
    filter_upwards [ae_difference_coordinates_ne_zero] with d hd
    rw [Real.norm_of_nonneg (averagedKernel_nonneg hh _ _ _ _)]
    simpa only [invRadius, div_eq_mul_inv, one_mul] using
      averagedKernel_le hδ (Or.inl hd.1) hh (0 : ℝ)
  · exact integrable_invRadius_differenceMeasure.const_mul _
  · filter_upwards [ae_difference_coordinates_ne_zero] with d hd
    exact tendsto_averagedKernel_zero hδ hd.1 hd.2

/-- Support is proved directly for the normalized restricted Lebesgue laws. -/
theorem ae_parameter_support {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ a ∂parameterMeasure δ, a.1 ∈ Icc 0 δ ∧ a.2 ∈ Icc 0 1 := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have hi (b : ℝ) : ∀ᵐ x ∂uniformIntervalMeasure b, x ∈ Icc 0 b := by
    unfold uniformIntervalMeasure
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact ⟨hx.1, hx.2.le⟩
  unfold parameterMeasure
  apply (Measure.ae_prod_iff_ae_ae
    ((measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc))).mpr
  filter_upwards [hi δ] with r hr
  filter_upwards [hi 1] with s hs
  exact ⟨hr, hs⟩

theorem measurable_referenceEnergy (δ : ℝ) : Measurable (referenceEnergy δ) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      density (1 - δ + z.1.1) (1 + z.1.2) z.2 ^ 2) := by
    unfold density
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem referenceEnergy_nonneg (δ : ℝ) (a : ℝ × ℝ) : 0 ≤ referenceEnergy δ a :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem referenceEnergy_le {δ : ℝ} (hδ1 : δ < 1) {a : ℝ × ℝ}
    (ha : a.1 ∈ Icc 0 δ ∧ a.2 ∈ Icc 0 1) : referenceEnergy δ a ≤ 1 / (1 - δ) := by
  have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
  have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
  exact (integral_density_sq_le hα hβ).trans
    (one_div_le_one_div_of_le (by linarith) (by linarith [ha.1.1]))

theorem integrable_referenceEnergy {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Integrable (referenceEnergy δ) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  apply Integrable.of_bound (measurable_referenceEnergy δ).aestronglyMeasurable (1 / (1 - δ))
  filter_upwards [ae_parameter_support hδ] with a ha
  rw [Real.norm_of_nonneg (referenceEnergy_nonneg δ a)]
  exact referenceEnergy_le hδ1 ha

/-- Transport through the genuine pushforward displacement law. -/
theorem continuumEnergy_eq_difference (δ : ℝ) (a : ℝ × ℝ) {h : ℝ} (hh : 0 < h) :
    continuumEnergy (1 - δ + a.1) (1 + a.2) h =
      ∫ d, kernel h (projection δ d.1 d.2 a) ∂differenceMeasure := by
  rw [continuumEnergy_eq_prod _ _ hh]
  change (∫ pq, kernel h
      (dot (1 - δ + a.1) (1 + a.2) pq.2 - dot (1 - δ + a.1) (1 + a.2) pq.1)
      ∂doubleSquareMeasure) = _
  have hk : Continuous (fun d : ℝ × ℝ => kernel h (projection δ d.1 d.2 a)) := by
    apply (continuous_kernel h).comp
    unfold projection
    fun_prop
  rw [differenceMeasure, integral_map measurable_difference.aemeasurable
    hk.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with pq
  congr 1
  dsimp [dot, projection, difference]
  ring


theorem integrable_parameter_continuumEnergy {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    Integrable (fun a : ℝ × ℝ => continuumEnergy (1 - δ + a.1) (1 + a.2) h)
      (parameterMeasure δ) := by
  letI := differenceMeasure_probability
  letI := parameterMeasure_probability hδ
  simp_rw [continuumEnergy_eq_difference δ _ hh]
  exact (integrable_joint_kernel hδ hh).integral_prod_right

/-- Bounded-kernel Fubini, before any limiting operation. -/
theorem integral_averagedKernel_eq_continuumEnergy {δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) :
    (∫ d, averagedKernel δ d.1 d.2 h 0 ∂differenceMeasure) =
      ∫ a, continuumEnergy (1 - δ + a.1) (1 + a.2) h ∂parameterMeasure δ := by
  letI := differenceMeasure_probability
  letI := parameterMeasure_probability hδ
  simp_rw [averagedKernel, sub_zero, continuumEnergy_eq_difference δ _ hh]
  exact integral_integral_swap (integrable_joint_kernel hδ hh)

theorem parameter_continuumEnergy_error {δ h : ℝ} (hδ1 : δ < 1) (hh : 0 < h)
    {a : ℝ × ℝ} (ha : a.1 ∈ Icc 0 δ ∧ a.2 ∈ Icc 0 1) :
    |continuumEnergy (1 - δ + a.1) (1 + a.2) h - referenceEnergy δ a| ≤ h / (1 - δ) := by
  have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
  have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
  have hab : 1 - δ ≤ (1 - δ + a.1) * (1 + a.2) := by
    nlinarith [ha.1.1, ha.2.1, mul_nonneg hα.le ha.2.1]
  exact (continuumEnergy_error hα hβ hh).trans
    (div_le_div_of_nonneg_left hh.le (by linarith) hab)

theorem integral_parameter_continuumEnergy_error {δ h : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) :
    |(∫ a, continuumEnergy (1 - δ + a.1) (1 + a.2) h ∂parameterMeasure δ) -
      ∫ a, referenceEnergy δ a ∂parameterMeasure δ| ≤ h / (1 - δ) := by
  letI := parameterMeasure_probability hδ
  rw [← integral_sub (integrable_parameter_continuumEnergy hδ hh)
    (integrable_referenceEnergy hδ hδ1), ← Real.norm_eq_abs]
  calc
    ‖∫ a, continuumEnergy (1 - δ + a.1) (1 + a.2) h - referenceEnergy δ a
        ∂parameterMeasure δ‖ ≤ ∫ _ : ℝ × ℝ, h / (1 - δ) ∂parameterMeasure δ := by
      apply norm_integral_le_of_norm_le (integrable_const _)
      filter_upwards [ae_parameter_support hδ] with a ha
      simpa only [Real.norm_eq_abs] using parameter_continuumEnergy_error hδ1 hh ha
    _ = h / (1 - δ) := by simp

theorem tendsto_integral_parameter_continuumEnergy {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun h => ∫ a, continuumEnergy (1 - δ + a.1) (1 + a.2) h ∂parameterMeasure δ)
      (𝓝[>] 0) (𝓝 (∫ a, referenceEnergy δ a ∂parameterMeasure δ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_pos] with h hh
    simpa only [Real.norm_eq_abs] using integral_parameter_continuumEnergy_error hδ hδ1 hh
  · have hzero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_div] using hzero.div_const (1 - δ)

/-- The target is identified from the real parameter law and the real square law;
no continuum-density identity or spectral-limit assumption is an input. -/
theorem limitEnergy_eq_referenceEnergy {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    limitEnergy δ = ∫ a, referenceEnergy δ a ∂parameterMeasure δ := by
  apply tendsto_nhds_unique (tendsto_integral_averagedKernel hδ)
  apply (tendsto_integral_parameter_continuumEnergy hδ hδ1).congr'
  filter_upwards [eventually_pos] with h hh
  exact (integral_averagedKernel_eq_continuumEnergy hδ hh).symm


end DistanceCounts.ProjectionContinuumLimit
end

/-! Mesoscopic empirical energy at bandwidths with only `L² h → ∞`. -/

noncomputable section

namespace DistanceCounts.MesoscopicEnergy

open Filter MeasureTheory Set
open ParameterKernel EmpiricalPairKernel GridQuadrature ProjectionSingularity
open ProjectionContinuumLimit SquareDifferenceLaw
open scoped Topology

def cutoffIntegral (δ r : ℝ) : ℝ :=
  ∫ d, cutoffLimit δ r d ∂differenceMeasure

theorem tendsto_grid_cutoff {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    Tendsto (fun L : ℕ => gridPairAverage L (cutoffLimit δ r)) atTop
      (𝓝 (cutoffIntegral δ r)) := by
  letI := parameterMeasure_probability (by norm_num : (0 : ℝ) < 1)
  have hc := continuous_cutoffLimit hδ hr
  have hq := tendsto_gridPairAverage hc
  rw [← integral_prod _ (integrable_difference hc)] at hq
  have hm : (∫ pq, cutoffLimit δ r (difference pq) ∂doubleSquareMeasure) =
      cutoffIntegral δ r := by
    unfold cutoffIntegral differenceMeasure
    rw [integral_map measurable_difference.aemeasurable hc.aestronglyMeasurable]
  change Tendsto (fun L : ℕ => gridPairAverage L (cutoffLimit δ r)) atTop
    (𝓝 (∫ pq, cutoffLimit δ r (difference pq) ∂doubleSquareMeasure)) at hq
  rw [hm] at hq
  exact hq

theorem tendsto_cutoffIntegral {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (cutoffIntegral δ) (𝓝[>] 0) (𝓝 (limitEnergy δ)) := by
  unfold cutoffIntegral cutoffLimit
  exact tendsto_integral_cutoff_limitDensity hδ

theorem tendsto_cutoffEnergy {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {h τ : ℕ → ℝ} (η : (L : ℕ) → GridPairs.Grid L → ℝ)
    (hh : ∀ᶠ L in atTop, 0 < h L) (hh0 : Tendsto h atTop (𝓝 0))
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hη : ∀ᶠ L in atTop, ∀ p, |η L p| ≤ τ L) :
    Tendsto (fun L => cutoffEnergy L δ (h L) r (η L)) atTop
      (𝓝 (cutoffIntegral δ r)) := by
  have hb : Tendsto (fun L => (h L + 2 * τ L) / (δ * r ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_div] using
      (hh0.add (hτ0.const_mul 2)).div_const (δ * r ^ 2)
  have he : Tendsto (fun L => ‖cutoffEnergy L δ (h L) r (η L) -
      gridPairAverage L (cutoffLimit δ r)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) _ hb
    filter_upwards [hh, hη, eventually_gt_atTop 0] with L hLh hLη hL
    simpa only [Real.norm_eq_abs] using cutoffEnergy_error hL hδ hLh hr hLη
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr he
  simpa only [sub_add_cancel, zero_add] using hd.add (tendsto_grid_cutoff hδ hr)

def boundary (L : ℕ) : ℝ := (1 + Real.log (L : ℝ)) / L

theorem tendsto_boundary : Tendsto boundary atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hb : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, add_div, one_div, zero_add] using hi.add hl
  exact hb.comp tendsto_natCast_atTop_atTop

/-- This form is continuous even at zero and equals the genuine strip bound for positive radii. -/
def stripTail (δ r : ℝ) : ℝ :=
  20 * (1 + δ⁻¹) * (2 * r + |(2 * r) * Real.log (2 * r)|)

theorem tendsto_stripTail (δ : ℝ) : Tendsto (stripTail δ) (𝓝[>] 0) (𝓝 0) := by
  unfold stripTail
  have hc : Continuous (fun r : ℝ => 20 * (1 + δ⁻¹) *
      (2 * r + |(2 * r) * Real.log (2 * r)|)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).add
      (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)).abs)
  have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [stripTail, mul_zero, Real.log_zero, abs_zero, zero_add] using ht

def remainder (δ : ℝ) (h : ℕ → ℝ) (L : ℕ) : ℝ :=
  1 / ((L : ℝ) ^ 2 * h L) + 20 * (1 + δ⁻¹) * boundary L

theorem tendsto_remainder (δ : ℝ) {h : ℕ → ℝ}
    (hg : Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * h L) atTop atTop) :
    Tendsto (remainder δ h) atTop (𝓝 0) := by
  have hd := tendsto_inv_atTop_zero.comp hg
  unfold remainder
  simpa only [Function.comp_def, one_div, mul_zero, zero_add] using
    hd.add (tendsto_boundary.const_mul (20 * (1 + δ⁻¹)))

theorem energy_remainder_le {L : ℕ} (hL : 0 < L) {δ r : ℝ} {h : ℕ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h L) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (η : GridPairs.Grid L → ℝ) :
    energy L δ (h L) η - cutoffEnergy L δ (h L) r η ≤
      remainder δ h L + stripTail δ r := by
  apply (energy_sub_cutoff_le_explicit hL hδ hh hr hr1 η).trans_eq
  unfold remainder stripTail boundary
  rw [abs_mul, abs_of_pos (show 0 < 2 * r by positivity)]
  ring

/-- No assumption `L*h → ∞` appears. The diagonal condition is exactly `L²*h → ∞`. -/
theorem tendsto_energy {δ : ℝ} (hδ : 0 < δ)
    {h τ : ℕ → ℝ} (η : (L : ℕ) → GridPairs.Grid L → ℝ)
    (hh : ∀ᶠ L in atTop, 0 < h L) (hh0 : Tendsto h atTop (𝓝 0))
    (hg : Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * h L) atTop atTop)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hη : ∀ᶠ L in atTop, ∀ p, |η L p| ≤ τ L) :
    Tendsto (fun L => energy L δ (h L) (η L)) atTop (𝓝 (limitEnergy δ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  have hc := (Metric.tendsto_nhds.mp (tendsto_cutoffIntegral hδ)) (ε / 4) he
  have ht := (tendsto_stripTail δ).eventually (gt_mem_nhds he)
  have hrange : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
    (show ∀ᶠ r : ℝ in 𝓝 0, r < 1 / 2 from
      gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr1, hcr, htr⟩ := (hpos.and (hrange.and (hc.and ht))).exists
  have hcut := (Metric.tendsto_nhds.mp
    (tendsto_cutoffEnergy hδ hr η hh hh0 hτ0 hη)) (ε / 4) he
  have hrem := (tendsto_remainder δ hg).eventually (gt_mem_nhds he)
  filter_upwards [hh, eventually_gt_atTop 0, hcut, hrem] with L hLh hL hcL hrL
  have hn := energy_sub_cutoff_nonneg L hδ hLh r (η L)
  have hb := energy_remainder_le hL hδ hLh hr hr1.le (η L)
  have htri := abs_sub_le (energy L δ (h L) (η L))
    (cutoffEnergy L δ (h L) r (η L)) (limitEnergy δ)
  have htri' := abs_sub_le (cutoffEnergy L δ (h L) r (η L))
    (cutoffIntegral δ r) (limitEnergy δ)
  rw [abs_of_nonneg hn] at htri
  rw [Real.dist_eq] at hcL hcr ⊢
  linarith

theorem tendsto_energy_reference {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {h τ : ℕ → ℝ} (η : (L : ℕ) → GridPairs.Grid L → ℝ)
    (hh : ∀ᶠ L in atTop, 0 < h L) (hh0 : Tendsto h atTop (𝓝 0))
    (hg : Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * h L) atTop atTop)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hη : ∀ᶠ L in atTop, ∀ p, |η L p| ≤ τ L) :
    Tendsto (fun L => energy L δ (h L) (η L)) atTop
      (𝓝 (∫ a, referenceEnergy δ a ∂parameterMeasure δ)) := by
  rw [← limitEnergy_eq_referenceEnergy hδ hδ1]
  exact tendsto_energy hδ η hh hh0 hg hτ0 hη

end DistanceCounts.MesoscopicEnergy
end

noncomputable section

open Set MeasureTheory Filter

namespace DistanceCounts.ProjectionCrossTerm

open ProjectionDensity ParameterKernel GridQuadrature ContinuumEnergy EmpiricalEnergy

/-- Fixed, deterministic perturbations of the genuine projected grid. -/
def centers (L : ℕ) (δ : ℝ) (η : GridPairs.Grid L → ℝ)
    (a : ℝ × ℝ) (p : GridPairs.Grid L) : ℝ :=
  projection δ (sample L p).1 (sample L p).2 a + η p

/-- The actual mixed Lebesgue integral, averaged over the parameter law. -/
def crossTerm (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) : ℝ :=
  ∫ a, ∫ t, smoothed (centers L δ η a) h t *
    density (1 - δ + a.1) (1 + a.2) t ∂volume ∂parameterMeasure δ

/-- Joint measurability is global, including parameters outside the probability support. -/
lemma measurable_cross_integrand (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) :
    Measurable (fun x : (ℝ × ℝ) × ℝ =>
      smoothed (centers L δ η x.1) h x.2 *
        density (1 - δ + x.1.1) (1 + x.1.2) x.2) := by
  apply Measurable.mul
  · unfold smoothed
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro p hp
    apply (measurable_box h).comp
    unfold centers projection
    fun_prop
  · unfold density
    fun_prop

lemma measurable_reference_integrand (δ : ℝ) :
    Measurable (fun x : (ℝ × ℝ) × ℝ =>
      density (1 - δ + x.1.1) (1 + x.1.2) x.2 ^ 2) := by
  unfold density
  fun_prop

lemma integrable_cross_section (L : ℕ) (δ : ℝ) {h : ℝ} (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) (a : ℝ × ℝ) :
    Integrable (fun t => smoothed (centers L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) :=
  integrable_smoothed_test _ (integrable_density _ _) hh

lemma cross_section_nonneg (L : ℕ) (δ : ℝ) {h : ℝ} (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) {a : ℝ × ℝ}
    (ha : 0 < 1 - δ + a.1) (hb : 0 < 1 + a.2) :
    0 ≤ ∫ t, smoothed (centers L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t :=
  integral_nonneg fun t => mul_nonneg (smoothed_nonneg _ hh t) (density_nonneg ha hb t)

lemma cross_section_le {L : ℕ} (hL : 0 < L) (δ : ℝ) {h : ℝ} (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) {a : ℝ × ℝ}
    (ha : 0 < 1 - δ + a.1) (hb : 0 < 1 + a.2) :
    (∫ t, smoothed (centers L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) ≤ 1 / (1 - δ + a.1) := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  calc
    _ ≤ ∫ t, smoothed (centers L δ η a) h t * (1 / (1 - δ + a.1)) :=
      integral_mono (integrable_cross_section L δ hh η a)
        ((integrable_smoothed _ h).mul_const _) (fun t =>
          mul_le_mul_of_nonneg_left (density_le ha hb t) (smoothed_nonneg _ hh t))
    _ = _ := by rw [integral_mul_const, integral_smoothed _ hh, one_mul]

/-- All parameter integrals below are genuine integrable functions, not default-zero integrals. -/
theorem integrable_cross_outer {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (η : GridPairs.Grid L → ℝ) :
    Integrable (fun a => ∫ t, smoothed (centers L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  apply Integrable.of_bound
    (measurable_cross_integrand L δ h η).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (1 / (1 - δ))
  filter_upwards [ProjectionContinuumLimit.ae_parameter_support hδ] with a ha
  have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
  have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (cross_section_nonneg L δ hh η hα hβ)]
  exact (cross_section_le hL δ hh η hα hβ).trans
    (one_div_le_one_div_of_le (by linarith) (by linarith [ha.1.1]))

theorem integrable_reference_outer {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Integrable (fun a : ℝ × ℝ => ∫ t,
      density (1 - δ + a.1) (1 + a.2) t ^ 2) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  apply Integrable.of_bound
    (measurable_reference_integrand δ).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (1 / (1 - δ))
  filter_upwards [ProjectionContinuumLimit.ae_parameter_support hδ] with a ha
  have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
  have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => sq_nonneg _)]
  exact (integral_density_sq_le hα hβ).trans
    (one_div_le_one_div_of_le (by linarith) (by linarith [ha.1.1]))

lemma lipschitz_dot_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha1 : a ≤ 1) (hb2 : b ≤ 2) : LipschitzWith 3 (dot a b) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  have hu : |u.1 - v.1| ≤ dist u v := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hv : |u.2 - v.2| ≤ dist u v := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  rw [Real.dist_eq]
  change |dot a b u - dot a b v| ≤ 3 * dist u v
  calc
    _ = |a * (u.1 - v.1) + b * (u.2 - v.2)| := by congr 1; unfold dot; ring
    _ ≤ |a * (u.1 - v.1)| + |b * (u.2 - v.2)| := abs_add_le _ _
    _ = a * |u.1 - v.1| + b * |u.2 - v.2| := by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ a * dist u v + b * dist u v :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha.le) (mul_le_mul_of_nonneg_left hv hb.le)
    _ ≤ 3 * dist u v := by nlinarith [show 0 ≤ dist u v from dist_nonneg]

/-- Smoothing, deterministic displacement, and square quadrature are controlled separately. -/
theorem section_error {L : ℕ} (hL : 0 < L) {a b h τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb2 : b ≤ 2) (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) (hη : ∀ p, |η p| ≤ τ) :
    |(∫ t, smoothed (fun p => dot a b (sample L p) + η p) h t * density a b t) -
      ∫ t, density a b t ^ 2| ≤ (h + τ + 3 / (L : ℝ)) / (a * b) := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let z : GridPairs.Grid L → ℝ := fun p => dot a b (sample L p) + η p
  let N : ℝ := Fintype.card (GridPairs.Grid L)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (GridPairs.Grid L))).ne'
  have hcard : N = (L : ℝ) ^ 2 := by simp [N, GridPairs.Grid, pow_two]
  have hs := integral_smoothed_test_error z (integrable_density a b)
    (lipschitzWith_density ha hb) hh
  have hj : |N⁻¹ * ∑ p, density a b (z p) -
      N⁻¹ * ∑ p : GridPairs.Grid L, density a b (dot a b (sample L p))| ≤ τ / (a * b) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (show 0 ≤ N⁻¹ by dsimp [N]; positivity)]
    calc
      _ ≤ N⁻¹ * ∑ p, |density a b (z p) - density a b (dot a b (sample L p))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by dsimp [N]; positivity)
      _ ≤ N⁻¹ * ∑ _p : GridPairs.Grid L, τ / (a * b) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
        apply Finset.sum_le_sum
        intro p hp
        exact (density_abs_sub_le ha hb _ _).trans
          (div_le_div_of_nonneg_right (by simpa [z] using hη p) (mul_pos ha hb).le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change N⁻¹ * (N * (τ / (a * b))) = _
        rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hg := gridAverage_lipschitz_error L hL
    ((lipschitzWith_density ha hb).comp (lipschitz_dot_three ha hb ha1 hb2))
  have hid : (∫ u, density a b (dot a b u) ∂parameterMeasure 1) =
      ∫ t, density a b t ^ 2 := by
    simpa only [pow_two] using integral_dot ha hb (continuous_density a b)
      (fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg ha hb t)]
        exact density_le ha hb t)
  have hav : N⁻¹ * ∑ p : GridPairs.Grid L, density a b (dot a b (sample L p)) =
      gridAverage L (fun u => density a b (dot a b u)) := by
    rw [hcard]
    simp only [gridAverage, div_eq_mul_inv, mul_comm]
  change |gridAverage L (fun u => density a b (dot a b u)) -
    ∫ u, density a b (dot a b u) ∂parameterMeasure 1| ≤ _ at hg
  rw [hid] at hg
  calc
    _ ≤ |(∫ t, smoothed z h t * density a b t) - N⁻¹ * ∑ p, density a b (z p)| +
        |N⁻¹ * ∑ p, density a b (z p) - ∫ t, density a b t ^ 2| := abs_sub_le _ _ _
    _ ≤ (a * b)⁻¹ * h +
        (|N⁻¹ * ∑ p, density a b (z p) -
          N⁻¹ * ∑ p : GridPairs.Grid L, density a b (dot a b (sample L p))| +
        |N⁻¹ * ∑ p : GridPairs.Grid L, density a b (dot a b (sample L p)) -
          ∫ t, density a b t ^ 2|) :=
      add_le_add hs (abs_sub_le _ _ _)
    _ ≤ (a * b)⁻¹ * h + (τ / (a * b) + ((a * b)⁻¹ * 3) / (L : ℝ)) := by
      apply add_le_add (le_refl _)
      apply add_le_add hj
      rw [hav]
      simpa using hg
    _ = _ := by ring

/-- Uniform averaged cross-term error. No density-law or quadrature premise is required. -/
theorem crossTerm_error {L : ℕ} (hL : 0 < L) {δ h τ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h)
    (η : GridPairs.Grid L → ℝ) (hη : ∀ p, |η p| ≤ τ) :
    |crossTerm L δ h η -
      ∫ a : ℝ × ℝ, ∫ t, density (1 - δ + a.1) (1 + a.2) t ^ 2
        ∂volume ∂parameterMeasure δ| ≤ (h + τ + 3 / (L : ℝ)) / (1 - δ) := by
  letI := parameterMeasure_probability hδ
  have hτ : 0 ≤ τ := (abs_nonneg (η (⟨0, hL⟩, ⟨0, hL⟩))).trans (hη _)
  have hC : 0 ≤ h + τ + 3 / (L : ℝ) := by positivity
  unfold crossTerm
  rw [← integral_sub (integrable_cross_outer hL hδ hδ1 hh η)
    (integrable_reference_outer hδ hδ1), ← Real.norm_eq_abs]
  have he : ∀ᵐ a ∂parameterMeasure δ,
      ‖(∫ t, smoothed (centers L δ η a) h t * density (1 - δ + a.1) (1 + a.2) t) -
        ∫ t, density (1 - δ + a.1) (1 + a.2) t ^ 2‖ ≤
          (h + τ + 3 / (L : ℝ)) / (1 - δ) := by
    filter_upwards [ProjectionContinuumLimit.ae_parameter_support hδ] with a ha
    have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
    have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
    have hprod : 1 - δ ≤ (1 - δ + a.1) * (1 + a.2) := by
      nlinarith [ha.1.1, ha.2.1, mul_nonneg hα.le ha.2.1]
    rw [Real.norm_eq_abs]
    have hs := section_error hL hα hβ (by linarith [ha.1.2])
      (by linarith [ha.2.2]) hh η hη
    change |(∫ t, smoothed (centers L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) -
      ∫ t, density (1 - δ + a.1) (1 + a.2) t ^ 2| ≤ _ at hs
    exact hs.trans (div_le_div_of_nonneg_left hC (by linarith) hprod)
  simpa using norm_integral_le_of_norm_le_const he

end DistanceCounts.ProjectionCrossTerm
end

/-! Expected Lebesgue L² convergence of the actual perturbed grid projection. -/

noncomputable section

namespace DistanceCounts.MesoscopicProjection

open Filter MeasureTheory Set
open ParameterKernel EmpiricalEnergy EmpiricalPairKernel ProjectionDensity
open ProjectionContinuumLimit
open scoped Topology

def squareError (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ t : ℝ, (smoothed (center L δ η a) h t -
    density (1 - δ + a.1) (1 + a.2) t) ^ 2

def expectedSquareError (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) : ℝ :=
  ∫ a, squareError L δ h η a ∂parameterMeasure δ

theorem squareError_nonneg (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) (a : ℝ × ℝ) :
    0 ≤ squareError L δ h η a := integral_nonneg fun _ => sq_nonneg _


theorem measurable_smoothed_joint (L : ℕ) (δ h : ℝ) (η : GridPairs.Grid L → ℝ) :
    Measurable (fun x : (ℝ × ℝ) × ℝ => smoothed (center L δ η x.1) h x.2) := by
  unfold smoothed
  apply Measurable.mul measurable_const
  apply Finset.measurable_sum
  intro p hp
  apply (measurable_box h).comp
  unfold EmpiricalPairKernel.center projection
  fun_prop

theorem self_energy_le {L : ℕ} (hL : 0 < L) {h : ℝ} (hh : 0 < h)
    (z : GridPairs.Grid L → ℝ) : (∫ t, smoothed z h t ^ 2) ≤ 1 / h := by
  let N : ℝ := Fintype.card (GridPairs.Grid L)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hN : N ≠ 0 := by
    dsimp [N]
    simp only [GridPairs.Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    positivity
  rw [integral_smoothed_sq z hh]
  calc
    _ ≤ N⁻¹ ^ 2 * ∑ i : GridPairs.Grid L, ∑ j : GridPairs.Grid L, (1 / h) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [one_div] using kernel_le hh (z i - z j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N⁻¹ ^ 2 * (N * (N * (1 / h))) = 1 / h
      field_simp [hN]
      <;> ring

theorem integrable_self_outer {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (η : GridPairs.Grid L → ℝ) :
    Integrable (fun a => ∫ t, smoothed (center L δ η a) h t ^ 2) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  have hm : Measurable (fun a : ℝ × ℝ =>
      ∫ t : ℝ, smoothed (center L δ η a) h t ^ 2) :=
    ((measurable_smoothed_joint L δ h η).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  apply Integrable.of_bound (μ := parameterMeasure δ) hm.aestronglyMeasurable (1 / h)
  apply ae_of_all
  intro a
  change ‖(∫ t : ℝ, smoothed (center L δ η a) h t ^ 2)‖ ≤ 1 / h
  have hn : 0 ≤ (∫ t : ℝ, smoothed (center L δ η a) h t ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  calc
    _ = ∫ t : ℝ, smoothed (center L δ η a) h t ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
    _ ≤ _ := self_energy_le hL hh _

theorem ae_squareError_eq {L : ℕ} {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hh : 0 < h) (η : GridPairs.Grid L → ℝ) :
    ∀ᵐ a ∂parameterMeasure δ, squareError L δ h η a =
      (∫ t, smoothed (center L δ η a) h t ^ 2) -
      2 * (∫ t, smoothed (center L δ η a) h t *
        density (1 - δ + a.1) (1 + a.2) t) + referenceEnergy δ a := by
  filter_upwards [ae_parameter_support hδ] with a ha
  have hα : 0 < 1 - δ + a.1 := by linarith [ha.1.1]
  have hβ : 0 < 1 + a.2 := by linarith [ha.2.1]
  have hs := integrable_smoothed_sq (center L δ η a) h
  have hc : Integrable (fun t => smoothed (center L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) :=
    ProjectionCrossTerm.integrable_cross_section L δ hh η a
  have hf := ContinuumEnergy.integrable_density_sq hα hβ
  unfold squareError referenceEnergy
  calc
    _ = ∫ t, (smoothed (center L δ η a) h t ^ 2 -
        2 * (smoothed (center L δ η a) h t * density (1 - δ + a.1) (1 + a.2) t) +
        density (1 - δ + a.1) (1 + a.2) t ^ 2) := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    _ = _ := by
      rw [← integral_const_mul (2 : ℝ), ← integral_sub hs (hc.const_mul 2)]
      exact integral_add (hs.sub (hc.const_mul 2)) hf

theorem integrable_squareError {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (η : GridPairs.Grid L → ℝ) :
    Integrable (squareError L δ h η) (parameterMeasure δ) := by
  have hs := integrable_self_outer hL hδ hh η
  have hc : Integrable (fun a => ∫ t, smoothed (center L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) (parameterMeasure δ) :=
    ProjectionCrossTerm.integrable_cross_outer hL hδ hδ1 hh η
  have hf := integrable_referenceEnergy hδ hδ1
  exact ((hs.sub (hc.const_mul 2)).add hf).congr
    (Filter.EventuallyEq.symm (ae_squareError_eq hδ hδ1 hh η))

theorem expectedSquareError_eq {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (η : GridPairs.Grid L → ℝ) :
    expectedSquareError L δ h η = energy L δ h η -
      2 * ProjectionCrossTerm.crossTerm L δ h η +
      ∫ a, referenceEnergy δ a ∂parameterMeasure δ := by
  have hs := integrable_self_outer hL hδ hh η
  have hc : Integrable (fun a => ∫ t, smoothed (center L δ η a) h t *
      density (1 - δ + a.1) (1 + a.2) t) (parameterMeasure δ) :=
    ProjectionCrossTerm.integrable_cross_outer hL hδ hδ1 hh η
  have hf := integrable_referenceEnergy hδ hδ1
  unfold expectedSquareError
  rw [integral_congr_ae (ae_squareError_eq hδ hδ1 hh η),
    energy_eq_integral_smoothed_sq L hh η]
  unfold ProjectionCrossTerm.crossTerm
  rw [show ProjectionCrossTerm.centers L δ η = EmpiricalPairKernel.center L δ η from rfl]
  rw [← integral_const_mul (2 : ℝ), ← integral_sub hs (hc.const_mul 2)]
  exact integral_add (hs.sub (hc.const_mul 2)) hf

theorem tendsto_crossTerm {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {h τ : ℕ → ℝ} (η : (L : ℕ) → GridPairs.Grid L → ℝ)
    (hh : ∀ᶠ L in atTop, 0 < h L) (hh0 : Tendsto h atTop (𝓝 0))
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hη : ∀ᶠ L in atTop, ∀ p, |η L p| ≤ τ L) :
    Tendsto (fun L => ProjectionCrossTerm.crossTerm L δ (h L) (η L)) atTop
      (𝓝 (∫ a, referenceEnergy δ a ∂parameterMeasure δ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hi : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun L => (h L + τ L + 3 / (L : ℝ)) / (1 - δ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, zero_add] using
      ((hh0.add hτ0).add (hi.const_mul 3)).div_const (1 - δ)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [hh, hη, eventually_gt_atTop 0] with L hLh hLη hL
  simpa only [Real.norm_eq_abs, referenceEnergy] using
    ProjectionCrossTerm.crossTerm_error hL hδ hδ1 hLh (η L) hLη

/-- Actual expected squared error tends to zero at every mesoscopic bandwidth. -/
theorem tendsto_expectedSquareError {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {h τ : ℕ → ℝ} (η : (L : ℕ) → GridPairs.Grid L → ℝ)
    (hh : ∀ᶠ L in atTop, 0 < h L) (hh0 : Tendsto h atTop (𝓝 0))
    (hg : Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * h L) atTop atTop)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (hη : ∀ᶠ L in atTop, ∀ p, |η L p| ≤ τ L) :
    Tendsto (fun L => expectedSquareError L δ (h L) (η L)) atTop (𝓝 0) := by
  have hs := MesoscopicEnergy.tendsto_energy_reference hδ hδ1 η hh hh0 hg hτ0 hη
  have hc := tendsto_crossTerm hδ hδ1 η hh hh0 hτ0 hη
  have hf : Tendsto (fun _ : ℕ => ∫ a, referenceEnergy δ a ∂parameterMeasure δ)
      atTop (𝓝 (∫ a, referenceEnergy δ a ∂parameterMeasure δ)) := tendsto_const_nhds
  have hsum := (hs.sub (hc.const_mul 2)).add hf
  have hz : (∫ a, referenceEnergy δ a ∂parameterMeasure δ) -
      2 * (∫ a, referenceEnergy δ a ∂parameterMeasure δ) +
      (∫ a, referenceEnergy δ a ∂parameterMeasure δ) = 0 := by ring
  rw [hz] at hsum
  apply hsum.congr'
  filter_upwards [hh, eventually_gt_atTop 0] with L hLh hL
  exact (expectedSquareError_eq hL hδ hδ1 hLh (η L)).symm

end DistanceCounts.MesoscopicProjection
end

/-! Parameter-independent perturbations determined by the original pinned counts. -/

noncomputable section

namespace DistanceCounts.FineData

/-- The actual residual from the assigned coarse degree. -/
def error {K L : ℕ} (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (i : Fin K × GridPairs.Grid L) : ℝ :=
  (Z0 i : ℝ) - (D i.1 : ℝ) * (L : ℝ) ^ 2

/-- Include the exact integer-jitter unit-cell shift, which is deterministic as well. -/
def perturbation {K L : ℕ} (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (H : ℕ) (b : Fin K) (p : GridPairs.Grid L) : ℝ :=
  error D Z0 (b, p) / (L : ℝ) ^ 2 - (H : ℝ) / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2

theorem decomposition {K L : ℕ} (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (i : Fin K × GridPairs.Grid L) :
    (Z0 i : ℝ) = (D i.1 : ℝ) * (L : ℝ) ^ 2 + error D Z0 i := by
  unfold error
  ring

end DistanceCounts.FineData
end

noncomputable section
open Filter
open scoped Topology

namespace DistanceCounts.ConstructionScales

/-- The schedules are literal floors, including at the early scales where they vanish. -/
def N (K L : ℕ) : ℕ := K * L ^ 2
def H (L : ℕ) : ℕ := ⌊Real.sqrt (L : ℝ)⌋₊
def B (K L : ℕ) : ℕ := ⌊Real.sqrt (Real.log (N K L : ℝ))⌋₊
def ell (K L : ℕ) : ℕ := ⌊Real.log (N K L : ℝ) / (2 * Real.log 2)⌋₊
def h (L : ℕ) : ℝ := (H L : ℝ) / (L : ℝ) ^ 2
def E (L : ℕ) : ℝ := (L : ℝ) ^ (1 / 10 : ℝ)

private lemma tendsto_L : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private lemma eventually_L_pos : ∀ᶠ L : ℕ in atTop, (0 : ℝ) < L :=
  tendsto_L.eventually (eventually_gt_atTop 0)

lemma tendsto_N {K : ℕ} (hK : 0 < K) :
    Tendsto (fun L : ℕ => (N K L : ℝ)) atTop atTop := by
  simpa [N] using ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_L).const_mul_atTop
    (show (0 : ℝ) < K by exact_mod_cast hK)

lemma tendsto_logN {K : ℕ} (hK : 0 < K) :
    Tendsto (fun L : ℕ => Real.log (N K L : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_N hK)

private lemma tendsto_sqrtL :
    Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) atTop atTop := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_L

private lemma tendsto_sqrtLogN {K : ℕ} (hK : 0 < K) :
    Tendsto (fun L : ℕ => Real.sqrt (Real.log (N K L : ℝ))) atTop atTop := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_logN hK)


private lemma tendsto_ellReal {K : ℕ} (hK : 0 < K) :
    Tendsto (fun L : ℕ => Real.log (N K L : ℝ) / (2 * Real.log 2))
      atTop atTop :=
  (tendsto_logN hK).atTop_div_const (by positivity)

lemma tendsto_H : Tendsto H atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_sqrtL

lemma tendsto_B {K : ℕ} (hK : 0 < K) : Tendsto (B K) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrtLogN hK)

lemma tendsto_ell {K : ℕ} (hK : 0 < K) : Tendsto (ell K) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_ellReal hK)

lemma eventually_pos {K : ℕ} (hK : 0 < K) :
    ∀ᶠ L : ℕ in atTop, 0 < H L ∧ 0 < B K L ∧ 0 < ell K L := by
  filter_upwards [tendsto_H.eventually (eventually_gt_atTop 0),
    (tendsto_B hK).eventually (eventually_gt_atTop 0),
    (tendsto_ell hK).eventually (eventually_gt_atTop 0)] with L hH hB he
  exact ⟨hH, hB, he⟩

lemma tendsto_H_div_sqrt :
    Tendsto (fun L : ℕ => (H L : ℝ) / Real.sqrt L) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp tendsto_sqrtL

private lemma tendsto_rpow_ratio (a b : ℝ) (hab : a < b) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ a / (L : ℝ) ^ b) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_L
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  change (L : ℝ) ^ (-(b - a)) = (L : ℝ) ^ a / (L : ℝ) ^ b
  rw [show -(b - a) = a - b by ring, Real.rpow_sub hL]

lemma tendsto_H_div_L :
    Tendsto (fun L : ℕ => (H L : ℝ) / L) atTop (𝓝 0) := by
  have ht := tendsto_H_div_sqrt.mul (tendsto_rpow_ratio (1 / 2) 1 (by norm_num))
  simp only [mul_zero, Real.rpow_one] at ht
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  rw [← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr hL]

lemma tendsto_h : Tendsto h atTop (𝓝 0) := by
  have ht := tendsto_H_div_L.mul (tendsto_L.inv_tendsto_atTop)
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  change (H L : ℝ) / (L : ℝ) * (L : ℝ)⁻¹ =
    (H L : ℝ) / (L : ℝ) ^ 2
  field_simp

lemma tendsto_square_mul_h :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * h L) atTop atTop := by
  apply (tendsto_natCast_atTop_atTop.comp tendsto_H).congr'
  filter_upwards [eventually_L_pos] with L hL
  dsimp [h]
  field_simp

lemma tendsto_E_div_sqrt :
    Tendsto (fun L : ℕ => E L / Real.sqrt L) atTop (𝓝 0) := by
  simpa [E, Real.sqrt_eq_rpow] using tendsto_rpow_ratio (1 / 10) (1 / 2) (by norm_num)

lemma tendsto_discrepancy_div_H :
    Tendsto (fun L : ℕ => (2 * E L + 1) / (H L : ℝ)) atTop (𝓝 0) := by
  have ht := ((tendsto_E_div_sqrt.const_mul 2).add
    tendsto_sqrtL.inv_tendsto_atTop).div tendsto_H_div_sqrt one_ne_zero
  simp only [mul_zero, add_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  change (2 * (E L / Real.sqrt (L : ℝ)) + (Real.sqrt (L : ℝ))⁻¹) /
    ((H L : ℝ) / Real.sqrt (L : ℝ)) = (2 * E L + 1) / (H L : ℝ)
  field_simp [Real.sqrt_ne_zero'.mpr hL]
  <;> ring


private lemma logN_eq {K L : ℕ} (hK : 0 < K) (hL : (0 : ℝ) < L) :
    Real.log (N K L : ℝ) = Real.log (K : ℝ) + 2 * Real.log L := by
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [N, Real.log_mul hKr (pow_ne_zero _ hL.ne'), Real.log_pow]

lemma tendsto_logN_div_rpow {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℕ => Real.log (N K L : ℝ) / (L : ℝ) ^ r)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun L : ℕ => Real.log (L : ℝ) / (L : ℝ) ^ r)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_L
  have hconst := (tendsto_const_nhds (x := Real.log (K : ℝ))).div_atTop
    ((tendsto_rpow_atTop hr).comp tendsto_L)
  have ht := hconst.add (hlog.const_mul 2)
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  change Real.log (K : ℝ) / (L : ℝ) ^ r +
    2 * (Real.log (L : ℝ) / (L : ℝ) ^ r) =
      Real.log (N K L : ℝ) / (L : ℝ) ^ r
  rw [logN_eq hK hL]
  ring

lemma eventually_B_le_logN {K : ℕ} (hK : 0 < K) :
    ∀ᶠ L : ℕ in atTop, (B K L : ℝ) ≤ Real.log (N K L : ℝ) := by
  filter_upwards [(tendsto_logN hK).eventually (eventually_ge_atTop 1)] with L hL
  apply (Nat.floor_le (Real.sqrt_nonneg _)).trans
  have hs := Real.sq_sqrt (show 0 ≤ Real.log (N K L : ℝ) by linarith)
  have hp := Real.sqrt_nonneg (Real.log (N K L : ℝ))
  nlinarith

lemma tendsto_B_div_rpow {K : ℕ} (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℕ => (B K L : ℝ) / (L : ℝ) ^ r) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun L => by positivity))
    ((eventually_B_le_logN hK).mono (fun L hL =>
      div_le_div_of_nonneg_right hL (Real.rpow_nonneg (Nat.cast_nonneg L) r)))
    (tendsto_logN_div_rpow hK hr)


lemma tendsto_rowMoment {K : ℕ} (hK : 0 < K) :
    Tendsto (fun L : ℕ => (K : ℝ) * (B K L + 4 * E L + 2) *
      (1 + Real.log L) / L) atTop (𝓝 0) := by
  have hb : Tendsto (fun L : ℕ => (B K L : ℝ) / Real.sqrt L) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_B_div_rpow hK (by norm_num : (0 : ℝ) < 1 / 2)
  have hl : Tendsto (fun L : ℕ => Real.log L / Real.sqrt L) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_L
  have ht := ((hb.add (tendsto_E_div_sqrt.const_mul 4)).add
    (tendsto_sqrtL.inv_tendsto_atTop.const_mul 2)).mul
    (tendsto_sqrtL.inv_tendsto_atTop.add hl) |>.const_mul (K : ℝ)
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_L_pos] with L hL
  have hs := Real.sq_sqrt hL.le
  have hs0 := (Real.sqrt_pos.mpr hL).ne'
  change (K : ℝ) *
    (((B K L : ℝ) / Real.sqrt (L : ℝ) + 4 * (E L / Real.sqrt (L : ℝ)) +
      2 * (Real.sqrt (L : ℝ))⁻¹) *
      ((Real.sqrt (L : ℝ))⁻¹ + Real.log (L : ℝ) / Real.sqrt (L : ℝ))) =
    (K : ℝ) * ((B K L : ℝ) + 4 * E L + 2) * (1 + Real.log (L : ℝ)) / (L : ℝ)
  calc
    _ = (K : ℝ) * ((B K L : ℝ) + 4 * E L + 2) * (1 + Real.log (L : ℝ)) /
        Real.sqrt (L : ℝ) ^ 2 := by
      field_simp [hs0]
      <;> ring
    _ = _ := by rw [hs]


end DistanceCounts.ConstructionScales
end

noncomputable section

namespace DistanceCounts.SkewParameters
open Set MeasureTheory
def alpha (δ : ℝ) (a : ℝ × ℝ) : ℝ := 1 - δ + a.1
def beta (a : ℝ × ℝ) : ℝ := 1 + a.2
def good (δ : ℝ) (_L : ℕ) (E : ℝ) : Set (ℝ × ℝ) :=
  {a | a ∈ Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1 ∧ 1 ≤ E}
theorem measurableSet_good (δ : ℝ) (L : ℕ) (E : ℝ) : MeasurableSet (good δ L E) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter (MeasurableSet.const _)
end DistanceCounts.SkewParameters
end

/-! Finite-bin covariance bounds for measurable independent integer-valued group jitters. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DistanceCounts
namespace JitterVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The real-valued indicator that an integer random variable occupies a bin. -/
def binIndicator (W : Ω → ℤ) (j : ℤ) (ω : Ω) : ℝ :=
  if W ω = j then 1 else 0

lemma binIndicator_measurable {W : Ω → ℤ} (hW : Measurable W) (j : ℤ) :
    Measurable (binIndicator W j) :=
  (measurable_of_countable (fun z : ℤ => if z = j then (1 : ℝ) else 0)).comp hW

lemma binIndicator_nonneg (W : Ω → ℤ) (j : ℤ) (ω : Ω) :
    0 ≤ binIndicator W j ω := by
  unfold binIndicator
  split_ifs <;> norm_num

lemma binIndicator_le_one (W : Ω → ℤ) (j : ℤ) (ω : Ω) :
    binIndicator W j ω ≤ 1 := by
  unfold binIndicator
  split_ifs <;> norm_num

lemma binIndicator_memLp [IsFiniteMeasure μ] {W : Ω → ℤ}
    (hW : Measurable W) (j : ℤ) : MemLp (binIndicator W j) 2 μ := by
  exact memLp_of_bounded
    (Filter.Eventually.of_forall fun ω =>
      ⟨binIndicator_nonneg W j ω, binIndicator_le_one W j ω⟩)
    (binIndicator_measurable hW j).aestronglyMeasurable 2


/-- A pin contributes to at most one of the finitely many bins. -/
lemma sum_binIndicator_le_one (W : Ω → ℤ) (J : Finset ℤ) (ω : Ω) :
    (∑ j ∈ J, binIndicator W j ω) ≤ 1 := by
  classical
  simp only [binIndicator, Finset.sum_ite_eq]
  split_ifs <;> norm_num

/-- The sum of same-bin joint probabilities of any two pins is at most one. -/
lemma sum_joint_le_one [IsProbabilityMeasure μ] {U V : Ω → ℤ}
    (hU : Measurable U) (hV : Measurable V) (J : Finset ℤ) :
    (∑ j ∈ J, ∫ ω, binIndicator U j ω * binIndicator V j ω ∂μ) ≤ 1 := by
  have hint j : Integrable (fun ω => binIndicator U j ω * binIndicator V j ω) μ :=
    (binIndicator_memLp hU j).integrable_mul (binIndicator_memLp hV j)
  rw [← integral_finsetSum J (fun j _ => hint j)]
  calc
    (∫ ω, ∑ j ∈ J, binIndicator U j ω * binIndicator V j ω ∂μ)
        ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum J (fun j _ => hint j)) (integrable_const 1)
      intro ω
      calc
        (∑ j ∈ J, binIndicator U j ω * binIndicator V j ω)
            ≤ ∑ j ∈ J, binIndicator U j ω := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_of_le_one_right (binIndicator_nonneg U j ω)
            (binIndicator_le_one V j ω)
        _ ≤ 1 := sum_binIndicator_le_one U J ω
    _ = 1 := by simp

lemma covariance_binIndicator_le_joint [IsProbabilityMeasure μ] {U V : Ω → ℤ}
    (hU : Measurable U) (hV : Measurable V) (j : ℤ) :
    covariance (binIndicator U j) (binIndicator V j) μ ≤
      ∫ ω, binIndicator U j ω * binIndicator V j ω ∂μ := by
  rw [covariance_eq_sub (binIndicator_memLp hU j) (binIndicator_memLp hV j)]
  exact sub_le_self _ (mul_nonneg
    (integral_nonneg (binIndicator_nonneg U j))
    (integral_nonneg (binIndicator_nonneg V j)))

lemma sum_covariance_le_one [IsProbabilityMeasure μ] {U V : Ω → ℤ}
    (hU : Measurable U) (hV : Measurable V) (J : Finset ℤ) :
    (∑ j ∈ J, covariance (binIndicator U j) (binIndicator V j) μ) ≤ 1 :=
  (Finset.sum_le_sum fun j _ => covariance_binIndicator_le_joint hU hV j).trans
    (sum_joint_le_one hU hV J)


lemma covariance_binIndicator_nonpos [IsProbabilityMeasure μ] {U V : Ω → ℤ}
    (hU : Measurable U) (hV : Measurable V) (hdisjoint : ∀ ω, U ω ≠ V ω) (j : ℤ) :
    covariance (binIndicator U j) (binIndicator V j) μ ≤ 0 := by
  have hz : (fun ω => binIndicator U j ω * binIndicator V j ω) = 0 := by
    funext ω
    have := hdisjoint ω
    simp only [binIndicator, Pi.zero_apply]
    split_ifs <;> simp_all
  have h := covariance_binIndicator_le_joint (μ := μ) hU hV j
  rw [hz] at h
  change covariance (binIndicator U j) (binIndicator V j) μ ≤ ∫ _ω, (0 : ℝ) ∂μ at h
  simpa only [integral_zero] using h

lemma covariance_binIndicator_indep [IsProbabilityMeasure μ] {U V : Ω → ℤ}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V μ) (j : ℤ) :
    covariance (binIndicator U j) (binIndicator V j) μ = 0 := by
  have hind' : IndepFun (binIndicator U j) (binIndicator V j) μ :=
    hind.comp
      (measurable_of_countable (fun z : ℤ => if z = j then (1 : ℝ) else 0))
      (measurable_of_countable (fun z : ℤ => if z = j then (1 : ℝ) else 0))
  exact hind'.covariance_eq_zero (binIndicator_memLp hU j) (binIndicator_memLp hV j)

/-- Real occupancy of bin `j` by all pins. -/
def occupancy {M : ℕ} (W : Fin M → Ω → ℤ) (j : ℤ) (ω : Ω) : ℝ :=
  ∑ i, binIndicator (W i) j ω

lemma occupancy_memLp [IsFiniteMeasure μ] {M : ℕ} {W : Fin M → Ω → ℤ}
    (hW : ∀ i, Measurable (W i)) (j : ℤ) : MemLp (occupancy W j) 2 μ :=
  memLp_finsetSum Finset.univ (fun i _ => binIndicator_memLp (hW i) j)

/-- Abstract finite-bin covariance bound. `near` is only required to contain
all same-group pairs which can occupy a bin together; independence is genuine
independence of the bin-valued random variables for different groups. -/
theorem finite_bin_variance_bound [IsProbabilityMeasure μ]
    {M : ℕ} {G : Type*} [DecidableEq G] (g : Fin M → G)
    (W : Fin M → Ω → ℤ) (hW : ∀ i, Measurable (W i))
    (near : Fin M → Fin M → Prop) [DecidableRel near]
    (hind : ∀ i k, g i ≠ g k → IndepFun (W i) (W k) μ)
    (hfar : ∀ i k, g i = g k → ¬ near i k → ∀ ω, W i ω ≠ W k ω)
    (J : Finset ℤ) :
    (∑ j ∈ J, variance (occupancy W j) μ) ≤ (M : ℝ) +
      ((Finset.univ.filter (fun p : Fin M × Fin M =>
        p.1 ≠ p.2 ∧ g p.1 = g p.2 ∧ near p.1 p.2)).card : ℝ) := by
  classical
  have hpair (i k : Fin M) :
      (∑ j ∈ J, covariance (binIndicator (W i) j) (binIndicator (W k) j) μ) ≤
        (if i = k then (1 : ℝ) else 0) +
        (if i ≠ k ∧ g i = g k ∧ near i k then (1 : ℝ) else 0) := by
    by_cases hik : i = k
    · simpa [hik] using sum_covariance_le_one (μ := μ) (hW i) (hW k) J
    by_cases hg : g i = g k
    · by_cases hn : near i k
      · simpa [hik, hg, hn] using sum_covariance_le_one (μ := μ) (hW i) (hW k) J
      · simp only [hik, hg, hn, not_false_eq_true, true_and, and_false,
          if_false, zero_add]
        exact Finset.sum_nonpos fun j _ =>
          covariance_binIndicator_nonpos (hW i) (hW k) (hfar i k hg hn) j
    · simp only [hik, hg, not_false_eq_true, true_and, false_and, and_false, if_false, zero_add]
      exact le_of_eq (Finset.sum_eq_zero fun j _ =>
        covariance_binIndicator_indep (hW i) (hW k) (hind i k hg) j)
  have hexpand (j : ℤ) : variance (occupancy W j) μ =
      ∑ i, ∑ k, covariance (binIndicator (W i) j) (binIndicator (W k) j) μ := by
    rw [← covariance_self (occupancy_memLp hW j).aestronglyMeasurable.aemeasurable]
    exact covariance_fun_sum_fun_sum
      (fun i => binIndicator_memLp (hW i) j) (fun i => binIndicator_memLp (hW i) j)
  calc
    (∑ j ∈ J, variance (occupancy W j) μ)
        = ∑ i, ∑ k, ∑ j ∈ J,
            covariance (binIndicator (W i) j) (binIndicator (W k) j) μ := by
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin M, ∑ k : Fin M,
        ((if i = k then (1 : ℝ) else 0) +
        (if i ≠ k ∧ g i = g k ∧ near i k then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpair i k
    _ = (M : ℝ) +
        ((Finset.univ.filter (fun p : Fin M × Fin M =>
          p.1 ≠ p.2 ∧ g p.1 = g p.2 ∧ near p.1 p.2)).card : ℝ) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [← Fintype.sum_prod_type']
        simp

/-- Equal Euclidean-division bins force integer separation strictly below the width. -/
lemma abs_sub_lt_of_ediv_eq {a b B : ℤ} (hB : 0 < B) (h : a / B = b / B) :
    |a - b| < B := by
  have ha := Int.emod_add_mul_ediv a B
  have hb := Int.emod_add_mul_ediv b B
  have ha0 := Int.emod_nonneg a hB.ne'
  have hb0 := Int.emod_nonneg b hB.ne'
  have haB := Int.emod_lt_of_pos a hB
  have hbB := Int.emod_lt_of_pos b hB
  rw [h] at ha
  rw [abs_lt]
  constructor <;> omega

/-- The jittered level `Z i - q (g i)` is assigned its integer bin. -/
def jitterBin {M : ℕ} {G : Type*} (Z : Fin M → ℤ) (g : Fin M → G)
    (q : G → Ω → ℤ) (B : ℤ) (i : Fin M) (ω : Ω) : ℤ :=
  (Z i - q (g i) ω) / B

/-- The exact finite form of Proof.md (26), with ordered distinct near pairs.
No distributional assumption beyond measurable independent group jitters is needed. -/
theorem jitter_variance_bound [IsProbabilityMeasure μ]
    {M : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (Z : Fin M → ℤ) (g : Fin M → G) (q : G → Ω → ℤ)
    (hq : ∀ a, Measurable (q a)) (hind : iIndepFun q μ)
    (B : ℤ) (hB : 0 < B) (J : Finset ℤ) :
    (∑ j ∈ J, variance (occupancy (jitterBin Z g q B) j) μ) ≤ (M : ℝ) +
      ((Finset.univ.filter (fun p : Fin M × Fin M =>
        p.1 ≠ p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)).card : ℝ) := by
  apply finite_bin_variance_bound g (jitterBin Z g q B)
    (fun i => (measurable_of_countable (fun z : ℤ => (Z i - z) / B)).comp (hq (g i)))
    (fun i k => |Z i - Z k| < B)
  · intro i k hik
    exact (hind.indepFun hik).comp
      (measurable_of_countable (fun z : ℤ => (Z i - z) / B))
      (measurable_of_countable (fun z : ℤ => (Z k - z) / B))
  · intro i k hg hn ω heq
    apply hn
    have h := abs_sub_lt_of_ediv_eq hB heq
    simpa only [hg, sub_sub_sub_cancel_right] using h

/-- Unordered pairs are represented canonically by increasing pin indices. -/
theorem ordered_near_count_eq_twice_unordered {M : ℕ} {G : Type*} [DecidableEq G]
    (Z : Fin M → ℤ) (g : Fin M → G) (B : ℤ) :
    (Finset.univ.filter (fun p : Fin M × Fin M =>
      p.1 ≠ p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)).card =
    2 * (Finset.univ.filter (fun p : Fin M × Fin M =>
      p.1 < p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)).card := by
  classical
  let u := Finset.univ.filter (fun p : Fin M × Fin M =>
    p.1 < p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)
  let v := Finset.univ.filter (fun p : Fin M × Fin M =>
    p.2 < p.1 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)
  have hdisj : Disjoint u v := by
    simp only [u, v, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp hq
    exact (lt_asymm hp.1 hq.1)
  have hunion : u ∪ v = Finset.univ.filter (fun p : Fin M × Fin M =>
      p.1 ≠ p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B) := by
    ext p
    simp only [u, v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact ⟨ne_of_lt h.1, h.2⟩
      · exact ⟨ne_of_gt h.1, h.2⟩
    · intro h
      rcases lt_or_gt_of_ne h.1 with hlt | hgt
      · exact Or.inl ⟨hlt, h.2⟩
      · exact Or.inr ⟨hgt, h.2⟩
  have hcard : u.card = v.card := by
    apply Finset.card_equiv (Equiv.prodComm (Fin M) (Fin M))
    intro p
    simp only [u, v, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.prodComm_apply]
    dsimp only [Prod.swap]
    rw [abs_sub_comm (Z p.2) (Z p.1)]
    exact and_congr_right fun _ => and_congr_left fun _ => eq_comm
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard]
  change u.card + u.card = 2 * u.card
  omega

/-- Equation (26) with the document's unordered-pair convention. -/
theorem jitter_variance_bound_unordered [IsProbabilityMeasure μ]
    {M : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (Z : Fin M → ℤ) (g : Fin M → G) (q : G → Ω → ℤ)
    (hq : ∀ a, Measurable (q a)) (hind : iIndepFun q μ)
    (B : ℤ) (hB : 0 < B) (J : Finset ℤ) :
    (∑ j ∈ J, variance (occupancy (jitterBin Z g q B) j) μ) ≤ (M : ℝ) +
      2 * ((Finset.univ.filter (fun p : Fin M × Fin M =>
        p.1 < p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)).card : ℝ) := by
  have h := jitter_variance_bound Z g q hq hind B hB J
  rw [ordered_near_count_eq_twice_unordered Z g B] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end JitterVariance
end DistanceCounts
end

/-! Conditional same-row estimates for actual measurable integer levels.  The good set
and the levels can be dependent.  No construction of either is asserted here. -/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators

namespace DistanceCounts.RowPairAverage

open ProjectionDensity ParameterKernel

abbrev Pin (K L : ℕ) := Fin K × (Fin L × Fin L)

def group {K L : ℕ} (i : Pin K L) : Fin K × Fin L := (i.1, i.2.2)

/-- An honest real indicator of an open affine strip. -/
def stripIndicator (R : ℝ) : ℝ → ℝ := (Ioo (-R) R).indicator (fun _ => 1)

lemma stripIndicator_measurable (R : ℝ) : Measurable (stripIndicator R) :=
  measurable_const.indicator measurableSet_Ioo

lemma stripIndicator_bounds (R t : ℝ) :
    0 ≤ stripIndicator R t ∧ stripIndicator R t ≤ 1 := by
  simp only [stripIndicator, Set.indicator]
  split_ifs <;> norm_num

lemma stripIndicator_integrable (R : ℝ) : Integrable (stripIndicator R) :=
  (integrableOn_const (by simp : volume (Ioo (-R) R) ≠ ⊤)).integrable_indicator
    measurableSet_Ioo

lemma integral_stripIndicator {R : ℝ} (hR : 0 ≤ R) :
    (∫ t, stripIndicator R t) = 2 * R := by
  have hwidth : R - -R = 2 * R := by ring
  have hwidth_nonneg : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  simp [stripIndicator, integral_indicator_const, Real.volume_real_Ioo,
    hwidth, max_eq_left hwidth_nonneg, smul_eq_mul]

/-- The normalized Lebesgue probability bound, for either sign of the slope.
The second parameter is integrated out, not treated as an independent good event. -/
theorem integral_affine_strip_le {δ R u : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hu : u ≠ 0) (c : ℝ) :
    (∫ a, stripIndicator R (c + u * a.1) ∂parameterMeasure δ) ≤
      2 * R / (δ * |u|) := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  letI := parameterMeasure_probability hδ
  have hm : Measurable (fun a : ℝ × ℝ => stripIndicator R (c + u * a.1)) :=
    (stripIndicator_measurable R).comp (by fun_prop)
  have hi : Integrable (fun a : ℝ × ℝ => stripIndicator R (c + u * a.1))
      (parameterMeasure δ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (stripIndicator_bounds _ _).1]
      exact (stripIndicator_bounds _ _).2)
  rw [parameterMeasure, integral_prod _ hi]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_uniform_affine hδ hu c]
  let w := δ * |u|
  let d := c + min (δ * u) 0
  have hw : 0 < w := mul_pos hδ (abs_pos.mpr hu)
  have ht : Integrable (fun t => stripIndicator R (d + t)) :=
    (stripIndicator_integrable R).comp_add_left d
  have hmt : Measurable (fun t => stripIndicator R (d + t)) :=
    (stripIndicator_measurable R).comp (by fun_prop)
  have hprod : Integrable (fun t => box w t * stripIndicator R (d + t)) :=
    (integrable_box w).mul_bdd hmt.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (stripIndicator_bounds _ _).1]
        exact (stripIndicator_bounds _ _).2)
  calc
    (∫ t, box w t * stripIndicator R (d + t)) ≤
        ∫ t, (1 / w) * stripIndicator R (d + t) :=
      integral_mono hprod (ht.const_mul _) fun t =>
        mul_le_mul_of_nonneg_right (box_le hw t) (stripIndicator_bounds _ _).1
    _ = 2 * R / (δ * |u|) := by
      rw [integral_const_mul, integral_add_left_eq_self, integral_stripIndicator hR]
      dsimp [w]
      ring


/-- Each horizontal displacement is counted at most once for a fixed pin. -/
lemma sum_inverse_row_difference_le (L : ℕ) (x : Fin L) :
    (∑ z : Fin L, |(x.val : ℝ) - z.val|⁻¹) ≤ 2 * (1 + Real.log L) := by
  classical
  let f : Fin L → ℤ := fun z => (z.val : ℤ) - (x.val : ℤ)
  have hf : Function.Injective f := by
    intro z w h
    apply Fin.ext
    have hsub : (z.val : ℤ) - (x.val : ℤ) = (w.val : ℤ) - (x.val : ℤ) := h
    have hval : (z.val : ℤ) = (w.val : ℤ) := by omega
    exact_mod_cast hval
  have hsub : Finset.univ.image f ⊆ Finset.Icc (-(L : ℤ)) L := by
    intro d hd
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd
    have hx := x.isLt
    have hz := z.isLt
    simp only [Finset.mem_Icc, f]
    constructor <;> omega
  have heven : (fun d : ℤ => |(d : ℝ)|⁻¹).Even := by
    intro d
    simp
  have habs (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 :=
    abs_of_nonneg (by positivity)
  calc
    (∑ z : Fin L, |(x.val : ℝ) - z.val|⁻¹) =
        ∑ d ∈ Finset.univ.image f, |(d : ℝ)|⁻¹ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      apply Finset.sum_congr rfl
      intro z _
      simp [f, abs_sub_comm]
    _ ≤ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, |(d : ℝ)|⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 * (harmonic L : ℝ) := by
      rw [Finset.sum_Icc_of_even_eq_range heven, Finset.sum_range_succ']
      simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        nsmul_eq_mul, habs]
    _ ≤ 2 * (1 + Real.log L) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log L) (by norm_num)

/-- The coordinates are `(block,row,x,x')`; the diagonal is explicitly excluded. -/
def nearPairs {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ) (B : ℤ) (a : ℝ × ℝ) :
    Finset (Fin K × (Fin L × (Fin L × Fin L))) := by
  classical
  exact Finset.univ.filter fun p => p.2.2.1 ≠ p.2.2.2 ∧
    |Z (p.1, p.2.2.1, p.2.1) a - Z (p.1, p.2.2.2, p.2.1) a| < B

/-- Actual ordered distinct same-row count, as a real-valued finite cardinality. -/
def count {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ) (B : ℤ) (a : ℝ × ℝ) : ℝ :=
  (nearPairs Z B a).card

private def pairIndicator {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ)
    (B : ℤ) (good : Set (ℝ × ℝ)) (b : Fin K) (y x z : Fin L) :
    (ℝ × ℝ) → ℝ :=
  good.indicator (fun a => if x ≠ z ∧ |Z (b, x, y) a - Z (b, z, y) a| < B
    then 1 else 0)

private lemma pairIndicator_bounds {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ)
    (B : ℤ) (good : Set (ℝ × ℝ)) (b : Fin K) (y x z : Fin L) (a : ℝ × ℝ) :
    0 ≤ pairIndicator Z B good b y x z a ∧ pairIndicator Z B good b y x z a ≤ 1 := by
  classical
  simp only [pairIndicator, Set.indicator]
  split_ifs <;> norm_num

private lemma pairIndicator_measurable {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    (hZ : ∀ i, Measurable (Z i)) (B : ℤ) {good : Set (ℝ × ℝ)}
    (hg : MeasurableSet good) (b : Fin K) (y x z : Fin L) :
    Measurable (pairIndicator Z B good b y x z) := by
  classical
  exact ((measurable_of_countable (fun t : ℤ =>
    if x ≠ z ∧ |t| < B then (1 : ℝ) else 0)).comp
      ((hZ (b, x, y)).sub (hZ (b, z, y)))).indicator hg

private lemma pairIndicator_integrable {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    {δ : ℝ} (hδ : 0 < δ) (hZ : ∀ i, Measurable (Z i)) (B : ℤ)
    {good : Set (ℝ × ℝ)} (hg : MeasurableSet good) (b : Fin K) (y x z : Fin L) :
    Integrable (pairIndicator Z B good b y x z) (parameterMeasure δ) := by
  letI := parameterMeasure_probability hδ
  exact Integrable.of_bound (pairIndicator_measurable hZ B hg b y x z).aestronglyMeasurable
    1 (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pairIndicator_bounds _ _ _ _ _ _ _ _).1]
      exact (pairIndicator_bounds _ _ _ _ _ _ _ _).2)

lemma good_count_eq_sum {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ) (B : ℤ)
    (good : Set (ℝ × ℝ)) (a : ℝ × ℝ) :
    good.indicator (count Z B) a = ∑ b, ∑ y, ∑ x, ∑ z, pairIndicator Z B good b y x z a := by
  classical
  by_cases ha : a ∈ good
  · simp only [Set.indicator_of_mem ha, pairIndicator, count, nearPairs,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Fintype.sum_prod_type]
  · simp [Set.indicator_of_notMem ha, pairIndicator, ha]


lemma integrable_good_count {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    {δ : ℝ} (hδ : 0 < δ) (hZ : ∀ i, Measurable (Z i)) (B : ℤ)
    {good : Set (ℝ × ℝ)} (hg : MeasurableSet good) :
    Integrable (good.indicator (count Z B)) (parameterMeasure δ) := by
  simp_rw [show good.indicator (count Z B) = fun a =>
    ∑ b, ∑ y, ∑ x, ∑ z, pairIndicator Z B good b y x z a from
      funext (good_count_eq_sum Z B good)]
  exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ =>
      pairIndicator_integrable hδ hZ B hg b y x z


/-- The sole structural assumption: a bounded error in differences on a block-row.
The deterministic errors may be arbitrarily large; only their cancellation matters. -/
def RowDifference {K L : ℕ} (Z : Pin K L → (ℝ × ℝ) → ℤ) (e : Pin K L → ℝ)
    (good : Set (ℝ × ℝ)) (δ E : ℝ) : Prop :=
  ∀ a ∈ good, ∀ i j, group i = group j →
    |((Z i a - Z j a : ℤ) : ℝ) -
      ((1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j))| ≤ 2 * E

/-- Actual near levels on the good event imply a real affine strip. -/
theorem near_implies_affine_strip {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    {e : Pin K L → ℝ} {good : Set (ℝ × ℝ)} {δ E : ℝ} {B : ℤ}
    (hrow : RowDifference Z e good δ E) {a : ℝ × ℝ} (ha : a ∈ good)
    {i j : Pin K L} (hg : group i = group j) (hn : |Z i a - Z j a| < B) :
    |(1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j)| <
      (B : ℝ) + 2 * E := by
  have h := hrow a ha i j hg
  have hn' : |((Z i a - Z j a : ℤ) : ℝ)| < (B : ℝ) := by exact_mod_cast hn
  have ht := abs_add_le ((Z i a - Z j a : ℤ) : ℝ)
    (((1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j)) -
      ((Z i a - Z j a : ℤ) : ℝ))
  have he :
      ((Z i a - Z j a : ℤ) : ℝ) +
        (((1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j)) -
          ((Z i a - Z j a : ℤ) : ℝ)) =
        (1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j) := by ring
  rw [he, abs_sub_comm] at ht
  linarith

private theorem integral_pairIndicator_le {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    {e : Pin K L → ℝ} {good : Set (ℝ × ℝ)} {δ E : ℝ} {B : ℤ}
    (hδ : 0 < δ) (hL : 0 < L) (hE : 0 ≤ E) (hB : 0 < B)
    (hZ : ∀ i, Measurable (Z i)) (hg : MeasurableSet good)
    (hrow : RowDifference Z e good δ E) (b : Fin K) (y x z : Fin L) :
    (∫ a, pairIndicator Z B good b y x z a ∂parameterMeasure δ) ≤
      (2 * ((B : ℝ) + 2 * E) / (δ * L)) * |(x.val : ℝ) - z.val|⁻¹ := by
  classical
  by_cases hxz : x = z
  · subst z
    simp [pairIndicator, Set.indicator]
  have hd : (x.val : ℝ) - z.val ≠ 0 := by
    intro h
    apply hxz
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp h)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  let R : ℝ := (B : ℝ) + 2 * E
  let u : ℝ := L * ((x.val : ℝ) - z.val)
  let c : ℝ := (1 - δ) * L * ((x.val : ℝ) - z.val) +
    (e (b, x, y) - e (b, z, y))
  have hu : u ≠ 0 := mul_ne_zero hL'.ne' hd
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he (a : ℝ × ℝ) : c + u * a.1 =
      (1 - δ + a.1) * L * ((x.val : ℝ) - z.val) +
        (e (b, x, y) - e (b, z, y)) := by dsimp [c, u]; ring
  have hpoint (a : ℝ × ℝ) : pairIndicator Z B good b y x z a ≤
      stripIndicator R (c + u * a.1) := by
    by_cases ha : a ∈ good
    · by_cases hn : |Z (b, x, y) a - Z (b, z, y) a| < B
      · have hs := near_implies_affine_strip hrow ha (i := (b, x, y))
          (j := (b, z, y)) rfl hn
        rw [← he a] at hs
        simp [pairIndicator, ha, hxz, hn, stripIndicator, Set.indicator,
          show -R < c + u * a.1 ∧ c + u * a.1 < R from abs_lt.mp hs]
      · simpa [pairIndicator, ha, hn] using (stripIndicator_bounds R (c + u * a.1)).1
    · simpa [pairIndicator, ha] using (stripIndicator_bounds R (c + u * a.1)).1
  letI := parameterMeasure_probability hδ
  have hi : Integrable (fun a : ℝ × ℝ => stripIndicator R (c + u * a.1))
      (parameterMeasure δ) :=
    Integrable.of_bound ((stripIndicator_measurable R).comp (by fun_prop)).aestronglyMeasurable
      1 (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (stripIndicator_bounds _ _).1]
        exact (stripIndicator_bounds _ _).2)
  calc
    _ ≤ ∫ a, stripIndicator R (c + u * a.1) ∂parameterMeasure δ :=
      integral_mono (pairIndicator_integrable hδ hZ B hg b y x z) hi hpoint
    _ ≤ 2 * R / (δ * |u|) := integral_affine_strip_le hδ hR hu c
    _ = _ := by
      dsimp [R, u]
      rw [abs_mul, abs_of_pos hL']
      simp only [div_eq_mul_inv, mul_inv]
      ring


/-- Actual averaged ordered same-row count, with the absolute constant `4`.
All parameter restrictions occur inside the integrand. -/
theorem integral_good_count_le {K L : ℕ} {Z : Pin K L → (ℝ × ℝ) → ℤ}
    {e : Pin K L → ℝ} {good : Set (ℝ × ℝ)} {δ E : ℝ} {B : ℤ}
    (hδ : 0 < δ) (hL : 0 < L) (hE : 0 ≤ E) (hB : 0 < B)
    (hZ : ∀ i, Measurable (Z i)) (hg : MeasurableSet good)
    (hrow : RowDifference Z e good δ E) :
    (∫ a, good.indicator (count Z B) a ∂parameterMeasure δ) ≤
      4 / δ * K * L * ((B : ℝ) + 2 * E) * (1 + Real.log L) := by
  have hi := pairIndicator_integrable hδ hZ B hg
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  let A : ℝ := 2 * ((B : ℝ) + 2 * E) / (δ * L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  simp_rw [good_count_eq_sum]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hi b y x z)]
  simp_rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun z _ => hi _ y x z)]
  simp_rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun z _ => hi _ _ x z)]
  simp_rw [integral_finsetSum _ (fun z _ => hi _ _ _ z)]
  calc
    _ ≤ ∑ b : Fin K, ∑ y : Fin L, ∑ x : Fin L, ∑ z : Fin L,
        A * |(x.val : ℝ) - z.val|⁻¹ :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
          integral_pairIndicator_le hδ hL hE hB hZ hg hrow b y x z
    _ ≤ ∑ _b : Fin K, ∑ _y : Fin L, ∑ _x : Fin L,
        A * (2 * (1 + Real.log L)) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inverse_row_difference_le L x) hA
    _ = 4 / δ * K * L * ((B : ℝ) + 2 * E) * (1 + Real.log L) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [A]
      field_simp
      <;> ring

/-- Injective reindexing cannot increase the ordered count appearing in
`JitterVariance.jitter_variance_bound`; selected pins do not remove original pins. -/
theorem reindexed_ordered_count_le {K L M : ℕ}
    (ι : Fin M → Pin K L) (hι : Function.Injective ι)
    (Z : Pin K L → (ℝ × ℝ) → ℤ) (B : ℤ) (a : ℝ × ℝ) :
    (Finset.univ.filter (fun p : Fin M × Fin M =>
      p.1 ≠ p.2 ∧ group (ι p.1) = group (ι p.2) ∧
        |Z (ι p.1) a - Z (ι p.2) a| < B)).card ≤ (nearPairs Z B a).card := by
  classical
  let f : Fin M × Fin M → Fin K × (Fin L × (Fin L × Fin L)) :=
    fun p => ((ι p.1).1, (ι p.1).2.2, (ι p.1).2.1, (ι p.2).2.1)
  have recover (p : Fin M × Fin M) (hg : group (ι p.1) = group (ι p.2)) :
      (ι p.1, ι p.2) =
        (((f p).1, (f p).2.2.1, (f p).2.1),
          ((f p).1, (f p).2.2.2, (f p).2.1)) := by
    have hb := congrArg Prod.fst hg
    have hy := congrArg Prod.snd hg
    dsimp [group] at hb hy
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact hb.symm
      · exact Prod.ext rfl hy.symm
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hne, hg, hn⟩ := (Finset.mem_filter.mp hp).2
    have hr := recover p hg
    have hr₁ : ι p.1 = ((f p).1, (f p).2.2.1, (f p).2.1) :=
      congrArg Prod.fst hr
    have hr₂ : ι p.2 = ((f p).1, (f p).2.2.2, (f p).2.1) :=
      congrArg Prod.snd hr
    have hne' : (f p).2.2.1 ≠ (f p).2.2.2 := by
      intro hx
      apply hne
      apply hι
      rw [hr₁, hr₂, hx]
    have hn' := hn
    rw [hr₁, hr₂] at hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne', hn'⟩
  · intro p hp q hq hpq
    have hp' := recover p (Finset.mem_filter.mp hp).2.2.1
    have hq' := recover q (Finset.mem_filter.mp hq).2.2.1
    have hr : (ι p.1, ι p.2) = (ι q.1, ι q.2) := by
      rw [hp', hq', hpq]
    exact Prod.ext (hι (congrArg Prod.fst hr)) (hι (congrArg Prod.snd hr))

/-- Twice the canonically unordered count used in the jitter variance theorem
is bounded by the full original ordered row count, for every parameter. -/
theorem twice_reindexed_unordered_count_le {K L M : ℕ}
    (ι : Fin M → Pin K L) (hι : Function.Injective ι)
    (Z : Pin K L → (ℝ × ℝ) → ℤ) (B : ℤ) (a : ℝ × ℝ) :
    2 * ((Finset.univ.filter (fun p : Fin M × Fin M =>
      p.1 < p.2 ∧ group (ι p.1) = group (ι p.2) ∧
        |Z (ι p.1) a - Z (ι p.2) a| < B)).card : ℝ) ≤ count Z B a := by
  have h := reindexed_ordered_count_le ι hι Z B a
  rw [JitterVariance.ordered_near_count_eq_twice_unordered
    (fun i => Z (ι i) a) (fun i => group (ι i)) B] at h
  unfold count
  exact_mod_cast h

end DistanceCounts.RowPairAverage
end

noncomputable section

namespace DistanceCounts.SkewScores
open Set MeasureTheory SkewParameters
def score {B : Type*} {L : ℕ} (δ : ℝ) (Z : B × GridPairs.Grid L → ℤ)
    (i : B × GridPairs.Grid L) (a : ℝ × ℝ) : ℤ :=
  Z i + ⌊alpha δ a * L * i.2.1.val⌋ + ⌊beta a * L * i.2.2.val⌋
def floorError (δ : ℝ) (L : ℕ) (p : GridPairs.Grid L) (a : ℝ × ℝ) : ℝ :=
  -Int.fract (alpha δ a * L * p.1.val) - Int.fract (beta a * L * p.2.val)
theorem measurable_score {B : Type*} {L : ℕ} (δ : ℝ)
    (Z : B × GridPairs.Grid L → ℤ) (i : B × GridPairs.Grid L) :
    Measurable (score δ Z i) := by
  unfold score alpha beta
  fun_prop
theorem score_affine {B : Type*} {L : ℕ} (δ : ℝ)
    (Z : B × GridPairs.Grid L → ℤ) (i : B × GridPairs.Grid L) (a : ℝ × ℝ) :
    (score δ Z i a : ℝ) = (Z i : ℝ) + alpha δ a * L * i.2.1.val +
      beta a * L * i.2.2.val + floorError δ L i.2 a := by
  simp only [score, Int.cast_add, floorError, Int.fract]
  ring
theorem floorError_le {δ : ℝ} {L : ℕ} {E : ℝ} {a : ℝ × ℝ}
    (ha : a ∈ good δ L E) (q : GridPairs.Grid L) : |floorError δ L q a| ≤ 2 * E + 1 := by
  have hE : 1 ≤ E := ha.2
  unfold floorError
  apply abs_le.mpr
  constructor <;> linarith [Int.fract_nonneg (alpha δ a * L * q.1.val),
    Int.fract_lt_one (alpha δ a * L * q.1.val), Int.fract_nonneg (beta a * L * q.2.val),
    Int.fract_lt_one (beta a * L * q.2.val)]
theorem score_error_le {B : Type*} {δ : ℝ} {L : ℕ} {E : ℝ}
    (Z0 : B × GridPairs.Grid L → ℤ) {a : ℝ × ℝ}
    (ha : a ∈ good δ L E) (i : B × GridPairs.Grid L) :
    |(score δ Z0 i a : ℝ) - ((Z0 i : ℝ) + alpha δ a * L * i.2.1.val +
      beta a * L * i.2.2.val)| ≤ 2 * E + 1 := by
  rw [score_affine, add_sub_cancel_left]
  exact floorError_le ha i.2

/-- Deterministic coarse errors cancel correctly within a block-row. -/
theorem rowDifference {K L : ℕ} {δ E : ℝ}
    (Z0 : RowPairAverage.Pin K L → ℤ) (D : Fin K → ℝ)
    (e : RowPairAverage.Pin K L → ℝ)
    (hZ0 : ∀ i, (Z0 i : ℝ) = D i.1 * (L : ℝ) ^ 2 + e i) :
    RowPairAverage.RowDifference (score δ Z0) e (good δ L E) δ (2 * E + 1) := by
  intro a ha i j hij
  have hb : i.1 = j.1 := congrArg (fun x : Fin K × Fin L => x.1) hij
  have hy : i.2.2 = j.2.2 := congrArg (fun x : Fin K × Fin L => x.2) hij
  have heq : ((score δ Z0 i a - score δ Z0 j a : ℤ) : ℝ) -
      ((1 - δ + a.1) * L * ((i.2.1.val : ℝ) - j.2.1.val) + (e i - e j)) =
      floorError δ L i.2 a - floorError δ L j.2 a := by
    rw [Int.cast_sub, score_affine, score_affine, hZ0 i, hZ0 j, hb, hy]
    unfold alpha
    ring
  rw [heq]
  have hi := abs_le.mp (floorError_le ha i.2)
  have hj := abs_le.mp (floorError_le ha j.2)
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- A fixed finite integer window, not a parameter-dependent choice of levels. -/
theorem score_range {B : Type*} {K L : ℕ} {δ E : ℝ}
    (Z0 : B × GridPairs.Grid L → ℤ) (D : B → ℝ)
    (e : B × GridPairs.Grid L → ℝ)
    (hZ0 : ∀ i, (Z0 i : ℝ) = D i.1 * (L : ℝ) ^ 2 + e i)
    (hD : ∀ b, 0 ≤ D b ∧ D b ≤ K)
    (he : ∀ i, |e i| ≤ (L : ℝ) ^ 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hE : 2 * E + 1 ≤ (L : ℝ) ^ 2)
    {a : ℝ × ℝ} (ha : a ∈ good δ L E) (i : B × GridPairs.Grid L) :
    -(2 * (L : ℤ) ^ 2) ≤ score δ Z0 i a ∧
      score δ Z0 i a ≤ ((K : ℤ) + 5) * (L : ℤ) ^ 2 := by
  have hα : 0 ≤ alpha δ a ∧ alpha δ a ≤ 1 := by
    unfold alpha
    constructor <;> linarith [ha.1.1.1, ha.1.1.2]
  have hβ : 0 ≤ beta a ∧ beta a ≤ 2 := by
    unfold beta
    constructor <;> linarith [ha.1.2.1, ha.1.2.2]
  have hx : (i.2.1.val : ℝ) ≤ L := by exact_mod_cast i.2.1.isLt.le
  have hy : (i.2.2.val : ℝ) ≤ L := by exact_mod_cast i.2.2.isLt.le
  have hAx0 : 0 ≤ alpha δ a * L * i.2.1.val :=
    mul_nonneg (mul_nonneg hα.1 (Nat.cast_nonneg L)) (Nat.cast_nonneg _)
  have hBy0 : 0 ≤ beta a * L * i.2.2.val :=
    mul_nonneg (mul_nonneg hβ.1 (Nat.cast_nonneg L)) (Nat.cast_nonneg _)
  have hAx : alpha δ a * L * i.2.1.val ≤ (L : ℝ) ^ 2 := by
    calc
      _ ≤ 1 * (L : ℝ) * L :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg L))
          hx (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hBy : beta a * L * i.2.2.val ≤ 2 * (L : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * (L : ℝ) * L :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hβ.2 (Nat.cast_nonneg L))
          hy (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hD0 : 0 ≤ D i.1 * (L : ℝ) ^ 2 := mul_nonneg (hD i.1).1 (sq_nonneg _)
  have hDK : D i.1 * (L : ℝ) ^ 2 ≤ K * (L : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (hD i.1).2 (sq_nonneg _)
  have herr := abs_le.mp (score_error_le Z0 ha i)
  have hei := abs_le.mp (he i)
  rw [hZ0 i] at herr
  have hlo : -(2 * (L : ℝ) ^ 2) ≤ (score δ Z0 i a : ℝ) := by
    linarith [herr.1, hei.1]
  have hhi : (score δ Z0 i a : ℝ) ≤ ((K : ℝ) + 5) * (L : ℝ) ^ 2 := by
    nlinarith [herr.2, hei.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
end DistanceCounts.SkewScores
end

noncomputable section

namespace DistanceCounts.ProjectionGoodParameters
open Set MeasureTheory Filter ProjectionDensity ParameterKernel SkewParameters
open scoped Topology
theorem uniformIntervalMeasure_Icc {δ : ℝ} (hδ : 0 < δ) :
    uniformIntervalMeasure δ (Icc 0 δ) = 1 := by
  have hi : Icc (0 : ℝ) δ ∩ Ico 0 δ = Ico 0 δ :=
    inter_eq_right.mpr (fun _ hx => ⟨hx.1, hx.2.le⟩)
  simp [uniformIntervalMeasure, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Icc, hi, hδ.ne',
    ENNReal.inv_mul_cancel, ENNReal.ofReal_ne_zero_iff.mpr hδ]

theorem parameterMeasure_rectangle {δ : ℝ} (hδ : 0 < δ) :
    parameterMeasure δ (Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1) = 1 := by
  letI := uniformIntervalMeasure_probability hδ
  letI := uniformIntervalMeasure_probability (by norm_num : (0 : ℝ) < 1)
  rw [parameterMeasure, Measure.prod_prod, uniformIntervalMeasure_Icc hδ,
    uniformIntervalMeasure_Icc (by norm_num : (0 : ℝ) < 1), mul_one]


theorem eventually_good_mass_ge_half {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∀ᶠ L : ℕ in atTop, (1 / 2 : ℝ) ≤ (parameterMeasure δ).real
      (good δ L ((L : ℝ) ^ (1 / 10 : ℝ))) := by
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hL) (by norm_num)
  have he : (good δ L ((L : ℝ) ^ (1 / 10 : ℝ))) = Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) 1 := by
    ext a; exact ⟨And.left, fun ha => ⟨ha, h⟩⟩
  rw [he, Measure.real, parameterMeasure_rectangle hδ]
  norm_num
end DistanceCounts.ProjectionGoodParameters
end

/-! First-moment selection inside a genuine positive-probability good event. -/

namespace DistanceCounts.ParameterSelection

open MeasureTheory Set

/-- No independence between the good event and the cost is assumed. -/
theorem exists_good_le_twice_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {good : Set Ω} {f : Ω → ℝ}
    (hgood : (1 / 2 : ℝ) ≤ μ.real good) (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) :
    ∃ a ∈ good, f a ≤ 2 * ∫ x, f x ∂μ := by
  have hpos : 0 < μ.real good := lt_of_lt_of_le (by norm_num) hgood
  have hn : μ good ≠ 0 := by
    intro hzero
    have hr : μ.real good = 0 := by simp only [measureReal_def, hzero, ENNReal.toReal_zero]
    linarith
  obtain ⟨a, ha, hfa⟩ := exists_le_setAverage hn (measure_ne_top μ good) hf.integrableOn
  rw [setAverage_eq, smul_eq_mul] at hfa
  have hinv : (μ.real good)⁻¹ ≤ (2 : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    linarith
  refine ⟨a, ha, hfa.trans ?_⟩
  calc
    (μ.real good)⁻¹ * (∫ x in good, f x ∂μ) ≤ (μ.real good)⁻¹ * ∫ x, f x ∂μ :=
      mul_le_mul_of_nonneg_left (setIntegral_le_integral hf hf0) (inv_nonneg.mpr hpos.le)
    _ ≤ 2 * ∫ x, f x ∂μ :=
      mul_le_mul_of_nonneg_right hinv (integral_nonneg_of_ae hf0)

end DistanceCounts.ParameterSelection

/-! A common numerical parameter is chosen before any geometric extension. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace DistanceCounts.FineParameterChoice

open ParameterKernel ConstructionScales

/-- A deterministic envelope, independent of the projection parameters. -/
def perturbationEnvelope (r : ℕ → ℝ) (L : ℕ) : ℝ :=
  |r L| + h L + 1 / (L : ℝ) ^ 2

theorem perturbation_le {K L : ℕ} (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) {r : ℝ} (hL : 0 < L)
    (herr : ∀ i, |FineData.error D Z0 i| ≤ r * (L : ℝ) ^ 2)
    (b : Fin K) (p : GridPairs.Grid L) :
    |FineData.perturbation D Z0 (H L) b p| ≤ |r| + h L + 1 / (L : ℝ) ^ 2 := by
  have hm : 0 < (L : ℝ) ^ 2 := by positivity
  have he : |FineData.error D Z0 (b, p) / (L : ℝ) ^ 2| ≤ |r| := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (L : ℝ))]
    apply (div_le_iff₀ hm).mpr
    exact (herr (b, p)).trans (mul_le_mul_of_nonneg_right (le_abs_self r) hm.le)
  have hh : 0 ≤ (H L : ℝ) / (L : ℝ) ^ 2 := by positivity
  have hu : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
  calc
    _ ≤ |FineData.error D Z0 (b, p) / (L : ℝ) ^ 2 -
        (H L : ℝ) / (L : ℝ) ^ 2| + |1 / (L : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ (|FineData.error D Z0 (b, p) / (L : ℝ) ^ 2| +
        |(H L : ℝ) / (L : ℝ) ^ 2|) + |1 / (L : ℝ) ^ 2| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ |r| + h L + 1 / (L : ℝ) ^ 2 := by
      rw [abs_of_nonneg hh, abs_of_nonneg hu]
      exact add_le_add (add_le_add he (le_refl (h L))) le_rfl

theorem tendsto_perturbationEnvelope {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (perturbationEnvelope r) atTop (𝓝 0) := by
  have hi : Tendsto (fun L : ℕ => 1 / (L : ℝ) ^ 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun L : ℕ => (L : ℝ) ^ 2) atTop atTop := by
      simpa only [Function.comp_def] using
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop :
            Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop)
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hp
  unfold perturbationEnvelope
  simpa only [abs_zero, add_zero] using
    (hr.abs.add tendsto_h).add hi

private theorem eventually_h_pos : ∀ᶠ L : ℕ in atTop, 0 < h L := by
  filter_upwards [tendsto_H.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with L hH hL
  unfold h
  positivity

/-- The sum includes every original block, not just a witness subset. -/
def empiricalCost {K L : ℕ} (δ : ℝ) (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) : ℝ :=
  ∑ b : Fin K, MesoscopicProjection.squareError L δ (h L)
    (FineData.perturbation D Z0 (H L) b) a

/-- The actual ordered distinct same-row count, restricted only in the integrand. -/
def nearCost {K L : ℕ} (δ : ℝ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) : ℝ :=
  (SkewParameters.good δ L (E L)).indicator
    (RowPairAverage.count (SkewScores.score δ Z0) (B K L : ℤ)) a / (L : ℝ) ^ 2

/-- Both statistics are charged to one nonnegative cost, with no independence claim. -/
def cost {K L : ℕ} (δ : ℝ) (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) : ℝ :=
  empiricalCost δ D Z0 a + nearCost δ Z0 a

theorem empiricalCost_nonneg {K L : ℕ} (δ : ℝ) (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) :
    0 ≤ empiricalCost δ D Z0 a :=
  Finset.sum_nonneg fun b _ => MesoscopicProjection.squareError_nonneg _ _ _ _ _

theorem nearCost_nonneg {K L : ℕ} (δ : ℝ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) :
    0 ≤ nearCost δ Z0 a := by
  apply div_nonneg _ (sq_nonneg _)
  exact Set.indicator_nonneg (fun a _ => Nat.cast_nonneg _) a

theorem cost_nonneg {K L : ℕ} (δ : ℝ) (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) (a : ℝ × ℝ) :
    0 ≤ cost δ D Z0 a :=
  add_nonneg (empiricalCost_nonneg δ D Z0 a) (nearCost_nonneg δ Z0 a)

theorem integrable_empiricalCost {K L : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hh : 0 < h L)
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ) :
    Integrable (empiricalCost δ D Z0) (parameterMeasure δ) :=
  integrable_finsetSum _ fun b _ =>
    MesoscopicProjection.integrable_squareError hL hδ hδ1 hh _

theorem integrable_nearCost {K L : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) :
    Integrable (nearCost δ Z0) (parameterMeasure δ) :=
  (RowPairAverage.integrable_good_count hδ (SkewScores.measurable_score δ Z0)
    (B K L : ℤ) (SkewParameters.measurableSet_good δ L (E L))).div_const _

theorem integrable_cost {K L : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) (hh : 0 < h L)
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ) :
    Integrable (cost δ D Z0) (parameterMeasure δ) :=
  (integrable_empiricalCost hδ hδ1 hL hh D Z0).add (integrable_nearCost hδ Z0)

/-- The coarse degree cancels within a row; only the literal floor errors remain. -/
theorem rowDifference {K L : ℕ} (δ : ℝ) (D : Fin K → ℤ)
    (Z0 : Fin K × GridPairs.Grid L → ℤ) :
    RowPairAverage.RowDifference (SkewScores.score δ Z0) (FineData.error D Z0)
      (SkewParameters.good δ L (E L)) δ (2 * E L + 1) :=
  SkewScores.rowDifference Z0 (fun b => (D b : ℝ)) (FineData.error D Z0)
    (FineData.decomposition D Z0)

theorem tendsto_integral_empiricalCost {K : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (D : Fin K → ℤ)
    (Z0 : (L : ℕ) → Fin K × GridPairs.Grid L → ℤ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ᶠ L in atTop, ∀ i, |FineData.error D (Z0 L) i| ≤ r L * (L : ℝ) ^ 2) :
    Tendsto (fun L => ∫ a, empiricalCost δ D (Z0 L) a ∂parameterMeasure δ)
      atTop (𝓝 0) := by
  have hb (b : Fin K) : Tendsto (fun L =>
      MesoscopicProjection.expectedSquareError L δ (h L)
        (FineData.perturbation D (Z0 L) (H L) b)) atTop (𝓝 0) := by
    apply MesoscopicProjection.tendsto_expectedSquareError hδ hδ1 _
      eventually_h_pos tendsto_h tendsto_square_mul_h (tendsto_perturbationEnvelope hr)
    filter_upwards [herr, eventually_gt_atTop 0] with L he hL
    exact fun p => perturbation_le D (Z0 L) hL he b p
  have ht := tendsto_finset_sum (Finset.univ : Finset (Fin K)) (fun b _ => hb b)
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_h_pos, eventually_gt_atTop 0] with L hh hL
  symm
  exact integral_finsetSum _ fun b _ =>
    MesoscopicProjection.integrable_squareError hL hδ hδ1 hh _

theorem integral_nearCost_le {K L : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < B K L)
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ) :
    (∫ a, nearCost δ Z0 a ∂parameterMeasure δ) ≤
      (4 / δ) * ((K : ℝ) * ((B K L : ℝ) + 4 * E L + 2) *
        (1 + Real.log L) / L) := by
  have hE : 0 ≤ 2 * E L + 1 := by unfold E; positivity
  have hBi : (0 : ℤ) < B K L := by exact_mod_cast hB
  have hb := RowPairAverage.integral_good_count_le hδ hL hE hBi
    (SkewScores.measurable_score δ Z0) (SkewParameters.measurableSet_good δ L (E L))
    (rowDifference δ D Z0)
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  calc
    (∫ a : ℝ × ℝ, nearCost δ Z0 a ∂parameterMeasure δ) =
        (∫ a : ℝ × ℝ, (SkewParameters.good δ L (E L)).indicator
          (RowPairAverage.count (SkewScores.score δ Z0) (B K L : ℤ)) a
            ∂parameterMeasure δ) / (L : ℝ) ^ 2 := by
      simp only [nearCost, div_eq_mul_inv, integral_mul_const]
    _ ≤ (4 / δ * K * L * (((B K L : ℤ) : ℝ) + 2 * (2 * E L + 1)) *
        (1 + Real.log L)) / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by push_cast; field_simp [hLr]; ring

theorem tendsto_integral_nearCost {K : ℕ} (hK : 0 < K) {δ : ℝ}
    (hδ : 0 < δ) (D : Fin K → ℤ)
    (Z0 : (L : ℕ) → Fin K × GridPairs.Grid L → ℤ) :
    Tendsto (fun L => ∫ a, nearCost δ (Z0 L) a ∂parameterMeasure δ)
      atTop (𝓝 0) := by
  have ht := (tendsto_rowMoment hK).const_mul (4 / δ)
  simp only [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun L => integral_nonneg (nearCost_nonneg δ (Z0 L))) _ ht
  filter_upwards [eventually_pos hK, eventually_gt_atTop 0] with L hp hL
  exact integral_nearCost_le hδ hL hp.2.1 D (Z0 L)

theorem tendsto_integral_cost {K : ℕ} (hK : 0 < K) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (D : Fin K → ℤ)
    (Z0 : (L : ℕ) → Fin K × GridPairs.Grid L → ℤ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ᶠ L in atTop, ∀ i, |FineData.error D (Z0 L) i| ≤ r L * (L : ℝ) ^ 2) :
    Tendsto (fun L => ∫ a, cost δ D (Z0 L) a ∂parameterMeasure δ)
      atTop (𝓝 0) := by
  have ht := (tendsto_integral_empiricalCost hδ hδ1 D Z0 hr herr).add
    (tendsto_integral_nearCost hK hδ D Z0)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_h_pos, eventually_gt_atTop 0] with L hh hL
  exact (integral_add (integrable_empiricalCost hδ hδ1 hL hh D (Z0 L))
    (integrable_nearCost hδ (Z0 L))).symm

/-- An actual common parameter controls the full empirical sum and the actual
ordered near count. The envelope is nonnegative even at the early degenerate scales. -/
theorem exists_parameters {K : ℕ} (hK : 0 < K) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (D : Fin K → ℤ)
    (Z0 : (L : ℕ) → Fin K × GridPairs.Grid L → ℤ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ᶠ L in atTop, ∀ i, |FineData.error D (Z0 L) i| ≤ r L * (L : ℝ) ^ 2) :
    ∃ ω : ℕ → ℝ, (∀ L, 0 ≤ ω L) ∧ Tendsto ω atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, ∃ a ∈ SkewParameters.good δ L (E L),
        empiricalCost δ D (Z0 L) a ≤ ω L ∧
        RowPairAverage.count (SkewScores.score δ (Z0 L)) (B K L : ℤ) a /
          (L : ℝ) ^ 2 ≤ ω L := by
  letI := parameterMeasure_probability hδ
  let ω : ℕ → ℝ := fun L => 2 * ∫ a, cost δ D (Z0 L) a ∂parameterMeasure δ
  refine ⟨ω, (fun L => mul_nonneg (by norm_num)
    (integral_nonneg (cost_nonneg δ D (Z0 L)))), ?_, ?_⟩
  · simpa only [ω, mul_zero] using
      (tendsto_integral_cost hK hδ hδ1 D Z0 hr herr).const_mul 2
  · filter_upwards [ProjectionGoodParameters.eventually_good_mass_ge_half hδ hδ1.le,
      eventually_h_pos, eventually_gt_atTop 0] with L hg hh hL
    obtain ⟨a, ha, hc⟩ := ParameterSelection.exists_good_le_twice_integral hg
      (integrable_cost hδ hδ1 hL hh D (Z0 L))
      (Eventually.of_forall (cost_nonneg δ D (Z0 L)))
    change a ∈ SkewParameters.good δ L (E L) at ha
    change empiricalCost δ D (Z0 L) a + nearCost δ (Z0 L) a ≤ ω L at hc
    refine ⟨a, ha, ?_, ?_⟩
    · exact (le_add_of_nonneg_right (nearCost_nonneg δ (Z0 L) a)).trans hc
    · have hn : RowPairAverage.count (SkewScores.score δ (Z0 L)) (B K L : ℤ) a /
          (L : ℝ) ^ 2 = nearCost δ (Z0 L) a := by
        simp only [nearCost, Set.indicator_of_mem ha]
      rw [hn]
      exact (le_add_of_nonneg_left (empiricalCost_nonneg δ D (Z0 L) a)).trans hc

end DistanceCounts.FineParameterChoice
end

/-! Integer-bin occupancies and the exact continuous intensity of uniform integer jitter. -/

noncomputable section

namespace DistanceCounts.CountIntensity

open Finset MeasureTheory
open scoped Classical

/-- Actual occupancy after the integer levels have been chosen. -/
def binCount {M : ℕ} (Y : Fin M → ℤ) (B j : ℤ) : ℕ :=
  (univ.filter (fun i => Y i / B = j)).card

/-- The exact mean occupancy for a uniform shift from `0,...,H-1` at every pin. -/
def jitterMean {M : ℕ} (H : ℕ) (Z : Fin M → ℤ) (B j : ℤ) : ℝ :=
  (H : ℝ)⁻¹ * ∑ i : Fin M,
    ((univ.filter (fun r : Fin H => (Z i - (r.val : ℤ)) / B = j)).card : ℝ)

/-- Each possible integer output contributes its actual unit interval. -/
def intensity {M : ℕ} (H : ℕ) (Z : Fin M → ℤ) (t : ℝ) : ℝ :=
  ∑ i : Fin M, ProjectionDensity.box (H : ℝ) (t - ((Z i - (H : ℤ) + 1 : ℤ) : ℝ))

theorem binCount_cast {M : ℕ} (Y : Fin M → ℤ) (B j : ℤ) :
    (binCount Y B j : ℝ) = ∑ i : Fin M, if Y i / B = j then (1 : ℝ) else 0 := by
  simp only [binCount, Finset.sum_boole]


theorem intensity_nonneg {M H : ℕ} (hH : 0 < H) (Z : Fin M → ℤ) (t : ℝ) :
    0 ≤ intensity H Z t := by
  exact sum_nonneg fun _ _ => ProjectionDensity.box_nonneg (by exact_mod_cast hH) _

end DistanceCounts.CountIntensity
end

noncomputable section

namespace DistanceCounts.CountIntensity

open Set MeasureTheory
open scoped Classical

/-- The actual half-open unit cell of an integer output. -/
def unitCell (n : ℤ) : ℝ → ℝ :=
  (Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ => 1)

theorem integrable_unitCell (n : ℤ) : Integrable (unitCell n) := by
  exact (integrableOn_const (by simp :
    volume (Ico (n : ℝ) ((n : ℝ) + 1)) ≠ ⊤)).integrable_indicator measurableSet_Ico

theorem integral_unitCell (n : ℤ) : ∫ t, unitCell n t = 1 := by
  simp [unitCell, integral_indicator_const, Real.volume_real_Ico, smul_eq_mul]

private theorem adjacent_cells (a b c t : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (Ico b c).indicator (fun _ : ℝ => (1 : ℝ)) t +
      (Ico a b).indicator (fun _ : ℝ => (1 : ℝ)) t =
        (Ico a c).indicator (fun _ : ℝ => (1 : ℝ)) t := by
  simp only [Set.indicator, mem_Ico]
  split_ifs <;> grind

/-- Exact pointwise tiling, including both endpoint conventions and negative centers. -/
theorem sum_unitCell (H : ℕ) (z : ℤ) (t : ℝ) :
    ∑ r : Fin H, unitCell (z - (r.val : ℤ)) t =
      (Ico ((z : ℝ) - H + 1) ((z : ℝ) + 1)).indicator (fun _ => 1) t := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have he : (z : ℝ) - (↑(H + 1) : ℝ) + 1 = (z : ℝ) - H := by
      push_cast
      ring
    rw [he]
    have hc : unitCell (z - (H : ℤ)) t =
        (Ico ((z : ℝ) - H) ((z : ℝ) - H + 1)).indicator (fun _ => 1) t := by
      simp only [unitCell, Int.cast_sub, Int.cast_natCast]
    rw [hc]
    exact adjacent_cells _ _ _ _ (by linarith)
      (by have : (0 : ℝ) ≤ H := Nat.cast_nonneg H; linarith)

/-- The normalized long box is precisely the average of the integer-output cells. -/
theorem box_eq_mean_unitCell (H : ℕ) (z : ℤ) (t : ℝ) :
    ProjectionDensity.box (H : ℝ) (t - ((z - (H : ℤ) + 1 : ℤ) : ℝ)) =
      (H : ℝ)⁻¹ * ∑ r : Fin H, unitCell (z - (r.val : ℤ)) t := by
  rw [sum_unitCell, EmpiricalEnergy.box_translate]
  have ha : ((z - (H : ℤ) + 1 : ℤ) : ℝ) = (z : ℝ) - H + 1 := by
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  rw [ha]
  have hb : (z : ℝ) - H + 1 + H = (z : ℝ) + 1 := by ring
  rw [hb]
  by_cases ht : t ∈ Ico ((z : ℝ) - H + 1) ((z : ℝ) + 1) <;>
    simp [Set.indicator, ht, one_div]

/-- A unit cell never straddles an integer bin boundary. -/
theorem unitCell_mem_bin {B : ℤ} (hB : 0 < B) (j n : ℤ) {t : ℝ}
    (ht : t ∈ Ico (n : ℝ) ((n : ℝ) + 1)) :
    t ∈ Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ) ↔ n / B = j := by
  rw [Int.ediv_eq_iff_of_pos hB]
  constructor
  · intro hj
    constructor
    · by_contra hn
      have hn' : n + 1 ≤ j * B := by omega
      have hn'' : (n : ℝ) + 1 ≤ ((j * B : ℤ) : ℝ) := by exact_mod_cast hn'
      linarith [ht.2, hj.1]
    · have hn : (n : ℝ) < (((j + 1) * B : ℤ) : ℝ) := lt_of_le_of_lt ht.1 hj.2
      have hn' : n < (j + 1) * B := by exact_mod_cast hn
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : ((j * B : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
    have hhi' : n + 1 ≤ (j + 1) * B := by nlinarith
    have hhi'' : (n : ℝ) + 1 ≤ (((j + 1) * B : ℤ) : ℝ) := by exact_mod_cast hhi'
    exact ⟨hlo'.trans ht.1, ht.2.trans_le hhi''⟩

/-- Exact cell/bin intersection, not an almost-everywhere replacement. -/
theorem bin_indicator_unitCell {B : ℤ} (hB : 0 < B) (j n : ℤ) (t : ℝ) :
    (Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ)).indicator (unitCell n) t =
      if n / B = j then unitCell n t else 0 := by
  by_cases ht : t ∈ Ico (n : ℝ) ((n : ℝ) + 1)
  · have hm := unitCell_mem_bin hB j n ht
    by_cases hj : n / B = j
    · rw [Set.indicator_of_mem (hm.mpr hj), if_pos hj]
    · have hnot : t ∉ Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ) :=
        fun h => hj (hm.mp h)
      rw [Set.indicator_of_notMem hnot, if_neg hj]
  · have hz : unitCell n t = 0 := Set.indicator_of_notMem ht _
    simp only [Set.indicator, hz, ite_self]

theorem integral_unitCell_bin {B : ℤ} (hB : 0 < B) (j n : ℤ) :
    (∫ t in Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ), unitCell n t) =
      if n / B = j then (1 : ℝ) else 0 := by
  rw [← integral_indicator measurableSet_Ico]
  simp_rw [bin_indicator_unitCell hB]
  by_cases hj : n / B = j <;> simp [hj, integral_unitCell]

theorem measurable_intensity {M : ℕ} (H : ℕ) (Z : Fin M → ℤ) :
    Measurable (intensity H Z) := by
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (ProjectionDensity.measurable_box _).comp (measurable_id.sub measurable_const)

theorem integrable_intensity {M : ℕ} (H : ℕ) (Z : Fin M → ℤ) :
    Integrable (intensity H Z) := by
  exact integrable_finsetSum Finset.univ fun i _ =>
    EmpiricalEnergy.integrable_box_translate _ _


/-- The discrete mean equals integration of its actual continuous intensity. -/
theorem jitterMean_eq_integral {M H : ℕ} (hH : 0 < H) (Z : Fin M → ℤ)
    {B : ℤ} (hB : 0 < B) (j : ℤ) :
    jitterMean H Z B j =
      ∫ t in Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ), intensity H Z t := by
  unfold intensity
  rw [integral_finsetSum (μ := volume.restrict
      (Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ)))
    (f := fun i : Fin M => fun t : ℝ =>
      ProjectionDensity.box (H : ℝ) (t - ((Z i - (H : ℤ) + 1 : ℤ) : ℝ)))
    Finset.univ (fun i _ =>
    (EmpiricalEnergy.integrable_box_translate _ _).integrableOn)]
  simp_rw [box_eq_mean_unitCell, integral_const_mul]
  rw [← Finset.mul_sum]
  unfold jitterMean
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum (μ := volume.restrict
      (Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ)))
    (f := fun r : Fin H => fun t : ℝ => unitCell (Z i - (r.val : ℤ)) t)
    Finset.univ (fun r _ =>
    (integrable_unitCell (Z i - (r.val : ℤ))).integrableOn)]
  simp_rw [integral_unitCell_bin hB]
  simp only [Finset.sum_boole]

/-- The positive excess is integrable even though the constant function one is not. -/
theorem integrable_intensity_excess {M H : ℕ} (hH : 0 < H) (Z : Fin M → ℤ) :
    Integrable (fun t => max 0 (intensity H Z t - 1)) := by
  apply (integrable_intensity H Z).mono'
  · exact (measurable_const.max ((measurable_intensity H Z).sub measurable_const)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (intensity_nonneg hH Z t) (by linarith)

/-- Distinct integer bins are genuinely disjoint, including their endpoints. -/
theorem intensity_bin_unique {B : ℤ} (hB : 0 < B) {j k : ℤ} {t : ℝ}
    (hj : t ∈ Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ))
    (hk : t ∈ Ico ((k * B : ℤ) : ℝ) (((k + 1) * B : ℤ) : ℝ)) : j = k := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  push_cast at hj hk
  rcases lt_trichotomy j k with h | h | h
  · have h' : j + 1 ≤ k := by omega
    have h'' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
    nlinarith [hj.2, hk.1]
  · exact h
  · have h' : k + 1 ≤ j := by omega
    have h'' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h'
    nlinarith [hk.2, hj.1]

theorem integral_one_bin {B : ℤ} (hB : 0 < B) (j : ℤ) :
    (∫ _t : ℝ in Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ), (1 : ℝ)) =
      (B : ℝ) := by
  rw [setIntegral_const, Real.volume_real_Ico]
  have he : (((j + 1) * B : ℤ) : ℝ) - ((j * B : ℤ) : ℝ) = (B : ℝ) := by
    push_cast
    ring
  rw [he, max_eq_left (show (0 : ℝ) ≤ B by exact_mod_cast hB.le)]
  simp

theorem jitterMean_excess_le_bin_integral {M H : ℕ} (hH : 0 < H)
    (Z : Fin M → ℤ) {B : ℤ} (hB : 0 < B) (j : ℤ) :
    max 0 (jitterMean H Z B j - (B : ℝ)) ≤
      ∫ t in Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ),
        max 0 (intensity H Z t - 1) := by
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ)) :=
    integrableOn_const (by simp)
  apply max_le
  · exact integral_nonneg fun t => le_max_left _ _
  · rw [jitterMean_eq_integral hH Z hB j, ← integral_one_bin hB j,
      ← integral_sub (integrable_intensity H Z).integrableOn hc]
    exact integral_mono ((integrable_intensity H Z).integrableOn.sub hc)
      (integrable_intensity_excess hH Z).integrableOn (fun t => le_max_right _ _)

/-- Expected overflow over any finite family of bins is bounded by the global
Lebesgue excess of the actual intensity. -/
theorem sum_jitterMean_excess_le_integral {M H : ℕ} (hH : 0 < H)
    (Z : Fin M → ℤ) {B : ℤ} (hB : 0 < B) (J : Finset ℤ) :
    ∑ j ∈ J, max 0 (jitterMean H Z B j - (B : ℝ)) ≤
      ∫ t, max 0 (intensity H Z t - 1) := by
  let f : ℝ → ℝ := fun t => max 0 (intensity H Z t - 1)
  have hf : Integrable f := integrable_intensity_excess hH Z
  have hnonneg : ∀ t, 0 ≤ f t := fun t => le_max_left _ _
  let g : ℤ → ℝ → ℝ := fun j =>
    (Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ)).indicator f
  have hg : ∀ j, Integrable (g j) := fun j => hf.indicator measurableSet_Ico
  have hsum : ∀ t, ∑ j ∈ J, g j t ≤ f t := by
    intro t
    by_cases ht : ∃ k ∈ J,
        t ∈ Ico ((k * B : ℤ) : ℝ) (((k + 1) * B : ℤ) : ℝ)
    · obtain ⟨k, hk, hkt⟩ := ht
      rw [Finset.sum_eq_single k]
      · change
          (Ico ((k * B : ℤ) : ℝ) (((k + 1) * B : ℤ) : ℝ)).indicator f t ≤ f t
        rw [Set.indicator_of_mem hkt]
      · intro j hj hjk
        have hnot : t ∉ Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ) :=
          fun hjt => hjk (intensity_bin_unique hB hjt hkt)
        exact Set.indicator_of_notMem hnot f
      · exact fun hnot => (hnot hk).elim
    · have hz : ∀ j ∈ J, g j t = 0 := by
        intro j hj
        have hnot : t ∉ Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ) :=
          fun hjt => ht ⟨j, hj, hjt⟩
        exact Set.indicator_of_notMem hnot f
      rw [Finset.sum_eq_zero hz]
      exact hnonneg t
  calc
    _ ≤ ∑ j ∈ J, ∫ t in Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ), f t :=
      Finset.sum_le_sum fun j _ => jitterMean_excess_le_bin_integral hH Z hB j
    _ = ∑ j ∈ J, ∫ t, g j t := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (integral_indicator (μ := volume) (f := f)
        (s := Ico ((j * B : ℤ) : ℝ) (((j + 1) * B : ℤ) : ℝ))
        measurableSet_Ico).symm
    _ = ∫ t, ∑ j ∈ J, g j t :=
      (integral_finsetSum J (fun j _ => hg j)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum J (fun j _ => hg j)) hf hsum

end DistanceCounts.CountIntensity
end

/-! Pointwise excess bounds for actual finite families of translated projection laws. -/

noncomputable section

namespace DistanceCounts.AggregateDensity

open Set MeasureTheory
open ProjectionDensity EmpiricalEnergy EmpiricalPairKernel
open scoped BigOperators

/-- The actual parameter rectangle; allowing its boundary only strengthens the estimates. -/
def rectangle (δ : ℝ) : Set (ℝ × ℝ) := Icc 0 δ ×ˢ Icc 0 1

variable {J : Type*} [Fintype J]

/-- Only the designated witness blocks are summed; no operation on other points is involved. -/
def aggregate {L : ℕ} (D : J → ℤ) (h : ℝ) (w : J → GridPairs.Grid L → ℝ)
    (t : ℝ) : ℝ := ∑ j, smoothed (w j) h (t - (D j : ℝ))

def reference (D : J → ℤ) (δ : ℝ) (a : ℝ × ℝ) (t : ℝ) : ℝ :=
  ∑ j, density (1 - δ + a.1) (1 + a.2) (t - (D j : ℝ))

lemma parameter_bounds {δ : ℝ} (hδ1 : δ < 1) {a : ℝ × ℝ}
    (ha : a ∈ rectangle δ) :
    0 < 1 - δ + a.1 ∧ 1 - δ + a.1 ≤ 1 ∧ 0 < 1 + a.2 ∧ 1 + a.2 ≤ 2 := by
  rcases ha with ⟨⟨ha0, haδ⟩, ⟨hb0, hb1⟩⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith


lemma integrable_reference (D : J → ℤ) (δ : ℝ) (a : ℝ × ℝ) :
    Integrable (reference D δ a) :=
  integrable_finsetSum _ fun j _ => (integrable_density _ _).comp_sub_right _

lemma reference_nonneg (D : J → ℤ) {δ : ℝ} (hδ1 : δ < 1) {a : ℝ × ℝ}
    (ha : a ∈ rectangle δ) (t : ℝ) : 0 ≤ reference D δ a t := by
  have hb := parameter_bounds hδ1 ha
  exact Finset.sum_nonneg fun j _ => density_nonneg hb.1 hb.2.2.1 _

lemma reference_le (D : J → ℤ) (hD : Function.Injective D) {δ : ℝ}
    (hδ1 : δ < 1) {a : ℝ × ℝ} (ha : a ∈ rectangle δ) (t : ℝ) :
    reference D δ a t ≤ 1 / (1 - δ + a.1) := by
  classical
  have hb := parameter_bounds hδ1 ha
  have hs := sum_density_integer_le hb.1 hb.2.1 hb.2.2.1
    (Finset.univ.image D) t
  rw [Finset.sum_image (fun i _ j _ hij => hD hij)] at hs
  exact hs

lemma reference_le_delta (D : J → ℤ) (hD : Function.Injective D) {δ : ℝ}
    (hδ1 : δ < 1) {a : ℝ × ℝ} (ha : a ∈ rectangle δ) (t : ℝ) :
    reference D δ a t ≤ 1 / (1 - δ) := by
  exact (reference_le D hD hδ1 ha t).trans
    (one_div_le_one_div_of_le (by linarith) (by linarith [ha.1.1]))

lemma integral_reference (D : J → ℤ) {δ : ℝ} (hδ1 : δ < 1)
    {a : ℝ × ℝ} (ha : a ∈ rectangle δ) :
    (∫ t, reference D δ a t) = (Fintype.card J : ℝ) := by
  have hb := parameter_bounds hδ1 ha
  change (∫ t, ∑ j, density (1 - δ + a.1) (1 + a.2) (t - (D j : ℝ))) = _
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_density _ _).comp_sub_right (D j : ℝ))]
  simp_rw [integral_sub_right_eq_self, integral_density hb.1 hb.2.2.1]
  simp

/-- Positive excess is integrable without integrating the constant one over the line. -/
lemma integrable_excess {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t, 0 ≤ f t) :
    Integrable (fun t => max 0 (f t - 1)) := by
  apply hf.mono'
  · exact (aemeasurable_const.max
      (hf.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (hf0 t) (by linarith)

lemma integral_reference_excess_le (D : J → ℤ) (hD : Function.Injective D)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {a : ℝ × ℝ}
    (ha : a ∈ rectangle δ) :
    (∫ t, max 0 (reference D δ a t - 1)) ≤ δ * (Fintype.card J : ℝ) := by
  calc
    _ ≤ ∫ t, δ * reference D δ a t := by
      apply integral_mono
        (integrable_excess (integrable_reference D δ a) (reference_nonneg D hδ1 ha))
        ((integrable_reference D δ a).const_mul δ)
      intro t
      have hbound := (le_div_iff₀ (show 0 < 1 - δ by linarith)).mp
        (reference_le_delta D hD hδ1 ha t)
      exact max_le (mul_nonneg hδ.le (reference_nonneg D hδ1 ha t)) (by nlinarith)
    _ = _ := by rw [integral_const_mul, integral_reference D hδ1 ha]

lemma center_mem {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ1 : δ < 1)
    {a : ℝ × ℝ} (ha : a ∈ rectangle δ) {η : GridPairs.Grid L → ℝ}
    (hη : ∀ p, |η p| ≤ 1) (p : GridPairs.Grid L) :
    center L δ η a p ∈ Icc (-1 : ℝ) 4 := by
  have hb := parameter_bounds hδ1 ha
  have hp := GridQuadrature.sample_mem hL p
  have hp1 : 0 ≤ (GridQuadrature.sample L p).1 ∧ (GridQuadrature.sample L p).1 ≤ 1 := hp.1
  have hp2 : 0 ≤ (GridQuadrature.sample L p).2 ∧ (GridQuadrature.sample L p).2 ≤ 1 := hp.2
  have he := abs_le.mp (hη p)
  have hu := mul_nonneg hb.1.le hp1.1
  have hv := mul_nonneg hb.2.2.1.le hp2.1
  have hu1 := mul_le_mul hb.2.1 hp1.2 hp1.1 (by norm_num : (0 : ℝ) ≤ 1)
  have hv1 := mul_le_mul hb.2.2.2 hp2.2 hp2.1 (by norm_num : (0 : ℝ) ≤ 2)
  dsimp [EmpiricalPairKernel.center, ParameterKernel.projection]
  constructor <;> nlinarith

lemma difference_eq_zero_of_notMem {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ1 : δ < 1) (hh1 : h ≤ 1) {a : ℝ × ℝ} (ha : a ∈ rectangle δ)
    {η : GridPairs.Grid L → ℝ} (hη : ∀ p, |η p| ≤ 1)
    {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 5) :
    smoothed (center L δ η a) h t - density (1 - δ + a.1) (1 + a.2) t = 0 := by
  have hz : smoothed (center L δ η a) h t = 0 := by
    unfold smoothed
    have hz : ∀ p : GridPairs.Grid L, box h (t - center L δ η a p) = 0 := by
      intro p
      have hc := center_mem hL hδ1 ha hη p
      have hn : t - center L δ η a p ∉ Ico 0 h := by
        intro hm
        apply ht
        constructor <;> linarith [hc.1, hc.2, hm.1, hm.2]
      exact indicator_of_notMem hn _
    simp [hz]
  have hb := parameter_bounds hδ1 ha
  have hd : density (1 - δ + a.1) (1 + a.2) t = 0 := by
    apply density_eq_zero_of_notMem
    intro hm
    apply ht
    constructor <;> linarith [hm.1, hm.2, hb.2.1, hb.2.2.2]
  rw [hz, hd, sub_self]

lemma integrable_difference_sq {L : ℕ} {δ h : ℝ} (hδ1 : δ < 1)
    {a : ℝ × ℝ} (ha : a ∈ rectangle δ) (η : GridPairs.Grid L → ℝ) :
    Integrable (fun t => (smoothed (center L δ η a) h t -
      density (1 - δ + a.1) (1 + a.2) t)^2) := by
  have hb := parameter_bounds hδ1 ha
  apply (((integrable_smoothed_sq (center L δ η a) h).add
    (ContinuumEnergy.integrable_density_sq hb.1 hb.2.2.1)).const_mul 2).mono'
  · exact (((integrable_smoothed _ _).aestronglyMeasurable.sub
      (integrable_density _ _).aestronglyMeasurable).pow 2)
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change (smoothed (center L δ η a) h t -
        density (1 - δ + a.1) (1 + a.2) t)^2 ≤
        2 * ((smoothed (center L δ η a) h t)^2 +
          (density (1 - δ + a.1) (1 + a.2) t)^2)
      nlinarith [sq_nonneg (smoothed (center L δ η a) h t +
        density (1 - δ + a.1) (1 + a.2) t)]

/-- Cauchy--Schwarz on the actual support interval, proved with genuine integrable terms. -/
lemma integral_abs_sq_le_six {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : Integrable (fun t => f t ^ 2))
    (hs : ∀ t, t ∉ Icc (-1 : ℝ) 5 → f t = 0) :
    (∫ t, |f t|)^2 ≤ 6 * ∫ t, f t ^ 2 := by
  let A : ℝ := ∫ t, |f t|
  have hA : (∫ t in Icc (-1 : ℝ) 5, |f t|) = A :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [hs t ht]
  have hE : (∫ t in Icc (-1 : ℝ) 5, f t ^ 2) = ∫ t, f t ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [hs t ht]
  have hc : IntegrableOn (fun _ : ℝ => (A / 6)^2) (Icc (-1 : ℝ) 5) :=
    integrableOn_const (by simp)
  have hsub : IntegrableOn (fun t => f t ^ 2 - (2 * (A / 6)) * |f t|)
      (Icc (-1 : ℝ) 5) :=
    hf2.integrableOn.sub (hf.abs.integrableOn.const_mul _)
  have hi : (0 : ℝ) ≤ ∫ t in Icc (-1 : ℝ) 5, (|f t| - A / 6)^2 :=
    integral_nonneg (fun t : ℝ => sq_nonneg (|f t| - A / 6))
  have he : (fun t => (|f t| - A / 6)^2) =
      (fun t => f t ^ 2 - (2 * (A / 6)) * |f t| + (A / 6)^2) := by
    funext t
    nlinarith [sq_abs (f t)]
  rw [he, integral_add hsub hc,
    integral_sub hf2.integrableOn (hf.abs.integrableOn.const_mul _),
    integral_const_mul, hA, hE, setIntegral_const] at hi
  norm_num [Real.volume_real_Icc, smul_eq_mul] at hi
  dsimp [A] at hi ⊢
  nlinarith

lemma integral_difference_abs_le {L : ℕ} (hL : 0 < L) {δ h : ℝ}
    (hδ1 : δ < 1) (hh1 : h ≤ 1) {a : ℝ × ℝ} (ha : a ∈ rectangle δ)
    {η : GridPairs.Grid L → ℝ} (hη : ∀ p, |η p| ≤ 1) :
    (∫ t, |smoothed (center L δ η a) h t - density (1 - δ + a.1) (1 + a.2) t|) ≤
      Real.sqrt (6 * MesoscopicProjection.squareError L δ h η a) := by
  apply Real.le_sqrt_of_sq_le
  exact integral_abs_sq_le_six
    ((integrable_smoothed _ _).sub (integrable_density _ _))
    (integrable_difference_sq hδ1 ha η)
    (fun _ ht => difference_eq_zero_of_notMem hL hδ1 hh1 ha hη ht)

/-- Summing translated errors costs their L¹ sum, without any disjointness assumption. -/
lemma integral_excess_compare {f g : J → ℝ → ℝ}
    (hf : ∀ j, Integrable (f j)) (hg : ∀ j, Integrable (g j))
    (hf0 : ∀ j t, 0 ≤ f j t) (hg0 : ∀ j t, 0 ≤ g j t) :
    (∫ t, max 0 ((∑ j, f j t) - 1)) ≤
      (∫ t, max 0 ((∑ j, g j t) - 1)) + ∑ j, ∫ t, |f j t - g j t| := by
  have hfi := integrable_finsetSum Finset.univ (fun j _ => hf j)
  have hgi := integrable_finsetSum Finset.univ (fun j _ => hg j)
  have hge := integrable_excess hgi (fun t => Finset.sum_nonneg fun j _ => hg0 j t)
  have hdiff : Integrable (fun t : ℝ => ∑ j, |f j t - g j t|) :=
    integrable_finsetSum Finset.univ (fun j _ => ((hf j).sub (hg j)).abs)
  calc
    _ ≤ ∫ t, max 0 ((∑ j, g j t) - 1) + ∑ j, |f j t - g j t| := by
      apply integral_mono
        (integrable_excess hfi (fun t => Finset.sum_nonneg fun j _ => hf0 j t))
        (hge.add hdiff)
      intro t
      change max 0 ((∑ j, f j t) - 1) ≤
        max 0 ((∑ j, g j t) - 1) + ∑ j, |f j t - g j t|
      apply max_le
      · exact add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
      · have hs : (∑ j, f j t) - ∑ j, g j t ≤ ∑ j, |f j t - g j t| := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun j _ => le_abs_self _
        linarith [le_max_right (0 : ℝ) ((∑ j, g j t) - 1)]
    _ = _ := by
      calc
        _ = (∫ t, max 0 ((∑ j, g j t) - 1)) +
            ∫ t, ∑ j, |f j t - g j t| := integral_add hge hdiff
        _ = _ := congrArg ((∫ t, max 0 ((∑ j, g j t) - 1)) + ·)
          (integral_finsetSum Finset.univ (fun j _ => ((hf j).sub (hg j)).abs))

lemma sum_sqrt_le (E : J → ℝ) (hE : ∀ j, 0 ≤ E j) :
    (∑ j, Real.sqrt (6 * E j)) ≤ Real.sqrt (6 * (Fintype.card J : ℝ) * ∑ j, E j) := by
  apply Real.le_sqrt_of_sq_le
  have hsqrt (j : J) : Real.sqrt (6 * E j) ^ 2 = 6 * E j :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (hE j))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : J => (1 : ℝ)) (fun j => Real.sqrt (6 * E j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hsqrt] at hc
  simp_rw [← Finset.mul_sum] at hc
  nlinarith [hc]

/-- The finite-block intensity bound used before selecting common parameters. -/
theorem integral_aggregate_excess_le {L : ℕ} (hL : 0 < L)
    (D : J → ℤ) (hD : Function.Injective D) {δ h : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (η : J → GridPairs.Grid L → ℝ) (hη : ∀ j p, |η j p| ≤ 1)
    {a : ℝ × ℝ} (ha : a ∈ rectangle δ) :
    (∫ t, max 0 (aggregate D h (fun j => center L δ (η j) a) t - 1)) ≤
      δ * (Fintype.card J : ℝ) +
        Real.sqrt (6 * (Fintype.card J : ℝ) *
          ∑ j, MesoscopicProjection.squareError L δ h (η j) a) := by
  have hb := parameter_bounds hδ1 ha
  have hc := integral_excess_compare
    (f := fun j t => smoothed (center L δ (η j) a) h (t - (D j : ℝ)))
    (g := fun j t => density (1 - δ + a.1) (1 + a.2) (t - (D j : ℝ)))
    (fun j => (integrable_smoothed _ _).comp_sub_right _)
    (fun j => (integrable_density _ _).comp_sub_right _)
    (fun j t => smoothed_nonneg _ hh _) (fun j t => density_nonneg hb.1 hb.2.2.1 _)
  change (∫ t, max 0 (aggregate D h (fun j => center L δ (η j) a) t - 1)) ≤
    (∫ t, max 0 (reference D δ a t - 1)) + _ at hc
  refine hc.trans (add_le_add (integral_reference_excess_le D hD hδ hδ1 ha) ?_)
  calc
    _ ≤ ∑ j, Real.sqrt (6 * MesoscopicProjection.squareError L δ h (η j) a) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [integral_sub_right_eq_self (fun t =>
        |smoothed (center L δ (η j) a) h t - density (1 - δ + a.1) (1 + a.2) t|)]
      exact integral_difference_abs_le hL hδ1 hh1 ha (hη j)
    _ ≤ _ := sum_sqrt_le _ (fun j => MesoscopicProjection.squareError_nonneg _ _ _ _ _)

/-- The final floor correction is pointwise in the parameter and can depend on it arbitrarily. -/
theorem integral_aggregate_excess_le_stable {L : ℕ} (hL : 0 < L)
    (D : J → ℤ) (hD : Function.Injective D) {δ h ν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (η : J → GridPairs.Grid L → ℝ) (hη : ∀ j p, |η j p| ≤ 1)
    {a : ℝ × ℝ} (ha : a ∈ rectangle δ)
    (w : J → GridPairs.Grid L → ℝ) (hw : ∀ j p, |w j p - center L δ (η j) a p| ≤ ν) :
    (∫ t, max 0 (aggregate D h w t - 1)) ≤
      δ * (Fintype.card J : ℝ) +
        Real.sqrt (6 * (Fintype.card J : ℝ) *
          ∑ j, MesoscopicProjection.squareError L δ h (η j) a) +
        2 * (Fintype.card J : ℝ) * ν / h := by
  letI : Nonempty (GridPairs.Grid L) := ⟨(⟨0, hL⟩, ⟨0, hL⟩)⟩
  have hc := integral_excess_compare
    (f := fun j t => smoothed (w j) h (t - (D j : ℝ)))
    (g := fun j t => smoothed (center L δ (η j) a) h (t - (D j : ℝ)))
    (fun j => (integrable_smoothed _ _).comp_sub_right _)
    (fun j => (integrable_smoothed _ _).comp_sub_right _)
    (fun j t => smoothed_nonneg _ hh _) (fun j t => smoothed_nonneg _ hh _)
  refine hc.trans (add_le_add (integral_aggregate_excess_le hL D hD hδ hδ1 hh hh1 η hη ha) ?_)
  calc
    _ ≤ ∑ _j : J, 2 * ν / h := by
      apply Finset.sum_le_sum
      intro j hj
      rw [integral_sub_right_eq_self (fun t =>
        |smoothed (w j) h t - smoothed (center L δ (η j) a) h t|)]
      exact integral_smoothed_sub_abs_le _ _ hh (hw j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end DistanceCounts.AggregateDensity
end

/-! Exact scaling from integer-jitter unit cells to the normalized empirical densities. -/

noncomputable section

namespace DistanceCounts.ProjectionScaling

open Set MeasureTheory ProjectionDensity EmpiricalEnergy
open scoped Classical

variable {J I : Type*} [Fintype J] [Fintype I]

theorem box_scaled {m : ℝ} (hm : 0 < m) (h x : ℝ) :
    box (m * h) (m * x) = m⁻¹ * box h x := by
  have h0 : 0 ≤ m * x ↔ 0 ≤ x := by
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hm (b := 0) (c := x))
  have hi : m * x ∈ Ico 0 (m * h) ↔ x ∈ Ico 0 h :=
    and_congr h0 (mul_lt_mul_iff_right₀ hm)
  by_cases hx : x ∈ Ico 0 h
  · simp only [box, Set.indicator_of_mem (hi.mpr hx), Set.indicator_of_mem hx,
      one_div, mul_inv_rev]
    ring
  · have hn : m * x ∉ Ico 0 (m * h) := fun hh => hx (hi.mp hh)
    simp only [box, Set.indicator_of_notMem hn, Set.indicator_of_notMem hx, mul_zero]

theorem box_rescale {m : ℝ} (hm : 0 < m) (H t c : ℝ) :
    box H (t - c) = m⁻¹ * box (H / m) (t / m - c / m) := by
  have h := box_scaled hm (H / m) ((t - c) / m)
  have hH : m * (H / m) = H := by field_simp [hm.ne']
  have hx : m * ((t - c) / m) = t - c := by field_simp [hm.ne']
  rw [hH, hx, sub_div] at h
  exact h

/-- The exact raw intensity of all integer outputs in the chosen groups. -/
def groupIntensity (H : ℕ) (Z : J → I → ℤ) (t : ℝ) : ℝ :=
  ∑ j, ∑ i, box (H : ℝ) (t - ((Z j i - (H : ℤ) + 1 : ℤ) : ℝ))

def normalizedCenter (H : ℕ) (Z : J → I → ℤ) (j : J) (i : I) : ℝ :=
  ((Z j i - (H : ℤ) + 1 : ℤ) : ℝ) / (Fintype.card I : ℝ)

theorem groupIntensity_eq [Nonempty I] (H : ℕ) (Z : J → I → ℤ) (t : ℝ) :
    groupIntensity H Z t = ∑ j,
      smoothed (normalizedCenter H Z j) ((H : ℝ) / Fintype.card I)
        (t / (Fintype.card I : ℝ)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold groupIntensity smoothed normalizedCenter
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact box_rescale hm _ _ _


theorem intensity_eq_groupIntensity {M H : ℕ} (e : Fin M ≃ J × I) (Y : Fin M → ℤ)
    (t : ℝ) : CountIntensity.intensity H Y t =
      groupIntensity H (fun j i => Y (e.symm (j, i))) t := by
  unfold CountIntensity.intensity groupIntensity
  calc
    _ = ∑ p : J × I, box (H : ℝ) (t - ((Y (e.symm p) - (H : ℤ) + 1 : ℤ) : ℝ)) :=
      Fintype.sum_equiv e _ _ (fun i => by simp only [e.symm_apply_apply])
    _ = _ := Fintype.sum_prod_type _

theorem integral_groupIntensity_excess [Nonempty I] (H : ℕ) (Z : J → I → ℤ) :
    (∫ t, max 0 (groupIntensity H Z t - 1)) = (Fintype.card I : ℝ) *
      ∫ t, max 0 ((∑ j, smoothed (normalizedCenter H Z j)
        ((H : ℝ) / Fintype.card I) t) - 1) := by
  simp_rw [groupIntensity_eq H Z]
  have h := Measure.integral_comp_div
    (fun t : ℝ => max 0 ((∑ j, smoothed (normalizedCenter H Z j)
      ((H : ℝ) / Fintype.card I) t) - 1)) (Fintype.card I : ℝ)
  simpa only [abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card I by positivity),
    smul_eq_mul] using h

theorem smoothed_shift (z : I → ℝ) (h c t : ℝ) :
    smoothed z h t = smoothed (fun i => z i - c) h (t - c) := by
  unfold smoothed
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem integral_groupIntensity_excess_degrees {L H : ℕ}
    [Nonempty (GridPairs.Grid L)] (D : J → ℤ) (Z : J → GridPairs.Grid L → ℤ) :
    (∫ t, max 0 (groupIntensity H Z t - 1)) = ((L : ℝ) ^ 2) *
      ∫ t, max 0 (AggregateDensity.aggregate D ((H : ℝ) / (L : ℝ) ^ 2)
        (fun j i => normalizedCenter H Z j i - (D j : ℝ)) t - 1) := by
  rw [integral_groupIntensity_excess H Z]
  simp only [GridPairs.Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  simp only [← pow_two]
  change (L : ℝ) ^ 2 * _ = (L : ℝ) ^ 2 * _
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have hs : (∑ j, smoothed (normalizedCenter H Z j)
      ((H : ℝ) / (L : ℝ) ^ 2) t) =
      AggregateDensity.aggregate D ((H : ℝ) / (L : ℝ) ^ 2)
        (fun j i => normalizedCenter H Z j i - (D j : ℝ)) t := by
    unfold AggregateDensity.aggregate
    apply Finset.sum_congr rfl
    intro j _
    exact smoothed_shift _ _ _ _
  exact congrArg (fun x : ℝ => max 0 (x - 1)) hs

/-- Normalization keeps the integer unit-cell shift and the common degree exactly. -/
theorem normalized_error {L : ℕ} (hL : 0 < L) (Z : ℤ) (D e α β H E : ℝ)
    (x y : Fin L)
    (he : |(Z : ℝ) - (D * (L : ℝ) ^ 2 + e + α * L * x + β * L * y)| ≤ E) :
    |((Z : ℝ) - H + 1) / (L : ℝ) ^ 2 - D -
      (α * ((x : ℝ) / L) + β * ((y : ℝ) / L) +
        (e / (L : ℝ) ^ 2 - H / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2))| ≤
      E / (L : ℝ) ^ 2 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hid : ((Z : ℝ) - H + 1) / (L : ℝ) ^ 2 - D -
      (α * ((x : ℝ) / L) + β * ((y : ℝ) / L) +
        (e / (L : ℝ) ^ 2 - H / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2)) =
      ((Z : ℝ) - (D * (L : ℝ) ^ 2 + e + α * L * x + β * L * y)) / (L : ℝ) ^ 2 := by
    field_simp [hLr.ne']
    <;> ring
  rw [hid, abs_div, abs_of_nonneg (sq_nonneg (L : ℝ))]
  exact div_le_div_of_nonneg_right he (sq_nonneg (L : ℝ))

end DistanceCounts.ProjectionScaling
end

/-! Selection of actual finite group jitters by the second-moment method. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DistanceCounts.JitterSelection

/-- The coordinates of the finite product of uniform jitter laws are independent,
including after conversion to integer shifts. -/
theorem uniform_group_independent {G : Type*} [Fintype G] {H : ℕ}
    [Nonempty (Fin H)] [MeasurableSpace (Fin H)] [MeasurableSingletonClass (Fin H)] :
    iIndepFun (fun a (q : G → Fin H) => ((q a).val : ℤ))
      (Measure.pi (fun _ : G => (PMF.uniformOfFintype (Fin H)).toMeasure)) := by
  exact iIndepFun_pi (fun _ =>
    (measurable_of_countable (fun r : Fin H => (r.val : ℤ))).aemeasurable)

/-- The occupancy mean under the actual finite product law is the discrete
jitter mean, not a continuous-uniform approximation. -/
theorem uniform_occupancy_mean {M : ℕ} {G : Type*} [Fintype G] {H : ℕ}
    [Nonempty (Fin H)] [MeasurableSpace (Fin H)] [MeasurableSingletonClass (Fin H)]
    (Z : Fin M → ℤ) (g : Fin M → G) (B j : ℤ) :
    (∫ q : G → Fin H,
      JitterVariance.occupancy
        (JitterVariance.jitterBin Z g (fun a q => ((q a).val : ℤ)) B) j q
      ∂Measure.pi (fun _ : G => (PMF.uniformOfFintype (Fin H)).toMeasure)) =
      CountIntensity.jitterMean H Z B j := by
  classical
  let ν : Measure (Fin H) := (PMF.uniformOfFintype (Fin H)).toMeasure
  let μ : Measure (G → Fin H) := Measure.pi (fun _ : G => ν)
  have hpin (i : Fin M) :
      (∫ q : G → Fin H,
        JitterVariance.binIndicator
          (JitterVariance.jitterBin Z g (fun a q => ((q a).val : ℤ)) B i) j q ∂μ) =
        (H : ℝ)⁻¹ *
          ((Finset.univ.filter (fun r : Fin H => (Z i - (r.val : ℤ)) / B = j)).card : ℝ) := by
    let f : Fin H → ℝ := fun r => if (Z i - (r.val : ℤ)) / B = j then 1 else 0
    change (∫ q : G → Fin H, f (q (g i)) ∂μ) = _
    have hmap := (measurePreserving_eval (fun _ : G => ν) (g i)).map_eq
    calc
      (∫ q : G → Fin H, f (q (g i)) ∂μ) =
          ∫ r, f r ∂Measure.map (Function.eval (g i)) μ :=
        (integral_map (measurable_pi_apply (g i)).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable).symm
      _ = ∫ r, f r ∂ν := by rw [hmap]
      _ = (H : ℝ)⁻¹ *
          ((Finset.univ.filter (fun r : Fin H => (Z i - (r.val : ℤ)) / B = j)).card : ℝ) := by
        simp only [ν, PMF.integral_eq_sum, PMF.uniformOfFintype_apply,
          Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          smul_eq_mul, ← Finset.mul_sum]
        congr 1
        simp [f, Finset.sum_boole]
  change (∫ q, ∑ i : Fin M,
    JitterVariance.binIndicator
      (JitterVariance.jitterBin Z g (fun a q => ((q a).val : ℤ)) B i) j q ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  simp_rw [hpin]
  exact (Finset.mul_sum Finset.univ _ _).symm

/-- Positive-part Lipschitz control and finite Cauchy--Schwarz turn one
simultaneous squared-error bound into an overflow bound. -/
theorem overflow_le_of_sq_error {ι : Type*} (J : Finset ι)
    (x m : ι → ℝ) (b V : ℝ) (hV : (∑ j ∈ J, (x j - m j) ^ 2) ≤ V) :
    (∑ j ∈ J, max 0 (x j - b)) ≤
      (∑ j ∈ J, max 0 (m j - b)) + Real.sqrt ((J.card : ℝ) * V) := by
  have hpos (j : ι) : max 0 (x j - b) ≤ max 0 (m j - b) + |x j - m j| := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
    · have hm := le_max_right (0 : ℝ) (m j - b)
      have hx := le_abs_self (x j - m j)
      linarith
  have hcs : (∑ j ∈ J, |x j - m j|) ^ 2 ≤
      (J.card : ℝ) * ∑ j ∈ J, (x j - m j) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs]
      using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ))
        (fun j => |x j - m j|)
  have herr : (∑ j ∈ J, |x j - m j|) ≤ Real.sqrt ((J.card : ℝ) * V) :=
    Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)))
  calc
    (∑ j ∈ J, max 0 (x j - b)) ≤
        ∑ j ∈ J, (max 0 (m j - b) + |x j - m j|) :=
      Finset.sum_le_sum fun j _ => hpos j
    _ = (∑ j ∈ J, max 0 (m j - b)) + ∑ j ∈ J, |x j - m j| :=
      Finset.sum_add_distrib
    _ ≤ _ := by linarith

/-- An actual choice of one integer jitter per group achieves the overflow
bound. The sample space is the finite function space `G → Fin H`, endowed in
the proof with the product of uniform probability laws. No pins are discarded. -/
theorem exists_jitter_overflow {M : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (H : ℕ) (hH : 0 < H) (Z : Fin M → ℤ) (g : Fin M → G)
    (B : ℤ) (hB : 0 < B) (J : Finset ℤ) :
    ∃ q : G → Fin H,
      (∑ j ∈ J, max 0 ((CountIntensity.binCount
        (fun i => Z i - ((q (g i)).val : ℤ)) B j : ℝ) - (B : ℝ))) ≤
      (∑ j ∈ J, max 0 (CountIntensity.jitterMean H Z B j - (B : ℝ))) +
        Real.sqrt ((J.card : ℝ) * ((M : ℝ) +
          2 * ((Finset.univ.filter (fun p : Fin M × Fin M =>
            p.1 < p.2 ∧ g p.1 = g p.2 ∧ |Z p.1 - Z p.2| < B)).card : ℝ))) := by
  classical
  letI : Nonempty (Fin H) := ⟨⟨0, hH⟩⟩
  letI : MeasurableSpace (Fin H) := ⊤
  letI : MeasurableSingletonClass (Fin H) := ⟨fun _ => trivial⟩
  let ν : Measure (Fin H) := (PMF.uniformOfFintype (Fin H)).toMeasure
  let μ : Measure (G → Fin H) := Measure.pi (fun _ : G => ν)
  let shifts : G → (G → Fin H) → ℤ := fun a q => ((q a).val : ℤ)
  let W := JitterVariance.jitterBin Z g shifts B
  let X := JitterVariance.occupancy W
  have hshift (a : G) : Measurable (shifts a) :=
    (measurable_of_countable (fun r : Fin H => (r.val : ℤ))).comp
      (measurable_pi_apply a)
  have hind : iIndepFun shifts μ := uniform_group_independent
  have hW (i : Fin M) : Measurable (W i) :=
    (measurable_of_countable (fun z : ℤ => (Z i - z) / B)).comp (hshift (g i))
  have hmean (j : ℤ) : (∫ q, X j q ∂μ) = CountIntensity.jitterMean H Z B j :=
    uniform_occupancy_mean Z g B j
  have hvar := JitterVariance.jitter_variance_bound_unordered
    (μ := μ) Z g shifts hshift hind B hB J
  let E : (G → Fin H) → ℝ := fun q =>
    ∑ j ∈ J, (X j q - CountIntensity.jitterMean H Z B j) ^ 2
  have hE : (∫ q, E q ∂μ) = ∑ j ∈ J, variance (X j) μ := by
    rw [show (∫ q, E q ∂μ) = ∑ j ∈ J,
      ∫ q, (X j q - CountIntensity.jitterMean H Z B j) ^ 2 ∂μ from
        integral_finsetSum J (fun _ _ => Integrable.of_finite)]
    apply Finset.sum_congr rfl
    intro j _
    rw [variance_eq_integral (JitterVariance.occupancy_memLp hW j).aestronglyMeasurable.aemeasurable,
      hmean]
  obtain ⟨q, hq⟩ := exists_le_integral (μ := μ) (f := E) Integrable.of_finite
  rw [hE] at hq
  have hchoice := overflow_le_of_sq_error J (fun j => X j q)
    (CountIntensity.jitterMean H Z B) (B : ℝ) _ (hq.trans hvar)
  have hX (j : ℤ) : X j q =
      (CountIntensity.binCount (fun i => Z i - ((q (g i)).val : ℤ)) B j : ℝ) := by
    simp only [CountIntensity.binCount_cast, X, W, shifts,
      JitterVariance.occupancy, JitterVariance.binIndicator, JitterVariance.jitterBin]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : (Z i - ((q (g i)).val : ℤ)) / B = j <;>
      simp only [hij, ite_true, ite_false]
  refine ⟨q, ?_⟩
  simpa only [hX] using hchoice

end DistanceCounts.JitterSelection
end

/-! Finite support of actual integer bins and capacity-limited witness selection.
The ambient index set and its geometric points are never changed. -/

noncomputable section

open scoped BigOperators

namespace DistanceCounts.FiniteBinWindow

/-- A finite window of Euclidean integer quotients, including negative levels. -/
def window (lo hi B : ℤ) : Finset ℤ := Finset.Icc (lo / B) (hi / B)

/-- Euclidean remainder bounds locate every integer in its actual bin. -/
theorem ediv_bounds (y : ℤ) {B : ℤ} (hB : 0 < B) :
    y / B * B ≤ y ∧ y < (y / B + 1) * B := by
  have heq := Int.emod_add_mul_ediv y B
  have hlo := Int.emod_nonneg y hB.ne'
  have hhi := Int.emod_lt_of_pos y hB
  constructor <;> nlinarith

/-- Monotonicity here uses Euclidean division, not truncation toward zero. -/
theorem ediv_mono {x y B : ℤ} (hB : 0 < B) (hxy : x ≤ y) :
    x / B ≤ y / B := by
  have hx := ediv_bounds x hB
  have hy := ediv_bounds y hB
  by_contra h
  have hstep : y / B + 1 ≤ x / B := by omega
  have hmul := mul_le_mul_of_nonneg_right hstep hB.le
  nlinarith [hx.1, hy.2]

theorem mem_window {lo hi B y : ℤ} (hB : 0 < B)
    (hy : lo ≤ y ∧ y ≤ hi) : y / B ∈ window lo hi B := by
  exact Finset.mem_Icc.mpr ⟨ediv_mono hB hy.1, ediv_mono hB hy.2⟩

/-- At most the range length divided by the bin width, plus two endpoint bins. -/
theorem card_window_le {lo hi B : ℤ} (hlo : lo ≤ hi) (hB : 0 < B) :
    ((window lo hi B).card : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) / (B : ℝ) + 2 := by
  have hquot := ediv_mono hB hlo
  have hcard : ((window lo hi B).card : ℤ) = hi / B + 1 - lo / B :=
    Int.card_Icc_of_le _ _ (by omega)
  have hcardR : ((window lo hi B).card : ℝ) =
      ((hi / B : ℤ) : ℝ) + 1 - ((lo / B : ℤ) : ℝ) := by
    exact_mod_cast hcard
  have hloR : (lo : ℝ) < (((lo / B : ℤ) : ℝ) + 1) * (B : ℝ) := by
    exact_mod_cast (ediv_bounds lo hB).2
  have hhiR : ((hi / B : ℤ) : ℝ) * (B : ℝ) ≤ (hi : ℝ) := by
    exact_mod_cast (ediv_bounds hi hB).1
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hbound : ((window lo hi B).card : ℝ) - 2 ≤
      ((hi : ℝ) - (lo : ℝ)) / (B : ℝ) := by
    apply (le_div_iff₀ hBR).2
    nlinarith
  linarith


end DistanceCounts.FiniteBinWindow
end

/-! Actual fixed-parameter jitters and unary corrections on the unchanged ambient pins. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace DistanceCounts.FineFixedCorrection

/-- A deterministic window containing every possible row-jittered score. -/
def binWindow (K L B : ℕ) : Finset ℤ :=
  FiniteBinWindow.window (-3 * (L : ℤ) ^ 2) (((K : ℤ) + 5) * (L : ℤ) ^ 2) B

theorem card_binWindow_le (K L : ℕ) {B : ℕ} (hB : 0 < B) :
    ((binWindow K L B).card : ℝ) ≤
      ((K : ℝ) + 8) * (L : ℝ) ^ 2 / B + 2 := by
  have hlo : -3 * (L : ℤ) ^ 2 ≤ ((K : ℤ) + 5) * (L : ℤ) ^ 2 := by
    have hp : 0 ≤ ((K : ℤ) + 8) * (L : ℤ) ^ 2 := by positivity
    nlinarith
  have h := FiniteBinWindow.card_window_le hlo (show (0 : ℤ) < B by exact_mod_cast hB)
  change ((binWindow K L B).card : ℝ) ≤ _ at h
  convert h using 1 <;> push_cast <;> ring

/-- The good event and the actual coarse residual imply the score range. -/
theorem score_range {K L : ℕ} {δ E : ℝ}
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (hD : ∀ b, 0 ≤ D b ∧ D b ≤ (K : ℤ))
    (he : ∀ i, |FineData.error D Z0 i| ≤ (L : ℝ) ^ 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hE : 2 * E + 1 ≤ (L : ℝ) ^ 2)
    {a : ℝ × ℝ} (ha : a ∈ SkewParameters.good δ L E)
    (i : Fin K × GridPairs.Grid L) :
    -(2 * (L : ℤ) ^ 2) ≤ SkewScores.score δ Z0 i a ∧
      SkewScores.score δ Z0 i a ≤ ((K : ℤ) + 5) * (L : ℤ) ^ 2 := by
  exact SkewScores.score_range Z0 (fun b => (D b : ℝ)) (FineData.error D Z0)
    (FineData.decomposition D Z0) (fun b => by exact_mod_cast hD b)
    he hδ hδ1 hE ha i

/-- Every outcome of the full row-jitter product lies in the same finite window. -/
theorem jitter_mem_binWindow {K L H B : ℕ} {δ E : ℝ}
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (good : Finset (Fin K))
    (hD : ∀ b, 0 ≤ D b ∧ D b ≤ (K : ℤ))
    (he : ∀ i, |FineData.error D Z0 i| ≤ (L : ℝ) ^ 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hE : 2 * E + 1 ≤ (L : ℝ) ^ 2)
    (hH : H ≤ L ^ 2) (hB : 0 < B)
    {a : ℝ × ℝ} (ha : a ∈ SkewParameters.good δ L E)
    (q : Fin K × Fin L → Fin H) (i : Fin (good.card * L ^ 2)) :
    (SkewScores.score δ Z0 (FineIndex.ambient good i) a -
      ((q (FineIndex.group good i)).val : ℤ)) / (B : ℤ) ∈ binWindow K L B := by
  apply FiniteBinWindow.mem_window (by exact_mod_cast hB)
  have hz := score_range D Z0 hD he hδ hδ1 hE ha (FineIndex.ambient good i)
  have hq : ((q (FineIndex.group good i)).val : ℤ) < (H : ℤ) := by
    exact_mod_cast (q (FineIndex.group good i)).isLt
  have hq0 : (0 : ℤ) ≤ (q (FineIndex.group good i)).val := by positivity
  have hHr : (H : ℤ) ≤ (L : ℤ) ^ 2 := by exact_mod_cast hH
  constructor <;> linarith

/-- Exact intensity scaling and stability, with the square errors summed over all
original blocks. Restricting the witness family only decreases that nonnegative sum. -/
theorem integral_intensity_excess_le {K L H : ℕ} {δ E ω : ℝ}
    (hL : 0 < L) (hH : 0 < H) (hHL : H ≤ L ^ 2)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (good : Finset (Fin K)) (hgood : Set.InjOn D good)
    (hη : ∀ b p, |FineData.perturbation D Z0 H b p| ≤ 1)
    {a : ℝ × ℝ} (ha : a ∈ SkewParameters.good δ L E)
    (hsquare : (∑ b : Fin K, MesoscopicProjection.squareError L δ
      ((H : ℝ) / (L : ℝ) ^ 2) (FineData.perturbation D Z0 H b) a) ≤ ω) :
    (∫ t, max 0 (CountIntensity.intensity H
      (fun i : Fin (good.card * L ^ 2) =>
        SkewScores.score δ Z0 (FineIndex.ambient good i) a) t - 1)) ≤
      (L : ℝ) ^ 2 * (δ * good.card + Real.sqrt (6 * good.card * ω) +
        2 * good.card * (2 * E + 1) / H) := by
  letI : Nonempty (GridPairs.Grid L) := ⟨(⟨0, hL⟩, ⟨0, hL⟩)⟩
  let Dg : good → ℤ := fun b => D b.val
  let Zg : good → GridPairs.Grid L → ℤ := fun b p => SkewScores.score δ Z0 (b.val, p) a
  let η : good → GridPairs.Grid L → ℝ := fun b => FineData.perturbation D Z0 H b.val
  let w : good → GridPairs.Grid L → ℝ := fun b p =>
    ProjectionScaling.normalizedCenter H Zg b p - (Dg b : ℝ)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hm : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hLr
  have hh : 0 < (H : ℝ) / (L : ℝ) ^ 2 := div_pos hHr hm
  have hh1 : (H : ℝ) / (L : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_one hm).2
    exact_mod_cast hHL
  have hDg : Function.Injective Dg := by
    intro b c hbc
    exact Subtype.ext (hgood b.property c.property hbc)
  have hw (b : good) (p : GridPairs.Grid L) :
      |w b p - EmpiricalPairKernel.center L δ (η b) a p| ≤
        (2 * E + 1) / (L : ℝ) ^ 2 := by
    have he := SkewScores.score_error_le Z0 ha (b.val, p)
    rw [FineData.decomposition D Z0 (b.val, p)] at he
    have hn := ProjectionScaling.normalized_error hL (Zg b p) (D b.val)
      (FineData.error D Z0 (b.val, p)) (SkewParameters.alpha δ a)
      (SkewParameters.beta a) H (2 * E + 1) p.1 p.2 he
    simpa [w, ProjectionScaling.normalizedCenter, Dg, η, FineData.perturbation,
      EmpiricalPairKernel.center, ParameterKernel.projection, GridQuadrature.sample,
      SkewParameters.alpha, SkewParameters.beta, GridPairs.Grid, pow_two] using hn
  have hsub : (∑ b : good, MesoscopicProjection.squareError L δ
      ((H : ℝ) / (L : ℝ) ^ 2) (η b) a) ≤ ω := by
    change (∑ b : good, MesoscopicProjection.squareError L δ
      ((H : ℝ) / (L : ℝ) ^ 2) (FineData.perturbation D Z0 H b.val) a) ≤ ω
    rw [Finset.sum_coe_sort good (fun b : Fin K => MesoscopicProjection.squareError L δ
      ((H : ℝ) / (L : ℝ) ^ 2) (FineData.perturbation D Z0 H b) a)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun b _ _ => MesoscopicProjection.squareError_nonneg _ _ _ _ _)).trans hsquare
  have hstable := AggregateDensity.integral_aggregate_excess_le_stable hL Dg hDg
    hδ hδ1 hh hh1 η (fun b p => hη b.val p) ha.1 w hw
  have hsqrt : Real.sqrt (6 * (good.card : ℝ) *
      ∑ b : good, MesoscopicProjection.squareError L δ
        ((H : ℝ) / (L : ℝ) ^ 2) (η b) a) ≤ Real.sqrt (6 * good.card * ω) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsub (by positivity))
  simp only [Fintype.card_coe] at hstable
  have hcancel : 2 * (good.card : ℝ) * ((2 * E + 1) / (L : ℝ) ^ 2) /
      ((H : ℝ) / (L : ℝ) ^ 2) = 2 * good.card * (2 * E + 1) / H := by
    field_simp [hLr.ne', hHr.ne']
    <;> ring
  rw [hcancel] at hstable
  have hbound : (∫ t, max 0 (AggregateDensity.aggregate Dg
      ((H : ℝ) / (L : ℝ) ^ 2) w t - 1)) ≤
      δ * good.card + Real.sqrt (6 * good.card * ω) +
        2 * good.card * (2 * E + 1) / H := by
    linarith
  have hid (t : ℝ) : CountIntensity.intensity H
      (fun i : Fin (good.card * L ^ 2) =>
        SkewScores.score δ Z0 (FineIndex.ambient good i) a) t =
      ProjectionScaling.groupIntensity H Zg t := by
    rw [ProjectionScaling.intensity_eq_groupIntensity (FineIndex.witnessEquiv good)]
    simp only [FineIndex.ambient, Equiv.apply_symm_apply, Zg]
  simp_rw [hid]
  rw [ProjectionScaling.integral_groupIntensity_excess_degrees Dg Zg]
  exact mul_le_mul_of_nonneg_left hbound hm.le

theorem exists_bin_bound {K L H B : ℕ} {δ E ω : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hH : 0 < H) (hB : 0 < B)
    (hHL : H ≤ L ^ 2) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hE0 : 0 ≤ E) (hE : 2 * E + 1 ≤ (L : ℝ) ^ 2) (hω : 0 ≤ ω)
    (D : Fin K → ℤ) (Z0 : Fin K × GridPairs.Grid L → ℤ)
    (good : Finset (Fin K)) (hgood : Set.InjOn D good)
    (hD : ∀ b, 0 ≤ D b ∧ D b ≤ (K : ℤ))
    (he : ∀ i, |FineData.error D Z0 i| ≤ (L : ℝ) ^ 2)
    (hη : ∀ b p, |FineData.perturbation D Z0 H b p| ≤ 1)
    {a : ℝ × ℝ} (ha : a ∈ SkewParameters.good δ L E)
    (hsquare : (∑ b : Fin K, MesoscopicProjection.squareError L δ
      ((H : ℝ) / (L : ℝ) ^ 2) (FineData.perturbation D Z0 H b) a) ≤ ω)
    (hnear : RowPairAverage.count (SkewScores.score δ Z0) (B : ℤ) a /
      (L : ℝ) ^ 2 ≤ ω) :
    ∃ q : Fin K × Fin L → Fin H,
      (∀ i : Fin (good.card * L ^ 2),
        (SkewScores.score δ Z0 (FineIndex.ambient good i) a - ((q (FineIndex.group good i)).val : ℤ)) /
          (B : ℤ) ∈ binWindow K L B) ∧
      (∑ j ∈ binWindow K L B, max 0 ((CountIntensity.binCount
        (fun i => SkewScores.score δ Z0 (FineIndex.ambient good i) a -
          ((q (FineIndex.group good i)).val : ℤ)) (B : ℤ) j : ℝ) - (B : ℝ))) ≤
        (L : ℝ) ^ 2 * (δ * good.card + Real.sqrt (6 * good.card * ω) +
          2 * good.card * (2 * E + 1) / H) +
        Real.sqrt (((binWindow K L B).card : ℝ) * (good.card * (L : ℝ) ^ 2 +
          2 * ω * (L : ℝ) ^ 2)) := by
  let Z : Fin (good.card * L ^ 2) → ℤ := fun i =>
    SkewScores.score δ Z0 (FineIndex.ambient good i) a
  let g : Fin (good.card * L ^ 2) → Fin K × Fin L := FineIndex.group good
  let J := binWindow K L B
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hLr
  have hraw := integral_intensity_excess_le hL hH hHL hδ hδ1
    D Z0 good hgood hη ha hsquare
  have hmean := CountIntensity.sum_jitterMean_excess_le_integral hH Z hBz J
  have hmeanBound : (∑ j ∈ J, max 0 (CountIntensity.jitterMean H Z (B : ℤ) j -
      (B : ℝ))) ≤ (L : ℝ) ^ 2 * (δ * good.card + Real.sqrt (6 * good.card * ω) +
        2 * good.card * (2 * E + 1) / H) := hmean.trans hraw
  have hpairs := RowPairAverage.twice_reindexed_unordered_count_le
    (FineIndex.ambient good) (FineIndex.ambient_injective good)
    (SkewScores.score δ Z0) (B : ℤ) a
  have hnear' := (div_le_iff₀ hm).mp hnear
  have hvariance : ((good.card * L ^ 2 : ℕ) : ℝ) +
      2 * ((Finset.univ.filter (fun p : Fin (good.card * L ^ 2) ×
        Fin (good.card * L ^ 2) => p.1 < p.2 ∧ g p.1 = g p.2 ∧
          |Z p.1 - Z p.2| < (B : ℤ))).card : ℝ) ≤
      good.card * (L : ℝ) ^ 2 + 2 * ω * (L : ℝ) ^ 2 := by
    change 2 * ((Finset.univ.filter (fun p : Fin (good.card * L ^ 2) ×
      Fin (good.card * L ^ 2) => p.1 < p.2 ∧ g p.1 = g p.2 ∧
      |Z p.1 - Z p.2| < (B : ℤ))).card : ℝ) ≤ _ at hpairs
    push_cast
    nlinarith [mul_nonneg hω hm.le]
  obtain ⟨q, hq⟩ := JitterSelection.exists_jitter_overflow H hH Z g (B : ℤ) hBz J
  have hsqrt := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hvariance (show (0 : ℝ) ≤ J.card by positivity))
  have hoverflow : (∑ j ∈ J, max 0 ((CountIntensity.binCount
      (fun i => Z i - ((q (g i)).val : ℤ)) (B : ℤ) j : ℝ) - (B : ℝ))) ≤
      (L : ℝ) ^ 2 * (δ * good.card + Real.sqrt (6 * good.card * ω) +
        2 * good.card * (2 * E + 1) / H) +
      Real.sqrt ((J.card : ℝ) * (good.card * (L : ℝ) ^ 2 +
        2 * ω * (L : ℝ) ^ 2)) := hq.trans (add_le_add hmeanBound hsqrt)
  have hsupport (i : Fin (good.card * L ^ 2)) :
      (Z i - ((q (g i)).val : ℤ)) / (B : ℤ) ∈ J :=
    jitter_mem_binWindow D Z0 good hD he hδ hδ1 hE hHL hB ha q i
  exact ⟨q, hsupport, hoverflow⟩
end DistanceCounts.FineFixedCorrection
end

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace DistanceCounts.FixedWidth
open ConstructionScales

/-- Choose one width uniformly over the subsets of the K blocks. -/
private theorem choose_width (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℕ, 0 < W ∧ 2 * ((K : ℝ) + 8) * (K + 2) / W ≤ (δ / 4) ^ 2 := by
  obtain ⟨W, hW⟩ := exists_nat_gt (max 1 (2 * ((K : ℝ) + 8) * (K + 2) / (δ / 4) ^ 2))
  have hw : 0 < (W : ℝ) := (by norm_num : (0 : ℝ) < 1).trans
    ((le_max_left _ _).trans_lt hW)
  refine ⟨W, by exact_mod_cast hw, (div_le_iff₀ hw).mpr ?_⟩
  have h := (div_le_iff₀ (by positivity : 0 < (δ / 4) ^ 2)).mp ((le_max_right _ _).trans hW.le)
  linarith

/-- At a fixed width, the window contributes a bounded fraction of one block. -/
private theorem variance_bound {K L W G : ℕ} {δ ω : ℝ}
    (hδ : 0 < δ) (hw : 0 < W) (hWL : W ≤ L) (hG : G ≤ K)
    (hω : ω ≤ 1) (hwSize : 2 * ((K : ℝ) + 8) * (K + 2) / W ≤ (δ / 4)^2) :
    Real.sqrt (((FineFixedCorrection.binWindow K L W).card : ℝ) *
      (G * (L : ℝ)^2 + 2 * ω * (L : ℝ)^2)) ≤ (δ / 4) * (L : ℝ)^2 := by
  have hwr : 0 < (W : ℝ) := by exact_mod_cast hw
  have hwl : (W : ℝ) ≤ L := by exact_mod_cast hWL
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hsq : (L : ℝ) ≤ (L : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) L)]
  have htwo : 2 ≤ ((K : ℝ) + 8) * (L : ℝ)^2 / W := by
    apply (le_div_iff₀ hwr).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L : ℝ))]
  have hwin : ((FineFixedCorrection.binWindow K L W).card : ℝ) ≤
      2 * (((K : ℝ) + 8) * (L : ℝ)^2 / W) := by
    linarith [FineFixedCorrection.card_binWindow_le K L hw]
  have hG' : (G : ℝ) ≤ K := by exact_mod_cast hG
  have hmass : (G : ℝ) * (L : ℝ)^2 + 2 * ω * (L : ℝ)^2 ≤ ((K : ℝ) + 2) * (L : ℝ)^2 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ((FineFixedCorrection.binWindow K L W).card : ℝ) * (((K : ℝ) + 2) * (L : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ (2 * (((K : ℝ) + 8) * (L : ℝ)^2 / W)) * (((K : ℝ) + 2) * (L : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hwin (by positivity)
    _ = (2 * ((K : ℝ) + 8) * (K + 2) / W) * ((L : ℝ)^2)^2 := by ring
    _ ≤ (δ / 4)^2 * ((L : ℝ)^2)^2 := mul_le_mul_of_nonneg_right hwSize (sq_nonneg _)
    _ = _ := by ring

private theorem near_count_mono {K L : ℕ} (Z : RowPairAverage.Pin K L → (ℝ × ℝ) → ℤ)
    {A B : ℤ} (h : A ≤ B) (a : ℝ × ℝ) :
    RowPairAverage.count Z A a ≤ RowPairAverage.count Z B a := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_, hne, hh⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hh.trans_le h⟩

/-- A fixed-width overflow estimate for the rounded affine projection. -/
private theorem integer_bins {K W : ℕ} {δ : ℝ} (hK : 0 < K) (hW : 0 < W)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hwSize : 2 * ((K : ℝ) + 8) * (K + 2) / W ≤ (δ / 4)^2)
    (good : Finset (Fin K)) (hg : 0 < good.card) (D : Fin K → ℤ)
    (Z : (L : ℕ) → Fin K × GridPairs.Grid L → ℤ) {r : ℕ → ℝ}
    (hI : Set.InjOn D good) (hD : ∀ b, 0 ≤ D b ∧ D b ≤ (K : ℤ))
    (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ᶠ L : ℕ in atTop, ∀ i, |FineData.error D (Z L) i| ≤ r L * (L : ℝ)^2) :
    ∀ᶠ L : ℕ in atTop, ∃ a ∈ SkewParameters.good (δ / 4) L (E L),
      ∃ q : Fin K × Fin L → Fin (H L),
      let Y := fun i : Fin (good.card * L ^ 2) =>
        SkewScores.score (δ / 4) (Z L) (FineIndex.ambient good i) a - ((q (FineIndex.group good i)).val : ℤ)
      (∀ i, Y i / (W : ℤ) ∈ FineFixedCorrection.binWindow K L W) ∧
      (∑ j ∈ FineFixedCorrection.binWindow K L W,
        max 0 ((CountIntensity.binCount Y (W : ℤ) j : ℝ) - (W : ℝ))) ≤
        δ * good.card * (L : ℝ)^2 := by
  have hd : 0 < δ / 4 := by positivity
  have hd1 : δ / 4 < 1 := by linarith
  obtain ⟨ω, hω, hωt, hparams⟩ := FineParameterChoice.exists_parameters hK hd hd1 D Z hr herr
  have hquad : Tendsto (fun L => Real.sqrt (6 * (good.card : ℝ) * ω L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hωt.const_mul (6 * (good.card : ℝ)))
  have hdisc : Tendsto (fun L => 2 * (good.card : ℝ) * (2 * E L + 1) / (H L : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using tendsto_discrepancy_div_H.const_mul (2 * (good.card : ℝ))
  have hG : good.card ≤ K := (Finset.card_le_univ good).trans_eq (Fintype.card_fin _)
  have hG1 : (1 : ℝ) ≤ good.card := by exact_mod_cast hg
  filter_upwards [hparams, herr, eventually_pos hK, eventually_ge_atTop W,
    (tendsto_B hK).eventually (eventually_ge_atTop W),
    (tendsto_h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))),
    (tendsto_discrepancy_div_H.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))),
    (FineParameterChoice.tendsto_perturbationEnvelope hr).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hωt.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hquad.eventually (gt_mem_nhds hd), hdisc.eventually (gt_mem_nhds hd)] with
    L hparam he hp hWL hWB hh hsmall hpert hr1 hω1 h1 h2
  have hL : 0 < L := hW.trans_le hWL
  have hs : 0 < (L : ℝ)^2 := by positivity
  have hH : 0 < (H L : ℝ) := by exact_mod_cast hp.1
  have hHLr : (H L : ℝ) ≤ (L : ℝ)^2 := (div_le_one hs).mp hh.le
  have hHL : H L ≤ L^2 := by exact_mod_cast hHLr
  have hE : 2 * E L + 1 ≤ (L : ℝ)^2 := ((div_le_one hH).mp hsmall.le).trans hHLr
  have her (i) : |FineData.error D (Z L) i| ≤ (L : ℝ)^2 :=
    (he i).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) hs.le])
  have hη (b : Fin K) (p : GridPairs.Grid L) : |FineData.perturbation D (Z L) (H L) b p| ≤ 1 :=
    (FineParameterChoice.perturbation_le D (Z L) hL he b p).trans hpert.le
  obtain ⟨a, ha, hsquare, hnear⟩ := hparam
  have hnear' := (div_le_div_of_nonneg_right (near_count_mono
    (SkewScores.score (δ / 4) (Z L)) (by exact_mod_cast hWB : (W : ℤ) ≤ B K L) a) hs.le).trans hnear
  obtain ⟨q, hsupport, hbound⟩ := FineFixedCorrection.exists_bin_bound hK hL hp.1 hW hHL hd hd1
    (by unfold E; positivity) hE (hω L) D (Z L) good hI hD her hη ha hsquare hnear'
  refine ⟨a, ha, q, hsupport, hbound.trans ?_⟩
  have hvar := variance_bound hδ hW hWL hG hω1.le hwSize
  have hcg : δ / 4 ≤ δ / 4 * (good.card : ℝ) := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hG1)]
  have hsub : (δ / 4) * good.card + Real.sqrt (6 * good.card * ω L) +
      2 * good.card * (2 * E L + 1) / H L ≤ δ * good.card - δ / 4 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hsub hs.le, hvar]

private theorem overflow_of_integer_bins {ι : Type*} [DecidableEq ι] {M W : ℕ}
    (S : Finset ι) (v : Fin M → ι) (hv : Function.Injective v) (hS : univ.image v = S)
    (s : ι → ℝ) (Y : Fin M → ℤ) (hs : ∀ i, s (v i) = (Y i : ℝ))
    (J : Finset ℤ) (hJ : ∀ i, Y i / (W : ℤ) ∈ J) :
    ((∑ j ∈ S.image (fun u => ⌊s u / W⌋),
      ((S.filter (fun u => ⌊s u / W⌋ = j)).card - W) : ℕ) : ℝ) ≤
    ∑ j ∈ J, max 0 ((CountIntensity.binCount Y W j : ℝ) - (W : ℝ)) := by
  classical
  have hb (i) : ⌊s (v i) / W⌋ = Y i / (W : ℤ) := by rw [hs, Int.floor_div_natCast, Int.floor_intCast]
  have hsub : S.image (fun u => ⌊s u / W⌋) ⊆ J := by
    rintro j hj
    rw [← hS, image_image] at hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    simpa only [Function.comp_apply, hb] using hJ i
  have hc (j : ℤ) : (S.filter (fun u => ⌊s u / W⌋ = j)).card = CountIntensity.binCount Y W j := by
    rw [← hS, filter_image, card_image_of_injective _ hv]
    simp only [hb, CountIntensity.binCount]
  push_cast
  refine (sum_le_sum fun j _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => le_max_left (0 : ℝ) _))
  rw [hc]
  by_cases h : W ≤ CountIntensity.binCount Y W j
  · rw [Nat.cast_sub h]; exact le_max_right _ _
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; exact le_max_left _ _

/-- Compensation when replacing a real slope by its integer ceiling. -/
private def stripShift {L : ℕ} (a : ℝ) (j : Fin L) : ℕ :=
  (⌈a⌉ * (j.val : ℤ) - ⌊a * (j.val : ℝ)⌋).toNat

private theorem stripShift_spec {L : ℕ} (a : ℝ) (j : Fin L) :
    (stripShift a j : ℝ) = (⌈a⌉ : ℤ) * (j.val : ℝ) - (⌊a * (j.val : ℝ)⌋ : ℤ) ∧
      stripShift a j ≤ L := by
  have hj : (0 : ℝ) ≤ j.val := by positivity
  have hjL : (j.val : ℝ) + 1 ≤ L := by exact_mod_cast j.isLt
  have hlo := mul_le_mul_of_nonneg_right (Int.le_ceil a) hj
  have hhi := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one a).le hj
  let d : ℤ := ⌈a⌉ * (j.val : ℤ) - ⌊a * (j.val : ℝ)⌋
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ (d : ℝ) := by
      dsimp [d]; push_cast; linarith [Int.floor_le (a * (j.val : ℝ))]
    exact_mod_cast this
  have hdL : d ≤ (L : ℤ) := by
    have : (d : ℝ) ≤ L := by
      dsimp [d]; push_cast; nlinarith [Int.lt_floor_add_one (a * (j.val : ℝ))]
    exact_mod_cast this
  have he : (stripShift a j : ℤ) = d := Int.toNat_of_nonneg hd0
  exact ⟨by exact_mod_cast he, (Int.toNat_le.mpr hdL)⟩

private theorem rounded_score {K L H : ℕ} (Z : Fin K × GridPairs.Grid L → ℤ)
    (d : ℝ) (a : ℝ × ℝ) (q : Fin K × Fin L → Fin H) (u : Fin K × GridPairs.Grid L) :
    let A := SkewParameters.alpha d a * L
    let B := SkewParameters.beta a * L
    (Z u : ℝ) + (⌈A⌉ : ℤ) * (u.2.1.val : ℝ) + (⌈B⌉ : ℤ) * (u.2.2.val : ℝ) -
        (stripShift A u.2.1 : ℝ) - ((stripShift B u.2.2 + (q (u.1, u.2.2)).val : ℕ) : ℝ) =
      ((SkewScores.score d Z u a - ((q (u.1, u.2.2)).val : ℤ) : ℤ) : ℝ) := by
  dsimp only
  rw [Nat.cast_add, (stripShift_spec _ _).1, (stripShift_spec _ _).1]
  simp only [SkewScores.score, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

end DistanceCounts.FixedWidth
open DistanceCounts DistanceCounts.FixedWidth

theorem proof_H2 : OMA.R_Erdos653_erdos_653_R2.H2 := by
  classical
  intro t δ ht hδ hδ1
  let K := t ^ 2
  have hK : 0 < K := pow_pos ht _
  obtain ⟨W, hW, hwSize⟩ := choose_width K hδ
  refine ⟨W, hW, ?_⟩
  intro good D Z r hI hD hr herr
  by_cases hempty : good = ∅
  · subst good
    filter_upwards with L
    refine ⟨0, L, fun _ _ => 0, fun _ _ => 0, ⟨le_rfl, by positivity⟩,
      ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) L]⟩, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
    change ((∑ j ∈ ((∅ : Finset (Fin t × Fin t)).product (univ : Finset (GridPairs.Grid L))).image _,
      _ : ℕ) : ℝ) ≤ δ * ((∅ : Finset (Fin t × Fin t)).card : ℝ) * (L : ℝ)^2
    simp
  let e : (Fin t × Fin t) ≃ Fin K := Fintype.equivFinOfCardEq (by simp [K, pow_two])
  let g := good.map e.toEmbedding
  let D' : Fin K → ℤ := fun b => D (e.symm b)
  let Z' (L : ℕ) (u : Fin K × GridPairs.Grid L) := Z L (e.symm u.1, u.2)
  have hcard : g.card = good.card := card_map _
  have hin (b : Fin K) : b ∈ g ↔ e.symm b ∈ good := by
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_map.mp h
      simpa using hx
    · intro h
      exact mem_map.mpr ⟨e.symm b, h, e.apply_symm_apply b⟩
  have hi' : Set.InjOn D' g := fun _ h₁ _ h₂ he =>
    e.symm.injective (hI ((hin _).mp h₁) ((hin _).mp h₂) he)
  have hd' (b : Fin K) : 0 ≤ D' b ∧ D' b ≤ (K : ℤ) := by
    simpa [D', K] using hD (e.symm b)
  have herr' : ∀ᶠ L : ℕ in atTop, ∀ u, |FineData.error D' (Z' L) u| ≤ r L * (L : ℝ)^2 := by
    filter_upwards [herr] with L h u
    exact h (e.symm u.1, u.2)
  have hg : 0 < g.card := hcard.symm ▸ Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  filter_upwards [integer_bins hK hW hδ hδ1 hwSize g hg D' Z' hi' hd' hr herr',
    eventually_ge_atTop 1] with L hL hL1
  obtain ⟨a, ha, q, hsupport, hsum⟩ := hL
  let A := SkewParameters.alpha (δ / 4) a * L
  let B := SkewParameters.beta a * L
  have hLr : 0 ≤ (L : ℝ) := by positivity
  have hA : 0 ≤ A ∧ A ≤ L := by
    have h : 0 ≤ SkewParameters.alpha (δ / 4) a ∧ SkewParameters.alpha (δ / 4) a ≤ 1 := by
      unfold SkewParameters.alpha
      constructor <;> linarith [ha.1.1.1, ha.1.1.2]
    exact ⟨mul_nonneg h.1 hLr, by simpa [A] using mul_le_mul_of_nonneg_right h.2 hLr⟩
  have hB : (L : ℝ) ≤ B ∧ B ≤ 2 * (L : ℝ) := by
    have h : 1 ≤ SkewParameters.beta a ∧ SkewParameters.beta a ≤ 2 := by
      unfold SkewParameters.beta
      constructor <;> linarith [ha.1.2.1, ha.1.2.2]
    exact ⟨by simpa [B] using mul_le_mul_of_nonneg_right h.1 hLr,
      mul_le_mul_of_nonneg_right h.2 hLr⟩
  let wx (_ : Fin t × Fin t) (j : Fin L) := stripShift A j
  let wy (u : Fin t × Fin t) (j : Fin L) := stripShift B j + (q (e u, j)).val
  have hHL : ConstructionScales.H L ≤ L := by
    unfold ConstructionScales.H
    apply Nat.floor_le_of_le
    refine Real.sqrt_le_iff.mpr ⟨hLr, ?_⟩
    have h : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hLr]
  refine ⟨(⌈A⌉ : ℤ), (⌈B⌉ : ℤ), wx, wy,
    ⟨hA.1.trans (Int.le_ceil A), ?_⟩, ⟨hB.1.trans (Int.le_ceil B), ?_⟩, ?_, ?_⟩
  · exact_mod_cast (Int.ceil_le.mpr (by simpa using hA.2) : ⌈A⌉ ≤ (L : ℤ))
  · exact_mod_cast (Int.ceil_le.mpr (by exact_mod_cast hB.2) : ⌈B⌉ ≤ 2 * (L : ℤ))
  · intro u j
    have hq := (q (e u, j)).isLt
    dsimp only [wx, wy]
    have hx := (stripShift_spec A j).2
    have hy := (stripShift_spec B j).2
    omega
  · let decode : (Fin K × GridPairs.Grid L) ≃ ((Fin t × Fin t) × GridPairs.Grid L) :=
      e.symm.prodCongr (Equiv.refl _)
    have hdecode (u : Fin K × GridPairs.Grid L) : decode u = (e.symm u.1, u.2) := by
      cases u; rfl
    let v := decode ∘ FineIndex.ambient (L := L) g
    have hv : Function.Injective v := decode.injective.comp (FineIndex.ambient_injective g)
    have hvS : univ.image v = good.product (univ : Finset (GridPairs.Grid L)) := by
      apply eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu
        exact mem_product.mpr ⟨(hin _).mp (FineIndex.ambient_mem g i), mem_univ _⟩
      · simp [card_image_of_injective _ hv, hcard, GridPairs.Grid, pow_two]
    let s (u : (Fin t × Fin t) × GridPairs.Grid L) : ℝ :=
      Z L u + (⌈A⌉ : ℤ) * (u.2.1.val : ℝ) + (⌈B⌉ : ℤ) * (u.2.2.val : ℝ) -
        wx u.1 u.2.1 - wy u.1 u.2.2
    let Y (i : Fin (g.card * L^2)) := SkewScores.score (δ / 4) (Z' L) (FineIndex.ambient g i) a -
      ((q (FineIndex.group g i)).val : ℤ)
    have hmatch (i) : s (v i) = (Y i : ℝ) := by
      simpa [s, v, hdecode, Z', wx, wy, Y, A, B, FineIndex.group] using
        rounded_score (Z' L) (δ / 4) a q (FineIndex.ambient g i)
    have h := overflow_of_integer_bins _ v hv hvS s Y hmatch _ hsupport
    exact h.trans (hcard ▸ hsum)
end
end

theorem OMA.solution : type_of% @Erdos653.erdos_653 :=
  OMA.R_Erdos653_erdos_653_R2.main proof_H1 proof_H2
