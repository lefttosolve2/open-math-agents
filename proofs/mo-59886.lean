import OMAStatements.S_mo_59886
import Mathlib

/-
Disproof.  Take n = 6, k = 2 and the distribution on bit vectors of length 6 that puts
weight 1/25 on the zero vector and 4/25 on each of the six vectors of Hamming weight 5.
It is pairwise independent with marginal 4/5.  With F y = -(51/125) * (sum of the coordinates),
which is linear (hence convex) and Lipschitz with constant (51/125) * sqrt 6 < 1, the value
M = -51/25 is a median, and for t = 2 the tail mass is 1/25 > 2 * exp (-4).
-/

namespace Mo59886

open OMA.S_mo_59886

def cnt (x : Fin 6 → Bool) : ℕ :=
  (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat + (x 5).toNat

def wq (x : Fin 6 → Bool) : ℚ :=
  if cnt x = 0 then 1 / 25 else if cnt x = 5 then 4 / 25 else 0

def fq (x : Fin 6 → Bool) : ℚ := -(51 / 125) * (cnt x : ℚ)

noncomputable def F (y : EuclideanSpace ℝ (Fin 6)) : ℝ := -(51 / 125) * ∑ i, y i

lemma wq_nonneg (x : Fin 6 → Bool) : 0 ≤ wq x := by
  unfold wq; split_ifs <;> norm_num

lemma wq_sum : ∑ x, wq x = 1 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma wq_indep : ∀ (S : Finset (Fin 6)) (b : Fin 6 → Bool), S.card ≤ 2 →
    ∑ x, (if ∀ i ∈ S, x i = b i then wq x else 0) =
      ∏ i ∈ S, ∑ x, (if x i = b i then wq x else 0) := by
  decide +kernel

lemma med1 : (1 / 2 : ℚ) ≤ ∑ x, (if fq x ≤ -51 / 25 then wq x else 0) := by decide +kernel

lemma med2 : (1 / 2 : ℚ) ≤ ∑ x, (if -51 / 25 ≤ fq x then wq x else 0) := by decide +kernel

lemma tail : ∑ x, (if 2 < |fq x - (-51 / 25)| then wq x else 0) = 1 / 25 := by decide +kernel

lemma cast_sum_ite (P : (Fin 6 → Bool) → Prop) [DecidablePred P] :
    ∑ x, (if P x then ((wq x : ℚ) : ℝ) else 0) =
      ((∑ x, (if P x then wq x else 0) : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp

lemma F_pt (x : Fin 6 → Bool) : F (pt x) = ((fq x : ℚ) : ℝ) := by
  have hb : ∀ b : Bool, ((b.toNat : ℕ) : ℝ) = if b then (1 : ℝ) else 0 := by
    intro b; cases b <;> simp
  simp only [F, pt, fq, cnt, Fin.sum_univ_six]
  push_cast
  simp only [hb]

lemma F_convex : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ _
  apply le_of_eq
  simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

lemma F_lip : LipschitzWith 1 F := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, EuclideanSpace.dist_eq]
  have hcs : (∑ i, (x i - y i)) ^ 2 ≤ 6 * ∑ i, (x i - y i) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 6)))
      (f := fun i => x i - y i)
    simpa using this
  have hF : F x - F y = -(51 / 125) * ∑ i, (x i - y i) := by
    simp only [F, Finset.sum_sub_distrib]; ring
  have hQ : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hd : ∑ i, dist (x i) (y i) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.dist_eq, sq_abs]
  rw [hF, hd]
  apply Real.abs_le_sqrt
  nlinarith

lemma exp_bound : 2 * Real.exp (-((2 : ℝ) ^ 2)) < 1 / 25 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h50 : (50 : ℝ) < Real.exp 4 := by
    rw [h4]
    calc (50 : ℝ) < 2.7 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := by gcongr
  have he : Real.exp (-((2 : ℝ) ^ 2)) = (Real.exp 4)⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [he]
  have hinv : (Real.exp 4)⁻¹ < (50 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h50
  norm_num at hinv
  linarith

end Mo59886

open Mo59886 OMA.S_mo_59886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro h
  have hnn : ∀ x : Fin 6 → Bool, (0 : ℝ) ≤ ((wq x : ℚ) : ℝ) := fun x => by
    exact_mod_cast wq_nonneg x
  have hsum : ∑ x, ((wq x : ℚ) : ℝ) = 1 := by exact_mod_cast wq_sum
  have hind : ∀ (S : Finset (Fin 6)) (b : Fin 6 → Bool), S.card ≤ 2 →
      ∑ x, (if ∀ i ∈ S, x i = b i then ((wq x : ℚ) : ℝ) else 0) =
        ∏ i ∈ S, ∑ x, (if x i = b i then ((wq x : ℚ) : ℝ) else 0) := by
    intro S b hS
    have hr : ∀ i : Fin 6, ∑ x : Fin 6 → Bool, (if x i = b i then ((wq x : ℚ) : ℝ) else 0) =
        ((∑ x : Fin 6 → Bool, (if x i = b i then wq x else 0) : ℚ) : ℝ) :=
      fun i => cast_sum_ite (fun x => x i = b i)
    rw [cast_sum_ite (fun x => ∀ i ∈ S, x i = b i), wq_indep S b hS, Rat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => (hr i).symm)
  have hm1 : (1 / 2 : ℝ) ≤
      ∑ x, (if fq x ≤ -51 / 25 then ((wq x : ℚ) : ℝ) else 0) := by
    rw [cast_sum_ite (fun x => fq x ≤ -51 / 25)]
    have h2 := (Rat.cast_le (K := ℝ)).mpr med1
    refine le_trans (le_of_eq ?_) h2
    norm_num
  have hm2 : (1 / 2 : ℝ) ≤
      ∑ x, (if -51 / 25 ≤ fq x then ((wq x : ℚ) : ℝ) else 0) := by
    rw [cast_sum_ite (fun x => -51 / 25 ≤ fq x)]
    have h2 := (Rat.cast_le (K := ℝ)).mpr med2
    refine le_trans (le_of_eq ?_) h2
    norm_num
  have htail : ∑ x, (if 2 < |fq x - (-51 / 25)| then ((wq x : ℚ) : ℝ) else 0) = 1 / 25 := by
    rw [cast_sum_ite (fun x => 2 < |fq x - (-51 / 25)|), tail]
    norm_num
  have c1 : ∀ x : Fin 6 → Bool, (F (pt x) ≤ (-51 / 25 : ℝ)) ↔ fq x ≤ -51 / 25 := by
    intro x
    rw [F_pt]
    constructor
    · intro hx; exact_mod_cast hx
    · intro hx; exact_mod_cast hx
  have c2 : ∀ x : Fin 6 → Bool, ((-51 / 25 : ℝ) ≤ F (pt x)) ↔ -51 / 25 ≤ fq x := by
    intro x
    rw [F_pt]
    constructor
    · intro hx; exact_mod_cast hx
    · intro hx; exact_mod_cast hx
  have c3 : ∀ x : Fin 6 → Bool,
      ((2 : ℝ) < |F (pt x) - (-51 / 25 : ℝ)|) ↔ 2 < |fq x - (-51 / 25)| := by
    intro x
    rw [F_pt]
    constructor
    · intro hx; exact_mod_cast hx
    · intro hx; exact_mod_cast hx
  have key := h 6 2 le_rfl (fun x => ((wq x : ℚ) : ℝ)) hnn (by convert hsum)
    (by intro S b hS; convert hind S b hS) F F_convex F_lip (-51 / 25)
    (by
      refine le_of_le_of_eq hm1 (Finset.sum_congr rfl (fun x _ => ?_))
      exact if_congr (c1 x).symm rfl rfl)
    (by
      refine le_of_le_of_eq hm2 (Finset.sum_congr rfl (fun x _ => ?_))
      exact if_congr (c2 x).symm rfl rfl)
    2 (by norm_num)
  have hk : ∑ x : Fin 6 → Bool, (if (2 : ℝ) < |F (pt x) - (-51 / 25 : ℝ)| then
      ((wq x : ℚ) : ℝ) else 0) = 1 / 25 := by
    rw [← htail]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact if_congr (c3 x) rfl rfl
  rw [hk] at key
  have := exp_bound
  linarith
