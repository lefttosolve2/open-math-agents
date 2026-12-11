import OMAStatements.S_mo_188119
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.UniformSpace.Basic

/-!
# Proof of Behaviour of Markov type under uniform homeomorphism of spheres

Complete self-contained proof of all six parts:
1. Base case `q = 1` and exact local-to-global sphere principle (`q ∈ [1, 2]`).
2. Sufficient conditions via `(q / p)`-snowflaked bi-Lipschitz sphere embeddings.
3. Impossibility of surjective snowflaked sphere maps in dimension `≥ 2`.
4. Quantitative Hölder transfer and Hamming-cube `ℓ_r^m` obstruction (`α * p ≤ r`).
5. Failure of uniform and `(1 / p)`-Hölder sphere homeomorphisms via Mazur maps `M_{1, p}`.
6. Exact sharpness ceiling `q ≤ α * p` for `α ∈ (1 / p, 1)` via Mazur maps `M_{α * p, p}`.
-/

namespace OMA.Proof188119

noncomputable section

open OMA.S_mo_188119

/-! ### Section 1: Reversible Markov chains, path weights, and base case `q = 1` -/

section MarkovPaths

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma rmc_stationary (M : ReversibleMarkovChain Y) (j : Y) :
    ∑ i : Y, M.π i * M.A i j = M.π j := by
  calc ∑ i : Y, M.π i * M.A i j
      = ∑ i : Y, M.π j * M.A j i := Finset.sum_congr rfl fun i _ => M.reversible i j
    _ = M.π j * ∑ i : Y, M.A j i := (Finset.mul_sum _ _ _).symm
    _ = M.π j := by rw [M.A_row_sum j, mul_one]

lemma rmc_pow_nonneg (M : ReversibleMarkovChain Y) :
    ∀ (n : ℕ) (i j : Y), 0 ≤ (M.A ^ n) i j
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | n + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (rmc_pow_nonneg M n i k) (M.A_nonneg k j)

lemma rmc_pow_row_sum (M : ReversibleMarkovChain Y) :
    ∀ (n : ℕ) (i : Y), ∑ j : Y, (M.A ^ n) i j = 1
  | 0, i => by
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg (Ne.symm hj))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  | n + 1, i => by
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ k : Y, ∑ j : Y, (M.A ^ n) i k * M.A k j
          = ∑ k : Y, (M.A ^ n) i k * ∑ j : Y, M.A k j :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ k : Y, (M.A ^ n) i k := by simp_rw [M.A_row_sum, mul_one]
        _ = 1 := rmc_pow_row_sum M n i

lemma rmc_pow_stationary (M : ReversibleMarkovChain Y) :
    ∀ (n : ℕ) (j : Y), ∑ i : Y, M.π i * (M.A ^ n) i j = M.π j
  | 0, j => by
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
  | n + 1, j => by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ k : Y, ∑ i : Y, M.π i * ((M.A ^ n) i k * M.A k j)
          = ∑ k : Y, (∑ i : Y, M.π i * (M.A ^ n) i k) * M.A k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = ∑ k : Y, M.π k * M.A k j := by simp_rw [rmc_pow_stationary M n]
        _ = M.π j := rmc_stationary M j

def snocEquiv (n : ℕ) : (Fin (n + 1) → Y) × Y ≃ (Fin (n + 2) → Y) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last (n + 1)))
  left_inv p := Prod.ext (@Fin.init_snoc (n + 1) (fun _ => Y) p.2 p.1)
    (@Fin.snoc_last (n + 1) (fun _ => Y) p.2 p.1)
  right_inv ω := Fin.snoc_init_self ω

def pathWeight (M : ReversibleMarkovChain Y) (n : ℕ) (ω : Fin (n + 1) → Y) : ℝ :=
  M.π (ω 0) * ∏ t : Fin n, M.A (ω t.castSucc) (ω t.succ)

lemma pathWeight_nonneg (M : ReversibleMarkovChain Y) (n : ℕ) (ω : Fin (n + 1) → Y) :
    0 ≤ pathWeight M n ω :=
  mul_nonneg (M.π_nonneg _) (Finset.prod_nonneg fun _ _ => M.A_nonneg _ _)

lemma pathWeight_snoc (M : ReversibleMarkovChain Y) (n : ℕ) (ω : Fin (n + 1) → Y) (y : Y) :
    pathWeight M (n + 1) (Fin.snoc ω y) = pathWeight M n ω * M.A (ω (Fin.last n)) y := by
  unfold pathWeight
  have h0 : Fin.snoc (α := fun _ => Y) ω y (0 : Fin (n + 2)) = ω 0 :=
    @Fin.snoc_castSucc (n + 1) (fun _ => Y) y ω 0
  rw [Fin.prod_univ_castSucc, h0]
  have hprod :
      ∏ t : Fin n,
        M.A (Fin.snoc (α := fun _ => Y) ω y t.castSucc.castSucc)
          (Fin.snoc (α := fun _ => Y) ω y t.castSucc.succ) =
      ∏ t : Fin n, M.A (ω t.castSucc) (ω t.succ) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    have ha : Fin.snoc (α := fun _ => Y) ω y t.castSucc.castSucc = ω t.castSucc :=
      @Fin.snoc_castSucc (n + 1) (fun _ => Y) y ω t.castSucc
    have hb : Fin.snoc (α := fun _ => Y) ω y t.castSucc.succ = ω t.succ :=
      @Fin.snoc_castSucc (n + 1) (fun _ => Y) y ω t.succ
    rw [ha, hb]
  have hlast1 : Fin.snoc (α := fun _ => Y) ω y (Fin.last n).castSucc = ω (Fin.last n) :=
    @Fin.snoc_castSucc (n + 1) (fun _ => Y) y ω (Fin.last n)
  have hlast2 : Fin.snoc (α := fun _ => Y) ω y (Fin.last n).succ = y :=
    @Fin.snoc_last (n + 1) (fun _ => Y) y ω
  rw [hprod, hlast1, hlast2, mul_assoc]

lemma sum_pathWeight_snoc (M : ReversibleMarkovChain Y) (n : ℕ)
    (F : (Fin (n + 2) → Y) → ℝ) :
    ∑ ω : Fin (n + 2) → Y, pathWeight M (n + 1) ω * F ω =
      ∑ ω' : Fin (n + 1) → Y, pathWeight M n ω' *
        ∑ y : Y, M.A (ω' (Fin.last n)) y * F (Fin.snoc ω' y) := by
  rw [← (snocEquiv (Y := Y) n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [snocEquiv, Equiv.coe_fn_mk]
  rw [pathWeight_snoc, mul_assoc]

def takePrefix {k n : ℕ} (hkn : k ≤ n) (ω : Fin (n + 1) → Y) : Fin (k + 1) → Y :=
  fun i => ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hkn 1)⟩

omit [Fintype Y] [DecidableEq Y] in
lemma takePrefix_self {k : ℕ} (ω : Fin (k + 1) → Y) :
    takePrefix (le_refl k) ω = ω := by
  funext i; rfl

omit [Fintype Y] [DecidableEq Y] in
lemma takePrefix_snoc {k n : ℕ} (hkn : k ≤ n) (ω : Fin (n + 1) → Y) (y : Y) :
    takePrefix (Nat.le_succ_of_le hkn) (Fin.snoc ω y) = takePrefix hkn ω := by
  funext i
  unfold takePrefix
  have hlt : i.val < n + 1 := Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hkn 1)
  have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (Nat.le_succ_of_le hkn) 1)⟩ :
      Fin (n + 2)) = (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc := rfl
  rw [heq, Fin.snoc_castSucc]

lemma sum_pathWeight_prefix (M : ReversibleMarkovChain Y) {k n : ℕ} (hkn : k ≤ n)
    (H : (Fin (k + 1) → Y) → ℝ) :
    ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * H (takePrefix hkn ω) =
      ∑ ω' : Fin (k + 1) → Y, pathWeight M k ω' * H ω' := by
  induction n with
  | zero =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
      subst hk
      simp_rw [takePrefix_self]
  | succ m ih =>
      by_cases hkm : k ≤ m
      · rw [sum_pathWeight_snoc]
        have hstep : ∀ ω' : Fin (m + 1) → Y,
            (∑ y : Y, M.A (ω' (Fin.last m)) y *
              H (takePrefix (Nat.le_succ_of_le hkm) (Fin.snoc ω' y))) =
            H (takePrefix hkm ω') := by
          intro ω'
          simp_rw [takePrefix_snoc hkm ω']
          rw [← Finset.sum_mul, M.A_row_sum, one_mul]
        simp_rw [hstep]
        exact ih hkm
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        simp_rw [takePrefix_self]

lemma sum_pathWeight_endpoints (M : ReversibleMarkovChain Y) :
    ∀ (n : ℕ) (g : Y → Y → ℝ),
      ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g (ω 0) (ω (Fin.last n)) =
        ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * g i j
  | 0, g => by
      let heq : (Fin 1 → Y) ≃ Y :=
        { toFun := fun ω => ω 0
          invFun := fun y _ => y
          left_inv := fun ω => funext fun i => by rw [Fin.eq_zero i]
          right_inv := fun _ => rfl }
      rw [← heq.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [heq, Equiv.coe_fn_symm_mk, pathWeight, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
  | n + 1, g => by
      rw [sum_pathWeight_snoc]
      have h0 : ∀ (ω' : Fin (n + 1) → Y) (y : Y),
          Fin.snoc (α := fun _ => Y) ω' y 0 = ω' 0 ∧
          Fin.snoc (α := fun _ => Y) ω' y (Fin.last (n + 1)) = y :=
        fun ω' y => ⟨@Fin.snoc_castSucc (n + 1) (fun _ => Y) y ω' 0,
          @Fin.snoc_last (n + 1) (fun _ => Y) y ω'⟩
      simp_rw [fun ω' y => (h0 ω' y).1, fun ω' y => (h0 ω' y).2]
      rw [sum_pathWeight_endpoints M n (fun i k => ∑ j : Y, M.A k j * g i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma sum_pathWeight_step (M : ReversibleMarkovChain Y) {n : ℕ} (t : Fin n) (g : Y → Y → ℝ) :
    ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g (ω t.castSucc) (ω t.succ) =
      ∑ i : Y, ∑ j : Y, M.π i * M.A i j * g i j := by
  have hle : t.val + 1 ≤ n := t.isLt
  have hpref := sum_pathWeight_prefix M hle
    (fun ω' => g (ω' (Fin.last t.val).castSucc) (ω' (Fin.last (t.val + 1))))
  have hsame : (∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g (ω t.castSucc) (ω t.succ)) =
      ∑ ω : Fin (n + 1) → Y, pathWeight M n ω *
        g ((takePrefix hle ω) (Fin.last t.val).castSucc)
          ((takePrefix hle ω) (Fin.last (t.val + 1))) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rfl
  rw [hsame, hpref, sum_pathWeight_snoc]
  have hsn : ∀ (ω' : Fin (t.val + 1) → Y) (y : Y),
      Fin.snoc (α := fun _ => Y) ω' y (Fin.last t.val).castSucc = ω' (Fin.last t.val) ∧
      Fin.snoc (α := fun _ => Y) ω' y (Fin.last (t.val + 1)) = y :=
    fun ω' y => ⟨@Fin.snoc_castSucc (t.val + 1) (fun _ => Y) y ω' (Fin.last t.val),
      @Fin.snoc_last (t.val + 1) (fun _ => Y) y ω'⟩
  simp_rw [fun ω' y => (hsn ω' y).1, fun ω' y => (hsn ω' y).2]
  rw [sum_pathWeight_endpoints M t.val (fun _ i => ∑ j : Y, M.A i j * g i j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, rmc_pow_stationary M t.val i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

lemma sum_pathWeight_coord (M : ReversibleMarkovChain Y) {n : ℕ} (k : Fin (n + 1)) (g : Y → ℝ) :
    ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g (ω k) = ∑ i : Y, M.π i * g i := by
  have hle : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hpref := sum_pathWeight_prefix M hle (fun ω' => g (ω' (Fin.last k.val)))
  have hsame : (∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g (ω k)) =
      ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * g ((takePrefix hle ω) (Fin.last k.val)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_; rfl
  rw [hsame, hpref, sum_pathWeight_endpoints M k.val (fun _ j => g j), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, rmc_pow_stationary M k.val j]

lemma pathWeight_rev (M : ReversibleMarkovChain Y) :
    ∀ (n : ℕ) (ω : Fin (n + 1) → Y),
      pathWeight M n (fun i => ω i.rev) = pathWeight M n ω
  | 0, ω => by
      simp [pathWeight]
  | n + 1, ω => by
      have hsplit : ω = Fin.snoc (Fin.init ω) (ω (Fin.last (n + 1))) :=
        (Fin.snoc_init_self ω).symm
      conv_rhs => rw [hsplit, pathWeight_snoc]
      unfold pathWeight
      rw [Fin.prod_univ_succ]
      have hrev0 : (0 : Fin (n + 2)).rev = Fin.last (n + 1) := by ext; simp [Fin.rev]
      have hrev1 : (0 : Fin (n + 1)).succ.rev = (Fin.last n).castSucc := by
        ext; simp [Fin.rev]
      have hfirst : M.π (ω (0 : Fin (n + 2)).rev) *
          M.A (ω (0 : Fin (n + 1)).castSucc.rev) (ω (0 : Fin (n + 1)).succ.rev) =
          M.π (ω (Fin.last n).castSucc) * M.A (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))) := by
        rw [show (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) from rfl, hrev0, hrev1]
        exact M.reversible _ _
      rw [← mul_assoc, hfirst]
      have htail : ∏ x : Fin n, M.A (ω x.succ.castSucc.rev) (ω x.succ.succ.rev) =
          ∏ t : Fin n, M.A ((Fin.init ω) t.castSucc.rev) ((Fin.init ω) t.succ.rev) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : t.succ.castSucc.rev = t.castSucc.rev.castSucc := by
          ext; simp [Fin.rev]
        have h2 : t.succ.succ.rev = t.succ.rev.castSucc := by
          ext; simp [Fin.rev]
        rw [h1, h2]; rfl
      rw [htail]
      have hih := pathWeight_rev M n (Fin.init ω)
      unfold pathWeight at hih
      dsimp only at hih
      have h0rev : (Fin.init ω) (0 : Fin (n + 1)).rev = ω (Fin.last n).castSucc := by
        have : (0 : Fin (n + 1)).rev = Fin.last n := by ext; simp [Fin.rev]
        rw [this]; rfl
      rw [h0rev] at hih
      calc M.π (ω (Fin.last n).castSucc) *
            M.A (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))) *
            ∏ t : Fin n, M.A (Fin.init ω t.castSucc.rev) (Fin.init ω t.succ.rev)
          = (M.π (ω (Fin.last n).castSucc) *
              ∏ t : Fin n, M.A (Fin.init ω t.castSucc.rev) (Fin.init ω t.succ.rev)) *
              M.A (Fin.init ω (Fin.last n)) (ω (Fin.last (n + 1))) := by
            have hinitL : Fin.init ω (Fin.last n) = ω (Fin.last n).castSucc := rfl
            rw [hinitL]; ring
        _ = (M.π (Fin.init ω 0) *
              ∏ t : Fin n, M.A (Fin.init ω t.castSucc) (Fin.init ω t.succ)) *
              M.A (Fin.init ω (Fin.last n)) (ω (Fin.last (n + 1))) := by rw [hih]

lemma dist_path_triangle {X : Type*} [PseudoMetricSpace X] :
    ∀ (n : ℕ) (g : Fin (n + 1) → X),
      dist (g 0) (g (Fin.last n)) ≤ ∑ t : Fin n, dist (g t.castSucc) (g t.succ)
  | 0, g => by simp
  | n + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have h1 : dist (g 0) (g (Fin.last (n + 1))) ≤
          dist (g 0) (g (Fin.last n).castSucc) +
            dist (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) :=
        dist_triangle _ _ _
      have h2 := dist_path_triangle n (Fin.init g)
      have h3 : (∑ t : Fin n, dist (Fin.init g t.castSucc) (Fin.init g t.succ)) =
          ∑ t : Fin n, dist (g t.castSucc.castSucc) (g t.castSucc.succ) := by
        refine Finset.sum_congr rfl fun t _ => rfl
      rw [h3] at h2
      have hinit0 : Fin.init g 0 = g 0 := rfl
      have hinitL : Fin.init g (Fin.last n) = g (Fin.last n).castSucc := rfl
      have hs : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hinit0, hinitL] at h2
      rw [hs]
      linarith

theorem conjunct1_base (X : Type) [PseudoMetricSpace X] : HasMarkovType X 1 1 := by
  refine ⟨by norm_num, fun Y _ _ M f n => ?_⟩
  simp only [Real.rpow_one, one_mul]
  rw [← sum_pathWeight_endpoints M n (fun i j => dist (f i) (f j))]
  calc ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * dist (f (ω 0)) (f (ω (Fin.last n)))
      ≤ ∑ ω : Fin (n + 1) → Y, pathWeight M n ω *
          ∑ t : Fin n, dist (f (ω t.castSucc)) (f (ω t.succ)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (dist_path_triangle n (f ∘ ω)) (pathWeight_nonneg M n ω)
    _ = ∑ t : Fin n, ∑ ω : Fin (n + 1) → Y,
          pathWeight M n ω * dist (f (ω t.castSucc)) (f (ω t.succ)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ _t : Fin n, ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) :=
        Finset.sum_congr rfl fun t _ => sum_pathWeight_step M t (fun i j => dist (f i) (f j))
    _ = (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end MarkovPaths

/-! ### Section 2: 1D `q`-smoothness, Lyons–Zheng Markov type `q` for `ℝ`, `ℓ_q`, and finite-dim -/

section LyonsZhengReal

lemma rpow_sub_one_add_le {q t : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (ht : 0 ≤ t) :
    (1 + t) ^ (q - 1) ≤ 1 + t ^ (q - 1) := by
  have hs0 : 0 ≤ q - 1 := by linarith
  have hs1 : q - 1 ≤ 1 := by linarith
  have h1t : 0 < 1 + t := by linarith
  have h1 : (1 / (1 + t)) ^ (q - 1) ≥ 1 / (1 + t) := by
    have ha0 : 0 ≤ 1 / (1 + t) := by positivity
    have ha1 : 1 / (1 + t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ha0 ha1 hs0 hs1
  have h2 : (t / (1 + t)) ^ (q - 1) ≥ t / (1 + t) := by
    have hb0 : 0 ≤ t / (1 + t) := by positivity
    have hb1 : t / (1 + t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 hs0 hs1
  have hsum : 1 ≤ (1 / (1 + t)) ^ (q - 1) + (t / (1 + t)) ^ (q - 1) := by
    have : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
    linarith
  rw [Real.div_rpow (by norm_num) h1t.le, Real.div_rpow ht h1t.le, Real.one_rpow] at hsum
  have hpos : 0 < (1 + t) ^ (q - 1) := Real.rpow_pos_of_pos h1t _
  have hmul := mul_le_mul_of_nonneg_right hsum hpos.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul
  exact hmul

lemma one_add_rpow_le_smooth {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    |1 + t| ^ q ≤ 1 + q * t + 2 * |t| ^ q := by
  by_cases hqeq : q = 1
  · subst hqeq
    simp only [Real.rpow_one, one_mul]
    rcases le_total 0 (1 + t) with h1 | h1 <;> rcases le_total 0 t with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
    · linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
  have hq : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqeq)
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  rcases le_total 0 t with ht | ht
  · -- Region 1: `t ≥ 0`
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonneg ht]
    let φ : ℝ → ℝ := fun x => 1 + q * x + 2 * x ^ q - (1 + x) ^ q
    have hcont : ContinuousOn φ (Set.Icc 0 t) := by
      refine ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hq0.le))).sub ?_
      exact (continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr hq0.le
    have hderiv : ∀ x ∈ interior (Set.Icc 0 t), 0 ≤ deriv φ x := by
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => 1 + q * x) q x := by
        have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul q)
        rw [zero_add, mul_one] at h
        exact h
      have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ q) (2 * (q * x ^ (q - 1))) x := by
        have h := ((hasDerivAt_id x).rpow_const (p := q) (Or.inl hx0.ne')).const_mul 2
        simpa only [id_eq, one_mul] using h
      have hd3 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + x) ^ (q - 1)) x := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
          have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
          rw [zero_add] at h
          exact h
        have h := h1.rpow_const (p := q) (Or.inl h1x.ne')
        rw [one_mul] at h
        exact h
      have hd : HasDerivAt φ (q + 2 * (q * x ^ (q - 1)) - q * (1 + x) ^ (q - 1)) x :=
        (hd1.add hd2).sub hd3
      rw [hd.deriv]
      have hle := rpow_sub_one_add_le hq hq2 hx0.le
      have hxp : 0 ≤ x ^ (q - 1) := Real.rpow_nonneg hx0.le _
      nlinarith
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun x hx => by
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have h1x : 0 < 1 + x := by linarith
        exact ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul q)).add
          (((hasDerivAt_id x).rpow_const (Or.inl hx0.ne')).const_mul 2)).sub
          (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const
            (Or.inl h1x.ne'))).differentiableAt.differentiableWithinAt)
      hderiv
    have h0 : φ 0 = 0 := by simp [φ, Real.zero_rpow hq0.ne']
    have hge : φ 0 ≤ φ t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    rw [h0] at hge
    dsimp only [φ] at hge
    linarith
  · rcases le_total (-1) t with ht1 | ht1
    · -- Region 2: `-1 ≤ t ≤ 0`, set `s = -t ∈ [0, 1]`
      set s := -t
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have h1t : 1 + t = 1 - s := by ring
      have ht_eq : t = -s := by simp [s]
      rw [h1t, abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonpos ht, ht_eq, neg_neg]
      let ψ : ℝ → ℝ := fun x => 1 - q * x + 2 * x ^ q - (1 - x) ^ q
      have hcont : ContinuousOn ψ (Set.Icc 0 s) := by
        refine ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hq0.le))).sub ?_
        exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr hq0.le
      have hhd : ∀ x ∈ interior (Set.Icc 0 s),
          HasDerivAt ψ (-q + 2 * (q * x ^ (q - 1)) + q * (1 - x) ^ (q - 1)) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have h1x : 0 < 1 - x := by linarith [hx.2]
        have hd1 : HasDerivAt (fun x : ℝ => 1 - q * x) (-q) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul q)
          rw [zero_sub, mul_one] at h
          exact h
        have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ q) (2 * (q * x ^ (q - 1))) x := by
          have h := ((hasDerivAt_id x).rpow_const (p := q) (Or.inl hx0.ne')).const_mul 2
          simpa only [id_eq, one_mul] using h
        have hd3 : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (-(q * (1 - x) ^ (q - 1))) x := by
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
            have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
            rw [zero_sub] at h
            exact h
          have h := h1.rpow_const (p := q) (Or.inl h1x.ne')
          rw [neg_one_mul, neg_mul] at h
          exact h
        have h4 := (hd1.add hd2).sub hd3
        rw [sub_neg_eq_add] at h4
        exact h4
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont
        (fun x hx => (hhd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hhd x hx).deriv]
          rw [interior_Icc] at hx
          have hx0 : 0 ≤ x := hx.1.le
          have hx1 : x ≤ 1 := hx.2.le.trans hs1
          have h1x0 : 0 ≤ 1 - x := by linarith
          have h1x1 : 1 - x ≤ 1 := by linarith
          have ha : x ≤ x ^ (q - 1) := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hqm1.le (show q - 1 ≤ 1 by linarith)
          have hb : 1 - x ≤ (1 - x) ^ (q - 1) := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge' h1x0 h1x1 hqm1.le (show q - 1 ≤ 1 by linarith)
          have hxp : 0 ≤ x ^ (q - 1) := Real.rpow_nonneg hx0 _
          nlinarith)
      have h0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hq0.ne']
      have hge : ψ 0 ≤ ψ s := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
      rw [h0] at hge
      dsimp only [ψ] at hge
      linarith
    · -- Region 3: `t ≤ -1`, set `s = -t ≥ 1`
      set s := -t
      have hs1 : 1 ≤ s := by linarith
      have h1t : 1 + t = -(s - 1) := by ring
      have ht_eq : t = -s := by simp [s]
      rw [h1t, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s - 1), abs_of_nonpos ht, ht_eq, neg_neg]
      have hsm : (s - 1) ^ q ≤ s ^ q :=
        Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
      -- Suffices `q * s ≤ 1 + s ^ q` for `s ≥ 1`
      let χ : ℝ → ℝ := fun x => 1 + x ^ q - q * x
      have hcont : ContinuousOn χ (Set.Icc 1 s) :=
        (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ => Or.inr hq0.le)).sub
          (continuousOn_const.mul continuousOn_id)
      have hhd : ∀ x ∈ interior (Set.Icc 1 s), HasDerivAt χ (q * x ^ (q - 1) - q) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun x : ℝ => 1 + x ^ q) (q * x ^ (q - 1)) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).add
            ((hasDerivAt_id x).rpow_const (p := q) (Or.inl hx0.ne'))
          rw [zero_add, one_mul, id_eq] at h
          exact h
        have hd2 : HasDerivAt (fun x : ℝ => q * x) q x := by
          have h := (hasDerivAt_id x).const_mul q
          rw [mul_one] at h
          exact h
        exact hd1.sub hd2
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 1 s) hcont
        (fun x hx => (hhd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hhd x hx).deriv]
          rw [interior_Icc] at hx
          have hge1 : 1 ≤ x ^ (q - 1) := Real.one_le_rpow hx.1.le hqm1.le
          nlinarith)
      have h1val : 0 ≤ χ 1 := by simp [χ]; linarith
      have hge : χ 1 ≤ χ s := hmono ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
      dsimp only [χ] at hge
      linarith

def smoothDeriv (q u : ℝ) : ℝ :=
  if u = 0 then 0 else if 0 < u then q * u ^ (q - 1) else -(q * (-u) ^ (q - 1))

lemma abs_add_rpow_le_smooth {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (u v : ℝ) :
    |u + v| ^ q ≤ |u| ^ q + smoothDeriv q u * v + 2 * |v| ^ q := by
  have hq0 : 0 < q := by linarith
  by_cases hu0 : u = 0
  · subst hu0
    simp only [zero_add, abs_zero, Real.zero_rpow hq0.ne', smoothDeriv, ite_true, zero_mul,
      add_zero]
    have : 0 ≤ |v| ^ q := Real.rpow_nonneg (abs_nonneg v) _
    linarith
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · -- `u < 0`: reduce to `u' = -u > 0, v' = -v`
    have hu' : 0 < -u := neg_pos.mpr hneg
    have hsm : smoothDeriv q u = -(q * (-u) ^ (q - 1)) := by
      simp [smoothDeriv, hu0, not_lt.mpr hneg.le]
    rw [hsm]
    have h1 := one_add_rpow_le_smooth hq1 hq2 (t := (-v) / (-u))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu'.le q)
    have hlhs : (-u) ^ q * |1 + (-v) / (-u)| ^ q = |u + v| ^ q := by
      rw [← Real.mul_rpow hu'.le (abs_nonneg _), ← abs_of_pos hu', ← abs_mul, abs_of_pos hu']
      have : (-u) * (1 + (-v) / (-u)) = -(u + v) := by field_simp [hu'.ne']
      rw [this, abs_neg]
    have hrhs1 : (-u) ^ q * (q * ((-v) / (-u))) = -(q * (-u) ^ (q - 1)) * v := by
      have : (-u) ^ q / (-u) = (-u) ^ (q - 1) := by
        rw [Real.rpow_sub hu', Real.rpow_one]
      calc (-u) ^ q * (q * ((-v) / (-u)))
          = -(q * ((-u) ^ q / (-u))) * v := by ring
        _ = -(q * (-u) ^ (q - 1)) * v := by rw [this]
    have hrhs2 : (-u) ^ q * |(-v) / (-u)| ^ q = |v| ^ q := by
      rw [← Real.mul_rpow hu'.le (abs_nonneg _), abs_div, abs_neg, abs_of_pos hu',
        mul_div_cancel₀ _ hu'.ne']
    rw [hlhs, mul_add, mul_add, mul_one, hrhs1, ← mul_assoc, mul_comm ((-u) ^ q) 2, mul_assoc,
      hrhs2] at hmul
    rwa [abs_of_neg hneg]
  · -- `u > 0`
    have hsm : smoothDeriv q u = q * u ^ (q - 1) := by simp [smoothDeriv, hu0, hpos]
    rw [hsm]
    have h1 := one_add_rpow_le_smooth hq1 hq2 (t := v / u)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hpos.le q)
    have hlhs : u ^ q * |1 + v / u| ^ q = |u + v| ^ q := by
      rw [← Real.mul_rpow hpos.le (abs_nonneg _), ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
      have : u * (1 + v / u) = u + v := by field_simp [hpos.ne']
      rw [this]
    have hrhs1 : u ^ q * (q * (v / u)) = q * u ^ (q - 1) * v := by
      have : u ^ q / u = u ^ (q - 1) := by rw [Real.rpow_sub hpos, Real.rpow_one]
      calc u ^ q * (q * (v / u)) = q * (u ^ q / u) * v := by ring
        _ = q * u ^ (q - 1) * v := by rw [this]
    have hrhs2 : u ^ q * |v / u| ^ q = |v| ^ q := by
      rw [← Real.mul_rpow hpos.le (abs_nonneg _), abs_div, abs_of_pos hpos,
        mul_div_cancel₀ _ hpos.ne']
    have h2move : u ^ q * (2 * |v / u| ^ q) = 2 * (u ^ q * |v / u| ^ q) := by ring
    rw [hlhs, mul_add, mul_add, mul_one, hrhs1, h2move, hrhs2] at hmul
    rwa [abs_of_pos hpos]

lemma abs_sum_rpow_le_convex {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {q : ℝ} (hq : 1 ≤ q)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    |∑ i ∈ s, w i * a i| ^ q ≤ ∑ i ∈ s, w i * |a i| ^ q := by
  have h1 : |∑ i ∈ s, w i * a i| ≤ ∑ i ∈ s, w i * |a i| := by
    calc |∑ i ∈ s, w i * a i| ≤ ∑ i ∈ s, |w i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, w i * |a i| :=
        Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hw i hi)]
  have h2 : |∑ i ∈ s, w i * a i| ^ q ≤ (∑ i ∈ s, w i * |a i|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ q) := convexOn_rpow hq
  have h3 := hconv.map_sum_le hw hsum (fun i _ => abs_nonneg (a i))
  simpa [smul_eq_mul] using h2.trans h3

lemma abs_add_rpow_le_two {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    |a + b| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  have hq0 : 0 < q := by linarith
  have h1 : |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| ^ q ≤
      (1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |b| ^ q := by
    have hc := abs_sum_rpow_le_convex (Finset.univ : Finset (Fin 2))
      (fun _ => (1 / 2 : ℝ)) ![a, b] hq (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    simpa [Fin.sum_univ_two] using hc
  have h2 : |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| = (1 / 2 : ℝ) * |a + b| := by
    rw [← mul_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [h2, Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
  have h2half : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2sub : (2 : ℝ) ^ q * (1 / 2 : ℝ) = (2 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  calc |a + b| ^ q = (2 : ℝ) ^ q * ((1 / 2 : ℝ) ^ q * |a + b| ^ q) := by
        rw [← mul_assoc, h2half, one_mul]
    _ ≤ (2 : ℝ) ^ q * ((1 / 2 : ℝ) * |a| ^ q + (1 / 2 : ℝ) * |b| ^ q) := hmul
    _ = (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
        rw [← mul_add, ← mul_assoc, h2sub]

lemma abs_four_add_rpow_le {q : ℝ} (hq : 1 ≤ q) (a b c d : ℝ) :
    |a + b + c + d| ^ q ≤ (4 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q + |c| ^ q + |d| ^ q) := by
  have h1 := abs_add_rpow_le_two hq (a + b) (c + d)
  have h2 := abs_add_rpow_le_two hq a b
  have h3 := abs_add_rpow_le_two hq c d
  have h4 : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q - 1) = (4 : ℝ) ^ (q - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  calc |a + b + c + d| ^ q = |(a + b) + (c + d)| ^ q := by ring_nf
    _ ≤ (2 : ℝ) ^ (q - 1) * (|a + b| ^ q + |c + d| ^ q) := h1
    _ ≤ (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) +
          (2 : ℝ) ^ (q - 1) * (|c| ^ q + |d| ^ q)) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q + |c| ^ q + |d| ^ q) := by ring
    _ = (4 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q + |c| ^ q + |d| ^ q) := by rw [h4]

def markovApply {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : ReversibleMarkovChain Y) (f : Y → ℝ) (i : Y) : ℝ :=
  ∑ j : Y, M.A i j * f j

def fwdMartingale {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : ReversibleMarkovChain Y) (f : Y → ℝ) (k : ℕ) (ω : Fin (k + 1) → Y) : ℝ :=
  ∑ t : Fin k, (f (ω t.succ) - markovApply M f (ω t.castSucc))

lemma fwdMartingale_snoc {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : ReversibleMarkovChain Y) (f : Y → ℝ) (k : ℕ) (ω : Fin (k + 1) → Y) (y : Y) :
    fwdMartingale M f (k + 1) (Fin.snoc ω y) =
      fwdMartingale M f k ω + (f y - markovApply M f (ω (Fin.last k))) := by
  unfold fwdMartingale
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [show t.castSucc.succ = t.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last, Fin.snoc_castSucc]

lemma fwdMartingale_rpow_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : ReversibleMarkovChain Y) (f : Y → ℝ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ∀ n : ℕ,
      ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * |fwdMartingale M f n ω| ^ q ≤
        2 * (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q
  | 0 => by
      have hq0 : 0 < q := by linarith
      simp [fwdMartingale, Real.zero_rpow hq0.ne']
  | n + 1 => by
      rw [sum_pathWeight_snoc]
      have hstep : ∀ ω' : Fin (n + 1) → Y,
          (∑ y : Y, M.A (ω' (Fin.last n)) y *
              |fwdMartingale M f (n + 1) (Fin.snoc ω' y)| ^ q) ≤
            |fwdMartingale M f n ω'| ^ q +
              2 * ∑ y : Y, M.A (ω' (Fin.last n)) y *
                |f y - markovApply M f (ω' (Fin.last n))| ^ q := by
        intro ω'
        set u := fwdMartingale M f n ω'
        set x := ω' (Fin.last n)
        calc ∑ y : Y, M.A x y * |fwdMartingale M f (n + 1) (Fin.snoc ω' y)| ^ q
            = ∑ y : Y, M.A x y * |u + (f y - markovApply M f x)| ^ q :=
              Finset.sum_congr rfl fun y _ => by rw [fwdMartingale_snoc]
          _ ≤ ∑ y : Y, M.A x y * (|u| ^ q + smoothDeriv q u * (f y - markovApply M f x) +
                2 * |f y - markovApply M f x| ^ q) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (abs_add_rpow_le_smooth hq1 hq2 u _) (M.A_nonneg x y)
          _ = (∑ y : Y, M.A x y) * |u| ^ q +
                smoothDeriv q u * (∑ y : Y, M.A x y * f y - (∑ y : Y, M.A x y) *
                  markovApply M f x) +
                2 * ∑ y : Y, M.A x y * |f y - markovApply M f x| ^ q := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · congr 1
                · rw [Finset.sum_mul]
                · rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
                    ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun y _ => by ring
              · rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ => by ring
          _ = |u| ^ q + 2 * ∑ y : Y, M.A x y * |f y - markovApply M f x| ^ q := by
              rw [M.A_row_sum x, one_mul, one_mul, show ∑ y : Y, M.A x y * f y =
                markovApply M f x from rfl, sub_self, mul_zero, add_zero]
      calc ∑ ω' : Fin (n + 1) → Y, pathWeight M n ω' *
              ∑ y : Y, M.A (ω' (Fin.last n)) y *
                |fwdMartingale M f (n + 1) (Fin.snoc ω' y)| ^ q
          ≤ ∑ ω' : Fin (n + 1) → Y, pathWeight M n ω' *
              (|fwdMartingale M f n ω'| ^ q +
                2 * ∑ y : Y, M.A (ω' (Fin.last n)) y *
                  |f y - markovApply M f (ω' (Fin.last n))| ^ q) :=
            Finset.sum_le_sum fun ω' _ =>
              mul_le_mul_of_nonneg_left (hstep ω') (pathWeight_nonneg M n ω')
        _ = (∑ ω' : Fin (n + 1) → Y, pathWeight M n ω' * |fwdMartingale M f n ω'| ^ q) +
              2 * ∑ ω' : Fin (n + 1) → Y, pathWeight M n ω' *
                (∑ y : Y, M.A (ω' (Fin.last n)) y *
                  |f y - markovApply M f (ω' (Fin.last n))| ^ q) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc,
              mul_comm (pathWeight M n _) 2, mul_assoc, ← Finset.mul_sum]
        _ ≤ 2 * (n : ℝ) * (∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q) +
              2 * ∑ i : Y, M.π i * ∑ j : Y, M.A i j * |f j - markovApply M f i| ^ q := by
            refine add_le_add (fwdMartingale_rpow_le M f hq1 hq2 n) ?_
            rw [sum_pathWeight_coord M (Fin.last n)
              (fun i => ∑ j : Y, M.A i j * |f j - markovApply M f i| ^ q)]
        _ = 2 * ((n + 1 : ℕ) : ℝ) *
              ∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q := by
            have hre : (∑ i : Y, M.π i * ∑ j : Y, M.A i j * |f j - markovApply M f i| ^ q) =
                ∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
            rw [hre, Nat.cast_add, Nat.cast_one]; ring

lemma lyons_zheng_identity {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : ReversibleMarkovChain Y) (f : Y → ℝ) (n : ℕ) (ω : Fin (n + 1) → Y) :
    2 * (f (ω (Fin.last n)) - f (ω 0)) =
      fwdMartingale M f n ω - fwdMartingale M f n (fun i => ω i.rev) +
        (f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))) -
        (f (ω 0) - markovApply M f (ω 0)) := by
  unfold fwdMartingale
  have hbwd : (∑ t : Fin n, (f (ω t.succ.rev) - markovApply M f (ω t.castSucc.rev))) =
      ∑ t : Fin n, (f (ω t.castSucc) - markovApply M f (ω t.succ)) := by
    refine Fintype.sum_equiv
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      _ _ fun t => ?_
    have h1 : t.succ.rev = t.rev.castSucc := by ext; simp [Fin.rev]
    have h2 : t.castSucc.rev = t.rev.succ := by ext; simp [Fin.rev]; omega
    change f (ω t.succ.rev) - markovApply M f (ω t.castSucc.rev) =
      f (ω t.rev.castSucc) - markovApply M f (ω t.rev.succ)
    rw [h1, h2]
  rw [hbwd]
  have htel : ∀ (g : Y → ℝ) (m : ℕ) (η : Fin (m + 1) → Y),
      (∑ t : Fin m, (g (η t.succ) - g (η t.castSucc))) = g (η (Fin.last m)) - g (η 0) := by
    intro g m
    induction m with
    | zero => intro η; simp
    | succ m ih =>
        intro η
        rw [Fin.sum_univ_castSucc]
        have hih := ih (Fin.init η)
        have h1 : (∑ t : Fin m, (g (η t.castSucc.succ) - g (η t.castSucc.castSucc))) =
            ∑ t : Fin m, (g (Fin.init η t.succ) - g (Fin.init η t.castSucc)) :=
          Finset.sum_congr rfl fun t _ => rfl
        rw [h1, hih]
        have hlast : Fin.init η (Fin.last m) = η (Fin.last m).castSucc := rfl
        have hzero : Fin.init η 0 = η 0 := rfl
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hlast, hzero, hsucc]; ring
  have hcomb : (∑ t : Fin n, (f (ω t.succ) - markovApply M f (ω t.castSucc))) -
      (∑ t : Fin n, (f (ω t.castSucc) - markovApply M f (ω t.succ))) =
      (∑ t : Fin n, (f (ω t.succ) - f (ω t.castSucc))) +
      (∑ t : Fin n, (markovApply M f (ω t.succ) - markovApply M f (ω t.castSucc))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hcomb, htel f n ω, htel (markovApply M f) n ω]; ring

theorem hasMarkovType_real {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) : HasMarkovType ℝ q 6 := by
  have hq0 : 0 < q := by linarith
  refine ⟨by norm_num, fun Y _ _ M f n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, mul_zero, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
    by_cases h : i = j
    · subst h; simp [Real.zero_rpow hq0.ne']
    · simp [h]
  set E1 : ℝ := ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ q
  have hE1_nonneg : 0 ≤ E1 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j))
      (Real.rpow_nonneg dist_nonneg _)
  -- Step 1: Bound `|f i - Af i| ^ q` and `|f j - Af i| ^ q` in terms of `E1`.
  have hdiag : ∀ i : Y, |f i - markovApply M f i| ^ q ≤ ∑ j : Y, M.A i j * |f i - f j| ^ q := by
    intro i
    have heq : f i - markovApply M f i = ∑ j : Y, M.A i j * (f i - f j) := by
      unfold markovApply
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.A_row_sum i, one_mul]
    rw [heq]
    exact abs_sum_rpow_le_convex Finset.univ (fun j => M.A i j) (fun j => f i - f j) hq1
      (fun j _ => M.A_nonneg i j) (M.A_row_sum i)
  have hdiag_sum : ∑ i : Y, M.π i * |f i - markovApply M f i| ^ q ≤ E1 := by
    calc ∑ i : Y, M.π i * |f i - markovApply M f i| ^ q
        ≤ ∑ i : Y, M.π i * ∑ j : Y, M.A i j * |f i - f j| ^ q :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag i) (M.π_nonneg i)
      _ = E1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.dist_eq, mul_assoc]
  have hstep_sum : ∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q ≤
      (2 : ℝ) ^ q * E1 := by
    have hpt : ∀ i j : Y, |f j - markovApply M f i| ^ q ≤
        (2 : ℝ) ^ (q - 1) * (|f j - f i| ^ q + |f i - markovApply M f i| ^ q) := by
      intro i j
      have := abs_add_rpow_le_two hq1 (f j - f i) (f i - markovApply M f i)
      simpa [sub_add_sub_cancel] using this
    calc ∑ i : Y, ∑ j : Y, M.π i * M.A i j * |f j - markovApply M f i| ^ q
        ≤ ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
            ((2 : ℝ) ^ (q - 1) * (|f j - f i| ^ q + |f i - markovApply M f i| ^ q)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hpt i j) (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j))
      _ = (2 : ℝ) ^ (q - 1) * (E1 + ∑ i : Y, M.π i * |f i - markovApply M f i| ^ q) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.dist_eq, abs_sub_comm]; ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc ∑ j : Y, M.π i * M.A i j * ((2 : ℝ) ^ (q - 1) * |f i - markovApply M f i| ^ q)
                = (2 : ℝ) ^ (q - 1) * (M.π i * (∑ j : Y, M.A i j) *
                    |f i - markovApply M f i| ^ q) := by
                  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by ring
              _ = (2 : ℝ) ^ (q - 1) * (M.π i * |f i - markovApply M f i| ^ q) := by
                  rw [M.A_row_sum i, mul_one]
      _ ≤ (2 : ℝ) ^ (q - 1) * (E1 + E1) :=
          mul_le_mul_of_nonneg_left (by linarith [hdiag_sum])
            (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ q * E1 := by
          have h2q : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
            calc (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (q - 1 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
              _ = (2 : ℝ) ^ q := by ring_nf
          rw [← h2q]; ring
  -- Step 2: Apply Lyons–Zheng identity and 4-term convexity.
  have hfwd := (fwdMartingale_rpow_le M f hq1 hq2 n).trans
    (mul_le_mul_of_nonneg_left hstep_sum (by positivity))
  have hbwd : (∑ ω : Fin (n + 1) → Y, pathWeight M n ω *
        |fwdMartingale M f n (fun i => ω i.rev)| ^ q) =
      ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * |fwdMartingale M f n ω| ^ q := by
    let revEquiv : (Fin (n + 1) → Y) ≃ (Fin (n + 1) → Y) :=
      { toFun := fun ω i => ω i.rev
        invFun := fun ω i => ω i.rev
        left_inv := fun ω => funext fun i => by simp
        right_inv := fun ω => funext fun i => by simp }
    refine Fintype.sum_equiv revEquiv _ _ fun ω => ?_
    dsimp only [revEquiv, Equiv.coe_fn_mk]
    rw [pathWeight_rev M n ω]
  have h2q_lhs : (2 : ℝ) ^ q *
      (∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ q) ≤
      (4 : ℝ) ^ (q - 1) * (2 * (2 * (n : ℝ) * ((2 : ℝ) ^ q * E1)) + 2 * E1) := by
    rw [← sum_pathWeight_endpoints M n (fun i j => (dist (f i) (f j)) ^ q), Finset.mul_sum]
    have hpt : ∀ ω : Fin (n + 1) → Y,
        (2 : ℝ) ^ q * (pathWeight M n ω * (dist (f (ω 0)) (f (ω (Fin.last n)))) ^ q) ≤
          pathWeight M n ω * ((4 : ℝ) ^ (q - 1) *
            (|fwdMartingale M f n ω| ^ q +
              |fwdMartingale M f n (fun i => ω i.rev)| ^ q +
              |f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))| ^ q +
              |f (ω 0) - markovApply M f (ω 0)| ^ q)) := by
      intro ω
      have h2d : (2 : ℝ) ^ q * (dist (f (ω 0)) (f (ω (Fin.last n)))) ^ q =
          |2 * (f (ω (Fin.last n)) - f (ω 0))| ^ q := by
        rw [Real.dist_eq, abs_sub_comm, ← Real.mul_rpow (by norm_num) (abs_nonneg _),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ q) (pathWeight M n ω), mul_assoc, h2d]
      refine mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg M n ω)
      rw [lyons_zheng_identity M f n ω]
      have h4 := abs_four_add_rpow_le hq1 (fwdMartingale M f n ω)
        (-fwdMartingale M f n (fun i => ω i.rev))
        (f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n)))
        (-(f (ω 0) - markovApply M f (ω 0)))
      have hlhs_eq : fwdMartingale M f n ω - fwdMartingale M f n (fun i => ω i.rev) +
            (f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))) -
            (f (ω 0) - markovApply M f (ω 0)) =
          fwdMartingale M f n ω + -fwdMartingale M f n (fun i => ω i.rev) +
            (f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))) +
            -(f (ω 0) - markovApply M f (ω 0)) := by ring
      rw [hlhs_eq]
      simpa only [abs_neg] using h4
    calc ∑ ω : Fin (n + 1) → Y,
            (2 : ℝ) ^ q * (pathWeight M n ω * (dist (f (ω 0)) (f (ω (Fin.last n)))) ^ q)
        ≤ ∑ ω : Fin (n + 1) → Y, pathWeight M n ω * ((4 : ℝ) ^ (q - 1) *
            (|fwdMartingale M f n ω| ^ q +
              |fwdMartingale M f n (fun i => ω i.rev)| ^ q +
              |f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))| ^ q +
              |f (ω 0) - markovApply M f (ω 0)| ^ q)) := Finset.sum_le_sum fun ω _ => hpt ω
      _ = (4 : ℝ) ^ (q - 1) * (
            (∑ ω, pathWeight M n ω * |fwdMartingale M f n ω| ^ q) +
            (∑ ω, pathWeight M n ω * |fwdMartingale M f n (fun i => ω i.rev)| ^ q) +
            (∑ ω, pathWeight M n ω * |f (ω (Fin.last n)) - markovApply M f (ω (Fin.last n))| ^ q) +
            (∑ ω, pathWeight M n ω * |f (ω 0) - markovApply M f (ω 0)| ^ q)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; congr 1
          · exact Finset.sum_congr rfl fun ω _ => by ring
          · exact Finset.sum_congr rfl fun ω _ => by ring
          · exact Finset.sum_congr rfl fun ω _ => by ring
          · exact Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ (4 : ℝ) ^ (q - 1) * (2 * (2 * (n : ℝ) * ((2 : ℝ) ^ q * E1)) + 2 * E1) := by
          rw [hbwd, sum_pathWeight_coord M (Fin.last n) (fun i => |f i - markovApply M f i| ^ q),
            sum_pathWeight_coord M 0 (fun i => |f i - markovApply M f i| ^ q)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          linarith [hfwd, hdiag_sum]
  -- Step 3: Divide by `2^q` and check `(4^(q-1) * (4 * 2^q + 2)) / 2^q ≤ 6^q`.
  have h2q_pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hconst : (4 : ℝ) ^ (q - 1) * (2 * (2 * (n : ℝ) * ((2 : ℝ) ^ q * E1)) + 2 * E1) ≤
      (2 : ℝ) ^ q * ((6 : ℝ) ^ q * (n : ℝ) * E1) := by
    have h4eq : (4 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q * (2 : ℝ) ^ (q - 2) := by
      have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h42, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have h2q2 : (2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ q = (4 : ℝ) ^ (q - 1) := by
      rw [mul_comm, ← h4eq]
    have h6ge : (4 : ℝ) ^ (q - 1) * 4 + (2 : ℝ) ^ (q - 1) ≤ (6 : ℝ) ^ q := by
      have h41 : (4 : ℝ) ^ (q - 1) * 4 = (4 : ℝ) ^ q := by
        calc (4 : ℝ) ^ (q - 1) * 4 = (4 : ℝ) ^ (q - 1) * (4 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (4 : ℝ) ^ (q - 1 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 4) _ _).symm
          _ = (4 : ℝ) ^ q := by ring_nf
      rw [h41]
      have h21 : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ q :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsub : (4 : ℝ) ^ q + (2 : ℝ) ^ q ≤ (6 : ℝ) ^ q := by
        have h46 : (4 / 6 : ℝ) ^ q ≤ 4 / 6 := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by norm_num) hq1
        have h26 : (2 / 6 : ℝ) ^ q ≤ 2 / 6 := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by norm_num) hq1
        rw [Real.div_rpow (by norm_num) (by norm_num)] at h46 h26
        have h6p : 0 < (6 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
        have hadd : (4 : ℝ) ^ q / (6 : ℝ) ^ q + (2 : ℝ) ^ q / (6 : ℝ) ^ q ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right hadd h6p.le
        rw [add_mul, div_mul_cancel₀ _ h6p.ne', div_mul_cancel₀ _ h6p.ne', one_mul] at this
        exact this
      linarith
    have h2q_sub : (2 : ℝ) ^ (q - 2) * 2 = (2 : ℝ) ^ (q - 1) := by
      calc (2 : ℝ) ^ (q - 2) * 2 = (2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (q - 2 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ (q - 1) := by ring_nf
    have hstep1 : 2 * (2 * (n : ℝ) * ((2 : ℝ) ^ q * E1)) + 2 * E1 ≤
        (n : ℝ) * (4 * (2 : ℝ) ^ q + 2) * E1 := by
      have : 2 * E1 ≤ (n : ℝ) * (2 * E1) := by nlinarith
      nlinarith
    calc (4 : ℝ) ^ (q - 1) * (2 * (2 * (n : ℝ) * ((2 : ℝ) ^ q * E1)) + 2 * E1)
        ≤ (4 : ℝ) ^ (q - 1) * ((n : ℝ) * (4 * (2 : ℝ) ^ q + 2) * E1) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ q * (((2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ q * 4 + (2 : ℝ) ^ (q - 2) * 2) *
            ((n : ℝ) * E1)) := by rw [h4eq]; ring
      _ = (2 : ℝ) ^ q * (((4 : ℝ) ^ (q - 1) * 4 + (2 : ℝ) ^ (q - 1)) * ((n : ℝ) * E1)) := by
          rw [h2q2, h2q_sub]
      _ ≤ (2 : ℝ) ^ q * ((6 : ℝ) ^ q * ((n : ℝ) * E1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h6ge (mul_nonneg (by positivity) hE1_nonneg)) h2q_pos.le
      _ = (2 : ℝ) ^ q * ((6 : ℝ) ^ q * (n : ℝ) * E1) := by ring
  exact le_of_mul_le_mul_left (h2q_lhs.trans hconst) h2q_pos

lemma hasMarkovType_of_biLipschitz {A B : Type} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {p K c C : ℝ} (hp : 0 < p) (hc : 0 < c) (hC : 0 ≤ C) (hMT : HasMarkovType B p K)
    (g : A → B) (hbilip : ∀ x y : A, c * dist x y ≤ dist (g x) (g y) ∧
      dist (g x) (g y) ≤ C * dist x y) :
    HasMarkovType A p (C / c * K) := by
  have hK0 : 0 ≤ K := hMT.1
  refine ⟨by positivity, fun Y _ _ M f n => ?_⟩
  have hB := hMT.2 Y M (g ∘ f) n
  have hLHS : c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ p ≤
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (g (f i)) (g (f j))) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (c * dist (f i) (f j)) ^ p ≤ (dist (g (f i)) (g (f j))) ^ p :=
      Real.rpow_le_rpow (mul_nonneg hc.le dist_nonneg) (hbilip (f i) (f j)).1 hp.le
    rw [Real.mul_rpow hc.le dist_nonneg] at h1
    have hw : 0 ≤ M.π i * (M.A ^ n) i j := mul_nonneg (M.π_nonneg i) (rmc_pow_nonneg M n i j)
    calc c ^ p * (M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ p)
        = M.π i * (M.A ^ n) i j * (c ^ p * dist (f i) (f j) ^ p) := by ring
      _ ≤ M.π i * (M.A ^ n) i j * dist (g (f i)) (g (f j)) ^ p :=
        mul_le_mul_of_nonneg_left h1 hw
  have hRHS : ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (g (f i)) (g (f j))) ^ p ≤
      C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (dist (g (f i)) (g (f j))) ^ p ≤ (C * dist (f i) (f j)) ^ p :=
      Real.rpow_le_rpow dist_nonneg (hbilip (f i) (f j)).2 hp.le
    rw [Real.mul_rpow hC dist_nonneg] at h1
    have hw : 0 ≤ M.π i * M.A i j := mul_nonneg (M.π_nonneg i) (M.A_nonneg i j)
    calc M.π i * M.A i j * dist (g (f i)) (g (f j)) ^ p
        ≤ M.π i * M.A i j * (C ^ p * dist (f i) (f j) ^ p) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = C ^ p * (M.π i * M.A i j * dist (f i) (f j) ^ p) := by ring
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hcomb : c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ p ≤
      c ^ p * ((C / c * K) ^ p * (n : ℝ) *
        ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p) := by
    have hmul : c ^ p * (C / c * K) ^ p = C ^ p * K ^ p := by
      rw [Real.mul_rpow (div_nonneg hC hc.le) hMT.1, Real.div_rpow hC hc.le]
      field_simp [hcp.ne']
    calc c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ p
        ≤ K ^ p * (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
            (dist (g (f i)) (g (f j))) ^ p := hLHS.trans hB
      _ ≤ K ^ p * (n : ℝ) * (C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
            (dist (f i) (f j)) ^ p) :=
          mul_le_mul_of_nonneg_left hRHS (mul_nonneg (Real.rpow_nonneg hMT.1 p) (Nat.cast_nonneg n))
      _ = c ^ p * ((C / c * K) ^ p * (n : ℝ) *
            ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p) := by
          calc K ^ p * (n : ℝ) * (C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
                (dist (f i) (f j)) ^ p)
              = (C ^ p * K ^ p) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p := by ring
            _ = (c ^ p * (C / c * K) ^ p) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p := by rw [← hmul]
            _ = c ^ p * ((C / c * K) ^ p * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ p) := by ring
  exact le_of_mul_le_mul_left hcomb hcp

lemma hasMarkovType_pi_fin (d : ℕ) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    HasSomeMarkovType (Fin d → ℝ) q := by
  have hq0 : 0 < q := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, le_rfl, fun Y _ _ M f n => ?_⟩
    have h0 : ∀ i j : Y, dist (f i) (f j) = 0 := fun i j => by
      have : f i = f j := Subsingleton.elim _ _
      rw [this, dist_self]
    simp [h0, Real.zero_rpow hq0.ne']
  refine ⟨6 * (d : ℝ) ^ (1 / q), by positivity, fun Y _ _ M f n => ?_⟩
  have hbound : ∀ x y : Fin d → ℝ,
      dist x y ^ q ≤ (∑ k : Fin d, dist (x k) (y k) ^ q) ∧
        (∑ k : Fin d, dist (x k) (y k) ^ q) ≤ (d : ℝ) * dist x y ^ q := by
    intro x y
    constructor
    · rw [dist_pi_def]
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k => nndist (x k) (y k))
      have hsup : ((Finset.univ.sup fun k => nndist (x k) (y k) : NNReal) : ℝ) =
          dist (x k₀) (y k₀) := by
        have h1 : (Finset.univ.sup fun k => nndist (x k) (y k)) =
            Finset.univ.sup' hne (fun k => nndist (x k) (y k)) :=
          (Finset.sup'_eq_sup hne (fun k => nndist (x k) (y k))).symm
        rw [h1, hk₀]; rfl
      rw [hsup]
      exact Finset.single_le_sum (f := fun k => dist (x k) (y k) ^ q)
        (fun _ _ => Real.rpow_nonneg dist_nonneg _) (Finset.mem_univ k₀)
    · calc ∑ k : Fin d, dist (x k) (y k) ^ q
          ≤ ∑ _k : Fin d, dist x y ^ q :=
            Finset.sum_le_sum fun k _ =>
              Real.rpow_le_rpow dist_nonneg (dist_le_pi_dist x y k) hq0.le
        _ = (d : ℝ) * dist x y ^ q := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hreal := (hasMarkovType_real hq1 hq2).2
  calc ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q
      ≤ ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * ∑ k : Fin d, dist (f i k) (f j k) ^ q :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hbound (f i) (f j)).1
            (mul_nonneg (M.π_nonneg i) (rmc_pow_nonneg M n i j))
    _ = ∑ k : Fin d, ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i k) (f j k) ^ q := by
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ ∑ k : Fin d, (6 : ℝ) ^ q * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i k) (f j k) ^ q :=
        Finset.sum_le_sum fun k _ => hreal Y M (fun i => f i k) n
    _ = (6 : ℝ) ^ q * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * ∑ k : Fin d, dist (f i k) (f j k) ^ q := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ ≤ (6 : ℝ) ^ q * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * ((d : ℝ) * dist (f i) (f j) ^ q) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hbound (f i) (f j)).2
              (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j)))
          (by positivity)
    _ = (6 * (d : ℝ) ^ (1 / q)) ^ q * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by
        have hdq : ((d : ℝ) ^ (1 / q)) ^ q = (d : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel hq0.ne', Real.rpow_one]
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg d) _), hdq]
        have hpull : (∑ i : Y, ∑ j : Y, M.π i * M.A i j * ((d : ℝ) * dist (f i) (f j) ^ q)) =
            (d : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hpull]; ring

lemma hasSomeMarkovType_of_finiteDimensional (X' : Type) [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [FiniteDimensional ℝ X'] {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    HasSomeMarkovType X' q := by
  have hq0 : 0 < q := by linarith
  let d := Module.finrank ℝ X'
  let e : X' ≃L[ℝ] (Fin d → ℝ) :=
    (Module.finBasis ℝ X').equivFun.toContinuousLinearEquiv
  obtain ⟨K, hK⟩ := hasMarkovType_pi_fin d hq1 hq2
  have hc : 0 < (‖(e.symm : (Fin d → ℝ) →L[ℝ] X')‖ + 1)⁻¹ := by positivity
  have hC : 0 ≤ ‖(e : X' →L[ℝ] (Fin d → ℝ))‖ := norm_nonneg _
  refine ⟨_, hasMarkovType_of_biLipschitz hq0 hc hC hK e fun x y => ⟨?_, ?_⟩⟩
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h1 : ‖x - y‖ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] X')‖ * ‖e (x - y)‖ := by
      simpa using (e.symm : (Fin d → ℝ) →L[ℝ] X').le_opNorm (e (x - y))
    have h2 : ‖x - y‖ ≤ (‖(e.symm : (Fin d → ℝ) →L[ℝ] X')‖ + 1) * ‖e (x - y)‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hpos : 0 < ‖(e.symm : (Fin d → ℝ) →L[ℝ] X')‖ + 1 := by positivity
    rw [inv_mul_le_iff₀ hpos]
    exact h2
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (e : X' →L[ℝ] (Fin d → ℝ)).le_opNorm (x - y)

lemma lp_norm_rpow_eq_tsum {q : ℝ} (hq0 : 0 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) :
    ‖x‖ ^ q = ∑' k : ℕ, |x k| ^ q := by
  have hqp : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  rw [lp.norm_eq_tsum_rpow hqp, ENNReal.toReal_ofReal hq0.le,
    ← Real.rpow_mul (tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg (x k)) _),
    one_div_mul_cancel hq0.ne', Real.rpow_one]
  rfl

lemma lp_summable_rpow {q : ℝ} (hq0 : 0 < q)
    (x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) :
    Summable (fun k : ℕ => |x k| ^ q) := by
  have hqp : 0 < (ENNReal.ofReal q).toReal := by
    rw [ENNReal.toReal_ofReal hq0.le]; exact hq0
  have h := (memℓp_gen_iff hqp).mp x.2
  simpa [ENNReal.toReal_ofReal hq0.le] using h

theorem hasMarkovType_lp {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)] :
    HasMarkovType (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) q 6 := by
  have hq0 : 0 < q := by linarith
  refine ⟨by norm_num, fun Y _ _ M f n => ?_⟩
  have hsumm : ∀ (i j : Y) (w : ℝ),
      Summable (fun k : ℕ => w * dist (f i k) (f j k) ^ q) := by
    intro i j w
    have h := lp_summable_rpow hq0 (f i - f j)
    simpa [Real.dist_eq, lp.coeFn_sub, Pi.sub_apply] using h.mul_left w
  have hsum_ij : ∀ (W : Y → Y → ℝ),
      (∑ i : Y, ∑ j : Y, W i j * dist (f i) (f j) ^ q) =
        ∑' k : ℕ, ∑ i : Y, ∑ j : Y, W i j * dist (f i k) (f j k) ^ q := by
    intro W
    have hpt : ∀ i j : Y, W i j * dist (f i) (f j) ^ q =
        ∑' k : ℕ, W i j * dist (f i k) (f j k) ^ q := by
      intro i j
      rw [dist_eq_norm, lp_norm_rpow_eq_tsum hq0, ← tsum_mul_left]
      rfl
    simp_rw [hpt]
    have h1 : ∀ i : Y, (∑ j : Y, ∑' k : ℕ, W i j * dist (f i k) (f j k) ^ q) =
        ∑' k : ℕ, ∑ j : Y, W i j * dist (f i k) (f j k) ^ q := fun i =>
      (Summable.tsum_finsetSum fun j _ => hsumm i j (W i j)).symm
    simp_rw [h1]
    exact (Summable.tsum_finsetSum fun i _ =>
      summable_sum fun j _ => hsumm i j (W i j)).symm
  rw [hsum_ij (fun i j => M.π i * (M.A ^ n) i j), hsum_ij (fun i j => M.π i * M.A i j),
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => (hasMarkovType_real hq1 hq2).2 Y M (fun i => f i k) n)
    (summable_sum fun i _ => summable_sum fun j _ => hsumm i j _)
    ((summable_sum fun i _ => summable_sum fun j _ => hsumm i j _).mul_left _)

end LyonsZhengReal

/-! ### Section 3: Local-to-global sphere principle and sufficient conditions (Conjuncts 1–2) -/

section SpherePrinciple

lemma norm_unitize_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(‖x‖)⁻¹ • x - (‖y‖)⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : (‖x‖)⁻¹ • x - (‖y‖)⁻¹ • y =
      (‖x‖)⁻¹ • (x - y) + ((‖x‖)⁻¹ - (‖y‖)⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [h1]
  calc ‖(‖x‖)⁻¹ • (x - y) + ((‖x‖)⁻¹ - (‖y‖)⁻¹) • y‖
      ≤ ‖(‖x‖)⁻¹ • (x - y)‖ + ‖((‖x‖)⁻¹ - (‖y‖)⁻¹) • y‖ := norm_add_le _ _
    _ = (‖x‖)⁻¹ * ‖x - y‖ + |(‖x‖)⁻¹ - (‖y‖)⁻¹| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), Real.norm_eq_abs]
    _ = (‖x‖)⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖x‖ := by
        congr 1
        have heq : (‖x‖)⁻¹ - (‖y‖)⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
          field_simp [hx0.ne', hy0.ne']
        rw [heq, abs_div, abs_of_pos (mul_pos hx0 hy0)]
        field_simp [hx0.ne', hy0.ne']
    _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by
        rw [inv_mul_eq_div]
        have hle : |‖y‖ - ‖x‖| / ‖x‖ ≤ ‖x - y‖ / ‖x‖ := by
          refine div_le_div_of_nonneg_right ?_ hx0.le
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le x y
        linarith
    _ = 2 * ‖x - y‖ / ‖x‖ := by ring

lemma exists_dual_and_unit_vector {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (hinf : ¬ FiniteDimensional ℝ X') (F : Submodule ℝ X') [FiniteDimensional ℝ F] :
    ∃ (v : X') (ℓ : StrongDual ℝ X'),
      ‖v‖ = 1 ∧ (∀ x : X', |ℓ x| ≤ ‖x‖) ∧ (∀ w ∈ F, ℓ w = 0) ∧ (3 / 4 : ℝ) ≤ ℓ v := by
  have : IsClosed (F : Set X') := F.closed_of_finiteDimensional
  have hne_top : F ≠ ⊤ := by
    intro h
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ X') := h ▸ inferInstance
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := X')))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X', x₀ ∉ F := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ => hall x)
  let q₀ : X' ⧸ F := Submodule.Quotient.mk x₀
  have hq₀ : q₀ ≠ 0 := by
    intro h
    exact hx₀ ((Submodule.Quotient.mk_eq_zero F).mp h)
  have hq0_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ q₀ hq0_pos.ne'
  let mkQL : X' →L[ℝ] X' ⧸ F := F.mkQ.mkContinuous 1 fun x => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le F x
  let ℓ : StrongDual ℝ X' := g.comp mkQL
  have hℓ_le : ∀ x : X', |ℓ x| ≤ ‖x‖ := fun x => by
    change ‖g (Submodule.Quotient.mk x)‖ ≤ ‖x‖
    calc ‖g (Submodule.Quotient.mk x)‖ ≤ ‖g‖ * ‖(Submodule.Quotient.mk x : X' ⧸ F)‖ :=
          g.le_opNorm _
      _ = ‖(Submodule.Quotient.mk x : X' ⧸ F)‖ := by rw [hg_norm, one_mul]
      _ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le F x
  have hℓ_F : ∀ w ∈ F, ℓ w = 0 := fun w hw => by
    change g (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero F).mpr hw, map_zero]
  obtain ⟨u, hu_mk, hwu⟩ :=
    Submodule.Quotient.norm_mk_lt q₀ (show 0 < (1 / 3 : ℝ) * ‖q₀‖ by linarith)
  have hu_pos : 0 < ‖u‖ := by
    have : ‖q₀‖ ≤ ‖u‖ := by rw [← hu_mk]; exact Submodule.Quotient.norm_mk_le F u
    linarith
  let v := (‖u‖)⁻¹ • u
  refine ⟨v, ℓ, ?_, hℓ_le, hℓ_F, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  · change ℓ ((‖u‖)⁻¹ • u) ≥ 3 / 4
    rw [map_smul, smul_eq_mul]
    have hℓu : ℓ u = ‖q₀‖ := by
      change g (Submodule.Quotient.mk u) = ‖q₀‖
      rw [hu_mk, hg_val]
      rfl
    rw [hℓu]
    have hle : ‖u‖ ≤ (4 / 3 : ℝ) * ‖q₀‖ := by linarith
    rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ hu_pos]
    linarith

lemma radialProj_biLipschitz {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {F : Submodule ℝ X'} {v : X'} {ℓ : StrongDual ℝ X'}
    (hv : ‖v‖ = 1) (hℓ_le : ∀ x : X', |ℓ x| ≤ ‖x‖) (hℓ_F : ∀ w ∈ F, ℓ w = 0)
    (hℓv : (3 / 4 : ℝ) ≤ ℓ v) {w₁ w₂ : X'} (hw₁F : w₁ ∈ F) (hw₂F : w₂ ∈ F)
    (hw₁ : ‖w₁‖ ≤ 1 / 4) (hw₂ : ‖w₂‖ ≤ 1 / 4) :
    let u₁ := (‖v + w₁‖)⁻¹ • (v + w₁)
    let u₂ := (‖v + w₂‖)⁻¹ • (v + w₂)
    ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
      (3 / 10 : ℝ) * ‖w₁ - w₂‖ ≤ ‖u₁ - u₂‖ ∧ ‖u₁ - u₂‖ ≤ (8 / 3 : ℝ) * ‖w₁ - w₂‖ := by
  have hs₁_lo : (3 / 4 : ℝ) ≤ ‖v + w₁‖ := by
    have := norm_add_le (v + w₁) (-w₁)
    rw [add_neg_cancel_right, norm_neg, hv] at this
    linarith
  have hs₂_lo : (3 / 4 : ℝ) ≤ ‖v + w₂‖ := by
    have := norm_add_le (v + w₂) (-w₂)
    rw [add_neg_cancel_right, norm_neg, hv] at this
    linarith
  have hs₁_hi : ‖v + w₁‖ ≤ 5 / 4 := (norm_add_le v w₁).trans (by rw [hv]; linarith)
  have hs₂_hi : ‖v + w₂‖ ≤ 5 / 4 := (norm_add_le v w₂).trans (by rw [hv]; linarith)
  have hs₁_pos : 0 < ‖v + w₁‖ := by linarith
  have hs₂_pos : 0 < ‖v + w₂‖ := by linarith
  have hne₁ : v + w₁ ≠ 0 := norm_pos_iff.mp hs₁_pos
  have hne₂ : v + w₂ ≠ 0 := norm_pos_iff.mp hs₂_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_pos.le), inv_mul_cancel₀ hs₁_pos.ne']
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₂_pos.le), inv_mul_cancel₀ hs₂_pos.ne']
  · set u₁ := (‖v + w₁‖)⁻¹ • (v + w₁)
    set u₂ := (‖v + w₂‖)⁻¹ • (v + w₂)
    have hℓ_diff : ℓ (u₁ - u₂) = ℓ v * ((‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹) := by
      simp only [u₁, u₂, map_sub, map_smul, map_add, hℓ_F w₁ hw₁F, hℓ_F w₂ hw₂F, add_zero,
        smul_eq_mul]
      ring
    have hinv_diff : |(‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹| ≤ (4 / 3 : ℝ) * ‖u₁ - u₂‖ := by
      have h1 : |ℓ (u₁ - u₂)| ≤ ‖u₁ - u₂‖ := hℓ_le _
      rw [hℓ_diff, abs_mul, abs_of_pos (by linarith : 0 < ℓ v)] at h1
      nlinarith [abs_nonneg ((‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹)]
    have hdecomp : (‖v + w₁‖)⁻¹ • (w₁ - w₂) =
        (u₁ - u₂) - ((‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹) • (v + w₂) := by
      simp only [u₁, u₂, sub_smul, smul_add, smul_sub]
      abel
    have hnorm : (‖v + w₁‖)⁻¹ * ‖w₁ - w₂‖ ≤ (8 / 3 : ℝ) * ‖u₁ - u₂‖ := by
      have h0 : (‖v + w₁‖)⁻¹ * ‖w₁ - w₂‖ = ‖(‖v + w₁‖)⁻¹ • (w₁ - w₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_pos.le)]
      rw [h0, hdecomp]
      calc ‖(u₁ - u₂) - ((‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹) • (v + w₂)‖
          ≤ ‖u₁ - u₂‖ + ‖((‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹) • (v + w₂)‖ := norm_sub_le _ _
        _ = ‖u₁ - u₂‖ + |(‖v + w₁‖)⁻¹ - (‖v + w₂‖)⁻¹| * ‖v + w₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u₁ - u₂‖ + ((4 / 3 : ℝ) * ‖u₁ - u₂‖) * (5 / 4 : ℝ) := by
            have hmul2 := mul_le_mul hinv_diff hs₂_hi (norm_nonneg _) (by positivity)
            linarith
        _ = (8 / 3 : ℝ) * ‖u₁ - u₂‖ := by ring
    have hmul := mul_le_mul_of_nonneg_left hnorm hs₁_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hs₁_pos.ne', one_mul] at hmul
    nlinarith [norm_nonneg (u₁ - u₂)]
  · have hup := norm_unitize_sub_le hne₁ hne₂
    have hsub : (v + w₁) - (v + w₂) = w₁ - w₂ := by abel
    rw [hsub] at hup
    calc ‖(‖v + w₁‖)⁻¹ • (v + w₁) - (‖v + w₂‖)⁻¹ • (v + w₂)‖
        ≤ 2 * ‖w₁ - w₂‖ / ‖v + w₁‖ := hup
      _ ≤ 2 * ‖w₁ - w₂‖ / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hs₁_lo
      _ = (8 / 3 : ℝ) * ‖w₁ - w₂‖ := by ring

lemma hasSomeMarkovType_of_sphere (X' : Type) [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hS : HasSomeMarkovType (UnitSphere X') q) :
    HasSomeMarkovType X' q := by
  by_cases hfin : FiniteDimensional ℝ X'
  · exact hasSomeMarkovType_of_finiteDimensional X' hq1 hq2
  have hq0 : 0 < q := by linarith
  obtain ⟨K, hK0, hK⟩ := hS
  refine ⟨(80 / 9 : ℝ) * K, by positivity, fun Y _ _ M f n => ?_⟩
  let F : Submodule ℝ X' := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ F :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  obtain ⟨v, ℓ, hv, hℓ_le, hℓ_F, hℓv⟩ := exists_dual_and_unit_vector hfin F
  let R : ℝ := 1 + ∑ y : Y, ‖f y‖
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ y : Y, ‖f y‖ := Finset.sum_nonneg fun y _ => norm_nonneg _
    linarith
  let ε : ℝ := (4 * R)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_bound : ∀ y : Y, ‖ε • f y‖ ≤ 1 / 4 := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hfy : ‖f y‖ ≤ R := by
      have := Finset.single_le_sum (f := fun z => ‖f z‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y)
      linarith
    calc ε * ‖f y‖ ≤ ε * R := mul_le_mul_of_nonneg_left hfy hε_pos.le
      _ = 1 / 4 := by unfold ε; field_simp [hR_pos.ne']
  have hwF : ∀ y : Y, ε • f y ∈ F := fun y =>
    F.smul_mem ε (Submodule.subset_span (Set.mem_range_self y))
  have hnorm_u : ∀ y : Y, ‖(‖v + ε • f y‖)⁻¹ • (v + ε • f y)‖ = 1 := fun y =>
    (radialProj_biLipschitz hv hℓ_le hℓ_F hℓv (hwF y) (hwF y) (hε_bound y) (hε_bound y)).1
  let g : Y → UnitSphere X' := fun y => ⟨(‖v + ε • f y‖)⁻¹ • (v + ε • f y), hnorm_u y⟩
  have hbilip : ∀ i j : Y,
      (3 / 10 : ℝ) * ε * dist (f i) (f j) ≤ dist (g i) (g j) ∧
        dist (g i) (g j) ≤ (8 / 3 : ℝ) * ε * dist (f i) (f j) := by
    intro i j
    have hb := radialProj_biLipschitz hv hℓ_le hℓ_F hℓv (hwF i) (hwF j)
      (hε_bound i) (hε_bound j)
    have hdiff : ‖ε • f i - ε • f j‖ = ε * dist (f i) (f j) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε_pos.le, dist_eq_norm]
    rw [Subtype.dist_eq, dist_eq_norm (g i : X')]
    rw [mul_assoc, mul_assoc, ← hdiff]
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hMTg := hK Y M g n
  have hc_pos : 0 < (3 / 10 : ℝ) * ε := by positivity
  have hcp_pos : 0 < ((3 / 10 : ℝ) * ε) ^ q := Real.rpow_pos_of_pos hc_pos q
  have hLHS : ((3 / 10 : ℝ) * ε) ^ q *
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q ≤
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (g i) (g j) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ((3 / 10 : ℝ) * ε * dist (f i) (f j)) ^ q ≤ dist (g i) (g j) ^ q :=
      Real.rpow_le_rpow (mul_nonneg hc_pos.le dist_nonneg) (hbilip i j).1 hq0.le
    rw [Real.mul_rpow hc_pos.le dist_nonneg] at h1
    calc ((3 / 10 : ℝ) * ε) ^ q * (M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q)
        = M.π i * (M.A ^ n) i j * (((3 / 10 : ℝ) * ε) ^ q * dist (f i) (f j) ^ q) := by ring
      _ ≤ M.π i * (M.A ^ n) i j * dist (g i) (g j) ^ q :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (M.π_nonneg i) (rmc_pow_nonneg M n i j))
  have hRHS : ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (g i) (g j) ^ q ≤
      ((8 / 3 : ℝ) * ε) ^ q * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : dist (g i) (g j) ^ q ≤ ((8 / 3 : ℝ) * ε * dist (f i) (f j)) ^ q :=
      Real.rpow_le_rpow dist_nonneg (hbilip i j).2 hq0.le
    rw [Real.mul_rpow (by positivity) dist_nonneg] at h1
    calc M.π i * M.A i j * dist (g i) (g j) ^ q
        ≤ M.π i * M.A i j * (((8 / 3 : ℝ) * ε) ^ q * dist (f i) (f j) ^ q) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j))
      _ = ((8 / 3 : ℝ) * ε) ^ q * (M.π i * M.A i j * dist (f i) (f j) ^ q) := by ring
  have hratio : ((3 / 10 : ℝ) * ε) ^ q * ((80 / 9 : ℝ) * K) ^ q =
      ((8 / 3 : ℝ) * ε) ^ q * K ^ q := by
    rw [← Real.mul_rpow hc_pos.le (by positivity), ← Real.mul_rpow (by positivity) hK0]
    congr 1; ring
  have hcomb : ((3 / 10 : ℝ) * ε) ^ q *
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q ≤
      ((3 / 10 : ℝ) * ε) ^ q * (((80 / 9 : ℝ) * K) ^ q * (n : ℝ) *
        ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by
    calc ((3 / 10 : ℝ) * ε) ^ q *
          ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q
        ≤ K ^ q * (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (g i) (g j) ^ q :=
          hLHS.trans hMTg
      _ ≤ K ^ q * (n : ℝ) * (((8 / 3 : ℝ) * ε) ^ q *
            ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) :=
          mul_le_mul_of_nonneg_left hRHS (by positivity)
      _ = ((3 / 10 : ℝ) * ε) ^ q * (((80 / 9 : ℝ) * K) ^ q * (n : ℝ) *
            ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by
          calc K ^ q * (n : ℝ) * (((8 / 3 : ℝ) * ε) ^ q *
                ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q)
              = (((8 / 3 : ℝ) * ε) ^ q * K ^ q) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by ring
            _ = (((3 / 10 : ℝ) * ε) ^ q * ((80 / 9 : ℝ) * K) ^ q) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by rw [← hratio]
            _ = ((3 / 10 : ℝ) * ε) ^ q * (((80 / 9 : ℝ) * K) ^ q * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by ring
  exact le_of_mul_le_mul_left hcomb hcp_pos

theorem conjunct1_sphere (X' : Type) [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    HasSomeMarkovType X' q ↔ HasSomeMarkovType (UnitSphere X') q := by
  constructor
  · rintro ⟨K, hK0, hK⟩
    exact ⟨K, hK0, fun Y _ _ M f n => hK Y M (fun y => (f y : X')) n⟩
  · exact hasSomeMarkovType_of_sphere X' hq1 hq2

theorem conjunct2_snowflake (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p q c C : ℝ)
    (ψ : UnitSphere X' → X) (hq1 : 1 ≤ q) (hqp : q ≤ p) (hp2 : p ≤ 2)
    (hX : HasSomeMarkovType X p) (hψ : IsSnowflakeEmbedding ψ (q / p) c C) :
    HasSomeMarkovType X' q := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨K, hK0, hK⟩ := hX
  obtain ⟨hc, hC, hbound⟩ := hψ
  refine hasSomeMarkovType_of_sphere X' hq1 (hqp.trans hp2) ?_
  refine ⟨((C / c) * K) ^ (p / q), by positivity, fun Y _ _ M f n => ?_⟩
  have hMT := hK Y M (ψ ∘ f) n
  have hLHS : c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q ≤
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (ψ (f i)) (ψ (f j)) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : (c * dist (f i) (f j) ^ (q / p)) ^ p ≤ dist (ψ (f i)) (ψ (f j)) ^ p :=
      Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg dist_nonneg _))
        (hbound (f i) (f j)).1 hp0.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul dist_nonneg, div_mul_cancel₀ _ hp0.ne'] at h1
    calc c ^ p * (M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q)
        = M.π i * (M.A ^ n) i j * (c ^ p * dist (f i) (f j) ^ q) := by ring
      _ ≤ M.π i * (M.A ^ n) i j * dist (ψ (f i)) (ψ (f j)) ^ p :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (M.π_nonneg i) (rmc_pow_nonneg M n i j))
  have hRHS : ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (ψ (f i)) (ψ (f j)) ^ p ≤
      C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : dist (ψ (f i)) (ψ (f j)) ^ p ≤ (C * dist (f i) (f j) ^ (q / p)) ^ p :=
      Real.rpow_le_rpow dist_nonneg (hbound (f i) (f j)).2 hp0.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul dist_nonneg, div_mul_cancel₀ _ hp0.ne'] at h1
    calc M.π i * M.A i j * dist (ψ (f i)) (ψ (f j)) ^ p
        ≤ M.π i * M.A i j * (C ^ p * dist (f i) (f j) ^ q) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j))
      _ = C ^ p * (M.π i * M.A i j * dist (f i) (f j) ^ q) := by ring
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hpow : (((C / c) * K) ^ (p / q)) ^ q = (C / c * K) ^ p := by
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hq0.ne']
  have hmul : c ^ p * (((C / c) * K) ^ (p / q)) ^ q = C ^ p * K ^ p := by
    rw [hpow, Real.mul_rpow (div_nonneg hC hc.le) hK0, Real.div_rpow hC hc.le]
    field_simp [hcp.ne']
  have hcomb : c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q ≤
      c ^ p * ((((C / c) * K) ^ (p / q)) ^ q * (n : ℝ) *
        ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by
    calc c ^ p * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ q
        ≤ K ^ p * (n : ℝ) * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
            dist (ψ (f i)) (ψ (f j)) ^ p := hLHS.trans hMT
      _ ≤ K ^ p * (n : ℝ) * (C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
            dist (f i) (f j) ^ q) :=
          mul_le_mul_of_nonneg_left hRHS (by positivity)
      _ = c ^ p * ((((C / c) * K) ^ (p / q)) ^ q * (n : ℝ) *
            ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by
          calc K ^ p * (n : ℝ) * (C ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j *
                dist (f i) (f j) ^ q)
              = (C ^ p * K ^ p) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by ring
            _ = (c ^ p * (((C / c) * K) ^ (p / q)) ^ q) * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q := by rw [← hmul]
            _ = c ^ p * ((((C / c) * K) ^ (p / q)) ^ q * (n : ℝ) *
                  ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ q) := by ring
  exact le_of_mul_le_mul_left hcomb hcp

theorem conjunct2_biLipschitz (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p L₁ L₂ : ℝ)
    (φ : UnitSphere X' ≃ UnitSphere X) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hX : HasSomeMarkovType X p) (hφ : IsHolderOnSphere φ 1 L₁)
    (hφi : IsHolderOnSphere φ.symm 1 L₂) :
    HasSomeMarkovType X' p := by
  have hp0 : 0 < p := by linarith
  by_cases hL₂ : L₂ = 0
  · -- Then `UnitSphere X'` is a subsingleton!
    refine hasSomeMarkovType_of_sphere X' hp1 hp2 ⟨0, le_rfl, fun Y _ _ M f n => ?_⟩
    have h0 : ∀ i j : Y, dist (f i) (f j) = 0 := fun i j => by
      have h := hφi.2 (φ (f i)) (φ (f j))
      simp only [Equiv.symm_apply_apply, hL₂, zero_mul] at h
      exact le_antisymm h dist_nonneg
    simp [h0, Real.zero_rpow hp0.ne']
  have hL₂_pos : 0 < L₂ := lt_of_le_of_ne hφi.1 (Ne.symm hL₂)
  refine conjunct2_snowflake X X' p p L₂⁻¹ L₁ (fun u => (φ u : X)) hp1 le_rfl hp2 hX ?_
  rw [div_self hp0.ne']
  refine ⟨inv_pos.mpr hL₂_pos, hφ.1, fun u v => ?_⟩
  simp only [Real.rpow_one]
  constructor
  · have h := hφi.2 (φ u) (φ v)
    simp only [Equiv.symm_apply_apply, Real.rpow_one] at h
    rw [inv_mul_le_iff₀ hL₂_pos]
    exact h
  · rw [← Subtype.dist_eq]
    simpa [Real.rpow_one] using hφ.2 u v

end SpherePrinciple

/-! ### Section 4: Impossibility of surjective snowflaked sphere homeomorphisms (Conjunct 3) -/

section SurjectiveObstruction

lemma exists_close_distinct_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : ∃ a b : X, LinearIndependent ℝ ![a, b]) :
    ∃ a₀ b₁ : UnitSphere X, a₀ ≠ b₁ ∧ dist a₀ b₁ ≤ 1 / 2 := by
  obtain ⟨a, b, hli⟩ := hdim
  have ha0 : a ≠ 0 := hli.ne_zero 0
  have hb0 : b ≠ 0 := hli.ne_zero 1
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let u := (‖a‖)⁻¹ • a
  let e := (‖b‖)⁻¹ • b
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
  let w := u + (1 / 4 : ℝ) • e
  have hw_lo : (3 / 4 : ℝ) ≤ ‖w‖ := by
    have h1 := norm_add_le w (-((1 / 4 : ℝ) • e))
    rw [show w + -((1 / 4 : ℝ) • e) = u by simp [w], hu, norm_neg, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by norm_num)] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hu_ne : u ≠ 0 := by rw [← norm_pos_iff, hu]; norm_num
  let a₀ : UnitSphere X := ⟨u, hu⟩
  let b₁ : UnitSphere X := ⟨(‖w‖)⁻¹ • w, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']⟩
  refine ⟨a₀, b₁, ?_, ?_⟩
  · intro heq
    have hvec : u = (‖w‖)⁻¹ • w := congrArg Subtype.val heq
    have hsm : ‖w‖ • u = w := by
      rw [hvec, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    have hcomb : (‖w‖ - 1) • u + (-(1 / 4 : ℝ)) • e = 0 := by
      have : ‖w‖ • u - w = 0 := sub_eq_zero.mpr hsm
      calc (‖w‖ - 1) • u + (-(1 / 4 : ℝ)) • e = ‖w‖ • u - (u + (1 / 4 : ℝ) • e) := by
            rw [sub_smul, one_smul, neg_smul]; abel
        _ = 0 := this
    have hlin : ((‖w‖ - 1) * (‖a‖)⁻¹) • a + ((-(1 / 4 : ℝ)) * (‖b‖)⁻¹) • b = 0 := by
      simpa [u, e, smul_smul] using hcomb
    have hsum : ∑ i : Fin 2, (![(‖w‖ - 1) * (‖a‖)⁻¹, (-(1 / 4 : ℝ)) * (‖b‖)⁻¹] i) •
        (![a, b] i) = 0 := by
      simpa [Fin.sum_univ_two] using hlin
    have hzero := (Fintype.linearIndependent_iff.mp hli)
      ![(‖w‖ - 1) * (‖a‖)⁻¹, (-(1 / 4 : ℝ)) * (‖b‖)⁻¹] hsum 1
    simp only [Matrix.cons_val_one] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · norm_num at h
    · exact (inv_ne_zero hb_pos.ne') h
  · rw [Subtype.dist_eq, dist_eq_norm]
    have hup := norm_unitize_sub_le hu_ne hw_ne
    have hdiff : ‖u - w‖ = 1 / 4 := by
      have : u - w = -((1 / 4 : ℝ) • e) := by simp [w]
      rw [this, norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
    simp only [a₀, b₁, hu, inv_one, one_smul, div_one, hdiff] at hup ⊢
    linarith

theorem conjunct3_no_snowflake (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (θ c : ℝ)
    (φ : UnitSphere X' → UnitSphere X) (hdim : ∃ a b : X, LinearIndependent ℝ ![a, b])
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) (hsurj : Function.Surjective φ) :
    ¬ ∀ u v : UnitSphere X', c * (dist u v) ^ θ ≤ dist (φ u) (φ v) := by
  intro hlow
  obtain ⟨a₀, b₁, hne, hdist⟩ := exists_close_distinct_unit hdim
  have hw_lo : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 / 2 : ℝ) ≤ ‖(1 - t) • (a₀ : X) + t • (b₁ : X)‖ := by
    intro t ht0 ht1
    have heq : (1 - t) • (a₀ : X) + t • (b₁ : X) = (a₀ : X) + t • ((b₁ : X) - (a₀ : X)) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    have h1 := norm_add_le ((a₀ : X) + t • ((b₁ : X) - (a₀ : X)))
      (-(t • ((b₁ : X) - (a₀ : X))))
    rw [add_neg_cancel_right, a₀.2, norm_neg, norm_smul, Real.norm_of_nonneg ht0] at h1
    have hba : ‖(b₁ : X) - (a₀ : X)‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hdist
    nlinarith
  let γ : ℝ → UnitSphere X := fun t =>
    if h : 0 ≤ t ∧ t ≤ 1 then
      let w := (1 - t) • (a₀ : X) + t • (b₁ : X)
      ⟨(‖w‖)⁻¹ • w, by
        have hp : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) (hw_lo t h.1 h.2)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']⟩
    else a₀
  have hγ0 : γ 0 = a₀ := by
    apply Subtype.ext
    simp [γ, a₀.2]
  have hγ1 : γ 1 = b₁ := by
    apply Subtype.ext
    simp [γ, b₁.2]
  have hγ_lip : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      dist (γ s) (γ t) ≤ 2 * |s - t| := by
    intro s t hs0 hs1 ht0 ht1
    rw [Subtype.dist_eq, dist_eq_norm]
    simp only [γ, hs0, hs1, ht0, ht1, and_self, dite_true]
    set ws := (1 - s) • (a₀ : X) + s • (b₁ : X)
    set wt := (1 - t) • (a₀ : X) + t • (b₁ : X)
    have hws : (1 / 2 : ℝ) ≤ ‖ws‖ := hw_lo s hs0 hs1
    have hwt : (1 / 2 : ℝ) ≤ ‖wt‖ := hw_lo t ht0 ht1
    have hup := norm_unitize_sub_le (norm_pos_iff.mp (by linarith : 0 < ‖ws‖))
      (norm_pos_iff.mp (by linarith : 0 < ‖wt‖))
    have hdiff : ws - wt = (s - t) • ((b₁ : X) - (a₀ : X)) := by
      simp only [ws, wt, sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hup
    have hba : ‖(b₁ : X) - (a₀ : X)‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hdist
    calc ‖(‖ws‖)⁻¹ • ws - (‖wt‖)⁻¹ • wt‖
        ≤ 2 * (|s - t| * ‖(b₁ : X) - (a₀ : X)‖) / ‖ws‖ := hup
      _ ≤ 2 * (|s - t| * (1 / 2 : ℝ)) / (1 / 2 : ℝ) := by
          refine div_le_div₀ (by positivity) ?_ (by norm_num) hws
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hba (abs_nonneg _)) (by norm_num)
      _ = 2 * |s - t| := by ring
  let h : ℝ → UnitSphere X' := fun t => (hsurj (γ t)).choose
  have hh : ∀ t, φ (h t) = γ t := fun t => (hsurj (γ t)).choose_spec
  have hd_pos : 0 < dist (h 0) (h 1) := by
    rw [dist_pos]
    intro heq
    have : a₀ = b₁ := by rw [← hγ0, ← hγ1, ← hh 0, ← hh 1, heq]
    exact hne this
  have hstep : ∀ (N : ℕ), 0 < N →
      dist (h 0) (h 1) ≤ (2 / c) ^ (1 / θ) * (N : ℝ) ^ (1 - 1 / θ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let g : Fin (N + 1) → UnitSphere X' := fun j => h ((j.val : ℝ) / (N : ℝ))
    have h0 : g 0 = h 0 := by simp [g]
    have h1 : g (Fin.last N) = h 1 := by simp [g, div_self hN_pos.ne']
    have htri := dist_path_triangle N g
    rw [h0, h1] at htri
    have hterm : ∀ j : Fin N, dist (g j.castSucc) (g j.succ) ≤
        (2 / c) ^ (1 / θ) * ((N : ℝ) ^ (1 / θ))⁻¹ := by
      intro j
      have hj0 : 0 ≤ (j.val : ℝ) / (N : ℝ) := by positivity
      have hj1 : (j.val : ℝ) / (N : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) hN_pos.le
      have hj2 : 0 ≤ ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
      have hj3 : ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast j.isLt) hN_pos.le
      have hlowj := hlow (g j.castSucc) (g j.succ)
      rw [show φ (g j.castSucc) = γ ((j.val : ℝ) / (N : ℝ)) from hh _,
        show φ (g j.succ) = γ (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) from hh _] at hlowj
      have hlipj := hγ_lip _ _ hj0 hj1 hj2 hj3
      have hsub : |(j.val : ℝ) / (N : ℝ) - ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)| = (N : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, ← sub_div]
        have : (j.val : ℝ) - ((j.val : ℝ) + 1) = -1 := by ring
        rw [this, abs_div, abs_neg, abs_one, abs_of_pos hN_pos, one_div]
      rw [hsub] at hlipj
      have hle : dist (g j.castSucc) (g j.succ) ^ θ ≤ (2 / c) / (N : ℝ) := by
        have := hlowj.trans hlipj
        rw [le_div_iff₀ hN_pos]
        have : c * (dist (g j.castSucc) (g j.succ) ^ θ * (N : ℝ)) ≤ 2 := by
          have hmul := mul_le_mul_of_nonneg_right this hN_pos.le
          rw [mul_assoc 2, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
          linarith
        exact (le_div_iff₀ hc).mpr (by linarith)
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hle (by positivity : 0 ≤ 1 / θ)
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hθ0.ne', Real.rpow_one,
        Real.div_rpow (by positivity) hN_pos.le, div_eq_mul_inv] at hrp
      exact hrp
    calc dist (h 0) (h 1)
        ≤ ∑ j : Fin N, dist (g j.castSucc) (g j.succ) := htri
      _ ≤ ∑ _j : Fin N, (2 / c) ^ (1 / θ) * ((N : ℝ) ^ (1 / θ))⁻¹ :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (N : ℝ) * ((2 / c) ^ (1 / θ) * ((N : ℝ) ^ (1 / θ))⁻¹) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (2 / c) ^ (1 / θ) * (N : ℝ) ^ (1 - 1 / θ) := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv]; ring
  -- Pick `N` large enough that `(2 / c)^(1/θ) * N^(1 - 1/θ) < dist (h 0) (h 1)`.
  have hexp_pos : 0 < 1 / θ - 1 := by
    have : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
    linarith
  let M : ℝ := ((2 / c) ^ (1 / θ) / dist (h 0) (h 1)) ^ (1 / (1 / θ - 1))
  obtain ⟨N, hNM⟩ := exists_nat_gt (max M 1)
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNM
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hbound := hstep N hN_pos
  have hM_lt : M < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNM
  have hpow_lt : (2 / c) ^ (1 / θ) / dist (h 0) (h 1) < (N : ℝ) ^ (1 / θ - 1) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM_lt hexp_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hneg : (N : ℝ) ^ (1 - 1 / θ) = ((N : ℝ) ^ (1 / θ - 1))⁻¹ := by
    rw [show 1 - 1 / θ = -(1 / θ - 1) by ring, Real.rpow_neg (by linarith)]
  rw [hneg] at hbound
  have hNp : 0 < (N : ℝ) ^ (1 / θ - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hcontra : (2 / c) ^ (1 / θ) * ((N : ℝ) ^ (1 / θ - 1))⁻¹ < dist (h 0) (h 1) := by
    rw [div_lt_iff₀ hd_pos] at hpow_lt
    rw [← div_eq_mul_inv, div_lt_iff₀ hNp]
    linarith
  linarith

theorem conjunct3_biHolder_le_one (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (α γ L₁ L₂ : ℝ)
    (φ : UnitSphere X' ≃ UnitSphere X)
    (hdim : ∃ a b : X, LinearIndependent ℝ ![a, b])
    (hdim' : ∃ a' b' : X', LinearIndependent ℝ ![a', b'])
    (hα : 0 < α) (hγ : 0 < γ)
    (hφ : IsHolderOnSphere φ α L₁) (hφi : IsHolderOnSphere φ.symm γ L₂) :
    α ≤ 1 ∧ γ ≤ 1 := by
  have hside : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] {β L : ℝ} (ψ : UnitSphere B ≃ UnitSphere A),
      (∃ a b : A, LinearIndependent ℝ ![a, b]) →
      (∃ a' b' : B, LinearIndependent ℝ ![a', b']) →
      0 < β → IsHolderOnSphere ψ.symm β L → β ≤ 1 := by
    intro A B _ _ _ _ β L ψ hA hB hβ hψi
    by_contra hgt
    push Not at hgt
    obtain ⟨u₀, v₀, huv, _⟩ := exists_close_distinct_unit hB
    have hL_pos : 0 < L := by
      have hd : 0 < dist u₀ v₀ := dist_pos.mpr huv
      have h1 := hψi.2 (ψ u₀) (ψ v₀)
      simp only [Equiv.symm_apply_apply] at h1
      by_contra hle
      have hL0 : L = 0 := le_antisymm (not_lt.mp hle) hψi.1
      rw [hL0, zero_mul] at h1
      linarith
    have hlow : ∀ u v : UnitSphere B,
        (L⁻¹) ^ (1 / β) * dist u v ^ (1 / β) ≤ dist (ψ u) (ψ v) := by
      intro u v
      have h1 := hψi.2 (ψ u) (ψ v)
      simp only [Equiv.symm_apply_apply] at h1
      have h2 : L⁻¹ * dist u v ≤ dist (ψ u) (ψ v) ^ β := by
        rw [inv_mul_le_iff₀ hL_pos]; exact h1
      have h3 := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hL_pos.le) dist_nonneg) h2
        (by positivity : 0 ≤ 1 / β)
      rw [Real.mul_rpow (inv_nonneg.mpr hL_pos.le) dist_nonneg,
        ← Real.rpow_mul dist_nonneg, mul_one_div_cancel hβ.ne', Real.rpow_one] at h3
      exact h3
    exact conjunct3_no_snowflake A B (1 / β) ((L⁻¹) ^ (1 / β)) ψ hA
      (by positivity) ((div_lt_one hβ).mpr hgt) (Real.rpow_pos_of_pos (inv_pos.mpr hL_pos) _)
      ψ.surjective hlow
  exact ⟨hside φ.symm hdim' hdim hα (by simpa using hφ), hside φ hdim hdim' hγ hφi⟩

end SurjectiveObstruction

/-! ### Section 5: Mixed-exponent inequality and Hamming-cube `ℓ_r^m` obstruction (Conjunct 4) -/

section HammingCube

theorem conjunct4a (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p K α γ L₁ L₂ : ℝ)
    (φ : UnitSphere X' ≃ UnitSphere X)
    (hp1 : 1 ≤ p) (_hp2 : p ≤ 2) (_hα : 0 < α) (hγ : 0 < γ)
    (hX : HasMarkovType X p K) (hφ : IsHolderOnSphere φ α L₁)
    (hφi : IsHolderOnSphere φ.symm γ L₂) :
    ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (M : ReversibleMarkovChain Y)
      (f : Y → UnitSphere X') (n : ℕ),
      ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ (p / γ) ≤
        L₂ ^ (p / γ) * L₁ ^ p * K ^ p * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ (α * p) := by
  intro Y _ _ M f n
  have hp0 : 0 < p := by linarith
  have hpg : 0 < p / γ := div_pos hp0 hγ
  have hLHS : ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ (p / γ) ≤
      L₂ ^ (p / γ) * ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j *
        dist (φ (f i)) (φ (f j)) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hφi.2 (φ (f i)) (φ (f j))
    simp only [Equiv.symm_apply_apply] at h1
    have h2 := Real.rpow_le_rpow dist_nonneg h1 hpg.le
    rw [Real.mul_rpow hφi.1 (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul dist_nonneg, mul_div_cancel₀ _ hγ.ne'] at h2
    calc M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ (p / γ)
        ≤ M.π i * (M.A ^ n) i j * (L₂ ^ (p / γ) * dist (φ (f i)) (φ (f j)) ^ p) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (M.π_nonneg i) (rmc_pow_nonneg M n i j))
      _ = L₂ ^ (p / γ) * (M.π i * (M.A ^ n) i j * dist (φ (f i)) (φ (f j)) ^ p) := by ring
  have hRHS : ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (φ (f i)) (φ (f j)) ^ p ≤
      L₁ ^ p * ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ (α * p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := Real.rpow_le_rpow dist_nonneg (hφ.2 (f i) (f j)) hp0.le
    rw [Real.mul_rpow hφ.1 (Real.rpow_nonneg dist_nonneg _),
      ← Real.rpow_mul dist_nonneg] at h1
    calc M.π i * M.A i j * dist (φ (f i)) (φ (f j)) ^ p
        ≤ M.π i * M.A i j * (L₁ ^ p * dist (f i) (f j) ^ (α * p)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (M.π_nonneg i) (M.A_nonneg i j))
      _ = L₁ ^ p * (M.π i * M.A i j * dist (f i) (f j) ^ (α * p)) := by ring
  have hMT := hX.2 Y M (fun y => (φ (f y) : X)) n
  calc ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * dist (f i) (f j) ^ (p / γ)
      ≤ L₂ ^ (p / γ) * (K ^ p * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (φ (f i)) (φ (f j)) ^ p) :=
        hLHS.trans (mul_le_mul_of_nonneg_left hMT (Real.rpow_nonneg hφi.1 _))
    _ ≤ L₂ ^ (p / γ) * (K ^ p * (n : ℝ) * (L₁ ^ p *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ (α * p))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRHS
            (mul_nonneg (Real.rpow_nonneg hX.1 _) (Nat.cast_nonneg n)))
          (Real.rpow_nonneg hφi.1 _)
    _ = L₂ ^ (p / γ) * L₁ ^ p * K ^ p * (n : ℝ) *
          ∑ i : Y, ∑ j : Y, M.π i * M.A i j * dist (f i) (f j) ^ (α * p) := by ring

def cubeA (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℝ :=
  Matrix.of fun σ τ =>
    (1 / (2 * (m : ℝ))) * ∑ k : Fin m, if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0

lemma cubeA_nonneg (m : ℕ) (σ τ : Fin m → Bool) : 0 ≤ cubeA m σ τ := by
  unfold cubeA
  simp only [Matrix.of_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  split_ifs <;> norm_num

lemma cubeA_symm (m : ℕ) (σ τ : Fin m → Bool) : cubeA m σ τ = cubeA m τ σ := by
  unfold cubeA
  simp only [Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : (∀ j : Fin m, j ≠ k → σ j = τ j) ↔ (∀ j : Fin m, j ≠ k → τ j = σ j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp [hiff]

lemma sum_cube_agree_off {m : ℕ} (σ : Fin m → Bool) (k : Fin m) (F : (Fin m → Bool) → ℝ) :
    (∑ τ : Fin m → Bool, (if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0) * F τ) =
      F (Function.update σ k false) + F (Function.update σ k true) := by
  have hsub : ∀ τ : Fin m → Bool,
      (∀ j : Fin m, j ≠ k → σ j = τ j) ↔
        τ = Function.update σ k false ∨ τ = Function.update σ k true := by
    intro τ
    constructor
    · intro h
      cases hτk : τ k
      · left; funext j
        by_cases hj : j = k
        · subst hj; simp [hτk]
        · simp [Function.update, hj, (h j hj).symm]
      · right; funext j
        by_cases hj : j = k
        · subst hj; simp [hτk]
        · simp [Function.update, hj, (h j hj).symm]
    · rintro (rfl | rfl) j hj <;> simp [Function.update, hj]
  have hne : Function.update σ k false ≠ Function.update σ k true := by
    intro h
    have := congrFun h k
    simp at this
  have hsum : (∑ τ : Fin m → Bool,
        (if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0) * F τ) =
      ∑ τ ∈ ({Function.update σ k false, Function.update σ k true} : Finset (Fin m → Bool)),
        (if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0) * F τ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
    rw [if_neg (fun h => ((hsub τ).mp h).elim hτ.1 hτ.2), zero_mul]
  rw [hsum, Finset.sum_pair hne, if_pos ((hsub _).mpr (Or.inl rfl)),
    if_pos ((hsub _).mpr (Or.inr rfl)), one_mul, one_mul]

lemma cubeA_row_sum {m : ℕ} (hm : 0 < m) (σ : Fin m → Bool) : ∑ τ, cubeA m σ τ = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold cubeA
  simp only [Matrix.of_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin m,
      (∑ τ : Fin m → Bool, if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0) = 2 := by
    intro k
    have := sum_cube_agree_off σ k (fun _ => (1 : ℝ))
    simpa [mul_one] using this.trans (by norm_num : (1 : ℝ) + 1 = 2)
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hm0]

lemma cubePi_sum (m : ℕ) : ∑ _σ : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]

lemma cubePi_reversible (m : ℕ) (σ τ : Fin m → Bool) :
    ((2 : ℝ) ^ m)⁻¹ * cubeA m σ τ = ((2 : ℝ) ^ m)⁻¹ * cubeA m τ σ := by
  rw [cubeA_symm]

lemma cubePi_nonneg (m : ℕ) (_σ : Fin m → Bool) : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := by
  positivity

def cubeChain (m : ℕ) (hm : 0 < m) : ReversibleMarkovChain (Fin m → Bool) where
  π := fun _ => ((2 : ℝ) ^ m)⁻¹
  A := cubeA m
  π_nonneg := cubePi_nonneg m
  π_sum := cubePi_sum m
  A_nonneg := cubeA_nonneg m
  A_row_sum := cubeA_row_sum hm
  reversible := cubePi_reversible m

def coordDiff {m : ℕ} (k : Fin m) (σ τ : Fin m → Bool) : ℝ :=
  if σ k ≠ τ k then 1 else 0

def hammingDist {m : ℕ} (σ τ : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, coordDiff k σ τ

lemma hammingDist_nonneg {m : ℕ} (σ τ : Fin m → Bool) : 0 ≤ hammingDist σ τ :=
  Finset.sum_nonneg fun k _ => by unfold coordDiff; split_ifs <;> norm_num

lemma hammingDist_le_m {m : ℕ} (σ τ : Fin m → Bool) : hammingDist σ τ ≤ (m : ℝ) := by
  calc hammingDist σ τ ≤ ∑ _k : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by unfold coordDiff; split_ifs <;> norm_num
    _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

lemma cubeA_pos_imp_hamming_le_one {m : ℕ} {σ τ : Fin m → Bool} (h : 0 < cubeA m σ τ) :
    hammingDist σ τ = 0 ∨ hammingDist σ τ = 1 := by
  unfold cubeA at h
  simp only [Matrix.of_apply] at h
  have hsum_pos : 0 < ∑ k : Fin m, if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0 := by
    by_contra hle
    have : cubeA m σ τ ≤ 0 := by
      unfold cubeA; simp only [Matrix.of_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hle)
    linarith [show 0 < cubeA m σ τ from by unfold cubeA; simp only [Matrix.of_apply]; exact h]
  obtain ⟨k₀, _, hk₀⟩ : ∃ k ∈ (Finset.univ : Finset (Fin m)),
      0 < (if ∀ j : Fin m, j ≠ k → σ j = τ j then (1 : ℝ) else 0) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  have hagree : ∀ j : Fin m, j ≠ k₀ → σ j = τ j := by
    by_contra hn
    rw [if_neg hn] at hk₀; linarith
  have hhd : hammingDist σ τ = coordDiff k₀ σ τ := by
    unfold hammingDist
    rw [Finset.sum_eq_single k₀]
    · intro j _ hjk; simp [coordDiff, hagree j hjk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hhd]; unfold coordDiff; split_ifs <;> simp

lemma cubeA_coordDiff_step {m : ℕ} (hm : 0 < m) (k : Fin m) (σ ρ : Fin m → Bool) :
    ∑ τ : Fin m → Bool, cubeA m σ τ * coordDiff k τ ρ =
      (1 - 1 / (m : ℝ)) * coordDiff k σ ρ + 1 / (2 * (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold cubeA
  simp only [Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  have hswap : (∑ τ : Fin m → Bool,
        (∑ j : Fin m, if ∀ l : Fin m, l ≠ j → σ l = τ l then (1 : ℝ) else 0) * coordDiff k τ ρ) =
      ∑ j : Fin m, ∑ τ : Fin m → Bool,
        (if ∀ l : Fin m, l ≠ j → σ l = τ l then (1 : ℝ) else 0) * coordDiff k τ ρ := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ j : Fin m,
      (∑ τ : Fin m → Bool,
        (if ∀ l : Fin m, l ≠ j → σ l = τ l then (1 : ℝ) else 0) * coordDiff k τ ρ) =
      if j = k then 1 else 2 * coordDiff k σ ρ := by
    intro j
    rw [sum_cube_agree_off σ j (fun τ => coordDiff k τ ρ)]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      unfold coordDiff
      cases hρ : ρ j <;> simp
    · rw [if_neg hjk]
      unfold coordDiff
      rw [Function.update_of_ne (Ne.symm hjk), Function.update_of_ne (Ne.symm hjk)]
      ring
  simp_rw [hterm]
  have hsum : (∑ j : Fin m, if j = k then (1 : ℝ) else 2 * coordDiff k σ ρ) =
      1 + ((m : ℝ) - 1) * (2 * coordDiff k σ ρ) := by
    have hsplit : (∑ j : Fin m, if j = k then (1 : ℝ) else 2 * coordDiff k σ ρ) =
        1 + ∑ j ∈ Finset.univ.erase k, (2 * coordDiff k σ ρ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hsum]
  field_simp [hm0]; ring

lemma cubeA_pow_coordDiff {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ∀ (n : ℕ) (σ : Fin m → Bool),
      ∑ τ : Fin m → Bool, (cubeA m ^ n) σ τ * coordDiff k σ τ =
        (1 / 2 : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ n)
  | 0, σ => by
      simp only [pow_zero, Matrix.one_apply, sub_self, mul_zero]
      rw [Finset.sum_eq_single σ (fun τ _ hτ => by rw [if_neg (Ne.symm hτ), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
      simp [coordDiff]
  | n + 1, σ => by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp_rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ ρ : Fin m → Bool,
          (∑ τ : Fin m → Bool, cubeA m σ ρ * (cubeA m ^ n) ρ τ * coordDiff k σ τ) =
            cubeA m σ ρ * ∑ τ : Fin m → Bool, (cubeA m ^ n) ρ τ * coordDiff k σ τ := by
        intro ρ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => mul_assoc _ _ _
      simp_rw [hinner]
      -- Swap step order: use `pow_succ` instead so `(A^n) σ ρ * A ρ τ`!
      have hcomm : (∑ ρ : Fin m → Bool, cubeA m σ ρ *
            ∑ τ : Fin m → Bool, (cubeA m ^ n) ρ τ * coordDiff k σ τ) =
          ∑ ρ : Fin m → Bool, (cubeA m ^ n) σ ρ *
            ∑ τ : Fin m → Bool, cubeA m ρ τ * coordDiff k τ σ := by
        have h1 : ∀ σ' τ', (cubeA m ^ (n + 1)) σ' τ' = ∑ ρ, (cubeA m ^ n) σ' ρ * cubeA m ρ τ' :=
          fun σ' τ' => by rw [pow_succ, Matrix.mul_apply]
        have h2 : ∀ σ' τ', (cubeA m ^ (n + 1)) σ' τ' = ∑ ρ, cubeA m σ' ρ * (cubeA m ^ n) ρ τ' :=
          fun σ' τ' => by rw [pow_succ', Matrix.mul_apply]
        calc ∑ ρ, cubeA m σ ρ * ∑ τ, (cubeA m ^ n) ρ τ * coordDiff k σ τ
            = ∑ τ, (∑ ρ, cubeA m σ ρ * (cubeA m ^ n) ρ τ) * coordDiff k σ τ := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
          _ = ∑ τ, (∑ ρ, (cubeA m ^ n) σ ρ * cubeA m ρ τ) * coordDiff k σ τ := by
              refine Finset.sum_congr rfl fun τ _ => by rw [← h2, h1]
          _ = ∑ ρ, (cubeA m ^ n) σ ρ * ∑ τ, cubeA m ρ τ * coordDiff k τ σ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
              have : coordDiff k σ τ = coordDiff k τ σ := by unfold coordDiff; simp [ne_comm]
              rw [this]
      rw [hcomm]
      simp_rw [cubeA_coordDiff_step hm k _ σ, mul_add, Finset.sum_add_distrib, ← mul_assoc,
        mul_comm ((cubeA m ^ n) σ _) (1 - 1 / (m : ℝ)), mul_assoc, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have hrow : ∑ ρ : Fin m → Bool, (cubeA m ^ n) σ ρ = 1 :=
        rmc_pow_row_sum (cubeChain m hm) n σ
      have hih : ∑ ρ : Fin m → Bool, (cubeA m ^ n) σ ρ * coordDiff k ρ σ =
          (1 / 2 : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ n) := by
        have := cubeA_pow_coordDiff hm k n σ
        refine Eq.trans (Finset.sum_congr rfl fun ρ _ => ?_) this
        have : coordDiff k ρ σ = coordDiff k σ ρ := by unfold coordDiff; simp [ne_comm]
        rw [this]
      rw [hrow, one_mul, hih]
      ring

lemma one_sub_inv_pow_le_half {m : ℕ} (hm : 0 < m) : (1 - 1 / (m : ℝ)) ^ m ≤ 1 / 2 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hprod : (1 - 1 / (m : ℝ)) * (1 + 1 / ((m : ℝ) - 1)) = 1 := by
    field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have hbern : (2 : ℝ) ≤ (1 + 1 / ((m : ℝ) - 1)) ^ m := by
    have hge : (-2 : ℝ) ≤ 1 / ((m : ℝ) - 1) := by
      have : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) := by positivity
      linarith
    have h1 := one_add_mul_le_pow hge m
    have h2 : (1 : ℝ) ≤ (m : ℝ) * (1 / ((m : ℝ) - 1)) := by
      rw [mul_one_div, one_le_div hm1_pos]; linarith
    linarith
  have hpos : 0 < (1 + 1 / ((m : ℝ) - 1)) ^ m := by positivity
  have hmul : (1 - 1 / (m : ℝ)) ^ m * (1 + 1 / ((m : ℝ) - 1)) ^ m = 1 := by
    rw [← mul_pow, hprod, one_pow]
  nlinarith [pow_nonneg (by
    have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
    linarith : (0 : ℝ) ≤ 1 - 1 / (m : ℝ)) m]

lemma cube_expected_hamming_m {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / 4 ≤ ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
      (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ * hammingDist σ τ := by
  have hinner : ∀ σ : Fin m → Bool,
      (m : ℝ) / 4 ≤ ∑ τ : Fin m → Bool, (cubeA m ^ m) σ τ * hammingDist σ τ := by
    intro σ
    unfold hammingDist
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [cubeA_pow_coordDiff hm _ m σ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hhalf := one_sub_inv_pow_le_half hm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc (m : ℝ) / 4 = (∑ σ : Fin m → Bool, (cubeChain m hm).π σ) * ((m : ℝ) / 4) := by
        rw [(cubeChain m hm).π_sum, one_mul]
    _ = ∑ σ : Fin m → Bool, (cubeChain m hm).π σ * ((m : ℝ) / 4) := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Fin m → Bool, (cubeChain m hm).π σ *
          ∑ τ : Fin m → Bool, (cubeA m ^ m) σ τ * hammingDist σ τ :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hinner σ) ((cubeChain m hm).π_nonneg σ)
    _ = ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
          (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ * hammingDist σ τ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => (mul_assoc _ _ _).symm

lemma cube_expected_hamming_step1 {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) :
    ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
      (cubeChain m hm).π σ * (cubeChain m hm).A σ τ * hammingDist σ τ ^ s = 1 / 2 := by
  have hpt : ∀ σ τ : Fin m → Bool,
      (cubeChain m hm).A σ τ * hammingDist σ τ ^ s =
        (cubeChain m hm).A σ τ * hammingDist σ τ := by
    intro σ τ
    rcases eq_or_lt_of_le (cubeA_nonneg m σ τ) with h0 | hpos
    · change cubeA m σ τ * _ = cubeA m σ τ * _; rw [← h0, zero_mul, zero_mul]
    · rcases cubeA_pos_imp_hamming_le_one hpos with h0 | h1
      · rw [h0, Real.zero_rpow hs.ne']
      · rw [h1, Real.one_rpow]
  have hstep : ∀ σ : Fin m → Bool,
      ∑ τ : Fin m → Bool, (cubeChain m hm).A σ τ * hammingDist σ τ = 1 / 2 := by
    intro σ
    change ∑ τ : Fin m → Bool, cubeA m σ τ * hammingDist σ τ = 1 / 2
    unfold hammingDist
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin m, ∑ τ : Fin m → Bool, cubeA m σ τ * coordDiff k σ τ =
        (1 / 2 : ℝ) * (1 - (1 - 1 / (m : ℝ))) := fun k => by
      simpa only [pow_one] using cubeA_pow_coordDiff hm k 1 σ
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm0]; ring
  calc ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
          (cubeChain m hm).π σ * (cubeChain m hm).A σ τ * hammingDist σ τ ^ s
      = ∑ σ : Fin m → Bool, (cubeChain m hm).π σ *
          ∑ τ : Fin m → Bool, (cubeChain m hm).A σ τ * hammingDist σ τ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by rw [mul_assoc, hpt]
    _ = ∑ σ : Fin m → Bool, (cubeChain m hm).π σ * (1 / 2 : ℝ) := by simp_rw [hstep]
    _ = (∑ σ : Fin m → Bool, (cubeChain m hm).π σ) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 1 / 2 := by rw [(cubeChain m hm).π_sum, one_mul]

lemma not_hasSomeMarkovType_of_containsUniformEllP {X' : Type} [NormedAddCommGroup X']
    [NormedSpace ℝ X'] {r q : ℝ} (hr : 1 ≤ r) (hrq : r < q)
    (hEll : ContainsUniformEllP X' r) : ¬ HasSomeMarkovType X' q := by
  rintro ⟨K, hK0, hK⟩
  obtain ⟨D, hD1, hT⟩ := hEll
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  have hqr : 1 < q / r := (one_lt_div hr0).mpr hrq
  have hexp : 0 < q / r - 1 := by linarith
  -- For every `m ≥ 1`, embed `{0, 1}^m` via `T` into `X'` and apply Jensen to `d_H ^ (q / r)`.
  have hbound : ∀ m : ℕ, 0 < m →
      ((m : ℝ) / 4) ^ (q / r) ≤ K ^ q * (m : ℝ) * (D ^ q * (1 / 2 : ℝ)) := by
    intro m hm
    obtain ⟨T, hTnorm⟩ := hT m hm
    let v : (Fin m → Bool) → (Fin m → ℝ) := fun σ k => if σ k then 1 else 0
    let f : (Fin m → Bool) → X' := fun σ => T (v σ)
    have hdiff : ∀ σ τ : Fin m → Bool,
        (∑ k : Fin m, |v σ k - v τ k| ^ r) = hammingDist σ τ := by
      intro σ τ
      unfold hammingDist coordDiff v
      refine Finset.sum_congr rfl fun k _ => ?_
      cases σ k <;> cases τ k <;> simp [Real.zero_rpow hr0.ne']
    have hdist_lo : ∀ σ τ : Fin m → Bool,
        hammingDist σ τ ^ (q / r) ≤ dist (f σ) (f τ) ^ q := by
      intro σ τ
      rw [dist_eq_norm, ← map_sub]
      have h1 := (hTnorm (v σ - v τ)).1
      rw [show (∑ k : Fin m, |(v σ - v τ) k| ^ r) = hammingDist σ τ from hdiff σ τ] at h1
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hammingDist_nonneg σ τ) _) h1 hq0.le
      rw [← Real.rpow_mul (hammingDist_nonneg σ τ), one_div_mul_eq_div] at h2
      exact h2
    have hdist_hi : ∀ σ τ : Fin m → Bool,
        dist (f σ) (f τ) ^ q ≤ D ^ q * hammingDist σ τ ^ (q / r) := by
      intro σ τ
      rw [dist_eq_norm, ← map_sub]
      have h1 := (hTnorm (v σ - v τ)).2
      rw [show (∑ k : Fin m, |(v σ - v τ) k| ^ r) = hammingDist σ τ from hdiff σ τ] at h1
      have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (hammingDist_nonneg σ τ) _),
        ← Real.rpow_mul (hammingDist_nonneg σ τ), one_div_mul_eq_div] at h2
      exact h2
    have hMT := hK (Fin m → Bool) (cubeChain m hm) f m
    have hw_sum : ∑ p : (Fin m → Bool) × (Fin m → Bool),
        (cubeChain m hm).π p.1 * ((cubeChain m hm).A ^ m) p.1 p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      have : ∀ σ, (∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ) =
          (cubeChain m hm).π σ := fun σ => by
        rw [← Finset.mul_sum, rmc_pow_row_sum (cubeChain m hm) m σ, mul_one]
      simp_rw [this, (cubeChain m hm).π_sum]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (q / r)) :=
      convexOn_rpow hqr.le
    have hjensen := hconv.map_sum_le
      (t := (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))))
      (w := fun p => (cubeChain m hm).π p.1 * ((cubeChain m hm).A ^ m) p.1 p.2)
      (p := fun p => hammingDist p.1 p.2)
      (fun p _ => mul_nonneg ((cubeChain m hm).π_nonneg p.1)
        (rmc_pow_nonneg (cubeChain m hm) m p.1 p.2))
      hw_sum (fun p _ => hammingDist_nonneg p.1 p.2)
    simp only [smul_eq_mul, Fintype.sum_prod_type] at hjensen
    have hLHS1 : ((m : ℝ) / 4) ^ (q / r) ≤
        (∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
          hammingDist σ τ) ^ (q / r) :=
      Real.rpow_le_rpow (by positivity) (cube_expected_hamming_m hm) (by positivity)
    have hLHS2 : ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
          hammingDist σ τ ^ (q / r) ≤
        ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ * dist (f σ) (f τ) ^ q :=
      Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left (hdist_lo σ τ)
          (mul_nonneg ((cubeChain m hm).π_nonneg σ) (rmc_pow_nonneg (cubeChain m hm) m σ τ))
    have hRHS : ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ * dist (f σ) (f τ) ^ q ≤
        D ^ q * (1 / 2 : ℝ) := by
      calc ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ * dist (f σ) (f τ) ^ q
          ≤ ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
              (D ^ q * hammingDist σ τ ^ (q / r)) :=
            Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
              mul_le_mul_of_nonneg_left (hdist_hi σ τ)
                (mul_nonneg ((cubeChain m hm).π_nonneg σ) ((cubeChain m hm).A_nonneg σ τ))
        _ = D ^ q * ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
              hammingDist σ τ ^ (q / r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ => by ring
        _ = D ^ q * (1 / 2 : ℝ) := by rw [cube_expected_hamming_step1 hm (by positivity)]
    exact (hLHS1.trans (hjensen.trans hLHS2)).trans
      (hMT.trans (mul_le_mul_of_nonneg_left hRHS (by positivity)))
  -- Contradiction as `m → ∞` since `q / r > 1`.
  let C : ℝ := 4 ^ (q / r) * (K ^ q * (D ^ q * (1 / 2 : ℝ)))
  obtain ⟨m, hmC⟩ := exists_nat_gt (max ((max C 0 + 1) ^ (1 / (q / r - 1))) 1)
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmC
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hb := hbound m hm_pos
  rw [Real.div_rpow (by positivity) (by norm_num)] at hb
  have h4p : 0 < (4 : ℝ) ^ (q / r) := Real.rpow_pos_of_pos (by norm_num) _
  have hb2 : (m : ℝ) ^ (q / r) ≤ C * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hb h4p.le
    rw [mul_div_cancel₀ _ h4p.ne'] at this
    calc (m : ℝ) ^ (q / r) ≤ 4 ^ (q / r) * (K ^ q * (m : ℝ) * (D ^ q * (1 / 2 : ℝ))) := this
      _ = C * (m : ℝ) := by unfold C; ring
  have hdiv : (m : ℝ) ^ (q / r - 1) ≤ C := by
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    rw [Real.rpow_sub hmp, Real.rpow_one, div_le_iff₀ hmp]
    exact hb2
  have hgt : max C 0 + 1 < (m : ℝ) ^ (q / r - 1) := by
    have hlt : (max C 0 + 1) ^ (1 / (q / r - 1)) < (m : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hmC
    have h1 := Real.rpow_lt_rpow (by positivity) hlt hexp
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one] at h1
    exact h1
  linarith [le_max_left C 0]

theorem conjunct4b (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p α L₁ r : ℝ)
    (φ : UnitSphere X' ≃ UnitSphere X) (hp1 : 1 ≤ p) (_hp2 : p ≤ 2) (hα : 0 < α)
    (hr : 1 ≤ r) (hX : HasSomeMarkovType X p) (hU : IsUniformHomeo φ)
    (hφ : IsHolderOnSphere φ α L₁) (hEll : ContainsUniformEllP X' r) :
    α * p ≤ r := by
  by_contra hgt
  push Not at hgt
  obtain ⟨K, hK0, hK⟩ := hX
  obtain ⟨D, hD1, hT⟩ := hEll
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hD_pos : 0 < D := by linarith
  -- By uniform continuity of `φ.symm`, get `η > 0` separating `dist u v ≥ 1/(8D)`.
  have huc := Metric.uniformContinuous_iff.mp hU.2 (1 / (8 * D)) (by positivity)
  obtain ⟨η, hη_pos, hη⟩ := huc
  have hsep : ∀ u v : UnitSphere X', (1 / (8 * D) : ℝ) ≤ dist u v → η ≤ dist (φ u) (φ v) := by
    intro u v huv
    by_contra hlt
    push Not at hlt
    have := hη hlt
    simp only [Equiv.symm_apply_apply] at this
    linarith
  -- For every `m ≥ 1`, map `{-1, 1}^m` normalized in `ℓ_r^m` via `T` onto `UnitSphere X'`.
  have hbound : ∀ m : ℕ, 0 < m →
      (1 / 8 : ℝ) * η ^ p ≤
        K ^ p * L₁ ^ p * (4 * D) ^ (α * p) * (1 / 2 : ℝ) * (m : ℝ) ^ (1 - α * p / r) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨T, hTnorm⟩ := hT m hm
    let u : (Fin m → Bool) → (Fin m → ℝ) := fun σ k =>
      (m : ℝ) ^ (-(1 / r)) * (if σ k then 1 else -1)
    have hu_norm : ∀ σ : Fin m → Bool, (∑ k : Fin m, |u σ k| ^ r) ^ (1 / r) = 1 := by
      intro σ
      have h1 : ∀ k : Fin m, |u σ k| ^ r = (m : ℝ)⁻¹ := by
        intro k
        unfold u
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _)]
        have habs : |(if σ k then (1 : ℝ) else -1)| = 1 := by cases σ k <;> norm_num
        rw [habs, mul_one, ← Real.rpow_mul hm_pos.le, neg_mul, one_div_mul_cancel hr0.ne',
          Real.rpow_neg_one]
      simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hm_pos.ne', Real.one_rpow]
    have hTu_lo : ∀ σ, 1 ≤ ‖T (u σ)‖ := fun σ => by
      have := (hTnorm (u σ)).1; rwa [hu_norm σ] at this
    have hTu_hi : ∀ σ, ‖T (u σ)‖ ≤ D := fun σ => by
      have := (hTnorm (u σ)).2; rwa [hu_norm σ, mul_one] at this
    let w : (Fin m → Bool) → UnitSphere X' := fun σ =>
      ⟨(‖T (u σ)‖)⁻¹ • T (u σ), by
        have hp : 0 < ‖T (u σ)‖ := lt_of_lt_of_le (by norm_num) (hTu_lo σ)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']⟩
    -- Upper bound on `dist (w σ) (w τ)` when `hammingDist σ τ ≤ 1`
    have hw_upper : ∀ σ τ : Fin m → Bool,
        dist (w σ) (w τ) ≤ 4 * D * (hammingDist σ τ / (m : ℝ)) ^ (1 / r) := by
      intro σ τ
      rw [Subtype.dist_eq, dist_eq_norm]
      have hne1 : T (u σ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hTu_lo σ))
      have hne2 : T (u τ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hTu_lo τ))
      have hup := norm_unitize_sub_le hne1 hne2
      have hsub : ‖T (u σ) - T (u τ)‖ ≤ 2 * D * (hammingDist σ τ / (m : ℝ)) ^ (1 / r) := by
        rw [← map_sub]
        have h1 := (hTnorm (u σ - u τ)).2
        have hsum : ∑ k : Fin m, |(u σ - u τ) k| ^ r = 2 ^ r * (hammingDist σ τ / (m : ℝ)) := by
          unfold hammingDist coordDiff u
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change |(m : ℝ) ^ (-(1 / r)) * (if σ k then 1 else -1) -
            (m : ℝ) ^ (-(1 / r)) * (if τ k then 1 else -1)| ^ r = _
          rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _),
            Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (abs_nonneg _),
            ← Real.rpow_mul hm_pos.le, neg_mul, one_div_mul_cancel hr0.ne', Real.rpow_neg_one]
          cases σ k <;> cases τ k
          · simp [Real.zero_rpow hr0.ne']
          · simp only [Bool.false_eq_true, ite_false, ite_true, ne_eq, not_false_eq_true]
            norm_num; ring
          · simp only [Bool.true_eq_false, ite_true, ne_eq, not_false_eq_true]
            norm_num; ring
          · simp [Real.zero_rpow hr0.ne']
        rw [hsum, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
          (div_nonneg (hammingDist_nonneg σ τ) hm_pos.le),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hr0.ne',
          Real.rpow_one] at h1
        linarith
      have hhd_nn : 0 ≤ hammingDist σ τ := hammingDist_nonneg σ τ
      calc ‖(w σ : X') - (w τ : X')‖
          ≤ 2 * ‖T (u σ) - T (u τ)‖ / ‖T (u σ)‖ := hup
        _ ≤ 2 * (2 * D * (hammingDist σ τ / (m : ℝ)) ^ (1 / r)) / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsub (by norm_num))
              (by norm_num) (hTu_lo σ)
        _ = 4 * D * (hammingDist σ τ / (m : ℝ)) ^ (1 / r) := by ring
    -- Lower bound on `dist (w σ) (w τ)` when `hammingDist σ τ ≥ m / 8`
    have hw_lower : ∀ σ τ : Fin m → Bool, (m : ℝ) / 8 ≤ hammingDist σ τ →
        (1 / (8 * D) : ℝ) ≤ dist (w σ) (w τ) := by
      intro σ τ hhd
      have hsym : ∀ (σ' τ' : Fin m → Bool), ‖T (u σ')‖ ≤ ‖T (u τ')‖ →
          (m : ℝ) / 8 ≤ hammingDist σ' τ' → (1 / (8 * D) : ℝ) ≤ dist (w σ') (w τ') := by
        intro σ' τ' hle hhd'
        rw [Subtype.dist_eq, dist_eq_norm]
        set s := ‖T (u σ')‖
        set t := ‖T (u τ')‖
        have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (hTu_lo σ')
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (hTu_lo τ')
        let lam := s / t
        have hlam0 : 0 < lam := div_pos hs0 ht0
        have hvec : (w σ' : X') - (w τ' : X') = s⁻¹ • T (u σ' - lam • u τ') := by
          simp only [w, map_sub, map_smul, smul_sub, smul_smul, lam]
          have hst : s⁻¹ * (s / t) = t⁻¹ := by field_simp [hs0.ne', ht0.ne']
          rw [hst]
        rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
        have hTlo := (hTnorm (u σ' - lam • u τ')).1
        have hcoord : hammingDist σ' τ' / (m : ℝ) ≤
            ∑ k : Fin m, |(u σ' - lam • u τ') k| ^ r := by
          unfold hammingDist coordDiff
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun k _ => ?_
          change (if σ' k ≠ τ' k then (1 : ℝ) else 0) / (m : ℝ) ≤
            |u σ' k - lam * u τ' k| ^ r
          by_cases hk : σ' k = τ' k
          · simp [hk]; exact Real.rpow_nonneg (abs_nonneg _) _
          · rw [if_pos hk]
            have hge : (m : ℝ) ^ (-(1 / r)) ≤ |u σ' k - lam * u τ' k| := by
              unfold u
              cases hσk : σ' k <;> cases hτk : τ' k
              · exact absurd (hσk.trans hτk.symm) hk
              · simp only [Bool.false_eq_true, ite_false, ite_true, mul_neg, mul_one]
                have hmp := Real.rpow_pos_of_pos hm_pos (-(1 / r))
                rw [abs_of_neg (by nlinarith :
                  -(m : ℝ) ^ (-(1 / r)) - lam * (m : ℝ) ^ (-(1 / r)) < 0)]
                nlinarith
              · simp only [Bool.false_eq_true, ite_false, ite_true, mul_neg, mul_one,
                  sub_neg_eq_add]
                have hmp := Real.rpow_pos_of_pos hm_pos (-(1 / r))
                rw [abs_of_pos (by nlinarith :
                  0 < (m : ℝ) ^ (-(1 / r)) + lam * (m : ℝ) ^ (-(1 / r)))]
                nlinarith
              · exact absurd (hσk.trans hτk.symm) hk
            have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hge hr0.le
            rw [← Real.rpow_mul hm_pos.le, neg_mul, one_div_mul_cancel hr0.ne',
              Real.rpow_neg_one, ← one_div] at hrp
            exact hrp
        have h18 : (1 / 8 : ℝ) ≤ (hammingDist σ' τ' / (m : ℝ)) ^ (1 / r) := by
          have hge18 : (1 / 8 : ℝ) ≤ hammingDist σ' τ' / (m : ℝ) :=
            (le_div_iff₀ hm_pos).mpr (by linarith)
          have hpow18 : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / r) := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by positivity)
                (div_le_one_of_le₀ hr hr0.le)
          exact hpow18.trans (Real.rpow_le_rpow (by norm_num) hge18 (by positivity))
        have h2 : (1 / 8 : ℝ) ≤ ‖T (u σ' - lam • u τ')‖ :=
          h18.trans ((Real.rpow_le_rpow (div_nonneg (hammingDist_nonneg σ' τ') hm_pos.le)
            hcoord (by positivity)).trans hTlo)
        calc (1 / (8 * D) : ℝ) = D⁻¹ * (1 / 8 : ℝ) := by field_simp [hD_pos.ne']
          _ ≤ s⁻¹ * ‖T (u σ' - lam • u τ')‖ :=
            mul_le_mul (inv_anti₀ hs0 (hTu_hi σ')) h2 (by norm_num) (inv_nonneg.mpr hs0.le)
      rcases le_total ‖T (u σ)‖ ‖T (u τ)‖ with hle | hle
      · exact hsym σ τ hle hhd
      · rw [dist_comm]
        have hhd' : (m : ℝ) / 8 ≤ hammingDist τ σ := by
          have : hammingDist τ σ = hammingDist σ τ := by
            unfold hammingDist coordDiff; exact Finset.sum_congr rfl fun k _ => by simp [ne_comm]
          linarith
        exact hsym τ σ hle hhd'
    -- Markov inequality: `P(d_H ≥ m / 8) ≥ 1 / 8`
    have hprob : (1 / 8 : ℝ) ≤ ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
        (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
          (if (m : ℝ) / 8 ≤ hammingDist σ τ then (1 : ℝ) else 0) := by
      have hexp := cube_expected_hamming_m hm
      have hpt : ∀ σ τ : Fin m → Bool,
          hammingDist σ τ ≤ (m : ℝ) / 8 +
            (m : ℝ) * (if (m : ℝ) / 8 ≤ hammingDist σ τ then (1 : ℝ) else 0) := by
        intro σ τ
        split_ifs with h
        · linarith [hammingDist_le_m σ τ]
        · linarith
      have hsum_le : ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
            (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ * hammingDist σ τ ≤
          (m : ℝ) / 8 + (m : ℝ) * ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
            (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
              (if (m : ℝ) / 8 ≤ hammingDist σ τ then (1 : ℝ) else 0) := by
        have hw1 : ∑ σ : Fin m → Bool, ∑ τ : Fin m → Bool,
            (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ = 1 := by
          have : ∀ σ, (∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ) =
              (cubeChain m hm).π σ := fun σ => by
            rw [← Finset.mul_sum, rmc_pow_row_sum (cubeChain m hm) m σ, mul_one]
          simp_rw [this, (cubeChain m hm).π_sum]
        calc ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ * hammingDist σ τ
            ≤ ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
                ((m : ℝ) / 8 + (m : ℝ) * (if (m : ℝ) / 8 ≤ hammingDist σ τ then 1 else 0)) :=
              Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
                mul_le_mul_of_nonneg_left (hpt σ τ)
                  (mul_nonneg ((cubeChain m hm).π_nonneg σ)
                    (rmc_pow_nonneg (cubeChain m hm) m σ τ))
          _ = (m : ℝ) / 8 + (m : ℝ) * ∑ σ, ∑ τ,
                (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
                  (if (m : ℝ) / 8 ≤ hammingDist σ τ then 1 else 0) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun τ _ => by ring
      nlinarith
    -- Apply Markov type `p` of `X` to `φ ∘ w`.
    have hMT := hK (Fin m → Bool) (cubeChain m hm) (fun σ => (φ (w σ) : X)) m
    have hLHS : (1 / 8 : ℝ) * η ^ p ≤
        ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
          dist (φ (w σ)) (φ (w τ)) ^ p := by
      calc (1 / 8 : ℝ) * η ^ p
          ≤ (∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
              (if (m : ℝ) / 8 ≤ hammingDist σ τ then (1 : ℝ) else 0)) * η ^ p :=
            mul_le_mul_of_nonneg_right hprob (Real.rpow_nonneg hη_pos.le _)
        _ = ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
              ((if (m : ℝ) / 8 ≤ hammingDist σ τ then (1 : ℝ) else 0) * η ^ p) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun τ _ => by ring
        _ ≤ ∑ σ, ∑ τ, (cubeChain m hm).π σ * ((cubeChain m hm).A ^ m) σ τ *
              dist (φ (w σ)) (φ (w τ)) ^ p :=
            Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
              mul_le_mul_of_nonneg_left (by
                split_ifs with h
                · rw [one_mul]
                  exact Real.rpow_le_rpow hη_pos.le (hsep _ _ (hw_lower σ τ h)) hp0.le
                · rw [zero_mul]; exact Real.rpow_nonneg dist_nonneg _)
                (mul_nonneg ((cubeChain m hm).π_nonneg σ)
                  (rmc_pow_nonneg (cubeChain m hm) m σ τ))
    have hRHS : ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
          dist (φ (w σ)) (φ (w τ)) ^ p ≤
        L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) * (1 / 2 : ℝ) := by
      have hpt : ∀ σ τ : Fin m → Bool,
          (cubeChain m hm).A σ τ * dist (φ (w σ)) (φ (w τ)) ^ p ≤
            (cubeChain m hm).A σ τ *
              (L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) *
                hammingDist σ τ ^ (α * p / r)) := by
        intro σ τ
        refine mul_le_mul_of_nonneg_left ?_ ((cubeChain m hm).A_nonneg σ τ)
        have h1 := Real.rpow_le_rpow dist_nonneg (hφ.2 (w σ) (w τ)) hp0.le
        rw [Real.mul_rpow hφ.1 (Real.rpow_nonneg dist_nonneg _),
          ← Real.rpow_mul dist_nonneg] at h1
        have hhd_nn : 0 ≤ hammingDist σ τ := hammingDist_nonneg σ τ
        have h2 := Real.rpow_le_rpow dist_nonneg (hw_upper σ τ) (by positivity : 0 ≤ α * p)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity),
          Real.div_rpow hhd_nn hm_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
          show (1 / r) * (α * p) = α * p / r by ring] at h2
        calc dist (φ (w σ)) (φ (w τ)) ^ p
            ≤ L₁ ^ p * dist (w σ) (w τ) ^ (α * p) := h1
          _ ≤ L₁ ^ p * ((4 * D) ^ (α * p) *
                (hammingDist σ τ ^ (α * p / r) * (m : ℝ) ^ (-(α * p / r)))) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hφ.1 _)
          _ = L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) *
                hammingDist σ τ ^ (α * p / r) := by ring
      calc ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
              dist (φ (w σ)) (φ (w τ)) ^ p
          ≤ ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
              (L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) *
                hammingDist σ τ ^ (α * p / r)) :=
            Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hpt σ τ) ((cubeChain m hm).π_nonneg σ)
        _ = L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) *
              ∑ σ, ∑ τ, (cubeChain m hm).π σ * (cubeChain m hm).A σ τ *
                hammingDist σ τ ^ (α * p / r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ => by ring
        _ = L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) * (1 / 2 : ℝ) := by
            rw [cube_expected_hamming_step1 hm (by positivity)]
    have hm_exp : (m : ℝ) * (m : ℝ) ^ (-(α * p / r)) = (m : ℝ) ^ (1 - α * p / r) := by
      rw [Real.rpow_sub hm_pos, Real.rpow_one, Real.rpow_neg hm_pos.le, div_eq_mul_inv (m : ℝ)]
    calc (1 / 8 : ℝ) * η ^ p
        ≤ K ^ p * (m : ℝ) * (L₁ ^ p * (4 * D) ^ (α * p) * (m : ℝ) ^ (-(α * p / r)) *
            (1 / 2 : ℝ)) :=
          hLHS.trans (hMT.trans (mul_le_mul_of_nonneg_left hRHS (by positivity)))
      _ = K ^ p * L₁ ^ p * (4 * D) ^ (α * p) * (1 / 2 : ℝ) *
            ((m : ℝ) * (m : ℝ) ^ (-(α * p / r))) := by ring
      _ = K ^ p * L₁ ^ p * (4 * D) ^ (α * p) * (1 / 2 : ℝ) *
            (m : ℝ) ^ (1 - α * p / r) := by rw [hm_exp]
  -- Contradiction as `m → ∞` since `1 - α * p / r < 0`.
  have hexp_pos : 0 < α * p / r - 1 := by
    have : 1 < α * p / r := (one_lt_div hr0).mpr hgt
    linarith
  have hlhs_pos : 0 < (1 / 8 : ℝ) * η ^ p := by positivity
  let C : ℝ := K ^ p * L₁ ^ p * (4 * D) ^ (α * p) * (1 / 2 : ℝ)
  have hC_nonneg : 0 ≤ C := by unfold C; have := hφ.1; positivity
  obtain ⟨m, hmC⟩ :=
    exists_nat_gt (max ((C / ((1 / 8 : ℝ) * η ^ p) + 1) ^ (1 / (α * p / r - 1))) 1)
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmC
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hb : (1 / 8 : ℝ) * η ^ p ≤ C * (m : ℝ) ^ (1 - α * p / r) := hbound m hm_pos
  have hneg : (m : ℝ) ^ (1 - α * p / r) = ((m : ℝ) ^ (α * p / r - 1))⁻¹ := by
    rw [show 1 - α * p / r = -(α * p / r - 1) by ring, Real.rpow_neg (by linarith)]
  rw [hneg] at hb
  have hpow_gt : C / ((1 / 8 : ℝ) * η ^ p) + 1 < (m : ℝ) ^ (α * p / r - 1) := by
    have hlt := lt_of_le_of_lt (le_max_left _ _) hmC
    have h1 := Real.rpow_lt_rpow (by positivity) hlt hexp_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hmp : 0 < (m : ℝ) ^ (α * p / r - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hcontra : C * ((m : ℝ) ^ (α * p / r - 1))⁻¹ < (1 / 8 : ℝ) * η ^ p := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hmp]
    have h1 : C / ((1 / 8 : ℝ) * η ^ p) < (m : ℝ) ^ (α * p / r - 1) := by linarith
    rw [div_lt_iff₀ hlhs_pos] at h1
    linarith
  linarith

end HammingCube

/-! ### Section 6: Mazur map on `ℓ_r → ℓ_p` and sharp counterexamples (Conjuncts 5–6) -/

section MazurMap

def signedPow (s t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ s else -((-t) ^ s)

lemma signedPow_abs {s : ℝ} (_hs : 0 < s) (t : ℝ) : |signedPow s t| = |t| ^ s := by
  unfold signedPow
  split_ifs with h
  · rw [abs_of_nonneg (Real.rpow_nonneg h s), abs_of_nonneg h]
  · have ht : 0 ≤ -t := by linarith
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg ht s), abs_of_neg (not_le.mp h)]

lemma signedPow_comp {s : ℝ} (hs : 0 < s) (t : ℝ) :
    signedPow (1 / s) (signedPow s t) = t := by
  unfold signedPow
  split_ifs with h1 h2 h3
  · rw [← Real.rpow_mul h1, mul_one_div_cancel hs.ne', Real.rpow_one]
  · exfalso; exact h2 (Real.rpow_nonneg h1 s)
  · exfalso
    have hnt : 0 < -t := by linarith
    have hpos : 0 < (-t) ^ s := Real.rpow_pos_of_pos hnt s
    linarith
  · have hnt : 0 ≤ -t := by linarith
    rw [neg_neg, ← Real.rpow_mul hnt, mul_one_div_cancel hs.ne', Real.rpow_one, neg_neg]

lemma signedPow_neg {s : ℝ} (hs : 0 < s) (t : ℝ) : signedPow s (-t) = -signedPow s t := by
  by_cases ht : t = 0
  · subst ht; simp [signedPow, Real.zero_rpow hs.ne']
  · rcases lt_or_gt_of_ne ht with hneg | hpos
    · unfold signedPow
      rw [if_pos (by linarith : 0 ≤ -t), if_neg (not_le.mpr hneg), neg_neg]
    · unfold signedPow
      rw [if_neg (by linarith : ¬ 0 ≤ -t), if_pos hpos.le, neg_neg]

lemma rpow_add_le_add_rpow {s u v : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ s + v ^ s ≤ (u + v) ^ s := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0; simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
  have h1 : (u / (u + v)) ^ s ≤ u / (u + v) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg hu huv_pos.le) (div_le_one_of_le₀ (by linarith) huv_pos.le) (by norm_num) hs
  have h2 : (v / (u + v)) ^ s ≤ v / (u + v) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg hv huv_pos.le) (div_le_one_of_le₀ (by linarith) huv_pos.le) (by norm_num) hs
  rw [Real.div_rpow hu huv_pos.le] at h1
  rw [Real.div_rpow hv huv_pos.le] at h2
  have hadd : u ^ s / (u + v) ^ s + v ^ s / (u + v) ^ s ≤ 1 := by
    have : u / (u + v) + v / (u + v) = 1 := by field_simp [huv_pos.ne']
    linarith
  have hp : 0 < (u + v) ^ s := Real.rpow_pos_of_pos huv_pos s
  have hmul := mul_le_mul_of_nonneg_right hadd hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', one_mul] at hmul
  exact hmul

lemma signedPow_holder_scalar {r p : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (a b : ℝ) :
    |signedPow (r / p) a - signedPow (r / p) b| ^ p ≤ (2 : ℝ) ^ (p - 1) * |a - b| ^ r := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := hr.trans hrp
  have hθ : 0 < r / p := div_pos hr0 hp0
  have hs : 1 ≤ p / r := (one_le_div hr0).mpr hrp
  have hnonneg_case : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      |x ^ (r / p) - y ^ (r / p)| ^ p ≤ |x - y| ^ r := by
    intro x y hy hyx
    have hx : 0 ≤ x := hy.trans hyx
    set u := x ^ (r / p)
    set v := y ^ (r / p)
    have hu : 0 ≤ u := Real.rpow_nonneg hx _
    have hv : 0 ≤ v := Real.rpow_nonneg hy _
    have hvu : v ≤ u := Real.rpow_le_rpow hy hyx hθ.le
    have hdiff : 0 ≤ u - v := sub_nonneg.mpr hvu
    rw [abs_of_nonneg hdiff, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hsub : (u - v) ^ (p / r) ≤ x - y := by
      have h := rpow_add_le_add_rpow hs hdiff hv
      rw [sub_add_cancel] at h
      have hus : u ^ (p / r) = x := by
        simp only [u, ← Real.rpow_mul hx, div_mul_div_cancel₀ hp0.ne', div_self hr0.ne',
          Real.rpow_one]
      have hvs : v ^ (p / r) = y := by
        simp only [v, ← Real.rpow_mul hy, div_mul_div_cancel₀ hp0.ne', div_self hr0.ne',
          Real.rpow_one]
      rw [hus, hvs] at h
      linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hdiff _) hsub hr0.le
    rw [← Real.rpow_mul hdiff, div_mul_cancel₀ _ hr0.ne'] at hpow
    exact hpow
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp only [signedPow, ha, hb, ite_true]
    rcases le_total b a with hba | hab
    · exact (hnonneg_case a b hb hba).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)
    · rw [abs_sub_comm (a ^ (r / p)), abs_sub_comm a]
      exact (hnonneg_case b a ha hab).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)
  · -- `a ≥ 0, b ≤ 0`: set `c = -b ≥ 0`
    set c := -b
    have hc : 0 ≤ c := by linarith
    have hsp_a : signedPow (r / p) a = a ^ (r / p) := by simp [signedPow, ha]
    have hsp_b : signedPow (r / p) b = -(c ^ (r / p)) := by
      by_cases hb0 : b = 0
      · subst hb0; simp [c, signedPow, Real.zero_rpow hθ.ne']
      · simp [signedPow, not_le.mpr (lt_of_le_of_ne hb hb0), c]
    rw [hsp_a, hsp_b, sub_neg_eq_add]
    have htwo := abs_add_rpow_le_two hp1 (a ^ (r / p)) (c ^ (r / p))
    rw [abs_of_nonneg (Real.rpow_nonneg ha _), abs_of_nonneg (Real.rpow_nonneg hc _),
      ← Real.rpow_mul ha, ← Real.rpow_mul hc, div_mul_cancel₀ _ hp0.ne'] at htwo
    have hsum := rpow_add_le_add_rpow hr ha hc
    have hab_eq : a - b = a + c := by simp [c]; ring
    rw [hab_eq, abs_of_nonneg (add_nonneg ha hc)]
    exact htwo.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _))
  · -- `a ≤ 0, b ≥ 0`: swap `a, b`
    set c := -a
    have hc : 0 ≤ c := by linarith
    have hsp_b : signedPow (r / p) b = b ^ (r / p) := by simp [signedPow, hb]
    have hsp_a : signedPow (r / p) a = -(c ^ (r / p)) := by
      by_cases ha0 : a = 0
      · subst ha0; simp [c, signedPow, Real.zero_rpow hθ.ne']
      · simp [signedPow, not_le.mpr (lt_of_le_of_ne ha ha0), c]
    rw [hsp_a, hsp_b, abs_sub_comm, sub_neg_eq_add, abs_sub_comm a]
    have htwo := abs_add_rpow_le_two hp1 (b ^ (r / p)) (c ^ (r / p))
    rw [abs_of_nonneg (Real.rpow_nonneg hb _), abs_of_nonneg (Real.rpow_nonneg hc _),
      ← Real.rpow_mul hb, ← Real.rpow_mul hc, div_mul_cancel₀ _ hp0.ne'] at htwo
    have hsum := rpow_add_le_add_rpow hr hb hc
    have hba_eq : b - a = b + c := by simp [c]; ring
    rw [hba_eq, abs_of_nonneg (add_nonneg hb hc)]
    exact htwo.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _))
  · -- `a ≤ 0, b ≤ 0`: negate both
    have h1 : |signedPow (r / p) a - signedPow (r / p) b| =
        |signedPow (r / p) (-a) - signedPow (r / p) (-b)| := by
      rw [signedPow_neg hθ, signedPow_neg hθ, ← abs_neg]; ring_nf
    have h2 : |a - b| = |-a - -b| := by rw [← abs_neg]; ring_nf
    rw [h1, h2]
    have ha' : 0 ≤ -a := by linarith
    have hb' : 0 ≤ -b := by linarith
    simp only [signedPow, ha', hb', ite_true]
    rcases le_total (-b) (-a) with hba | hab
    · exact (hnonneg_case (-a) (-b) hb' hba).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)
    · rw [abs_sub_comm ((-a) ^ (r / p)), abs_sub_comm (-a)]
      exact (hnonneg_case (-b) (-a) ha' hab).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) h2ge1)

lemma signedPow_lip_scalar {s : ℝ} (hs : 1 ≤ s) (u v : ℝ) :
    |signedPow s u - signedPow s v| ≤ s * (|u| ^ (s - 1) + |v| ^ (s - 1)) * |u - v| := by
  have hs0 : 0 < s := by linarith
  have hnonneg_case : ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      x ^ s - y ^ s ≤ s * (x ^ (s - 1) + y ^ (s - 1)) * (x - y) := by
    intro x y hy hyx
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp
    let g : ℝ → ℝ := fun t => s * x ^ (s - 1) * t - t ^ s
    have hcont : ContinuousOn g (Set.Icc y x) :=
      (continuousOn_const.mul continuousOn_id).sub
        (continuousOn_id.rpow_const fun _ _ => Or.inr hs0.le)
    have hhd : ∀ t ∈ interior (Set.Icc y x),
        HasDerivAt g (s * x ^ (s - 1) - s * t ^ (s - 1)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hy ht.1
      have hd1 : HasDerivAt (fun t : ℝ => s * x ^ (s - 1) * t) (s * x ^ (s - 1)) t := by
        simpa using (hasDerivAt_id t).const_mul (s * x ^ (s - 1))
      have hd2 : HasDerivAt (fun t : ℝ => t ^ s) (s * t ^ (s - 1)) t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).rpow_const (p := s) (Or.inl ht0.ne')
      exact hd1.sub hd2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc y x) hcont
      (fun t ht => (hhd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hhd t ht).deriv]
        rw [interior_Icc] at ht
        have hle := Real.rpow_le_rpow (hy.trans ht.1.le) ht.2.le (by linarith : 0 ≤ s - 1)
        nlinarith)
    have hge : g y ≤ g x := hmono ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    dsimp only [g] at hge
    have h1 : x ^ s - y ^ s ≤ s * x ^ (s - 1) * (x - y) := by linarith
    have hy_nn : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hy _
    have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
    have h2 : 0 ≤ s * y ^ (s - 1) * (x - y) := by positivity
    linarith
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · simp only [signedPow, hu, hv, ite_true, abs_of_nonneg hu, abs_of_nonneg hv]
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hs0.le)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hnonneg_case u v hv hvu
    · rw [abs_sub_comm (u ^ s), abs_sub_comm u,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu huv hs0.le)),
        abs_of_nonneg (sub_nonneg.mpr huv), add_comm (u ^ (s - 1))]
      exact hnonneg_case v u hu huv
  · set w := -v
    have hw : 0 ≤ w := by linarith
    have hsp_u : signedPow s u = u ^ s := by simp [signedPow, hu]
    have hsp_v : signedPow s v = -(w ^ s) := by
      by_cases hv0 : v = 0
      · subst hv0; simp [w, signedPow, Real.zero_rpow hs0.ne']
      · simp [signedPow, not_le.mpr (lt_of_le_of_ne hv hv0), w]
    rw [hsp_u, hsp_v, sub_neg_eq_add, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hu _)
      (Real.rpow_nonneg hw _)), abs_of_nonneg hu, show |v| = w by rw [abs_of_nonpos hv],
      show u - v = u + w by simp [w]; ring, abs_of_nonneg (add_nonneg hu hw)]
    have hu_eq : u ^ s = u * u ^ (s - 1) := by
      by_cases hu0 : u = 0
      · subst hu0; simp [Real.zero_rpow hs0.ne']
      · rw [← Real.rpow_one_add' hu (by linarith : 1 + (s - 1) ≠ 0)]; ring_nf
    have hw_eq : w ^ s = w * w ^ (s - 1) := by
      by_cases hw0 : w = 0
      · rw [hw0, Real.zero_rpow hs0.ne', zero_mul]
      · rw [← Real.rpow_one_add' hw (by linarith : 1 + (s - 1) ≠ 0)]; ring_nf
    have h1 : u ^ s + w ^ s ≤ (u ^ (s - 1) + w ^ (s - 1)) * (u + w) := by
      rw [hu_eq, hw_eq]
      nlinarith [Real.rpow_nonneg hu (s - 1), Real.rpow_nonneg hw (s - 1)]
    have h2 : (u ^ (s - 1) + w ^ (s - 1)) * (u + w) ≤
        s * (u ^ (s - 1) + w ^ (s - 1)) * (u + w) := by
      have : 0 ≤ (u ^ (s - 1) + w ^ (s - 1)) * (u + w) :=
        mul_nonneg (add_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hw _)) (add_nonneg hu hw)
      nlinarith
    exact h1.trans h2
  · set w := -u
    have hw : 0 ≤ w := by linarith
    have hsp_v : signedPow s v = v ^ s := by simp [signedPow, hv]
    have hsp_u : signedPow s u = -(w ^ s) := by
      by_cases hu0 : u = 0
      · subst hu0; simp [w, signedPow, Real.zero_rpow hs0.ne']
      · simp [signedPow, not_le.mpr (lt_of_le_of_ne hu hu0), w]
    rw [hsp_u, hsp_v, abs_sub_comm, sub_neg_eq_add, abs_of_nonneg (add_nonneg
      (Real.rpow_nonneg hv _) (Real.rpow_nonneg hw _)), abs_of_nonneg hv,
      show |u| = w by rw [abs_of_nonpos hu], abs_sub_comm u,
      show v - u = v + w by simp [w]; ring, abs_of_nonneg (add_nonneg hv hw)]
    have hv_eq : v ^ s = v * v ^ (s - 1) := by
      by_cases hv0 : v = 0
      · subst hv0; simp [Real.zero_rpow hs0.ne']
      · rw [← Real.rpow_one_add' hv (by linarith : 1 + (s - 1) ≠ 0)]; ring_nf
    have hw_eq : w ^ s = w * w ^ (s - 1) := by
      by_cases hw0 : w = 0
      · rw [hw0, Real.zero_rpow hs0.ne', zero_mul]
      · rw [← Real.rpow_one_add' hw (by linarith : 1 + (s - 1) ≠ 0)]; ring_nf
    have h1 : v ^ s + w ^ s ≤ (w ^ (s - 1) + v ^ (s - 1)) * (v + w) := by
      rw [hv_eq, hw_eq]
      nlinarith [Real.rpow_nonneg hv (s - 1), Real.rpow_nonneg hw (s - 1)]
    have h2 : (w ^ (s - 1) + v ^ (s - 1)) * (v + w) ≤
        s * (w ^ (s - 1) + v ^ (s - 1)) * (v + w) := by
      have : 0 ≤ (w ^ (s - 1) + v ^ (s - 1)) * (v + w) :=
        mul_nonneg (add_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hv _)) (add_nonneg hv hw)
      nlinarith
    exact h1.trans h2
  · have h1 : |signedPow s u - signedPow s v| = |signedPow s (-u) - signedPow s (-v)| := by
      rw [signedPow_neg hs0, signedPow_neg hs0, ← abs_neg]; ring_nf
    have h2 : |u - v| = |-u - -v| := by rw [← abs_neg]; ring_nf
    have hu' : 0 ≤ -u := by linarith
    have hv' : 0 ≤ -v := by linarith
    rw [h1, h2, show |u| = -u by rw [abs_of_nonpos hu], show |v| = -v by rw [abs_of_nonpos hv]]
    simp only [signedPow, hu', hv', ite_true]
    rcases le_total (-v) (-u) with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv' hvu hs0.le)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hnonneg_case (-u) (-v) hv' hvu
    · rw [abs_sub_comm ((-u) ^ s), abs_sub_comm (-u),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu' huv hs0.le)),
        abs_of_nonneg (sub_nonneg.mpr huv), add_comm ((-u) ^ (s - 1))]
      exact hnonneg_case (-v) (-u) hu' huv

lemma mazur_memLp {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p)
    (x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r)) :
    Memℓp (fun k : ℕ => signedPow (r / p) (x k)) (ENNReal.ofReal p) := by
  have hpp : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0
  rw [memℓp_gen_iff hpp, ENNReal.toReal_ofReal hp0.le]
  have heq : (fun k : ℕ => ‖signedPow (r / p) (x k)‖ ^ p) = fun k => |x k| ^ r := by
    funext k
    rw [Real.norm_eq_abs, signedPow_abs (div_pos hr0 hp0), ← Real.rpow_mul (abs_nonneg _),
      div_mul_cancel₀ _ hp0.ne']
  rw [heq]
  exact lp_summable_rpow hr0 x

lemma mazur_norm_one {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)]
    (x : UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r))) :
    ‖(⟨fun k : ℕ => signedPow (r / p) (x.1 k), mazur_memLp hr0 hp0 x.1⟩ :
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))‖ = 1 := by
  have hpow : ‖(⟨fun k : ℕ => signedPow (r / p) (x.1 k), mazur_memLp hr0 hp0 x.1⟩ :
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))‖ ^ p = 1 := by
    rw [lp_norm_rpow_eq_tsum hp0]
    have heq : (fun k : ℕ => |signedPow (r / p) (x.1 k)| ^ p) = fun k => |x.1 k| ^ r := by
      funext k
      rw [signedPow_abs (div_pos hr0 hp0), ← Real.rpow_mul (abs_nonneg _),
        div_mul_cancel₀ _ hp0.ne']
    change (∑' k : ℕ, |signedPow (r / p) (x.1 k)| ^ p) = 1
    rw [heq, ← lp_norm_rpow_eq_tsum hr0 x.1, x.2, Real.one_rpow]
  have hnn : 0 ≤ ‖(⟨fun k : ℕ => signedPow (r / p) (x.1 k), mazur_memLp hr0 hp0 x.1⟩ :
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))‖ := norm_nonneg _
  have := congrArg (fun t : ℝ => t ^ (1 / p)) hpow
  dsimp only at this
  rw [← Real.rpow_mul hnn, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.one_rpow] at this
  exact this

def mazurMap {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)] :
    UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r)) →
      UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) :=
  fun x => ⟨⟨fun k => signedPow (r / p) (x.1 k), mazur_memLp hr0 hp0 x.1⟩,
    mazur_norm_one hr0 hp0 x⟩

lemma mazurMap_comp {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)]
    (x : UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r))) :
    mazurMap hp0 hr0 (mazurMap hr0 hp0 x) = x := by
  apply Subtype.ext; apply Subtype.ext; funext k
  change signedPow (p / r) (signedPow (r / p) (x.1 k)) = x.1 k
  rw [show p / r = 1 / (r / p) by field_simp [hr0.ne', hp0.ne']]
  exact signedPow_comp (div_pos hr0 hp0) (x.1 k)

def mazurEquiv {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)] :
    UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r)) ≃
      UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) where
  toFun := mazurMap hr0 hp0
  invFun := mazurMap hp0 hr0
  left_inv := mazurMap_comp hr0 hp0
  right_inv := mazurMap_comp hp0 hr0

lemma mazurEquiv_holder {r p : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)] :
    IsHolderOnSphere (mazurEquiv (by linarith : 0 < r) (by linarith : 0 < p))
      (r / p) ((2 : ℝ) ^ (1 - 1 / p)) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨by positivity, fun x y => ?_⟩
  have htsum : dist (mazurEquiv hr0 hp0 x) (mazurEquiv hr0 hp0 y) ^ p ≤
      (2 : ℝ) ^ (p - 1) * dist x y ^ r := by
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm,
      lp_norm_rpow_eq_tsum hp0, lp_norm_rpow_eq_tsum hr0, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => signedPow_holder_scalar hr hrp (x.1 k) (y.1 k)) ?_ ?_
    · exact lp_summable_rpow hp0 ((mazurEquiv hr0 hp0 x).1 - (mazurEquiv hr0 hp0 y).1)
    · exact (lp_summable_rpow hr0 (x.1 - y.1)).mul_left _
  have hrp_le := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) htsum
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg dist_nonneg _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul dist_nonneg,
    show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp0.ne'],
    mul_one_div] at hrp_le
  exact hrp_le

lemma mazurEquiv_symm_lipschitz {r p : ℝ} (hr : 1 ≤ r) (hrp : r < p)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)] :
    IsHolderOnSphere (mazurEquiv (by linarith : 0 < r) (by linarith : 0 < p)).symm
      1 (2 * p / r) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hs : 1 ≤ p / r := (one_le_div hr0).mpr hrp.le
  have hpr_pos : 0 < p - r := by linarith
  refine ⟨by positivity, fun u v => ?_⟩
  rw [Real.rpow_one]
  -- Bound every finite partial sum of `|signedPow (p/r) (u k) - signedPow (p/r) (v k)| ^ r`.
  have hfin : ∀ F : Finset ℕ,
      ∑ k ∈ F, |signedPow (p / r) (u.1 k) - signedPow (p / r) (v.1 k)| ^ r ≤
        (2 * p / r) ^ r * dist u v ^ r := by
    intro F
    have hpt : ∀ k : ℕ, |signedPow (p / r) (u.1 k) - signedPow (p / r) (v.1 k)| ^ r ≤
        (p / r) ^ r * (2 : ℝ) ^ (r - 1) *
          (|u.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r + |v.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r) := by
      intro k
      have h1 := signedPow_lip_scalar hs (u.1 k) (v.1 k)
      have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le
      rw [Real.mul_rpow (mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _))) (abs_nonneg _),
        Real.mul_rpow (by positivity) (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _))] at h2
      have h3 := abs_add_rpow_le_two hr (|u.1 k| ^ (p / r - 1)) (|v.1 k| ^ (p / r - 1))
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        show (p / r - 1) * r = p - r by field_simp [hr0.ne']] at h3
      calc |signedPow (p / r) (u.1 k) - signedPow (p / r) (v.1 k)| ^ r
          ≤ (p / r) ^ r * ((2 : ℝ) ^ (r - 1) * (|u.1 k| ^ (p - r) + |v.1 k| ^ (p - r))) *
              |u.1 k - v.1 k| ^ r :=
            h2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) _))
              (Real.rpow_nonneg (abs_nonneg _) _))
        _ = (p / r) ^ r * (2 : ℝ) ^ (r - 1) *
              (|u.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r +
                |v.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r) := by ring
    have hholder : ∀ w : UnitSphere (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)),
        ∑ k ∈ F, |w.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r ≤ dist u v ^ r := by
      intro w
      have hconj : Real.HolderConjugate (p / (p - r)) (p / r) :=
        Real.holderConjugate_iff.mpr ⟨(one_lt_div hpr_pos).mpr (by linarith),
          by field_simp [hp0.ne', hpr_pos.ne', hr0.ne']; ring⟩
      have hH := Real.inner_le_Lp_mul_Lq F (fun k => |w.1 k| ^ (p - r))
        (fun k => |u.1 k - v.1 k| ^ r) hconj
      have hsimp1 : ∀ k, |(|w.1 k| ^ (p - r))| ^ (p / (p - r)) = |w.1 k| ^ p := fun k => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hpr_pos.ne']
      have hsimp2 : ∀ k, |(|u.1 k - v.1 k| ^ r)| ^ (p / r) = |u.1 k - v.1 k| ^ p := fun k => by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr0.ne']
      have hs1 : (∑ k ∈ F, |(|w.1 k| ^ (p - r))| ^ (p / (p - r))) = ∑ k ∈ F, |w.1 k| ^ p :=
        Finset.sum_congr rfl fun k _ => hsimp1 k
      have hs2 : (∑ k ∈ F, |(|u.1 k - v.1 k| ^ r)| ^ (p / r)) = ∑ k ∈ F, |u.1 k - v.1 k| ^ p :=
        Finset.sum_congr rfl fun k _ => hsimp2 k
      rw [hs1, hs2] at hH
      have hle_w : (∑ k ∈ F, |w.1 k| ^ p) ≤ 1 := by
        have := (lp_summable_rpow hp0 w.1).sum_le_tsum F
          (fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
        rw [← lp_norm_rpow_eq_tsum hp0 w.1, w.2, Real.one_rpow] at this
        exact this
      have hle_uv : (∑ k ∈ F, |u.1 k - v.1 k| ^ p) ≤ dist u v ^ p := by
        have := (lp_summable_rpow hp0 (u.1 - v.1)).sum_le_tsum F
          (fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
        rw [← lp_norm_rpow_eq_tsum hp0 (u.1 - v.1), ← dist_eq_norm, ← Subtype.dist_eq] at this
        simpa [lp.coeFn_sub, Pi.sub_apply] using this
      have h1 : (∑ k ∈ F, |w.1 k| ^ p) ^ (1 / (p / (p - r))) ≤ 1 := by
        have := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
          hle_w (by positivity : 0 ≤ 1 / (p / (p - r)))
        rwa [Real.one_rpow] at this
      have h2 : (∑ k ∈ F, |u.1 k - v.1 k| ^ p) ^ (1 / (p / r)) ≤ dist u v ^ r := by
        have := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
          hle_uv (by positivity : 0 ≤ 1 / (p / r))
        rw [← Real.rpow_mul dist_nonneg,
          show p * (1 / (p / r)) = r by field_simp [hp0.ne', hr0.ne']] at this
        exact this
      calc ∑ k ∈ F, |w.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r
          ≤ (∑ k ∈ F, |w.1 k| ^ p) ^ (1 / (p / (p - r))) *
              (∑ k ∈ F, |u.1 k - v.1 k| ^ p) ^ (1 / (p / r)) := hH
        _ ≤ 1 * dist u v ^ r :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
              Real.rpow_nonneg (abs_nonneg _) _) _) (by norm_num)
        _ = dist u v ^ r := one_mul _
    calc ∑ k ∈ F, |signedPow (p / r) (u.1 k) - signedPow (p / r) (v.1 k)| ^ r
        ≤ ∑ k ∈ F, (p / r) ^ r * (2 : ℝ) ^ (r - 1) *
            (|u.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r +
              |v.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r) := Finset.sum_le_sum fun k _ => hpt k
      _ = (p / r) ^ r * (2 : ℝ) ^ (r - 1) *
            ((∑ k ∈ F, |u.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r) +
              (∑ k ∈ F, |v.1 k| ^ (p - r) * |u.1 k - v.1 k| ^ r)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (p / r) ^ r * (2 : ℝ) ^ (r - 1) * (dist u v ^ r + dist u v ^ r) :=
          mul_le_mul_of_nonneg_left (add_le_add (hholder u) (hholder v)) (by positivity)
      _ = (2 * p / r) ^ r * dist u v ^ r := by
          have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
            calc (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (r - 1 + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
              _ = (2 : ℝ) ^ r := by ring_nf
          rw [show 2 * p / r = 2 * (p / r) by ring, Real.mul_rpow (by norm_num) (by positivity),
            ← h2r]
          ring
  have htsum : dist ((mazurEquiv hr0 hp0).symm u) ((mazurEquiv hr0 hp0).symm v) ^ r ≤
      (2 * p / r) ^ r * dist u v ^ r := by
    rw [Subtype.dist_eq, dist_eq_norm, lp_norm_rpow_eq_tsum hr0]
    exact Real.tsum_le_of_sum_range_le
      (fun k => Real.rpow_nonneg (abs_nonneg _) _)
      (fun N => hfin (Finset.range N))
  have hrp_le := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) htsum
    (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg dist_nonneg _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul dist_nonneg,
    mul_one_div_cancel hr0.ne', Real.rpow_one, Real.rpow_one] at hrp_le
  exact hrp_le

lemma uniformContinuous_of_holder {X' X : Type*} [NormedAddCommGroup X'] [NormedAddCommGroup X]
    {φ : UnitSphere X' → UnitSphere X} {α L : ℝ} (hα : 0 < α) (hφ : IsHolderOnSphere φ α L) :
    UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let L' := L + 1
  have hL' : 0 < L' := by linarith [hφ.1]
  refine ⟨(ε / L') ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hL') _, fun {u v} huv => ?_⟩
  have h1 := hφ.2 u v
  have h2 : dist u v ^ α < ε / L' := by
    have := Real.rpow_lt_rpow dist_nonneg huv hα
    rwa [← Real.rpow_mul (div_nonneg hε.le hL'.le), one_div_mul_cancel hα.ne',
      Real.rpow_one] at this
  calc dist (φ u) (φ v) ≤ L * dist u v ^ α := h1
    _ ≤ L' * dist u v ^ α :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
    _ < L' * (ε / L') := mul_lt_mul_of_pos_left h2 hL'
    _ = ε := mul_div_cancel₀ ε hL'.ne'

lemma lp_containsUniformEllP {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] :
    ContainsUniformEllP (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r)) r := by
  have hr0 : 0 < r := by linarith
  refine ⟨1, le_rfl, fun m _hm => ?_⟩
  let embedFun : (Fin m → ℝ) → (ℕ → ℝ) := fun v k => if h : k < m then v ⟨k, h⟩ else 0
  have hmem : ∀ v : Fin m → ℝ, Memℓp (embedFun v) (ENNReal.ofReal r) := by
    intro v
    have hrp : 0 < (ENNReal.ofReal r).toReal := by rw [ENNReal.toReal_ofReal hr0.le]; exact hr0
    rw [memℓp_gen_iff hrp]
    refine summable_of_ne_finset_zero (s := Finset.range m) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    simp [embedFun, not_lt.mpr hk, Real.zero_rpow hrp.ne']
  let T : (Fin m → ℝ) →ₗ[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal r) :=
    { toFun := fun v => ⟨embedFun v, hmem v⟩
      map_add' := fun v w => by
        apply Subtype.ext; funext k; simp only [embedFun, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        apply Subtype.ext; funext k
        simp only [embedFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  refine ⟨T, fun v => ?_⟩
  have hnorm : ‖T v‖ = (∑ i : Fin m, |v i| ^ r) ^ (1 / r) := by
    have hpow : ‖T v‖ ^ r = ∑ i : Fin m, |v i| ^ r := by
      rw [lp_norm_rpow_eq_tsum hr0]
      change (∑' k : ℕ, |embedFun v k| ^ r) = ∑ i : Fin m, |v i| ^ r
      rw [tsum_eq_sum (s := Finset.range m) fun k hk => by
        simp only [Finset.mem_range, not_lt] at hk
        simp [embedFun, not_lt.mpr hk, Real.zero_rpow hr0.ne']]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [embedFun, i.isLt]
    have := congrArg (fun t : ℝ => t ^ (1 / r)) hpow
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one] at this
    exact this
  rw [hnorm, one_mul]
  exact ⟨le_rfl, le_rfl⟩

theorem conjunct5 (p α : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) (hα0 : 0 < α) (hαp : α ≤ 1 / p) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
      (φ : UnitSphere X' ≃ UnitSphere X),
      IsUniformHomeo φ ∧
      HasSomeMarkovType X p ∧
      (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
      (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
      ∀ q : ℝ, 1 < q → ¬ HasSomeMarkovType X' q := by
  have hp0 : 0 < p := by linarith
  let X := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)
  let X' := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal 1)
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by rw [ENNReal.ofReal_one]⟩
  let φ := mazurEquiv (r := 1) (p := p) (by norm_num) hp0
  have hφ_1p := mazurEquiv_holder (r := 1) (p := p) le_rfl hp1.le
  have hφ_lip := mazurEquiv_symm_lipschitz (r := 1) (p := p) le_rfl hp1
  have hφ_α : IsHolderOnSphere φ α ((2 : ℝ) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 / p - α)) := by
    refine ⟨by positivity, fun u v => ?_⟩
    have h1 := hφ_1p.2 u v
    have hle2 : dist u v ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖(u : X') - (v : X')‖ ≤ ‖(u : X')‖ + ‖(v : X')‖ := norm_sub_le _ _
        _ = 2 := by rw [u.2, v.2]; norm_num
    have hpow : dist u v ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - α) * dist u v ^ α := by
      by_cases hd0 : dist u v = 0
      · rw [hd0, Real.zero_rpow (by positivity), Real.zero_rpow hα0.ne', mul_zero]
      have hd_pos : 0 < dist u v := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hsplit : dist u v ^ (1 / p) = dist u v ^ (1 / p - α) * dist u v ^ α := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow dist_nonneg hle2 (by linarith)) (Real.rpow_nonneg dist_nonneg _)
    calc dist (φ u) (φ v) ≤ (2 : ℝ) ^ (1 - 1 / p) * dist u v ^ (1 / p) := h1
      _ ≤ (2 : ℝ) ^ (1 - 1 / p) * ((2 : ℝ) ^ (1 / p - α) * dist u v ^ α) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (1 - 1 / p) * (2 : ℝ) ^ (1 / p - α) * dist u v ^ α := by ring
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    X', inferInstance, inferInstance, inferInstance, φ,
    ⟨uniformContinuous_of_holder hα0 hφ_α, uniformContinuous_of_holder (by norm_num) hφ_lip⟩,
    ⟨6, hasMarkovType_lp hp1.le hp2⟩, ⟨_, hφ_α⟩, ⟨_, hφ_lip⟩,
    fun q hq =>
      not_hasSomeMarkovType_of_containsUniformEllP le_rfl hq (lp_containsUniformEllP le_rfl)⟩

theorem conjunct6 (p α : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) (hα1 : 1 / p < α) (hα2 : α < 1) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
      (φ : UnitSphere X' ≃ UnitSphere X),
      IsUniformHomeo φ ∧
      HasSomeMarkovType X p ∧
      (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
      (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
      HasSomeMarkovType X' (α * p) ∧
      ∀ q : ℝ, α * p < q → ¬ HasSomeMarkovType X' q := by
  have hp0 : 0 < p := by linarith
  have hr1 : 1 < α * p := by
    have := (div_lt_iff₀ hp0).mp hα1; linarith
  have hrp : α * p < p := by nlinarith
  have hr0 : 0 < α * p := by linarith
  let X := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)
  let X' := lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (α * p))
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (α * p)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le⟩
  let φ := mazurEquiv (r := α * p) (p := p) hr0 hp0
  have hφ_α : IsHolderOnSphere φ α ((2 : ℝ) ^ (1 - 1 / p)) := by
    have h := mazurEquiv_holder (r := α * p) (p := p) hr1.le hrp.le
    rwa [mul_div_cancel_right₀ α hp0.ne'] at h
  have hφ_lip := mazurEquiv_symm_lipschitz (r := α * p) (p := p) hr1.le hrp
  have hα0 : 0 < α := by nlinarith
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    X', inferInstance, inferInstance, inferInstance, φ,
    ⟨uniformContinuous_of_holder hα0 hφ_α, uniformContinuous_of_holder (by norm_num) hφ_lip⟩,
    ⟨6, hasMarkovType_lp hp1.le hp2⟩, ⟨_, hφ_α⟩, ⟨_, hφ_lip⟩,
    ⟨6, hasMarkovType_lp hr1.le (hrp.le.trans hp2)⟩,
    fun q hq => not_hasSomeMarkovType_of_containsUniformEllP hr1.le hq
      (lp_containsUniformEllP hr1.le)⟩

end MazurMap

theorem complete_resolution_proved :
    ((∀ (X : Type) [PseudoMetricSpace X], HasMarkovType X 1 1) ∧
      (∀ (X' : Type) [NormedAddCommGroup X'] [NormedSpace ℝ X'] (q : ℝ),
        1 ≤ q → q ≤ 2 →
        (HasSomeMarkovType X' q ↔ HasSomeMarkovType (UnitSphere X') q))) ∧
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p q c C : ℝ)
        (ψ : UnitSphere X' → X),
        1 ≤ q → q ≤ p → p ≤ 2 →
        HasSomeMarkovType X p →
        IsSnowflakeEmbedding ψ (q / p) c C →
        HasSomeMarkovType X' q) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 →
        HasSomeMarkovType X p →
        IsHolderOnSphere φ 1 L₁ →
        IsHolderOnSphere φ.symm 1 L₂ →
        HasSomeMarkovType X' p)) ∧
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (θ c : ℝ)
        (φ : UnitSphere X' → UnitSphere X),
        (∃ a b : X, LinearIndependent ℝ ![a, b]) →
        0 < θ → θ < 1 → 0 < c → Function.Surjective φ →
        ¬ ∀ u v : UnitSphere X', c * (dist u v) ^ θ ≤ dist (φ u) (φ v)) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (α γ L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        (∃ a b : X, LinearIndependent ℝ ![a, b]) →
        (∃ a' b' : X', LinearIndependent ℝ ![a', b']) →
        0 < α → 0 < γ →
        IsHolderOnSphere φ α L₁ →
        IsHolderOnSphere φ.symm γ L₂ →
        α ≤ 1 ∧ γ ≤ 1)) ∧
    ((∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p K α γ L₁ L₂ : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 → 0 < α → 0 < γ →
        HasMarkovType X p K →
        IsHolderOnSphere φ α L₁ →
        IsHolderOnSphere φ.symm γ L₂ →
        ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (M : ReversibleMarkovChain Y)
          (f : Y → UnitSphere X') (n : ℕ),
          ∑ i : Y, ∑ j : Y, M.π i * (M.A ^ n) i j * (dist (f i) (f j)) ^ (p / γ) ≤
            L₂ ^ (p / γ) * L₁ ^ p * K ^ p * (n : ℝ) *
              ∑ i : Y, ∑ j : Y, M.π i * M.A i j * (dist (f i) (f j)) ^ (α * p)) ∧
      (∀ (X X' : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup X'] [NormedSpace ℝ X'] (p α L₁ r : ℝ)
        (φ : UnitSphere X' ≃ UnitSphere X),
        1 ≤ p → p ≤ 2 → 0 < α → 1 ≤ r →
        HasSomeMarkovType X p →
        IsUniformHomeo φ →
        IsHolderOnSphere φ α L₁ →
        ContainsUniformEllP X' r →
        α * p ≤ r)) ∧
    (∀ (p α : ℝ), 1 < p → p ≤ 2 → 0 < α → α ≤ 1 / p →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
        (φ : UnitSphere X' ≃ UnitSphere X),
        IsUniformHomeo φ ∧
        HasSomeMarkovType X p ∧
        (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
        (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
        ∀ q : ℝ, 1 < q → ¬ HasSomeMarkovType X' q) ∧
    (∀ (p α : ℝ), 1 < p → p ≤ 2 → 1 / p < α → α < 1 →
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (X' : Type) (_ : NormedAddCommGroup X') (_ : NormedSpace ℝ X') (_ : CompleteSpace X')
        (φ : UnitSphere X' ≃ UnitSphere X),
        IsUniformHomeo φ ∧
        HasSomeMarkovType X p ∧
        (∃ L₁ : ℝ, IsHolderOnSphere φ α L₁) ∧
        (∃ L₂ : ℝ, IsHolderOnSphere φ.symm 1 L₂) ∧
        HasSomeMarkovType X' (α * p) ∧
        ∀ q : ℝ, α * p < q → ¬ HasSomeMarkovType X' q) :=
  ⟨⟨conjunct1_base, conjunct1_sphere⟩,
   ⟨conjunct2_snowflake, conjunct2_biLipschitz⟩,
   ⟨conjunct3_no_snowflake, conjunct3_biHolder_le_one⟩,
   ⟨conjunct4a, conjunct4b⟩,
   conjunct5,
   conjunct6⟩

end

end OMA.Proof188119

theorem OMA.solution : type_of% @OMA.S_mo_188119.main :=
  OMA.Proof188119.complete_resolution_proved
