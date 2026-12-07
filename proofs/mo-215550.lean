import OMAStatements.S_mo_215550
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Positivity

-- Credit: @zggf-zggf

namespace HyperbolicGraph

/-- A real matrix is the Gram matrix of vectors in dimension `m` exactly when it is
positive semidefinite and has rank at most `m`. -/
theorem posSemidef_rank_iff_exists_gram {n m : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    K.PosSemidef ∧ K.rank ≤ m ↔
      ∃ x : Fin n → Fin m → ℝ, ∀ i j, K i j = ∑ r, x i r * x j r := by
  classical
  constructor
  · rintro ⟨hK, hr⟩
    let d := hK.1.eigenvalues
    let U : Matrix (Fin n) (Fin n) ℝ := hK.1.eigenvectorUnitary
    let E := {k : Fin n // d k ≠ 0}
    have hcard : Fintype.card E ≤ Fintype.card (Fin m) := by
      simpa only [E, d, ← hK.1.rank_eq_card_non_zero_eigs, Fintype.card_fin] using hr
    obtain ⟨e⟩ : Nonempty (E ↪ Fin m) := Function.Embedding.nonempty_of_card_le hcard
    let a (i : Fin n) (k : E) : ℝ := U i k.val * Real.sqrt (d k.val)
    let x (i : Fin n) : Fin m → ℝ := Function.extend e (a i) (fun _ => 0)
    refine ⟨x, fun i j => ?_⟩
    have hspec := hK.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change K = U * Matrix.diagonal d * U.conjTranspose at hspec
    calc
      K i j = ∑ k, U i k * d k * U j k := by
        calc
          K i j = (U * Matrix.diagonal d * U.conjTranspose) i j :=
            congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hspec
          _ = _ := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      _ = ∑ k : E, U i k.val * d k.val * U j k.val := by
        symm
        apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
        · intro k hk
          have hz : d k = 0 := by
            by_contra hn
            exact hk ⟨⟨k, hn⟩, rfl⟩
          simp [hz]
        · intro k
          rfl
      _ = ∑ k : E, a i k * a j k := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [a]
        calc
          _ = U i k.val * (Real.sqrt (d k.val) * Real.sqrt (d k.val)) * U j k.val := by
            rw [Real.mul_self_sqrt (hK.eigenvalues_nonneg k.val)]
          _ = _ := by ac_rfl
      _ = ∑ r, x i r * x j r := by
        apply Fintype.sum_of_injective e e.injective
        · intro r hr
          simp only [x, Function.extend_apply' _ _ _ hr, zero_mul]
        · intro k
          simp only [x, e.injective.extend_apply]
  · rintro ⟨x, hx⟩
    let X : Matrix (Fin n) (Fin m) ℝ := Matrix.of x
    have hK : K = X * X.conjTranspose := by
      ext i j
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, X, Matrix.of_apply]
        using hx i j
    rw [hK]
    exact ⟨Matrix.posSemidef_self_mul_conjTranspose X,
      (Matrix.rank_mul_le_left X X.conjTranspose).trans X.rank_le_width⟩

end HyperbolicGraph

/-! Analytic bounds for distance coordinates in the hyperboloid model. -/

namespace HyperbolicGraph

open scoped BigOperators

/-- Euclidean Cauchy–Schwarz on the augmented vectors `(1,x)` and `(1,y)`
places their hyperboloid inner product in the domain of inverse hyperbolic cosine. -/
theorem one_le_hyperboloid_inner {m : ℕ} (x y : Fin m → ℝ) :
    1 ≤ Real.sqrt (1 + ∑ i, x i ^ 2) * Real.sqrt (1 + ∑ i, y i ^ 2) -
      ∑ i, x i * y i := by
  have hsq :
      (1 + ∑ i, x i * y i) ^ 2 ≤ (1 + ∑ i, x i ^ 2) * (1 + ∑ i, y i ^ 2) := by
    simpa [Fin.sum_univ_succ] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Fin.cons (1 : ℝ) x) (Fin.cons (1 : ℝ) y))
  have hx : 0 ≤ 1 + ∑ i, x i ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  have h := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hx] at h
  exact le_sub_iff_add_le.mpr h

/-- On the nonnegative axis, distance bounds are equivalent to bounds on cosh. -/
theorem arcosh_bounds_iff {h l u : ℝ} (hh : 1 ≤ h) (hl : 0 ≤ l) (hlu : l ≤ u) :
    (l ≤ Real.arcosh h ∧ Real.arcosh h ≤ u) ↔ (Real.cosh l ≤ h ∧ h ≤ Real.cosh u) := by
  calc
    _ ↔ (Real.cosh l ≤ Real.cosh (Real.arcosh h) ∧
        Real.cosh (Real.arcosh h) ≤ Real.cosh u) := by
      simp only [Real.cosh_le_cosh, abs_of_nonneg hl, abs_of_nonneg (hl.trans hlu),
        abs_of_nonneg (Real.arcosh_nonneg hh)]
    _ ↔ _ := by rw [Real.cosh_arcosh hh]

/-- A distance scale times a natural graph distance gives a Laurent monomial pair. -/
theorem cosh_mul_nat (z : ℝ) (k : ℕ) :
    Real.cosh (z * k) = (Real.exp z ^ k + (Real.exp z ^ k)⁻¹) / 2 := by
  rw [mul_comm z (k : ℝ), Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul]

end HyperbolicGraph

namespace HyperbolicGraph
open OMA.S_mo_215550
open scoped BigOperators

private theorem cosh_scaled (s : ℝ) (k d : ℕ) :
    Real.cosh (s * (k : ℝ) * (d : ℝ)) = powerMean (Real.exp s) (k*d) := by
  simpa only [powerMean, Nat.cast_mul, ← mul_assoc] using cosh_mul_nat s (k*d)

private theorem compare {s : ℝ} (hs : 0 < s) {p q : ℕ} (hqp : q ≤ p)
    (d : ℕ) {m : ℕ} (x y : Fin m → ℝ) :
    (s * (q : ℝ) * (d : ℝ) ≤ hypDist x y ∧
        hypDist x y ≤ s * (p : ℝ) * (d : ℝ)) ↔
    (powerMean (Real.exp s) (q*d) ≤ height x * height y - ∑ i, x i * y i ∧
        height x * height y - ∑ i, x i * y i ≤ powerMean (Real.exp s) (p*d)) := by
  have lu : s * (q : ℝ) * (d : ℝ) ≤ s * (p : ℝ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hqp) hs.le)
      (Nat.cast_nonneg d)
  simpa only [hypDist, cosh_scaled, height] using
    (arcosh_bounds_iff (one_le_hyperboloid_inner x y)
      (show 0 ≤ s * (q : ℝ) * (d : ℝ) by positivity) lu)

theorem graph_criterion {n m p q : ℕ} (G : SimpleGraph (Fin n)) (hqp : q ≤ p) :
    EmbedAt G m p q ↔ Certificate G m p q := by
  classical
  constructor
  · rintro ⟨s,hs,f,hf⟩
    let K : Matrix (Fin n) (Fin n) ℝ := fun u v => ∑ i, f u i * f v i
    have gram := (posSemidef_rank_iff_exists_gram (m := m) K).2 ⟨f, fun _ _ => rfl⟩
    refine ⟨Real.exp s, (Real.one_lt_exp_iff).2 hs, fun u => height (f u), K,
      gram.1, gram.2, ?_, ?_⟩
    · intro u
      have pos : 0 < 1 + ∑ i, (f u i)^2 :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine ⟨Real.sqrt_pos.2 pos, ?_⟩
      simpa only [height, K, ← sq] using Real.sq_sqrt pos.le
    · exact fun u v => (compare hs hqp (G.dist u v) (f u) (f v)).1 (hf u v)
  · rintro ⟨t,ht,h,K,hK,hr,hheight,hinterval⟩
    obtain ⟨f,hf⟩ := (posSemidef_rank_iff_exists_gram (m := m) K).1 ⟨hK,hr⟩
    have hpos := Real.log_pos ht
    have exp_log := Real.exp_log (lt_trans zero_lt_one ht)
    have hH (u) : h u = height (f u) := by
      have hh := (hheight u).2
      rw [hf u u] at hh
      simp only [← sq] at hh
      unfold height
      rw [← hh, Real.sqrt_sq (hheight u).1.le]
    refine ⟨Real.log t, hpos, f, fun u v => ?_⟩
    apply (compare hpos hqp (G.dist u v) (f u) (f v)).2
    simpa only [exp_log, ← hH, ← hf] using hinterval u v
end HyperbolicGraph

theorem OMA.solution : type_of% @OMA.S_mo_215550.main := by
  intro n m p q G _ _ _ h
  exact HyperbolicGraph.graph_criterion G h
