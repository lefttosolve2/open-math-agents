import OMAStatements.S_mo_336997

/-!
# Proof of mo-336997

We prove `OMA.S_mo_336997.main` with absolute constant `C = 12` directly from the matrix
`D₂ = dirichletSecondDeriv n` without using explicit trigonometric eigenfunctions:

1. On `E n := EuclideanSpace ℂ (Fin n)`, `A n` is symmetric (`IsSymmetric`) and satisfies the
   Dirichlet energy identity `-⟪x, A (m + 1) x⟫ = star (x 0) * x 0 + ∑ k, star (x (k+1) - x k)
   * (x (k+1) - x k) + star (x m) * x m`.
2. Using `LinearMap.IsSymmetric.eigenvectorBasis`, maximal eigenvalue `lam` upper-bounds every
   Rayleigh quotient `(⟪w, A n w⟫).re ≤ lam * ‖w‖ ^ 2` and forces the nonnegative modulus
   vector `u i = (‖v i‖ : ℂ)` (which lowers Dirichlet energy by the reverse triangle inequality)
   to be an exact eigenvector `A n u = (lam : ℂ) • u` with `lam ≤ 0`.
3. Testing against `x_i = (i + 1) * (n - i)` gives `(A n x)_i = -2` identically, so
   Cauchy-Schwarz yields `0 ≤ -lam ≤ 12 / ((n + 1) * (n + 2)) ≤ 12 / n ^ 2`.
4. Exact concavity of `rr k = ‖v k‖` gives `rr k ≤ (k + 1) * rr 0` for all `k < n`, then
   telescoping gives `rr k ≥ (1 / 2) * (k + 1) * rr 0` for all `k < n / 2`, which summed against
   `∑ ‖v i‖ ^ 2 = 1` gives `‖v 0‖ ≤ 12 * n ^ (-3/2)`.
-/

namespace OMA.P_mo_336997

open Finset
open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

noncomputable def A (n : ℕ) : E n →ₗ[ℂ] E n where
  toFun v := WithLp.toLp 2 (OMA.S_mo_336997.dirichletSecondDeriv n v.ofLp)
  map_add' x y := by
    ext i
    change
      (if h : 0 < (i : ℕ) then (x + y) ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * (x + y) i +
          (if h : (i : ℕ) + 1 < n then (x + y) ⟨(i : ℕ) + 1, h⟩ else 0) =
        ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * x i +
            (if h : (i : ℕ) + 1 < n then x ⟨(i : ℕ) + 1, h⟩ else 0)) +
          ((if h : 0 < (i : ℕ) then y ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * y i +
            (if h : (i : ℕ) + 1 < n then y ⟨(i : ℕ) + 1, h⟩ else 0))
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change
      (if h : 0 < (i : ℕ) then (c • x) ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * (c • x) i +
          (if h : (i : ℕ) + 1 < n then (c • x) ⟨(i : ℕ) + 1, h⟩ else 0) =
        c * ((if h : 0 < (i : ℕ) then x ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * x i +
          (if h : (i : ℕ) + 1 < n then x ⟨(i : ℕ) + 1, h⟩ else 0))
    simp only [PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring

lemma J (n : ℕ) (v : E n) (i : Fin n) :
    A n v i = OMA.S_mo_336997.dirichletSecondDeriv n v.ofLp i := rfl

lemma F (m : ℕ) (x y : E (m + 1)) :
    -inner ℂ x (A (m + 1) y) =
      star (x 0) * y 0 +
        ∑ k : Fin m, star (x k.succ - x k.castSucc) * (y k.succ - y k.castSucc) +
        star (x (Fin.last m)) * y (Fin.last m) := by
  have hinner : inner ℂ x (A (m + 1) y) =
      ∑ i : Fin (m + 1), star (x i) *
        ((if h : 0 < (i : ℕ) then y ⟨(i : ℕ) - 1, by omega⟩ else 0) - 2 * y i +
          (if h : (i : ℕ) + 1 < m + 1 then y ⟨(i : ℕ) + 1, h⟩ else 0)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine sum_congr rfl fun i _ => ?_
    change A (m + 1) y i * star (x i) = _
    rw [J, OMA.S_mo_336997.dirichletSecondDeriv, mul_comm]
  have h1 :
      (∑ i : Fin (m + 1),
          star (x i) * (if h : 0 < (i : ℕ) then y ⟨(i : ℕ) - 1, by omega⟩ else 0)) =
        ∑ k : Fin m, star (x k.succ) * y k.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
    refine sum_congr rfl fun k _ => ?_
    have hk : 0 < (k.succ : ℕ) := Nat.succ_pos _
    rw [dif_pos hk]
    have hidx : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext (by simp)
    rw [hidx]
  have h2 :
      (∑ i : Fin (m + 1),
          star (x i) * (if h : (i : ℕ) + 1 < m + 1 then y ⟨(i : ℕ) + 1, h⟩ else 0)) =
        ∑ k : Fin m, star (x k.castSucc) * y k.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    have hk : (k.castSucc : ℕ) + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    rw [dif_pos hk]
    have hidx : (⟨(k.castSucc : ℕ) + 1, hk⟩ : Fin (m + 1)) = k.succ := Fin.ext (by simp)
    rw [hidx]
  have hsum_succ :
      (∑ i : Fin (m + 1), star (x i) * y i) =
        star (x 0) * y 0 + ∑ k : Fin m, star (x k.succ) * y k.succ :=
    Fin.sum_univ_succ (fun i => star (x i) * y i)
  have hsum_cast :
      (∑ i : Fin (m + 1), star (x i) * y i) =
        (∑ k : Fin m, star (x k.castSucc) * y k.castSucc) +
          star (x (Fin.last m)) * y (Fin.last m) :=
    Fin.sum_univ_castSucc (fun i => star (x i) * y i)
  have hsplit :
      inner ℂ x (A (m + 1) y) =
        (∑ k : Fin m, star (x k.succ) * y k.castSucc) -
          2 * (∑ i : Fin (m + 1), star (x i) * y i) +
          (∑ k : Fin m, star (x k.castSucc) * y k.succ) := by
    rw [hinner]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    have hmul2 :
        (∑ i : Fin (m + 1), star (x i) * (2 * y i)) =
          2 * ∑ i : Fin (m + 1), star (x i) * y i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [h1, h2, hmul2]
  have hdiff :
      (∑ k : Fin m, star (x k.succ - x k.castSucc) * (y k.succ - y k.castSucc)) =
        (∑ k : Fin m, star (x k.succ) * y k.succ) +
          (∑ k : Fin m, star (x k.castSucc) * y k.castSucc) -
          (∑ k : Fin m, star (x k.succ) * y k.castSucc) -
          (∑ k : Fin m, star (x k.castSucc) * y k.succ) := by
    have hterm :
        ∀ k : Fin m,
          star (x k.succ - x k.castSucc) * (y k.succ - y k.castSucc) =
            star (x k.succ) * y k.succ + star (x k.castSucc) * y k.castSucc -
              star (x k.succ) * y k.castSucc - star (x k.castSucc) * y k.succ := fun k => by
      rw [star_sub]
      ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib]
  rw [hsplit, hdiff]
  linear_combination hsum_succ + hsum_cast

lemma K (n : ℕ) : (A n).IsSymmetric := by
  cases n with
  | zero =>
    intro x y
    simp [Subsingleton.elim x 0]
  | succ m =>
    intro x y
    have hxy := congrArg star (F m x y)
    have hyx := F m y x
    have hstar :
        star (-inner ℂ x (A (m + 1) y)) =
          star (y 0) * x 0 +
            ∑ k : Fin m, star (y k.succ - y k.castSucc) * (x k.succ - x k.castSucc) +
            star (y (Fin.last m)) * x (Fin.last m) := by
      rw [hxy]
      simp only [star_add, star_sum, star_mul', star_star]
      congr 1
      · congr 1
        · ring
        · refine sum_congr rfl fun k _ => ?_
          ring
      · ring
    rw [← hyx] at hstar
    have hneg : star (inner ℂ x (A (m + 1) y)) = inner ℂ y (A (m + 1) x) := by
      simpa [star_neg] using hstar
    rw [← inner_conj_symm (𝕜 := ℂ) (A (m + 1) x) y]
    change star (inner ℂ y (A (m + 1) x)) = inner ℂ x (A (m + 1) y)
    rw [← hneg, star_star]

lemma B (m : ℕ) (x : E (m + 1)) :
    -(inner ℂ x (A (m + 1) x)).re =
      ‖x 0‖ ^ 2 + ∑ k : Fin m, ‖x k.succ - x k.castSucc‖ ^ 2 + ‖x (Fin.last m)‖ ^ 2 := by
  have h := congrArg Complex.re (F m x x)
  have hsq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.neg_re, Complex.add_re, Complex.re_sum, hsq] at h
  exact h

lemma M {n : ℕ} {lam : ℝ}
    (hmax : ∀ (μ : ℝ) (w : Fin n → ℂ), w ≠ 0 →
      OMA.S_mo_336997.dirichletSecondDeriv n w = (μ : ℂ) • w → μ ≤ lam)
    (w : E n) :
    (inner ℂ w (A n w)).re ≤ lam * ‖w‖ ^ 2 := by
  have hT := K n
  have hdim : Module.finrank ℂ (E n) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hdim
  let ev := hT.eigenvalues hdim
  have hev : ∀ k : Fin n, ev k ≤ lam := fun k => by
    have hne : (b k).ofLp ≠ 0 := by
      intro h0
      exact b.toBasis.ne_zero k (WithLp.ofLp_injective 2 h0)
    have heig : OMA.S_mo_336997.dirichletSecondDeriv n (b k).ofLp = (ev k : ℂ) • (b k).ofLp := by
      dsimp only [b, ev]
      have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hdim k)
      rw [WithLp.ofLp_smul] at h
      exact h
    exact hmax (ev k) (b k).ofLp hne heig
  have hinner :
      (inner ℂ w (A n w)).re = ∑ k : Fin n, ev k * ‖b.repr w k‖ ^ 2 := by
    rw [← b.repr.inner_map_map w (A n w), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [b, ev]
    change ((hT.eigenvectorBasis hdim).repr (A n w) k *
        star ((hT.eigenvectorBasis hdim).repr w k)).re =
      hT.eigenvalues hdim k * ‖(hT.eigenvectorBasis hdim).repr w k‖ ^ 2
    rw [hT.eigenvectorBasis_apply_self_apply hdim w k]
    have hsq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [mul_assoc, mul_comm ((hT.eigenvectorBasis hdim).repr w k) _, Complex.mul_re, hsq]
    simp
  have hnorm : ‖w‖ ^ 2 = ∑ k : Fin n, ‖b.repr w k‖ ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  rw [hinner, hnorm, mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hev k) (sq_nonneg _)

lemma H {n : ℕ} {lam : ℝ}
    (hmax : ∀ (μ : ℝ) (w : Fin n → ℂ), w ≠ 0 →
      OMA.S_mo_336997.dirichletSecondDeriv n w = (μ : ℂ) • w → μ ≤ lam)
    {u : E n} (hge : lam * ‖u‖ ^ 2 ≤ (inner ℂ u (A n u)).re) :
    A n u = (lam : ℂ) • u := by
  have hT := K n
  have hdim : Module.finrank ℂ (E n) = n := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hdim
  let ev := hT.eigenvalues hdim
  have hev : ∀ k : Fin n, ev k ≤ lam := fun k => by
    have hne : (b k).ofLp ≠ 0 := by
      intro h0
      exact b.toBasis.ne_zero k (WithLp.ofLp_injective 2 h0)
    have heig : OMA.S_mo_336997.dirichletSecondDeriv n (b k).ofLp = (ev k : ℂ) • (b k).ofLp := by
      dsimp only [b, ev]
      have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hdim k)
      rw [WithLp.ofLp_smul] at h
      exact h
    exact hmax (ev k) (b k).ofLp hne heig
  have hinner :
      (inner ℂ u (A n u)).re = ∑ k : Fin n, ev k * ‖b.repr u k‖ ^ 2 := by
    rw [← b.repr.inner_map_map u (A n u), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [b, ev]
    change ((hT.eigenvectorBasis hdim).repr (A n u) k *
        star ((hT.eigenvectorBasis hdim).repr u k)).re =
      hT.eigenvalues hdim k * ‖(hT.eigenvectorBasis hdim).repr u k‖ ^ 2
    rw [hT.eigenvectorBasis_apply_self_apply hdim u k]
    have hsq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [mul_assoc, mul_comm ((hT.eigenvectorBasis hdim).repr u k) _, Complex.mul_re, hsq]
    simp
  have hnorm : ‖u‖ ^ 2 = ∑ k : Fin n, ‖b.repr u k‖ ^ 2 := by
    rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
  have hsum_nonpos : ∑ k : Fin n, (lam - ev k) * ‖b.repr u k‖ ^ 2 ≤ 0 := by
    have hsub :
        (∑ k : Fin n, (lam - ev k) * ‖b.repr u k‖ ^ 2) =
          lam * ‖u‖ ^ 2 - (inner ℂ u (A n u)).re := by
      rw [hnorm, hinner, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hsum_zero : ∑ k : Fin n, (lam - ev k) * ‖b.repr u k‖ ^ 2 = 0 :=
    le_antisymm hsum_nonpos
      (sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (hev k)) (sq_nonneg _))
  have hterm_zero : ∀ k ∈ univ, (lam - ev k) * ‖b.repr u k‖ ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.mpr (hev k)) (sq_nonneg _)).mp hsum_zero
  apply b.repr.injective
  ext k
  rw [hT.eigenvectorBasis_apply_self_apply hdim u k, map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.mp (hterm_zero k (mem_univ k)) with hlam | hc
  · have heq : hT.eigenvalues hdim k = lam := by
      dsimp [ev] at hlam
      linarith
    rw [heq]
    rfl
  · have hc0 : b.repr u k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
    rw [hc0, mul_zero, mul_zero]

lemma G (n : ℕ) :
    2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma N (n : ℕ) :
    6 * ∑ i ∈ range n, (i + 1) * (n - i) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ i ∈ range (n + 1), (i + 1) * (n + 1 - i)) =
          (∑ i ∈ range n, (i + 1) * (n - i)) +
            ∑ i ∈ range (n + 1), (i + 1) := by
      rw [sum_range_succ]
      have hsub :
          (∑ i ∈ range n, (i + 1) * (n + 1 - i)) =
            (∑ i ∈ range n, (i + 1) * (n - i)) + ∑ i ∈ range n, (i + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hin : i < n := mem_range.mp hi
        have hstep : n + 1 - i = (n - i) + 1 := by omega
        rw [hstep, mul_add, mul_one]
      rw [hsub, add_assoc]
      congr 1
      rw [sum_range_succ]
      simp
    rw [hsplit, mul_add, ih, show 6 * ∑ i ∈ range (n + 1), (i + 1) =
        3 * (2 * ∑ i ∈ range (n + 1), (i + 1)) by ring, G (n + 1)]
    ring

lemma I (k : ℕ) :
    3 * ∑ m ∈ range (k + 1), m * (m + 1) = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma L (m : ℕ) :
    6 * ∑ k ∈ range m, (k + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

lemma O {n : ℕ} (hn : 0 < n) {lam : ℝ} {v : Fin n → ℂ}
    (hv_norm : ∑ i : Fin n, ‖v i‖ ^ 2 = 1)
    (hv_eig : OMA.S_mo_336997.dirichletSecondDeriv n v = (lam : ℂ) • v)
    (hmax : ∀ (μ : ℝ) (w : Fin n → ℂ), w ≠ 0 →
      OMA.S_mo_336997.dirichletSecondDeriv n w = (μ : ℂ) • w → μ ≤ lam) :
    lam ≤ 0 ∧ -12 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ lam := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let vE : E (m + 1) := WithLp.toLp 2 v
  have hvE_norm : ‖vE‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [vE] using hv_norm
  have hvE_eig : A (m + 1) vE = (lam : ℂ) • vE := by
    ext i
    exact congrFun hv_eig i
  have hre_v : (inner ℂ vE (A (m + 1) vE)).re = lam := by
    have hself : (inner ℂ vE vE).re = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      have hsq : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hsq]
      exact hv_norm
    rw [hvE_eig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hself, mul_one]
  have hlam_nonpos : lam ≤ 0 := by
    have hre := B m vE
    rw [hre_v] at hre
    have hpos : 0 ≤ ‖vE 0‖ ^ 2 + ∑ k : Fin m, ‖vE k.succ - vE k.castSucc‖ ^ 2 +
        ‖vE (Fin.last m)‖ ^ 2 := by positivity
    linarith
  let xNat : Fin (m + 1) → ℕ := fun i => ((i : ℕ) + 1) * (m + 1 - (i : ℕ))
  let xReal : Fin (m + 1) → ℝ := fun i => (xNat i : ℝ)
  let xE : E (m + 1) := WithLp.toLp 2 fun i => (xReal i : ℂ)
  have hx_sum_eq :
      (∑ i : Fin (m + 1), xReal i) =
        ((m + 1 : ℝ) * ((m + 1 : ℝ) + 1) * ((m + 1 : ℝ) + 2)) / 6 := by
    have h6 : (6 : ℕ) * ∑ i ∈ range (m + 1), (i + 1) * (m + 1 - i) =
        (m + 1) * (m + 1 + 1) * (m + 1 + 2) := N (m + 1)
    have h6r : (6 : ℝ) * ∑ i : Fin (m + 1), xReal i =
        (m + 1 : ℝ) * ((m + 1 : ℝ) + 1) * ((m + 1 : ℝ) + 2) := by
      have hfin : (∑ i : Fin (m + 1), xNat i) =
          ∑ i ∈ range (m + 1), (i + 1) * (m + 1 - i) := by
        rw [← Fin.sum_univ_eq_sum_range]
      have hcast : ((6 * ∑ i : Fin (m + 1), xNat i : ℕ) : ℝ) =
          (( (m + 1) * (m + 1 + 1) * (m + 1 + 2) : ℕ) : ℝ) := by
        exact_mod_cast hfin ▸ h6
      push_cast at hcast
      simpa [xReal] using hcast
    linarith
  have hx_sum_pos : 0 < ∑ i : Fin (m + 1), xReal i := by
    rw [hx_sum_eq]
    positivity
  have hx_eig : ∀ i : Fin (m + 1), A (m + 1) xE i = (-2 : ℂ) := by
    intro i
    rw [J, OMA.S_mo_336997.dirichletSecondDeriv]
    let p : ℝ → ℝ := fun t => (t + 1) * ((m + 1 : ℝ) - t)
    have hquad : ∀ t : ℝ, p (t - 1) - 2 * p t + p (t + 1) = -2 := fun t => by
      dsimp [p]
      ring
    have hx_fin : ∀ j : Fin (m + 1), (xE.ofLp j : ℂ) = (p ((j : ℕ) : ℝ) : ℂ) := fun j => by
      have hj : (j : ℕ) ≤ m + 1 := j.isLt.le
      change (((((j : ℕ) + 1) * (m + 1 - (j : ℕ)) : ℕ) : ℝ) : ℂ) = (p ((j : ℕ) : ℝ) : ℂ)
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj]
      push_cast [p]
      rfl
    have hleft :
        (if _ : 0 < (i : ℕ) then xE.ofLp ⟨(i : ℕ) - 1, by omega⟩ else 0) =
          (p (((i : ℕ) : ℝ) - 1) : ℂ) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · simp [hi0, p]
      · have hk : (((i : ℕ) - 1 : ℕ) : ℝ) = ((i : ℕ) : ℝ) - 1 := Nat.cast_pred hipos
        rw [dif_pos hipos, hx_fin ⟨(i : ℕ) - 1, by omega⟩]
        dsimp only
        rw [hk]
    have hright :
        (if h : (i : ℕ) + 1 < m + 1 then xE.ofLp ⟨(i : ℕ) + 1, h⟩ else 0) =
          (p (((i : ℕ) : ℝ) + 1) : ℂ) := by
      by_cases hlt : (i : ℕ) + 1 < m + 1
      · rw [dif_pos hlt, hx_fin ⟨(i : ℕ) + 1, hlt⟩]
        push_cast
        rfl
      · have hieq : (i : ℕ) = m := by omega
        rw [dif_neg hlt]
        simp [hieq, p]
    rw [hleft, hx_fin i, hright]
    have hq := congrArg ((↑) : ℝ → ℂ) (hquad ((i : ℕ) : ℝ))
    push_cast at hq
    exact hq
  have hre_x : (inner ℂ xE (A (m + 1) xE)).re = -2 * ∑ i : Fin (m + 1), xReal i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change (A (m + 1) xE i * star (xE.ofLp i)).re = -2 * xReal i
    rw [hx_eig i]
    simp [xE, mul_comm]
  have hx_norm : ‖xE‖ ^ 2 = ∑ i : Fin (m + 1), (xReal i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    simp [xE, Real.norm_eq_abs, sq_abs]
  have hcs :
      (∑ i : Fin (m + 1), xReal i) ^ 2 ≤
        ((m + 1 : ℝ) * ∑ i : Fin (m + 1), (xReal i) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := xReal)
    simpa [card_univ, Fintype.card_fin] using h
  have hx_rayleigh : -2 * ∑ i : Fin (m + 1), xReal i ≤ lam * ‖xE‖ ^ 2 := by
    rw [← hre_x]
    exact M hmax xE
  have hx_sq_pos : 0 < ∑ i : Fin (m + 1), (xReal i) ^ 2 := by
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    nlinarith
  have hlam_cs : lam * ((∑ i : Fin (m + 1), xReal i) ^ 2 / (m + 1 : ℝ)) ≥
      -2 * ∑ i : Fin (m + 1), xReal i := by
    have hdiv : (∑ i : Fin (m + 1), xReal i) ^ 2 / (m + 1 : ℝ) ≤ ‖xE‖ ^ 2 := by
      rw [hx_norm, div_le_iff₀ (by positivity)]
      linarith
    have hmul : lam * ‖xE‖ ^ 2 ≤ lam * ((∑ i : Fin (m + 1), xReal i) ^ 2 / (m + 1 : ℝ)) :=
      mul_le_mul_of_nonpos_left hdiv hlam_nonpos
    linarith
  have hbound : -12 / (((m + 1 : ℝ) + 1) * ((m + 1 : ℝ) + 2)) ≤ lam := by
    have h1 :
        -2 * (m + 1 : ℝ) / (∑ i : Fin (m + 1), xReal i) ≤ lam := by
      have hdenom : 0 < (∑ i : Fin (m + 1), xReal i) ^ 2 / (m + 1 : ℝ) := by positivity
      rw [div_le_iff₀ hx_sum_pos]
      have hmul := mul_le_mul_of_nonneg_right hlam_cs (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))
      have heq1 :
          lam * ((∑ i : Fin (m + 1), xReal i) ^ 2 / (m + 1 : ℝ)) * (m + 1 : ℝ) =
            (lam * ∑ i : Fin (m + 1), xReal i) * (∑ i : Fin (m + 1), xReal i) := by
        field_simp
      have heq2 :
          (-2 * ∑ i : Fin (m + 1), xReal i) * (m + 1 : ℝ) =
            (-2 * (m + 1 : ℝ)) * (∑ i : Fin (m + 1), xReal i) := by ring
      rw [heq1, heq2] at hmul
      exact le_of_mul_le_mul_right hmul hx_sum_pos
    have h2 :
        -12 / (((m + 1 : ℝ) + 1) * ((m + 1 : ℝ) + 2)) =
          -2 * (m + 1 : ℝ) / (∑ i : Fin (m + 1), xReal i) := by
      rw [hx_sum_eq]
      have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [h2]
    exact h1
  exact ⟨hlam_nonpos, by simpa only [Nat.cast_succ] using hbound⟩

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 0 < n) (lam : ℝ) (v : Fin n → ℂ),
        (∑ i : Fin n, ‖v i‖ ^ 2 = 1) →
        OMA.S_mo_336997.dirichletSecondDeriv n v = (lam : ℂ) • v →
        (∀ (μ : ℝ) (w : Fin n → ℂ), w ≠ 0 →
          OMA.S_mo_336997.dirichletSecondDeriv n w = (μ : ℂ) • w → μ ≤ lam) →
        ‖v ⟨0, hn⟩‖ ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine ⟨12, by norm_num, fun n hn lam v hv_norm hv_eig hmax => ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · have hv0sq : ‖v ⟨0, hn⟩‖ ^ 2 = 1 := by
      simpa using hv_norm
    have hv0le : ‖v ⟨0, hn⟩‖ ≤ 1 := by nlinarith [norm_nonneg (v ⟨0, hn⟩)]
    simpa using hv0le.trans (by norm_num : (1 : ℝ) ≤ 12)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨hlam_nonpos, hlam_lo⟩ := O hn hv_norm hv_eig hmax
    let eps : ℝ := -lam
    have heps_nonneg : 0 ≤ eps := neg_nonneg.mpr hlam_nonpos
    have heps_le : eps ≤ 12 / ((m + 1 : ℝ) ^ 2) := by
      have h1 : eps ≤ 12 / (((m + 1 : ℝ) + 1) * ((m + 1 : ℝ) + 2)) := by
        dsimp [eps]
        rw [Nat.cast_succ, neg_div] at hlam_lo
        linarith
      refine h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      nlinarith
    let vE : E (m + 1) := WithLp.toLp 2 v
    let uE : E (m + 1) := WithLp.toLp 2 fun i => (‖v i‖ : ℂ)
    have huE_norm : ‖uE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [uE] using hv_norm
    have hvE_eig : A (m + 1) vE = (lam : ℂ) • vE := by
      ext i
      exact congrFun hv_eig i
    have hvE_norm : ‖vE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [vE] using hv_norm
    have hre_v : (inner ℂ vE (A (m + 1) vE)).re = lam := by
      have hself : (inner ℂ vE vE).re = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply]
        have hsq : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [hsq]
        exact hv_norm
      rw [hvE_eig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hself, mul_one]
    have hre_u_ge : lam * ‖uE‖ ^ 2 ≤ (inner ℂ uE (A (m + 1) uE)).re := by
      rw [huE_norm, mul_one, ← hre_v]
      have hle : -(inner ℂ uE (A (m + 1) uE)).re ≤ -(inner ℂ vE (A (m + 1) vE)).re := by
        rw [B m uE, B m vE]
        have h0 : ‖uE 0‖ ^ 2 = ‖vE 0‖ ^ 2 := by
          change ‖(‖v 0‖ : ℂ)‖ ^ 2 = ‖v 0‖ ^ 2
          simp
        have hlast : ‖uE (Fin.last m)‖ ^ 2 = ‖vE (Fin.last m)‖ ^ 2 := by
          change ‖(‖v (Fin.last m)‖ : ℂ)‖ ^ 2 = ‖v (Fin.last m)‖ ^ 2
          simp
        rw [h0, hlast]
        refine add_le_add (add_le_add le_rfl ?_) le_rfl
        refine sum_le_sum fun k _ => ?_
        have htri : |‖v k.succ‖ - ‖v k.castSucc‖| ≤ ‖v k.succ - v k.castSucc‖ :=
          abs_norm_sub_norm_le _ _
        have hnorm_u :
            ‖uE k.succ - uE k.castSucc‖ = |‖v k.succ‖ - ‖v k.castSucc‖| := by
          change ‖(‖v k.succ‖ : ℂ) - (‖v k.castSucc‖ : ℂ)‖ = |‖v k.succ‖ - ‖v k.castSucc‖|
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hnorm_v : ‖vE k.succ - vE k.castSucc‖ = ‖v k.succ - v k.castSucc‖ := rfl
        rw [hnorm_u, hnorm_v]
        exact sq_le_sq.mpr (by simpa [abs_abs] using htri)
      linarith
    have huE_eig : A (m + 1) uE = (lam : ℂ) • uE :=
      H hmax hre_u_ge
    let rr : ℕ → ℝ := fun k => if h : k < m + 1 then ‖v ⟨k, h⟩‖ else 0
    have hrr_nonneg : ∀ k : ℕ, 0 ≤ rr k := fun k => by
      dsimp [rr]
      split_ifs <;> positivity
    have hrr_step : ∀ k : ℕ, k < m + 1 →
        (if k = 0 then 0 else rr (k - 1)) - 2 * rr k + rr (k + 1) = -eps * rr k := by
      intro k hk
      have hc := congrArg Complex.re (congrFun (congrArg WithLp.ofLp huE_eig) ⟨k, hk⟩)
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        OMA.S_mo_336997.dirichletSecondDeriv, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul] at hc
      have hleft :
          (if _ : 0 < k then (‖v ⟨k - 1, by omega⟩‖ : ℂ) else 0).re =
            if k = 0 then 0 else rr (k - 1) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · have hk1 : k - 1 < m + 1 := by omega
          rw [dif_pos hkpos, if_neg hkpos.ne']
          dsimp [rr]
          rw [dif_pos hk1]
      have hmid : (2 * ((‖v ⟨k, hk⟩‖ : ℝ) : ℂ)).re = 2 * rr k := by
        dsimp [rr]
        rw [dif_pos hk]
        norm_cast
      have hright :
          (if h : k + 1 < m + 1 then (‖v ⟨k + 1, h⟩‖ : ℂ) else 0).re = rr (k + 1) := by
        by_cases h1 : k + 1 < m + 1
        · rw [dif_pos h1]
          dsimp [rr]
          rw [dif_pos h1]
        · rw [dif_neg h1]
          dsimp [rr]
          rw [dif_neg h1]
      have hrhs : (((lam : ℂ) * ((‖v ⟨k, hk⟩‖ : ℝ) : ℂ))).re = -eps * rr k := by
        dsimp [rr, eps]
        rw [dif_pos hk, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [Complex.add_re, Complex.sub_re] at hc
      dsimp [uE] at hc
      rw [hleft, hmid, hright, hrhs] at hc
      exact hc
    let diff : ℕ → ℝ := fun k => if k = 0 then rr 0 else rr k - rr (k - 1)
    have hdiff_step : ∀ k : ℕ, k < m + 1 → diff (k + 1) - diff k = -eps * rr k := by
      intro k hk
      have hs := hrr_step k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [diff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hs ⊢
        linarith
      · have hne1 : k + 1 ≠ 0 := by omega
        have hne0 : k ≠ 0 := hkpos.ne'
        simp only [diff, hne1, hne0, ↓reduceIte, Nat.add_sub_cancel] at hs ⊢
        linarith
    have hdiff_le : ∀ k : ℕ, k ≤ m + 1 → diff k ≤ rr 0 := by
      intro k hk
      induction k with
      | zero => simp [diff]
      | succ k ih =>
        have hstep := hdiff_step k (by omega)
        have hle := ih (by omega)
        have hnonpos : -eps * rr k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heps_nonneg)
          (hrr_nonneg k)
        linarith
    have hsum_diff : ∀ k : ℕ, ∑ j ∈ range (k + 1), diff j = rr k := by
      intro k
      induction k with
      | zero => simp [diff]
      | succ k ih =>
        rw [sum_range_succ, ih]
        simp [diff]
    have hrr_upper : ∀ k : ℕ, k ≤ m + 1 → rr k ≤ ((k : ℝ) + 1) * rr 0 := by
      intro k hk
      calc
        rr k = ∑ j ∈ range (k + 1), diff j := (hsum_diff k).symm
        _ ≤ ∑ _j ∈ range (k + 1), rr 0 :=
            sum_le_sum fun j hj => hdiff_le j (by
              have hjlt := mem_range.mp hj
              omega)
        _ = ((k : ℝ) + 1) * rr 0 := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
    have hdiff_lower : ∀ j : ℕ, j ≤ m + 1 →
        rr 0 * (1 - eps * (((j * (j + 1) : ℕ) : ℝ) / 2)) ≤ diff j := by
      intro j hj
      have htele : diff j - diff 0 = ∑ i ∈ range j, (diff (i + 1) - diff i) :=
        (sum_range_sub diff j).symm
      have hsum_i :
          (∑ i ∈ range j, (diff (i + 1) - diff i)) = -eps * ∑ i ∈ range j, rr i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => hdiff_step i (by
          have hilt := mem_range.mp hi
          omega)
      have hsum_rr :
          ∑ i ∈ range j, rr i ≤ (((j * (j + 1) : ℕ) : ℝ) / 2) * rr 0 := by
        have h2 := G j
        have h2r : (∑ i ∈ range j, ((i : ℝ) + 1)) = ((j * (j + 1) : ℕ) : ℝ) / 2 := by
          have hcast : ((2 * ∑ i ∈ range j, (i + 1) : ℕ) : ℝ) = ((j * (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast h2
          push_cast at hcast ⊢
          linarith
        calc
          ∑ i ∈ range j, rr i
              ≤ ∑ i ∈ range j, ((i : ℝ) + 1) * rr 0 :=
                sum_le_sum fun i hi => hrr_upper i (by
                  have hilt := mem_range.mp hi
                  omega)
          _ = (∑ i ∈ range j, ((i : ℝ) + 1)) * rr 0 := by rw [sum_mul]
          _ = (((j * (j + 1) : ℕ) : ℝ) / 2) * rr 0 := by rw [h2r]
      have hd0 : diff 0 = rr 0 := by simp [diff]
      rw [hsum_i, hd0] at htele
      nlinarith
    have hrr_lower : ∀ k : ℕ, k ≤ m + 1 →
        ((k : ℝ) + 1) * rr 0 * (1 - eps * (k : ℝ) * ((k : ℝ) + 2) / 6) ≤ rr k := by
      intro k hk
      have h3 := I k
      have h3r :
          ∑ j ∈ range (k + 1), (((j * (j + 1) : ℕ) : ℝ) / 2) =
            (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 6 := by
        have hcast :
            ((3 * ∑ j ∈ range (k + 1), j * (j + 1) : ℕ) : ℝ) =
              ((k * (k + 1) * (k + 2) : ℕ) : ℝ) := by
          exact_mod_cast h3
        push_cast at hcast ⊢
        rw [← sum_div]
        linarith
      calc
        ((k : ℝ) + 1) * rr 0 * (1 - eps * (k : ℝ) * ((k : ℝ) + 2) / 6)
            = ∑ j ∈ range (k + 1), rr 0 * (1 - eps * (((j * (j + 1) : ℕ) : ℝ) / 2)) := by
              rw [← mul_sum, sum_sub_distrib, sum_const, card_range,
                nsmul_eq_mul, ← mul_sum, h3r]
              push_cast
              ring
        _ ≤ ∑ j ∈ range (k + 1), diff j :=
            sum_le_sum fun j hj => hdiff_lower j (by
              have hjlt := mem_range.mp hj
              omega)
        _ = rr k := hsum_diff k
    let halfN : ℕ := (m + 1) / 2
    have hhalf_pos : 1 ≤ halfN := by omega
    have hhalf_le : halfN ≤ m + 1 := Nat.div_le_self _ _
    have hrr_half : ∀ k : ℕ, k < halfN → (1 / 2 : ℝ) * ((k : ℝ) + 1) * rr 0 ≤ rr k := by
      intro k hk
      have hk_nat : 2 * (k + 1) ≤ m + 1 := by omega
      have h4k : 4 * (k : ℝ) * ((k : ℝ) + 2) ≤ (m + 1 : ℝ) ^ 2 := by
        have hk_real : 2 * ((k : ℝ) + 1) ≤ (m + 1 : ℝ) := by exact_mod_cast hk_nat
        nlinarith
      have heps_prod : eps * (k : ℝ) * ((k : ℝ) + 2) / 6 ≤ 1 / 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 2) := by positivity
        calc
          eps * (k : ℝ) * ((k : ℝ) + 2) / 6
              = eps * ((k : ℝ) * ((k : ℝ) + 2)) / 6 := by ring
          _ ≤ (12 / ((m + 1 : ℝ) ^ 2)) * ((m + 1 : ℝ) ^ 2 / 4) / 6 := by
              gcongr
              linarith
          _ = 1 / 2 := by
              have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
              field_simp
              norm_num
      have hlow := hrr_lower k (by omega)
      refine le_trans ?_ hlow
      have hnonneg : 0 ≤ ((k : ℝ) + 1) * rr 0 := mul_nonneg (by positivity) (hrr_nonneg 0)
      nlinarith
    have hsum_sq_ge :
        (rr 0) ^ 2 * (m + 1 : ℝ) ^ 3 / 144 ≤ ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := by
      have h6sq := L halfN
      have h6_ge : (m + 1) ^ 3 ≤ 36 * ∑ k ∈ range halfN, (k + 1) ^ 2 := by
        have ha : m + 1 ≤ 3 * halfN := by omega
        have hb : m + 1 ≤ 2 * (halfN + 1) := by omega
        have hc : m + 1 ≤ 2 * halfN + 1 := by omega
        calc
          (m + 1) ^ 3 = (m + 1) * (m + 1) * (m + 1) := by ring
          _ ≤ (3 * halfN) * (2 * (halfN + 1)) * (2 * halfN + 1) := by gcongr
          _ = 6 * (halfN * (halfN + 1) * (2 * halfN + 1)) := by ring
          _ = 6 * (6 * ∑ k ∈ range halfN, (k + 1) ^ 2) := by rw [← h6sq]
          _ = 36 * ∑ k ∈ range halfN, (k + 1) ^ 2 := by ring
      have h6_real : (m + 1 : ℝ) ^ 3 / 36 ≤ ∑ k ∈ range halfN, ((k : ℝ) + 1) ^ 2 := by
        have h6r : (m + 1 : ℝ) ^ 3 ≤ 36 * ∑ k ∈ range halfN, ((k : ℝ) + 1) ^ 2 := by
          have hcast : (((m + 1) ^ 3 : ℕ) : ℝ) ≤
              ((36 * ∑ k ∈ range halfN, (k + 1) ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h6_ge
          push_cast at hcast
          exact hcast
        linarith
      have hsum_range :
          ∑ k ∈ range halfN, (rr k) ^ 2 ≤ ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := by
        have hsub :
            ∑ k ∈ range halfN, (rr k) ^ 2 ≤
              ∑ k ∈ range (m + 1), (rr k) ^ 2 := by
          refine sum_le_sum_of_subset_of_nonneg (range_mono hhalf_le) ?_
          intro _ _ _
          exact sq_nonneg _
        refine hsub.trans_eq ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        dsimp [rr]
        rw [if_pos (i.isLt : (i : ℕ) < m + 1)]
      calc
        (rr 0) ^ 2 * (m + 1 : ℝ) ^ 3 / 144
            = ((rr 0) ^ 2 / 4) * ((m + 1 : ℝ) ^ 3 / 36) := by ring
        _ ≤ ((rr 0) ^ 2 / 4) * ∑ k ∈ range halfN, ((k : ℝ) + 1) ^ 2 := by
            gcongr
        _ = ∑ k ∈ range halfN, ((1 / 2 : ℝ) * ((k : ℝ) + 1) * rr 0) ^ 2 := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => ?_
            ring
        _ ≤ ∑ k ∈ range halfN, (rr k) ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            have hnn : 0 ≤ (1 / 2 : ℝ) * ((k : ℝ) + 1) * rr 0 :=
              mul_nonneg (by positivity) (hrr_nonneg 0)
            exact pow_le_pow_left₀ hnn (hrr_half k (mem_range.mp hk)) 2
        _ ≤ ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := hsum_range
    rw [hv_norm] at hsum_sq_ge
    have hsq144 : (rr 0) ^ 2 * (m + 1 : ℝ) ^ 3 ≤ 144 := by linarith
    have hrpow_sq : ((m + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (m + 1 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((m + 1 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hprod_sq : (rr 0 * (m + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 12 ^ 2 := by
      rw [mul_pow, hrpow_sq]
      linarith
    have hprod_le : rr 0 * (m + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ 12 := by
      have h0 : 0 ≤ rr 0 * (m + 1 : ℝ) ^ (3 / 2 : ℝ) := mul_nonneg (hrr_nonneg 0) (by positivity)
      nlinarith
    have hinv_eq : ((m + 1 : ℝ) ^ (-(3 / 2 : ℝ))) = ((m + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg (by positivity) _
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hfinal : rr 0 ≤ 12 * (m + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hinv_eq, ← div_eq_mul_inv, le_div_iff₀ hm_pos]
      exact hprod_le
    simpa [rr, hn, Nat.cast_add, Nat.cast_one] using hfinal

end OMA.P_mo_336997

theorem OMA.solution : type_of% @OMA.S_mo_336997.main :=
  OMA.P_mo_336997.main
