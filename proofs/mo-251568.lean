import OMAStatements.S_mo_251568
import Mathlib

namespace OMA.Aux

lemma spec (n : ℕ) (S : Fin n → Fin n → ℝ) (hS : ∀ i j, S i j = S j i) :
    ∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ k l, ∑ i, v k i * v l i = if k = l then 1 else 0) ∧
      (∀ i j, ∑ k, v k i * v k j = if i = j then 1 else 0) ∧
      (∀ k i, ∑ j, S i j * v k j = lam k * v k i) := by
  have hA : (Matrix.of S).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hS]
  set P : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hP
  have h1 : star P * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have h2 : P * star P = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  refine ⟨fun k i => hA.eigenvectorBasis k i, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro k l
    have := congrFun (congrFun h1 k) l
    simp only [Matrix.mul_apply, Matrix.star_apply, hP,
      Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial] at this
    rw [this, Matrix.one_apply]
  · intro i j
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, hP,
      Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial] at this
    rw [this, Matrix.one_apply]
  · intro k i
    have := congrFun (hA.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this

lemma svd (n m : ℕ) (X : Fin n → Fin m → ℝ) :
    ∃ (v : Fin n → Fin n → ℝ) (w : Fin n → Fin m → ℝ) (d : Fin n → ℝ),
      (∀ k l, ∑ i, v k i * v l i = if k = l then 1 else 0) ∧
      (∀ i j, ∑ k, v k i * v k j = if i = j then 1 else 0) ∧
      (∀ k l, ∑ a, w k a * w l a = if k = l then d k else 0) ∧
      (∀ i a, X i a = ∑ k, v k i * w k a) := by
  obtain ⟨v, lam, h1, h2, h3⟩ := spec n (fun i j => ∑ a, X i a * X j a)
    (fun i j => Finset.sum_congr rfl (fun a _ => mul_comm _ _))
  refine ⟨v, fun k a => ∑ i, X i a * v k i, lam, h1, h2, ?_, ?_⟩
  · intro k l
    have e : ∑ a, (∑ i, X i a * v k i) * (∑ j, X j a * v l j)
        = ∑ i, v k i * ∑ j, (∑ a, X i a * X j a) * v l j := by
      simp_rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    rw [e]
    simp only [h3]
    have : ∑ i, v k i * (lam l * v l i) = lam l * ∑ i, v k i * v l i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this, h1]
    split_ifs with h
    · subst h; ring
    · ring
  · intro i a
    have e : ∑ k, v k i * ∑ j, X j a * v k j = ∑ j, X j a * ∑ k, v k i * v k j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [e]
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma zero_of_sq (m : ℕ) (w : Fin m → ℝ) (h : ∑ a, w a * w a = 0) : ∀ a, w a = 0 := by
  intro a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (w a))).mp h a
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp this

lemma bilin (n m K : ℕ) (X : Fin n → Fin m → ℝ) (p : Fin K → ℝ)
    (v : Fin K → Fin n → ℝ) (w : Fin K → Fin m → ℝ)
    (hX : ∀ i a, X i a = ∑ k, p k * v k i * w k a) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    ∑ i, ∑ a, x i * X i a * y a = ∑ k, p k * (∑ i, v k i * x i) * (∑ a, w k a * y a) := by
  calc ∑ i, ∑ a, x i * X i a * y a
      = ∑ i, ∑ a, ∑ k, x i * (p k * v k i * w k a) * y a := by
        simp only [hX, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ a, x i * (p k * v k i * w k a) * y a :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ a, x i * (p k * v k i * w k a) * y a := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        conv_rhs => rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring

lemma orth_norm (n K : ℕ) (v : Fin K → Fin n → ℝ)
    (h1 : ∀ k l, ∑ i, v k i * v l i = if k = l then 1 else 0) (c : Fin K → ℝ) :
    ∑ i, (∑ k, v k i * c k) ^ 2 = ∑ k, c k ^ 2 := by
  calc ∑ i, (∑ k, v k i * c k) ^ 2 = ∑ i, ∑ k, ∑ l, c k * c l * (v k i * v l i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
    _ = ∑ k, ∑ l, c k * c l * ∑ i, v k i * v l i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ k, c k ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

lemma bessel (K m : ℕ) (w : Fin K → Fin m → ℝ) (d : Fin K → ℝ)
    (hw : ∀ k l, ∑ a, w k a * w l a = if k = l then d k else 0) (y : Fin m → ℝ) :
    ∑ k, (∑ a, w k a * y a) ^ 2 / d k ≤ ∑ a, y a ^ 2 := by
  set b : Fin K → ℝ := fun k => ∑ a, w k a * y a with hb
  set c : Fin K → ℝ := fun k => b k / d k with hc
  have hz : 0 ≤ ∑ a, (y a - ∑ k, c k * w k a) ^ 2 :=
    Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have expand : ∑ a, (y a - ∑ k, c k * w k a) ^ 2
      = ∑ a, y a ^ 2 - 2 * ∑ k, c k * b k + ∑ k, ∑ l, c k * c l * ∑ a, w k a * w l a := by
    have e1 : ∀ a, (y a - ∑ k, c k * w k a) ^ 2 = y a ^ 2 - 2 * ∑ k, c k * (w k a * y a)
        + ∑ k, ∑ l, c k * c l * (w k a * w l a) := by
      intro a
      have q1 : y a * ∑ k, c k * w k a = ∑ k, c k * (w k a * y a) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      have q2 : (∑ k, c k * w k a) * (∑ k, c k * w k a) = ∑ k, ∑ l, c k * c l * (w k a * w l a) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
      rw [← q1, ← q2]; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hb, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
  have key : ∀ k, ∑ l, c k * c l * ∑ a, w k a * w l a = b k ^ 2 / d k := by
    intro k
    simp only [hw, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc]
    rcases eq_or_ne (d k) 0 with h | h
    · rw [h]; simp
    · field_simp
  have key2 : ∀ k, c k * b k = b k ^ 2 / d k := by
    intro k; simp only [hc]; ring
  simp only [key, key2] at expand
  rw [expand] at hz
  have : ∑ k, (∑ a, w k a * y a) ^ 2 / d k = ∑ k, b k ^ 2 / d k := rfl
  rw [this]; linarith

lemma trace_bound (K m : ℕ) (V : Fin m → Fin m → ℝ) (hV : ∀ a b, V a b = V b a)
    (hpsd : ∀ y : Fin m → ℝ, 0 ≤ ∑ a, ∑ b, y a * V a b * y b)
    (g : Fin K → Fin m → ℝ) (d : Fin K → ℝ)
    (hg : ∀ k l, ∑ a, g k a * g l a = if k = l then d k else 0) (hd1 : ∀ k, d k ≤ 1) :
    ∑ k, ∑ a, ∑ b, g k a * V a b * g k b ≤ ∑ a, V a a := by
  obtain ⟨e, lam, h1, h2, h3⟩ := spec m V hV
  have hVd : ∀ a b, V a b = ∑ l, lam l * e l a * e l b := by
    intro a b
    calc V a b = ∑ c, V a c * (if c = b then 1 else 0) := by simp
     _ = ∑ c, V a c * ∑ l, e l c * e l b := by simp only [h2]
     _ = ∑ l, (∑ c, V a c * e l c) * e l b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun c _ => by ring))
     _ = ∑ l, lam l * e l a * e l b := by simp only [h3]
  have hq : ∀ y : Fin m → ℝ, ∑ a, ∑ b, y a * V a b * y b
      = ∑ l, lam l * (∑ a, e l a * y a) * (∑ b, e l b * y b) :=
    fun y => bilin m m m V lam e e hVd y y
  have hlam : ∀ l, 0 ≤ lam l := by
    intro l
    have := hpsd (e l)
    rw [hq] at this
    simpa [h1] using this
  have htr : ∑ a, V a a = ∑ l, lam l := by
    simp only [hVd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have := h1 l l
    simp only [if_true] at this
    calc ∑ a, lam l * e l a * e l a = lam l * ∑ a, e l a * e l a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = lam l := by rw [this, mul_one]
  have hdn : ∀ k, 0 ≤ d k := by
    intro k
    have := hg k k
    simp only [if_true] at this
    rw [← this]; exact Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
  have hLHS : ∑ k, ∑ a, ∑ b, g k a * V a b * g k b
      = ∑ l, lam l * ∑ k, (∑ a, e l a * g k a) ^ 2 := by
    simp only [hq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hLHS, htr]
  refine Finset.sum_le_sum (fun l _ => ?_)
  have hb := bessel K m g d hg (e l)
  have he : ∑ a, e l a ^ 2 = 1 := by
    have := h1 l l
    simp only [if_true] at this
    rw [← this]; exact Finset.sum_congr rfl (fun a _ => by ring)
  have hterm : ∀ k, (∑ a, e l a * g k a) ^ 2 ≤ (∑ a, g k a * e l a) ^ 2 / d k := by
    intro k
    have hc : ∑ a, e l a * g k a = ∑ a, g k a * e l a :=
      Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    rw [hc]
    rcases eq_or_lt_of_le (hdn k) with h | h
    · have hz := zero_of_sq m (g k) (by have := hg k k; simp only [if_true] at this; rw [this, ← h])
      simp [hz]
    · exact le_div_self (sq_nonneg _) h (hd1 k)
  have : ∑ k, (∑ a, e l a * g k a) ^ 2 ≤ 1 :=
    le_trans (Finset.sum_le_sum (fun k _ => hterm k)) (he ▸ hb)
  nlinarith [hlam l]

open OMA.S_mo_251568 in
lemma dirB (n m : ℕ) (X : Mat n m) (U : Mat n n) (V : Mat m m) (t : ℝ)
    (hP : blockPSD n m X U V)
    (htr : ∑ i, U i i + ∑ j, V j j ≤ 2 * t) : nuclearLe n m X t := by
  obtain ⟨hU, hV, hq⟩ := hP
  intro B hB
  obtain ⟨v, w, d, h1, h2, hw, hB'⟩ := svd n m B
  have hBw : ∀ k i, ∑ a, B i a * w k a = v k i * d k := by
    intro k i
    simp only [hB', Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ l, ∑ a, v l i * w l a * w k a = ∑ l, v l i * ∑ a, w l a * w k a := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = v k i * d k := by
          simp only [hw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hd1 : ∀ k, d k ≤ 1 := by
    intro k
    have h := hB (w k)
    simp only [hBw] at h
    have e1 : ∑ i, (v k i * d k) ^ 2 = d k ^ 2 := by
      have := h1 k k; simp only [if_true] at this
      calc ∑ i, (v k i * d k) ^ 2 = d k ^ 2 * ∑ i, v k i * v k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = d k ^ 2 := by rw [this, mul_one]
    have e2 : ∑ a, w k a ^ 2 = d k := by
      have := hw k k; simp only [if_true] at this
      rw [← this]; exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [e1, e2] at h
    nlinarith
  have hmain : ∑ i, ∑ a, X i a * B i a = ∑ k, ∑ i, ∑ a, v k i * X i a * w k a := by
    calc ∑ i, ∑ a, X i a * B i a = ∑ i, ∑ a, ∑ k, v k i * X i a * w k a := by
          simp only [hB', Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun a _ => Finset.sum_congr rfl (fun k _ => by ring)))
      _ = ∑ i, ∑ k, ∑ a, v k i * X i a * w k a :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hk : ∀ k, 2 * ∑ i, ∑ a, v k i * X i a * w k a ≤
      ∑ i, ∑ j, v k i * U i j * v k j + ∑ a, ∑ b, w k a * V a b * w k b := by
    intro k
    have := hq (v k) (fun a => - w k a)
    simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at this
    linarith
  have hUtr : ∑ k, ∑ i, ∑ j, v k i * U i j * v k j = ∑ i, U i i := by
    calc ∑ k, ∑ i, ∑ j, v k i * U i j * v k j = ∑ i, ∑ j, U i j * ∑ k, v k i * v k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hVpsd : ∀ y : Fin m → ℝ, 0 ≤ ∑ a, ∑ b, y a * V a b * y b := by
    intro y
    have := hq (fun _ => 0) y
    simpa using this
  have hVtr := trace_bound n m V hV hVpsd w d hw hd1
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hUtr] at hsum
  rw [hmain]
  linarith

open OMA.S_mo_251568 in
lemma dirA (n m : ℕ) (X : Mat n m) (t : ℝ) (hN : nuclearLe n m X t) :
    ∃ (U : Mat n n) (V : Mat m m), blockPSD n m X U V ∧
      ∑ i, U i i + ∑ j, V j j ≤ 2 * t := by
  obtain ⟨v, w, d, h1, h2, hw, hX⟩ := svd n m X
  have hdn : ∀ k, 0 ≤ d k := by
    intro k
    have := hw k k
    simp only [if_true] at this
    rw [← this]; exact Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
  set σ : Fin n → ℝ := fun k => Real.sqrt (d k) with hσ
  have hσσ : ∀ k, σ k * σ k = d k := fun k => Real.mul_self_sqrt (hdn k)
  have hσn : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hdσ : ∀ k, (σ k)⁻¹ * d k = σ k := by
    intro k
    rcases eq_or_lt_of_le (hσn k) with h | h
    · rw [← h]; simp
    · rw [← hσσ k]; field_simp
  have hw0 : ∀ k, σ k = 0 → ∀ a, w k a = 0 := by
    intro k hk
    apply zero_of_sq
    have := hw k k; simp only [if_true] at this
    rw [this, ← hσσ k, hk, mul_zero]
  have hX1 : ∀ i a, X i a = ∑ k, (1:ℝ) * v k i * w k a := by
    intro i a; rw [hX]; simp
  refine ⟨fun i j => ∑ k, σ k * v k i * v k j, fun a b => ∑ k, (σ k)⁻¹ * w k a * w k b,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro i j; exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro x y
    rw [bilin n n n _ σ v v (fun i j => rfl) x x, bilin n m n X (fun _ => 1) v w hX1 x y,
      bilin m m n _ (fun k => (σ k)⁻¹) w w (fun i j => rfl) y y, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg (fun k _ => ?_)
    set A := ∑ i, v k i * x i
    set C := ∑ a, w k a * y a with hC
    rcases eq_or_lt_of_le (hσn k) with h | h
    · have : C = 0 := by
        rw [hC]; simp [hw0 k h.symm]
      rw [this, ← h]; simp
    · have : σ k * A * A + 2 * (1 * A * C) + (σ k)⁻¹ * C * C = (σ k * A + C) ^ 2 / σ k := by
        field_simp; ring
      rw [this]; positivity
  · -- traces
    have hsum : ∑ k, σ k ≤ t := by
      have hc := hN (fun i a => ∑ k, (σ k)⁻¹ * v k i * w k a) ?_
      · have e : ∑ i, ∑ a, X i a * (∑ k, (σ k)⁻¹ * v k i * w k a) = ∑ k, σ k := by
          calc ∑ i, ∑ a, X i a * (∑ k, (σ k)⁻¹ * v k i * w k a)
              = ∑ i, ∑ a, ∑ k, (σ k)⁻¹ * (v k i * X i a * w k a) := by
                simp only [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
                  (fun a _ => Finset.sum_congr rfl (fun k _ => by ring)))
            _ = ∑ i, ∑ k, ∑ a, (σ k)⁻¹ * (v k i * X i a * w k a) :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ k, ∑ i, ∑ a, (σ k)⁻¹ * (v k i * X i a * w k a) := Finset.sum_comm
            _ = ∑ k, (σ k)⁻¹ * ∑ i, ∑ a, v k i * X i a * w k a := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                simp only [Finset.mul_sum]
            _ = ∑ k, σ k := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [bilin n m n X (fun _ => 1) v w hX1 (v k) (w k)]
                simp only [h1, hw, one_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, if_true]
                exact hdσ k
        linarith
      · intro y
        have hin : ∀ i, ∑ a, (∑ k, (σ k)⁻¹ * v k i * w k a) * y a
            = ∑ k, v k i * ((σ k)⁻¹ * ∑ a, w k a * y a) := by
          intro i
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a _ => by ring))
        simp only [hin]
        rw [orth_norm n n v h1]
        have hb := bessel n m w d hw y
        have : ∀ k, ((σ k)⁻¹ * ∑ a, w k a * y a) ^ 2 = (∑ a, w k a * y a) ^ 2 / d k := by
          intro k
          rw [← hσσ k, mul_pow, inv_pow, sq (σ k)]
          ring
        simp only [this]
        exact hb
    have tU : ∑ i, ∑ k, σ k * v k i * v k i = ∑ k, σ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have := h1 k k; simp only [if_true] at this
      calc ∑ i, σ k * v k i * v k i = σ k * ∑ i, v k i * v k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = σ k := by rw [this, mul_one]
    have tV : ∑ a, ∑ k, (σ k)⁻¹ * w k a * w k a = ∑ k, σ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have := hw k k; simp only [if_true] at this
      calc ∑ a, (σ k)⁻¹ * w k a * w k a = (σ k)⁻¹ * ∑ a, w k a * w k a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = σ k := by rw [this, hdσ k]
    show ∑ i, ∑ k, σ k * v k i * v k i + ∑ a, ∑ k, (σ k)⁻¹ * w k a * w k a ≤ 2 * t
    rw [tU, tV]; linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  intro n m s t _
  constructor
  · rintro ⟨X, hm, hN⟩
    obtain ⟨U, V, hP, htr⟩ := OMA.Aux.dirA n m X t hN
    exact ⟨X, U, V, hm, hP, htr⟩
  · rintro ⟨X, U, V, hm, hP, htr⟩
    exact ⟨X, hm, OMA.Aux.dirB n m X U V t hP htr⟩
