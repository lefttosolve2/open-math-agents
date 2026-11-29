import OMAStatements.S_oeis_a232441
import Mathlib

/-!
# Proof of oeis-a232441 (Jeffery half-trace identity for the path graph)

For `n >= 3` and `k >= 0`, `cosineSum n k = closedCount (n - 1) k / 2`.
We diagonalize the adjacency matrix of `pathGraph (n - 1)` explicitly via its sine
eigenvectors `sin ((j + 1) * (r + 1) * pi / n)` and eigenvalues `2 * cos ((j + 1) * pi / n)`.
-/

namespace OMA.OeisA232441Proof

open Finset SimpleGraph Real Matrix

noncomputable section

private lemma trig_sum_cos {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : ¬ (2 * (n : ℤ)) ∣ m) :
    ∑ r ∈ Finset.range n, Real.cos ((m : ℝ) * (r : ℝ) * π / n) = if Even m then 0 else 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set a : ℝ := (m : ℝ) * π / n
  have ha : ∀ k : ℤ, a ≠ k * (2 * π) := by
    intro k hk
    apply hm
    have h1 : (m : ℝ) = (2 * (n : ℝ)) * (k : ℝ) := by
      have h2 : a * n = k * (2 * π) * n := congrArg (· * (n : ℝ)) hk
      have h3 : (m : ℝ) * π = ((2 * (n : ℝ)) * (k : ℝ)) * π := by
        calc
          (m : ℝ) * π = a * n := by simp [a, hn0]
          _ = k * (2 * π) * n := h2
          _ = ((2 * (n : ℝ)) * (k : ℝ)) * π := by ring
      exact mul_right_cancel₀ Real.pi_ne_zero h3
    have h2 : m = (2 * (n : ℤ)) * k := by exact_mod_cast h1
    exact ⟨k, h2⟩
  have hsum := Real.sum_cos n ha 0
  have hterm : ∑ i ∈ Finset.range n, Real.cos (a * (i : ℝ) + 0) =
      ∑ r ∈ Finset.range n, Real.cos ((m : ℝ) * (r : ℝ) * π / n) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [a]
    ring_nf
  rw [hterm] at hsum
  rw [hsum]
  have hna : (n : ℝ) * a / 2 = (m : ℝ) * π / 2 := by
    simp only [a]
    field_simp
  have hn1a : ((n : ℝ) - 1) * a / 2 + 0 = (m : ℝ) * π / 2 - a / 2 := by
    simp only [a]
    field_simp
    ring
  rw [hna, hn1a]
  rcases m.even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hev : Even (t + t) := ⟨t, rfl⟩
    rw [if_pos hev]
    have hs : Real.sin (((t + t : ℤ) : ℝ) * π / 2) = 0 := by
      rw [show ((t + t : ℤ) : ℝ) * π / 2 = (t : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi t
    rw [hs, zero_mul, zero_div]
  · have hodd : ¬ Even (2 * t + 1) := by
      rintro ⟨u, hu⟩
      omega
    rw [if_neg hodd]
    have hsin_ne : Real.sin (a / 2) ≠ 0 := by
      refine Real.sin_ne_zero_iff.mpr fun k hk => ?_
      exact ha k (by linarith)
    have hs1 : Real.sin (((2 * t + 1 : ℤ) : ℝ) * π / 2) = (-1 : ℝ) ^ t := by
      rw [show ((2 * t + 1 : ℤ) : ℝ) * π / 2 = π / 2 + (t : ℝ) * π by push_cast; ring]
      rw [Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    have hc1 : Real.cos (((2 * t + 1 : ℤ) : ℝ) * π / 2 - a / 2) = (-1 : ℝ) ^ t * Real.sin (a / 2) := by
      rw [show ((2 * t + 1 : ℤ) : ℝ) * π / 2 - a / 2 = (π / 2 - a / 2) + (t : ℝ) * π by
        push_cast; ring]
      rw [Real.cos_add_int_mul_pi, Real.cos_pi_div_two_sub]
    rw [hs1, hc1]
    have hsq : (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t * Real.sin (a / 2)) = Real.sin (a / 2) := by
      calc
        (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t * Real.sin (a / 2))
            = (((-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t)) * Real.sin (a / 2) := by ring
        _ = ((-1 : ℝ) * (-1 : ℝ)) ^ t * Real.sin (a / 2) := by rw [← mul_zpow]
        _ = 1 * Real.sin (a / 2) := by norm_num
        _ = Real.sin (a / 2) := one_mul _
    rw [hsq, div_self hsin_ne]

private def Umat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r j => Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1))

private def Vmat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j r => (2 / ((d : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1))

private def eigLam (d : ℕ) (j : Fin d) : ℝ :=
  2 * Real.cos (((j : ℝ) + 1) * π / (d + 1))

private lemma Vmat_mul_Umat (d : ℕ) : Vmat d * Umat d = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Vmat, Umat, Matrix.of_apply, Matrix.one_apply]
  have hd0 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hmul :
      ∑ r : Fin d,
          (2 / ((d : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) *
            Real.sin (((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) =
        (1 / ((d : ℝ) + 1)) *
          ∑ r : Fin d,
            (Real.cos ((((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1)) -
              Real.cos ((((j : ℤ) + (j' : ℤ) + 2 : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have htrig :
        2 * Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) *
            Real.sin (((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) =
          Real.cos ((((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1)) -
            Real.cos ((((j : ℤ) + (j' : ℤ) + 2 : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1)) := by
      have ha1 : (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1) =
          ((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1) -
            ((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1) := by
        push_cast; ring
      have hb1 : (((j : ℤ) + (j' : ℤ) + 2 : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1) =
          ((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1) +
            ((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1) := by
        push_cast; ring
      rw [ha1, hb1, Real.cos_sub, Real.cos_add]
      ring
    calc
      (2 / ((d : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) *
          Real.sin (((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1))
          = (1 / ((d : ℝ) + 1)) *
              (2 * Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) *
                Real.sin (((j' : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1))) := by ring
      _ = (1 / ((d : ℝ) + 1)) *
            (Real.cos ((((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1)) -
              Real.cos ((((j : ℤ) + (j' : ℤ) + 2 : ℤ) : ℝ) * ((r : ℝ) + 1) * π / (d + 1))) := by
          rw [htrig]
  rw [hmul]
  set a : ℤ := (j : ℤ) - (j' : ℤ)
  set b : ℤ := (j : ℤ) + (j' : ℤ) + 2
  have hsum_eq :
      ∑ r : Fin d,
          (Real.cos ((a : ℝ) * ((r : ℝ) + 1) * π / (d + 1)) -
            Real.cos ((b : ℝ) * ((r : ℝ) + 1) * π / (d + 1))) =
        (∑ r ∈ Finset.range (d + 1), Real.cos ((a : ℝ) * (r : ℝ) * π / (d + 1))) -
          ∑ r ∈ Finset.range (d + 1), Real.cos ((b : ℝ) * (r : ℝ) * π / (d + 1)) := by
    rw [← Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range fun x : ℕ =>
        Real.cos ((a : ℝ) * ((x : ℝ) + 1) * π / (d + 1)) -
          Real.cos ((b : ℝ) * ((x : ℝ) + 1) * π / (d + 1))]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, sub_self, add_zero]
    refine Finset.sum_congr rfl fun r _ => by push_cast; rfl
  rw [hsum_eq]
  have hb_dvd : ¬ (2 * ((d + 1 : ℕ) : ℤ)) ∣ b := by
    intro ⟨q, hq⟩
    have hbl : 2 ≤ b := by omega
    have hbu : b < 2 * ((d + 1 : ℕ) : ℤ) := by
      have hj := j.isLt
      have hj' := j'.isLt
      omega
    have hq0 : q ≤ 0 ∨ 1 ≤ q := by omega
    rcases hq0 with hq0 | hq1
    · nlinarith
    · nlinarith
  have hSb := trig_sum_cos (n := d + 1) (by omega) hb_dvd
  have hd_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hd_cast] at hSb
  by_cases hij : j = j'
  · subst hij
    have ha0 : a = 0 := by simp [a]
    have hSa : ∑ r ∈ Finset.range (d + 1), Real.cos ((a : ℝ) * (r : ℝ) * π / (d + 1)) = (d : ℝ) + 1 := by
      simp [ha0, hd_cast]
    have hbeven : Even b := ⟨(j : ℤ) + 1, by simp [b]; ring⟩
    rw [hSb, if_pos hbeven, hSa, sub_zero, if_pos rfl]
    field_simp [hd0]
  · have ha_ne : a ≠ 0 := by
      intro h0
      apply hij
      ext
      omega
    have ha_dvd : ¬ (2 * ((d + 1 : ℕ) : ℤ)) ∣ a := by
      intro ⟨q, hq⟩
      have hal : -(2 * ((d + 1 : ℕ) : ℤ)) < a := by
        have hj := j.isLt
        have hj' := j'.isLt
        omega
      have hau : a < 2 * ((d + 1 : ℕ) : ℤ) := by
        have hj := j.isLt
        have hj' := j'.isLt
        omega
      have hq0 : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
      rcases hq0 with hqm | rfl | hqp
      · nlinarith
      · simp at hq; exact ha_ne hq
      · nlinarith
    have hSa := trig_sum_cos (n := d + 1) (by omega) ha_dvd
    rw [hd_cast] at hSa
    have hab_even : Even a ↔ Even b := by
      have hdiff : b = a + 2 * ((j' : ℤ) + 1) := by simp [a, b]; ring
      rw [hdiff]
      constructor
      · intro ⟨u, hu⟩
        exact ⟨u + ((j' : ℤ) + 1), by omega⟩
      · intro ⟨u, hu⟩
        exact ⟨u - ((j' : ℤ) + 1), by omega⟩
    rw [hSa, hSb]
    by_cases hb : Even b
    · have ha' : Even a := hab_even.mpr hb
      rw [if_pos ha', if_pos hb, sub_self, mul_zero, if_neg hij]
    · have ha' : ¬ Even a := mt hab_even.mp hb
      rw [if_neg ha', if_neg hb, sub_self, mul_zero, if_neg hij]

private lemma adj_mul_Umat (d : ℕ) :
    letI := Classical.decRel (pathGraph d).Adj
    (pathGraph d).adjMatrix ℝ * Umat d = Umat d * Matrix.diagonal (eigLam d) := by
  classical
  ext r j
  rw [SimpleGraph.adjMatrix_mul_apply, Matrix.mul_diagonal]
  simp only [Umat, Matrix.of_apply, eigLam]
  set θ : ℝ := ((j : ℝ) + 1) * π / (d + 1)
  have hnb :
      ∑ s ∈ (pathGraph d).neighborFinset r, Real.sin (((s : ℝ) + 1) * θ) =
        (∑ s : Fin d, if s.val + 1 = r.val then Real.sin (((s : ℝ) + 1) * θ) else 0) +
          ∑ s : Fin d, if r.val + 1 = s.val then Real.sin (((s : ℝ) + 1) * θ) else 0 := by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [SimpleGraph.pathGraph_adj]
    by_cases h1 : r.val + 1 = s.val <;> by_cases h2 : s.val + 1 = r.val
    · omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hleft :
      (∑ s : Fin d, if s.val + 1 = r.val then Real.sin (((s : ℝ) + 1) * θ) else 0) =
        Real.sin ((r : ℝ) * θ) := by
    by_cases hr : 0 < r.val
    · let s0 : Fin d := ⟨r.val - 1, by omega⟩
      have hs0 : s0.val + 1 = r.val := by simp [s0]; omega
      rw [Finset.sum_eq_single s0]
      · rw [if_pos hs0]
        dsimp only [s0]
        rw [Nat.cast_sub (by omega : 1 ≤ r.val)]
        ring_nf
      · intro s _ hsne
        have hne : ¬ (s.val + 1 = r.val) := by
          intro h
          apply hsne
          ext
          omega
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hr0 : r.val = 0 := by omega
      simp [hr0]
  have hright :
      (∑ s : Fin d, if r.val + 1 = s.val then Real.sin (((s : ℝ) + 1) * θ) else 0) =
        Real.sin (((r : ℝ) + 2) * θ) := by
    by_cases hr : r.val + 1 < d
    · let s1 : Fin d := ⟨r.val + 1, hr⟩
      have hs1 : r.val + 1 = s1.val := rfl
      rw [Finset.sum_eq_single s1]
      · rw [if_pos hs1]
        dsimp only [s1]
        push_cast
        ring_nf
      · intro s _ hsne
        have hne : ¬ (r.val + 1 = s.val) := by
          intro h
          apply hsne
          ext
          exact h.symm
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hrd : r.val + 1 = d := by omega
      have hzero : ∀ s : Fin d, ¬ (r.val + 1 = s.val) := by
        intro s
        have := s.isLt
        omega
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
      have hpi : (((r : ℝ) + 2) * θ) = ((j.val + 1 : ℕ) : ℝ) * π := by
        have hd_eq : (r : ℝ) + 2 = (d : ℝ) + 1 := by
          have : (r : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hrd
          linarith
        simp only [θ, hd_eq]
        have hd0 : (d : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hd0]
      rw [hpi, Real.sin_nat_mul_pi]
  have hcomb :
      Real.sin ((r : ℝ) * θ) + Real.sin (((r : ℝ) + 2) * θ) =
        Real.sin (((r : ℝ) + 1) * θ) * (2 * Real.cos θ) := by
    rw [show (r : ℝ) * θ = ((r : ℝ) + 1) * θ - θ by ring,
      show ((r : ℝ) + 2) * θ = ((r : ℝ) + 1) * θ + θ by ring,
      Real.sin_sub, Real.sin_add]
    ring
  calc
    ∑ s ∈ (pathGraph d).neighborFinset r,
        Real.sin (((j : ℝ) + 1) * ((s : ℝ) + 1) * π / (d + 1))
        = ∑ s ∈ (pathGraph d).neighborFinset r, Real.sin (((s : ℝ) + 1) * θ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [θ]
          ring_nf
    _ = Real.sin ((r : ℝ) * θ) + Real.sin (((r : ℝ) + 2) * θ) := by
          rw [hnb, hleft, hright]
    _ = Real.sin (((r : ℝ) + 1) * θ) * (2 * Real.cos θ) := hcomb
    _ = Real.sin (((j : ℝ) + 1) * ((r : ℝ) + 1) * π / (d + 1)) * (2 * Real.cos θ) := by
          simp only [θ]
          ring_nf

private lemma trace_adj_pow (d m : ℕ) :
    letI := Classical.decRel (pathGraph d).Adj
    Matrix.trace ((pathGraph d).adjMatrix ℝ ^ m) = ∑ j : Fin d, (eigLam d j) ^ m := by
  classical
  set A := (pathGraph d).adjMatrix ℝ
  set U := Umat d
  set V := Vmat d
  set D := Matrix.diagonal (eigLam d)
  have hVU : V * U = 1 := Vmat_mul_Umat d
  have hUV : U * V = 1 := _root_.mul_eq_one_comm.mp hVU
  have hAU : A * U = U * D := adj_mul_Umat d
  have hA : A = U * D * V := by
    calc
      A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (U * V) := by rw [hUV]
      _ = (A * U) * V := (Matrix.mul_assoc A U V).symm
      _ = U * D * V := by rw [hAU]
  have hpow : ∀ t : ℕ, A ^ t = U * D ^ t * V := by
    intro t
    induction t with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, hUV]
    | succ t ih =>
      calc
        A ^ (t + 1) = A ^ t * A := pow_succ A t
        _ = (U * D ^ t * V) * (U * D * V) := by rw [ih, hA]
        _ = U * D ^ t * (V * U) * D * V := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ t * D) * V := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D ^ (t + 1) * V := by rw [← pow_succ D t]
  rw [hpow m, Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc V U, hVU,
    Matrix.one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private lemma two_dvd_closedCount_of_pos (d k : ℕ) (hk : 1 ≤ k) :
    2 ∣ OMA.S_oeis_a232441.closedCount d k := by
  classical
  set A : Matrix (Fin d) (Fin d) ℕ := (pathGraph d).adjMatrix ℕ
  set P0 : Matrix (Fin d) (Fin d) ℕ := Matrix.diagonal fun i : Fin d => if Even i.val then 1 else 0
  set P1 : Matrix (Fin d) (Fin d) ℕ := Matrix.diagonal fun i : Fin d => if ¬ Even i.val then 1 else 0
  have hP01 : P0 + P1 = 1 := by
    ext i j
    simp only [P0, P1, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h : Even i.val <;> simp [h]
    · simp [hij]
  have hPA : P0 * A = A * P1 := by
    ext i j
    simp only [P0, P1, A, Matrix.diagonal_mul, Matrix.mul_diagonal, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj]
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have hpar : Even i.val ↔ ¬ Even j.val := by
        simp only [Nat.even_iff]
        omega
      simp only [hadj, ↓reduceIte, mul_one, one_mul, hpar]
    · simp [hadj]
  have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
  have htrace_eq : Matrix.trace (P0 * A ^ (2 * k)) = Matrix.trace (P1 * A ^ (2 * k)) := by
    calc
      Matrix.trace (P0 * A ^ (2 * k))
          = Matrix.trace (P0 * (A * A ^ (2 * k - 1))) := by conv_lhs => rw [hk1, pow_succ']
      _ = Matrix.trace ((P0 * A) * A ^ (2 * k - 1)) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace ((A * P1) * A ^ (2 * k - 1)) := by rw [hPA]
      _ = Matrix.trace (A * (P1 * A ^ (2 * k - 1))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((P1 * A ^ (2 * k - 1)) * A) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (P1 * (A ^ (2 * k - 1) * A)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (P1 * A ^ (2 * k)) := by conv_rhs => rw [hk1, pow_succ]
  have htrace_two : Matrix.trace (A ^ (2 * k)) = 2 * Matrix.trace (P0 * A ^ (2 * k)) := by
    calc
      Matrix.trace (A ^ (2 * k))
          = Matrix.trace ((P0 + P1) * A ^ (2 * k)) := by rw [hP01, Matrix.one_mul]
      _ = Matrix.trace (P0 * A ^ (2 * k)) + Matrix.trace (P1 * A ^ (2 * k)) := by
          rw [Matrix.add_mul, Matrix.trace_add]
      _ = 2 * Matrix.trace (P0 * A ^ (2 * k)) := by rw [htrace_eq]; omega
  have hclosed_eq : OMA.S_oeis_a232441.closedCount d k = Matrix.trace (A ^ (2 * k)) := by
    unfold OMA.S_oeis_a232441.closedCount
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hclosed_eq, htrace_two]
  exact ⟨Matrix.trace (P0 * A ^ (2 * k)), rfl⟩

private lemma closedCount_cast_eq_trace (d k : ℕ) :
    letI := Classical.decRel (pathGraph d).Adj
    (OMA.S_oeis_a232441.closedCount d k : ℝ) = Matrix.trace ((pathGraph d).adjMatrix ℝ ^ (2 * k)) := by
  classical
  unfold OMA.S_oeis_a232441.closedCount
  rw [Nat.cast_sum]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.card_eq_fintype_card]
  exact congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (Equiv.refl _))

private lemma sum_eigLam_eq_two_mul_cosineSum (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    ∑ j : Fin (n - 1), (eigLam (n - 1) j) ^ (2 * k) =
      2 * OMA.S_oeis_a232441.cosineSum n k := by
  set d := n - 1
  have hnd : n = d + 1 := by omega
  let f : ℕ → ℝ := fun j => (2 * Real.cos (((j : ℝ) + 1) * π / n)) ^ (2 * k)
  have hf_eq : ∀ j : Fin d, (eigLam d j) ^ (2 * k) = f j.val := fun j => by
    simp only [eigLam, f, hnd, Nat.cast_add, Nat.cast_one]
  simp_rw [hf_eq, Fin.sum_univ_eq_sum_range]
  have hsym : ∀ j < d, f (d - 1 - j) = f j := by
    intro j hj
    dsimp only [f]
    have hc : (((d - 1 - j : ℕ) : ℝ) + 1) * π / n = π - (((j : ℝ) + 1) * π / n) := by
      have hcast : (((d - 1 - j : ℕ) : ℝ) + 1) = (n : ℝ) - ((j : ℝ) + 1) := by
        have h1 : d - 1 - j + 1 = n - (j + 1) := by omega
        have h2 : j + 1 ≤ n := by omega
        calc
          (((d - 1 - j : ℕ) : ℝ) + 1) = ((d - 1 - j + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ = ((n - (j + 1) : ℕ) : ℝ) := by rw [h1]
          _ = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := Nat.cast_sub h2
          _ = (n : ℝ) - ((j : ℝ) + 1) := by push_cast; rfl
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [hcast]
      field_simp [hn0]
    rw [hc, Real.cos_pi_sub, mul_neg, (even_two_mul k).neg_pow]
  set m := n - n / 2 - 1
  have hcos_def : OMA.S_oeis_a232441.cosineSum n k = ∑ j ∈ Finset.range m, f j := by
    unfold OMA.S_oeis_a232441.cosineSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [mul_pow]
  rw [hcos_def]
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hm : m = t - 1 := by simp only [m]; omega
    have hd : d = (t - 1) + 1 + (t - 1) := by simp only [d]; omega
    have hm_mid : f (t - 1) = 0 := by
      dsimp only [f]
      have hpi : (((t - 1 : ℕ) : ℝ) + 1) * π / ((t + t : ℕ) : ℝ) = π / 2 := by
        have ht1 : 1 ≤ t := by omega
        rw [show ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) by rw [Nat.cast_sub ht1]; ring]
        have ht0 : (t : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [ht0]
        ring
      rw [hpi, Real.cos_pi_div_two, mul_zero, zero_pow (by omega)]
    rw [hd, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    have hrefl : ∑ x ∈ Finset.range (t - 1), f ((t - 1) + 1 + x) =
        ∑ x ∈ Finset.range (t - 1), f x := by
      rw [← Finset.sum_range_reflect f (t - 1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hid : (t - 1) + 1 + x = d - 1 - (t - 1 - 1 - x) := by omega
      rw [hid, hsym _ (by omega)]
    rw [add_zero, hm_mid, add_zero, hrefl, hm]
    ring
  · have hm : m = t := by simp only [m]; omega
    have hd : d = t + t := by simp only [d]; omega
    rw [hd, Finset.sum_range_add]
    have hrefl : ∑ x ∈ Finset.range t, f (t + x) = ∑ x ∈ Finset.range t, f x := by
      rw [← Finset.sum_range_reflect f t]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hid : t + x = d - 1 - (t - 1 - x) := by omega
      rw [hid, hsym _ (by omega)]
    rw [hrefl, hm]
    ring

theorem main_proof : ∀ n k : ℕ, 3 ≤ n →
    OMA.S_oeis_a232441.cosineSum n k = ((OMA.S_oeis_a232441.closedCount (n - 1) k / 2 : ℕ) : ℝ) := by
  intro n k hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcos : OMA.S_oeis_a232441.cosineSum n 0 = ((n - n / 2 - 1 : ℕ) : ℝ) := by
      simp [OMA.S_oeis_a232441.cosineSum]
    have hcnt : OMA.S_oeis_a232441.closedCount (n - 1) 0 = n - 1 := by
      unfold OMA.S_oeis_a232441.closedCount
      have hcard : ∀ i : Fin (n - 1),
          Nat.card {w : (pathGraph (n - 1)).Walk i i // w.length = 2 * 0} = 1 := by
        intro i
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨?_⟩, ⟨⟨.nil, rfl⟩⟩⟩
        rintro ⟨w, hw⟩ ⟨w', hw'⟩
        (cases w <;> cases w' <;> simp at hw hw')
        rfl
      simp only [hcard, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hnat : (n - 1) / 2 = n - n / 2 - 1 := by omega
    rw [hcos, hcnt, hnat]
  · have hdvd : 2 ∣ OMA.S_oeis_a232441.closedCount (n - 1) k :=
      two_dvd_closedCount_of_pos (n - 1) k hk
    have hdiv_cast :
        ((OMA.S_oeis_a232441.closedCount (n - 1) k / 2 : ℕ) : ℝ) =
          (OMA.S_oeis_a232441.closedCount (n - 1) k : ℝ) / 2 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq]
      simp [Nat.mul_div_right q (by positivity : 0 < 2)]
    rw [hdiv_cast]
    have htr : (OMA.S_oeis_a232441.closedCount (n - 1) k : ℝ) =
        2 * OMA.S_oeis_a232441.cosineSum n k := by
      rw [closedCount_cast_eq_trace, trace_adj_pow, sum_eigLam_eq_two_mul_cosineSum n k hn hk]
    linarith

end

end OMA.OeisA232441Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a232441.main :=
  OMA.OeisA232441Proof.main_proof
