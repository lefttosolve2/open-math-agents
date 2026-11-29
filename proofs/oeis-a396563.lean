import OMAStatements.S_oeis_a396563
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Proof of Kurkov's multiple-sum formula for first-kind Stirling determinants (OEIS A396563)

We prove `original n k m = prediction n k m` for all `n k m : ℕ` in four steps:
1. Stirling orthogonality and a block-matrix Jacobi complementary minor identity reduce the
   `k × k` first-kind Stirling determinant `original n k m` to the `m × m` second-kind Stirling
   determinant `det (fun i j : Fin m => ((n + k + i + 1).stirlingSecond (n + j + 1) : ℚ))`.
2. The explicit inclusion-exclusion formula for `stirlingSecond` factors this `m × m` matrix as
   `A * B` where `A` is `m × (n + m)` with entries `(t + 1) ^ (n + k + i)` and `B` is
   `(n + m) × m` with entries `(-1) ^ (n + j - t) * (n + j).choose t / (n + j)!`.
3. The Cauchy-Binet formula expands `(A * B).det` over strictly increasing `f : Fin m → Fin (n + m)`.
4. Evaluating both minors via Vandermonde and falling-factorial (`descPochhammer`) determinants
   and reindexing via the bijection `Chain n m ≃ {f : Fin m → Fin (n + m) // StrictMono f}`
   matches `prediction n k m` term for term.
-/

namespace OMA.A396563Proof

open Finset Matrix Classical
open OMA.S_oeis_a396563

/-! ### Step 1: Stirling orthogonality and Jacobi complementary minor reduction -/

private lemma stirling_ortho (R C : ℕ) :
    ∑ p ∈ Finset.range (R + 1),
      (-1 : ℚ) ^ p * (R.stirlingFirst p : ℚ) * (p.stirlingSecond C : ℚ) =
      if R = C then (-1 : ℚ) ^ C else 0 := by
  induction R generalizing C with
  | zero =>
    cases C with
    | zero => simp
    | succ c => simp
  | succ r ih =>
    cases C with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [Nat.stirlingSecond_succ_zero]
    | succ c =>
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hsplit : ∀ p ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ (p + 1) * ((r + 1).stirlingFirst (p + 1) : ℚ) *
            ((p + 1).stirlingSecond (c + 1) : ℚ) =
          -((-1 : ℚ) ^ p * (r.stirlingFirst p : ℚ) * (p.stirlingSecond c : ℚ)) -
          (c + 1 : ℚ) * ((-1 : ℚ) ^ p * (r.stirlingFirst p : ℚ) * (p.stirlingSecond (c + 1) : ℚ)) +
          (r : ℚ) * ((-1 : ℚ) ^ (p + 1) * (r.stirlingFirst (p + 1) : ℚ) *
            ((p + 1).stirlingSecond (c + 1) : ℚ)) := by
        intro p _
        rw [Nat.stirlingFirst_succ_succ, Nat.stirlingSecond_succ_succ]
        push_cast
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [ih c, ih (c + 1)]
      have hshift :
          ∑ p ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ (p + 1) * (r.stirlingFirst (p + 1) : ℚ) *
              ((p + 1).stirlingSecond (c + 1) : ℚ) =
          if r = c + 1 then (-1 : ℚ) ^ (c + 1) else 0 := by
        have h1 := ih (c + 1)
        rw [Finset.sum_range_succ'] at h1
        simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero] at h1
        have hlast : (-1 : ℚ) ^ (r + 1) * (r.stirlingFirst (r + 1) : ℚ) *
            ((r + 1).stirlingSecond (c + 1) : ℚ) = 0 := by
          rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self r)]
          simp
        rw [Finset.sum_range_succ, hlast, add_zero, h1]
      rw [hshift]
      by_cases h1 : r = c
      · subst h1
        simp [pow_succ]
      · by_cases h2 : r = c + 1
        · subst h2
          simp
        · simp [h1, h2]

private lemma stirling_matrix_mul_eq_one (n N : ℕ) :
    (Matrix.of fun r c : Fin N => ((n + r.val + 1).stirlingFirst (n + c.val + 1) : ℚ)) *
    (Matrix.of fun r c : Fin N =>
      (-1 : ℚ) ^ r.val * (-1 : ℚ) ^ c.val * ((n + r.val + 1).stirlingSecond (n + c.val + 1) : ℚ)) =
    1 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hrew :
      ∑ x : Fin N, ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
        ((-1 : ℚ) ^ x.val * (-1 : ℚ) ^ c.val *
          ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ)) =
      (-1 : ℚ) ^ c.val * (-1 : ℚ) ^ (n + 1) *
        ∑ x : Fin N, (-1 : ℚ) ^ (n + x.val + 1) *
          ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
          ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hpow : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + x.val + 1) = (-1 : ℚ) ^ x.val := by
      have hidx : n + x.val + 1 = (n + 1) + x.val := by omega
      rw [hidx, pow_add (-1 : ℚ) (n + 1) x.val, ← mul_assoc, ← pow_two, ← pow_mul,
        mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
    calc ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
          ((-1 : ℚ) ^ x.val * (-1 : ℚ) ^ c.val *
            ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ))
        = (-1 : ℚ) ^ c.val * (-1 : ℚ) ^ x.val *
          ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
          ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ) := by ring
      _ = (-1 : ℚ) ^ c.val * ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + x.val + 1)) *
          ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
          ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ) := by rw [hpow]
      _ = (-1 : ℚ) ^ c.val * (-1 : ℚ) ^ (n + 1) *
          ((-1 : ℚ) ^ (n + x.val + 1) *
            ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
            ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ)) := by ring
  rw [hrew]
  have hsum_eq :
      ∑ x : Fin N, (-1 : ℚ) ^ (n + x.val + 1) *
        ((n + r.val + 1).stirlingFirst (n + x.val + 1) : ℚ) *
        ((n + x.val + 1).stirlingSecond (n + c.val + 1) : ℚ) =
      ∑ p ∈ Finset.range (n + r.val + 2), (-1 : ℚ) ^ p *
        ((n + r.val + 1).stirlingFirst p : ℚ) * (p.stirlingSecond (n + c.val + 1) : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => (-1 : ℚ) ^ (n + x + 1) *
      ((n + r.val + 1).stirlingFirst (n + x + 1) : ℚ) *
      ((n + x + 1).stirlingSecond (n + c.val + 1) : ℚ))]
    have h1 :
        ∑ x ∈ Finset.range N, (-1 : ℚ) ^ (n + x + 1) *
          ((n + r.val + 1).stirlingFirst (n + x + 1) : ℚ) *
          ((n + x + 1).stirlingSecond (n + c.val + 1) : ℚ) =
        ∑ x ∈ Finset.range (r.val + 1), (-1 : ℚ) ^ (n + x + 1) *
          ((n + r.val + 1).stirlingFirst (n + x + 1) : ℚ) *
          ((n + x + 1).stirlingSecond (n + c.val + 1) : ℚ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro x _ hxr
      rw [Finset.mem_range] at hxr
      rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]
      simp
    rw [h1]
    have h2 :
        ∑ p ∈ Finset.range (n + r.val + 2), (-1 : ℚ) ^ p *
          ((n + r.val + 1).stirlingFirst p : ℚ) * (p.stirlingSecond (n + c.val + 1) : ℚ) =
        ∑ p ∈ Finset.Ico (n + 1) (n + r.val + 2), (-1 : ℚ) ^ p *
          ((n + r.val + 1).stirlingFirst p : ℚ) * (p.stirlingSecond (n + c.val + 1) : ℚ) := by
      symm
      apply Finset.sum_subset (fun p hp => by
        rw [Finset.mem_Ico] at hp; rw [Finset.mem_range]; omega)
      intro p hp hnot
      rw [Finset.mem_range] at hp
      rw [Finset.mem_Ico] at hnot
      have hlt : p < n + c.val + 1 := by omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
      simp
    rw [h2]
    apply Finset.sum_nbij (fun x => n + x + 1)
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      omega
    · intro x _ y _ hxy
      dsimp at hxy
      omega
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_Ico] at hp
      exact ⟨p - (n + 1), by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
    · intro x _
      rfl
  rw [hsum_eq, stirling_ortho]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    have hidx : n + r.val + 1 = r.val + (n + 1) := by omega
    rw [hidx, pow_add (-1 : ℚ) r.val (n + 1)]
    calc (-1 : ℚ) ^ r.val * (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ r.val * (-1 : ℚ) ^ (n + 1))
        = ((-1 : ℚ) ^ r.val) ^ 2 * ((-1 : ℚ) ^ (n + 1)) ^ 2 := by ring
      _ = ((-1 : ℚ) ^ 2) ^ r.val * ((-1 : ℚ) ^ 2) ^ (n + 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm r.val 2, mul_comm (n + 1) 2, pow_mul, pow_mul]
      _ = 1 := by norm_num
  · simp [hrc]
    exact fun h => hrc (Fin.ext h)

private def blockSwapEquiv (m k : ℕ) : Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin k)).trans
    (finSumFinEquiv.trans (finCongr (add_comm k m))))

private lemma sign_blockSwapEquiv (m k : ℕ) :
    ((Equiv.Perm.sign (blockSwapEquiv m k) : ℤ) : ℚ) = (-1 : ℚ) ^ (m * k) := by
  let v : Fin (m + k) → ℚ := fun i => (i.val : ℚ)
  have hv_ne : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    have : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hj
    linarith
  have hdet_perm : (Matrix.vandermonde (v ∘ blockSwapEquiv m k)).det =
      ((Equiv.Perm.sign (blockSwapEquiv m k) : ℤ) : ℚ) * (Matrix.vandermonde v).det := by
    have hsub : Matrix.vandermonde (v ∘ blockSwapEquiv m k) =
        (Matrix.vandermonde v).submatrix (blockSwapEquiv m k) id := by
      ext i j
      simp [Matrix.vandermonde]
    rw [hsub, Matrix.det_permute]
  have hdet_calc : (Matrix.vandermonde (v ∘ blockSwapEquiv m k)).det =
      (-1 : ℚ) ^ (m * k) * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
    let σ := blockSwapEquiv m k
    have hσ_val : ∀ i : Fin (m + k),
        (σ i).val = if i.val < m then k + i.val else i.val - m := by
      intro i
      dsimp [σ, blockSwapEquiv]
      by_cases hi : i.val < m
      · have h1 : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_left]
        rw [h1]
        simp [finSumFinEquiv_apply_right, hi]
      · have h1 : finSumFinEquiv.symm i = Sum.inr ⟨i.val - m, by omega⟩ := by
          apply finSumFinEquiv.injective
          simp [finSumFinEquiv_apply_right, Fin.ext_iff]
          omega
        rw [h1]
        simp [finSumFinEquiv_apply_left, hi]
    have hprod_pair : ∀ (w : Fin (m + k) → ℚ),
        ∏ i : Fin (m + k), ∏ j ∈ Finset.Ioi i, (w j - w i) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin (m + k) × Fin (m + k) => p.1 < p.2),
          (w p.2 - w p.1) := by
      intro w
      rw [← Finset.prod_sigma (s := Finset.univ) (t := fun i : Fin (m + k) => Finset.Ioi i)
        (f := fun x => w x.2 - w x.1)]
      apply Finset.prod_nbij (fun x => (x.1, x.2))
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
        simp [hx]
      · intro x _ y _ hxy
        exact Sigma.ext (congrArg Prod.fst hxy) (heq_of_eq (congrArg Prod.snd hxy))
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
      · intro x _; rfl
    rw [hprod_pair (v ∘ σ), hprod_pair v]
    let S := Finset.univ.filter (fun p : Fin (m + k) × Fin (m + k) => p.1 < p.2)
    let f : Fin (m + k) × Fin (m + k) → Fin (m + k) × Fin (m + k) :=
      fun p => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
    have hf_mem : ∀ p ∈ S, f p ∈ S := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp [f]
      split_ifs with h
      · exact h
      · have hne : σ p.1 ≠ σ p.2 := fun heq => (ne_of_lt hp) (σ.injective heq)
        exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    have hf_inj : Set.InjOn f S := by
      intro p hp q hq hpq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      dsimp [f] at hpq
      split_ifs at hpq with h1 h2 h2
      · exact Prod.ext (σ.injective (congrArg Prod.fst hpq)) (σ.injective (congrArg Prod.snd hpq))
      · exfalso
        have h1' := σ.injective (congrArg Prod.fst hpq)
        have h2' := σ.injective (congrArg Prod.snd hpq)
        have : p.1 < p.2 := hp
        rw [h1', h2'] at this
        exact lt_asymm this hq
      · exfalso
        have h1' := σ.injective (congrArg Prod.fst hpq)
        have h2' := σ.injective (congrArg Prod.snd hpq)
        have : p.1 < p.2 := hp
        rw [h1', h2'] at this
        exact lt_asymm this hq
      · exact Prod.ext (σ.injective (congrArg Prod.snd hpq)) (σ.injective (congrArg Prod.fst hpq))
    have hf_bij : Set.BijOn f S S := by
      refine ⟨hf_mem, hf_inj, ?_⟩
      intro q hq
      have hq' := hq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      by_cases h : σ.symm q.1 < σ.symm q.2
      · refine ⟨(σ.symm q.1, σ.symm q.2), ?_, ?_⟩
        · simp [S, h]
        · dsimp [f]
          simp [hq']
      · have hlt : σ.symm q.2 < σ.symm q.1 := by
          have hne : σ.symm q.1 ≠ σ.symm q.2 := fun heq => (ne_of_lt hq') (σ.symm.injective heq)
          exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
        refine ⟨(σ.symm q.2, σ.symm q.1), ?_, ?_⟩
        · simp [S, hlt]
        · dsimp [f]
          have hnot : ¬ (q.2 < q.1) := not_lt_of_gt hq'
          simp [hnot]
    have hinv_count : (S.filter (fun p => ¬ (σ p.1 < σ p.2))).card = m * k := by
      have hfilt : S.filter (fun p => ¬ (σ p.1 < σ p.2)) =
          Finset.univ.filter (fun p : Fin (m + k) × Fin (m + k) => p.1.val < m ∧ m ≤ p.2.val) := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hσ_val]
        constructor
        · rintro ⟨hlt, hnot⟩
          by_cases h1 : p.1.val < m <;> by_cases h2 : p.2.val < m <;> simp [h1, h2] at hnot <;> omega
        · rintro ⟨h1, h2⟩
          have h2' : ¬ p.2.val < m := by omega
          simp [h1, h2']
          omega
      rw [hfilt]
      have hbij : (Finset.univ.filter (fun p : Fin (m + k) × Fin (m + k) => p.1.val < m ∧ m ≤ p.2.val)).card =
          (Finset.univ : Finset (Fin m × Fin k)).card := by
        apply Finset.card_bij (fun p hp => (⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩,
            ⟨p.2.val - m, by have := (Finset.mem_filter.mp hp).2.2; omega⟩))
        · intro p _; exact Finset.mem_univ _
        · intro p hp q hq hpq
          simp only [Prod.mk.injEq, Fin.ext_iff] at hpq
          have hp2 := (Finset.mem_filter.mp hp).2.2
          have hq2 := (Finset.mem_filter.mp hq).2.2
          exact Prod.ext (Fin.ext hpq.1) (Fin.ext (by omega))
        · intro q _
          refine ⟨(⟨q.1.val, by omega⟩, ⟨m + q.2.val, by omega⟩), ?_, ?_⟩
          · simp
          · ext <;> simp
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hsplit_prod :
        ∏ p ∈ S, ((v ∘ σ) p.2 - (v ∘ σ) p.1) =
        (∏ p ∈ S, (if σ p.1 < σ p.2 then (1 : ℚ) else -1)) *
        (∏ p ∈ S, (v (f p).2 - v (f p).1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      dsimp [f]
      split_ifs <;> ring
    rw [hsplit_prod]
    have hsign_prod : (∏ p ∈ S, (if σ p.1 < σ p.2 then (1 : ℚ) else -1)) = (-1 : ℚ) ^ (m * k) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hinv_count]
    rw [hsign_prod]
    congr 1
    exact Finset.prod_bij (fun p _ => f p) (fun p hp => hf_bij.1 hp)
      (fun p hp q hq h => hf_bij.2.1 hp hq h)
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := hf_bij.2.2 hq; exact ⟨p, hp, rfl⟩)
      (fun _ _ => rfl)
  exact mul_right_cancel₀ hv_ne (hdet_perm.symm.trans hdet_calc)

private lemma det_s1_eq_det_s2 (n k m : ℕ) :
    original n k m =
      (Matrix.of fun i j : Fin m => ((n + k + i.val + 1).stirlingSecond (n + j.val + 1) : ℚ)).det := by
  let L : Matrix (Fin (m + k)) (Fin (m + k)) ℚ :=
    Matrix.of fun r c => ((n + r.val + 1).stirlingFirst (n + c.val + 1) : ℚ)
  let M : Matrix (Fin (m + k)) (Fin (m + k)) ℚ :=
    Matrix.of fun r c => (-1 : ℚ) ^ r.val * (-1 : ℚ) ^ c.val *
      ((n + r.val + 1).stirlingSecond (n + c.val + 1) : ℚ)
  have hLM : L * M = 1 := stirling_matrix_mul_eq_one n (m + k)
  have hLdet : L.det = 1 := by
    have htri : L.IsLowerTriangular := by
      intro r c hrc
      have hlt : r.val < c.val := hrc
      dsimp [L]
      rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]
      simp
    rw [Matrix.det_of_isLowerTriangular L htri]
    apply Finset.prod_eq_one
    intro r _
    dsimp [L]
    rw [Nat.stirlingFirst_self]
    simp
  let e1 : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  let e2 : Fin k ⊕ Fin m ≃ Fin (m + k) := finSumFinEquiv.trans (finCongr (add_comm k m))
  let M11 : Matrix (Fin k) (Fin m) ℚ := fun i j => M (e2 (Sum.inl i)) (e1 (Sum.inl j))
  let M21 : Matrix (Fin m) (Fin m) ℚ := fun i j => M (e2 (Sum.inr i)) (e1 (Sum.inl j))
  let P_blk : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℚ := Matrix.fromBlocks 1 M11 0 M21
  let P : Matrix (Fin (m + k)) (Fin (m + k)) ℚ := P_blk.submatrix e2.symm e2.symm
  have hPdet : P.det = M21.det := by
    dsimp [P]
    rw [Matrix.det_submatrix_equiv_self]
    dsimp [P_blk]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let L11 : Matrix (Fin m) (Fin k) ℚ := fun i j => L (e1 (Sum.inl i)) (e2 (Sum.inl j))
  let L21 : Matrix (Fin k) (Fin k) ℚ := fun i j => L (e1 (Sum.inr i)) (e2 (Sum.inl j))
  let e2' : Fin m ⊕ Fin k ≃ Fin (m + k) := (Equiv.sumComm (Fin m) (Fin k)).trans e2
  have hLP_blk : (L * P).submatrix e1 e2' =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℚ) L11 0 L21 := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    have hP_entry : ∀ x : Fin (m + k),
        P x (e2' c) = match c with
          | Sum.inl j => M x (e1 (Sum.inl j))
          | Sum.inr j => if x = e2 (Sum.inl j) then 1 else 0 := by
      intro x
      dsimp [P, e2', P_blk]
      cases c with
      | inl j =>
        simp only [Equiv.sumComm_apply, Sum.swap_inl, Equiv.symm_apply_apply]
        cases hx : e2.symm x with
        | inl a =>
          have hx' : x = e2 (Sum.inl a) := e2.symm_apply_eq.mp hx
          rw [hx']
          rfl
        | inr a =>
          have hx' : x = e2 (Sum.inr a) := e2.symm_apply_eq.mp hx
          rw [hx']
          rfl
      | inr j =>
        simp only [Equiv.sumComm_apply, Sum.swap_inr, Equiv.symm_apply_apply]
        cases hx : e2.symm x with
        | inl a =>
          have hx' : x = e2 (Sum.inl a) := e2.symm_apply_eq.mp hx
          subst hx'
          simp [Matrix.one_apply]
        | inr a =>
          have hx' : x = e2 (Sum.inr a) := e2.symm_apply_eq.mp hx
          subst hx'
          simp
    cases c with
    | inl j =>
      have hsum : ∑ x : Fin (m + k), L (e1 r) x * P x (e2' (Sum.inl j)) =
          (L * M) (e1 r) (e1 (Sum.inl j)) := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro x _
        rw [hP_entry x]
      rw [hsum, hLM, Matrix.one_apply]
      cases r with
      | inl i => simp [Matrix.one_apply]
      | inr i =>
        have hne : e1 (Sum.inr i) ≠ e1 (Sum.inl j) := by
          intro h
          have := e1.injective h
          cases this
        simp [hne]
    | inr j =>
      have hsum : ∑ x : Fin (m + k), L (e1 r) x * P x (e2' (Sum.inr j)) =
          L (e1 r) (e2 (Sum.inl j)) := by
        trans ∑ x : Fin (m + k), L (e1 r) x * (if x = e2 (Sum.inl j) then 1 else 0)
        · apply Finset.sum_congr rfl
          intro x _
          rw [hP_entry x]
        · simp
      rw [hsum]
      cases r with
      | inl i => rfl
      | inr i => rfl
  have hdet_LP1 : ((L * P).submatrix e1 e2').det = L21.det := by
    rw [hLP_blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_LP2 : ((L * P).submatrix e1 e2').det = (-1 : ℚ) ^ (m * k) * M21.det := by
    have hsub : (L * P).submatrix e1 e2' =
        ((L * P).submatrix id (blockSwapEquiv m k)).submatrix e1 e1 := by
      ext r c
      simp [blockSwapEquiv, e2', e1, e2]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', sign_blockSwapEquiv,
      Matrix.det_mul, hLdet, hPdet, one_mul]
  have hL21_eq : L21.det = original n k m := by
    congr 1
    ext i j
    simp only [L21, L, square, Matrix.of_apply, e1, e2, Equiv.trans_apply,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
    congr 2
    omega
  let S : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun i j => ((n + k + i.val + 1).stirlingSecond (n + j.val + 1) : ℚ)
  have hM21_det : M21.det = (-1 : ℚ) ^ (m * k) * S.det := by
    have hM21_eq : M21 = Matrix.of (fun i j : Fin m =>
        ((-1 : ℚ) ^ (k + i.val)) *
          ((Matrix.of fun i' j' : Fin m => ((-1 : ℚ) ^ j'.val) * S i' j') i j)) := by
      ext i j
      simp only [M21, M, S, Matrix.of_apply, e1, e2, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
      ring
    rw [hM21_eq, Matrix.det_mul_column, Matrix.det_mul_row]
    have hprod : (∏ i : Fin m, (-1 : ℚ) ^ (k + i.val)) * (∏ j : Fin m, (-1 : ℚ) ^ j.val) =
        (-1 : ℚ) ^ (m * k) := by
      rw [← Finset.prod_mul_distrib]
      trans ∏ _i : Fin m, (-1 : ℚ) ^ k
      · apply Finset.prod_congr rfl
        intro i _
        rw [pow_add, mul_assoc, ← pow_two, ← pow_mul, mul_comm i.val 2, pow_mul, neg_one_sq,
          one_pow, mul_one]
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [← mul_assoc, hprod]
  rw [← hL21_eq, ← hdet_LP1, hdet_LP2, hM21_det, ← mul_assoc, ← pow_two, ← pow_mul,
    mul_comm (m * k) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Step 2: Explicit inclusion-exclusion formula for `stirlingSecond` -/

private lemma stirlingSecond_eq_sum (r c : ℕ) :
    ((r + 1).stirlingSecond (c + 1) : ℚ) =
      ∑ t ∈ Finset.range (c + 1),
        ((t + 1 : ℚ) ^ r) * ((-1 : ℚ) ^ (c - t) * (c.choose t : ℚ) / (c.factorial : ℚ)) := by
  induction r generalizing c with
  | zero =>
    cases c with
    | zero => simp [Nat.stirlingSecond_self]
    | succ c' =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero, pow_zero, one_mul]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      symm
      rw [mul_eq_zero]
      left
      have hbin := add_pow (1 : ℚ) (-1 : ℚ) (c' + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero c'), one_pow, one_mul] at hbin
      exact hbin.symm
  | succ r ih =>
    cases c with
    | zero =>
      simp [Nat.stirlingSecond_one_right]
    | succ c' =>
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      rw [ih c', ih (c' + 1)]
      have hsub :
          ∑ t ∈ Finset.range (c' + 2),
            ((t + 1 : ℚ) ^ (r + 1)) *
              ((-1 : ℚ) ^ (c' + 1 - t) * ((c' + 1).choose t : ℚ) / ((c' + 1).factorial : ℚ)) -
          ((c' + 1 + 1 : ℚ)) *
            ∑ t ∈ Finset.range (c' + 2),
              ((t + 1 : ℚ) ^ r) *
                ((-1 : ℚ) ^ (c' + 1 - t) * ((c' + 1).choose t : ℚ) / ((c' + 1).factorial : ℚ)) =
          ∑ t ∈ Finset.range (c' + 1),
            ((t + 1 : ℚ) ^ r) * ((-1 : ℚ) ^ (c' - t) * (c'.choose t : ℚ) / (c'.factorial : ℚ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
        have hlast :
            (((c' + 1 : ℕ) + 1 : ℚ) ^ (r + 1)) *
              ((-1 : ℚ) ^ (c' + 1 - (c' + 1)) * ((c' + 1).choose (c' + 1) : ℚ) /
                ((c' + 1).factorial : ℚ)) -
            (c' + 1 + 1 : ℚ) *
              ((((c' + 1 : ℕ) + 1 : ℚ) ^ r) *
                ((-1 : ℚ) ^ (c' + 1 - (c' + 1)) * ((c' + 1).choose (c' + 1) : ℚ) /
                  ((c' + 1).factorial : ℚ))) = 0 := by
          push_cast
          rw [pow_succ']
          ring
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        have hchoose : ((c' + 1).choose t : ℚ) * ((c' + 1 - t : ℕ) : ℚ) =
            (c' + 1 : ℚ) * (c'.choose t : ℚ) := by
          have hnat : (c' + 1).choose t * (c' + 1 - t) = (c' + 1) * c'.choose t := by
            have hle1 : t ≤ c' := by omega
            have hle2 : t ≤ c' + 1 := by omega
            have hf1 := Nat.choose_mul_factorial_mul_factorial hle1
            have hf2 := Nat.choose_mul_factorial_mul_factorial hle2
            have hsub1 : c' + 1 - t = (c' - t) + 1 := by omega
            have hpos : t.factorial * (c' - t).factorial > 0 :=
              Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            apply Nat.eq_of_mul_eq_mul_right hpos
            calc (c' + 1).choose t * (c' + 1 - t) * (t.factorial * (c' - t).factorial)
                = (c' + 1).choose t * t.factorial * ((c' + 1 - t) * (c' - t).factorial) := by ring
              _ = (c' + 1).choose t * t.factorial * (c' + 1 - t).factorial := by
                  rw [hsub1, Nat.factorial_succ]
              _ = (c' + 1).factorial := hf2
              _ = (c' + 1) * c'.factorial := Nat.factorial_succ c'
              _ = (c' + 1) * (c'.choose t * t.factorial * (c' - t).factorial) := by rw [hf1]
              _ = (c' + 1) * c'.choose t * (t.factorial * (c' - t).factorial) := by ring
          exact_mod_cast hnat
        have hpow : (-1 : ℚ) ^ (c' + 1 - t) = -((-1 : ℚ) ^ (c' - t)) := by
          have : c' + 1 - t = (c' - t) + 1 := by omega
          rw [this, pow_succ]
          ring
        have hdiff : ((t + 1 : ℚ) - (c' + 1 + 1 : ℚ)) = -(((c' + 1 - t : ℕ) : ℚ)) := by
          have hle : t ≤ c' + 1 := by omega
          rw [Nat.cast_sub hle]
          push_cast
          ring
        have hfac1 : ((c' + 1).factorial : ℚ) = (c' + 1 : ℚ) * (c'.factorial : ℚ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hne1 : (c' + 1 : ℚ) ≠ 0 := by positivity
        have hne2 : (c'.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [pow_succ', hfac1, hpow]
        have hstep :
            (t + 1 : ℚ) * (t + 1 : ℚ) ^ r *
              (-(-1 : ℚ) ^ (c' - t) * ((c' + 1).choose t : ℚ) /
                ((c' + 1 : ℚ) * (c'.factorial : ℚ))) -
            (c' + 1 + 1 : ℚ) *
              ((t + 1 : ℚ) ^ r *
                (-(-1 : ℚ) ^ (c' - t) * ((c' + 1).choose t : ℚ) /
                  ((c' + 1 : ℚ) * (c'.factorial : ℚ)))) =
            (t + 1 : ℚ) ^ r * (-1 : ℚ) ^ (c' - t) *
              (-((t + 1 : ℚ) - (c' + 1 + 1 : ℚ)) * ((c' + 1).choose t : ℚ)) /
              ((c' + 1 : ℚ) * (c'.factorial : ℚ)) := by ring
        rw [hstep, hdiff, neg_neg, mul_comm ((c' + 1 - t : ℕ) : ℚ), hchoose]
        field_simp [hne1, hne2]
      linarith

/-! ### Step 3: Cauchy-Binet formula -/

private lemma strictMono_eq_of_image_eq {m N : ℕ} {f g : Fin m → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  apply (StrictMono.range_inj hf hg).mp
  ext x
  have := Finset.ext_iff.mp him x
  simpa using this

private lemma cauchy_binet {m N : ℕ}
    (A : Matrix (Fin m) (Fin N) ℚ) (B : Matrix (Fin N) (Fin m) ℚ) :
    (A * B).det =
      ∑ f : {f : Fin m → Fin N // StrictMono f},
        (A.submatrix id f.val).det * (B.submatrix f.val id).det := by
  rw [Matrix.det_apply]
  simp only [Matrix.mul_apply, Units.smul_def, zsmul_eq_mul]
  have hexp :
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ∏ i : Fin m, ∑ t : Fin N, A (σ i) t * B t i =
      ∑ g : Fin m → Fin N,
        (∏ i : Fin m, B (g i) i) * (A.submatrix id g).det := by
    trans ∑ σ : Equiv.Perm (Fin m), ∑ g : Fin m → Fin N,
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((∏ i : Fin m, A (σ i) (g i)) * (∏ i : Fin m, B (g i) i))
    · apply Finset.sum_congr rfl
      intro σ _
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.prod_mul_distrib]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
      ring
  rw [hexp]
  have hinj_only :
      ∑ g : Fin m → Fin N, (∏ i : Fin m, B (g i) i) * (A.submatrix id g).det =
      ∑ g : {g : Fin m → Fin N // Function.Injective g},
        (∏ i : Fin m, B (g.val i) i) * (A.submatrix id g.val).det := by
    let F : (Fin m → Fin N) → ℚ := fun g => (∏ i : Fin m, B (g i) i) * (A.submatrix id g).det
    change ∑ g : Fin m → Fin N, F g = ∑ g : {g : Fin m → Fin N // Function.Injective g}, F g.val
    rw [← Finset.sum_subtype (Finset.univ.filter (fun g : Fin m → Fin N => Function.Injective g))
      (by intro g; simp) F]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro g _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    dsimp [F]
    have hdet0 : (A.submatrix id g).det = 0 := by
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      rw [← Matrix.det_transpose]
      apply Matrix.det_zero_of_row_eq hne
      ext r
      simp [hij]
    rw [hdet0, mul_zero]
  rw [hinj_only]
  let φ : {f : Fin m → Fin N // StrictMono f} × Equiv.Perm (Fin m) →
      {g : Fin m → Fin N // Function.Injective g} :=
    fun p => ⟨p.1.val ∘ p.2, p.1.property.injective.comp p.2.injective⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hval : p.1.val ∘ p.2 = q.1.val ∘ q.2 := congrArg Subtype.val hpq
      have him : Finset.univ.image p.1.val = Finset.univ.image q.1.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨q.2 (p.2.symm i), ?_⟩
          have := congrFun hval (p.2.symm i)
          simpa using this.symm
        · rintro ⟨i, rfl⟩
          refine ⟨p.2 (q.2.symm i), ?_⟩
          have := congrFun hval (q.2.symm i)
          simpa using this
      have hf : p.1 = q.1 := Subtype.ext (strictMono_eq_of_image_eq p.1.property q.1.property him)
      have hτ : p.2 = q.2 := by
        apply Equiv.ext
        intro i
        have := congrFun hval i
        simp only [Function.comp_apply] at this
        rw [hf] at this
        exact q.1.property.injective this
      exact Prod.ext hf hτ
    · intro g
      let S := Finset.univ.image g.val
      have hcard : S.card = m := by
        rw [Finset.card_image_of_injective _ g.property, Finset.card_univ, Fintype.card_fin]
      let e := Finset.orderEmbOfFin S hcard
      let f : {f : Fin m → Fin N // StrictMono f} := ⟨e, e.strictMono⟩
      have hmem : ∀ i : Fin m, ∃ j : Fin m, e j = g.val i := by
        intro i
        have hgi : g.val i ∈ S := Finset.mem_image_of_mem g.val (Finset.mem_univ i)
        have hrange : g.val i ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hgi
        exact hrange
      let τFun : Fin m → Fin m := fun i => Classical.choose (hmem i)
      have hτ_spec : ∀ i : Fin m, e (τFun i) = g.val i := fun i => Classical.choose_spec (hmem i)
      have hτ_inj : Function.Injective τFun := by
        intro i j hij
        apply g.property
        rw [← hτ_spec i, ← hτ_spec j, hij]
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨(f, τ), ?_⟩
      apply Subtype.ext
      funext i
      exact hτ_spec i
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij)
    (fun p => (∏ i : Fin m, B (p.1.val (p.2 i)) i) * (A.submatrix id (p.1.val ∘ p.2)).det)
    (fun g => (∏ i : Fin m, B (g.val i) i) * (A.submatrix id g.val).det)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  trans ∑ τ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign τ : ℤ) : ℚ) * (∏ i : Fin m, B (f.val (τ i)) i) *
        (A.submatrix id f.val).det
  · apply Finset.sum_congr rfl
    intro τ _
    have hsub : A.submatrix id (f.val ∘ τ) = (A.submatrix id f.val).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute']
    ring
  · rw [← Finset.sum_mul, mul_comm]
    congr 1
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro τ _
    rfl

/-! ### Step 4: Minor evaluations and bijection with `Chain n m` -/

private lemma sign_revPerm (m : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : ℚ) =
      ∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (-1 : ℚ) := by
  let v : Fin m → ℚ := fun i => (i.val : ℚ)
  have hv_ne : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    have : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hj
    linarith
  have h1 : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : ℚ) * (Matrix.vandermonde v).det := by
    have hsub : Matrix.vandermonde (v ∘ Fin.revPerm) =
        (Matrix.vandermonde v).submatrix Fin.revPerm id := by
      ext i j; simp [Matrix.vandermonde]
    rw [hsub, Matrix.det_permute]
  have h2 : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      (∏ i : Fin m, ∏ _j ∈ Finset.Ioi i, (-1 : ℚ)) * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Function.comp_apply, v, Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val + 1 ≤ m := j.isLt
    rw [Nat.cast_sub hi, Nat.cast_sub hj]
    push_cast
    ring
  exact mul_right_cancel₀ hv_ne (h1.symm.trans h2)

private lemma det_descPochhammer_rev {m : ℕ} (x : Fin m → ℚ) :
    (Matrix.of fun i j : Fin m => (descPochhammer ℚ (m - 1 - j.val)).eval (x i)).det =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  let D : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun i j => (descPochhammer ℚ j.val).eval (x i)
  let T : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun p j => (descPochhammer ℚ j.val).coeff p.val
  have hDT : D = Matrix.vandermonde x * T := by
    ext i j
    simp only [D, T, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    rw [Polynomial.eval_eq_sum_range' (n := m)]
    · rw [Fin.sum_univ_eq_sum_range (fun p => x i ^ p * (descPochhammer ℚ j.val).coeff p)]
      apply Finset.sum_congr rfl
      intro p _
      ring
    · rw [descPochhammer_natDegree]
      exact j.isLt
  have hT_det : T.det = 1 := by
    have htri : T.IsUpperTriangular := by
      intro p j hjp
      dsimp [T]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [descPochhammer_natDegree]
      exact hjp
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro j _
    dsimp [T]
    have hmon := monic_descPochhammer ℚ j.val
    have hdeg := descPochhammer_natDegree ℚ j.val
    nth_rw 2 [← hdeg]
    exact hmon.coeff_natDegree
  have hD_det : D.det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    rw [hDT, Matrix.det_mul, hT_det, mul_one, Matrix.det_vandermonde]
  have hsub : (Matrix.of fun i j : Fin m => (descPochhammer ℚ (m - 1 - j.val)).eval (x i)) =
      D.submatrix id Fin.revPerm := by
    ext i j
    simp only [D, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  rw [hsub, Matrix.det_permute', sign_revPerm, hD_det]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

private lemma strictMono_fin_add_le {m N : ℕ} {f : Fin m → Fin N} (hf : StrictMono f) :
    ∀ d : ℕ, ∀ (a b : Fin m), a.val + d = b.val → (f a).val + d ≤ (f b).val := by
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    omega
  | succ d ih =>
    intro a b hab
    let c : Fin m := ⟨a.val + d, by omega⟩
    have h1 := ih a c rfl
    have h2 : (f c).val < (f b).val := hf (Fin.lt_def.mpr (by dsimp [c]; omega))
    omega

private lemma strictMono_fin_val_ge {m N : ℕ} {f : Fin m → Fin N} (hf : StrictMono f)
    (i : Fin m) : i.val ≤ (f i).val := by
  let z : Fin m := ⟨0, by have := i.isLt; omega⟩
  have := strictMono_fin_add_le hf i.val z i (by dsimp [z]; omega)
  omega

private lemma strictMono_fin_val_le {n m : ℕ} {f : Fin m → Fin (n + m)} (hf : StrictMono f)
    (i : Fin m) : (f i).val ≤ n + i.val := by
  let last : Fin m := ⟨m - 1, by have := i.isLt; omega⟩
  have h1 := strictMono_fin_add_le hf (m - 1 - i.val) i last (by dsimp [last]; omega)
  have h2 : (f last).val < n + m := (f last).isLt
  omega

private lemma descFactorial_mul_factorial (a b : ℕ) (h : b ≤ a) :
    a.descFactorial b * (a - b).factorial = a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hle : b ≤ a := by omega
    have hsub : a - b = (a - (b + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc (a - b) * a.descFactorial b * (a - (b + 1)).factorial
        = a.descFactorial b * ((a - b) * (a - (b + 1)).factorial) := by ring
      _ = a.descFactorial b * (a - b).factorial := by rw [hsub, Nat.factorial_succ]
      _ = a.factorial := ih hle

private def chainEquivStrictMono (n m : ℕ) :
    Chain n m ≃ {f : Fin m → Fin (n + m) // StrictMono f} where
  toFun a :=
    ⟨fun i => ⟨n + i.val - (a.val i).val, by omega⟩, by
      intro i j hij
      change n + i.val - (a.val i).val < n + j.val - (a.val j).val
      have hant : (a.val j).val ≤ (a.val i).val := a.property (le_of_lt hij)
      have hi : (a.val i).val ≤ n := Nat.le_of_lt_succ (a.val i).isLt
      have hj : (a.val j).val ≤ n := Nat.le_of_lt_succ (a.val j).isLt
      omega⟩
  invFun f :=
    ⟨fun i => ⟨n + i.val - (f.val i).val, by
      have hge := strictMono_fin_val_ge f.property i
      omega⟩, by
      intro i j hij
      change n + j.val - (f.val j).val ≤ n + i.val - (f.val i).val
      have hdiff := strictMono_fin_add_le f.property (j.val - i.val) i j (by omega)
      have hle_j := strictMono_fin_val_le f.property j
      have hle_i := strictMono_fin_val_le f.property i
      omega⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi : (a.val i).val ≤ n := Nat.le_of_lt_succ (a.val i).isLt
    change n + i.val - (n + i.val - (a.val i).val) = (a.val i).val
    omega
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hle_i := strictMono_fin_val_le f.property i
    change n + i.val - (n + i.val - (f.val i).val) = (f.val i).val
    omega

private lemma main_proof (n k m : ℕ) : original n k m = prediction n k m := by
  rw [det_s1_eq_det_s2]
  let A : Matrix (Fin m) (Fin (n + m)) ℚ :=
    Matrix.of fun i t => ((t.val + 1 : ℚ) ^ (n + k + i.val))
  let B : Matrix (Fin (n + m)) (Fin m) ℚ :=
    Matrix.of fun t j =>
      if t.val ≤ n + j.val then
        (-1 : ℚ) ^ (n + j.val - t.val) * ((n + j.val).choose t.val : ℚ) /
          ((n + j.val).factorial : ℚ)
      else 0
  have hAB : (Matrix.of fun i j : Fin m =>
      ((n + k + i.val + 1).stirlingSecond (n + j.val + 1) : ℚ)) = A * B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    rw [stirlingSecond_eq_sum (n + k + i.val) (n + j.val)]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      ((t + 1 : ℚ) ^ (n + k + i.val)) *
        if t ≤ n + j.val then
          (-1 : ℚ) ^ (n + j.val - t) * ((n + j.val).choose t : ℚ) /
            ((n + j.val).factorial : ℚ)
        else 0)]
    symm
    trans ∑ t ∈ Finset.range (n + j.val + 1),
        ((t + 1 : ℚ) ^ (n + k + i.val)) *
          if t ≤ n + j.val then
            (-1 : ℚ) ^ (n + j.val - t) * ((n + j.val).choose t : ℚ) /
              ((n + j.val).factorial : ℚ)
          else 0
    · symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro t _ hnot
      rw [Finset.mem_range] at hnot
      have hgt : ¬ t ≤ n + j.val := by omega
      simp [hgt]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hle : t ≤ n + j.val := by omega
      simp [hle]
  rw [hAB, cauchy_binet]
  unfold prediction
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  rw [← Fintype.sum_equiv (chainEquivStrictMono n m)
    (fun a => summand k a / ∏ i : Fin m, ((n + i.val).factorial : ℚ))
    (fun f => (A.submatrix id f.val).det * (B.submatrix f.val id).det)]
  intro a
  let f := chainEquivStrictMono n m a
  have hf_val : ∀ i : Fin m, (f.val i).val = n + i.val - height a i := fun i => rfl
  have hnode : ∀ i : Fin m, node a i = (f.val i).val + 1 := by
    intro i
    have hi : height a i ≤ n := Nat.le_of_lt_succ (a.val i).isLt
    unfold node height
    rw [hf_val i]
    unfold height
    omega
  have hdetA : (A.submatrix id f.val).det =
      (∏ j : Fin m, (node a j : ℚ) ^ (n + k)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) := by
    have hA_eq : A.submatrix id f.val =
        Matrix.of (fun i j : Fin m =>
          ((node a j : ℚ) ^ (n + k)) *
            ((Matrix.vandermonde (fun j' : Fin m => ((f.val j').val + 1 : ℚ)))ᵀ i j)) := by
      ext i j
      simp only [A, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.transpose_apply,
        Matrix.vandermonde_apply, hnode j]
      rw [pow_add]
      push_cast
      ring
    rw [hA_eq, Matrix.det_mul_row, Matrix.det_transpose, Matrix.det_vandermonde]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    ring
  have hdetB : (B.submatrix f.val id).det =
      (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
      (∏ i : Fin m, (1 : ℚ) / (((f.val i).val.factorial : ℚ) *
        ((n + m - 1 - (f.val i).val).factorial : ℚ))) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) := by
    let x : Fin m → ℚ := fun i => ((n + m - 1 - (f.val i).val : ℕ) : ℚ)
    let C : Matrix (Fin m) (Fin m) ℚ :=
      Matrix.of fun i j => (descPochhammer ℚ (m - 1 - j.val)).eval (x i)
    have hB_eq : B.submatrix f.val id =
        Matrix.of (fun i j : Fin m =>
          ((-1 : ℚ) ^ (f.val i).val /
            (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) *
          ((Matrix.of fun i' j' : Fin m =>
            ((-1 : ℚ) ^ (n + j'.val)) * C i' j') i j)) := by
      ext i j
      simp only [B, C, x, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
        descPochhammer_eval_eq_descFactorial]
      by_cases hle : (f.val i).val ≤ n + j.val
      · simp only [hle, ↓reduceIte]
        have hfac_t : ((f.val i).val.factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_nm : ((n + m - 1 - (f.val i).val).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_nj : ((n + j.val).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_sub : ((n + j.val - (f.val i).val).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hchoose_fac : ((n + j.val).choose (f.val i).val : ℚ) / ((n + j.val).factorial : ℚ) =
            1 / (((f.val i).val.factorial : ℚ) * ((n + j.val - (f.val i).val).factorial : ℚ)) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial hle
          have hq : ((n + j.val).choose (f.val i).val : ℚ) *
              (((f.val i).val.factorial : ℚ) * ((n + j.val - (f.val i).val).factorial : ℚ)) =
              ((n + j.val).factorial : ℚ) := by
            have : (n + j.val).choose (f.val i).val *
                ((f.val i).val.factorial * (n + j.val - (f.val i).val).factorial) =
                (n + j.val).factorial := by
              rw [← mul_assoc]
              exact hnat
            exact_mod_cast this
          field_simp [hfac_nj, hfac_t, hfac_sub]
          linarith
        have hdesc_fac : ((n + m - 1 - (f.val i).val).descFactorial (m - 1 - j.val) : ℚ) /
            ((n + m - 1 - (f.val i).val).factorial : ℚ) =
            1 / ((n + j.val - (f.val i).val).factorial : ℚ) := by
          have hle_desc : m - 1 - j.val ≤ n + m - 1 - (f.val i).val := by omega
          have hnat := descFactorial_mul_factorial _ _ hle_desc
          have hsub_eq : (n + m - 1 - (f.val i).val) - (m - 1 - j.val) = n + j.val - (f.val i).val := by
            omega
          rw [hsub_eq] at hnat
          have hq : ((n + m - 1 - (f.val i).val).descFactorial (m - 1 - j.val) : ℚ) *
              ((n + j.val - (f.val i).val).factorial : ℚ) =
              ((n + m - 1 - (f.val i).val).factorial : ℚ) := by
            exact_mod_cast hnat
          field_simp [hfac_nm, hfac_sub]
          linarith
        have hsign : (-1 : ℚ) ^ (n + j.val - (f.val i).val) =
            (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val) := by
          have hadd : (f.val i).val + (n + j.val - (f.val i).val) = n + j.val := by omega
          calc (-1 : ℚ) ^ (n + j.val - (f.val i).val)
              = ((-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (f.val i).val) *
                (-1 : ℚ) ^ (n + j.val - (f.val i).val) := by
                  rw [← pow_two, ← pow_mul, mul_comm (f.val i).val 2, pow_mul, neg_one_sq,
                    one_pow, one_mul]
            _ = (-1 : ℚ) ^ (f.val i).val *
                ((-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val - (f.val i).val)) := by ring
            _ = (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val) := by
                  rw [← pow_add, hadd]
        rw [mul_div_assoc, hchoose_fac, hsign]
        calc (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val) *
              (1 / (((f.val i).val.factorial : ℚ) * ((n + j.val - (f.val i).val).factorial : ℚ)))
            = (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val) *
              (1 / ((f.val i).val.factorial : ℚ)) *
              (1 / ((n + j.val - (f.val i).val).factorial : ℚ)) := by ring
          _ = (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + j.val) *
              (1 / ((f.val i).val.factorial : ℚ)) *
              (((n + m - 1 - (f.val i).val).descFactorial (m - 1 - j.val) : ℚ) /
                ((n + m - 1 - (f.val i).val).factorial : ℚ)) := by rw [← hdesc_fac]
          _ = (-1 : ℚ) ^ (f.val i).val /
              (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ)) *
              ((-1 : ℚ) ^ (n + j.val) *
                ((n + m - 1 - (f.val i).val).descFactorial (m - 1 - j.val) : ℚ)) := by ring
      · simp only [hle, ↓reduceIte]
        have hlt : n + m - 1 - (f.val i).val < m - 1 - j.val := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp
    rw [hB_eq, Matrix.det_mul_column, Matrix.det_mul_row, det_descPochhammer_rev]
    have hprod_sign :
        (∏ i : Fin m, (-1 : ℚ) ^ (f.val i).val /
          (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) *
        (∏ j : Fin m, (-1 : ℚ) ^ (n + j.val)) =
        (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
        (∏ i : Fin m, (1 : ℚ) /
          (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) := by
      rw [← Finset.prod_mul_distrib]
      trans (∏ i : Fin m, (-1 : ℚ) ^ (height a i)) *
          (∏ i : Fin m, (1 : ℚ) /
            (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ)))
      · rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hsign_i : (-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + i.val) =
            (-1 : ℚ) ^ (height a i) := by
          have hi : height a i ≤ n := Nat.le_of_lt_succ (a.val i).isLt
          have hadd : (f.val i).val + height a i = n + i.val := by rw [hf_val i]; omega
          rw [← hadd, pow_add, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (f.val i).val 2,
            pow_mul, neg_one_sq, one_pow, one_mul]
        calc (-1 : ℚ) ^ (f.val i).val /
              (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ)) *
              (-1 : ℚ) ^ (n + i.val)
            = ((-1 : ℚ) ^ (f.val i).val * (-1 : ℚ) ^ (n + i.val)) *
              (1 / (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) := by
                ring
          _ = (-1 : ℚ) ^ (height a i) *
              (1 / (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) := by
                rw [hsign_i]
      · rw [Finset.prod_pow_eq_pow_sum]
    have hdiff_x :
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      dsimp [x]
      have hi : (f.val i).val ≤ n + m - 1 := by omega
      have hj : (f.val j).val ≤ n + m - 1 := by omega
      rw [Nat.cast_sub hi, Nat.cast_sub hj]
      ring
    rw [← mul_assoc, hprod_sign, hdiff_x]
  rw [hdetA, hdetB]
  unfold summand spread piece
  have hspread :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((height a i : ℚ) - height a j + j.val - i.val) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hdiff : ((f.val j).val : ℚ) - (f.val i).val =
        (height a i : ℚ) - height a j + j.val - i.val := by
      rw [hf_val i, hf_val j]
      have hi : height a i ≤ n + i.val := by
        have := Nat.le_of_lt_succ (a.val i).isLt
        unfold height at *; omega
      have hj : height a j ≤ n + j.val := by
        have := Nat.le_of_lt_succ (a.val j).isLt
        unfold height at *; omega
      rw [Nat.cast_sub hi, Nat.cast_sub hj]
      push_cast
      ring
    rw [hdiff, sq]
  have hpieces :
      (∏ i : Fin m,
        ((n + i.val).descFactorial (height a i) : ℚ) * (node a i : ℚ) ^ (n + k) /
          ((height a i + m - (i.val + 1)).factorial : ℚ)) /
      (∏ i : Fin m, ((n + i.val).factorial : ℚ)) =
      (∏ j : Fin m, (node a j : ℚ) ^ (n + k)) *
      (∏ i : Fin m, (1 : ℚ) /
        (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : height a i ≤ n := Nat.le_of_lt_succ (a.val i).isLt
    have hsub1 : n + m - 1 - (f.val i).val = height a i + m - (i.val + 1) := by
      rw [hf_val i]
      have := i.isLt
      omega
    have hdesc : ((n + i.val).descFactorial (height a i) : ℚ) / ((n + i.val).factorial : ℚ) =
        1 / ((f.val i).val.factorial : ℚ) := by
      have hle : height a i ≤ n + i.val := by omega
      have hnat := descFactorial_mul_factorial _ _ hle
      rw [← hf_val i] at hnat
      have hq : ((n + i.val).descFactorial (height a i) : ℚ) * ((f.val i).val.factorial : ℚ) =
          ((n + i.val).factorial : ℚ) := by exact_mod_cast hnat
      have hne1 : ((n + i.val).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((f.val i).val.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2]
      linarith
    rw [hsub1]
    have hne_f : ((height a i + m - (i.val + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((n + i.val).descFactorial (height a i) : ℚ) * (node a i : ℚ) ^ (n + k) /
          ((height a i + m - (i.val + 1)).factorial : ℚ) / ((n + i.val).factorial : ℚ)
        = (((n + i.val).descFactorial (height a i) : ℚ) / ((n + i.val).factorial : ℚ)) *
          ((node a i : ℚ) ^ (n + k) / ((height a i + m - (i.val + 1)).factorial : ℚ)) := by ring
      _ = (1 / ((f.val i).val.factorial : ℚ)) *
          ((node a i : ℚ) ^ (n + k) / ((height a i + m - (i.val + 1)).factorial : ℚ)) := by
            rw [hdesc]
      _ = (node a i : ℚ) ^ (n + k) *
          (1 / (((f.val i).val.factorial : ℚ) *
            ((height a i + m - (i.val + 1)).factorial : ℚ))) := by ring
  calc (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((height a i : ℚ) - height a j + j.val - i.val) ^ 2) *
        (∏ i : Fin m,
          ((n + i.val).descFactorial (height a i) : ℚ) * (node a i : ℚ) ^ (n + k) /
            ((height a i + m - (i.val + 1)).factorial : ℚ)) /
        (∏ i : Fin m, ((n + i.val).factorial : ℚ))
      = (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((height a i : ℚ) - height a j + j.val - i.val) ^ 2) *
        ((∏ i : Fin m,
          ((n + i.val).descFactorial (height a i) : ℚ) * (node a i : ℚ) ^ (n + k) /
            ((height a i + m - (i.val + 1)).factorial : ℚ)) /
          (∏ i : Fin m, ((n + i.val).factorial : ℚ))) := by ring
    _ = (-1 : ℚ) ^ (∑ i : Fin m, height a i) *
        ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val))) *
        ((∏ j : Fin m, (node a j : ℚ) ^ (n + k)) *
          (∏ i : Fin m, (1 : ℚ) /
            (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ)))) := by
        rw [← hspread, hpieces]
    _ = (∏ j : Fin m, (node a j : ℚ) ^ (n + k)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val)) *
        ((-1 : ℚ) ^ (∑ i : Fin m, height a i) *
          (∏ i : Fin m, (1 : ℚ) /
            (((f.val i).val.factorial : ℚ) * ((n + m - 1 - (f.val i).val).factorial : ℚ))) *
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((f.val j).val : ℚ) - (f.val i).val))) := by ring

end OMA.A396563Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396563.main :=
  OMA.A396563Proof.main_proof
