import OMAStatements.S_mo_476424
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Proof of `mo-476424`: Bisymmetric Hadamard matrices

We prove that no bisymmetric Hadamard matrix of order `2` exists, and that bisymmetric Hadamard
matrices exist for every order `4 ^ a * 36 ^ b`.

1. Order `2` impossibility: bisymmetry forces `H 0 1 = H 1 0` and `H 0 0 = H 1 1`, so
   `(H * Hᵀ) 0 1 = 2 * H 0 0 * H 0 1 = 0`, contradicting `H i j ∈ {1, -1}`.
2. Base constructions of orders `1`, `4`, and `36` (the last from the Latin-square strongly
   regular graph `srg(36, 15, 6, 6)` indexed by `ZMod 6 × ZMod 6`).
3. Closure under the Kronecker product, which yields all orders `4 ^ a * 36 ^ b` by induction.
-/

namespace OMA.P_mo_476424

open OMA.S_mo_476424

private theorem no_order_two :
    ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℤ, IsHadamard 2 H ∧ IsBisymmetric 2 H := by
  rintro ⟨H, ⟨hpm, hmul⟩, hsym, hanti⟩
  have h01 : H 0 1 = H 1 0 := hsym 0 1
  have h00 : H 0 0 = H 1 1 := by
    simpa [Fin.rev] using hanti 0 0
  have hdot : (H * H.transpose) 0 1 = 0 := by
    rw [hmul]
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hdot
  simp only [Matrix.transpose_apply] at hdot
  rcases hpm 0 0 with ha | ha <;> rcases hpm 0 1 with hb | hb <;>
    simp [← h01, ← h00, ha, hb] at hdot

private def H1 : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1

private theorem H1_spec : IsHadamard 1 H1 ∧ IsBisymmetric 1 H1 := by
  refine ⟨⟨fun _ _ => Or.inl rfl, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [H1, Matrix.mul_apply]

private def H4 : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if i = j then -1 else 1

private theorem H4_spec : IsHadamard 4 H4 ∧ IsBisymmetric 4 H4 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    unfold H4
    split_ifs <;> simp
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    revert i j
    decide
  · intro i j
    simp [H4, eq_comm]
  · intro i j
    simp [H4, Fin.rev_inj, eq_comm]

private lemma finProdFinEquiv_rev {m n : ℕ} (p : Fin m × Fin n) :
    finProdFinEquiv (Fin.rev p.1, Fin.rev p.2) = Fin.rev (finProdFinEquiv p) := by
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.rev, Fin.val_mk]
  have hm : p.1.val < m := p.1.isLt
  have hn : p.2.val < n := p.2.isLt
  have h2 : p.2.val + 1 ≤ n := by omega
  apply Nat.eq_sub_of_add_eq
  calc
    n - (p.2.val + 1) + n * (m - (p.1.val + 1)) + (p.2.val + n * p.1.val + 1)
      = (n - (p.2.val + 1) + (p.2.val + 1)) + (n * (m - (p.1.val + 1)) + n * p.1.val) := by ring
    _ = n + n * (m - (p.1.val + 1) + p.1.val) := by
          rw [Nat.sub_add_cancel h2, ← Nat.mul_add]
    _ = n * (1 + (m - (p.1.val + 1) + p.1.val)) := by ring
    _ = n * m := by congr 1; omega
    _ = m * n := Nat.mul_comm n m

private lemma finProdFinEquiv_symm_rev {m n : ℕ} (i : Fin (m * n)) :
    finProdFinEquiv.symm (Fin.rev i) =
      (Fin.rev (finProdFinEquiv.symm i).1, Fin.rev (finProdFinEquiv.symm i).2) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply, finProdFinEquiv_rev, Equiv.apply_symm_apply]

private def f36 (a b : ZMod 6) : ℤ :=
  if a = 0 ∧ b = 0 then 1
  else if a = 0 ∨ b = 0 ∨ a + b = 0 then -1
  else 1

private def e36 : Fin 36 ≃ ZMod 6 × ZMod 6 := (@finProdFinEquiv 6 6).symm

private def H36 : Matrix (Fin 36) (Fin 36) ℤ :=
  fun x y => f36 ((e36 x).1 - (e36 y).1) ((e36 x).2 - (e36 y).2)

private lemma f36_neg (a b : ZMod 6) : f36 (-a) (-b) = f36 a b := by
  revert a b
  decide

private lemma zmod6_rev (a : Fin 6) : (Fin.rev a : ZMod 6) = 5 - (a : ZMod 6) := by
  revert a
  decide

private lemma e36_rev (x : Fin 36) :
    (e36 (Fin.rev x)).1 = 5 - (e36 x).1 ∧ (e36 (Fin.rev x)).2 = 5 - (e36 x).2 := by
  have h := @finProdFinEquiv_symm_rev 6 6 x
  change e36 (Fin.rev x) = (Fin.rev (e36 x).1, Fin.rev (e36 x).2) at h
  rw [h]
  exact ⟨zmod6_rev _, zmod6_rev _⟩

private lemma f36_orth (d1 d2 : ZMod 6) :
    (∑ q1 : ZMod 6, ∑ q2 : ZMod 6, f36 (d1 + q1) (d2 + q2) * f36 q1 q2) =
      if d1 = 0 ∧ d2 = 0 then 36 else 0 := by
  revert d1 d2
  decide

private theorem H36_spec : IsHadamard 36 H36 ∧ IsBisymmetric 36 H36 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    unfold H36 f36
    split_ifs <;> simp
  · ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, H36]
    let s : ZMod 6 × ZMod 6 ≃ ZMod 6 × ZMod 6 :=
      Equiv.prodCongr (Equiv.subLeft (e36 y).1) (Equiv.subLeft (e36 y).2)
    have hsum :
        (∑ z : Fin 36,
            f36 ((e36 x).1 - (e36 z).1) ((e36 x).2 - (e36 z).2) *
              f36 ((e36 y).1 - (e36 z).1) ((e36 y).2 - (e36 z).2)) =
          ∑ q1 : ZMod 6, ∑ q2 : ZMod 6,
            f36 (((e36 x).1 - (e36 y).1) + q1) (((e36 x).2 - (e36 y).2) + q2) * f36 q1 q2 := by
      rw [Fintype.sum_equiv (e36.trans s) _
        (fun q => f36 (((e36 x).1 - (e36 y).1) + q.1) (((e36 x).2 - (e36 y).2) + q.2) *
          f36 q.1 q.2)]
      · rw [Fintype.sum_prod_type]
      · intro z
        simp only [Equiv.trans_apply, s, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          Equiv.subLeft_apply]
        have h1 : (e36 x).1 - (e36 z).1 = ((e36 x).1 - (e36 y).1) + ((e36 y).1 - (e36 z).1) := by
          ring
        have h2 : (e36 x).2 - (e36 z).2 = ((e36 x).2 - (e36 y).2) + ((e36 y).2 - (e36 z).2) := by
          ring
        rw [h1, h2]
    rw [hsum, f36_orth]
    have hiff : ((e36 x).1 - (e36 y).1 = 0 ∧ (e36 x).2 - (e36 y).2 = 0) ↔ x = y := by
      simp only [sub_eq_zero]
      constructor
      · intro ⟨h1, h2⟩
        exact e36.injective (Prod.ext h1 h2)
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp [hiff]
  · intro x y
    unfold H36
    have h1 : (e36 y).1 - (e36 x).1 = -((e36 x).1 - (e36 y).1) := by ring
    have h2 : (e36 y).2 - (e36 x).2 = -((e36 x).2 - (e36 y).2) := by ring
    rw [h1, h2, f36_neg]
  · intro x y
    unfold H36
    have hx := e36_rev x
    have hy := e36_rev y
    rw [hx.1, hx.2, hy.1, hy.2]
    have h1 : 5 - (e36 y).1 - (5 - (e36 x).1) = (e36 x).1 - (e36 y).1 := by ring
    have h2 : 5 - (e36 y).2 - (5 - (e36 x).2) = (e36 x).2 - (e36 y).2 := by ring
    rw [h1, h2]

private def kron {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

private theorem kron_spec {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsHadamard m A ∧ IsBisymmetric m A) (hB : IsHadamard n B ∧ IsBisymmetric n B) :
    IsHadamard (m * n) (kron A B) ∧ IsBisymmetric (m * n) (kron A B) := by
  rcases hA with ⟨⟨hApm, hAmul⟩, hAsym, hAanti⟩
  rcases hB with ⟨⟨hBpm, hBmul⟩, hBsym, hBanti⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    unfold kron
    rcases hApm (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 with ha | ha <;>
      rcases hBpm (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 with hb | hb <;>
      · rw [ha, hb]; simp
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, kron]
    set p := finProdFinEquiv.symm i
    set q := finProdFinEquiv.symm j
    have hsum :
        (∑ k : Fin (m * n),
            A p.1 (finProdFinEquiv.symm k).1 * B p.2 (finProdFinEquiv.symm k).2 *
              (A q.1 (finProdFinEquiv.symm k).1 * B q.2 (finProdFinEquiv.symm k).2)) =
          (∑ r1 : Fin m, A p.1 r1 * A q.1 r1) * (∑ r2 : Fin n, B p.2 r2 * B q.2 r2) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun r : Fin m × Fin n => (A p.1 r.1 * A q.1 r.1) * (B p.2 r.2 * B q.2 r.2))]
      · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      · intro k
        ring
    rw [hsum]
    have hAij : (∑ r1 : Fin m, A p.1 r1 * A q.1 r1) = if p.1 = q.1 then (m : ℤ) else 0 := by
      have := congr_fun (congr_fun hAmul p.1) q.1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    have hBij : (∑ r2 : Fin n, B p.2 r2 * B q.2 r2) = if p.2 = q.2 then (n : ℤ) else 0 := by
      have := congr_fun (congr_fun hBmul p.2) q.2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    rw [hAij, hBij]
    have hiff : (p.1 = q.1 ∧ p.2 = q.2) ↔ i = j := by
      constructor
      · intro ⟨h1, h2⟩
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      · rintro rfl
        exact ⟨rfl, rfl⟩
    by_cases hij : i = j
    · subst hij
      simp [p, q]
    · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := mt hiff.mp hij
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hne ⟨h1, h2⟩
        simp [h1, h2, hij]
      · simp [h1, hij]
  · intro i j
    unfold kron
    rw [hAsym, hBsym]
  · intro i j
    unfold kron
    simp only [finProdFinEquiv_symm_rev]
    rw [← hAanti, ← hBanti]

private theorem exists_pow {k : ℕ}
    (hk : ∃ H : Matrix (Fin k) (Fin k) ℤ, IsHadamard k H ∧ IsBisymmetric k H) (e : ℕ) :
    ∃ H : Matrix (Fin (k ^ e)) (Fin (k ^ e)) ℤ, IsHadamard (k ^ e) H ∧ IsBisymmetric (k ^ e) H := by
  induction e with
  | zero => exact ⟨H1, H1_spec⟩
  | succ e ih =>
    rcases ih with ⟨A, hA⟩
    rcases hk with ⟨B, hB⟩
    exact ⟨kron A B, kron_spec hA hB⟩

end OMA.P_mo_476424

theorem OMA.solution : type_of% @OMA.S_mo_476424.main := by
  refine ⟨OMA.P_mo_476424.no_order_two, fun a b => ?_⟩
  rcases OMA.P_mo_476424.exists_pow ⟨OMA.P_mo_476424.H4, OMA.P_mo_476424.H4_spec⟩ a with ⟨A, hA⟩
  rcases OMA.P_mo_476424.exists_pow ⟨OMA.P_mo_476424.H36, OMA.P_mo_476424.H36_spec⟩ b with ⟨B, hB⟩
  exact ⟨OMA.P_mo_476424.kron A B, OMA.P_mo_476424.kron_spec hA hB⟩
