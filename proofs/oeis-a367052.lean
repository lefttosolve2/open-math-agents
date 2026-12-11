import OMAStatements.S_oeis_a367052
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace OMA.P_oeis_a367052

open OMA.S_oeis_a367052
open scoped Classical

private noncomputable def mkM {n : ℕ} (v : Fin n) (R : Fin n → Fin n → Prop) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if (i = v ∧ j = v) ∨ R i j then 1 else 0

private lemma charpoly_mkM {n : ℕ} (hn : 1 ≤ n) (v : Fin n)
    {R : Fin n → Fin n → Prop} (hR : isDAG R) :
    (mkM v R).charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1) := by
  let depth (u : Fin n) := (Finset.univ.filter (Relation.TransGen R · u)).card
  have hd : ∀ {u w}, R u w → depth u < depth w := fun {u w} h =>
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨by grind, fun he =>
      hR u (by
        have hm : u ∈ Finset.univ.filter (Relation.TransGen R · w) := by
          simp [Relation.TransGen.single h]
        rw [← he] at hm; exact (Finset.mem_filter.mp hm).2)⟩
  let b (u : Fin n) := n * depth u + u.val
  have hb : Function.Injective b := fun u w h => by
    have hm := congr_arg (· % n) h
    simp only [b, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt w.isLt] at hm
    exact Fin.ext hm
  have hbt : (mkM v R).charmatrix.BlockTriangular b := fun i j hji => by
    have hij : i ≠ j := fun h => by simp_all
    have hnR : ¬ R i j := fun h => by have := hd h; have := i.isLt; dsimp [b] at hji; nlinarith
    have h0 : mkM v R i j = 0 := by dsimp [mkM]; grind
    simp [hij, h0]
  rw [Matrix.charpoly, hbt.det, Finset.prod_image (fun _ _ _ _ h => hb h)]
  have hdiag : ∀ u, ((mkM v R).charmatrix.toSquareBlock b (b u)).det =
      Polynomial.X - Polynomial.C (if u = v then 1 else 0) := fun u => by
    have : Unique {i // b i = b u} := ⟨⟨⟨u, rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext (hb hi)⟩
    have hdef : (default : {i // b i = b u}).1 = u := hb (default : {i // b i = b u}).2
    have huu : mkM v R u u = if u = v then 1 else 0 := by dsimp [mkM]; grind
    rw [Matrix.det_unique]
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.charmatrix, hdef, huu]
  simp_rw [hdiag]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), if_pos rfl, map_one]
  have her : ∏ u ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (if u = v then (1 : ℚ) else 0)) =
      Polynomial.X ^ (n - 1) := by
    calc _ = ∏ _u ∈ Finset.univ.erase v, (Polynomial.X : Polynomial ℚ) :=
          Finset.prod_congr rfl fun u hu => by simp [(Finset.mem_erase.mp hu).1]
      _ = Polynomial.X ^ (n - 1) := by simp
  rw [her, sub_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hn]

private lemma trace_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hcp : A.charpoly = Polynomial.X ^ n - Polynomial.X ^ (n - 1)) :
    ∀ k, 1 ≤ k → (A ^ k).trace = 1 := by
  have hch : A ^ n = A ^ (n - 1) := by
    have := Matrix.aeval_self_charpoly A
    rw [hcp, map_sub, map_pow, map_pow, Polynomial.aeval_X] at this; grind
  have htrA : A.trace = 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h := Matrix.trace_eq_neg_charpoly_coeff A
    rw [hcp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at h
    simp [show n - 1 ≠ n by omega] at h; omega
  rcases eq_or_lt_of_le hn with rfl | hn2
  · aesop
  · set P := A ^ (n - 1)
    set Q := A - P
    have hAP : A * P = P := by dsimp [P]; rw [← pow_succ', Nat.sub_add_cancel hn]; exact hch
    have hPA : P * A = P := by dsimp [P]; rw [← pow_succ, Nat.sub_add_cancel hn]; exact hch
    have hAmP : ∀ m, A ^ m * P = P := fun m => by
      induction m with | zero => simp | succ m ih => rw [pow_succ, mul_assoc, hAP, ih]
    have hPP : P * P = P := hAmP (n - 1)
    have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, hPA, hPP, sub_self]
    have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, hAP, hPP, sub_self]
    have hQk : ∀ k, 1 ≤ k → A ^ k = P + Q ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => simp [Q]
      | succ k hk ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hQmp : Q ^ m.succ * P = 0 := by rw [pow_succ, mul_assoc, hQP, mul_zero]
        rw [pow_succ, ih, show A = P + Q by dsimp [Q]; abel, add_mul, mul_add, mul_add, hPP, hPQ, hQmp]
        simp [pow_succ]
    have hQnil : IsNilpotent Q := ⟨n - 1, by have := hQk (n - 1) (by omega); grind⟩
    have tr0 : ∀ N : Matrix (Fin n) (Fin n) ℚ, IsNilpotent N → N.trace = 0 := fun N ⟨m, hm⟩ => by
      have : IsNilpotent (Matrix.toLin' N) := ⟨m, by
        have h : (Matrix.toLin' N) ^ m = Matrix.toLin' (N ^ m) := by simp
        simp [h, hm]⟩
      simpa using (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
    have htrP : P.trace = 1 := by
      have := congr_arg Matrix.trace (hQk 1 le_rfl)
      simp [htrA, tr0 Q hQnil] at this; linarith
    intro k hk
    rw [hQk k hk, Matrix.trace_add, htrP, tr0 _ (hQnil.pow_of_pos (by omega)), add_zero]

private lemma pow_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hnn : ∀ i j, 0 ≤ A i j) : ∀ k i j, 0 ≤ (A ^ k) i j := fun k => by
  induction k with
  | zero => intro i j; by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih i u) (hnn u j)

private lemma tr_ge2 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (hnn : ∀ i, 0 ≤ M i i)
    {v w : Fin n} (hvw : w ≠ v) (hv : 1 ≤ M v v) (hw : 1 ≤ M w w) : 2 ≤ M.trace := by
  have := Finset.add_sum_erase Finset.univ (fun i => M i i) (Finset.mem_univ v)
  have := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ w⟩)
  change 2 ≤ ∑ i, M i i; linarith

private lemma exists_unique_loop {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : ∃! v : Fin n, A v v = 1 := by
  have htr1 : A.trace = 1 := by simpa using trace_pow_eq_one hn hA.2 1 le_rfl
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  have ⟨v, hv⟩ : ∃ v, A v v = 1 := by
    by_contra h; push Not at h
    have h0 : ∀ i, A i i = 0 := fun i => (hA.1 i i).resolve_right (h i)
    have : A.trace = 0 := by simp [Matrix.trace, h0]
    linarith
  exact ⟨v, hv, fun u hu => by_contra fun huv =>
    by linarith [tr_ge2 (fun i => hnn i i) huv hv.ge hu.ge]⟩

private lemma target_isDAG {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : isTargetMatrix A) : isDAG (fun i j => i ≠ j ∧ A i j = 1) := by
  intro u hcyc
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.1 i j with h | h <;> linarith
  obtain ⟨v, hv, _⟩ := exists_unique_loop hn hA
  set R : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ A i j = 1
  have ⟨w, hwv, hww⟩ : ∃ w, w ≠ v ∧ Relation.TransGen R w w := by
    by_cases huv : u = v
    · subst huv; rcases Relation.TransGen.head'_iff.mp hcyc with ⟨w, huw, hwu⟩
      exact ⟨w, huw.1.symm, by grind⟩
    · exact ⟨u, huv, hcyc⟩
  have hpath : ∀ {a b}, Relation.TransGen R a b → ∃ k ≥ 1, 1 ≤ (A ^ k) a b := fun {a _} h => by
    induction h with
    | single hr => exact ⟨1, le_rfl, by rw [pow_one, hr.2]⟩
    | @tail b c _ hr ih =>
      obtain ⟨k, hk, hge⟩ := ih
      refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      have hle := Finset.single_le_sum (fun x _ => mul_nonneg (pow_nonneg hnn k a x) (hnn x c)) (Finset.mem_univ b)
      rw [hr.2] at hle; linarith
  obtain ⟨k, hk, hkw⟩ := hpath hww
  have hkv : ∀ m, 1 ≤ (A ^ m) v v := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hle := Finset.single_le_sum (fun x _ => mul_nonneg (pow_nonneg hnn m v x) (hnn x v)) (Finset.mem_univ v)
      rw [hv] at hle; linarith
  linarith [trace_pow_eq_one hn hA.2 k hk, tr_ge2 (fun i => pow_nonneg hnn k i i) hwv (hkv k) hkw]

lemma prove_a367052 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} =
      n * Nat.card {R : Fin n → Fin n → Prop // isDAG R} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℚ // isTargetMatrix A} ≃
      Fin n × {R : Fin n → Fin n → Prop // isDAG R} :=
    { toFun := fun ⟨A, hA⟩ => ⟨(exists_unique_loop hn hA).choose, ⟨_, target_isDAG hn hA⟩⟩
      invFun := fun ⟨v, ⟨R, hR⟩⟩ =>
        ⟨mkM v R, ⟨fun i j => by dsimp [mkM]; split_ifs <;> simp, charpoly_mkM hn v hR⟩⟩
      left_inv := fun ⟨A, hA⟩ => Subtype.ext <| Matrix.ext fun i j => by
        have hv := (exists_unique_loop hn hA).choose_spec
        dsimp [mkM]
        by_cases hij : i = j
        · subst hij
          by_cases hiv : i = (exists_unique_loop hn hA).choose
          · subst hiv; simp [hv.1]
          · simp [hiv, (hA.1 i i).resolve_right fun h1 => hiv (hv.2 i h1)]
        · rcases hA.1 i j with h | h <;> grind
      right_inv := fun ⟨v, ⟨R, hR⟩⟩ => by
        have hmat : isTargetMatrix (mkM v R) :=
          ⟨fun i j => by dsimp [mkM]; split_ifs <;> simp, charpoly_mkM hn v hR⟩
        have hv : (exists_unique_loop hn hmat).choose = v := by
          have : mkM v R v v = 1 := by simp [mkM]
          grind
        refine Prod.ext hv (Subtype.ext <| funext fun i => funext fun j => propext ?_)
        have hnr : ¬ R i i := fun h => hR i (.single h)
        dsimp [mkM]
        by_cases hij : i = j
        · subst hij; simp [hnr]
        · by_cases hrij : R i j <;> simp [hij, hrij, show ¬(i = v ∧ j = v) by grind] }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.P_oeis_a367052

theorem OMA.solution : type_of% @OMA.S_oeis_a367052.main :=
  OMA.P_oeis_a367052.prove_a367052
