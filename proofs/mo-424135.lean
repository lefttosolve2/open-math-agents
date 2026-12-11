import OMAStatements.S_mo_424135
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup

open OMA.S_mo_424135

namespace OMA.P_mo_424135

-- ============================================================================
-- Section 1: Univariate Polynomials, Lagrange Projectors, and Lefschetz Traces
-- ============================================================================

lemma polyEval_polyAdd {K : Type} [Field K] (p q : Poly K) (x : K) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih q]
      ring

lemma polyEval_polySmul {K : Type} [Field K] (c : K) (p : Poly K) (x : K) :
    polyEval (polySmul c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polySmul, polyEval]
  | cons a p ih =>
    simp only [polySmul, polyEval, ih]
    ring

lemma polyEval_polyMul {K : Type} [Field K] (p q : Poly K) (x : K) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_polyAdd, polyEval_polySmul, polyEval, ih]
    ring

def lagrangeAux {K : Type} [Field K] {n : Nat} (w : Fin n → K) (r : Fin n) :
    List (Fin n) → Poly K
  | [] => [1]
  | s :: l =>
    if s = r then lagrangeAux w r l
    else
      let c := (w r - w s)⁻¹
      polyMul [-(c * w s), c] (lagrangeAux w r l)

lemma polyEval_lagrangeAux_self {K : Type} [Field K] {n : Nat}
    (w : Fin n → K) (hw : ∀ i j : Fin n, i ≠ j → w i ≠ w j)
    (r : Fin n) (l : List (Fin n)) :
    polyEval (lagrangeAux w r l) (w r) = 1 := by
  induction l with
  | nil => simp [lagrangeAux, polyEval]
  | cons s l ih =>
    simp only [lagrangeAux]
    split_ifs with hsr
    · exact ih
    · rw [polyEval_polyMul, ih, mul_one]
      have hne : w r - w s ≠ 0 := sub_ne_zero.mpr (hw r s (Ne.symm hsr))
      simp only [polyEval, mul_zero, add_zero]
      have hcalc : -((w r - w s)⁻¹ * w s) + w r * (w r - w s)⁻¹ =
          (w r - w s)⁻¹ * (w r - w s) := by ring
      rw [hcalc, inv_mul_cancel₀ hne]

lemma polyEval_lagrangeAux_ne {K : Type} [Field K] {n : Nat}
    (w : Fin n → K) (r s : Fin n) (hsr : s ≠ r) (l : List (Fin n)) (hsl : s ∈ l) :
    polyEval (lagrangeAux w r l) (w s) = 0 := by
  induction l with
  | nil => simp at hsl
  | cons t l ih =>
    simp only [lagrangeAux]
    rcases List.mem_cons.mp hsl with rfl | hmem
    · simp only [hsr, ↓reduceIte, polyEval_polyMul, polyEval, mul_zero, add_zero]
      have hzero : -((w r - w s)⁻¹ * w s) + w s * (w r - w s)⁻¹ = 0 := by ring
      rw [hzero, zero_mul]
    · split_ifs
      · exact ih hmem
      · rw [polyEval_polyMul, ih hmem, mul_zero]

lemma finSum_zero {K : Type} [Field K] {n : Nat} :
    finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

lemma finSum_add {K : Type} [Field K] {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

lemma finSum_smul {K : Type} [Field K] {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

lemma finSum_ite_eq {K : Type} [Field K] {n : Nat} (r : Fin n) (v : K) :
    finSum (fun s : Fin n => if s = r then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    cases r using Fin.cases with
    | zero =>
      simp only [finSum, ↓reduceIte]
      have htail : finSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = 0 := by
        have hfun : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = fun _ => 0 := by
          funext i
          simp [Fin.succ_ne_zero]
        rw [hfun, finSum_zero]
      rw [htail, add_zero]
    | succ j =>
      simp only [finSum]
      have h0 : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [h0, ↓reduceIte, zero_add]
      have hfun : (fun i : Fin n => if i.succ = j.succ then v else 0) =
          (fun i : Fin n => if i = j then v else 0) := by
        funext i
        simp [Fin.succ_inj]
      rw [hfun, ih j]

lemma polyApplySeq_finSum {K : Type} [Field K] {d : Nat}
    (p : Poly K) (c : Fin d → K) (f : Fin d → Nat → K) :
    polyApplySeq p (fun k => finSum (fun s => c s * f s k)) =
      finSum (fun s => c s * polyApplySeq p (f s)) := by
  induction p generalizing f with
  | nil => simp [polyApplySeq, finSum_zero]
  | cons a p ih =>
    simp only [polyApplySeq]
    rw [ih (fun s k => f s (k + 1)), ← finSum_smul, ← finSum_add]
    refine congrArg finSum (funext fun s => ?_)
    ring

lemma altSign_mul_self {K : Type} [Field K] (m : Nat) :
    altSign m * altSign m = (1 : K) := by
  induction m with
  | zero => simp [altSign]
  | succ m ih =>
    simp only [altSign]
    calc (-altSign m) * (-altSign m) = altSign m * altSign m := by ring
      _ = 1 := ih

lemma part1 {K : Type} [Field K] :
    (∀ (n : Nat) (w : Fin n → K),
      (∀ i j : Fin n, i ≠ j → w i ≠ w j) →
      ∀ r : Fin n, ∃ P : Poly K,
        polyEval P (w r) = 1 ∧ ∀ s : Fin n, s ≠ r → polyEval P (w s) = 0) ∧
    (∀ (d : Nat) (P : Fin d → Poly K) (tr1 tr2 : Fin d → Nat → K),
      (∀ r s : Fin d, polyApplySeq (P r) (tr1 s) = if s = r then tr1 r 0 else 0) →
      (∀ r s : Fin d, polyApplySeq (P r) (tr2 s) = if s = r then tr2 r 0 else 0) →
      (∀ k : Nat, finSum (fun s : Fin d => altSign s.1 * tr1 s k) =
                  finSum (fun s : Fin d => altSign s.1 * tr2 s k)) →
      ∀ r : Fin d, tr1 r 0 = tr2 r 0) := by
  refine ⟨?_, ?_⟩
  · intro n w hw r
    refine ⟨lagrangeAux w r (List.finRange n), ?_, ?_⟩
    · exact polyEval_lagrangeAux_self w hw r (List.finRange n)
    · intro s hsr
      exact polyEval_lagrangeAux_ne w r s hsr (List.finRange n) (List.mem_finRange s)
  · intro d P tr1 tr2 h1 h2 h_eq r
    have h_app := congrArg (polyApplySeq (P r)) (funext h_eq)
    rw [polyApplySeq_finSum, polyApplySeq_finSum] at h_app
    have lhs_eq : finSum (fun s : Fin d => altSign s.1 * polyApplySeq (P r) (tr1 s)) =
        altSign r.1 * tr1 r 0 := by
      have hf : (fun s : Fin d => altSign s.1 * polyApplySeq (P r) (tr1 s)) =
          (fun s : Fin d => if s = r then altSign r.1 * tr1 r 0 else 0) := by
        funext s
        rw [h1 r s]
        split_ifs with hsr
        · subst hsr; rfl
        · exact mul_zero _
      rw [hf, finSum_ite_eq]
    have rhs_eq : finSum (fun s : Fin d => altSign s.1 * polyApplySeq (P r) (tr2 s)) =
        altSign r.1 * tr2 r 0 := by
      have hf : (fun s : Fin d => altSign s.1 * polyApplySeq (P r) (tr2 s)) =
          (fun s : Fin d => if s = r then altSign r.1 * tr2 r 0 else 0) := by
        funext s
        rw [h2 r s]
        split_ifs with hsr
        · subst hsr; rfl
        · exact mul_zero _
      rw [hf, finSum_ite_eq]
    rw [lhs_eq, rhs_eq] at h_app
    have hmul := congrArg (fun z => altSign r.1 * z) h_app
    simp only [← mul_assoc, altSign_mul_self, one_mul] at hmul
    exact hmul

-- ============================================================================
-- Section 2: Rigid Monoidal Functor Trace Preservation
-- ============================================================================

lemma part2 (C D : RigidMonoidalCat) (F : RigidMonoidalFunctor C D) {X : C.Obj}
    (f : C.Hom X X) :
    D.comp F.unitIsoInv (D.comp (F.map (catTrace C f)) F.unitIso) = catTrace D (F.map f) := by
  unfold catTrace
  rw [F.map_comp, F.map_comp]
  rw [F.comp_assoc (F.map (C.ev X))]
  rw [F.comp_assoc (F.map (C.tensorHom f (C.id (C.dual X))))]
  rw [F.coev_compat X]
  rw [← F.comp_assoc (F.map (C.tensorHom f (C.id (C.dual X)))) (F.tensorIso X (C.dual X))]
  rw [F.tensorIso_natural, F.map_id]
  rw [F.comp_assoc (F.tensorIso X (C.dual X))]
  rw [← F.comp_assoc (F.map (C.ev X)) (F.tensorIso X (C.dual X))]
  rw [← F.comp_assoc F.unitIsoInv]
  rw [F.ev_compat X]
  rw [F.comp_assoc (D.ev (F.obj X))]
  refine congrArg (D.comp (D.ev (F.obj X))) ?_
  rw [← F.comp_assoc (D.tensorHom (F.map f) (D.id (F.obj (C.dual X))))]
  have hmid :
      D.comp (D.tensorHom (F.map f) (D.id (F.obj (C.dual X))))
             (D.tensorHom (D.id (F.obj X)) (F.dualIso X)) =
      D.comp (D.tensorHom (D.id (F.obj X)) (F.dualIso X))
             (D.tensorHom (F.map f) (D.id (D.dual (F.obj X)))) := by
    rw [F.tensor_id_comp, F.id_comp, F.tensor_comp_id, F.id_comp]
  rw [hmid]
  rw [F.comp_assoc (D.tensorHom (D.id (F.obj X)) (F.dualIso X))]
  rw [← F.comp_assoc (D.tensorHom (D.id (F.obj X)) (F.dualIsoInv X))]
  rw [F.tensor_id_comp, F.dual_inv_right]
  rw [← F.comp_assoc (D.tensorHom (D.id (F.obj X)) (D.id (D.dual (F.obj X)))), F.tensor_comp_id, F.id_comp]

-- ============================================================================
-- Section 3: Newton's Identities & Characteristic Polynomials in Char 0
-- ============================================================================

lemma finSum_snoc {K : Type} [Field K] {n : Nat} (f : Fin (n + 1) → K) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero =>
    simp [finSum, Fin.last]
  | succ n ih =>
    conv_lhs => rw [finSum]
    conv_rhs => rw [finSum]
    rw [ih (fun i => f i.succ)]
    have h0 : f (0 : Fin (n + 2)) = f (0 : Fin (n + 1)).castSucc := rfl
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h0, hsucc, add_assoc]
    rfl

lemma newton_a_sum {K : Type} [Field K] {n : Nat} (x : Fin (n + 1) → K) (k : Nat) :
    finSum (fun j : Fin (k + 1) =>
      altSign j.1 * elemSym (k - j.1) x * (x 0) ^ (j.1 + 1)) =
      x 0 * elemSym k (fun i => x i.succ) := by
  induction k with
  | zero =>
    cases n <;> simp [finSum, altSign, elemSym]
  | succ k ih =>
    conv_lhs => rw [finSum]
    simp only [Fin.val_zero, Fin.val_succ]
    have hhead : altSign 0 * elemSym (k + 1 - 0) x * (x 0) ^ (0 + 1) =
        x 0 * (elemSym (k + 1) (fun i => x i.succ) + x 0 * elemSym k (fun i => x i.succ)) := by
      simp only [altSign, Nat.sub_zero, elemSym, pow_one, one_mul]
      ring
    have htail : finSum (fun j : Fin (k + 1) =>
          altSign (j.1 + 1) * elemSym (k + 1 - (j.1 + 1)) x * (x 0) ^ (j.1 + 1 + 1)) =
        -(x 0) * finSum (fun j : Fin (k + 1) =>
          altSign j.1 * elemSym (k - j.1) x * (x 0) ^ (j.1 + 1)) := by
      rw [← finSum_smul]
      refine congrArg finSum (funext fun j => ?_)
      simp only [altSign, Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [hhead, htail, ih]
    ring

lemma newton_identity {K : Type} [Field K] (n k : Nat) (x : Fin n → K) :
    (k : K) * elemSym k x = newtonSum k x := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [newtonSum, finSum, elemSym]
    | succ k =>
      simp only [elemSym, mul_zero, newtonSum]
      have hf : (fun j : Fin (k + 1) =>
          altSign j.1 * elemSym (k + 1 - (j.1 + 1)) x * powSum (j.1 + 1) x) = fun _ => 0 := by
        funext j
        simp [powSum]
      rw [hf, finSum_zero]
  | succ n ih =>
    cases k with
    | zero => simp [newtonSum, finSum]
    | succ k =>
      let y : Fin n → K := fun i => x i.succ
      have hunf : newtonSum (k + 1) x =
          finSum (fun j : Fin (k + 1) =>
            altSign j.1 * elemSym (k - j.1) x * (x 0) ^ (j.1 + 1)) +
          finSum (fun j : Fin (k + 1) =>
            altSign j.1 * elemSym (k - j.1) x * powSum (j.1 + 1) y) := by
        unfold newtonSum
        rw [← finSum_add]
        refine congrArg finSum (funext fun j => ?_)
        simp only [Nat.succ_sub_succ_eq_sub, powSum]
        change altSign j.1 * elemSym (k - j.1) x * ((x 0) ^ (j.1 + 1) + powSum (j.1 + 1) y) = _
        ring
      rw [hunf, newton_a_sum x k]
      have hS2 : finSum (fun j : Fin (k + 1) =>
            altSign j.1 * elemSym (k - j.1) x * powSum (j.1 + 1) y) =
          newtonSum (k + 1) y + x 0 * newtonSum k y := by
        rw [finSum_snoc]
        have hlast : altSign (Fin.last k).1 * elemSym (k - (Fin.last k).1) x *
              powSum ((Fin.last k).1 + 1) y =
            altSign k * elemSym 0 y * powSum (k + 1) y := by
          cases n <;> simp [Fin.last, elemSym]
        have hinit : finSum (fun j : Fin k =>
              altSign j.castSucc.1 * elemSym (k - j.castSucc.1) x *
                powSum (j.castSucc.1 + 1) y) =
            finSum (fun j : Fin k =>
              altSign j.1 * elemSym (k + 1 - (j.1 + 1)) y * powSum (j.1 + 1) y) +
            x 0 * finSum (fun j : Fin k =>
              altSign j.1 * elemSym (k - (j.1 + 1)) y * powSum (j.1 + 1) y) := by
          rw [← finSum_smul, ← finSum_add]
          refine congrArg finSum (funext fun j => ?_)
          have hj : j.1 < k := j.isLt
          have hsub : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
          have he : elemSym (k - j.1) x =
              elemSym (k + 1 - (j.1 + 1)) y + x 0 * elemSym (k - (j.1 + 1)) y := by
            rw [Nat.succ_sub_succ_eq_sub, hsub, elemSym]
          simp only [Fin.coe_castSucc, he]
          ring
        rw [hlast, hinit]
        have hnewton1 : newtonSum (k + 1) y =
            finSum (fun j : Fin k =>
              altSign j.1 * elemSym (k + 1 - (j.1 + 1)) y * powSum (j.1 + 1) y) +
            altSign k * elemSym 0 y * powSum (k + 1) y := by
          unfold newtonSum
          rw [finSum_snoc]
          simp [Fin.last]
        rw [hnewton1]
        unfold newtonSum
        ring
      rw [hS2, ← ih (k + 1) y, ← ih k y]
      simp only [elemSym, Nat.cast_add, Nat.cast_one]
      change ((k : K) + 1) * (elemSym (k + 1) y + x 0 * elemSym k y) =
        x 0 * elemSym k y + (((k : K) + 1) * elemSym (k + 1) y + x 0 * ((k : K) * elemSym k y))
      ring

lemma elemSym_eq_zero_of_lt {K : Type} [Field K] :
    ∀ {n k : Nat} (x : Fin n → K), n < k → elemSym k x = 0
  | 0, 0, _, h => by omega
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | n + 1, k + 1, x, h => by
    have hk1 : n < k + 1 := by omega
    have hk0 : n < k := by omega
    simp only [elemSym, elemSym_eq_zero_of_lt (fun i => x i.succ) hk1,
      elemSym_eq_zero_of_lt (fun i => x i.succ) hk0, mul_zero, add_zero]

lemma polyCoeff_polyAdd {K : Type} [Field K] (p q : Poly K) (i : Nat) :
    polyCoeff (polyAdd p q) i = polyCoeff p i + polyCoeff q i := by
  induction p generalizing q i with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases i with
      | zero => simp [polyAdd, polyCoeff]
      | succ i => simp [polyAdd, polyCoeff, ih]

lemma polyCoeff_polySmul {K : Type} [Field K] (c : K) (p : Poly K) (i : Nat) :
    polyCoeff (polySmul c p) i = c * polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polySmul, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => simp [polySmul, polyCoeff]
    | succ i => simp [polySmul, polyCoeff, ih]

lemma polyCoeff_zero_singleton {K : Type} [Field K] (i : Nat) :
    polyCoeff ([0] : Poly K) i = 0 := by
  cases i <;> rfl

lemma polyCoeff_mul_lin {K : Type} [Field K] (b : K) (q : Poly K) (i : Nat) :
    polyCoeff (polyMul [b, 1] q) i =
      b * polyCoeff q i + (match i with | 0 => 0 | j + 1 => polyCoeff q j) := by
  simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polySmul, one_mul]
  cases i with
  | zero =>
    simp [polyCoeff]
  | succ j =>
    simp [polyCoeff, polyCoeff_polyAdd, polyCoeff_polySmul, polyMul, polyCoeff_zero_singleton]

lemma polyCoeff_charPolyOfRoots {K : Type} [Field K] :
    ∀ {n : Nat} (x : Fin n → K) (i : Nat),
      polyCoeff (charPolyOfRoots x) i =
        if i ≤ n then altSign (n - i) * elemSym (n - i) x else 0
  | 0, x, 0 => by simp [charPolyOfRoots, polyCoeff, altSign, elemSym]
  | 0, x, i + 1 => by simp [charPolyOfRoots, polyCoeff]
  | n + 1, x, i => by
    let y : Fin n → K := fun j => x j.succ
    have hchar : charPolyOfRoots x = polyMul [-x 0, 1] (charPolyOfRoots y) := rfl
    rw [hchar, polyCoeff_mul_lin]
    cases i with
    | zero =>
      have ih0 := polyCoeff_charPolyOfRoots y 0
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at ih0
      rw [ih0, add_zero]
      have he0 : elemSym (n + 1) x = x 0 * elemSym n y := by
        change elemSym (n + 1) y + x 0 * elemSym n y = x 0 * elemSym n y
        rw [elemSym_eq_zero_of_lt y (Nat.lt_succ_self n), zero_add]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, he0, altSign]
      ring
    | succ j =>
      dsimp only
      have ih1 := polyCoeff_charPolyOfRoots y (j + 1)
      have ih0 := polyCoeff_charPolyOfRoots y j
      rw [ih1, ih0]
      by_cases hjn : j + 1 ≤ n + 1
      · simp only [hjn, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
        have hjn0 : j ≤ n := Nat.le_of_succ_le_succ hjn
        simp only [hjn0, ↓reduceIte]
        by_cases hj1 : j + 1 ≤ n
        · simp only [hj1, ↓reduceIte]
          have hsub : n - j = (n - (j + 1)) + 1 := by omega
          have he : elemSym (n - j) x =
              elemSym (n - j) y + x 0 * elemSym (n - (j + 1)) y := by
            rw [hsub, elemSym]
          rw [he, hsub]
          simp only [altSign]
          ring
        · have hjeq : j = n := by omega
          subst hjeq
          cases j <;> simp [hj1, Nat.sub_self, altSign, elemSym]
      · have hj1 : ¬ (j + 1 ≤ n) := by omega
        have hj0 : ¬ (j ≤ n) := by omega
        simp [hjn, hj1, hj0]

lemma part3 {K : Type} [Field K] :
    (∀ (n k : Nat) (x : Fin n → K), (k : K) * elemSym k x = newtonSum k x) ∧
    (CharZeroField K → ∀ (n : Nat) (lam mu : Fin n → K),
      (∀ j : Nat, 1 ≤ j → j ≤ n → powSum j lam = powSum j mu) →
      (∀ k : Nat, elemSym k lam = elemSym k mu) ∧
      polyEquiv (charPolyOfRoots lam) (charPolyOfRoots mu)) := by
  refine ⟨newton_identity, ?_⟩
  intro hchar n lam mu hpow
  have helem : ∀ k : Nat, elemSym k lam = elemSym k mu := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => cases n <;> simp [elemSym]
      | succ k =>
        by_cases hkn : n < k + 1
        · rw [elemSym_eq_zero_of_lt lam hkn, elemSym_eq_zero_of_lt mu hkn]
        · have hk_le : k + 1 ≤ n := Nat.le_of_not_lt hkn
          have hnewt : newtonSum (k + 1) lam = newtonSum (k + 1) mu := by
            unfold newtonSum
            refine congrArg finSum (funext fun j => ?_)
            have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
            have hj2 : j.1 + 1 ≤ n := Nat.le_trans j.isLt hk_le
            have hlt : k + 1 - (j.1 + 1) < k + 1 := by omega
            rw [ih _ hlt, hpow _ hj1 hj2]
          have h1 := newton_identity n (k + 1) lam
          have h2 := newton_identity n (k + 1) mu
          rw [hnewt, ← h2] at h1
          have hnz : ((k + 1 : Nat) : K) ≠ 0 := hchar (k + 1) (Nat.succ_ne_zero k)
          exact mul_left_cancel₀ hnz h1
  refine ⟨helem, ?_⟩
  intro i
  rw [polyCoeff_charPolyOfRoots, polyCoeff_charPolyOfRoots, helem]

-- ============================================================================
-- Section 4: Characteristic-0 G-Representations
-- ============================================================================

lemma listSum_perm {K : Type} [Field K] {l1 l2 : List K} (h : l1.Perm l2) :
    listSum l1 = listSum l2 := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [listSum, ih]
  | swap a b l => simp [listSum]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma listSum_const {K : Type} [Field K] (l : List K) (c : K) :
    listSum (l.map (fun _ => c)) = (l.length : K) * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ l ih =>
    simp only [List.map_cons, listSum, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma listSum_map_const {α K : Type} [Field K] (l : List α) (c : K) :
    listSum (l.map (fun _ => c)) = (l.length : K) * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ l ih =>
    simp only [List.map_cons, listSum, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma listSum_map_add {α K : Type} [Field K] (l : List α) (f g : α → K) :
    listSum (l.map (fun x => f x + g x)) =
      listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    ring

lemma listSum_map_smul {α K : Type} [Field K] (l : List α) (c : K) (f : α → K) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    ring

lemma elems_length_ne_zero {G : Type} (gG : FiniteGroup G) : gG.elems.length ≠ 0 := by
  intro h
  have hnil : gG.elems = [] := List.length_eq_zero_iff.mp h
  have hmem := gG.mem_elems gG.one
  rw [hnil] at hmem
  exact absurd hmem (List.not_mem_nil)

lemma fg_inv_mul {G : Type} (gG : FiniteGroup G) (a b : G) :
    gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  have h1 : gG.mul (gG.mul a b) (gG.mul (gG.inv b) (gG.inv a)) = gG.one := by
    rw [gG.mul_assoc, ← gG.mul_assoc b, gG.mul_inv_cancel, gG.one_mul, gG.mul_inv_cancel]
  calc gG.inv (gG.mul a b)
      = gG.mul (gG.inv (gG.mul a b)) gG.one := (gG.mul_one _).symm
    _ = gG.mul (gG.inv (gG.mul a b)) (gG.mul (gG.mul a b) (gG.mul (gG.inv b) (gG.inv a))) := by
        rw [h1]
    _ = gG.mul (gG.mul (gG.inv (gG.mul a b)) (gG.mul a b)) (gG.mul (gG.inv b) (gG.inv a)) := by
        rw [← gG.mul_assoc]
    _ = gG.mul gG.one (gG.mul (gG.inv b) (gG.inv a)) := by rw [gG.inv_mul_cancel]
    _ = gG.mul (gG.inv b) (gG.inv a) := gG.one_mul _

lemma fg_mul_left_inj {G : Type} (gG : FiniteGroup G) (h : G) :
    Function.Injective (fun u => gG.mul h u) := by
  intro u1 u2 hu
  have h2 := congrArg (fun x => gG.mul (gG.inv h) x) hu
  simp only [← gG.mul_assoc, gG.inv_mul_cancel, gG.one_mul] at h2
  exact h2

lemma elems_map_mul_perm {G : Type} [DecidableEq G] (gG : FiniteGroup G) (h : G) :
    (gG.elems.map (fun u => gG.mul h u)).Perm gG.elems := by
  rw [List.perm_iff_count]
  intro x
  have hnodup1 : (gG.elems.map (fun u => gG.mul h u)).Nodup :=
    gG.nodup_elems.map (fg_mul_left_inj gG h)
  have hmem1 : x ∈ gG.elems.map (fun u => gG.mul h u) := by
    refine List.mem_map.mpr ⟨gG.mul (gG.inv h) x, gG.mem_elems _, ?_⟩
    rw [← gG.mul_assoc, gG.mul_inv_cancel, gG.one_mul]
  have hmem2 : x ∈ gG.elems := gG.mem_elems x
  rw [List.count_eq_one_of_mem hnodup1 hmem1, List.count_eq_one_of_mem gG.nodup_elems hmem2]

lemma act_listSum {G K : Type} [Field K] {gG : FiniteGroup G} {d : Nat}
    (ρ : LinRep G gG K d) (h : G) (l : List (Fin d → K)) (i : Fin d) :
    ρ.act h (fun j => listSum (l.map (fun w => w j))) i =
      listSum (l.map (fun w => ρ.act h w i)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, listSum]
    rw [ρ.act_zero]
  | cons w l ih =>
    simp only [List.map_cons, listSum]
    have hfun : (fun j : Fin d => w j + listSum (l.map (fun w' => w' j))) =
        (fun j : Fin d => w j + (fun j' => listSum (l.map (fun w' => w' j'))) j) := rfl
    rw [hfun, ρ.act_add]
    dsimp only
    rw [ih]

lemma charInner_finSum_left {G K : Type} [Field K] (gG : FiniteGroup G)
    {t : Nat} (c : Fin t → K) (f : Fin t → G → K) (ψ : G → K) :
    charInner gG (fun g => finSum (fun j : Fin t => c j * f j g)) ψ =
      finSum (fun j : Fin t => c j * charInner gG (f j) ψ) := by
  induction t with
  | zero =>
    unfold charInner
    simp only [finSum, zero_mul]
    rw [listSum_map_const, mul_zero]
  | succ t ih =>
    unfold charInner
    have hfun : (fun g => finSum (fun j : Fin (t + 1) => c j * f j g) * ψ (gG.inv g)) =
        (fun g => c 0 * (f 0 g * ψ (gG.inv g)) +
          finSum (fun j : Fin t => c j.succ * f j.succ g) * ψ (gG.inv g)) := by
      funext g
      simp only [finSum]
      ring
    simp only [hfun, listSum_map_add, listSum_map_smul]
    have ih' := ih (fun j => c j.succ) (fun j => f j.succ)
    unfold charInner at ih'
    rw [ih']
    rfl

lemma natCast_inj_of_charZero {K : Type} [Field K] (hK : CharZeroField K)
    {a b : Nat} (h : (a : K) = (b : K)) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    have hdiff : ((b - a : Nat) : K) = 0 := by
      have hsum : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
      have hcast : ((a + (b - a) : Nat) : K) = (b : K) := congrArg Nat.cast hsum
      rw [Nat.cast_add, h] at hcast
      exact add_left_cancel (a := (b : K)) (b := ((b - a : Nat) : K)) (c := 0) (by rw [hcast, add_zero])
    exact hK (b - a) (by omega) hdiff
  · exact hab
  · exfalso
    have hdiff : ((a - b : Nat) : K) = 0 := by
      have hsum : b + (a - b) = a := Nat.add_sub_of_le (Nat.le_of_lt hab)
      have hcast : ((b + (a - b) : Nat) : K) = (a : K) := congrArg Nat.cast hsum
      rw [Nat.cast_add, ← h] at hcast
      exact add_left_cancel (a := (a : K)) (b := ((a - b : Nat) : K)) (c := 0) (by rw [hcast, add_zero])
    exact hK (a - b) (by omega) hdiff

lemma part4 (G K : Type) [DecidableEq G] [Field K] (gG : FiniteGroup G)
    (hK : CharZeroField K) :
    (∀ (d : Nat) (ρ : LinRep G gG K d) (W : (Fin d → K) → Prop)
      (π : (Fin d → K) → (Fin d → K)),
      (∀ v, W v → ∀ g, W (ρ.act g v)) →
      (∀ v, W v → π v = v) →
      (∀ v, W (π v)) →
      (∀ v, W v → maschkeAvg ρ π v = v) ∧
      (∀ h v, maschkeAvg ρ π (ρ.act h v) = ρ.act h (maschkeAvg ρ π v))) ∧
    (∀ (t : Nat) (irred : Fin t → G → K) (a b : Fin t → Nat) (χV χW : G → K),
      (∀ i j : Fin t, charInner gG (irred i) (irred j) = if i = j then (gG.elems.length : K) else 0) →
      (∀ g : G, χV g = finSum (fun i : Fin t => (a i : K) * irred i g)) →
      (∀ g : G, χW g = finSum (fun i : Fin t => (b i : K) * irred i g)) →
      (∀ g : G, χV g = χW g) →
      ∀ i : Fin t, a i = b i) := by
  have hlen : (gG.elems.length : K) ≠ 0 := hK gG.elems.length (elems_length_ne_zero gG)
  refine ⟨?_, ?_⟩
  · intro d ρ W π hW_inv hπ_fix _
    refine ⟨?_, ?_⟩
    · intro v hv
      funext i
      unfold maschkeAvg
      have hmap : gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) v)) i) =
          gG.elems.map (fun _ => v i) := by
        refine List.map_congr_left fun g _ => ?_
        have h1 : W (ρ.act (gG.inv g) v) := hW_inv v hv (gG.inv g)
        rw [hπ_fix _ h1, ← ρ.act_mul, gG.mul_inv_cancel, ρ.act_one]
      rw [hmap, listSum_map_const, ← mul_assoc, inv_mul_cancel₀ hlen, one_mul]
    · intro h v
      funext i
      unfold maschkeAvg
      have hperm : (gG.elems.map (fun u => ρ.act (gG.mul h u) (π (ρ.act (gG.inv (gG.mul h u)) (ρ.act h v))) i)).Perm
          (gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) (ρ.act h v))) i)) := by
        have hmap_eq : gG.elems.map (fun u => ρ.act (gG.mul h u) (π (ρ.act (gG.inv (gG.mul h u)) (ρ.act h v))) i) =
            (gG.elems.map (fun u => gG.mul h u)).map (fun g => ρ.act g (π (ρ.act (gG.inv g) (ρ.act h v))) i) := by
          rw [List.map_map]; rfl
        rw [hmap_eq]
        exact (elems_map_mul_perm gG h).map _
      rw [← listSum_perm hperm]
      have hterm : gG.elems.map (fun u => ρ.act (gG.mul h u) (π (ρ.act (gG.inv (gG.mul h u)) (ρ.act h v))) i) =
          gG.elems.map (fun u => ρ.act h (ρ.act u (π (ρ.act (gG.inv u) v))) i) := by
        refine List.map_congr_left fun u _ => ?_
        rw [fg_inv_mul gG h u, ρ.act_mul (gG.inv u) (gG.inv h), ← ρ.act_mul (gG.inv h) h,
          gG.inv_mul_cancel, ρ.act_one, ρ.act_mul h u]
      rw [hterm]
      have hlist : gG.elems.map (fun u => ρ.act h (ρ.act u (π (ρ.act (gG.inv u) v))) i) =
          (gG.elems.map (fun u => ρ.act u (π (ρ.act (gG.inv u) v)))).map (fun w => ρ.act h w i) := by
        rw [List.map_map]; rfl
      rw [hlist, ← act_listSum ρ h]
      have hinner : (fun j : Fin d => listSum ((gG.elems.map (fun u => ρ.act u (π (ρ.act (gG.inv u) v)))).map (fun w => w j))) =
          (fun j : Fin d => listSum (gG.elems.map (fun u => ρ.act u (π (ρ.act (gG.inv u) v)) j))) := by
        funext j; rw [List.map_map]; rfl
      rw [hinner, ρ.act_smul]
  · intro t irred a b χV χW horth hV hW hVW i
    have heq_inner : charInner gG χV (irred i) = charInner gG χW (irred i) := by
      unfold charInner
      congr 1
      refine List.map_congr_left fun g _ => ?_
      rw [hVW g]
    have hV' : charInner gG χV (irred i) = (a i : K) * (gG.elems.length : K) := by
      have hfun : χV = fun g => finSum (fun j : Fin t => (a j : K) * irred j g) := funext hV
      rw [hfun, charInner_finSum_left]
      have hsum : (fun j : Fin t => (a j : K) * charInner gG (irred j) (irred i)) =
          (fun j : Fin t => if j = i then (a i : K) * (gG.elems.length : K) else 0) := by
        funext j
        rw [horth j i]
        split_ifs with hji
        · subst hji; rfl
        · exact mul_zero _
      rw [hsum, finSum_ite_eq]
    have hW' : charInner gG χW (irred i) = (b i : K) * (gG.elems.length : K) := by
      have hfun : χW = fun g => finSum (fun j : Fin t => (b j : K) * irred j g) := funext hW
      rw [hfun, charInner_finSum_left]
      have hsum : (fun j : Fin t => (b j : K) * charInner gG (irred j) (irred i)) =
          (fun j : Fin t => if j = i then (b i : K) * (gG.elems.length : K) else 0) := by
        funext j
        rw [horth j i]
        split_ifs with hji
        · subst hji; rfl
        · exact mul_zero _
      rw [hsum, finSum_ite_eq]
    rw [hV', hW'] at heq_inner
    exact natCast_inj_of_charZero hK (mul_right_cancel₀ hlen heq_inner)

end OMA.P_mo_424135

theorem OMA.solution : type_of% @OMA.S_mo_424135.main := by
  refine ⟨fun K _ => OMA.P_mo_424135.part1, ?_, ?_, ?_⟩
  · exact OMA.P_mo_424135.part2
  · exact fun K _ => OMA.P_mo_424135.part3
  · exact fun G K _ _ gG hK => OMA.P_mo_424135.part4 G K gG hK
