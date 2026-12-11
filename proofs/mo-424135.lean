import OMAStatements.S_mo_424135

/-!
# Proof of Comparison of Crystalline and Étale Cohomology as G-Representations (mo-424135)

Constructive, zero-`Classical.choice` proof of all four parts of `OMA.S_mo_424135.main`:
1. Lagrange interpolation projectors & Katz–Messing Weil-independence of traces.
2. Strong rigid monoidal functor trace preservation (`M_1 → M_2`).
3. Newton's identities & characteristic polynomial equality in characteristic `0`.
4. Maschke averaging & characteristic-0 character multiplicity uniqueness.
-/

namespace OMA.P_mo_424135

open OMA.S_mo_424135

-- ============================================================================
-- Section 1: Polynomial Evaluation, Fin Sums, and Part 1 (Katz-Messing)
-- ============================================================================

private theorem polyEval_add {K : Type} [Field K] (p q : Poly K) (x : K) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih q, mul_add]
      rw [add_assoc, add_left_comm b (x * polyEval p x), ← add_assoc, ← add_assoc]

private theorem polyEval_smul {K : Type} [Field K] (c : K) (p : Poly K) (x : K) :
    polyEval (polySmul c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polySmul, polyEval]
  | cons a p ih =>
    simp only [polySmul, polyEval, ih, mul_add, mul_left_comm]

private theorem polyEval_mul {K : Type} [Field K] (p q : Poly K) (x : K) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_smul, polyEval, ih, zero_add, add_mul, mul_assoc]

private theorem lagrange_exists {K : Type} [Field K] :
    ∀ (n : Nat) (w : Fin n → K),
      (∀ i j : Fin n, i ≠ j → w i ≠ w j) →
      ∀ r : Fin n, ∃ P : Poly K,
        polyEval P (w r) = 1 ∧ ∀ s : Fin n, s ≠ r → polyEval P (w s) = 0
  | 0, _, _, r => Fin.elim0 r
  | n + 1, w, hdist, r => by
    cases r using Fin.cases with
    | zero =>
      -- Build P(T) = ∏_{i : Fin n} (T - w i.succ) / (w 0 - w i.succ)
      have hprod : ∀ (m : Nat) (u : Fin m → K) (c : K),
          (∀ i : Fin m, c ≠ u i) →
          ∃ P : Poly K, polyEval P c = 1 ∧ ∀ i : Fin m, polyEval P (u i) = 0 := by
        intro m
        induction m with
        | zero =>
          intro _ _ _
          exact ⟨[1], by simp [polyEval], fun i => Fin.elim0 i⟩
        | succ m ih =>
          intro u c hc
          obtain ⟨P', hP'c, hP'u⟩ := ih (fun i => u i.succ) c (fun i => hc i.succ)
          have hne : c - u 0 ≠ 0 := sub_ne_zero.mpr (hc 0)
          let Q : Poly K := polySmul (c - u 0)⁻¹ [-u 0, 1]
          refine ⟨polyMul Q P', ?_, ?_⟩
          · rw [polyEval_mul, polyEval_smul, hP'c, mul_one]
            simp only [polyEval, mul_zero, add_zero, mul_one]
            rw [add_comm (-u 0) c, ← sub_eq_add_neg, inv_mul_cancel₀ hne]
          · intro i
            cases i using Fin.cases with
            | zero =>
              rw [polyEval_mul, polyEval_smul]
              simp only [polyEval, mul_zero, add_zero, mul_one, neg_add_cancel, mul_zero, zero_mul]
            | succ i =>
              rw [polyEval_mul, hP'u i, mul_zero]
      obtain ⟨P, hP0, hPs⟩ := hprod n (fun i => w i.succ) (w 0)
        (fun i => hdist 0 i.succ (Fin.succ_ne_zero i).symm)
      refine ⟨P, hP0, ?_⟩
      intro s hs
      cases s using Fin.cases with
      | zero => exact absurd rfl hs
      | succ i => exact hPs i
    | succ r' =>
      have hdist' : ∀ i j : Fin n, i ≠ j → w i.succ ≠ w j.succ :=
        fun i j hij => hdist i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))
      obtain ⟨P', hP'r, hP's⟩ := lagrange_exists n (fun i => w i.succ) hdist' r'
      have hne : w r'.succ - w 0 ≠ 0 :=
        sub_ne_zero.mpr (hdist r'.succ 0 (Fin.succ_ne_zero r'))
      let Q : Poly K := polySmul (w r'.succ - w 0)⁻¹ [-w 0, 1]
      refine ⟨polyMul Q P', ?_, ?_⟩
      · rw [polyEval_mul, polyEval_smul, hP'r, mul_one]
        simp only [polyEval, mul_zero, add_zero, mul_one]
        rw [add_comm (-w 0) (w r'.succ), ← sub_eq_add_neg, inv_mul_cancel₀ hne]
      · intro s hs
        cases s using Fin.cases with
        | zero =>
          rw [polyEval_mul, polyEval_smul]
          simp only [polyEval, mul_zero, add_zero, mul_one, neg_add_cancel, mul_zero, zero_mul]
        | succ s' =>
          have hne' : s' ≠ r' := fun h => hs (congrArg Fin.succ h)
          rw [polyEval_mul, hP's s' hne', mul_zero]

private theorem finSum_add {K : Type} [Field K] :
    ∀ {n : Nat} (f g : Fin n → K),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    simp only [finSum, finSum_add]
    rw [add_assoc, add_left_comm (g 0) (finSum (fun i => f i.succ)), ← add_assoc, ← add_assoc]

private theorem finSum_mul_left {K : Type} [Field K] :
    ∀ {n : Nat} (c : K) (f : Fin n → K),
      finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => (mul_zero _).symm
  | _ + 1, c, f => by
    simp only [finSum, finSum_mul_left, mul_add]

private theorem finSum_zero {K : Type} [Field K] :
    ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [finSum, finSum_zero, add_zero]

private theorem finSum_ite_eq {K : Type} [Field K] :
    ∀ {n : Nat} (r : Fin n) (v : K),
      finSum (fun s : Fin n => if s = r then v else 0) = v
  | 0, r, _ => Fin.elim0 r
  | n + 1, r, v => by
    cases r using Fin.cases with
    | zero =>
      simp only [finSum, ↓reduceIte]
      have hfun : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = fun _ => 0 := by
        funext i
        exact if_neg (Fin.succ_ne_zero i)
      rw [hfun, finSum_zero, add_zero]
    | succ r' =>
      simp only [finSum, if_neg (Fin.succ_ne_zero r').symm, zero_add]
      have hfun : (fun i : Fin n => if i.succ = r'.succ then v else 0) =
          (fun i : Fin n => if i = r' then v else 0) := by
        funext i
        by_cases h : i = r'
        · subst h; simp
        · have h' : i.succ ≠ r'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, h']
      rw [hfun]
      exact finSum_ite_eq r' v

private theorem polyApplySeq_finSum {K : Type} [Field K] {d : Nat}
    (P : Poly K) (f : Fin d → Nat → K) :
    polyApplySeq P (fun k => finSum (fun s : Fin d => f s k)) =
      finSum (fun s : Fin d => polyApplySeq P (f s)) := by
  induction P generalizing f with
  | nil =>
    simp only [polyApplySeq]
    exact finSum_zero.symm
  | cons c P ih =>
    simp only [polyApplySeq, ← finSum_mul_left, ih (fun s k => f s (k + 1)), ← finSum_add]

private theorem polyApplySeq_mul_left {K : Type} [Field K]
    (P : Poly K) (a : K) (t : Nat → K) :
    polyApplySeq P (fun k => a * t k) = a * polyApplySeq P t := by
  induction P generalizing t with
  | nil => simp [polyApplySeq]
  | cons c P ih =>
    simp only [polyApplySeq, ih (fun k => t (k + 1)), mul_add, mul_left_comm]

private theorem altSign_sq {K : Type} [Field K] : ∀ r : Nat, altSign (K := K) r * altSign r = 1
  | 0 => mul_one 1
  | r + 1 => by simp only [altSign, neg_mul_neg, altSign_sq r]

private theorem part1 (K : Type) [Field K] :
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
  refine ⟨lagrange_exists, ?_⟩
  intro d P tr1 tr2 hP1 hP2 hlef r
  have h1 : polyApplySeq (P r) (fun k => finSum (fun s : Fin d => altSign s.1 * tr1 s k)) =
      altSign r.1 * tr1 r 0 := by
    rw [polyApplySeq_finSum]
    have hfun : (fun s : Fin d => polyApplySeq (P r) (fun k => altSign s.1 * tr1 s k)) =
        (fun s : Fin d => if s = r then altSign r.1 * tr1 r 0 else 0) := by
      funext s
      rw [polyApplySeq_mul_left, hP1 r s]
      by_cases hs : s = r
      · subst hs; simp
      · simp [hs]
    rw [hfun, finSum_ite_eq]
  have h2 : polyApplySeq (P r) (fun k => finSum (fun s : Fin d => altSign s.1 * tr2 s k)) =
      altSign r.1 * tr2 r 0 := by
    rw [polyApplySeq_finSum]
    have hfun : (fun s : Fin d => polyApplySeq (P r) (fun k => altSign s.1 * tr2 s k)) =
        (fun s : Fin d => if s = r then altSign r.1 * tr2 r 0 else 0) := by
      funext s
      rw [polyApplySeq_mul_left, hP2 r s]
      by_cases hs : s = r
      · subst hs; simp
      · simp [hs]
    rw [hfun, finSum_ite_eq]
  have hseq : (fun k => finSum (fun s : Fin d => altSign s.1 * tr1 s k)) =
      (fun k => finSum (fun s : Fin d => altSign s.1 * tr2 s k)) := funext hlef
  have heq : altSign r.1 * tr1 r 0 = altSign r.1 * tr2 r 0 := by
    rw [← h1, ← h2, hseq]
  have hmul := congrArg (fun x => altSign r.1 * x) heq
  rw [← mul_assoc, ← mul_assoc, altSign_sq r.1, one_mul, one_mul] at hmul
  exact hmul

-- ============================================================================
-- Section 2: Part 2 — Rigid Monoidal Functor Trace Preservation (M_1 → M_2)
-- ============================================================================

private theorem part2 (C D : RigidMonoidalCat) (F : RigidMonoidalFunctor C D)
    {X : C.Obj} (f : C.Hom X X) :
    D.comp F.unitIsoInv (D.comp (F.map (catTrace C f)) F.unitIso) = catTrace D (F.map f) := by
  simp only [catTrace]
  rw [F.map_comp, F.map_comp]
  rw [F.comp_assoc (F.map (C.ev X)), F.comp_assoc (F.map (C.tensorHom f (C.id (C.dual X)))),
    F.coev_compat X]
  rw [← F.comp_assoc (F.map (C.tensorHom f (C.id (C.dual X)))) (F.tensorIso X (C.dual X)),
    F.tensorIso_natural f (C.id (C.dual X)), F.map_id (C.dual X)]
  rw [F.comp_assoc (F.tensorIso X (C.dual X)),
    ← F.comp_assoc (F.map (C.ev X)) (F.tensorIso X (C.dual X)),
    ← F.comp_assoc F.unitIsoInv (D.comp (F.map (C.ev X)) (F.tensorIso X (C.dual X))),
    F.ev_compat X]
  rw [F.comp_assoc (D.ev (F.obj X)),
    ← F.comp_assoc (D.tensorHom (D.id (F.obj X)) (F.dualIsoInv X))
      (D.tensorHom (F.map f) (D.id (F.obj (C.dual X)))),
    F.tensor_comp_id (F.map f) (D.id (F.obj X)) (F.dualIsoInv X), F.id_comp]
  rw [← F.comp_assoc (D.tensorHom (F.map f) (F.dualIsoInv X))
      (D.tensorHom (D.id (F.obj X)) (F.dualIso X)),
    F.tensor_id_comp (F.map f) (F.dualIso X) (F.dualIsoInv X), F.dual_inv_right X]

-- ============================================================================
-- Section 3: Part 3 — Newton's Identities & Characteristic Polynomials
-- ============================================================================

private theorem elemSym_eq_zero_of_gt {K : Type} [Field K] :
    ∀ {n k : Nat} (x : Fin n → K), n < k → elemSym k x = 0
  | 0, 0, _, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _, _ => rfl
  | n + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, x, h => by
    simp only [elemSym]
    rw [elemSym_eq_zero_of_gt (fun i => x i.succ) (by omega),
      elemSym_eq_zero_of_gt (fun i => x i.succ) (by omega), mul_zero, add_zero]

private theorem finSum_succ_first {K : Type} [Field K] {k : Nat} (f : Fin (k + 1) → K) :
    finSum f = f 0 + finSum (fun i : Fin k => f i.succ) := rfl

private theorem newton_identity {K : Type} [Field K] :
    ∀ (n k : Nat) (x : Fin n → K), (k : K) * elemSym k x = newtonSum k x
  | 0, k, x => by
    cases k with
    | zero => simp [newtonSum, finSum]
    | succ k =>
      simp only [elemSym, mul_zero, newtonSum]
      have hfun : (fun j : Fin (k + 1) =>
          altSign j.1 * elemSym (k + 1 - (j.1 + 1)) x * powSum (j.1 + 1) x) = fun _ => 0 := by
        funext j
        simp [powSum]
      rw [hfun, finSum_zero]
  | n + 1, 0, x => by
    simp [newtonSum, finSum]
  | n + 1, k + 1, x => by
    let a : K := x 0
    let x' : Fin n → K := fun i => x i.succ
    have ih1 : ((k + 1 : Nat) : K) * elemSym (k + 1) x' = newtonSum (k + 1) x' :=
      newton_identity n (k + 1) x'
    have ih2 : (k : K) * elemSym k x' = newtonSum k x' :=
      newton_identity n k x'
    -- Split newtonSum (k + 1) x into four sums:
    -- S1 = newtonSum (k + 1) x' = (k + 1) * e_{k+1}(x')
    -- S2 = a * newtonSum k x' = a * k * e_k(x')
    -- T1 = ∑_{j=0}^k (-1)^j e_{k-j}(x') a^{j+1}
    -- T2 = ∑_{j=0}^{k-1} (-1)^j a e_{k-1-j}(x') a^{j+1}
    -- where T1 + T2 telescopes to a * e_k(x')!
    have htelescope : ∀ (m : Nat),
        finSum (fun j : Fin (m + 1) => altSign j.1 * elemSym (m - j.1) x' * a ^ (j.1 + 1)) +
        finSum (fun j : Fin m => altSign j.1 * (a * elemSym (m - (j.1 + 1)) x') * a ^ (j.1 + 1)) =
        a * elemSym m x' := by
      intro m
      rw [finSum_succ_first]
      simp only [Fin.val_zero, Fin.val_succ, altSign, one_mul, Nat.sub_zero, Nat.zero_add, pow_one,
        mul_comm (elemSym m x') a]
      rw [add_assoc]
      have hcancel :
          finSum (fun j : Fin m => -altSign j.1 * elemSym (m - (j.1 + 1)) x' * a ^ (j.1 + 1 + 1)) +
          finSum (fun j : Fin m => altSign j.1 * (a * elemSym (m - (j.1 + 1)) x') * a ^ (j.1 + 1)) = 0 := by
        rw [← finSum_add]
        have hzero : (fun j : Fin m =>
            -altSign j.1 * elemSym (m - (j.1 + 1)) x' * a ^ (j.1 + 1 + 1) +
            altSign j.1 * (a * elemSym (m - (j.1 + 1)) x') * a ^ (j.1 + 1)) = fun _ => 0 := by
          funext j
          simp only [neg_mul, pow_succ]
          have h1 : altSign j.1 * (a * elemSym (m - (j.1 + 1)) x') * (a ^ j.1 * a) =
              altSign j.1 * elemSym (m - (j.1 + 1)) x' * (a ^ j.1 * a * a) := by
            rw [mul_comm a (elemSym (m - (j.1 + 1)) x'), ← mul_assoc (altSign j.1),
              mul_assoc (altSign j.1 * elemSym (m - (j.1 + 1)) x') a,
              mul_comm a (a ^ j.1 * a)]
          rw [h1, neg_add_cancel]
        rw [hzero, finSum_zero]
      rw [hcancel, add_zero]
    -- Expand newtonSum (k + 1) x
    have hexpand : newtonSum (k + 1) x =
        newtonSum (k + 1) x' +
        a * newtonSum k x' +
        (finSum (fun j : Fin (k + 1) => altSign j.1 * elemSym (k - j.1) x' * a ^ (j.1 + 1)) +
         finSum (fun j : Fin k => altSign j.1 * (a * elemSym (k - (j.1 + 1)) x') * a ^ (j.1 + 1))) := by
      -- Peel j = k (the last term) from the e_{k-j}(x) = e_{k-j}(x') + a * e_{k-1-j}(x') split
      -- Wait: even cleaner, split by defining ePrev m = if m = 0 then 0 else a * elemSym (m-1) x'
      let ePrev : Nat → K := fun m => match m with | 0 => 0 | r + 1 => a * elemSym r x'
      have he_split : ∀ m : Nat, elemSym m x = elemSym m x' + ePrev m := by
        intro m
        cases m with
        | zero =>
          cases n <;> simp [elemSym, ePrev]
        | succ r => rfl
      have hsum_split : newtonSum (k + 1) x =
          finSum (fun j : Fin (k + 1) =>
            (altSign j.1 * elemSym (k - j.1) x' * powSum (j.1 + 1) x' +
             altSign j.1 * ePrev (k - j.1) * powSum (j.1 + 1) x') +
            (altSign j.1 * elemSym (k - j.1) x' * a ^ (j.1 + 1) +
             altSign j.1 * ePrev (k - j.1) * a ^ (j.1 + 1))) := by
        simp only [newtonSum]
        congr 1
        funext j
        have hsub : k + 1 - (j.1 + 1) = k - j.1 := Nat.succ_sub_succ_eq_sub k j.1
        rw [hsub, he_split (k - j.1)]
        show altSign j.1 * (elemSym (k - j.1) x' + ePrev (k - j.1)) * (a ^ (j.1 + 1) + powSum (j.1 + 1) x') = _
        rw [mul_add, mul_add (altSign j.1), add_mul, add_mul, add_comm]
      rw [hsum_split, finSum_add, finSum_add, finSum_add]
      -- Now relate the two ePrev sums over Fin (k + 1) to the sums over Fin k (since last term is 0)
      have hfin_snoc : ∀ (m : Nat) (f : Fin (m + 1) → K),
          finSum f = finSum (fun j : Fin m => f j.castSucc) + f (Fin.last m) := by
        intro m
        induction m with
        | zero => intro f; simp [finSum, Fin.last]
        | succ m ih =>
          intro f
          change f 0 + finSum (fun i : Fin (m + 1) => f i.succ) =
            (f (0 : Fin (m + 1)).castSucc + finSum (fun i : Fin m => f i.succ.castSucc)) +
            f (Fin.last (m + 1))
          rw [ih (fun i => f i.succ), add_assoc]
          rfl
      have hePrev_p : finSum (fun j : Fin (k + 1) => altSign j.1 * ePrev (k - j.1) * powSum (j.1 + 1) x') =
          a * newtonSum k x' := by
        rw [hfin_snoc k]
        simp only [Fin.last, Nat.sub_self, ePrev, mul_zero, zero_mul, add_zero, newtonSum, ← finSum_mul_left]
        congr 1
        funext j
        have hlt : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
        simp only [Fin.val_castSucc, hlt]
        change altSign j.1 * (a * elemSym (k - (j.1 + 1)) x') * powSum (j.1 + 1) x' =
          a * (altSign j.1 * elemSym (k - (j.1 + 1)) x' * powSum (j.1 + 1) x')
        rw [← mul_assoc a (altSign j.1 * elemSym (k - (j.1 + 1)) x'),
          ← mul_assoc a (altSign j.1), mul_comm a (altSign j.1), mul_assoc (altSign j.1) a]
      have hePrev_a : finSum (fun j : Fin (k + 1) => altSign j.1 * ePrev (k - j.1) * a ^ (j.1 + 1)) =
          finSum (fun j : Fin k => altSign j.1 * (a * elemSym (k - (j.1 + 1)) x') * a ^ (j.1 + 1)) := by
        rw [hfin_snoc k]
        simp only [Fin.last, Nat.sub_self, ePrev, mul_zero, zero_mul, add_zero]
        congr 1
        funext j
        have hlt : k - j.1 = (k - (j.1 + 1)) + 1 := by omega
        simp only [Fin.val_castSucc, hlt]
      have hS1 : finSum (fun j : Fin (k + 1) => altSign j.1 * elemSym (k - j.1) x' * powSum (j.1 + 1) x') =
          newtonSum (k + 1) x' := by
        simp only [newtonSum]
        congr 1
        funext j
        rw [Nat.succ_sub_succ_eq_sub]
      rw [hS1, hePrev_p, hePrev_a]
    rw [hexpand, htelescope k, ← ih1, ← ih2]
    show ((k + 1 : Nat) : K) * (elemSym (k + 1) x' + a * elemSym k x') =
      ((k + 1 : Nat) : K) * elemSym (k + 1) x' + a * ((k : K) * elemSym k x') + a * elemSym k x'
    rw [mul_add, add_assoc, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul,
      mul_left_comm a (k : K)]

private theorem polyCoeff_add {K : Type} [Field K] (p q : Poly K) (i : Nat) :
    polyCoeff (polyAdd p q) i = polyCoeff p i + polyCoeff q i := by
  induction p generalizing q i with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

private theorem polyCoeff_smul {K : Type} [Field K] (c : K) (p : Poly K) (i : Nat) :
    polyCoeff (polySmul c p) i = c * polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polySmul, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem polyCoeff_mul_linear {K : Type} [Field K] (a : K) (p : Poly K) (i : Nat) :
    polyCoeff (polyMul [-a, 1] p) i =
      match i with
      | 0 => -a * polyCoeff p 0
      | j + 1 => polyCoeff p j - a * polyCoeff p (j + 1) := by
  rw [polyMul, polyCoeff_add, polyCoeff_smul]
  cases i with
  | zero => simp [polyCoeff]
  | succ j =>
    simp only [polyCoeff, polyMul, polyCoeff_add, polyCoeff_smul, one_mul]
    cases j <;> simp [polyCoeff, sub_eq_add_neg, add_comm]

private theorem polyCoeff_charPoly {K : Type} [Field K] :
    ∀ {n : Nat} (x : Fin n → K) (i : Nat),
      polyCoeff (charPolyOfRoots x) i =
        if i ≤ n then altSign (n - i) * elemSym (n - i) x else 0
  | 0, x, i => by
    cases i with
    | zero => simp [charPolyOfRoots, polyCoeff, altSign, elemSym]
    | succ i => simp [charPolyOfRoots, polyCoeff]
  | n + 1, x, i => by
    simp only [charPolyOfRoots]
    rw [polyCoeff_mul_linear (x 0) (charPolyOfRoots (fun j => x j.succ)) i]
    cases i with
    | zero =>
      dsimp only
      rw [polyCoeff_charPoly (fun j => x j.succ) 0]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, altSign, elemSym]
      rw [elemSym_eq_zero_of_gt (fun j => x j.succ) (Nat.lt_succ_self n), zero_add,
        neg_mul, neg_mul, mul_left_comm]
    | succ j =>
      dsimp only
      rw [polyCoeff_charPoly (fun k => x k.succ) j, polyCoeff_charPoly (fun k => x k.succ) (j + 1)]
      by_cases hle : j + 1 ≤ n + 1
      · rw [if_pos hle, if_pos (Nat.le_of_succ_le_succ hle)]
        by_cases hjn : j + 1 ≤ n
        · rw [if_pos hjn]
          have hsub1 : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ_eq_sub n j
          have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
          rw [hsub1, hsub2, altSign, elemSym]
          rw [neg_mul, mul_add, sub_eq_add_neg, add_comm, neg_mul, neg_mul,
            mul_left_comm (x 0) (altSign (n - (j + 1))), add_comm]
        · rw [if_neg hjn]
          have hj : j = n := by omega
          subst hj
          cases j <;> simp [altSign, elemSym]
      · have h1 : ¬ (j ≤ n) := by omega
        have h2 : ¬ (j + 1 ≤ n) := by omega
        rw [if_neg hle, if_neg h1, if_neg h2, mul_zero, sub_zero]

private theorem part3 (K : Type) [Field K] :
    (∀ (n k : Nat) (x : Fin n → K), (k : K) * elemSym k x = newtonSum k x) ∧
    (CharZeroField K → ∀ (n : Nat) (lam mu : Fin n → K),
      (∀ j : Nat, 1 ≤ j → j ≤ n → powSum j lam = powSum j mu) →
      (∀ k : Nat, elemSym k lam = elemSym k mu) ∧
      polyEquiv (charPolyOfRoots lam) (charPolyOfRoots mu)) := by
  refine ⟨newton_identity, ?_⟩
  intro hcz n lam mu hpow
  have helem : ∀ k : Nat, elemSym k lam = elemSym k mu := by
    intro k
    suffices ∀ m : Nat, ∀ k : Nat, k ≤ m → elemSym k lam = elemSym k mu from this k k (Nat.le_refl k)
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      cases n <;> rfl
    | succ m ih =>
      intro k hk
      by_cases hkm : k ≤ m
      · exact ih k hkm
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        by_cases hgt : n < m + 1
        · rw [elemSym_eq_zero_of_gt lam hgt, elemSym_eq_zero_of_gt mu hgt]
        · have hle : m + 1 ≤ n := by omega
          have hnew_eq : newtonSum (m + 1) lam = newtonSum (m + 1) mu := by
            simp only [newtonSum]
            congr 1
            funext j
            have h1 : m + 1 - (j.1 + 1) ≤ m := by omega
            have h2 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
            have h3 : j.1 + 1 ≤ n := by omega
            rw [ih (m + 1 - (j.1 + 1)) h1, hpow (j.1 + 1) h2 h3]
          have hmul : ((m + 1 : Nat) : K) * elemSym (m + 1) lam =
              ((m + 1 : Nat) : K) * elemSym (m + 1) mu := by
            rw [newton_identity n (m + 1) lam, newton_identity n (m + 1) mu, hnew_eq]
          exact mul_left_cancel₀ (hcz (m + 1) (Nat.succ_ne_zero m)) hmul
  refine ⟨helem, ?_⟩
  intro i
  rw [polyCoeff_charPoly lam i, polyCoeff_charPoly mu i]
  by_cases h : i ≤ n
  · rw [if_pos h, if_pos h, helem (n - i)]
  · rw [if_neg h, if_neg h]

-- ============================================================================
-- Section 4: Part 4 — Maschke Averaging & Character Multiplicity Uniqueness
-- ============================================================================

private theorem listSum_add {α K : Type} [Field K] (l : List α) (f g : α → K) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih]
    rw [add_assoc, add_left_comm (g a) (listSum (l.map f)), ← add_assoc, ← add_assoc]

private theorem listSum_mul_left {α K : Type} [Field K] (l : List α) (c : K) (f : α → K) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [List.map_cons, listSum, ih, mul_add]

private theorem listSum_const {α K : Type} [Field K] (l : List α) (c : K) :
    listSum (l.map (fun _ => c)) = (l.length : K) * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ l ih =>
    simp only [List.map_cons, listSum, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]

private theorem listSum_erase {α K : Type} [DecidableEq α] [Field K]
    (l : List α) (a : α) (ha : a ∈ l) (f : α → K) :
    listSum (l.map f) = f a + listSum ((l.erase a).map f) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, listSum]
    · have hne : (b == a) = false := beq_false_of_ne hba
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hba
        · exact hmem
      have her : (b :: l).erase a = b :: l.erase a := by simp [hne]
      rw [her, List.map_cons, List.map_cons, listSum, listSum, ih ha', add_left_comm]

private theorem mem_erase_of_nodup {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a x : α} :
    x ∈ l.erase a ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hb_not, hnd_l⟩
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun hxb => hb_not (hxb ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    · have hne : (b == a) = false := beq_false_of_ne hba
      have her : (b :: l).erase a = b :: l.erase a := by simp [hne]
      rw [her, List.mem_cons, List.mem_cons, ih hnd_l]
      constructor
      · rintro (rfl | ⟨hx, hxa⟩)
        · exact ⟨Or.inl rfl, hba⟩
        · exact ⟨Or.inr hx, hxa⟩
      · rintro ⟨rfl | hx, hxa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxa⟩

private theorem nodup_erase {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (a : α) :
    (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hb_not, hnd_l⟩
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, hnd_l]
    · have hne : (b == a) = false := beq_false_of_ne hba
      have her : (b :: l).erase a = b :: l.erase a := by simp [hne]
      rw [her, List.nodup_cons]
      exact ⟨fun hb => hb_not ((mem_erase_of_nodup hnd_l).mp hb).1, ih hnd_l⟩

private theorem listSum_perm_nodup {α K : Type} [DecidableEq α] [Field K]
    (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → K) :
    listSum (l1.map f) = listSum (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => cases (heq b).mpr (List.mem_cons_self ..)
  | cons a l1' ih =>
    rw [List.nodup_cons] at h1
    rcases h1 with ⟨ha_not, hnd1⟩
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rw [listSum_erase l2 a ha2 f]
    simp only [List.map_cons, listSum]
    congr 1
    apply ih (l2.erase a) hnd1 (nodup_erase h2 a)
    intro x
    rw [mem_erase_of_nodup h2, ← heq x, List.mem_cons]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun hxa => ha_not (hxa ▸ hx)⟩
    · rintro ⟨rfl | hx, hne⟩
      · exact absurd rfl hne
      · exact hx

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha, hnd_l⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_l⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact ha (hinj b a hfb ▸ hb)

private theorem listSum_mul_shift {G K : Type} [DecidableEq G] [Field K]
    (gG : FiniteGroup G) (h : G) (f : G → K) :
    listSum (gG.elems.map (fun g => f (gG.mul h g))) = listSum (gG.elems.map f) := by
  have hmap : gG.elems.map (fun g => f (gG.mul h g)) = (gG.elems.map (gG.mul h)).map f := by
    rw [List.map_map]
    rfl
  rw [hmap]
  apply listSum_perm_nodup (gG.elems.map (gG.mul h)) gG.elems
  · apply nodup_map_inj _ gG.nodup_elems
    intro x y hxy
    have h1 := congrArg (gG.mul (gG.inv h)) hxy
    rw [← gG.mul_assoc, ← gG.mul_assoc, gG.inv_mul_cancel, gG.one_mul, gG.one_mul] at h1
    exact h1
  · exact gG.nodup_elems
  · intro x
    constructor
    · intro _; exact gG.mem_elems x
    · intro _
      rw [List.mem_map]
      exact ⟨gG.mul (gG.inv h) x, gG.mem_elems _, by rw [← gG.mul_assoc, gG.mul_inv_cancel, gG.one_mul]⟩

private theorem group_inv_mul_rev {G : Type} (gG : FiniteGroup G) (a b : G) :
    gG.inv (gG.mul a b) = gG.mul (gG.inv b) (gG.inv a) := by
  have h1 : gG.mul (gG.mul a b) (gG.mul (gG.inv b) (gG.inv a)) = gG.one := by
    rw [gG.mul_assoc, ← gG.mul_assoc b (gG.inv b), gG.mul_inv_cancel, gG.one_mul, gG.mul_inv_cancel]
  have h2 := congrArg (gG.mul (gG.inv (gG.mul a b))) h1
  rw [← gG.mul_assoc (gG.inv (gG.mul a b)) (gG.mul a b), gG.inv_mul_cancel, gG.one_mul, gG.mul_one] at h2
  exact h2.symm

private theorem act_listSum {G K : Type} [Field K] {gG : FiniteGroup G} {d : Nat}
    (ρ : LinRep G gG K d) (h : G) (l : List G) (u : G → Fin d → K) (i : Fin d) :
    ρ.act h (fun j => listSum (l.map (fun g => u g j))) i =
      listSum (l.map (fun g => ρ.act h (u g) i)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, listSum]
    exact congrFun (ρ.act_zero h) i
  | cons a l ih =>
    simp only [List.map_cons, listSum]
    have hadd := congrFun (ρ.act_add h (u a) (fun j => listSum (l.map (fun g => u g j)))) i
    rw [hadd, ih]

private theorem charInner_finSum_left {G K : Type} [Field K] (gG : FiniteGroup G) :
    ∀ {t : Nat} (f : Fin t → G → K) (ψ : G → K),
      charInner gG (fun g => finSum (fun i : Fin t => f i g)) ψ =
        finSum (fun i : Fin t => charInner gG (f i) ψ)
  | 0, _, _ => by
    simp only [charInner, finSum, zero_mul]
    rw [listSum_const, mul_zero]
  | _ + 1, f, ψ => by
    simp only [charInner, finSum, add_mul]
    rw [listSum_add]
    congr 1
    exact charInner_finSum_left gG (fun i => f i.succ) ψ

private theorem charInner_smul_left {G K : Type} [Field K] (gG : FiniteGroup G)
    (c : K) (χ ψ : G → K) :
    charInner gG (fun g => c * χ g) ψ = c * charInner gG χ ψ := by
  simp only [charInner, mul_assoc]
  exact listSum_mul_left gG.elems c (fun g => χ g * ψ (gG.inv g))

private theorem nat_cast_inj_of_charZero {K : Type} [Field K] (hcz : CharZeroField K)
    {a b : Nat} (h : (a : K) = (b : K)) : a = b := by
  by_cases hlt : a < b
  · exfalso
    have hne : b - a ≠ 0 := by omega
    have hadd : (a : K) + ((b - a : Nat) : K) = (b : K) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    rw [h] at hadd
    have h0 : ((b - a : Nat) : K) = 0 := by
      have := congrArg (fun x => x - (b : K)) hadd
      simp only [add_sub_cancel_left, sub_self] at this
      exact this
    exact hcz (b - a) hne h0
  · by_cases hgt : b < a
    · exfalso
      have hne : a - b ≠ 0 := by omega
      have hadd : (b : K) + ((a - b : Nat) : K) = (a : K) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      rw [← h] at hadd
      have h0 : ((a - b : Nat) : K) = 0 := by
        have := congrArg (fun x => x - (a : K)) hadd
        simp only [add_sub_cancel_left, sub_self] at this
        exact this
      exact hcz (a - b) hne h0
    · omega

private theorem part4 (G K : Type) [DecidableEq G] [Field K] (gG : FiniteGroup G)
    (hcz : CharZeroField K) :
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
  have hlen_ne : gG.elems.length ≠ 0 := by
    intro h0
    have hnil : gG.elems = [] := List.length_eq_zero_iff.mp h0
    have hmem : gG.one ∈ ([] : List G) := hnil ▸ gG.mem_elems gG.one
    cases hmem
  have hlenK : (gG.elems.length : K) ≠ 0 := hcz gG.elems.length hlen_ne
  constructor
  · intro d ρ W π hWinv hπfix _
    constructor
    · intro v hv
      funext i
      simp only [maschkeAvg]
      have hterm : ∀ g : G, ρ.act g (π (ρ.act (gG.inv g) v)) i = v i := by
        intro g
        rw [hπfix _ (hWinv v hv (gG.inv g)), ← ρ.act_mul, gG.mul_inv_cancel, ρ.act_one]
      have hmap : gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) v)) i) =
          gG.elems.map (fun _ => v i) := by
        congr 1
        funext g
        exact hterm g
      rw [hmap, listSum_const, ← mul_assoc, inv_mul_cancel₀ hlenK, one_mul]
    · intro h v
      funext i
      unfold maschkeAvg
      have hsmul := congrFun (ρ.act_smul h (gG.elems.length : K)⁻¹
        (fun j => listSum (gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) v)) j)))) i
      rw [hsmul, act_listSum]
      congr 1
      have hshift := listSum_mul_shift gG h (fun g => ρ.act g (π (ρ.act (gG.inv g) (ρ.act h v))) i)
      rw [← hshift]
      congr 1
      congr 1
      funext g
      rw [group_inv_mul_rev gG h g, ρ.act_mul (gG.inv g) (gG.inv h),
        ← ρ.act_mul (gG.inv h) h, gG.inv_mul_cancel, ρ.act_one, ρ.act_mul h g]
  · intro t irred a b χV χW horth hV hW heq i0
    have hinner : ∀ (c : Fin t → Nat) (χ : G → K),
        (∀ g, χ g = finSum (fun i : Fin t => (c i : K) * irred i g)) →
        charInner gG χ (irred i0) = (c i0 : K) * (gG.elems.length : K) := by
      intro c χ hχ
      have hfun : χ = fun g => finSum (fun i : Fin t => (c i : K) * irred i g) := funext hχ
      rw [hfun, charInner_finSum_left]
      have hterm : (fun i : Fin t => charInner gG (fun g => (c i : K) * irred i g) (irred i0)) =
          (fun i : Fin t => if i = i0 then (c i0 : K) * (gG.elems.length : K) else 0) := by
        funext i
        rw [charInner_smul_left, horth i i0]
        by_cases hi : i = i0
        · subst hi; simp
        · simp [hi]
      rw [hterm, finSum_ite_eq]
    have hχeq : χV = χW := funext heq
    have hmul : (a i0 : K) * (gG.elems.length : K) = (b i0 : K) * (gG.elems.length : K) := by
      rw [← hinner a χV hV, ← hinner b χW hW, hχeq]
    exact nat_cast_inj_of_charZero hcz (mul_right_cancel₀ hlenK hmul)

end OMA.P_mo_424135

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_424135.main :=
  ⟨OMA.P_mo_424135.part1, OMA.P_mo_424135.part2, OMA.P_mo_424135.part3, OMA.P_mo_424135.part4⟩
