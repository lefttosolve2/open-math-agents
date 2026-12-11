import OMAStatements.S_mo_424135
import Mathlib

open scoped BigOperators
open OMA.S_mo_424135

namespace Mo424135

open Polynomial

private theorem sum_fin {K : Type} [Field K] {n : ℕ} (f : Fin n → K) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

private theorem sign_pow {K : Type} [Field K] (n : ℕ) :
    (altSign n : K) = (-1) ^ n := by
  induction n with
  | zero => simp [altSign]
  | succ n ih => simp [altSign, ih, pow_succ]

private noncomputable def toPoly {K : Type} [Field K] : List K → Polynomial K
  | [] => 0
  | a :: p => C a + X * toPoly p

private theorem toPoly_add {K : Type} [Field K] (p q : List K) :
    toPoly (polyAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [toPoly, polyAdd]
  | cons a p ih =>
    cases q <;> simp [polyAdd, toPoly, ih, mul_add]; ring

private theorem toPoly_smul {K : Type} [Field K] (a : K) (p : List K) :
    toPoly (polySmul a p) = C a * toPoly p := by
  induction p with
  | nil => simp [polySmul, toPoly]
  | cons b p ih => simp [polySmul, toPoly, ih, C_mul]; ring

private theorem toPoly_mul {K : Type} [Field K] (p q : List K) :
    toPoly (polyMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [polyMul, toPoly]
  | cons a p ih =>
    simp [polyMul, toPoly_add, toPoly_smul, toPoly, ih]; ring

private theorem toPoly_eval {K : Type} [Field K] (p : List K) (x : K) :
    (toPoly p).eval x = polyEval p x := by
  induction p <;> simp [toPoly, polyEval, *]

private theorem toPoly_coeff {K : Type} [Field K] (p : List K) (i : ℕ) :
    (toPoly p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [toPoly, polyCoeff]
  | cons a p ih =>
    cases i <;> simp [toPoly, polyCoeff, coeff_X_mul, ih]

private theorem toPoly_surj {K : Type} [Field K] (p : Polynomial K) :
    ∃ l : List K, toPoly l = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨l, rfl⟩ := hp
    obtain ⟨m, rfl⟩ := hq
    exact ⟨polyAdd l m, toPoly_add l m⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨[a], by simp [toPoly, monomial_zero_left]⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨0 :: l, by simp [toPoly, hl, X_mul_monomial]⟩

private theorem lagrange {K : Type} [Field K] (n : ℕ) (w : Fin n → K)
    (hw : ∀ i j, i ≠ j → w i ≠ w j) (r : Fin n) :
    ∃ P : List K, polyEval P (w r) = 1 ∧ ∀ s, s ≠ r → polyEval P (w s) = 0 := by
  let f : Fin n → Polynomial K := fun i =>
    (X - C (w i)) * C ((w r - w i)⁻¹)
  obtain ⟨P, hP⟩ := toPoly_surj (∏ i ∈ Finset.univ.erase r, f i)
  refine ⟨P, ?_, ?_⟩
  · rw [← toPoly_eval, hP, Polynomial.eval_prod]
    apply Finset.prod_eq_one
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    simp [f, sub_ne_zero.mpr (hw r i hne.symm)]
  · intro s hs
    rw [← toPoly_eval, hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩)
      (by simp [f])

private theorem apply_sum {K : Type} [Field K] {d : ℕ}
    (p : List K) (tr : Fin d → ℕ → K) :
    polyApplySeq p (fun k => ∑ s, altSign s.val * tr s k) =
      ∑ s, altSign s.val * polyApplySeq p (tr s) := by
  induction p generalizing tr with
  | nil => simp [polyApplySeq]
  | cons a p ih =>
    simp only [polyApplySeq, ih, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

private theorem individual {K : Type} [Field K] (d : ℕ) (P : Fin d → List K)
    (tr1 tr2 : Fin d → ℕ → K)
    (h1 : ∀ r s, polyApplySeq (P r) (tr1 s) = if s = r then tr1 r 0 else 0)
    (h2 : ∀ r s, polyApplySeq (P r) (tr2 s) = if s = r then tr2 r 0 else 0)
    (h : ∀ k, finSum (fun s => altSign s.val * tr1 s k) =
              finSum (fun s => altSign s.val * tr2 s k)) (r : Fin d) :
    tr1 r 0 = tr2 r 0 := by
  simp only [sum_fin] at h
  have he := congrArg (polyApplySeq (P r)) (funext h)
  rw [apply_sum, apply_sum] at he
  simp only [h1, h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  exact mul_left_cancel₀ (by rw [sign_pow]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

private theorem trace_preserved (C D : RigidMonoidalCat) (F : RigidMonoidalFunctor C D)
    {A : C.Obj} (f : C.Hom A A) :
    D.comp F.unitIsoInv (D.comp (F.map (catTrace C f)) F.unitIso) =
      catTrace D (F.map f) := by
  unfold catTrace
  rw [F.map_comp, F.map_comp]
  simp only [F.comp_assoc]
  rw [F.coev_compat, ← F.comp_assoc (F.map (C.tensorHom f _)),
      F.tensorIso_natural, F.map_id]
  simp only [F.comp_assoc]
  rw [← F.comp_assoc (D.tensorHom (F.map f) _), F.tensor_id_comp, F.id_comp]
  rw [← F.comp_assoc (F.map (C.ev A)), ← F.comp_assoc F.unitIsoInv, F.ev_compat]
  rw [F.comp_assoc]
  have hf := F.tensor_comp_id (F.map f) (D.id (F.obj A)) (F.dualIso A)
  rw [F.id_comp] at hf
  rw [← hf, F.comp_assoc,
      ← F.comp_assoc (D.tensorHom (D.id (F.obj A)) (F.dualIsoInv A)),
      F.tensor_id_comp, F.dual_inv_right,
      ← F.comp_assoc (D.tensorHom (D.id (F.obj A)) (D.id (D.dual (F.obj A)))),
      F.tensor_comp_id, F.id_comp]

private def rootsOf {K : Type} {n : ℕ} (x : Fin n → K) : Multiset K :=
  Multiset.map x (Finset.univ : Finset (Fin n)).val

private theorem roots_zero {K : Type} (x : Fin 0 → K) : rootsOf x = 0 := by
  simp [rootsOf]

private theorem roots_succ {K : Type} {n : ℕ} (x : Fin (n+1) → K) :
    rootsOf x = x 0 ::ₘ rootsOf (fun i => x i.succ) := by
  rw [rootsOf, Fin.univ_succ]
  simp [rootsOf, Finset.map, Function.comp_def]

private theorem esymm_roots {K : Type} [Field K] {n : ℕ} (k : ℕ) (x : Fin n → K) :
    (rootsOf x).esymm k = elemSym k x := by
  induction n generalizing k with
  | zero =>
    rw [roots_zero]
    cases k <;> simp [Multiset.esymm, elemSym, Multiset.powersetCard_zero_left,
      Multiset.powersetCard_zero_right]
  | succ n ih =>
    cases k with
    | zero => simp [Multiset.esymm, elemSym, Multiset.powersetCard_zero_left]
    | succ k =>
      rw [elemSym, ← ih (k+1), ← ih k, roots_succ]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
        Multiset.sum_map_mul_left]

private theorem powers_fin {K : Type} [Field K] {n : ℕ} (j : ℕ) (x : Fin n → K) :
    (∑ i, x i ^ j) = powSum j x := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [Fin.sum_univ_succ, powSum, ih]

private theorem newton {K : Type} [Field K] (n k : ℕ) (x : Fin n → K) :
    (k : K) * elemSym k x = newtonSum k x := by
  have he (m : ℕ) :
      MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K m) = elemSym m x :=
    (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) K m x).trans (esymm_roots m x)
  have hp (m : ℕ) :
      MvPolynomial.aeval x (MvPolynomial.psum (Fin n) K m) = powSum m x := by
    simpa [MvPolynomial.psum] using powers_fin m x
  have h := congrArg (MvPolynomial.aeval (R := K) x)
    (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, he, hp] at h
  rw [h, newtonSum, sum_fin, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ => (k - (j.val + 1), j.val + 1)) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    have := j.isLt
    omega
  · intro i _ j _ hij
    apply Fin.ext
    have := congrArg Prod.snd hij
    dsimp at this
    omega
  · intro a ha
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    refine ⟨⟨a.2 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro j _
    rw [sign_pow, ← mul_assoc, ← mul_assoc, ← pow_add]
    have hj := j.isLt
    have hh : k + 1 + (k - (j.val + 1)) = j.val + 2 * (k - j.val) := by omega
    rw [hh, pow_add, pow_mul]
    norm_num

private theorem root_poly {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    toPoly (charPolyOfRoots x) = ((rootsOf x).map (fun a => X - C a)).prod := by
  induction n with
  | zero => simp [charPolyOfRoots, toPoly, roots_zero]
  | succ n ih =>
    rw [charPolyOfRoots, toPoly_mul, ih, roots_succ, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    simp [toPoly, sub_eq_add_neg, add_comm]

private theorem elem_vanish {K : Type} [Field K] {n k : ℕ} (x : Fin n → K) (h : n < k) :
    elemSym k x = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [elemSym]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [elemSym, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

private theorem roots_equal {K : Type} [Field K] (hc : CharZeroField K)
    (n : ℕ) (lam mu : Fin n → K)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → powSum j lam = powSum j mu) :
    (∀ k : ℕ, elemSym k lam = elemSym k mu) ∧
    polyEquiv (charPolyOfRoots lam) (charPolyOfRoots mu) := by
  have he (k : ℕ) : elemSym k lam = elemSym k mu := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k ≤ n
      · cases k with
        | zero => cases n <;> simp [elemSym]
        | succ k =>
          apply mul_left_cancel₀ (hc (k+1) (by omega))
          rw [newton, newton, newtonSum, newtonSum, sum_fin, sum_fin]
          apply Finset.sum_congr rfl
          intro j _
          have := j.isLt
          rw [ih _ (by omega), hp _ (by omega) (by omega)]
      · rw [elem_vanish lam (by omega), elem_vanish mu (by omega)]
  refine ⟨he, fun i => ?_⟩
  have hcard (x : Fin n → K) : (rootsOf x).card = n := by simp [rootsOf]
  have hpoly : toPoly (charPolyOfRoots lam) = toPoly (charPolyOfRoots mu) := by
    rw [root_poly, root_poly, Multiset.prod_X_sub_X_eq_sum_esymm,
      Multiset.prod_X_sub_X_eq_sum_esymm, hcard, hcard]
    simp only [esymm_roots, he]
  simpa only [toPoly_coeff] using congrArg (fun p : Polynomial K => p.coeff i) hpoly

private theorem list_sum {K : Type} [Field K] (l : List K) : listSum l = l.sum := by
  induction l <;> simp [listSum, *]

private abbrev groupOf {G : Type} (g : FiniteGroup G) : Group G where
  mul := g.mul
  one := g.one
  inv := g.inv
  mul_assoc := g.mul_assoc
  one_mul := g.one_mul
  mul_one := g.mul_one
  inv_mul_cancel := g.inv_mul_cancel

private theorem average {G K : Type} [DecidableEq G] [Field K] (gG : FiniteGroup G)
    (hc : CharZeroField K) (d : ℕ) (ρ : LinRep G gG K d)
    (W : (Fin d → K) → Prop) (π : (Fin d → K) → (Fin d → K))
    (hw : ∀ v, W v → ∀ g, W (ρ.act g v)) (hp : ∀ v, W v → π v = v)
    (_ : ∀ v, W (π v)) :
    (∀ v, W v → maschkeAvg ρ π v = v) ∧
    (∀ h v, maschkeAvg ρ π (ρ.act h v) = ρ.act h (maschkeAvg ρ π v)) := by
  let : Group G := groupOf gG
  let : Fintype G := ⟨gG.elems.toFinset, fun g => List.mem_toFinset.mpr (gG.mem_elems g)⟩
  have hu : gG.elems.toFinset = Finset.univ := rfl
  have hcard : Fintype.card G = gG.elems.length := List.toFinset_card_of_nodup gG.nodup_elems
  have hn : (gG.elems.length : K) ≠ 0 :=
    hc _ (by
      intro h
      have hl : gG.elems = [] := List.length_eq_zero_iff.mp h
      simpa [hl] using gG.mem_elems gG.one)
  have ha (v : Fin d → K) (i : Fin d) : maschkeAvg ρ π v i =
      (gG.elems.length : K)⁻¹ * ∑ g : G, ρ.act g (π (ρ.act g⁻¹ v)) i := by
    unfold maschkeAvg
    rw [list_sum, ← List.sum_toFinset _ gG.nodup_elems, hu]
    rfl
  have hm (g h : G) (v : Fin d → K) :
      ρ.act (g * h) v = ρ.act g (ρ.act h v) := ρ.act_mul g h v
  let act (g : G) : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := ρ.act g
      map_add' := ρ.act_add g
      map_smul' := ρ.act_smul g }
  constructor
  · intro v hv
    funext i
    rw [ha]
    have hid (g : G) : ρ.act g (π (ρ.act g⁻¹ v)) i = v i := by
      rw [hp _ (hw _ hv _), ← hm, mul_inv_cancel]
      exact congrFun (ρ.act_one v) i
    simp only [hid, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · intro h v
    let u : G → Fin d → K := fun g => ρ.act g (π (ρ.act g⁻¹ v))
    have hav : maschkeAvg ρ π v = (gG.elems.length : K)⁻¹ • ∑ g, u g := by
      funext i
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using ha v i
    funext i
    rw [ha, hav]
    change _ = (act h ((gG.elems.length : K)⁻¹ • ∑ g, u g)) i
    rw [map_smul, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ.act g (π (ρ.act g⁻¹ (ρ.act h v))) i)]
    apply Finset.sum_congr rfl
    intro g _
    have hi : (h * g)⁻¹ * h = g⁻¹ := by simp [mul_assoc]
    change ρ.act (h * g) (π (ρ.act (h * g)⁻¹ (ρ.act h v))) i =
      ρ.act h (ρ.act g (π (ρ.act g⁻¹ v))) i
    rw [← hm, hi, hm]

private theorem character {G K : Type} [DecidableEq G] [Field K] (gG : FiniteGroup G)
    (hc : CharZeroField K) (t : ℕ) (irred : Fin t → G → K)
    (a b : Fin t → ℕ) (χV χW : G → K)
    (ho : ∀ i j, charInner gG (irred i) (irred j) =
      if i = j then (gG.elems.length : K) else 0)
    (hV : ∀ g, χV g = finSum (fun i => (a i : K) * irred i g))
    (hW : ∀ g, χW g = finSum (fun i => (b i : K) * irred i g))
    (he : ∀ g, χV g = χW g) (i : Fin t) : a i = b i := by
  let : CharZero K := ⟨fun m n h => by
    rcases le_total m n with hmn | hnm
    · have hzero : (↑(n - m) : K) = 0 := by rw [Nat.cast_sub hmn, h, sub_self]
      have := not_not.mp (mt (hc (n - m)) (not_not_intro hzero))
      omega
    · have hzero : (↑(m - n) : K) = 0 := by rw [Nat.cast_sub hnm, h, sub_self]
      have := not_not.mp (mt (hc (m - n)) (not_not_intro hzero))
      omega⟩
  have hn : (gG.elems.length : K) ≠ 0 :=
    hc _ (by
      intro h
      have hl : gG.elems = [] := List.length_eq_zero_iff.mp h
      simpa [hl] using gG.mem_elems gG.one)
  have ip (u v : G → K) :
      charInner gG u v = ∑ g ∈ gG.elems.toFinset, u g * v (gG.inv g) := by
    rw [charInner, list_sum, ← List.sum_toFinset _ gG.nodup_elems]
  have scale (c : Fin t → ℕ) :
      charInner gG (fun g => finSum (fun j => (c j : K) * irred j g)) (irred i) =
        (c i : K) * (gG.elems.length : K) := by
    simp only [ip, sum_fin, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← ip, ho, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Nat.cast_injective (R := K)
  apply mul_right_cancel₀ hn
  rw [← scale a, ← scale b, ← funext hV, ← funext hW, funext he]

end Mo424135

open Mo424135 in
theorem OMA.solution : type_of% @OMA.S_mo_424135.main := by
  refine ⟨?_, trace_preserved, ?_, ?_⟩
  · intro K _
    exact ⟨lagrange, individual⟩
  · intro K _
    exact ⟨newton, roots_equal⟩
  · intro G K _ _ gG hc
    exact ⟨average gG hc, character gG hc⟩
