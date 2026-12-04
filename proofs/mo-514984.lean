import OMAStatements.S_mo_514984

open scoped BigOperators

namespace OMA.S_mo_514984

noncomputable section

-- Dual numbers over Polynomial ℚ to extract u^0 and u^1 coefficients simultaneously
private structure DualPoly where
  fst : Polynomial ℚ
  snd : Polynomial ℚ

private lemma DualPoly.ext {x y : DualPoly} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance : Zero DualPoly := ⟨⟨0, 0⟩⟩
private instance : One DualPoly := ⟨⟨1, 0⟩⟩
private instance : Add DualPoly := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance : Neg DualPoly := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance : Sub DualPoly := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance : Mul DualPoly := ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩⟩
private instance : NatCast DualPoly := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast DualPoly := ⟨fun z => ⟨z, 0⟩⟩

private instance : CommRing DualPoly where
  add_assoc a b c := DualPoly.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualPoly.ext (zero_add _) (zero_add _)
  add_zero a := DualPoly.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  add_comm a b := DualPoly.ext (add_comm _ _) (add_comm _ _)
  zsmul := zsmulRec
  neg_add_cancel a := DualPoly.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := DualPoly.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := DualPoly.ext (mul_assoc _ _ _)
    (by change (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
      a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst); ring)
  one_mul a := DualPoly.ext (one_mul _) (by change 1 * a.snd + 0 * a.fst = a.snd; ring)
  mul_one a := DualPoly.ext (mul_one _) (by change a.fst * 0 + a.snd * 1 = a.snd; ring)
  zero_mul a := DualPoly.ext (zero_mul _) (by change 0 * a.snd + 0 * a.fst = 0; ring)
  mul_zero a := DualPoly.ext (mul_zero _) (by change a.fst * 0 + a.snd * 0 = 0; ring)
  left_distrib a b c := DualPoly.ext (left_distrib _ _ _)
    (by change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst); ring)
  right_distrib a b c := DualPoly.ext (right_distrib _ _ _)
    (by change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst); ring)
  mul_comm a b := DualPoly.ext (mul_comm _ _)
    (by change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst; ring)
  natCast_zero := DualPoly.ext (Nat.cast_zero) rfl
  natCast_succ n := DualPoly.ext (Nat.cast_succ n) (by change (0 : Polynomial ℚ) = 0 + 0; ring)
  intCast_ofNat n := DualPoly.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := DualPoly.ext (Int.cast_negSucc n) (by change (0 : Polynomial ℚ) = -0; ring)

private lemma DualPoly.zero_fst : (0 : DualPoly).fst = 0 := rfl
private lemma DualPoly.zero_snd : (0 : DualPoly).snd = 0 := rfl
private lemma DualPoly.one_fst : (1 : DualPoly).fst = 1 := rfl
private lemma DualPoly.one_snd : (1 : DualPoly).snd = 0 := rfl
private lemma DualPoly.add_fst (x y : DualPoly) : (x + y).fst = x.fst + y.fst := rfl
private lemma DualPoly.add_snd (x y : DualPoly) : (x + y).snd = x.snd + y.snd := rfl
private lemma DualPoly.sub_fst (x y : DualPoly) : (x - y).fst = x.fst - y.fst := rfl
private lemma DualPoly.sub_snd (x y : DualPoly) : (x - y).snd = x.snd - y.snd := rfl
private lemma DualPoly.mul_fst (x y : DualPoly) : (x * y).fst = x.fst * y.fst := rfl
private lemma DualPoly.mul_snd (x y : DualPoly) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private lemma DualPoly.sum_fst {ι : Type*} (s : Finset ι) (f : ι → DualPoly) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DualPoly.add_fst, ih]

private lemma DualPoly.sum_snd {ι : Type*} (s : Finset ι) (f : ι → DualPoly) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DualPoly.add_snd, ih]

private lemma DualPoly.pow_fst (x : DualPoly) (k : ℕ) : (x ^ k).fst = x.fst ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, DualPoly.mul_fst, ih]

private lemma DualPoly.pow_snd (x : DualPoly) (r : ℕ) :
    (x ^ (r + 1)).snd = Polynomial.C ((r + 1 : ℕ) : ℚ) * x.fst ^ r * x.snd := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, DualPoly.mul_snd, DualPoly.pow_fst, ih]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private def inlHom : Polynomial ℚ →+* DualPoly where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := DualPoly.ext rfl (by change (0 : Polynomial ℚ) = p * 0 + 0 * q; ring)
  map_zero' := rfl
  map_add' p q := DualPoly.ext rfl (by change (0 : Polynomial ℚ) = 0 + 0; ring)

private lemma inlHom_fst (p : Polynomial ℚ) : (inlHom p).fst = p := rfl
private lemma inlHom_snd (p : Polynomial ℚ) : (inlHom p).snd = 0 := rfl

private def eps : DualPoly := ⟨0, 1⟩

private lemma eps_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) : eps ^ k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  have h2 : eps ^ 2 = 0 := by
    rw [pow_two]
    exact DualPoly.ext (by change (0 : Polynomial ℚ) * 0 = 0; ring)
      (by change (0 : Polynomial ℚ) * 1 + 1 * 0 = 0; ring)
  rw [h2, zero_mul]

private noncomputable def Φ : Poly →+* DualPoly :=
  MvPolynomial.eval₂Hom (inlHom.comp Polynomial.C)
    (fun i : Fin 2 => if i = 0 then eps else inlHom Polynomial.X)

private lemma Φ_X0 : Φ (MvPolynomial.X 0) = eps := by
  simp [Φ]

private lemma Φ_X1 : Φ (MvPolynomial.X 1) = inlHom Polynomial.X := by
  simp [Φ]

private lemma Φ_C (q : ℚ) : Φ (MvPolynomial.C q) = inlHom (Polynomial.C q) := by
  simp [Φ]

private lemma Φ_monomial_snd (d : Fin 2 →₀ ℕ) (c : ℚ) :
    (Φ (MvPolynomial.monomial d c)).snd =
      if d 0 = 1 then Polynomial.C c * Polynomial.X ^ (d 1) else 0 := by
  have hmon : MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype d (fun n e => (MvPolynomial.X n : Poly) ^ e)
      (fun _ => pow_zero _), Fin.prod_univ_two, ← mul_assoc]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, Φ_C, Φ_X0, Φ_X1]
  cases h0 : d 0 with
  | zero =>
    rw [pow_zero, mul_one, ← inlHom.map_pow, ← inlHom.map_mul, inlHom_snd]
    simp
  | succ k =>
    cases k with
    | zero =>
      rw [pow_one]
      simp [inlHom_fst, inlHom_snd, eps, DualPoly.mul_fst, DualPoly.mul_snd, DualPoly.pow_fst]
    | succ k =>
      have hz : eps ^ (k + 2) = 0 := eps_pow_eq_zero (by omega)
      rw [hz, mul_zero, zero_mul]
      simp [DualPoly.zero_snd]

private lemma Φ_snd_coeff (P : Poly) (n : ℕ) :
    (Φ P).snd.coeff n = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 n) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, DualPoly.sum_snd, Polynomial.finsetSum_coeff]
  have hterm : ∀ d ∈ P.support,
      (Φ (MvPolynomial.monomial d (P.coeff d))).snd.coeff n =
        if d = Finsupp.single 0 1 + Finsupp.single 1 n then P.coeff d else 0 := by
    intro d _
    rw [Φ_monomial_snd]
    split_ifs with h1 h2 h2
    · have hd1 : d 1 = n := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h2
        simpa using this
      rw [hd1, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · have hd1 : d 1 ≠ n := by
        intro hn
        apply h2
        ext i
        fin_cases i
        · simpa using h1
        · simpa using hn
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hd1.symm]
    · exfalso
      apply h1
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h2
      simpa using this
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single 0 1 + Finsupp.single 1 n ∈ P.support
  · rw [Finset.sum_ite_eq' P.support, if_pos hmem]
  · rw [Finset.sum_ite_eq' P.support, if_neg hmem]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

-- Polynomial helpers for Part A
private noncomputable def Npoly (g : ℕ → ℚ) (m : ℕ) (A : Polynomial ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * A ^ (r + 1)

private noncomputable def qpoly (g : ℕ → ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Icc 1 n, Polynomial.C ((r + 1 : ℕ) * g r) * Polynomial.X ^ r

private lemma Φ_nonlinear_fst (g : ℕ → ℚ) (m : ℕ) (T : Poly) :
    (Φ (nonlinear g m T)).fst = Npoly g m (Φ T).fst := by
  unfold nonlinear Npoly
  rw [map_sum, DualPoly.sum_fst]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, Φ_C, DualPoly.mul_fst, DualPoly.pow_fst]
  rfl

private lemma Φ_nonlinear_snd (g : ℕ → ℚ) (m : ℕ) (hm : 1 ≤ m) (T : Poly) :
    (Φ (nonlinear g m T)).snd = (qpoly g (m - 1)).comp (Φ T).fst * (Φ T).snd := by
  unfold nonlinear qpoly
  rw [map_sum, DualPoly.sum_snd]
  have hico : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico, Polynomial.sum_comp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, Φ_C, DualPoly.mul_snd, DualPoly.pow_snd, DualPoly.pow_fst,
    inlHom_fst, inlHom_snd, zero_mul, add_zero, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_pow_comp, map_mul]
  ring

private lemma X_dvd_Npoly {g : ℕ → ℚ} {m : ℕ} {A : Polynomial ℚ} (hA : Polynomial.X ∣ A) :
    Polynomial.X ∣ Npoly g m A := by
  unfold Npoly
  refine Finset.dvd_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hdvd : Polynomial.X ∣ A ^ (r + 1) := dvd_pow hA (by omega)
  exact dvd_mul_of_dvd_right hdvd _

private lemma X_dvd_qpoly (g : ℕ → ℚ) (n : ℕ) : Polynomial.X ∣ qpoly g n := by
  unfold qpoly
  refine Finset.dvd_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hdvd : (Polynomial.X : Polynomial ℚ) ∣ (Polynomial.X : Polynomial ℚ) ^ r :=
    dvd_pow_self (Polynomial.X : Polynomial ℚ) (by omega)
  exact dvd_mul_of_dvd_right hdvd _

private lemma pow_dvd_sub_pow_mul_X {A : Polynomial ℚ} {k r : ℕ} (hr : 1 ≤ r)
    (hX : Polynomial.X ∣ A) (hdiff : Polynomial.X ^ (k + 1) ∣ A - Polynomial.X) :
    Polynomial.X ^ (k + 2) ∣ A ^ (r + 1) - Polynomial.X ^ (r + 1) := by
  have hgeom : (A - Polynomial.X) *
      (∑ j ∈ Finset.range (r + 1), A ^ j * Polynomial.X ^ (r - j)) =
      A ^ (r + 1) - Polynomial.X ^ (r + 1) := by
    have := geom_sum₂_mul A Polynomial.X (r + 1)
    rw [mul_comm] at this
    simpa [Nat.add_sub_cancel] using this
  rw [← hgeom]
  have hsum : Polynomial.X ∣ ∑ j ∈ Finset.range (r + 1), A ^ j * Polynomial.X ^ (r - j) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0
      simpa using dvd_pow_self (Polynomial.X : Polynomial ℚ) (by omega : r ≠ 0)
    · exact dvd_mul_of_dvd_left (dvd_pow hX hj0) _
  have hmul := mul_dvd_mul hdiff hsum
  simpa [pow_succ] using hmul

private lemma pow_dvd_qpoly_comp_sub {g : ℕ → ℚ} {n k : ℕ} {A : Polynomial ℚ}
    (hdiff : Polynomial.X ^ k ∣ A - Polynomial.X) :
    Polynomial.X ^ k ∣ (qpoly g n).comp A - qpoly g n := by
  unfold qpoly
  rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← mul_sub]
  exact dvd_mul_of_dvd_right (hdiff.trans (sub_dvd_pow_sub_pow A Polynomial.X r)) _

private lemma alpha_one_eq_reciprocal (g : ℕ → ℚ) (m : ℕ) (hm : 2 ≤ m) :
    alpha g m 1 = reciprocal g (m - 1) := by
  let u : Poly := MvPolynomial.X 0
  let v : Poly := MvPolynomial.X 1
  let w : Poly := u + nonlinear g m u + v + nonlinear g m v
  let step : Poly → Poly := fun f => w - nonlinear g m f
  let F : ℕ → Poly := fun k => step^[k] 0
  let A : ℕ → Polynomial ℚ := fun k => (Φ (F k)).fst
  let B : ℕ → Polynomial ℚ := fun k => (Φ (F k)).snd
  let q : Polynomial ℚ := qpoly g (m - 1)
  have hΦu : Φ (nonlinear g m u) = 0 := by
    unfold nonlinear
    dsimp only [u]
    rw [map_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [map_mul, map_pow, Φ_X0, eps_pow_eq_zero (by omega), mul_zero]
  have hΦw_fst : (Φ w).fst = Polynomial.X + Npoly g m Polynomial.X := by
    change (Φ (u + nonlinear g m u + v + nonlinear g m v)).fst = _
    rw [map_add, map_add, map_add, hΦu]
    dsimp only [u, v]
    rw [Φ_X0, Φ_X1, DualPoly.add_fst, DualPoly.add_fst,
      DualPoly.add_fst, Φ_nonlinear_fst, Φ_X1]
    simp [eps, inlHom, DualPoly.zero_fst]
  have hΦw_snd : (Φ w).snd = 1 := by
    change (Φ (u + nonlinear g m u + v + nonlinear g m v)).snd = _
    rw [map_add, map_add, map_add, hΦu]
    dsimp only [u, v]
    rw [Φ_X0, Φ_X1, DualPoly.add_snd, DualPoly.add_snd,
      DualPoly.add_snd, Φ_nonlinear_snd g m (by omega), Φ_X1]
    simp [eps, inlHom, DualPoly.zero_snd]
  have hA_succ : ∀ k, A (k + 1) = Polynomial.X + Npoly g m Polynomial.X - Npoly g m (A k) := by
    intro k
    dsimp only [A, F]
    rw [Function.iterate_succ_apply']
    change (Φ (w - nonlinear g m (F k))).fst = _
    rw [map_sub, DualPoly.sub_fst, hΦw_fst, Φ_nonlinear_fst]
  have hB_succ : ∀ k, B (k + 1) = 1 - q.comp (A k) * B k := by
    intro k
    dsimp only [B, F]
    rw [Function.iterate_succ_apply']
    change (Φ (w - nonlinear g m (F k))).snd = _
    rw [map_sub, DualPoly.sub_snd, hΦw_snd, Φ_nonlinear_snd g m (by omega)]
  have hA_dvd_X : ∀ k, Polynomial.X ∣ A k := by
    intro k
    induction k with
    | zero =>
      change Polynomial.X ∣ (Φ 0).fst
      rw [map_zero]; exact dvd_zero _
    | succ k ih =>
      rw [hA_succ]
      exact dvd_sub (dvd_add dvd_rfl (X_dvd_Npoly dvd_rfl)) (X_dvd_Npoly ih)
  have hA_approx : ∀ k, Polynomial.X ^ (k + 1) ∣ A k - Polynomial.X := by
    intro k
    induction k with
    | zero =>
      change Polynomial.X ^ 1 ∣ (Φ 0).fst - Polynomial.X
      rw [map_zero, DualPoly.zero_fst, zero_sub, pow_one]
      exact dvd_neg.mpr dvd_rfl
    | succ k ih =>
      rw [hA_succ]
      have heq : Polynomial.X + Npoly g m Polynomial.X - Npoly g m (A k) - Polynomial.X =
          -(Npoly g m (A k) - Npoly g m Polynomial.X) := by ring
      rw [heq]
      refine dvd_neg.mpr ?_
      unfold Npoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (pow_dvd_sub_pow_mul_X hr1 (hA_dvd_X k) ih) _
  let S : ℕ → Polynomial ℚ := fun k => ∑ j ∈ Finset.range k, (-q) ^ j
  have hS_succ : ∀ k, S (k + 1) = 1 - q * S k := by
    intro k
    dsimp only [S]
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    have hmul : ∑ j ∈ Finset.range k, (-q) ^ (j + 1) = -(q * ∑ j ∈ Finset.range k, (-q) ^ j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hmul, sub_eq_add_neg]
  have hB_approx : ∀ k, Polynomial.X ^ k ∣ B k - S k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hB_succ, hS_succ]
      have heq : (1 - q.comp (A k) * B k) - (1 - q * S k) =
          -((q.comp (A k) - q) * B k) - q * (B k - S k) := by ring
      rw [heq]
      refine dvd_sub (dvd_neg.mpr ?_) ?_
      · exact dvd_mul_of_dvd_left (pow_dvd_qpoly_comp_sub (hA_approx k)) _
      · have hmul := mul_dvd_mul (X_dvd_qpoly g (m - 1)) ih
        simpa [pow_succ'] using hmul
  have hcoeff_diff : (B m - S m).coeff (m - 1) = 0 := by
    rcases hB_approx m with ⟨R, hR⟩
    rw [hR, Polynomial.coeff_X_pow_mul']
    exact if_neg (by omega)
  have hcoeff_eq : (B m).coeff (m - 1) = (S m).coeff (m - 1) := by
    rw [Polynomial.coeff_sub] at hcoeff_diff
    linarith
  have halpha : alpha g m 1 = (B m).coeff (m - 1) := by
    change (F m).coeff (Finsupp.single 0 1 + Finsupp.single 1 (m - 1)) = (Φ (F m)).snd.coeff (m - 1)
    exact (Φ_snd_coeff (F m) (m - 1)).symm
  have hrec : reciprocal g (m - 1) = (S m).coeff (m - 1) := by
    unfold reciprocal
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    rfl
  rw [halpha, hrec, hcoeff_eq]

-- Part B: prime -> identity holds
private lemma divisor_of_prime {m : ℕ} (hm : m.Prime) : divisor m = m := by
  apply Nat.dvd_antisymm
  · have h1 : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, hm.one_lt⟩
    have hdvd := Finset.gcd_dvd h1 (f := Nat.choose m)
    simpa [divisor] using hdvd
  · unfold divisor
    refine Finset.dvd_gcd fun i hi => ?_
    rcases Finset.mem_Ico.mp hi with ⟨h1, hlt⟩
    exact hm.dvd_choose_self (by omega) hlt

-- Part C: test specialization g_test and homogeneous degree filter
private def VanishesBelow (d : ℕ) (P : Poly) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < d → P.coeff e = 0

private lemma vanishesBelow_zero (d : ℕ) : VanishesBelow d 0 := by
  intro e _; simp

private lemma vanishesBelow_add {d : ℕ} {P Q : Poly}
    (hP : VanishesBelow d P) (hQ : VanishesBelow d Q) : VanishesBelow d (P + Q) := by
  intro e he
  rw [MvPolynomial.coeff_add, hP e he, hQ e he, add_zero]

private lemma vanishesBelow_sub {d : ℕ} {P Q : Poly}
    (hP : VanishesBelow d P) (hQ : VanishesBelow d Q) : VanishesBelow d (P - Q) := by
  intro e he
  rw [MvPolynomial.coeff_sub, hP e he, hQ e he, sub_zero]

private lemma vanishesBelow_mono {d₁ d₂ : ℕ} {P : Poly} (h : d₂ ≤ d₁)
    (hP : VanishesBelow d₁ P) : VanishesBelow d₂ P :=
  fun e he => hP e (lt_of_lt_of_le he h)

private lemma vanishesBelow_mul {d₁ d₂ : ℕ} {P Q : Poly}
    (hP : VanishesBelow d₁ P) (hQ : VanishesBelow d₂ Q) : VanishesBelow (d₁ + d₂) (P * Q) := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = e 0 + e 1 := by
    have h0 : x.1 0 + x.2 0 = e 0 := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
    have h1 : x.1 1 + x.2 1 = e 1 := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
    omega
  by_cases h1 : x.1 0 + x.1 1 < d₁
  · rw [hP x.1 h1, zero_mul]
  · have h2 : x.2 0 + x.2 1 < d₂ := by omega
    rw [hQ x.2 h2, mul_zero]

private lemma vanishesBelow_pow {d : ℕ} {P : Poly} (hP : VanishesBelow d P) (k : ℕ) :
    VanishesBelow (k * d) (P ^ k) := by
  induction k with
  | zero =>
    intro e he; omega
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact vanishesBelow_mul ih hP

private lemma vanishesBelow_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Poly)
    (hf : ∀ i ∈ s, VanishesBelow d (f i)) : VanishesBelow d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesBelow_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact vanishesBelow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma vanishesBelow_X (i : Fin 2) : VanishesBelow 1 (MvPolynomial.X i : Poly) := by
  intro e he
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · exfalso
    subst h
    fin_cases i <;> simp at he
  · rfl

private lemma coeff_X_pow_mul_X_pow (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 : Poly) ^ a * (MvPolynomial.X 1 : Poly) ^ b).coeff e =
      if e = Finsupp.single 0 a + Finsupp.single 1 b then 1 else 0 := by
  have h : (MvPolynomial.X 0 : Poly) ^ a * (MvPolynomial.X 1 : Poly) ^ b =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ (fun n e => (MvPolynomial.X n : Poly) ^ e)
      (fun _ => pow_zero _), Fin.prod_univ_two, map_one, one_mul]
    simp
  rw [h, MvPolynomial.coeff_monomial]
  by_cases he : Finsupp.single 0 a + Finsupp.single 1 b = e
  · rw [if_pos he, if_pos he.symm]
  · rw [if_neg he, if_neg (Ne.symm he)]

private lemma coeff_add_pow_uv (m i : ℕ) (hi : i ≤ m) :
    (((MvPolynomial.X 0 : Poly) + MvPolynomial.X 1) ^ m).coeff
        (Finsupp.single 0 i + Finsupp.single 1 (m - i)) = (m.choose i : ℚ) := by
  rw [add_pow, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((MvPolynomial.X 0 : Poly) ^ k * (MvPolynomial.X 1 : Poly) ^ (m - k) *
        (m.choose k : Poly)).coeff (Finsupp.single 0 i + Finsupp.single 1 (m - i)) =
        if k = i then (m.choose i : ℚ) else 0 := by
    intro k _
    have hC : (m.choose k : Poly) = MvPolynomial.C (m.choose k : ℚ) := by simp
    rw [hC, mul_comm, MvPolynomial.coeff_C_mul, coeff_X_pow_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exfalso
      apply h2
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
      simpa using this.symm
    · exfalso
      apply h1
      subst h2; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) i,
    if_pos (Finset.mem_range.mpr (by omega))]

private lemma g_test_values (m : ℕ) (hm : 2 ≤ m) :
    let g₀ : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
    reciprocal g₀ (m - 1) = -(m : ℚ) ∧
      ∀ i ∈ Finset.Ico 1 m, alpha g₀ m i = -(m.choose i : ℚ) := by
  intro g₀
  set n := m - 1 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hnm : n + 1 = m := by omega
  constructor
  · unfold reciprocal
    have hq : (∑ r ∈ Finset.Icc 1 n, Polynomial.C (((r + 1 : ℕ) : ℚ) * g₀ r) * Polynomial.X ^ r) =
        Polynomial.C (m : ℚ) * Polynomial.X ^ n := by
      rw [Finset.sum_eq_single n]
      · simp [g₀, ← hn_def, hnm]
      · intro r _ hr
        simp [g₀, ← hn_def, hr]
      · intro hnot
        exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
    rw [hq, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((-(Polynomial.C (m : ℚ) * Polynomial.X ^ n)) ^ j).coeff n =
          if j = 1 then -(m : ℚ) else 0 := by
      intro j _
      have hpow : (-(Polynomial.C (m : ℚ) * Polynomial.X ^ n)) ^ j =
          Polynomial.C ((-(m : ℚ)) ^ j) * Polynomial.X ^ (j * n) := by
        rw [show -(Polynomial.C (m : ℚ) * Polynomial.X ^ n) =
              Polynomial.C (-(m : ℚ)) * Polynomial.X ^ n by simp,
            mul_pow, ← map_pow, ← pow_mul, mul_comm n j]
      rw [hpow, Polynomial.coeff_C_mul_X_pow]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · have hne : j * n ≠ n := by
          rcases j with _ | _ | j
          · omega
          · exact (hj1 rfl).elim
          · nlinarith
        rw [if_neg hne.symm, if_neg hj1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) 1,
      if_pos (Finset.mem_range.mpr (by omega))]
  · intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hi1, him⟩
    have hnl : ∀ T : Poly, nonlinear g₀ m T = T ^ m := by
      intro T
      unfold nonlinear
      rw [Finset.sum_eq_single n]
      · simp [g₀, ← hn_def, hnm]
      · intro r _ hr; simp [g₀, ← hn_def, hr]
      · intro hnot; exfalso; exact hnot (Finset.mem_Ico.mpr ⟨hn1, by omega⟩)
    let u : Poly := MvPolynomial.X 0
    let v : Poly := MvPolynomial.X 1
    let w : Poly := u + nonlinear g₀ m u + v + nonlinear g₀ m v
    let step : Poly → Poly := fun f => w - nonlinear g₀ m f
    let F : ℕ → Poly := fun k => step^[k] 0
    have hw_eq : w = u + v + u ^ m + v ^ m := by
      dsimp only [w]
      rw [hnl u, hnl v]
      ring
    have huv1 : VanishesBelow 1 (u + v) := vanishesBelow_add (vanishesBelow_X 0) (vanishesBelow_X 1)
    have hum : VanishesBelow m (u ^ m) := by simpa using vanishesBelow_pow (vanishesBelow_X 0) m
    have hvm : VanishesBelow m (v ^ m) := by simpa using vanishesBelow_pow (vanishesBelow_X 1) m
    have hF_approx : ∀ k, 1 ≤ k → VanishesBelow m (F k - (u + v)) := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction j with
      | zero =>
        change VanishesBelow m (step 0 - (u + v))
        dsimp only [step]
        rw [hw_eq, hnl 0, zero_pow (by omega)]
        have : u + v + u ^ m + v ^ m - 0 - (u + v) = u ^ m + v ^ m := by ring
        rw [this]
        exact vanishesBelow_add hum hvm
      | succ j ih =>
        have hF1 : VanishesBelow 1 (F (1 + j)) := by
          have : F (1 + j) = (F (1 + j) - (u + v)) + (u + v) := by ring
          rw [this]
          exact vanishesBelow_add (vanishesBelow_mono (by omega) ih) huv1
        have hFm : VanishesBelow m ((F (1 + j)) ^ m) := by
          simpa using vanishesBelow_pow hF1 m
        have hstep : F (1 + (j + 1)) - (u + v) = u ^ m + v ^ m - (F (1 + j)) ^ m := by
          have hiter : F (1 + (j + 1)) = step (F (1 + j)) := by
            dsimp only [F]
            rw [show 1 + (j + 1) = (1 + j) + 1 by omega, Function.iterate_succ_apply']
          rw [hiter]
          dsimp only [step]
          rw [hw_eq, hnl]
          ring
        rw [hstep]
        exact vanishesBelow_sub (vanishesBelow_add hum hvm) hFm
    have hFn1 : VanishesBelow 1 (F n) := by
      have : F n = (F n - (u + v)) + (u + v) := by ring
      rw [this]
      exact vanishesBelow_add (vanishesBelow_mono (by omega) (hF_approx n hn1)) huv1
    have hpow_diff : VanishesBelow (m + 1) ((F n) ^ m - (u + v) ^ m) := by
      have hgeom : (F n - (u + v)) *
          (∑ j ∈ Finset.range m, (F n) ^ j * (u + v) ^ (m - 1 - j)) =
          (F n) ^ m - (u + v) ^ m := by
        have := geom_sum₂_mul (F n) (u + v) m
        rw [mul_comm] at this
        exact this
      rw [← hgeom]
      have hsum1 : VanishesBelow 1 (∑ j ∈ Finset.range m, (F n) ^ j * (u + v) ^ (m - 1 - j)) := by
        refine vanishesBelow_sum _ _ fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have h1 : VanishesBelow (j + (m - 1 - j)) ((F n) ^ j * (u + v) ^ (m - 1 - j)) := by
          have := vanishesBelow_mul (vanishesBelow_pow hFn1 j) (vanishesBelow_pow huv1 (m - 1 - j))
          simpa using this
        exact vanishesBelow_mono (by omega) h1
      exact vanishesBelow_mul (hF_approx n hn1) hsum1
    have hlaw : law g₀ m =
        (u + v) + (u ^ m + v ^ m) - (u + v) ^ m - ((F n) ^ m - (u + v) ^ m) := by
      have hFm : F m = step (F n) := by
        dsimp only [F]
        conv_lhs => rw [← hnm]
        rw [Function.iterate_succ_apply']
      change F m = _
      rw [hFm]
      dsimp only [step]
      rw [hw_eq, hnl]
      ring
    set e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (m - i)
    have he_deg : e 0 + e 1 = m := by simp [e]; omega
    have hdiff0 : ((F n) ^ m - (u + v) ^ m).coeff e = 0 := hpow_diff e (by omega)
    have huv0 : (u + v).coeff e = 0 := by
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      have h0 : Finsupp.single (0 : Fin 2) 1 ≠ e := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [e] at this; omega
      have h1 : Finsupp.single (1 : Fin 2) 1 ≠ e := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [e] at this; omega
      rw [if_neg h0, if_neg h1, add_zero]
    have hum0 : (u ^ m).coeff e = 0 := by
      have : u ^ m = (MvPolynomial.X 0 : Poly) ^ m * (MvPolynomial.X 1 : Poly) ^ 0 := by simp [u]
      rw [this, coeff_X_pow_mul_X_pow]
      refine if_neg fun h => ?_
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp [e] at this; omega
    have hvm0 : (v ^ m).coeff e = 0 := by
      have : v ^ m = (MvPolynomial.X 0 : Poly) ^ 0 * (MvPolynomial.X 1 : Poly) ^ m := by simp [v]
      rw [this, coeff_X_pow_mul_X_pow]
      refine if_neg fun h => ?_
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [e] at this; omega
    have hbin : ((u + v) ^ m).coeff e = (m.choose i : ℚ) := coeff_add_pow_uv m i (le_of_lt him)
    change (law g₀ m).coeff e = -(m.choose i : ℚ)
    rw [hlaw, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      huv0, MvPolynomial.coeff_add, hum0, hvm0, hbin, hdiff0]
    ring

-- Elementary divisibility: if m | C(m, i) for all 1 <= i < m, then m is prime
private lemma desc_prod_mul_factorial (a r : ℕ) (hr : r ≤ a) :
    (∏ j ∈ Finset.range r, (a - j)) * (a - r).factorial = a.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep : (a - r) * (a - (r + 1)).factorial = (a - r).factorial := by
      have hpos : a - r = (a - (r + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ]
    rw [hstep]
    exact ih (by omega)

private lemma prime_of_divisor_eq_self {m : ℕ} (hm : 2 ≤ m) (hd : divisor m = m) : m.Prime := by
  by_contra hnot
  set p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_lt : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) (fun h => hnot (h ▸ hp_prime))
  have hp_mem : p ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, hp_lt⟩
  have hm_dvd_ch : m ∣ m.choose p := by
    have h := Finset.gcd_dvd hp_mem (f := Nat.choose m)
    change divisor m ∣ m.choose p at h
    rwa [hd] at h
  rcases hm_dvd_ch with ⟨t, ht⟩
  have hrel : m * (m - 1).choose (p - 1) = p * m.choose p := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hp_lt)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ m - 1 by omega)
    have hsub : m - 1 - (p - 1) = m - p := by omega
    rw [hsub] at h2
    have hfac_m : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hfac_p : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hmul : (m * (m - 1).choose (p - 1)) * (p.factorial * (m - p).factorial) =
        (p * m.choose p) * (p.factorial * (m - p).factorial) := by
      calc (m * (m - 1).choose (p - 1)) * (p.factorial * (m - p).factorial)
          = p * (m * ((m - 1).choose (p - 1) * (p - 1).factorial * (m - p).factorial)) := by
              rw [hfac_p]; ring
        _ = p * (m * (m - 1).factorial) := by rw [h2]
        _ = p * m.factorial := by rw [← hfac_m]
        _ = p * (m.choose p * p.factorial * (m - p).factorial) := by rw [← h1]
        _ = (p * m.choose p) * (p.factorial * (m - p).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos (m - p))) hmul
  have hp_dvd_ch1 : p ∣ (m - 1).choose (p - 1) := by
    refine ⟨t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
    rw [hrel, ht]; ring
  have hprod_eq : (m - 1).choose (p - 1) * (p - 1).factorial =
      ∏ j ∈ Finset.range (p - 1), (m - 1 - j) := by
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ m - 1 by omega)
    have hsub : m - 1 - (p - 1) = m - p := by omega
    rw [hsub] at h2
    have h3 := desc_prod_mul_factorial (m - 1) (p - 1) (by omega)
    rw [hsub] at h3
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - p)) (h2.trans h3.symm)
  have hp_dvd_prod : p ∣ ∏ j ∈ Finset.range (p - 1), (m - 1 - j) := by
    rw [← hprod_eq]
    exact dvd_mul_of_dvd_left hp_dvd_ch1 _
  rcases hp_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_prod with ⟨j, hj, hpj⟩
  have hjlt : j < p - 1 := Finset.mem_range.mp hj
  rcases hp_dvd with ⟨q, hq⟩
  rcases hpj with ⟨s, hs⟩
  have hjp : p ∣ j + 1 := by
    refine ⟨q - s, ?_⟩
    have hle_m : p * s ≤ p * q := by rw [← hq, ← hs]; omega
    have hle : s ≤ q := by nlinarith
    have : p * (q - s) = p * q - p * s := Nat.mul_sub_left_distrib p q s
    omega
  have hle_p : p ≤ j + 1 := Nat.le_of_dvd (by omega) hjp
  omega

private theorem main_proof : ∀ m : ℕ, 2 ≤ m → ∀ b : ℕ → ℤ,
    (∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ)) = (divisor m : ℤ) →
    (m.Prime → ∀ i ∈ Finset.Ico 1 m, i ≠ 1 → b i = 0) →
    ((∀ g : ℕ → ℚ, reciprocal g (m - 1) =
      ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i) ↔ m.Prime) := by
  intro m hm b hb_sum hb_prime
  constructor
  · intro hall
    rcases g_test_values m hm with ⟨hrec, halpha⟩
    let g₀ : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
    have heq := hall g₀
    rw [hrec] at heq
    have hrhs : ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g₀ m i = -((divisor m : ℤ) : ℚ) := by
      calc ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g₀ m i
          = ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (-(m.choose i : ℚ)) := by
              refine Finset.sum_congr rfl fun i hi => by rw [halpha i hi]
        _ = -(∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = -(((∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ) : ℤ) : ℚ)) := by
              push_cast; rfl
        _ = -((divisor m : ℤ) : ℚ) := by rw [hb_sum]
    rw [hrhs] at heq
    have hd_q : (divisor m : ℚ) = (m : ℚ) := by
      have : ((divisor m : ℤ) : ℚ) = (divisor m : ℚ) := by norm_cast
      linarith
    have hd : divisor m = m := by exact_mod_cast hd_q
    exact prime_of_divisor_eq_self hm hd
  · intro hprime g
    have hd : divisor m = m := divisor_of_prime hprime
    have hzero := hb_prime hprime
    have h1mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, hm⟩
    have hb1_mul : b 1 * (m : ℤ) = (m : ℤ) := by
      have hsum1 : ∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ) = b 1 * (m.choose 1 : ℤ) := by
        refine Finset.sum_eq_single 1 ?_ ?_
        · intro i hi hne; rw [hzero i hi hne, zero_mul]
        · intro hnot; exact (hnot h1mem).elim
      rw [hsum1, Nat.choose_one_right, hd] at hb_sum
      exact hb_sum
    have hb1 : b 1 = 1 := by
      have hm0 : (m : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hm0 (by simpa using hb1_mul)
    have hrhs : ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha g m i = alpha g m 1 := by
      rw [Finset.sum_eq_single 1]
      · rw [hb1]; simp
      · intro i hi hne; rw [hzero i hi hne]; simp
      · intro hnot; exact (hnot h1mem).elim
    rw [hrhs, alpha_one_eq_reciprocal g m hm]

end

end OMA.S_mo_514984

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := OMA.S_mo_514984.main_proof
