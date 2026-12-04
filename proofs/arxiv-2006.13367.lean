import OMAStatements.S_arxiv_2006_13367

/-!
Row differences expand the alternating rank-selection determinant into
weighted Pascal minors. Each weighted minor is a monomial times its
ordinary Pascal minor, and the latter has nonnegative determinant by
column differences and the binomial recurrence. Converting positive
powers to falling factorials gives the second conjecture.
-/

open scoped BigOperators
open Finset Polynomial Matrix OMA.S_arxiv_2006_13367

namespace SubwordOrder

private theorem expand_rows {R : Type*} [CommRing R] {n : ℕ}
    (S : Fin n → Finset ℕ) (f : Fin n → ℕ → Fin n → R) :
    (Matrix.of fun (i j : Fin n) => ∑ a ∈ S i, f i a j).det =
      ∑ r ∈ Fintype.piFinset S, (Matrix.of fun (i j : Fin n) => f i (r i) j).det := by
  have hh := (Matrix.detRowAlternating (n := Fin n) (R := R)).toMultilinearMap.map_sum_finset f S
  have he : (fun i => ∑ a ∈ S i, f i a) =
      (fun i j => ∑ a ∈ S i, f i a j) := by ext i j; simp
  rw [he] at hh
  exact hh

private theorem choose_difference (a b c : ℕ) (hbc : b ≤ c) :
    (c.choose (a+1) : ℤ) - (b.choose (a+1) : ℤ) =
      ∑ i ∈ Ico b c, (i.choose a : ℤ) := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [sum_Ico_succ_top hc, ← ih, Nat.choose_succ_succ]
    push_cast
    ring

private theorem pascal_nonneg (n : ℕ) (a b : Fin n → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ (Matrix.of fun (i j : Fin n) => (b j).choose (a i) |>.cast (R := ℤ)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    generalize hm : a 0 = m
    induction m generalizing a b with
    | zero =>
      let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j => ((b j).choose (a i) : ℤ)
      let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j =>
        Fin.cases (A i 0) (fun j => A i j.succ - A i j.castSucc) j
      change 0 ≤ A.det
      rw [det_eq_of_forall_col_eq_smul_add_pred (A := A) (B := B) (fun _ => 1)
        (fun _ => rfl) (fun i j => by simp [B])]
      have hr : ∀ j : Fin n, B 0 j.succ = 0 := by simp [B,A,hm]
      have h0 : B 0 0 = 1 := by simp [B,A,hm]
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp only [hr, mul_zero, zero_mul, sum_const_zero, add_zero, h0, mul_one,
        one_mul, Fin.val_zero, pow_zero, Fin.succAbove_zero]
      let D : Fin n → Finset ℕ := fun j => Ico (b j.castSucc) (b j.succ)
      let C : Matrix (Fin n) (Fin n) ℤ := of fun i j =>
        ∑ t ∈ D j, (t.choose (a i.succ - 1) : ℤ)
      have hC : B.submatrix Fin.succ Fin.succ = C := by
        ext i j
        have ha' : a i.succ - 1 + 1 = a i.succ := by
          have hi := ha (Fin.succ_pos i)
          omega
        have hh := choose_difference (a i.succ - 1) (b j.castSucc) (b j.succ)
          (hb (Fin.castSucc_lt_succ (i := j))).le
        simpa only [submatrix_apply, A, B, C, D, of_apply, Fin.cases_succ, ha'] using hh
      rw [hC, ← det_transpose]
      have hh := expand_rows D (fun _ t i => (t.choose (a i.succ - 1) : ℤ))
      change 0 ≤ (Matrix.of fun j i => ∑ t ∈ D j, (t.choose (a i.succ - 1) : ℤ)).det
      rw [hh]
      apply sum_nonneg
      intro r hr
      have hr' := Fintype.mem_piFinset.mp hr
      have hmono : StrictMono r := by
        intro i j hij
        have hh' : i.succ ≤ j.castSucc := by
          change (i : ℕ) + 1 ≤ (j : ℕ)
          exact Nat.succ_le_of_lt hij
        have hri := (mem_Ico.mp (hr' i)).2
        have hrj := (mem_Ico.mp (hr' j)).1
        exact hri.trans_le ((hb.monotone hh').trans hrj)
      have hmonoa : StrictMono (fun i : Fin n => a i.succ - 1) := by
        intro i j hij
        change a i.succ - 1 < a j.succ - 1
        have hii := ha (Fin.succ_pos i)
        have hij' := ha (Fin.succ_lt_succ_iff.mpr hij)
        omega
      rw [← det_transpose]
      exact ih _ _ hmonoa hmono
    | succ m ihm =>
      by_cases hb0 : b 0 = 0
      · have hz : ∀ i : Fin (n+1), ((b 0).choose (a i) : ℤ) = 0 := by
          intro i
          have h := ha.monotone (Fin.zero_le i)
          rw [hb0, Nat.choose_eq_zero_of_lt (show 0 < a i by omega), Nat.cast_zero]
        rw [det_eq_zero_of_column_eq_zero (0 : Fin (n+1)) hz]
      have hapos (i : Fin (n+1)) : 0 < a i :=
        lt_of_lt_of_le (by omega : 0 < a 0) (ha.monotone (Fin.zero_le i))
      have hbpos (i : Fin (n+1)) : 0 < b i :=
        lt_of_lt_of_le (by omega : 0 < b 0) (hb.monotone (Fin.zero_le i))
      let a' (i : Fin (n+1)) := a i - 1
      let b' (i : Fin (n+1)) := b i - 1
      have ha' : StrictMono a' := by
        intro i j hij
        dsimp [a']
        have h := ha hij
        have hp := hapos i
        omega
      have hb' : StrictMono b' := by
        intro i j hij
        dsimp [b']
        have h := hb hij
        have hp := hbpos i
        omega
      have hmin : a' 0 = m := by simp [a',hm]
      have hdet := ihm a' b' ha' hb' hmin
      let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j => ((b j).choose (a i) : ℤ)
      let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j => ((b' j).choose (a' i) : ℤ)
      have hmuls : (∏ i, (a i : ℤ)) * A.det = (∏ j, (b j : ℤ)) * B.det := by
        rw [← det_mul_column, ← det_mul_row]
        congr 1
        ext i j
        have hbi : b' j + 1 = b j := by dsimp [b']; have := hbpos j; omega
        have hai : a' i + 1 = a i := by dsimp [a']; have := hapos i; omega
        have hchoose := Nat.add_one_mul_choose_eq (b' j) (a' i)
        rw [hbi, hai] at hchoose
        change (a i : ℤ) * ((b j).choose (a i) : ℤ) =
          (b j : ℤ) * ((b' j).choose (a' i) : ℤ)
        exact_mod_cast (by simpa [Nat.mul_comm] using hchoose.symm)
      have hprod : 0 < ∏ i, (a i : ℤ) := prod_pos (fun i _ => by exact_mod_cast hapos i)
      have hprod' : 0 ≤ ∏ j, (b j : ℤ) := prod_nonneg (fun _ _ => by positivity)
      change 0 ≤ A.det
      apply nonneg_of_mul_nonneg_right _ hprod
      rw [hmuls]
      exact mul_nonneg hprod' hdet


private theorem prod_monomials {I : Type*} (S : Finset I) (e : I → ℕ) (c : I → ℤ) :
    (∏ i ∈ S, monomial (e i) (c i)) = monomial (∑ i ∈ S, e i) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, ih, monomial_mul_monomial, sum_insert hi, prod_insert hi]

private theorem weighted_pascal {n : ℕ} (a b : Fin n → ℕ) :
    (Matrix.of fun i j => pascalWeight (a i) (b j)).det =
      monomial ((∑ j, b j) - ∑ i, a i)
        (Matrix.of fun (i j : Fin n) => ((b j).choose (a i) : ℤ)).det := by
  classical
  let d := (∑ j, b j) - ∑ i, a i
  let P : Matrix (Fin n) (Fin n) ℤ[X] := of fun i j => pascalWeight (a i) (b j)
  let C : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((b j).choose (a i) : ℤ)
  change P.det = monomial d C.det
  rw [Matrix.det_apply', Matrix.det_apply', map_sum]
  apply sum_congr rfl
  intro σ _
  have hp := prod_monomials (univ : Finset (Fin n)) (fun j => b j - a (σ j))
    (fun j => ((b j).choose (a (σ j)) : ℤ))
  change (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℤ[X]) * (∏ i, pascalWeight (a (σ i)) (b i)) =
    monomial d ((↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, ((b i).choose (a (σ i)) : ℤ))
  simp only [pascalWeight]
  rw [hp]
  by_cases h : ∀ i, a (σ i) ≤ b i
  · have hd : (∑ i, (b i - a (σ i))) = d := by
      rw [sum_tsub_distrib univ (fun i _ => h i), Equiv.sum_comp σ a]
    rw [hd, ← Polynomial.C_eq_intCast, Polynomial.C_mul_monomial]
    simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (∏ i, ((b i).choose (a (σ i)) : ℤ)) = 0 := prod_eq_zero (mem_univ i) (by
      rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])
    simp [hz]

private theorem rows_next {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hlast : ∀ j, A (Fin.last n) j = B (Fin.last n) j)
    (hnext : ∀ (i : Fin n) j, A i.castSucc j = B i.castSucc j + A i.succ j) :
    A.det = B.det := by
  let e : Equiv.Perm (Fin (n+1)) := Fin.revPerm
  rw [← det_submatrix_equiv_self e A, ← det_submatrix_equiv_self e B]
  apply det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
  · intro j
    exact hlast (e j)
  · intro i j
    simpa only [submatrix_apply, e, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, one_mul]
      using hnext i.rev (e j)

private theorem poly_nonneg {n : ℕ} (r : Fin (n+2) → ℕ) (h : StrictMono r)
    (d : ℕ) : 0 ≤ (homologyPolynomial r).coeff d := by
  classical
  let L := r (Fin.last (n+1))
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ[X] := of fun i j =>
    ∑ a ∈ Ico (r i.castSucc) L, pascalWeight a (r j.succ)
  let S (i : Fin (n+1)) := Ico (r i.castSucc) (r i.succ)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ[X] := of fun i j =>
    ∑ a ∈ S i, pascalWeight a (r j.succ)
  have heq : A.det = B.det := by
    apply rows_next
    · intro j
      rfl
    · intro i j
      have e : (i.castSucc.succ : Fin (n+2)) = i.succ.castSucc := Fin.ext rfl
      have h₁ : r i.castSucc.castSucc ≤ r i.succ.castSucc :=
        h.monotone (Fin.castSucc_le_castSucc_iff.mpr Fin.castSucc_lt_succ.le)
      have h₂ : r i.succ.castSucc ≤ L := h.monotone (Fin.le_last _)
      change (∑ a ∈ Ico (r i.castSucc.castSucc) L, pascalWeight a (r j.succ)) =
        (∑ a ∈ Ico (r i.castSucc.castSucc) (r i.castSucc.succ), pascalWeight a (r j.succ)) +
          ∑ a ∈ Ico (r i.succ.castSucc) L, pascalWeight a (r j.succ)
      rw [e, sum_Ico_consecutive _ h₁ h₂]
  change 0 ≤ A.det.coeff d
  rw [heq]
  have hsum := expand_rows S (fun _ a j => pascalWeight a (r j.succ))
  change 0 ≤ B.det.coeff d
  rw [show B.det = _ from hsum, Polynomial.finsetSum_coeff]
  apply sum_nonneg
  intro s hs
  have hs' := Fintype.mem_piFinset.mp hs
  have hsmono : StrictMono s := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change (i : ℕ) + 1 ≤ (j : ℕ)
      exact Nat.succ_le_of_lt hij
    exact (mem_Ico.mp (hs' i)).2.trans_le ((h.monotone hij').trans (mem_Ico.mp (hs' j)).1)
  rw [weighted_pascal]
  have hc := pascal_nonneg (n+1) s (fun j => r j.succ) hsmono
    (fun _ _ hlt => h (Fin.succ_lt_succ_iff.mpr hlt))
  rw [Polynomial.coeff_monomial]
  split <;> simp_all

private theorem poly_const_zero {n : ℕ} (r : Fin (n+2) → ℕ) :
    (homologyPolynomial r).coeff 0 = 0 := by
  classical
  rw [coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom 0 (Matrix.det _) = 0
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last n)
  intro i
  change Polynomial.evalRingHom 0 (∑ a ∈ Ico (r i.castSucc) (r (Fin.last (n+1))),
    pascalWeight a (r (Fin.last n).succ)) = 0
  rw [map_sum]
  apply sum_eq_zero
  intro a ha
  have hdeg : r (Fin.last (n+1)) - a ≠ 0 := by
    have hh := (mem_Ico.mp ha).2
    omega
  simp only [pascalWeight, Fin.succ_last, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
    zero_pow hdeg, mul_zero]

private theorem tensor_expansion {n : ℕ} (r : Fin (n+2) → ℕ) (hr : StrictMono r)
    (A : Type) [Fintype A] [DecidableEq A] :
    ∃ c : ℕ →₀ ℕ, c 0 = 0 ∧ ∀ g : Equiv.Perm A,
      (homologyPolynomial r).eval ((fixedLetters g : ℤ)-1) =
        c.sum (fun j d => (d : ℤ) * (((fixedLetters g : ℤ)-1)^j)) := by
  classical
  let p := homologyPolynomial r
  have hn (j : ℕ) : 0 ≤ p.coeff j := poly_nonneg r hr j
  let c : ℕ →₀ ℕ := Finsupp.onFinset p.support (fun j => (p.coeff j).toNat)
    (fun j hj => Polynomial.mem_support_iff.mpr (fun hz => hj (by simp [hz])))
  have hcoef (j : ℕ) : (c j : ℤ) = p.coeff j := Int.toNat_of_nonneg (hn j)
  have hsup : c.support = p.support := by
    ext j
    rw [Finsupp.mem_support_iff, Polynomial.mem_support_iff, ← hcoef]
    exact not_congr Int.natCast_eq_zero.symm
  refine ⟨c, ?_, ?_⟩
  · exact_mod_cast (hcoef 0).trans (poly_const_zero r)
  · intro g
    change p.eval _ = _
    rw [Polynomial.eval_eq_sum, Polynomial.sum, Finsupp.sum, hsup]
    exact sum_congr rfl (fun j _ => by rw [hcoef])

private theorem binomial_cancel (b : ℕ) (hb : 0 < b) :
    ∑ a ∈ range (b+1), (pascalWeight a b).eval (-1) = 0 := by
  have h := add_pow (1 : ℤ) (-1) b
  simpa [pascalWeight, mul_comm, zero_pow hb.ne'] using h.symm

private theorem poly_neg_one {n : ℕ} (r : Fin (n+2) → ℕ)
    (hr : StrictMono r) (h0 : r 0 = 0) :
    (homologyPolynomial r).eval (-1) = (-1 : ℤ)^(n+1) := by
  classical
  let L := r (Fin.last (n+1))
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := of fun i j =>
    ∑ a ∈ Ico (r i.castSucc) L, (pascalWeight a (r j.succ)).eval (-1)
  have he : (homologyPolynomial r).eval (-1) = M.det := by
    change evalRingHom (-1) (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change evalRingHom (-1) (∑ a ∈ Ico (r i.castSucc) L, pascalWeight a (r j.succ)) =
      ∑ a ∈ Ico (r i.castSucc) L, (pascalWeight a (r j.succ)).eval (-1)
    exact map_sum (evalRingHom (-1)) _ _
  rw [he]
  have hb (j : Fin (n+1)) : 0 < r j.succ := h0 ▸ hr (Fin.succ_pos j)
  have hj0 (j : Fin (n+1)) (hj : j ≠ Fin.last n) : M 0 j = 0 := by
    have hbL : r j.succ + 1 ≤ L := by
      have hs : j.succ < Fin.last (n+1) :=
        Fin.succ_last n ▸ (Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne (Fin.le_last _) hj))
      exact Nat.succ_le_of_lt (hr hs)
    change (∑ a ∈ Ico (r (0 : Fin (n+1)).castSucc) L, _) = _
    rw [Fin.castSucc_zero, h0, Nat.Ico_zero_eq_range]
    refine (sum_subset (range_mono hbL) ?_).symm.trans (binomial_cancel _ (hb j))
    intro a _ ha
    have hlt : r j.succ < a := by
      rw [mem_range, not_lt] at ha
      omega
    simp [pascalWeight, Nat.choose_eq_zero_of_lt hlt]
  have hl : M 0 (Fin.last n) = -1 := by
    change (∑ a ∈ Ico (r (0 : Fin (n+1)).castSucc) L,
      (pascalWeight a (r (Fin.last n).succ)).eval (-1)) = _
    rw [Fin.castSucc_zero, h0, Nat.Ico_zero_eq_range, Fin.succ_last]
    change (∑ a ∈ range L, (pascalWeight a L).eval (-1)) = _
    have h := binomial_cancel L (by simpa [L] using hb (Fin.last n))
    rw [sum_range_succ, show (pascalWeight L L).eval (-1) = 1 by simp [pascalWeight]] at h
    linarith
  let D : Matrix (Fin n) (Fin n) ℤ := M.submatrix Fin.succ (Fin.last n).succAbove
  have hD_apply (i j : Fin n) :
      D i j = ∑ a ∈ Ico (r i.succ.castSucc) L, (pascalWeight a (r j.castSucc.succ)).eval (-1) := by
    simp [D, M, Fin.succAbove_last]
  have htri : D.IsUpperTriangular := by
    intro i j hij
    rw [hD_apply]
    apply sum_eq_zero
    intro a ha
    have hh : j.castSucc.succ < i.succ.castSucc := by
      change (j : ℕ)+1 < (i : ℕ)+1
      exact Nat.succ_lt_succ hij
    have hlt := (hr hh).trans_le (mem_Ico.mp ha).1
    simp [pascalWeight, Nat.choose_eq_zero_of_lt hlt]
  have hdiag (i : Fin n) : D i i = 1 := by
    rw [hD_apply]
    have heq : (i.succ.castSucc : Fin (n+2)) = i.castSucc.succ := Fin.ext rfl
    rw [heq]
    let a₀ := r i.castSucc.succ
    have hbelow : a₀ < L := by
      apply hr
      change (i : ℕ)+1 < n+1
      exact Nat.succ_lt_succ i.isLt
    rw [sum_eq_single a₀]
    · simp [a₀, pascalWeight]
    · intro a ha hne
      have hlt : a₀ < a := lt_of_le_of_ne (mem_Ico.mp ha).1 hne.symm
      change (pascalWeight a a₀).eval (-1) = 0
      simp [pascalWeight, Nat.choose_eq_zero_of_lt hlt]
    · exact fun hh => (hh (mem_Ico.mpr ⟨le_rfl,hbelow⟩)).elim
  have hD : D.det = 1 := by rw [det_of_isUpperTriangular htri]; simp [hdiag]
  rw [det_succ_row_zero, sum_eq_single (Fin.last n)]
  · rw [hl]
    change (-1 : ℤ)^n * (-1) * D.det = _
    rw [hD, mul_one, pow_succ]
  · intro j _ hj
    rw [hj0 j hj, mul_zero, zero_mul]
  · simp

private noncomputable def falling (r : ℕ) : ℤ[X] :=
  ∏ j ∈ range r, (X + C (1-(j : ℤ)))

private theorem falling_succ (r : ℕ) :
    falling (r+1) = falling r * (X + C (1-(r : ℤ))) := by
  simp [falling, prod_range_succ]

private theorem eval_falling (x r : ℕ) :
    (falling r).eval ((x : ℤ)-1) = (x.descFactorial r : ℤ) := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    rw [falling_succ, eval_mul, ih, eval_add, eval_X, eval_C, Nat.descFactorial_succ]
    by_cases hh : r ≤ x
    · rw [Nat.cast_mul, Nat.cast_sub hh]
      ring
    · have hz := Nat.descFactorial_of_lt (lt_of_not_ge hh)
      simp [hz]

private def PosFall (p : ℤ[X]) : Prop :=
  ∃ c : Multiset ℕ, (∀ j ∈ c, 2 ≤ j) ∧ p = (c.map falling).sum

private theorem posFall_zero : PosFall 0 := ⟨0, by simp, by simp⟩

private theorem posFall_add {p q : ℤ[X]} (h : PosFall p) (h' : PosFall q) :
    PosFall (p+q) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  exact ⟨c+d, fun j hj => (Multiset.mem_add.mp hj).elim (hc j) (hd j), by simp⟩

private theorem posFall_single {j : ℕ} (h : 2 ≤ j) : PosFall (falling j) :=
  ⟨{j}, by simpa, by simp⟩

private theorem posFall_natMul {p : ℤ[X]} (hp : PosFall p) (n : ℕ) :
    PosFall ((n : ℤ[X]) * p) := by
  induction n with
  | zero => simpa using posFall_zero
  | succ n ih => simpa [Nat.cast_succ, add_mul] using posFall_add ih hp

private theorem posFall_mulX {p : ℤ[X]} (hp : PosFall p) : PosFall (X*p) := by
  obtain ⟨c,hc,rfl⟩ := hp
  induction c using Multiset.induction_on with
  | empty => simpa using posFall_zero
  | cons j c ih =>
    have hj := hc j (by simp)
    have harith : (j : ℤ) - 1 = ((j-1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hrec : X*falling j = falling (j+1) + ((j-1 : ℕ) : ℤ[X])*falling j := by
      rw [falling_succ, ← Polynomial.C_eq_natCast, ← harith, mul_add, mul_comm (falling j) X,
        mul_comm (falling j) (C _), add_assoc, ← add_mul, ← map_add]
      simp
    rw [Multiset.map_cons, Multiset.sum_cons, mul_add, hrec]
    exact posFall_add
      (posFall_add (posFall_single (by omega)) (posFall_natMul (posFall_single hj) _))
      (ih (fun a ha => hc a (Multiset.mem_cons_of_mem ha)))

private theorem powers_to_falling (j : ℕ) :
    PosFall (X^(j+1) + C ((-1 : ℤ)^(j+1))*X -
      (if Even (j+1) then falling 2 else 0)) := by
  induction j with
  | zero => simpa using posFall_zero
  | succ j ih =>
    let E := X ^ (j+1) + C ((-1:ℤ)^(j+1))*X - (if Even (j+1) then falling 2 else 0)
    have hX := posFall_mulX (p := E) ih
    by_cases h : Even (j+1)
    · have hn : ¬ Even (j+1+1) := fun hp => Nat.even_add_one.mp hp h
      have hs : (-1 : ℤ)^(j+1) = 1 := h.neg_one_pow
      have he : X^(j+1+1) + C ((-1 : ℤ)^(j+1+1))*X -
          (if Even (j+1+1) then falling 2 else 0) = X*E + falling 3 := by
        rw [if_neg hn, pow_succ (-1:ℤ), hs]
        simp [E, h, hs, falling, prod_range_succ]
        ring
      exact he ▸ posFall_add hX (posFall_single (by decide))
    · have hn : Even (j+1+1) := Nat.even_add_one.mpr h
      have hs : (-1 : ℤ)^(j+1) = -1 := (Nat.not_even_iff_odd.mp h).neg_one_pow
      have he : X^(j+1+1) + C ((-1 : ℤ)^(j+1+1))*X -
          (if Even (j+1+1) then falling 2 else 0) = X*E := by
        rw [if_pos hn, pow_succ (-1:ℤ), hs]
        simp [E, h, hs, falling, prod_range_succ]
        ring
      exact he ▸ hX

private theorem corrected_power (j : ℕ) (hj : 0 < j) :
    PosFall (X^j + C ((-1:ℤ)^j)*X) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  have hh := powers_to_falling k
  by_cases he : Even (k+1)
  · rw [if_pos he] at hh
    have hsum := posFall_add hh (posFall_single (j := 2) (by decide))
    simpa using hsum
  · simpa [he] using hh

private theorem corrected_polynomial (p : ℤ[X]) (hpos : ∀ j, 0 ≤ p.coeff j)
    (hz : p.coeff 0 = 0) : PosFall (p+C (p.eval (-1))*X) := by
  classical
  have hp : p + C (p.eval (-1))*X = ∑ j ∈ p.support,
      C (p.coeff j) * (X^j + C ((-1:ℤ)^j)*X) := by
    simp_rw [mul_add, Finset.sum_add_distrib, C_mul_X_pow_eq_monomial]
    rw [show (∑ j ∈ p.support, monomial j (p.coeff j)) = p from sum_monomial_eq p]
    congr 1
    rw [eval_eq_sum, Polynomial.sum, map_sum, sum_mul]
    exact sum_congr rfl (fun j _ => by rw [map_mul, mul_assoc])
  rw [hp]
  apply Finset.sum_induction _ PosFall (fun _ _ => posFall_add) posFall_zero
  intro j hj
  have hj0 : 0 < j := by
    by_contra! hh
    exact (Polynomial.mem_support_iff.mp hj) (by rwa [show j = 0 by omega])
  have hpj : ((p.coeff j).toNat : ℤ) = p.coeff j := Int.toNat_of_nonneg (hpos j)
  have hC : C (p.coeff j) = ((p.coeff j).toNat : ℤ[X]) := by
    calc
      C (p.coeff j) = C ((p.coeff j).toNat : ℤ) := congrArg C hpj.symm
      _ = _ := map_natCast C _
  rw [hC]
  exact posFall_natMul (corrected_power j hj0) _

theorem solve : type_of% @OMA.S_arxiv_2006_13367.main := by
  classical
  intro n r hr h0 A _ _ _
  refine ⟨tensor_expansion r hr A, ?_⟩
  let p := homologyPolynomial r
  obtain ⟨c,hc,he⟩ := corrected_polynomial p (poly_nonneg r hr) (poly_const_zero r)
  let d := c.filter (fun j => j ≤ Fintype.card A)
  refine ⟨d, fun j hj => ⟨hc j (Multiset.mem_filter.mp hj).1, (Multiset.mem_filter.mp hj).2⟩, ?_⟩
  intro g
  let x := fixedLetters g
  have hxc : x ≤ Fintype.card A := by
    unfold x fixedLetters
    exact Finset.card_filter_le _ _
  have hsum : (c.map (fun j => (x.descFactorial j : ℤ))).sum =
      (d.map (fun j => (x.descFactorial j : ℤ))).sum := by
    change _ = ((c.filter _).map _).sum
    clear he hc d
    induction c using Multiset.induction_on with
    | empty => simp
    | cons j c ih =>
      by_cases hj : j ≤ Fintype.card A
      · simp [hj, ih]
      · have hz := Nat.descFactorial_of_lt (lt_of_le_of_lt hxc (lt_of_not_ge hj))
        simp [hj, hz, ih]
  have hev := congrArg (evalRingHom ((x : ℤ)-1)) he
  have hs : p.eval (-1) = (-1 : ℤ)^(n+1) := poly_neg_one r hr h0
  change p.eval ((x : ℤ)-1) + (-1 : ℤ)^(n+1)*((x : ℤ)-1) = _
  simpa only [map_add, map_mul, Polynomial.coe_evalRingHom, eval_C, eval_X, hs,
    map_multiset_sum, Multiset.map_map, Function.comp_apply, eval_falling, hsum] using hev

end SubwordOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13367.main := SubwordOrder.solve
