import OMAStatements.S_mo_213038
import Mathlib

/-!
Proof of Warning's second theorem for homogeneous polynomials of equal positive degree
over a finite field `K` of cardinality `q = Fintype.card K`:

- If `n ≤ m * d`, then `n - m * d = 0`, and `0 : Fin n → K` is a common zero because each `f i`
  is homogeneous of degree `d > 0`.
- If `m * d < n`, form the indicator polynomial `P = ∏ i, (1 - (f i) ^ (q - 1))` and reduce
  every variable exponent `k` via `k ↦ if k = 0 then 0 else (k - 1) % (q - 1) + 1`.
  The resulting polynomial `R` agrees with `P` on `Fin n → K`, is nonzero since `eval 0 R = 1`,
  has `degreeOf j R ≤ q - 1` in every variable `j`, and has `totalDegree R ≤ m * d * (q - 1)`.
  Inducting on `n` via `MvPolynomial.finSuccEquiv` shows that any nonzero polynomial in `n`
  variables with individual degrees `≤ q - 1` and total degree `≤ t` is nonzero at least
  `warnBound q (n * (q - 1) - t)` times, which equals `q ^ (n - m * d)` when
  `t = m * d * (q - 1)`.
-/

namespace Mo213038Proof

open MvPolynomial

private def redExp (q k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (q - 1) + 1

private lemma redExp_le (hq : 2 ≤ q) (k : ℕ) : redExp q k ≤ q - 1 := by
  unfold redExp
  split_ifs with hk
  · omega
  · have hmod := Nat.mod_lt (k - 1) (by omega : 0 < q - 1)
    omega

private lemma redExp_le_self (k : ℕ) : redExp q k ≤ k := by
  unfold redExp
  split_ifs with hk
  · omega
  · have hmod : (k - 1) % (q - 1) ≤ k - 1 := Nat.mod_le _ _
    omega

private lemma pow_redExp_eq {K : Type*} [Field K] [Fintype K] (x : K) (k : ℕ) :
    x ^ redExp (Fintype.card K) k = x ^ k := by
  classical
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  unfold redExp
  split_ifs with hk
  · subst hk; rfl
  · by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega), zero_pow hk]
    · have hpow : x ^ (q - 1) = 1 := by
        obtain ⟨u, rfl⟩ := Ne.isUnit hx
        rw [← Units.val_pow_eq_pow_val, ← Fintype.card_units]
        simp [pow_card_eq_one]
      have hdiv : (k - 1) % (q - 1) + 1 + (q - 1) * ((k - 1) / (q - 1)) = k := by
        have := Nat.mod_add_div (k - 1) (q - 1)
        omega
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, mul_one]

private noncomputable def redMonom (q n : ℕ) (α : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  α.mapRange (redExp q) rfl

private noncomputable def redPoly {K : Type*} [CommSemiring K] (q n : ℕ)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ α ∈ p.support, monomial (redMonom q n α) (p.coeff α)

private lemma eval_redPoly {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (x : Fin n → K) (p : MvPolynomial (Fin n) K) :
    eval x (redPoly (Fintype.card K) n p) = eval x p := by
  unfold redPoly
  rw [map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [eval_monomial]
  congr 1
  simp only [Finsupp.prod_pow, redMonom]
  refine Finset.prod_congr rfl fun i _ => pow_redExp_eq (x i) (α i)

private lemma mem_support_redPoly {K : Type*} [CommSemiring K] {q n : ℕ}
    {p : MvPolynomial (Fin n) K} {β : Fin n →₀ ℕ} (hβ : β ∈ (redPoly q n p).support) :
    ∃ α ∈ p.support, redMonom q n α = β := by
  rw [mem_support_iff, redPoly, coeff_sum] at hβ
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [coeff_monomial] at hne
  split_ifs at hne with heq
  · exact ⟨α, hα, heq⟩
  · exact False.elim (hne rfl)

private lemma degreeOf_redPoly_le {K : Type*} [CommSemiring K] {q n : ℕ} (hq : 2 ≤ q)
    (p : MvPolynomial (Fin n) K) (j : Fin n) :
    (redPoly q n p).degreeOf j ≤ q - 1 := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro β hβ
  obtain ⟨α, _, rfl⟩ := mem_support_redPoly hβ
  simp only [redMonom]
  exact redExp_le hq (α j)

private lemma totalDegree_redPoly_le {K : Type*} [CommSemiring K] {q n : ℕ}
    (p : MvPolynomial (Fin n) K) :
    (redPoly q n p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree, totalDegree]
  apply Finset.sup_le
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := mem_support_redPoly hβ
  calc
    (redMonom q n α).sum (fun _ e => e)
      = ∑ j : Fin n, redExp q (α j) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rfl
    _ ≤ ∑ j : Fin n, α j := Finset.sum_le_sum fun j _ => redExp_le_self (α j)
    _ = α.sum (fun _ e => e) := by simp [Finsupp.sum_fintype]
    _ ≤ p.support.sup (fun s => s.sum fun _ e => e) :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hα

private def warnBound (q s : ℕ) : ℕ :=
  if s = 0 then 1
  else ((s - 1) % (q - 1) + 2) * q ^ ((s - 1) / (q - 1))

private lemma warnBound_le_mul (hq : 2 ≤ q) (s e : ℕ) (he : e ≤ q - 1) :
    warnBound q s ≤ (e + 1) * warnBound q (s - e) := by
  unfold warnBound
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    by_cases hse : s ≤ e
    · have hsub : s - e = 0 := Nat.sub_eq_zero_of_le hse
      rw [if_neg hs0, if_pos hsub, mul_one]
      have hlt : s - 1 < q - 1 := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, pow_zero, mul_one]
      omega
    · have hse_pos : 0 < s - e := by omega
      have hse0 : s - e ≠ 0 := Nat.ne_of_gt hse_pos
      rw [if_neg hs0, if_neg hse0]
      set m := q - 1
      have hm : 0 < m := by omega
      set k := (s - 1) / m
      set r := (s - 1) % m
      have hr : r < m := Nat.mod_lt (s - 1) hm
      have hdiv : m * k + r = s - 1 := Nat.div_add_mod (s - 1) m
      by_cases her : e ≤ r
      · have hsub1 : (s - e) - 1 = m * k + (r - e) := by omega
        have hrem : (s - e - 1) % m = r - e := by
          rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hquo : (s - e - 1) / m = k := by
          rw [hsub1, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hrem, hquo]
        have hmul : r + 2 ≤ (e + 1) * (r - e + 2) := by
          zify [her]
          nlinarith
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right (q ^ k) hmul
      · have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
          rw [hk_eq, mul_zero, zero_add] at hdiv
          omega
        have hm_mul : m * (k - 1) + m = m * k := by
          rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
        have hdiv' : m * (k - 1) + m + r = s - 1 := by linarith [hm_mul, hdiv]
        clear hm_mul hdiv
        have hsub1 : (s - e) - 1 = m * (k - 1) + (m + r - e) := by omega
        have hr2 : m + r - e < m := by omega
        have hrem : (s - e - 1) % m = m + r - e := by
          rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
        have hquo : (s - e - 1) / m = k - 1 := by
          rw [hsub1, Nat.mul_add_div hm, Nat.div_eq_of_lt hr2, add_zero]
        rw [hrem, hquo]
        have hqk : q ^ k = q * q ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hqk, ← mul_assoc, ← mul_assoc]
        have hmul : (r + 2) * q ≤ (e + 1) * (m + r - e + 2) := by
          have hemr : e ≤ m + r := by omega
          have hm_eq : m + 1 = q := by omega
          zify [hemr, hm_eq]
          nlinarith
        exact Nat.mul_le_mul_right (q ^ (k - 1)) hmul

private lemma warnBound_succ (hq : 2 ≤ q) (s : ℕ) :
    warnBound q s ≤ warnBound q (s + 1) := by
  unfold warnBound
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · rw [if_neg hs0, if_neg (by omega)]
    set m := q - 1
    have hm : 0 < m := by omega
    set k := (s - 1) / m
    set r := (s - 1) % m
    have hr : r < m := Nat.mod_lt (s - 1) hm
    have hdiv : m * k + r = s - 1 := Nat.div_add_mod (s - 1) m
    by_cases hrm : r + 1 < m
    · have hs1 : s + 1 - 1 = m * k + (r + 1) := by omega
      rw [hs1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm,
        Nat.mul_add_div hm, Nat.div_eq_of_lt hrm, add_zero]
      exact Nat.mul_le_mul_right _ (by omega)
    · have hr_eq : r + 1 = m := by omega
      have hm1 : m * (k + 1) = m * k + m := by ring
      have hs1 : s + 1 - 1 = m * (k + 1) + 0 := by omega
      rw [hs1, Nat.mul_add_mod, Nat.mod_eq_of_lt hm,
        Nat.mul_add_div hm, Nat.div_eq_of_lt hm, add_zero, pow_succ', ← mul_assoc]
      have hrm2 : r + 2 = q := by omega
      rw [hrm2]
      exact Nat.mul_le_mul_right _ (by omega)

private lemma warnBound_mono (hq : 2 ≤ q) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    warnBound q s₁ ≤ warnBound q s₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (warnBound_succ hq m)

private lemma card_nonzero_ge_warnBound {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (R : MvPolynomial (Fin n) K),
      R ≠ 0 →
      (∀ j : Fin n, R.degreeOf j ≤ Fintype.card K - 1) →
      ∀ t : ℕ, R.totalDegree ≤ t →
      warnBound (Fintype.card K) (n * (Fintype.card K - 1) - t) ≤
        (Finset.univ.filter fun x : Fin n → K => eval x R ≠ 0).card := by
  classical
  intro n
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  induction n with
  | zero =>
      intro R hR _ t _
      simp only [zero_mul, Nat.zero_sub]
      unfold warnBound
      rw [if_pos rfl]
      refine Finset.card_pos.mpr ⟨Fin.elim0, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hR' : R = C (R.coeff 0) := eq_C_of_isEmpty R
      have hc : R.coeff 0 ≠ 0 := by
        intro hc0
        apply hR
        rw [hR', hc0, map_zero]
      rw [hR', eval_C]
      exact hc
  | succ n ih =>
      intro R hR hdeg t ht
      let p : Polynomial (MvPolynomial (Fin n) K) := finSuccEquiv K n R
      have hp0 : p ≠ 0 := by
        intro hp
        exact hR ((finSuccEquiv K n).injective (by simpa [p] using hp))
      set d0 := p.natDegree
      set c := p.leadingCoeff
      have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hd0_deg : d0 ≤ R.degreeOf 0 := by
        rw [show d0 = (finSuccEquiv K n R).natDegree from rfl, natDegree_finSuccEquiv]
      have hd0_le : d0 ≤ q - 1 := le_trans hd0_deg (hdeg 0)
      have hc_deg : ∀ j : Fin n, c.degreeOf j ≤ q - 1 := fun j =>
        le_trans (degreeOf_coeff_finSuccEquiv R j d0) (hdeg j.succ)
      have hc_tot : c.totalDegree + d0 ≤ R.totalDegree :=
        totalDegree_coeff_finSuccEquiv_add_le R d0 hc0
      have hc_tot_le : c.totalDegree ≤ t - d0 := by omega
      have h_ih := ih c hc0 hc_deg (t - d0) hc_tot_le
      set S_c := Finset.univ.filter fun s : Fin n → K => eval s c ≠ 0
      set e := q - 1 - d0
      have he : e ≤ q - 1 := Nat.sub_le _ _
      have hs_le : ((n + 1) * (q - 1) - t) - e ≤ n * (q - 1) - (t - d0) := by
        have hd0_t : d0 ≤ t := by omega
        have hmul : (n + 1) * (q - 1) = n * (q - 1) + (q - 1) := by ring
        omega
      have hbound : warnBound q ((n + 1) * (q - 1) - t) ≤ (e + 1) * S_c.card := by
        calc
          warnBound q ((n + 1) * (q - 1) - t)
            ≤ (e + 1) * warnBound q (((n + 1) * (q - 1) - t) - e) :=
                warnBound_le_mul hq _ e he
          _ ≤ (e + 1) * warnBound q (n * (q - 1) - (t - d0)) :=
                Nat.mul_le_mul_left (e + 1) (warnBound_mono hq hs_le)
          _ ≤ (e + 1) * S_c.card :=
                Nat.mul_le_mul_left (e + 1) h_ih
      let T := S_c.sigma fun s : Fin n → K =>
        Finset.univ.filter fun y : K => Polynomial.eval y (Polynomial.map (eval s) p) ≠ 0
      have hT_card : (e + 1) * S_c.card ≤ T.card := by
        rw [Finset.card_sigma, mul_comm]
        refine Finset.card_nsmul_le_sum S_c _ (e + 1) fun s hs => ?_
        rw [Finset.mem_filter] at hs
        have hsc : eval s c ≠ 0 := hs.2
        let qpoly := Polynomial.map (eval s) p
        have hq0 : qpoly ≠ 0 := by
          intro hq_zero
          have hcoef : qpoly.coeff d0 = 0 := by rw [hq_zero, Polynomial.coeff_zero]
          rw [Polynomial.coeff_map] at hcoef
          exact hsc hcoef
        have hq_deg : qpoly.natDegree ≤ d0 := Polynomial.natDegree_map_le
        have hroots : (Finset.univ.filter fun y : K => qpoly.eval y = 0).card ≤ d0 := by
          have hsub : Finset.univ.filter (fun y : K => qpoly.eval y = 0) ⊆ qpoly.roots.toFinset := by
            intro y hy
            rw [Finset.mem_filter] at hy
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
            exact hy.2
          calc
            (Finset.univ.filter fun y : K => qpoly.eval y = 0).card
              ≤ qpoly.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ Multiset.card qpoly.roots := Multiset.toFinset_card_le _
            _ ≤ qpoly.natDegree := Polynomial.card_roots' qpoly
            _ ≤ d0 := hq_deg
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun y : K => qpoly.eval y = 0)
        rw [Finset.card_univ] at hsum
        change (Finset.univ.filter fun y : K => qpoly.eval y = 0).card +
          (Finset.univ.filter fun y : K => qpoly.eval y ≠ 0).card = q at hsum
        dsimp only [qpoly] at hroots hsum
        omega
      have hT_le : T.card ≤ (Finset.univ.filter fun x : Fin (n + 1) → K => eval x R ≠ 0).card := by
        refine Finset.card_le_card_of_injOn (fun a => Fin.cons a.2 a.1) ?_ ?_
        · intro a ha
          rw [Finset.mem_coe, Finset.mem_sigma] at ha
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eval_eq_eval_mv_eval']
          exact (Finset.mem_filter.mp ha.2).2
        · intro a ha b hb hab
          have h0 : a.2 = b.2 := by
            have := congr_fun hab 0
            simpa using this
          have ht : a.1 = b.1 := by
            have := congr_arg Fin.tail hab
            simpa using this
          exact Sigma.ext ht (heq_of_eq h0)
      exact le_trans hbound (le_trans hT_card hT_le)

private lemma warnBound_mul_pred (hq : 2 ≤ q) (k : ℕ) (hk : 0 < k) :
    warnBound q (k * (q - 1)) = q ^ k := by
  unfold warnBound
  have hne : k * (q - 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hk (by omega))
  rw [if_neg hne]
  have hsub : k * (q - 1) - 1 = (q - 1) * (k - 1) + (q - 2) := by
    have : (q - 1) * (k - 1) + (q - 1) = k * (q - 1) := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega, mul_comm]
    omega
  have hlt : q - 2 < q - 1 := by omega
  have hmod : (k * (q - 1) - 1) % (q - 1) = q - 2 := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv : (k * (q - 1) - 1) / (q - 1) = k - 1 := by
    rw [hsub, Nat.mul_add_div (by omega : 0 < q - 1), Nat.div_eq_of_lt hlt, add_zero]
  rw [hmod, hdiv]
  have hq2 : q - 2 + 2 = q := by omega
  rw [hq2]
  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

private lemma eval_zero_of_isHomogeneous {K : Type*} [CommSemiring K] {n d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    eval 0 f = 0 := by
  rw [eval_zero]
  by_contra hc
  have hdeg := hf hc
  simp at hdeg
  omega

theorem solution_main : ∀ (K : Type) [Field K] [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).IsHomogeneous d),
    Fintype.card K ^ (n - m * d) ≤ Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} := by
  classical
  intro K _ _ n m d hd f hf
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hzero : ∀ i, eval 0 (f i) = 0 := fun i => eval_zero_of_isHomogeneous hd (hf i)
  by_cases hnm : n ≤ m * d
  · rw [Nat.sub_eq_zero_of_le hnm, pow_zero]
    have : Nonempty {x : Fin n → K // ∀ i, eval x (f i) = 0} := ⟨⟨0, hzero⟩⟩
    exact Nat.card_pos
  · have hlt : m * d < n := Nat.lt_of_not_ge hnm
    let P : MvPolynomial (Fin n) K := ∏ i : Fin m, (1 - f i ^ (q - 1))
    let R : MvPolynomial (Fin n) K := redPoly q n P
    have hP_zero : eval 0 P = 1 := by
      simp only [P, map_prod, map_sub, map_one, map_pow]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hzero i, zero_pow (by omega), sub_zero]
    have hR_zero : eval 0 R = 1 := by
      rw [eval_redPoly, hP_zero]
    have hR0 : R ≠ 0 := by
      intro hR
      rw [hR, map_zero] at hR_zero
      exact zero_ne_one hR_zero
    have hR_deg : ∀ j : Fin n, R.degreeOf j ≤ q - 1 := degreeOf_redPoly_le hq P
    have hP_tot : P.totalDegree ≤ m * d * (q - 1) := by
      calc
        P.totalDegree ≤ ∑ i : Fin m, (1 - f i ^ (q - 1)).totalDegree :=
          totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin m, d * (q - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            (1 - f i ^ (q - 1)).totalDegree
              ≤ max (1 : MvPolynomial (Fin n) K).totalDegree (f i ^ (q - 1)).totalDegree :=
                totalDegree_sub _ _
            _ ≤ max 0 ((q - 1) * (f i).totalDegree) := by
              rw [totalDegree_one]
              exact max_le_max le_rfl (totalDegree_pow _ _)
            _ = (q - 1) * (f i).totalDegree := by simp
            _ ≤ (q - 1) * d := Nat.mul_le_mul_left _ (hf i).totalDegree_le
            _ = d * (q - 1) := mul_comm _ _
        _ = m * d * (q - 1) := by simp [mul_assoc]
    have hR_tot : R.totalDegree ≤ m * d * (q - 1) :=
      le_trans (totalDegree_redPoly_le P) hP_tot
    have hcard := card_nonzero_ge_warnBound n R hR0 hR_deg (m * d * (q - 1)) hR_tot
    have hsub_eq : n * (q - 1) - m * d * (q - 1) = (n - m * d) * (q - 1) := by
      rw [Nat.sub_mul]
    rw [hsub_eq, warnBound_mul_pred hq (n - m * d) (by omega)] at hcard
    have hsub_set :
        (Finset.univ.filter fun x : Fin n → K => eval x R ≠ 0).card ≤
          Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card ?_
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      by_contra hfi
      have hpow : eval x (f i) ^ (q - 1) = 1 := by
        obtain ⟨u, hu⟩ := Ne.isUnit hfi
        rw [← hu, ← Units.val_pow_eq_pow_val, ← Fintype.card_units]
        simp [pow_card_eq_one]
      have hP_eval : eval x P = 0 := by
        simp only [P, map_prod, map_sub, map_one, map_pow]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hpow, sub_self]
      apply hx.2
      rw [eval_redPoly, hP_eval]
    exact le_trans hcard hsub_set

end Mo213038Proof

theorem OMA.solution : type_of% @OMA.S_mo_213038.main :=
  Mo213038Proof.solution_main
