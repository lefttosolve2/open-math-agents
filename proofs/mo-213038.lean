import OMAStatements.S_mo_213038
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Lower bounds for common zeros of homogeneous forms over finite fields (Warning's second theorem)

We prove `Fintype.card K ^ (n - m * d) ≤ Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0}` for
homogeneous polynomials `f : Fin m → MvPolynomial (Fin n) K` of positive degree `d` over a finite
field `K`.

The proof reduces the indicator polynomial `∏ i, (1 - f i ^ (q - 1))` modulo `X_j ^ q - X_j`
(reducing each exponent `e > 0` to `1 + (e - 1) % (q - 1) ≤ q - 1`), which preserves evaluations
over `K` and does not increase total degree, and then applies an inductive support-size lower bound
(Warning / Alon-Füredi) on `n` via `MvPolynomial.finSuccEquiv`.
-/

namespace OMA.P_mo_213038

open MvPolynomial

private def warningBound (q n D : ℕ) : ℕ :=
  if D / (q - 1) < n then
    (q - D % (q - 1)) * q ^ (n - 1 - D / (q - 1))
  else
    1

private lemma warningBound_step {q n D k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q - 1) (hkD : k ≤ D) :
    warningBound q (n + 1) D ≤ (q - k) * warningBound q n (D - k) := by
  have hq1 : 0 < q - 1 := by omega
  set D' := D - k
  have hD : D = D' + k := by omega
  set a' := D' / (q - 1)
  set b' := D' % (q - 1)
  have hb' : b' < q - 1 := Nat.mod_lt D' hq1
  have hD'_eq : D' = a' * (q - 1) + b' := (Nat.div_add_mod' D' (q - 1)).symm
  unfold warningBound
  change (if D / (q - 1) < n + 1 then (q - D % (q - 1)) * q ^ (n + 1 - 1 - D / (q - 1)) else 1) ≤
    (q - k) * (if a' < n then (q - b') * q ^ (n - 1 - a') else 1)
  by_cases ha' : a' < n
  · rw [if_pos ha']
    by_cases hbk : b' + k < q - 1
    · have hdiv : D / (q - 1) = a' := by
        have h1 : D = (b' + k) + (q - 1) * a' := by rw [hD, hD'_eq]; ring
        rw [h1, Nat.add_mul_div_left _ _ hq1, Nat.div_eq_of_lt hbk, zero_add]
      have hmod : D % (q - 1) = b' + k := by
        have h1 : D = (b' + k) + (q - 1) * a' := by rw [hD, hD'_eq]; ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbk]
      have ha'1 : D / (q - 1) < n + 1 := by omega
      rw [if_pos ha'1, hdiv, hmod]
      have hexp : n + 1 - 1 - a' = (n - 1 - a') + 1 := by omega
      rw [hexp, pow_succ]
      have hmul : (q - (b' + k)) * q ≤ (q - k) * (q - b') := by
        zify [show b' + k ≤ q by omega, show k ≤ q by omega, show b' ≤ q by omega]
        nlinarith
      calc
        (q - (b' + k)) * (q ^ (n - 1 - a') * q) = ((q - (b' + k)) * q) * q ^ (n - 1 - a') := by
          ring
        _ ≤ ((q - k) * (q - b')) * q ^ (n - 1 - a') := Nat.mul_le_mul_right _ hmul
        _ = (q - k) * ((q - b') * q ^ (n - 1 - a')) := by ring
    · have hbk_lt : b' + k - (q - 1) < q - 1 := by omega
      have hdiv : D / (q - 1) = a' + 1 := by
        have h1 : D = (b' + k - (q - 1)) + (q - 1) * (a' + 1) := by
          rw [hD, hD'_eq]
          have : q - 1 ≤ b' + k := by omega
          zify [this]
          ring
        rw [h1, Nat.add_mul_div_left _ _ hq1, Nat.div_eq_of_lt hbk_lt, zero_add]
      have hmod : D % (q - 1) = b' + k - (q - 1) := by
        have h1 : D = (b' + k - (q - 1)) + (q - 1) * (a' + 1) := by
          rw [hD, hD'_eq]
          have : q - 1 ≤ b' + k := by omega
          zify [this]
          ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbk_lt]
      have ha'1 : D / (q - 1) < n + 1 := by omega
      rw [if_pos ha'1, hdiv, hmod]
      have hexp : n + 1 - 1 - (a' + 1) = n - 1 - a' := by omega
      rw [hexp]
      have hmul : q - (b' + k - (q - 1)) ≤ (q - k) * (q - b') := by
        have h1 : q - 1 ≤ b' + k := by omega
        have h2 : b' + k - (q - 1) ≤ q := by omega
        have hk' : (k : ℤ) ≤ q - 1 := by omega
        have hb'' : (b' : ℤ) ≤ q - 1 := by omega
        zify [h1, h2, show k ≤ q by omega, show b' ≤ q by omega, show 1 ≤ q by omega]
        nlinarith
      calc
        (q - (b' + k - (q - 1))) * q ^ (n - 1 - a')
            ≤ ((q - k) * (q - b')) * q ^ (n - 1 - a') := Nat.mul_le_mul_right _ hmul
        _ = (q - k) * ((q - b') * q ^ (n - 1 - a')) := by ring
  · rw [if_neg ha', mul_one]
    split_ifs with hlt
    · have hdiv_ge : a' ≤ D / (q - 1) := Nat.div_le_div_right (by omega)
      have ha'_eq : a' = n := by omega
      have hdiv_eq : D / (q - 1) = n := by omega
      have hbk : b' + k < q - 1 := by
        by_contra hge
        push Not at hge
        have h1 : (a' + 1) * (q - 1) ≤ D := by
          rw [hD, hD'_eq]; nlinarith
        have h2 : a' + 1 ≤ D / (q - 1) := (Nat.le_div_iff_mul_le hq1).mpr h1
        omega
      have hmod : D % (q - 1) = b' + k := by
        have h1 : D = (b' + k) + (q - 1) * a' := by rw [hD, hD'_eq]; ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbk]
      rw [hdiv_eq, hmod]
      have hexp : n + 1 - 1 - n = 0 := by omega
      rw [hexp, pow_zero, mul_one]
      omega
    · omega

private def redExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else 1 + (e - 1) % (q - 1)

private lemma redExp_zero (q : ℕ) : redExp q 0 = 0 := by
  simp [redExp]

private lemma redExp_le {q e : ℕ} (hq : 2 ≤ q) : redExp q e ≤ q - 1 := by
  unfold redExp
  split_ifs with he
  · omega
  · have := Nat.mod_lt (e - 1) (show 0 < q - 1 by omega)
    omega

private lemma redExp_le_self (q e : ℕ) : redExp q e ≤ e := by
  unfold redExp
  split_ifs with he
  · omega
  · have := Nat.mod_le (e - 1) (q - 1)
    omega

private lemma pow_redExp {K : Type*} [Field K] [Fintype K] (a : K) (e : ℕ) :
    a ^ redExp (Fintype.card K) e = a ^ e := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  unfold redExp
  split_ifs with he
  · subst he; rfl
  · by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow he]
    · set r := (e - 1) % (Fintype.card K - 1)
      set t := (e - 1) / (Fintype.card K - 1)
      have he_eq : e = (1 + r) + (Fintype.card K - 1) * t := by
        have hdm : (Fintype.card K - 1) * t + r = e - 1 :=
          Nat.div_add_mod (e - 1) (Fintype.card K - 1)
        omega
      conv_rhs => rw [he_eq, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow,
        mul_one]

private noncomputable def redMonom {n : ℕ} (q : ℕ) (s : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  s.mapRange (redExp q) (redExp_zero q)

private noncomputable def reducePoly {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ s ∈ p.support, monomial (redMonom q s) (coeff s p)

private lemma eval_reducePoly {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (x : Fin n → K) :
    eval x (reducePoly (Fintype.card K) p) = eval x p := by
  unfold reducePoly
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  unfold redMonom
  rw [Finsupp.prod_mapRange_index (by simp)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact pow_redExp (x j) (s j)

private lemma support_reducePoly_subset {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (p : MvPolynomial (Fin n) K) :
    (reducePoly q p).support ⊆ p.support.image (redMonom q) := by
  intro t ht
  unfold reducePoly at ht
  rw [mem_support_iff, coeff_sum] at ht
  obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [coeff_monomial] at hst
  split_ifs at hst with heq
  · exact Finset.mem_image.mpr ⟨s, hs, heq⟩
  · exact (hst rfl).elim

private lemma degreeOf_reducePoly_le {K : Type*} [Field K] {n : ℕ} {q : ℕ} (hq : 2 ≤ q)
    (p : MvPolynomial (Fin n) K) (j : Fin n) :
    (reducePoly q p).degreeOf j ≤ q - 1 := by
  rw [degreeOf_le_iff]
  intro t ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (support_reducePoly_subset q p ht)
  exact redExp_le hq

private lemma totalDegree_reducePoly_le {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (p : MvPolynomial (Fin n) K) :
    (reducePoly q p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (support_reducePoly_subset q p ht)
  calc
    (redMonom q s).sum (fun _ e => e)
        ≤ s.sum (fun _ e => e) := by
          unfold redMonom
          rw [Finsupp.sum_mapRange_index (by simp)]
          exact Finset.sum_le_sum fun j _ => redExp_le_self q (s j)
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs

private lemma support_card_ge_warningBound {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (Q : MvPolynomial (Fin n) K) (D : ℕ),
      Q ≠ 0 →
      (∀ j, Q.degreeOf j ≤ Fintype.card K - 1) →
      Q.totalDegree ≤ D →
      warningBound (Fintype.card K) n D ≤
        (Finset.univ.filter (fun x : Fin n → K => eval x Q ≠ 0)).card
  | 0, Q, D, hQ, _, _ => by
      have h0 : warningBound (Fintype.card K) 0 D = 1 := by
        simp [warningBound]
      rw [h0]
      have hne : eval (Fin.elim0 : Fin 0 → K) Q ≠ 0 := by
        intro hzero
        apply hQ
        ext s
        have hs : s = 0 := by ext i; exact Fin.elim0 i
        subst hs
        have h1 : eval (0 : Fin 0 → K) Q = 0 := by
          rwa [Subsingleton.elim (0 : Fin 0 → K) Fin.elim0]
        rw [eval_zero] at h1
        rw [coeff_zero]
        exact h1
      exact Finset.one_le_card.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  | n + 1, Q, D, hQ, hdeg, htot => by
      have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
      let p : Polynomial (MvPolynomial (Fin n) K) := finSuccEquiv K n Q
      have hp : p ≠ 0 := by
        intro h0
        exact hQ ((finSuccEquiv K n).map_eq_zero_iff.mp h0)
      let k : ℕ := p.natDegree
      let Qk : MvPolynomial (Fin n) K := p.leadingCoeff
      have hQk : Qk ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hmem : ∀ s ∈ Qk.support, Finsupp.cons k s ∈ Q.support := by
        intro s hs
        rw [mem_support_iff] at hs ⊢
        have hcoeff : coeff s (p.coeff k) = coeff (Finsupp.cons k s) Q := by
          simpa [p] using finSuccEquiv_coeff_coeff s Q k
        rw [← hcoeff]
        exact hs
      obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hQk)
      have hk_le_q : k ≤ Fintype.card K - 1 := by
        have h0 := hmem s0 hs0
        have := degreeOf_le_iff.mp (hdeg 0) (Finsupp.cons k s0) h0
        simpa using this
      have hk_le_D : k ≤ D := by
        have h0 := hmem s0 hs0
        have hsum : (Finsupp.cons k s0).sum (fun _ e => e) ≤ D :=
          (Finset.le_sup (f := fun s => s.sum fun _ e => e) h0).trans htot
        have hcons : (Finsupp.cons k s0).sum (fun _ e => e) = k + s0.sum (fun _ e => e) := by
          simp [Finsupp.sum_cons]
        omega
      have hQk_deg : ∀ j : Fin n, Qk.degreeOf j ≤ Fintype.card K - 1 := by
        intro j
        rw [degreeOf_le_iff]
        intro s hs
        have h0 := hmem s hs
        have := degreeOf_le_iff.mp (hdeg j.succ) (Finsupp.cons k s) h0
        simpa using this
      have hQk_tot : Qk.totalDegree ≤ D - k := by
        refine Finset.sup_le fun s hs => ?_
        have h0 := hmem s hs
        have hsum : (Finsupp.cons k s).sum (fun _ e => e) ≤ D :=
          (Finset.le_sup (f := fun s => s.sum fun _ e => e) h0).trans htot
        have hcons : (Finsupp.cons k s).sum (fun _ e => e) = k + s.sum (fun _ e => e) := by
          simp [Finsupp.sum_cons]
        omega
      have ih := support_card_ge_warningBound n Qk (D - k) hQk hQk_deg hQk_tot
      have hstep := warningBound_step (n := n) (D := D) (k := k) hq hk_le_q hk_le_D
      let e : K × (Fin n → K) ≃ (Fin (n + 1) → K) :=
        { toFun := fun ty => Fin.cons ty.1 ty.2
          invFun := fun x => (x 0, fun j => x j.succ)
          left_inv := fun ⟨t, y⟩ => by ext <;> simp
          right_inv := fun x => by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp }
      have hcard_eq :
          (Finset.univ.filter (fun x : Fin (n + 1) → K => eval x Q ≠ 0)).card =
            ∑ y : Fin n → K, (Finset.univ.filter (fun t : K => eval (Fin.cons t y) Q ≠ 0)).card := by
        have h1 :
            (Finset.univ.filter (fun x : Fin (n + 1) → K => eval x Q ≠ 0)).card =
              (Finset.univ.filter (fun ty : K × (Fin n → K) => eval (e ty) Q ≠ 0)).card := by
          refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simpa using hx
          · intro x1 _ x2 _ h
            exact e.symm.injective h
          · intro ty hty
            refine ⟨e ty, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hty ⊢
            exact hty
        rw [h1]
        have h2 :
            (Finset.univ.filter (fun ty : K × (Fin n → K) => eval (e ty) Q ≠ 0)).card =
              ∑ y : Fin n → K, ∑ t : K, if eval (Fin.cons t y) Q ≠ 0 then 1 else 0 := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          rfl
        rw [h2]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_filter]
      have hfiber :
          ∀ y ∈ Finset.univ.filter (fun y : Fin n → K => eval y Qk ≠ 0),
            Fintype.card K - k ≤
              (Finset.univ.filter (fun t : K => eval (Fin.cons t y) Q ≠ 0)).card := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let py : Polynomial K := p.map (eval y)
        have hpy_eval : ∀ t : K, py.eval t = eval (Fin.cons t y) Q := by
          intro t
          simpa [py, p] using (eval_eq_eval_mv_eval' y t Q).symm
        have hpy_ne : py ≠ 0 := by
          intro h0
          have hc : py.coeff k = 0 := by rw [h0]; simp
          rw [Polynomial.coeff_map] at hc
          exact hy hc
        have hpy_deg : py.natDegree ≤ k := Polynomial.natDegree_map_le
        have hroots :
            (Finset.univ.filter (fun t : K => py.eval t = 0)).card ≤ k := by
          calc
            (Finset.univ.filter (fun t : K => py.eval t = 0)).card
                ≤ py.roots.card := by
                  have hsub : (Finset.univ.filter (fun t : K => py.eval t = 0)).val ⊆ py.roots := by
                    intro t ht
                    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at ht
                    exact (Polynomial.mem_roots hpy_ne).mpr ht
                  exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
            _ ≤ py.natDegree := Polynomial.card_roots' py
            _ ≤ k := hpy_deg
        have hcompl :
            (Finset.univ.filter (fun t : K => py.eval t = 0)).card +
              (Finset.univ.filter (fun t : K => py.eval t ≠ 0)).card = Fintype.card K := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 :
              ∑ t : K, ((if py.eval t = 0 then 1 else 0) + (if py.eval t ≠ 0 then 1 else 0)) =
                ∑ _t : K, 1 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : py.eval t = 0 <;> simp [ht]
          rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        have hrew :
            Finset.univ.filter (fun t : K => eval (Fin.cons t y) Q ≠ 0) =
              Finset.univ.filter (fun t : K => py.eval t ≠ 0) := by
          ext t
          simp [hpy_eval t]
        rw [hrew]
        omega
      calc
        warningBound (Fintype.card K) (n + 1) D
            ≤ (Fintype.card K - k) * warningBound (Fintype.card K) n (D - k) := hstep
        _ ≤ (Fintype.card K - k) *
              (Finset.univ.filter (fun y : Fin n → K => eval y Qk ≠ 0)).card :=
            Nat.mul_le_mul_left _ ih
        _ = ∑ _y ∈ Finset.univ.filter (fun y : Fin n → K => eval y Qk ≠ 0),
              (Fintype.card K - k) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → K => eval y Qk ≠ 0),
              (Finset.univ.filter (fun t : K => eval (Fin.cons t y) Q ≠ 0)).card :=
            Finset.sum_le_sum hfiber
        _ ≤ ∑ y : Fin n → K,
              (Finset.univ.filter (fun t : K => eval (Fin.cons t y) Q ≠ 0)).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = (Finset.univ.filter (fun x : Fin (n + 1) → K => eval x Q ≠ 0)).card :=
            hcard_eq.symm

end OMA.P_mo_213038

open MvPolynomial OMA.P_mo_213038

theorem OMA.solution : type_of% @OMA.S_mo_213038.main := by
  intro K _ _ n m d hd f hf
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcard_sol :
      Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} =
        (Finset.univ.filter (fun x : Fin n → K => ∀ i, eval x (f i) = 0)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_sol]
  have hzero : ∀ i : Fin m, eval (0 : Fin n → K) (f i) = 0 := by
    intro i
    rw [eval_zero]
    exact (hf i).coeff_eq_zero (by simp; omega)
  by_cases hle : n ≤ m * d
  · have hsub : n - m * d = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub, pow_zero]
    exact Finset.one_le_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  · push Not at hle
    set q := Fintype.card K
    let P : MvPolynomial (Fin n) K := ∏ i : Fin m, (1 - (f i) ^ (q - 1))
    let P' : MvPolynomial (Fin n) K := reducePoly q P
    have hevalP : ∀ x : Fin n → K, eval x P ≠ 0 ↔ ∀ i : Fin m, eval x (f i) = 0 := by
      intro x
      simp only [P, map_prod, map_sub, map_one, map_pow, Finset.prod_ne_zero_iff, Finset.mem_univ,
        true_imp_iff]
      refine forall_congr' fun i => ?_
      by_cases hfx : eval x (f i) = 0
      · simp [hfx, zero_pow (show q - 1 ≠ 0 by omega)]
      · have hpow : eval x (f i) ^ (q - 1) = 1 :=
          FiniteField.pow_card_sub_one_eq_one (eval x (f i)) hfx
        simp [hfx, hpow]
    have hevalP' : ∀ x : Fin n → K, eval x P' ≠ 0 ↔ ∀ i : Fin m, eval x (f i) = 0 := by
      intro x
      rw [eval_reducePoly, hevalP]
    have hP'_ne : P' ≠ 0 := by
      intro h0
      have h1 : eval (0 : Fin n → K) P' ≠ 0 := (hevalP' 0).mpr hzero
      rw [h0, map_zero] at h1
      exact h1 rfl
    have hP_tot : P.totalDegree ≤ m * d * (q - 1) := by
      calc
        P.totalDegree
            ≤ ∑ i : Fin m, (1 - (f i) ^ (q - 1)).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin m, d * (q - 1) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              (1 - (f i) ^ (q - 1)).totalDegree
                  ≤ max (1 : MvPolynomial (Fin n) K).totalDegree ((f i) ^ (q - 1)).totalDegree :=
                    totalDegree_sub _ _
              _ ≤ max 0 ((q - 1) * (f i).totalDegree) := by
                    rw [totalDegree_one]
                    exact max_le_max_left 0 (totalDegree_pow _ _)
              _ = (q - 1) * (f i).totalDegree := by simp
              _ ≤ (q - 1) * d := Nat.mul_le_mul_left _ (hf i).totalDegree_le
              _ = d * (q - 1) := mul_comm _ _
        _ = m * d * (q - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    have hP'_tot : P'.totalDegree ≤ m * d * (q - 1) :=
      (totalDegree_reducePoly_le q P).trans hP_tot
    have hP'_deg : ∀ j : Fin n, P'.degreeOf j ≤ q - 1 :=
      degreeOf_reducePoly_le hq P
    have hbound :=
      support_card_ge_warningBound n P' (m * d * (q - 1)) hP'_ne hP'_deg hP'_tot
    have hwb : warningBound q n (m * d * (q - 1)) = q ^ (n - m * d) := by
      unfold warningBound
      have hq1 : 0 < q - 1 := by omega
      rw [Nat.mul_div_cancel _ hq1, Nat.mul_mod_left, if_pos hle, Nat.sub_zero]
      have hexp : n - m * d = (n - 1 - m * d) + 1 := by omega
      rw [hexp, pow_succ, mul_comm]
    have hfilter :
        Finset.univ.filter (fun x : Fin n → K => eval x P' ≠ 0) =
          Finset.univ.filter (fun x : Fin n → K => ∀ i, eval x (f i) = 0) := by
      ext x
      simp [hevalP' x]
    rw [hwb, hfilter] at hbound
    exact hbound
