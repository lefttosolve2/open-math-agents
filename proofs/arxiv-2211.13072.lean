import OMAStatements.S_arxiv_2211_13072

open Polynomial Finset OMA.S_arxiv_2211_13072
open scoped BigOperators ComplexConjugate

private noncomputable def coefficientForm (p f : ℂ[X]) : ℂ :=
  ∑ i ∈ f.support, ∑ j ∈ f.support, conj (f.coeff i) * f.coeff j * moment p (i + j)

private def leadingAt (p : ℂ[X]) (k : ℕ) : ℂ :=
  if k ≤ p.natDegree then p.coeff (p.natDegree - k) else 0

private noncomputable def rootMoment (s : Multiset ℂ) (k : ℕ) : ℂ :=
  (s.map fun z => z ^ k).sum

private theorem leadingAt_eq (p : ℂ[X]) (hp : p.Monic) (k : ℕ) :
    leadingAt p k = (-1 : ℂ) ^ k * p.roots.esymm k := by
  classical
  have hs := IsAlgClosed.splits p
  have hcard := hs.natDegree_eq_card_roots
  by_cases hk : k ≤ p.natDegree
  · have hprod := hs.eq_prod_roots
    rw [hp.leadingCoeff, map_one, one_mul] at hprod
    have hv := Multiset.prod_X_sub_C_coeff p.roots (k := p.natDegree - k) (by omega)
    rw [← hprod] at hv
    simp only [leadingAt, if_pos hk]
    rw [show p.roots.card - (p.natDegree - k) = k by omega] at hv
    exact hv
  · have hempty : p.roots.powersetCard k = 0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hle, hsize⟩ := Multiset.mem_powersetCard.mp ht
      have := Multiset.card_le_card hle
      omega
    simp [leadingAt, hk, Multiset.esymm, hempty]

private theorem rootMoment_succ (s : Multiset ℂ) (k : ℕ) :
    rootMoment s (k + 1) =
      - ((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ (k + 1) * s.esymm (k + 1)) -
        ∑ j ∈ range k, ((-1 : ℂ) ^ (j + 1) * s.esymm (j + 1)) * rootMoment s (k - j) := by
  classical
  obtain ⟨l, hl⟩ := Quotient.exists_rep s
  change (l : Multiset ℂ) = s at hl
  subst s
  let ev := MvPolynomial.aeval (R := ℂ) l.get
  have hev (j : ℕ) : ev (MvPolynomial.esymm (Fin l.length) ℂ j) = (l : Multiset ℂ).esymm j := by
    simp [ev, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hpv (j : ℕ) : ev (MvPolynomial.psum (Fin l.length) ℂ j) = rootMoment l j := by
    calc
      ev (MvPolynomial.psum (Fin l.length) ℂ j) = ∑ i : Fin l.length, l.get i ^ j := by
        simp [ev, MvPolynomial.psum]
      _ = rootMoment l j := by
        change (Multiset.map ((fun z : ℂ => z ^ j) ∘ l.get) (univ : Finset (Fin l.length)).val).sum = _
        rw [Fin.univ_val_map, ← List.map_ofFn, List.ofFn_get]
        rfl
  have h := congrArg ev (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin l.length) ℂ (k + 1)
    (Nat.succ_pos k))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hev, hpv] at h
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ'] at h
  simp only [Set.mem_Ioo, lt_self_iff_false, and_false, if_false, add_zero,
    false_and] at h
  change rootMoment (l : Multiset ℂ) (k + 1) = _
  rw [h]
  congr 1
  · rw [pow_succ' (-1 : ℂ) (k + 1)]
    ring
  · apply sum_congr rfl
    intro j hj
    have hj' : j < k := mem_range.mp hj
    simp only [Nat.zero_lt_succ, true_and, Nat.add_lt_add_iff_right,
      hj', if_true, Nat.add_sub_add_right]

private theorem moment_roots (p : ℂ[X]) (hp : p.Monic) (k : ℕ) :
    moment p k = rootMoment p.roots k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [moment, rootMoment, (IsAlgClosed.splits p).natDegree_eq_card_roots]
    | succ k =>
      rw [moment, rootMoment_succ]
      have hc : p.coeff (p.natDegree - (k + 1)) * (if k + 1 ≤ p.natDegree then 1 else 0) =
          leadingAt p (k + 1) := by
        by_cases hh : k + 1 ≤ p.natDegree <;> simp [leadingAt, hh]
      rw [mul_assoc, hc]
      congr 1
      · rw [leadingAt_eq p hp]
      · apply sum_congr rfl
        intro j hj
        rw [ih (k - j) (by omega)]
        change leadingAt p (j + 1) * _ = _
        rw [leadingAt_eq p hp]

private theorem coefficientForm_roots (p f : ℂ[X]) (hp : p.Monic) :
    coefficientForm p f = (p.roots.map fun z => conj (f.eval (conj z)) * f.eval z).sum := by
  simp only [coefficientForm, moment_roots _ hp]
  induction p.roots using Multiset.induction_on with
  | empty => simp [rootMoment]
  | cons z s ih =>
    simp only [rootMoment, Multiset.map_cons, Multiset.sum_cons] at *
    rw [← ih]
    simp only [mul_add, sum_add_distrib]
    congr 1
    rw [eval_eq_sum, eval_eq_sum]
    simp only [Polynomial.sum, map_sum, map_mul, map_pow, RCLike.conj_conj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [pow_add]
    ring

private theorem real_roots_iff (p : ℂ[X]) (hp : p.Monic) :
    (∀ z : ℂ, p.IsRoot z → z.im = 0) ↔
      ∀ f : ℂ[X], f.degree < (2 * p.natDegree : ℕ) → NonnegativeReal (coefficientForm p f) := by
  classical
  have hm (z : ℂ) : z ∈ p.roots ↔ p.IsRoot z := mem_roots hp.ne_zero
  have hreal (z : ℂ) : conj z = z ↔ z.im = 0 := by
    constructor
    · intro h
      have h' := congrArg Complex.im h
      simp at h'
      linarith
    · intro h
      apply Complex.ext <;> simp [h]
  constructor
  · intro h f _
    rw [coefficientForm_roots _ _ hp, Finset.sum_multiset_map_count]
    unfold NonnegativeReal
    constructor
    · rw [Complex.im_sum]
      apply sum_eq_zero
      intro z hz
      have he := (hreal z).mpr (h z ((hm z).mp (Multiset.mem_toFinset.mp hz)))
      simp only [he, nsmul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.conj_re, Complex.conj_im, zero_mul]
      ring
    · rw [Complex.re_sum]
      apply sum_nonneg
      intro z hz
      have he := (hreal z).mpr (h z ((hm z).mp (Multiset.mem_toFinset.mp hz)))
      simp only [he, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  · intro h z hz
    by_contra hzi
    have hz' : z ∈ p.roots := (hm z).mpr hz
    have hzne : conj z ≠ z := mt (hreal z).mp hzi
    let s := p.roots.toFinset ∪ p.roots.toFinset.image conj
    let r (a : ℂ) : ℂ := if a = z then 1 else if a = conj z then -1 else 0
    let f := Lagrange.interpolate s id r
    have hf (a : ℂ) (ha : a ∈ s) : f.eval a = r a :=
      Lagrange.eval_interpolate_at_node r (fun _ _ _ _ e => e) ha
    have hs : #s ≤ 2 * p.natDegree := by
      have hu := card_union_le p.roots.toFinset (p.roots.toFinset.image conj)
      have hi := card_image_le (f := conj) (s := p.roots.toFinset)
      have hc := Multiset.toFinset_card_le (m := p.roots)
      have hd := (IsAlgClosed.splits p).natDegree_eq_card_roots
      dsimp [s]
      omega
    have hfd : f.degree < (2 * p.natDegree : ℕ) :=
      (Lagrange.degree_interpolate_lt r (fun _ _ _ _ e => e)).trans_le (by exact_mod_cast hs)
    have hn := (h f hfd).2
    rw [coefficientForm_roots _ _ hp, Finset.sum_multiset_map_count, Complex.re_sum] at hn
    have he (a : ℂ) (ha : a ∈ p.roots.toFinset) :
        (conj (f.eval (conj a)) * f.eval a).re =
          if a = z ∨ a = conj z then -1 else 0 := by
      rw [hf _ (mem_union_right _ (mem_image_of_mem conj ha)), hf _ (mem_union_left _ ha)]
      by_cases h1 : a = z
      · subst a
        simp [r, hzne]
      by_cases h2 : a = conj z
      · subst a
        simp [r, hzne]
      · simp [r, h1, h2]
    have hle : ∀ a ∈ p.roots.toFinset,
        ((p.roots.count a) • (conj (f.eval (conj a)) * f.eval a)).re ≤ 0 := by
      intro a ha
      rw [nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, he a ha]
      split
      · simp
      · simp
    have hneg : ((p.roots.count z) • (conj (f.eval (conj z)) * f.eval z)).re < 0 := by
      rw [nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, he z (Multiset.mem_toFinset.mpr hz'), if_pos (Or.inl rfl), mul_neg, mul_one, neg_lt_zero]
      exact_mod_cast Multiset.count_pos.mpr hz'
    exact (not_lt_of_ge hn) (sum_neg' hle ⟨z, Multiset.mem_toFinset.mpr hz', hneg⟩)

private theorem rotated_monic_degree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (rotated G).Monic ∧ (rotated G).natDegree = n := by
  classical
  let term (s : Equiv.Perm (Fin n)) : ℂ[X] :=
    ∏ i, if s i = i then X else if G.Adj (s i) i then C Complex.I else 0
  change (∑ s, term s).Monic ∧ (∑ s, term s).natDegree = n
  have hterm (s : Equiv.Perm (Fin n)) :
      (term s).natDegree ≤ (univ.filter fun i => s i = i).card := by
    unfold term
    rw [Finset.prod_ite]
    apply (natDegree_mul_le ..).trans
    have hz : (∏ i ∈ univ.filter (fun i => ¬ s i = i),
        if G.Adj (s i) i then C Complex.I else 0).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (natDegree_prod_le ..).trans
      exact le_of_eq (sum_eq_zero (fun i _ => by split <;> simp))
    simp [hz]
  have hlt (s : Equiv.Perm (Fin n)) (hs : s ≠ 1) :
      (univ.filter fun i => s i = i).card < n := by
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ i := by
      by_contra! hn
      exact hs (Equiv.ext hn)
    have hss : univ.filter (fun j => s j = j) ⊂ (univ : Finset (Fin n)) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _, ?_⟩
      intro e
      have hm : i ∈ (univ : Finset (Fin n)).filter (fun j => s j = j) := e.symm ▸ mem_univ i
      exact hi (mem_filter.mp hm).2
    simpa using card_lt_card hss
  have hd : (∑ s, term s).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    exact fun s _ => (hterm s).trans (by simpa using card_filter_le univ (fun i => s i = i))
  have hcoeff : (∑ s, term s).coeff n = 1 := by
    rw [finsetSum_coeff, sum_eq_single 1]
    · simp [term]
    · intro s _ hs
      exact coeff_eq_zero_of_natDegree_lt ((hterm s).trans_lt (hlt s hs))
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hd hcoeff,
    hd.antisymm (le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))⟩

private theorem eval_rotation {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℂ) :
    (permanental G).eval (Complex.I * z) = Complex.I ^ n * (rotated G).eval z := by
  classical
  simp only [permanental, rotated, eval_finsetSum, eval_prod, mul_sum]
  apply sum_congr rfl
  intro s hs
  let q (i : Fin n) := (if s i = i then (X : ℂ[X]) else
    if G.Adj (s i) i then C Complex.I else 0).eval z
  change _ = Complex.I ^ n * ∏ i, q i
  have hcard : (univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hp : Complex.I ^ n * (∏ i, q i) = ∏ i, q i * Complex.I := by
    rw [mul_comm]
    simpa only [hcard] using
      (Finset.prod_mul_pow_card (s := (univ : Finset (Fin n))) (f := q) (b := Complex.I))
  rw [hp]
  apply prod_congr rfl
  intro i hi
  by_cases h : s i = i
  · simp [q, h, mul_comm]
  by_cases he : G.Adj (s i) i
  · simp [q, h, he, Complex.I_mul_I]
  · simp [q, h, he]

private theorem hankelForm_eq (p f : ℂ[X]) {m : ℕ} (hf : f.degree < (m : ℕ)) :
    hankelForm p (fun i : Fin m => f.coeff i.val) = coefficientForm p f := by
  classical
  have hs : f.support ⊆ range m := by
    intro i hi
    apply mem_range.mpr
    exact WithBot.coe_lt_coe.mp ((le_degree_of_ne_zero (mem_support_iff.mp hi)).trans_lt hf)
  have hz {i : ℕ} (hi : i ∉ f.support) : f.coeff i = 0 := notMem_support_iff.mp hi
  unfold hankelForm coefficientForm
  simp only [Finset.sum_fin_eq_sum_range]
  have hmain :
      (∑ i ∈ range m, ∑ j ∈ range m, conj (f.coeff i) * f.coeff j * moment p (i + j)) =
        ∑ i ∈ f.support, ∑ j ∈ f.support, conj (f.coeff i) * f.coeff j * moment p (i + j) := by
    rw [← sum_subset hs (fun i _ hi => by simp [hz hi])]
    apply sum_congr rfl
    intro i _
    exact (sum_subset hs (fun j _ hj => by simp [hz hj])).symm
  rw [← hmain]
  apply sum_congr rfl
  intro i hi
  simp only [dif_pos (mem_range.mp hi)]
  apply sum_congr rfl
  intro j hj
  simp [mem_range.mp hj]

private theorem real_roots_iff_hankel (p : ℂ[X]) (hp : p.Monic) :
    (∀ z : ℂ, p.IsRoot z → z.im = 0) ↔
    ∀ v : Fin (2 * p.natDegree) → ℂ, NonnegativeReal (hankelForm p v) := by
  rw [real_roots_iff _ hp]
  constructor
  · intro h v
    let f : ℂ[X] := ∑ i, monomial i.val (v i)
    have hfd : f.degree < ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
      apply lt_of_le_of_lt (degree_sum_le _ _)
      refine Finset.sup_lt_iff ?_ |>.mpr ?_
      · exact WithBot.bot_lt_coe _
      · intro i _
        exact (degree_monomial_le i.val _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
    have hv : (fun i : Fin (2 * p.natDegree) => f.coeff i.val) = v := by
      funext i
      simp [f, finsetSum_coeff, coeff_monomial, Fin.val_inj]
    rw [← hv, hankelForm_eq _ _ hfd]
    exact h f hfd
  · intro h f hf
    rw [← hankelForm_eq _ _ hf]
    exact h _

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13072.main := by
  intro n G
  obtain ⟨hm, hd⟩ := rotated_monic_degree G
  let passes (k : ℕ) := ∀ v : Fin (2 * k) → ℂ, NonnegativeReal (hankelForm (rotated G) v)
  have ht : passes (rotated G).natDegree ↔ passes n := by rw [hd]
  refine Iff.trans ?_ ((real_roots_iff_hankel (rotated G) hm).trans ht)
  constructor
  · intro h z hz
    have hh := h (Complex.I * z) (by
      show (permanental G).eval (Complex.I * z) = 0
      rw [eval_rotation, show (rotated G).eval z = 0 from hz, mul_zero])
    simpa [Complex.mul_re] using hh
  · intro h z hz
    let w := -Complex.I * z
    have he : Complex.I * w = z := by
      dsimp [w]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hw : (rotated G).IsRoot w := by
      have hz' := eval_rotation G w
      rw [he, show (permanental G).eval z = 0 from hz] at hz'
      exact (mul_eq_zero.mp hz'.symm).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
    have hr := h w hw
    simpa [w, Complex.mul_im] using hr
