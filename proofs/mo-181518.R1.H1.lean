-- Credit: @longvvy
import OMAReductions.R_mo_181518_R1

section

open MvPolynomial

namespace MO181518

/-- `Λ^d_n`: symmetric polynomials in `n` variables with every partial degree at most `d`. -/
def Lam (d n : ℕ) : Set (MvPolynomial (Fin n) ℂ) :=
  {p | p.IsSymmetric ∧ ∀ i, p.degreeOf i ≤ d}

/-- The variable map: the `mN` variables are grouped in consecutive blocks of `m`. -/
def blk (N m : ℕ) (k : Fin (N * m)) : Fin N := (finProdFinEquiv.symm k).1

/-- Helper: `Finsupp.weight 1 s = s.sum (fun _ k => k)`. -/
lemma weight_one_eq_sum {α : Type*} (s : α →₀ ℕ) :
    (Finsupp.weight 1) s = s.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply]

/-- The `k`-th elementary symmetric polynomial `esymm (Fin n) ℂ k` has partial degree `≤ 1`. -/
lemma degreeOf_esymm_le_one (n k : ℕ) (i : Fin n) :
    (esymm (Fin n) ℂ k).degreeOf i ≤ 1 := by
  rw [degreeOf_le_iff]
  intro d hd
  rw [mem_support_iff, esymm_eq_sum_monomial, coeff_sum] at hd
  obtain ⟨s, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [coeff_monomial] at hne
  split_ifs at hne with h
  · subst h
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro hni; exact (hni hi).elim
    · rw [Finset.sum_eq_zero]
      · omega
      · intro b hb; simp [show b ≠ i from fun h => hi (h ▸ hb)]
  · exact (hne rfl).elim

lemma degreeOf_esymmAlgHom_le (n : ℕ) (q : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    (esymmAlgHom (Fin n) ℂ n q).val.degreeOf i ≤ q.totalDegree := by
  have hsum : (esymmAlgHom (Fin n) ℂ n q).val =
      ∑ t ∈ q.support, (esymmAlgHom (Fin n) ℂ n (monomial t (q.coeff t))).val := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  rw [hsum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro t ht
  rw [esymmAlgHom_apply, aeval_monomial, algebraMap_eq]
  have h1 : (C (q.coeff t) * t.prod fun (j : Fin n) k => esymm (Fin n) ℂ (j.val + 1) ^ k).degreeOf i ≤
      (C (q.coeff t)).degreeOf i +
        (t.prod fun (j : Fin n) k => esymm (Fin n) ℂ (j.val + 1) ^ k).degreeOf i :=
    MvPolynomial.degreeOf_mul_le i _ _
  refine h1.trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  have h2 : (t.prod fun (j : Fin n) k => esymm (Fin n) ℂ (j.val + 1) ^ k).degreeOf i ≤
      ∑ j ∈ t.support, (esymm (Fin n) ℂ (j.val + 1) ^ t j).degreeOf i := by
    rw [Finsupp.prod]
    exact MvPolynomial.degreeOf_prod_le _ _ _
  refine h2.trans ?_
  have h3 : ∑ j ∈ t.support, (esymm (Fin n) ℂ (j.val + 1) ^ t j).degreeOf i ≤
      ∑ j ∈ t.support, t j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc (esymm (Fin n) ℂ (j.val + 1) ^ t j).degreeOf i
        ≤ t j * (esymm (Fin n) ℂ (j.val + 1)).degreeOf i := MvPolynomial.degreeOf_pow_le i _ _
      _ ≤ t j * 1 := Nat.mul_le_mul_left _ (degreeOf_esymm_le_one n _ i)
      _ = t j := mul_one _
  exact h3.trans (MvPolynomial.le_totalDegree ht)

/-- For `n ≥ 1`, `totalDegree q ≤ d` iff every partial degree of `esymmAlgHom q` is `≤ d`. -/
lemma totalDegree_le_iff_degreeOf_esymmAlgHom_le {n : ℕ} (hn : 0 < n) (d : ℕ)
    (q : MvPolynomial (Fin n) ℂ) :
    q.totalDegree ≤ d ↔ ∀ i : Fin n, (esymmAlgHom (Fin n) ℂ n q).val.degreeOf i ≤ d := by
  constructor
  · intro hq i
    exact (degreeOf_esymmAlgHom_le n q i).trans hq
  · intro hp
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro t hmem
    set p : MvPolynomial (Fin n) ℂ := (esymmAlgHom (Fin n) ℂ n q).val
    have hp_sum : p = ∑ s ∈ q.support, esymmAlgHomMonomial (Fin n) s (q.coeff s) := by
      simp only [p, esymmAlgHomMonomial]
      conv_lhs => rw [q.as_sum]
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    have hsup_eq : ∀ s ∈ q.support,
        AddMonoidAlgebra.supDegree toLex (esymmAlgHomMonomial (Fin n) s (q.coeff s)) =
          toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate n n s)) := by
      intro s hs
      have hsc : q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
      rw [← ofLex_inj]
      ext j
      have h := MvPolynomial.supDegree_esymmAlgHomMonomial hsc s le_rfl
      simpa using congr_fun h j
    have hinj : Set.InjOn (fun s => AddMonoidAlgebra.supDegree toLex
        (esymmAlgHomMonomial (Fin n) s (q.coeff s))) (q.support : Set (Fin n →₀ ℕ)) := by
      intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      rw [hsup_eq s1 hs1, hsup_eq s2 hs2, toLex_inj] at heq
      have heq' : Fin.accumulate n n s1 = Fin.accumulate n n s2 :=
        Finsupp.equivFunOnFinite.symm.injective heq
      exact DFunLike.ext' (Fin.accumulate_injective le_rfl heq')
    have hne_term : ∀ s ∈ q.support, esymmAlgHomMonomial (Fin n) s (q.coeff s) ≠ 0 := by
      intro s hs
      have hsc : q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.1 hs
      rw [Ne, ← AddMonoidAlgebra.leadingCoeff_eq_zero toLex.injective,
        MvPolynomial.leadingCoeff_esymmAlgHomMonomial s le_rfl]
      exact hsc
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image q.support
      (fun s => AddMonoidAlgebra.supDegree toLex (esymmAlgHomMonomial (Fin n) s (q.coeff s)))
      ⟨t, hmem⟩
    have hp_sup : AddMonoidAlgebra.supDegree toLex p =
        AddMonoidAlgebra.supDegree toLex (esymmAlgHomMonomial (Fin n) s₀ (q.coeff s₀)) := by
      rw [hp_sum]
      exact (AddMonoidAlgebra.supDegree_leadingCoeff_sum_eq (D := toLex) hs₀ fun s hs hne' =>
        lt_of_le_of_ne (hmax s hs) fun h => hne' (hinj hs hs₀ h)).1
    have hp_ne : p ≠ 0 := by
      rw [hp_sum]
      exact AddMonoidAlgebra.sum_ne_zero_of_injOn_supDegree ⟨t, hmem⟩ hne_term hinj
    have hsupp_p : ofLex (AddMonoidAlgebra.supDegree toLex p) ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hzero
      apply hp_ne
      rw [← AddMonoidAlgebra.leadingCoeff_eq_zero toLex.injective]
      change p.coeff (Function.invFun (⇑toLex) (AddMonoidAlgebra.supDegree toLex p)) = 0
      have hinv : Function.invFun (⇑toLex) (AddMonoidAlgebra.supDegree toLex p) =
          ofLex (AddMonoidAlgebra.supDegree toLex p) := by
        simpa using Function.leftInverse_invFun (f := (⇑toLex : (Fin n →₀ ℕ) → Lex (Fin n →₀ ℕ)))
          toLex.injective (ofLex (AddMonoidAlgebra.supDegree toLex p))
      rwa [hinv]
    have hle_lex : toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate n n t)) ≤
        toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate n n s₀)) := by
      rw [← hsup_eq t hmem, ← hsup_eq s₀ hs₀]
      exact hmax t hmem
    have h0_le : Fin.accumulate n n t ⟨0, hn⟩ ≤ Fin.accumulate n n s₀ ⟨0, hn⟩ := by
      rcases eq_or_lt_of_le hle_lex with heq | hlt
      · rw [toLex_inj] at heq
        have := Finsupp.equivFunOnFinite.symm.injective heq
        exact le_of_eq (congr_fun this ⟨0, hn⟩)
      · obtain ⟨k, hlt_k, hk⟩ := hlt
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
          subst hk_eq
          exact le_of_lt hk
        · have h0lt : (⟨0, hn⟩ : Fin n) < k := hkpos
          exact le_of_eq (hlt_k ⟨0, hn⟩ h0lt)
    have hacc_t : Fin.accumulate n n t ⟨0, hn⟩ = t.sum (fun _ k => k) := by
      simp [Fin.accumulate_apply, Finsupp.sum_fintype]
    have hdeg0 : (ofLex (AddMonoidAlgebra.supDegree toLex p)) ⟨0, hn⟩ ≤ p.degreeOf ⟨0, hn⟩ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m ⟨0, hn⟩) hsupp_p
    have hsup0 : (ofLex (AddMonoidAlgebra.supDegree toLex p)) ⟨0, hn⟩ = Fin.accumulate n n s₀ ⟨0, hn⟩ := by
      rw [hp_sup, hsup_eq s₀ hs₀, ofLex_toLex]
      rfl
    have hp0 : p.degreeOf ⟨0, hn⟩ ≤ d := hp ⟨0, hn⟩
    omega

/-- Dehomogenization sending `X 0 ↦ 1` and `X (i + 1) ↦ X i`. -/
noncomputable def dehomogAlgHom (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (Fin.cases (1 : MvPolynomial (Fin n) ℂ) X)

/-- `Phi n` maps `X 0 ↦ 1` and `X (k + 1) ↦ esymm (Fin n) ℂ (k + 1)`. -/
noncomputable def Phi (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (fun k : Fin (n + 1) => esymm (Fin n) ℂ k)

lemma Phi_eq_comp (n : ℕ) :
    Phi n = ((symmetricSubalgebra (Fin n) ℂ).val.comp (esymmAlgHom (Fin n) ℂ n)).comp (dehomogAlgHom n) := by
  apply MvPolynomial.algHom_ext
  intro k
  refine Fin.cases ?_ ?_ k
  · simp [Phi, dehomogAlgHom, esymm_zero]
  · intro i
    simp [Phi, dehomogAlgHom, esymmAlgHom_apply]

/-- Restrict a multi-index on `Fin (n + 1)` to `Fin n` by dropping coordinate `0`. -/
noncomputable def dropZero (n : ℕ) (s : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => s i.succ)

/-- Extend a multi-index on `Fin n` of weight `≤ d` to `Fin (n + 1)` of weight `d`. -/
noncomputable def padZero (n d : ℕ) (t : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cases (d - t.sum fun _ k => k) (fun i => t i))

@[simp] lemma dropZero_apply (n : ℕ) (s : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    dropZero n s i = s i.succ := rfl

@[simp] lemma padZero_zero (n d : ℕ) (t : Fin n →₀ ℕ) :
    padZero n d t 0 = d - t.sum (fun _ k => k) := rfl

@[simp] lemma padZero_succ (n d : ℕ) (t : Fin n →₀ ℕ) (i : Fin n) :
    padZero n d t i.succ = t i := rfl

lemma dehomogAlgHom_monomial (n : ℕ) (s : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    dehomogAlgHom n (monomial s c) = monomial (dropZero n s) c := by
  rw [dehomogAlgHom, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ]
  simp only [Fin.cases_zero, one_pow, one_mul, Fin.cases_succ]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma sum_dropZero_le (n : ℕ) (s : Fin (n + 1) →₀ ℕ) :
    (dropZero n s).sum (fun _ k => k) + s 0 = s.sum (fun _ k => k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_succ]
  simp only [dropZero_apply]
  omega

lemma dropZero_padZero (n d : ℕ) (t : Fin n →₀ ℕ) :
    dropZero n (padZero n d t) = t := by
  ext i
  simp

lemma sum_padZero (n d : ℕ) (t : Fin n →₀ ℕ) (ht : t.sum (fun _ k => k) ≤ d) :
    (padZero n d t).sum (fun _ k => k) = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
  simp only [padZero_zero, padZero_succ]
  have hts : ∑ x : Fin n, t x = t.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  omega

lemma padZero_dropZero (n d : ℕ) (s : Fin (n + 1) →₀ ℕ) (hs : s.sum (fun _ k => k) = d) :
    padZero n d (dropZero n s) = s := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp only [padZero_zero]
    have := sum_dropZero_le n s
    omega
  · intro i
    simp

lemma bijOn_dehomog (n d : ℕ) :
    Set.BijOn (dehomogAlgHom n)
      (homogeneousSubmodule (Fin (n + 1)) ℂ d : Set (MvPolynomial (Fin (n + 1)) ℂ))
      {q : MvPolynomial (Fin n) ℂ | q.totalDegree ≤ d} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    change F.IsHomogeneous d at hF
    change (dehomogAlgHom n F).totalDegree ≤ d
    rw [F.as_sum, map_sum, MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro t ht
    rw [mem_support_iff, coeff_sum] at ht
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [dehomogAlgHom_monomial, coeff_monomial] at hne
    split_ifs at hne with hst
    · subst hst
      have hsdeg : s.sum (fun _ k => k) = d := by
        rw [← weight_one_eq_sum]; exact hF (mem_support_iff.1 hs)
      have := sum_dropZero_le n s
      omega
    · exact (hne rfl).elim
  · intro F1 hF1 F2 hF2 heq
    change F1.IsHomogeneous d at hF1
    change F2.IsHomogeneous d at hF2
    ext s
    by_cases hs : s.sum (fun _ k => k) = d
    · have hcoeff : ∀ F : MvPolynomial (Fin (n + 1)) ℂ, F.IsHomogeneous d →
          (dehomogAlgHom n F).coeff (dropZero n s) = F.coeff s := by
        intro F hF
        conv_lhs => rw [F.as_sum, map_sum]
        rw [coeff_sum]
        by_cases hmem : s ∈ F.support
        · rw [Finset.sum_eq_single s]
          · rw [dehomogAlgHom_monomial, coeff_monomial, if_pos rfl]
          · intro s' hs' hne'
            rw [dehomogAlgHom_monomial, coeff_monomial, if_neg]
            intro heq'
            apply hne'
            have hs'd : s'.sum (fun _ k => k) = d := by
              rw [← weight_one_eq_sum]; exact hF (mem_support_iff.1 hs')
            rw [← padZero_dropZero n d s' hs'd, ← padZero_dropZero n d s hs, heq']
          · intro hni; exact (hni hmem).elim
        · rw [Finset.sum_eq_zero, (notMem_support_iff.1 hmem)]
          intro s' hs'
          rw [dehomogAlgHom_monomial, coeff_monomial, if_neg]
          intro heq'
          apply hmem
          have hs'd : s'.sum (fun _ k => k) = d := by
            rw [← weight_one_eq_sum]; exact hF (mem_support_iff.1 hs')
          have : s' = s := by rw [← padZero_dropZero n d s' hs'd, ← padZero_dropZero n d s hs, heq']
          rwa [← this]
      rw [← hcoeff F1 hF1, ← hcoeff F2 hF2, heq]
    · have h1 : F1.coeff s = 0 := by
        by_contra hne; exact hs (by rw [← weight_one_eq_sum]; exact hF1 hne)
      have h2 : F2.coeff s = 0 := by
        by_contra hne; exact hs (by rw [← weight_one_eq_sum]; exact hF2 hne)
      rw [h1, h2]
  · intro q hq
    change q.totalDegree ≤ d at hq
    refine ⟨∑ t ∈ q.support, monomial (padZero n d t) (q.coeff t), ?_, ?_⟩
    · change (∑ t ∈ q.support, monomial (padZero n d t) (q.coeff t)).IsHomogeneous d
      refine IsHomogeneous.sum _ _ _ fun t ht => ?_
      intro s hs
      rw [coeff_monomial] at hs
      split_ifs at hs with hst
      · subst hst
        rw [weight_one_eq_sum]
        exact sum_padZero n d t ((MvPolynomial.le_totalDegree ht).trans hq)
      · exact (hs rfl).elim
    · rw [map_sum]
      conv_rhs => rw [q.as_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dehomogAlgHom_monomial, dropZero_padZero]

/-- `Phi n` maps `homogeneousSubmodule (Fin (n + 1)) ℂ d` bijectively onto `Lam d n` (for `n ≥ 1`). -/
lemma bijOn_Phi {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Set.BijOn (Phi n)
      (homogeneousSubmodule (Fin (n + 1)) ℂ d : Set (MvPolynomial (Fin (n + 1)) ℂ))
      (Lam d n) := by
  have h1 := bijOn_dehomog n d
  have h2 : Set.BijOn (fun q : MvPolynomial (Fin n) ℂ => (esymmAlgHom (Fin n) ℂ n q).val)
      {q : MvPolynomial (Fin n) ℂ | q.totalDegree ≤ d} (Lam d n) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      exact ⟨(esymmAlgHom (Fin n) ℂ n q).2,
        (totalDegree_le_iff_degreeOf_esymmAlgHom_le hn d q).1 hq⟩
    · intro q1 _ q2 _ heq
      exact esymmAlgHom_fin_injective ℂ le_rfl (Subtype.ext heq)
    · intro p ⟨hsym, hdeg⟩
      obtain ⟨q, hq⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨p, hsym⟩
      have hqval : (esymmAlgHom (Fin n) ℂ n q).val = p := congr_arg Subtype.val hq
      refine ⟨q, ?_, hqval⟩
      exact (totalDegree_le_iff_degreeOf_esymmAlgHom_le hn d q).2 (by simpa [hqval] using hdeg)
  have hcomp := h2.comp h1
  convert hcomp using 1
  ext F
  rw [Phi_eq_comp]
  rfl

/-- Generating polynomial `G_u(T) = ∑_{j=0}^b u_j T^j` over `MvPolynomial (Fin (b + 1)) ℂ`. -/
noncomputable def genPoly (b : ℕ) : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) :=
  ∑ j : Fin (b + 1), Polynomial.C (X j) * Polynomial.X ^ (j : ℕ)

/-- The coefficients `f_k = [T^k] (G_u(T)^a)` for `k : Fin (a * b + 1)`. -/
noncomputable def fhCoeff (a b : ℕ) (k : Fin (a * b + 1)) : MvPolynomial (Fin (b + 1)) ℂ :=
  ((genPoly b) ^ a).coeff (k : ℕ)

/-- The Foulkes–Howe algebra map `α : ℂ[z_0, ..., z_{ab}] → ℂ[u_0, ..., u_b]` sending `z_k ↦ f_k`. -/
noncomputable def fhAlgHom (a b : ℕ) :
    MvPolynomial (Fin (a * b + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (b + 1)) ℂ :=
  aeval (fhCoeff a b)

/-- Key generating-function identity: `∏ i : Fin n, (1 + X_i * T) = ∑ k, esymm k * T^k`. -/
lemma prod_one_add_X_mul_T (n : ℕ) :
    ∏ i : Fin n, (1 + Polynomial.C (X i : MvPolynomial (Fin n) ℂ) * Polynomial.X) =
      ∑ k : Fin (n + 1), Polynomial.C (esymm (Fin n) ℂ (k : ℕ)) * Polynomial.X ^ (k : ℕ) := by
  have hcomm : ∏ i : Fin n, (1 + Polynomial.C (X i : MvPolynomial (Fin n) ℂ) * Polynomial.X) =
      ∏ i : Fin n, (Polynomial.C (X i : MvPolynomial (Fin n) ℂ) * Polynomial.X + 1) := by
    refine Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ i ∈ s, Polynomial.C (X i : MvPolynomial (Fin n) ℂ) * Polynomial.X) *
        (∏ _ ∈ Finset.univ \ s, (1 : Polynomial (MvPolynomial (Fin n) ℂ))) =
      Polynomial.C (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℂ)) * Polynomial.X ^ s.card := by
    intro s _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin n) =>
      (⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩ : Fin (n + 1)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcast : ∀ s ∈ Finset.filter (fun s : Finset (Fin n) =>
      (⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩ : Fin (n + 1)) = k)
      (Finset.univ : Finset (Fin n)).powerset,
      Polynomial.C (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℂ)) * Polynomial.X ^ s.card =
        Polynomial.C (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℂ)) * Polynomial.X ^ (k : ℕ) := by
    intro s hs
    have hsk : s.card = k.val := congr_arg Fin.val (Finset.mem_filter.1 hs).2
    rw [hsk]
  rw [Finset.sum_congr rfl hcast, ← Finset.sum_mul, ← map_sum]
  refine congr_arg (· * Polynomial.X ^ (k : ℕ)) (congr_arg Polynomial.C ?_)
  rw [MvPolynomial.esymm]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp [Finset.mem_powersetCard, Fin.ext_iff]

lemma rename_blk_esymm (a b : ℕ) (k : Fin (b * a + 1)) :
    rename (blk b a) (esymm (Fin (b * a)) ℂ (k : ℕ)) =
      Phi b (fhCoeff a b (finCongr (by rw [Nat.mul_comm]) k)) := by
  let M_ren := Polynomial.mapRingHom (rename (blk b a) : MvPolynomial (Fin (b * a)) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ).toRingHom
  let M_phi := Polynomial.mapRingHom (Phi b : MvPolynomial (Fin (b + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ).toRingHom
  have h1 : M_ren (∑ j : Fin (b * a + 1), Polynomial.C (esymm (Fin (b * a)) ℂ j) * Polynomial.X ^ (j : ℕ)) =
      M_phi ((genPoly b) ^ a) := by
    rw [← prod_one_add_X_mul_T (b * a), map_prod, map_pow]
    have hphi_gen : M_phi (genPoly b) =
        ∏ i : Fin b, (1 + Polynomial.C (X i : MvPolynomial (Fin b) ℂ) * Polynomial.X) := by
      rw [genPoly, map_sum, prod_one_add_X_mul_T b]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M_phi, Phi]
    rw [hphi_gen, ← Finset.prod_pow]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfac : ∀ j : Fin a,
        M_ren (1 + Polynomial.C (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (b * a)) ℂ) * Polynomial.X) =
          1 + Polynomial.C (X i : MvPolynomial (Fin b) ℂ) * Polynomial.X := by
      intro j
      simp [M_ren, blk]
    rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc := congr_arg (fun P => P.coeff (k : ℕ)) h1
  simp only [M_ren, M_phi, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single k] at hc
  · rw [if_pos rfl] at hc
    simpa [fhCoeff] using hc
  · intro j _ hj
    exact if_neg (fun h => hj (Fin.ext h.symm))
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma comp_fhAlgHom (a b : ℕ) (F : MvPolynomial (Fin (a * b + 1)) ℂ) :
    Phi b (fhAlgHom a b F) =
      rename (blk b a) (Phi (b * a) (rename (finCongr (by rw [Nat.mul_comm])) F)) := by
  let L : MvPolynomial (Fin (a * b + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
    (Phi b).comp (fhAlgHom a b)
  let R : MvPolynomial (Fin (a * b + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
    ((rename (blk b a)).comp (Phi (b * a))).comp (rename (finCongr (by rw [Nat.mul_comm])))
  change L F = R F
  suffices h : L = R by rw [h]
  apply MvPolynomial.algHom_ext
  intro k
  simp only [L, R, AlgHom.comp_apply, fhAlgHom, aeval_X, rename_X]
  conv_rhs => rw [Phi, aeval_X]
  have h := rename_blk_esymm a b (finCongr (by rw [Nat.mul_comm]) k)
  have hk : finCongr (by rw [Nat.mul_comm] : b * a + 1 = a * b + 1)
      (finCongr (by rw [Nat.mul_comm] : a * b + 1 = b * a + 1) k) = k := Fin.ext rfl
  rw [hk] at h
  exact h.symm

lemma fhCoeff_isHomogeneous (a b : ℕ) (k : Fin (a * b + 1)) :
    (fhCoeff a b k).IsHomogeneous a := by
  have hgen : ∀ n : ℕ, ∀ m : ℕ, ((genPoly b) ^ n).coeff m |>.IsHomogeneous n := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
    | succ n ih =>
      intro m
      rw [pow_succ, Polynomial.coeff_mul]
      refine IsHomogeneous.sum _ _ _ fun ij _ => ?_
      have h1 : ((genPoly b) ^ n).coeff ij.1 |>.IsHomogeneous n := ih ij.1
      have h2 : ((genPoly b).coeff ij.2).IsHomogeneous 1 := by
        rw [genPoly, Polynomial.finsetSum_coeff]
        refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact isHomogeneous_X ℂ j
        · exact isHomogeneous_zero _ _ _
      exact h1.mul h2
  exact hgen a k.val

lemma fhAlgHom_mapsTo_homogeneous (a b r : ℕ) :
    Set.MapsTo (fhAlgHom a b)
      (homogeneousSubmodule (Fin (a * b + 1)) ℂ r : Set _)
      (homogeneousSubmodule (Fin (b + 1)) ℂ (r * a) : Set _) := by
  intro F hF
  change F.IsHomogeneous r at hF
  change (fhAlgHom a b F).IsHomogeneous (r * a)
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hsdeg : s.sum (fun _ k => k) = r := by
    rw [← weight_one_eq_sum]; exact hF (mem_support_iff.1 hs)
  rw [fhAlgHom, aeval_monomial, algebraMap_eq]
  have hc : (C (F.coeff s) : MvPolynomial (Fin (b + 1)) ℂ).IsHomogeneous 0 := isHomogeneous_C _ _
  have hp : (s.prod fun k e => fhCoeff a b k ^ e).IsHomogeneous (r * a) := by
    rw [Finsupp.prod]
    have hprod : (∏ k ∈ s.support, fhCoeff a b k ^ s k).IsHomogeneous (∑ k ∈ s.support, s k * a) := by
      refine IsHomogeneous.prod _ _ _ fun k _ => ?_
      simpa [Nat.mul_comm] using (fhCoeff_isHomogeneous a b k).pow (s k)
    have hsum : ∑ k ∈ s.support, s k * a = r * a := by
      rw [← Finset.sum_mul]
      exact congr_arg (· * a) hsdeg
    rwa [hsum] at hprod
  simpa using hc.mul hp

/-- Main Module 1 reduction: `Set.BijOn (rename (blk b a)) (Lam b (b * a)) (Lam (a * b) b)`
follows directly from `Set.BijOn (fhAlgHom a b)` on homogeneous polynomials of degree `b`. -/
lemma reduction_to_fhAlgHom {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hfh : Set.BijOn (fhAlgHom a b)
      (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _)
      (homogeneousSubmodule (Fin (b + 1)) ℂ (a * b) : Set _)) :
    Set.BijOn (rename (blk b a)) (Lam b (b * a)) (Lam (a * b) b) := by
  have hba : 0 < b * a := Nat.mul_pos hb ha
  have hPhi_dom := bijOn_Phi hba b
  have hPhi_cod := bijOn_Phi hb (a * b)
  let e : Fin (a * b + 1) ≃ Fin (b * a + 1) := finCongr (by rw [Nat.mul_comm])
  have hhom_ren : ∀ {n m : ℕ} (eqv : Fin n ≃ Fin m) (P : MvPolynomial (Fin n) ℂ),
      P.IsHomogeneous b → (rename eqv P).IsHomogeneous b := by
    intro n m eqv P hP
    rw [P.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    rw [rename_monomial]
    intro t ht
    rw [coeff_monomial] at ht
    split_ifs at ht with hst
    · subst hst
      rw [weight_one_eq_sum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      rw [← weight_one_eq_sum]
      exact hP (mem_support_iff.1 hs)
    · exact (ht rfl).elim
  have hcong : Set.BijOn (rename e :
      MvPolynomial (Fin (a * b + 1)) ℂ → MvPolynomial (Fin (b * a + 1)) ℂ)
      (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _)
      (homogeneousSubmodule (Fin (b * a + 1)) ℂ b : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      exact hhom_ren e F hF
    · intro F1 _ F2 _ heq
      exact rename_injective _ (Equiv.injective _) heq
    · intro G hG
      refine ⟨rename e.symm G, hhom_ren e.symm G hG, ?_⟩
      rw [rename_rename]
      simp
  have hleft : Set.BijOn (fun F => Phi (b * a) (rename e F))
      (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _) (Lam b (b * a)) :=
    hPhi_dom.comp hcong
  have hright : Set.BijOn (fun F => Phi b (fhAlgHom a b F))
      (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _) (Lam (a * b) b) :=
    hPhi_cod.comp hfh
  have hcomm : ∀ F, rename (blk b a) (Phi (b * a) (rename e F)) =
      Phi b (fhAlgHom a b F) := fun F => (comp_fhAlgHom a b F).symm
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨F, hF, rfl⟩ := hleft.2.2 hp
    rw [hcomm]
    exact hright.1 hF
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨F1, hF1, rfl⟩ := hleft.2.2 hp1
    obtain ⟨F2, hF2, rfl⟩ := hleft.2.2 hp2
    rw [hcomm, hcomm] at heq
    rw [hright.2.1 hF1 hF2 heq]
  · intro q hq
    obtain ⟨F, hF, rfl⟩ := hright.2.2 hq
    exact ⟨_, hleft.1 hF, hcomm F⟩

lemma mon_two (a k : ℕ) :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ (a - k) * X 1 ^ k =
      monomial (Finsupp.single 0 (a - k) + Finsupp.single 1 k) (1 : ℂ) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

/-- The `N = 1` (`b = 1`) case: `fhAlgHom a 1` is bijective from degree-1 forms in `a+1` variables
to degree-`a` binary forms in 2 variables! -/
lemma fhAlgHom_bijOn_one (a : ℕ) :
    Set.BijOn (fhAlgHom a 1)
      (homogeneousSubmodule (Fin (a * 1 + 1)) ℂ 1 : Set _)
      (homogeneousSubmodule (Fin 2) ℂ (a * 1) : Set _) := by
  have hcoeff : ∀ k : Fin (a * 1 + 1),
      fhCoeff a 1 k = C (a.choose k.val : ℂ) * (X 0 ^ (a - k.val) * X 1 ^ k.val) := by
    intro k
    rw [fhCoeff, genPoly, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (a + 1),
        (Polynomial.C (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m *
          (Polynomial.C (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) * Polynomial.X) ^ (a - m) *
          (a.choose m : Polynomial (MvPolynomial (Fin 2) ℂ))).coeff k.val =
        if a - m = k.val then C (a.choose k.val : ℂ) * (X 0 ^ (a - k.val) * X 1 ^ k.val) else 0 := by
      intro m hm
      have hma : m ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast]
      have hrearr : Polynomial.C (X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) ℂ) *
          (Polynomial.C (X (1 : Fin 2) ^ (a - m) : MvPolynomial (Fin 2) ℂ) * Polynomial.X ^ (a - m)) *
          Polynomial.C (a.choose m : MvPolynomial (Fin 2) ℂ) =
          Polynomial.C (C (a.choose m : ℂ) * (X 0 ^ m * X 1 ^ (a - m))) * Polynomial.X ^ (a - m) := by
        simp only [map_mul, map_natCast]
        ring
      rw [hrearr, Polynomial.coeff_C_mul_X_pow]
      by_cases h : a - m = k.val
      · rw [if_pos h.symm, if_pos h]
        have hmk : m = a - k.val := by omega
        rw [h, hmk, Nat.choose_symm (by omega : k.val ≤ a)]
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [Finset.sum_congr rfl hterm]
    have hmem : a - k.val ∈ Finset.range (a + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single (a - k.val)]
    · rw [if_pos (by omega)]
    · intro m hm hne
      have hma : m ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [if_neg (by omega)]
    · intro hni; exact (hni hmem).elim
  refine ⟨by simpa using fhAlgHom_mapsTo_homogeneous a 1 1, ?_, ?_⟩
  · intro F1 hF1 F2 hF2 heq
    change F1.IsHomogeneous 1 at hF1
    change F2.IsHomogeneous 1 at hF2
    have hdeg1 : ∀ F : MvPolynomial (Fin (a * 1 + 1)) ℂ, F.IsHomogeneous 1 →
        F = ∑ k : Fin (a * 1 + 1), C (F.coeff (Finsupp.single k 1)) * X k := by
      intro F hF
      ext s
      rw [coeff_sum]
      by_cases hs : s.sum (fun _ e => e) = 1
      · obtain ⟨k, hk⟩ : ∃ k : Fin (a * 1 + 1), s = Finsupp.single k 1 := by
          have hne : s.support.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            simp [Finsupp.sum, hempty] at hs
          obtain ⟨k, hk⟩ := hne
          refine ⟨k, ?_⟩
          have hsk : 1 ≤ s k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hk)
          have hsum : s k + ∑ j ∈ s.support.erase k, s j = 1 := by
            rw [Finset.add_sum_erase _ _ hk]; exact hs
          ext j
          by_cases hjk : j = k
          · subst hjk; simp; omega
          · rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
            by_cases hj : j ∈ s.support
            · have : s j ≤ ∑ l ∈ s.support.erase k, s l :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hjk, hj⟩)
              omega
            · exact Finsupp.notMem_support_iff.1 hj
        subst hk
        rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul, coeff_X]
        · intro j _ hjk
          rw [coeff_C_mul, coeff_X, if_neg]
          · ring
          · intro h; exact hjk (Finsupp.single_left_injective one_ne_zero h)
        · intro h; exact (h (Finset.mem_univ k)).elim
      · have hzero : F.coeff s = 0 := by
          by_contra h; exact hs (by rw [← weight_one_eq_sum]; exact hF h)
        rw [hzero, Finset.sum_eq_zero]
        intro j _
        rw [coeff_C_mul, coeff_X, if_neg]
        · ring
        · intro h; subst h; simp at hs
    rw [hdeg1 F1 hF1, hdeg1 F2 hF2]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    let t : Fin 2 →₀ ℕ := Finsupp.single 0 (a - k.val) + Finsupp.single 1 k.val
    have heval : ∀ F : MvPolynomial (Fin (a * 1 + 1)) ℂ, F.IsHomogeneous 1 →
        (fhAlgHom a 1 F).coeff t = F.coeff (Finsupp.single k 1) * (a.choose k.val : ℂ) := by
      intro F hF
      conv_lhs => rw [hdeg1 F hF, map_sum]
      rw [coeff_sum]
      have hterm : ∀ j : Fin (a * 1 + 1),
          (fhAlgHom a 1 (C (F.coeff (Finsupp.single j 1)) * X j)).coeff t =
            if j = k then F.coeff (Finsupp.single k 1) * (a.choose k.val : ℂ) else 0 := by
        intro j
        rw [map_mul, fhAlgHom, aeval_C, algebraMap_eq, aeval_X, hcoeff j, ← mul_assoc,
          ← map_mul, mon_two, coeff_C_mul, coeff_monomial]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg, if_neg hjk]; ring
          intro h1; apply hjk
          have := Finsupp.ext_iff.1 h1 1
          simp [t] at this
          exact Fin.ext this
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    have hc1 := heval F1 hF1
    have hc2 := heval F2 hF2
    rw [heq] at hc1
    have hch : (a.choose k.val : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : k.val ≤ a))
    exact congr_arg C (mul_right_cancel₀ hch (hc1.symm.trans hc2))
  · intro G hG
    change G.IsHomogeneous (a * 1) at hG
    have ha1 : a * 1 = a := mul_one a
    rw [ha1] at hG
    let F : MvPolynomial (Fin (a * 1 + 1)) ℂ :=
      ∑ k : Fin (a * 1 + 1),
        C (G.coeff (Finsupp.single 0 (a - k.val) + Finsupp.single 1 k.val) / (a.choose k.val : ℂ)) * X k
    refine ⟨F, ?_, ?_⟩
    · change F.IsHomogeneous 1
      refine IsHomogeneous.sum _ _ _ fun k _ => ?_
      simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ k)
    · rw [map_sum]
      ext s
      rw [coeff_sum]
      by_cases hs : s.sum (fun _ e => e) = a
      · have hs1 : s 1 ≤ a := by
          have : s 0 + s 1 = a := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hs
          omega
        have hs0 : s 0 = a - s 1 := by
          have : s 0 + s 1 = a := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hs
          omega
        let k₀ : Fin (a * 1 + 1) := ⟨s 1, by omega⟩
        have hs_eq : s = Finsupp.single 0 (a - k₀.val) + Finsupp.single 1 k₀.val := by
          ext i; fin_cases i <;> simp [k₀, hs0]
        rw [Finset.sum_eq_single k₀]
        · rw [map_mul, fhAlgHom, aeval_C, algebraMap_eq, aeval_X, hcoeff k₀, ← mul_assoc,
            ← map_mul, mon_two, coeff_C_mul, coeff_monomial, if_pos hs_eq.symm, mul_one, ← hs_eq]
          have hch : (a.choose k₀.val : ℂ) ≠ 0 := by
            exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : k₀.val ≤ a))
          exact div_mul_cancel₀ _ hch
        · intro k _ hk
          rw [map_mul, fhAlgHom, aeval_C, algebraMap_eq, aeval_X, hcoeff k, ← mul_assoc,
            ← map_mul, mon_two, coeff_C_mul, coeff_monomial, if_neg]
          · ring
          · intro h
            apply hk
            have := Finsupp.ext_iff.1 h 1
            rw [hs_eq] at this
            have h01 : ¬((0 : Fin 2) = 1) := by decide
            simp only [Finsupp.add_apply, Finsupp.single_apply, h01, ↓reduceIte, zero_add] at this
            exact Fin.ext this
        · intro h; exact (h (Finset.mem_univ k₀)).elim
      · have hzero : G.coeff s = 0 := by
          by_contra h; exact hs (by rw [← weight_one_eq_sum]; exact hG h)
        rw [hzero, Finset.sum_eq_zero]
        intro k _
        rw [map_mul, fhAlgHom, aeval_C, algebraMap_eq, aeval_X, hcoeff k, ← mul_assoc,
          ← map_mul, mon_two, coeff_C_mul, coeff_monomial, if_neg]
        · ring
        · intro h
          apply hs
          rw [← h]
          simp [Finsupp.sum_fintype, Fin.sum_univ_two]
          omega

end MO181518
end

theorem OMA.solution : OMA.R_mo_181518_R1.H1 := by
  intro a b ha hb hge2
  apply MO181518.reduction_to_fhAlgHom (by omega) (by omega)
  rcases b with _ | n
  · omega
  · rcases n with _ | k
    · exact MO181518.fhAlgHom_bijOn_one a
    · exact hge2 (by omega)
