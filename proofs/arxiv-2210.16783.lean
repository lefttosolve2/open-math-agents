import OMAStatements.S_arxiv_2210_16783

/-!
The differential is Koszul for the coefficients of degree m through 2m
of the square of the generating polynomial of the even generators. Exterior
multiplication makes each of these coefficients act by zero on cohomology.
The radical of their ideal contains every variable of index at least m/2,
as one sees by descending induction on the index.

The cycles form a finite module over the polynomial ring. Project a linear
combination of generators to the weight and degree of interest. A monomial
multiplier with a sufficiently large exponent at a high index gives a boundary.
The remaining multipliers can only grow unboundedly in indices below m/2,
so their degrees grow with a strictly smaller slope than the conjectured one.
-/

namespace ConfigVanishing

open OMA.S_arxiv_2210_16783 MvPolynomial
open scoped BigOperators
variable {m : ℕ}

private noncomputable def differential : Chains m →ₗ[R m] Chains m where
  toFun := delta
  map_add' x y := by
    funext s
    simp only [delta, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp [mul_add]
  map_smul' r x := by
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp [mul_left_comm, mul_assoc]

private noncomputable def insertion (j : (Fin (m + 1))) (p : Chains m) : Chains m :=
  fun s => if j ∈ s then koszulSign j s * p (s.erase j) else 0

private noncomputable def removal (j : (Fin (m + 1))) (p : Chains m) : Chains m :=
  fun s => if j ∈ s then 0 else koszulSign j s * relation m j * p (insert j s)

private lemma sign_insert {i j : (Fin (m + 1))} {s : Finset (Fin (m + 1))} (hi : i ∉ s) :
    koszulSign j (insert i s) = if i < j then -koszulSign j s else koszulSign j s := by
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with hij
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
    simp
  · rfl

private lemma sign_erase {i j : (Fin (m + 1))} {s : Finset (Fin (m + 1))} (hi : i ∈ s) :
    koszulSign j (s.erase i) = if i < j then -koszulSign j s else koszulSign j s := by
  have h := sign_insert (j := j) (s := s.erase i) (by simp : i ∉ s.erase i)
  rw [Finset.insert_erase hi] at h
  split_ifs at h ⊢ with hij <;> simp [h]

private lemma sign_sq (i : (Fin (m + 1))) (s : Finset (Fin (m + 1))) : koszulSign i s * koszulSign i s = 1 := by
  rw [← sq]
  rw [koszulSign, ← map_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private lemma cartan_diagonal (j : (Fin (m + 1))) (p : Chains m) (s : Finset (Fin (m + 1))) :
    removal j (insertion j p) s + insertion j (removal j p) s = relation m j * p s := by
  by_cases hj : j ∈ s
  · simp [removal, insertion, hj, Finset.insert_erase hj,
      sign_erase hj, ← mul_assoc, sign_sq]
  · simp [removal, insertion, hj, Finset.erase_insert hj, sign_insert hj]
    calc
      _ = (koszulSign j s * koszulSign j s) * relation m j * p s := by ring
      _ = _ := by rw [sign_sq, one_mul]

private lemma cartan_offDiagonal {i j : (Fin (m + 1))} (hij : i ≠ j) (p : Chains m) (s : Finset (Fin (m + 1))) :
    removal i (insertion j p) s + insertion j (removal i p) s = 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [removal, insertion, hi, hj, hij]
  · simp [removal, insertion, hi, hj]
  · simp [removal, insertion, hi, hj, hij, Ne.symm hij]
    rw [Finset.erase_insert_of_ne hij, sign_insert hi, sign_erase hj]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_pos hlt, if_neg (not_lt_of_gt hlt)]
      ring
    · rw [if_neg (not_lt_of_gt hgt), if_pos hgt]
      ring
  · simp [removal, insertion, hi, hj, Ne.symm hij]

private lemma relation_boundary (j : (Fin (m + 1))) (p : Chains m) (hp : delta p = 0) :
    delta (insertion j p) = relation m j • p := by
  funext s
  have hin : insertion j (delta p) s = 0 := by simp [hp, insertion]
  have hk : insertion j (delta p) s = ∑ i : (Fin (m + 1)), insertion j (removal i p) s := by
    by_cases hj : j ∈ s
    · simp [insertion, removal, delta, hj, Finset.mul_sum]
    · simp [insertion, hj]
  change (∑ i : (Fin (m + 1)), removal i (insertion j p) s) = relation m j * p s
  rw [← add_zero (∑ i : (Fin (m + 1)), removal i (insertion j p) s), ← hin, hk, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi =>
    cartan_offDiagonal hi p s), cartan_diagonal]

private noncomputable def relationIdeal (m : ℕ) : Ideal (R m) :=
  Ideal.span (Set.range (relation m))

private lemma high_in_radical (i : (Fin (m + 1))) (hi : m ≤ 2 * i.val) :
    X i ∈ (relationIdeal m).radical := by
  classical
  let I := relationIdeal m
  let φ := Ideal.Quotient.mk I.radical
  change X i ∈ I.radical
  suffices h : ∀ k : ℕ, ∀ i : (Fin (m + 1)), m - i.val = k → m ≤ 2 * i.val → X i ∈ I.radical from
    h _ i rfl hi
  intro k
  induction k using Nat.strong_induction_on with
  | h k ind =>
    intro i hki hi
    let j : (Fin (m + 1)) := ⟨2 * i.val - m, by omega⟩
    have hj : m + j.val = 2 * i.val := by dsimp [j]; omega
    have hrel : φ (relation m j) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.le_radical
      exact Ideal.subset_span ⟨j, rfl⟩
    have hhigher (a : (Fin (m + 1))) (ha : i.val < a.val) : φ (X a) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact ind (m - a.val) (by omega) a rfl (by omega)
    have only_diag : φ (relation m j) = φ (X i) * φ (X i) := by
      unfold relation
      simp only [map_sum]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp [hj, two_mul]
        · intro b _ hbi
          rw [if_neg]
          · simp
          · intro h
            exact hbi (Fin.ext (by omega))
      · intro a _ hai
        apply Finset.sum_eq_zero
        intro b _
        split_ifs with hab
        · have han : a.val ≠ i.val := fun h => hai (Fin.ext h)
          rw [map_mul]
          by_cases h : i.val < a.val
          · rw [hhigher a h, zero_mul]
          · rw [hhigher b (by omega), mul_zero]
        · simp
    have hsq : (X i : R m) ^ 2 ∈ I.radical := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow, pow_two, ← only_diag, hrel]
    have hrad : X i ∈ I.radical.radical :=
      Ideal.mem_radical_iff.mpr ⟨2, hsq⟩
    rwa [(Ideal.radical_isRadical I).radical] at hrad

private lemma ideal_boundaries (p : Chains m) (hp : delta p = 0) :
    relationIdeal m ≤ (LinearMap.range (differential : Chains m →ₗ[R m] Chains m)).comap
      (LinearMap.toSpanSingleton (R m) (Chains m) p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨insertion j p, relation_boundary j p hp⟩

private noncomputable def project (k d : ℕ) : Chains m →+ Chains m where
  toFun p s := AddMonoidAlgebra.ofCoeff
    (Finsupp.filter (fun e => weight s e = k ∧ degree s e = d)
      (AddMonoidAlgebra.coeff (p s)))
  map_zero' := by
    ext s e
    simp [coeff, Finsupp.filter_apply]
  map_add' p q := by
    ext s e
    by_cases h : weight s e = k ∧ degree s e = d <;> simp [coeff, h]

private lemma coeff_project (k d : ℕ) (p : Chains m) (s : Finset (Fin (m + 1))) (e : (Fin (m + 1)) →₀ ℕ) :
    coeff e (project k d p s) =
      if weight s e = k ∧ degree s e = d then coeff e (p s) else 0 := by
  simp [project, coeff, Finsupp.filter_apply]

private lemma weight_add (s : Finset (Fin (m + 1))) (e f : (Fin (m + 1)) →₀ ℕ) :
    weight s (e + f) = weight s f + ∑ i, e i := by
  simp only [weight, Finsupp.add_apply, Finset.sum_add_distrib]
  omega

private lemma degree_add (s : Finset (Fin (m + 1))) (e f : (Fin (m + 1)) →₀ ℕ) :
    degree s (e + f) = degree s f + ∑ i, 2 * i.val * e i := by
  simp only [degree, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  omega

private lemma grading_relation (hm : 1 ≤ m) (s : Finset (Fin (m + 1))) (j a b : (Fin (m + 1))) (hj : j ∉ s)
    (hab : a.val + b.val = m + j.val) (e : (Fin (m + 1)) →₀ ℕ) :
    weight s (Finsupp.single a 1 + Finsupp.single b 1 + e) = weight (insert j s) e ∧
    degree s (Finsupp.single a 1 + Finsupp.single b 1 + e) = degree (insert j s) e + 1 := by
  constructor
  · rw [weight_add]
    simp [Finsupp.single_apply, Finset.sum_add_distrib, weight, Finset.card_insert_of_notMem hj]
    omega
  · rw [degree_add]
    simp [mul_add, Finsupp.single_apply, Finset.sum_add_distrib, mul_ite, degree,
      Finset.sum_insert hj]
    omega

private lemma project_mul_relation (hm : 1 ≤ m) (k d : ℕ)
    (p : Chains m) (s : Finset (Fin (m + 1))) (j : (Fin (m + 1))) (hj : j ∉ s) (e : (Fin (m + 1)) →₀ ℕ) :
    (if weight s e = k ∧ degree s e = d + 1 then
        coeff e (koszulSign j s * relation m j * p (insert j s)) else 0) =
      coeff e (koszulSign j s * relation m j * project k d p (insert j s)) := by
  classical
  simp only [koszulSign, mul_assoc, coeff_C_mul]
  have hscalar (c x : ℚ) (P : Prop) [Decidable P] :
      (if P then c * x else 0) = c * (if P then x else 0) := by split <;> simp_all
  rw [hscalar]
  congr 1
  simp only [relation, Finset.sum_mul, coeff_sum]
  have hterm (a b : (Fin (m + 1))) :
      coeff e ((if a.val + b.val = m + j.val then X a * X b else 0) *
          project k d p (insert j s)) =
      if weight s e = k ∧ degree s e = d + 1 then
        coeff e ((if a.val + b.val = m + j.val then X a * X b else 0) *
          p (insert j s)) else 0 := by
    by_cases hab : a.val + b.val = m + j.val
    · simp only [hab, if_true, MvPolynomial.X, monomial_mul, mul_one, coeff_monomial_mul']
      by_cases hu : Finsupp.single a 1 + Finsupp.single b 1 ≤ e
      · have hg := grading_relation hm s j a b hj hab (e -
          (Finsupp.single a 1 + Finsupp.single b 1))
        rw [add_comm (Finsupp.single a 1 + Finsupp.single b 1), tsub_add_cancel_of_le hu] at hg
        simp [hu, coeff_project, hg.1, hg.2]
      · simp [hu]
    · simp [hab]
  simp_rw [hterm]
  split <;> simp_all

private lemma project_delta (hm : 1 ≤ m) (k d : ℕ) (p : Chains m) :
    project k (d+1) (delta p) = delta (project k d p) := by
  ext s e
  rw [coeff_project]
  simp only [delta, coeff_sum]
  have hterm (j : (Fin (m + 1))) :
      coeff e (if j ∈ s then 0 else koszulSign j s * relation m j *
        project k d p (insert j s)) =
      if weight s e = k ∧ degree s e = d + 1 then
        coeff e (if j ∈ s then 0 else koszulSign j s * relation m j * p (insert j s))
      else 0 := by
    by_cases hj : j ∈ s
    · simp [hj]
    · simp only [hj, if_false]
      exact (project_mul_relation hm k d p s j hj e).symm
  simp_rw [hterm]
  split <;> simp_all

private lemma project_homogeneous (k d : ℕ) {p : Chains m} (hp : Homogeneous p k d) :
    project k d p = p := by
  ext s e
  rw [coeff_project]
  split_ifs with h
  · rfl
  · exact (not_not.mp (mt (hp s e) h)).symm


private noncomputable abbrev boundaries (m : ℕ) :=
  LinearMap.range (differential : Chains m →ₗ[R m] Chains m)

private lemma project_boundary (hm : 1 ≤ m) {p : Chains m} (hp : p ∈ boundaries m)
    (k d : ℕ) (hd : 0 < d) : project k d p ∈ boundaries m := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨project k a q, (project_delta hm k a q).symm⟩

private lemma monomial_from_power (p : Chains m) (e : (Fin (m + 1)) →₀ ℕ) (c : ℚ)
    (i : (Fin (m + 1))) (N : ℕ) (hN : N ≤ e i) (h : (X i : R m) ^ N • p ∈ boundaries m) :
    (monomial e c : R m) • p ∈ boundaries m := by
  have he : Finsupp.single i N ≤ e := Finsupp.single_le_iff.mpr hN
  have hm : (monomial e c : R m) = monomial (e - Finsupp.single i N) c * X i ^ N := by
    rw [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le he]
  rw [hm, ← smul_smul]
  exact Submodule.smul_mem _ _ h

private lemma degree_bound_term (a₀ : ℕ) (ha₀ : a₀ = 2 * ((m+1)/2) - 2)
    (N : (Fin (m + 1)) → ℕ) (e : (Fin (m + 1)) →₀ ℕ) (he : ∀ i : (Fin (m + 1)), m ≤ 2 * i.val → e i < N i) :
    (∑ i : (Fin (m + 1)), 2 * i.val * e i) ≤ (∑ i : (Fin (m + 1)), 2 * i.val * N i) + a₀ * ∑ i, e i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : m ≤ 2 * i.val
  · exact (Nat.mul_le_mul_left _ (he i hi).le).trans (Nat.le_add_right _ _)
  · have hsmall : 2 * i.val ≤ a₀ := by omega
    exact (Nat.mul_le_mul_right _ hsmall).trans (Nat.le_add_left _ _)

private lemma project_small_term {p : Chains m} (D : ℕ)
    (hp : ∀ s e, coeff e (p s) ≠ 0 → degree s e ≤ D)
    (a₀ : ℕ) (ha₀ : a₀ = 2*((m+1)/2)-2) (N : (Fin (m + 1)) → ℕ)
    (u : (Fin (m + 1)) →₀ ℕ) (hu : ∀ i : (Fin (m + 1)), m ≤ 2*i.val → u i < N i)
    (c : ℚ) (k d : ℕ) (hd : D + (∑ i : (Fin (m + 1)), 2*i.val*N i) + a₀*k < d) :
    project k d ((monomial u c : R m) • p) = 0 := by
  ext s e
  rw [coeff_project, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul']
  by_cases hgrade : weight s e = k ∧ degree s e = d
  · by_cases hle : u ≤ e
    · rw [if_pos hgrade, if_pos hle, Pi.zero_apply, coeff_zero]
      apply mul_eq_zero.mpr
      right
      by_contra! hnonzero
      let f := e - u
      have huf : u + f = e := (add_comm u f).trans (tsub_add_cancel_of_le hle)
      have hf := hp s f hnonzero
      have hb := degree_bound_term a₀ ha₀ N u hu
      have hs : (∑ i : (Fin (m + 1)), u i) ≤ k := by
        have hw := weight_add s u f
        rw [huf, hgrade.1] at hw
        omega
      have hd' := degree_add s u f
      rw [huf, hgrade.2] at hd'
      have hm := Nat.mul_le_mul_left a₀ hs
      omega
    · simp [hgrade, hle]
  · simp [hgrade]

theorem vanishing (m : ℕ) (hm : 4 ≤ m) (a : ℕ)
    (halow : 2*((m+1)/2) ≤ a) (_hahi : a ≤ 2*m-4) (_haeven : Even a) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ p : Chains m,
      Homogeneous p k (a * (k - 3) + 4*m-1) →
      delta p = 0 → ∃ q : Chains m, delta q = p := by
  classical
  have : IsNoetherianRing (R m) := MvPolynomial.isNoetherianRing
  let ker := LinearMap.ker (differential : Chains m →ₗ[R m] Chains m)
  obtain ⟨t, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian ker)
  have hgzero (j : Fin t) : delta (g j) = 0 := by
    have hmem : g j ∈ ker := hg ▸ Submodule.subset_span ⟨j, rfl⟩
    exact hmem
  have hpow (i : Fin (m+1)) : ∃ n : ℕ, m ≤ 2*i.val → (X i : R m)^n ∈ relationIdeal m := by
    by_cases hi : m ≤ 2*i.val
    · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (high_in_radical i hi)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose N hN using hpow
  let D := ∑ j : Fin t, ∑ s : Finset (Fin (m+1)),
    ∑ e ∈ (g j s).support, degree s e
  let E := ∑ i : Fin (m+1), 2 * i.val * N i
  let a₀ := 2*((m+1)/2)-2
  have hgap : a₀ + 2 ≤ a := by dsimp [a₀]; omega
  have hD (j : Fin t) (s : Finset (Fin (m+1))) (e : Fin (m+1) →₀ ℕ)
      (he : coeff e (g j s) ≠ 0) : degree s e ≤ D := by
    dsimp [D]
    apply le_trans (Finset.single_le_sum (f := degree s) (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr he))
    apply le_trans (Finset.single_le_sum (f := fun u : Finset (Fin (m+1)) =>
      ∑ e ∈ (g j u).support, degree u e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    exact Finset.single_le_sum (f := fun j : Fin t =>
      ∑ u : Finset (Fin (m+1)), ∑ e ∈ (g j u).support, degree u e)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨D + E + 3*a + 4, ?_⟩
  intro k hk p hp hz
  let d := a * (k - 3) + 4*m-1
  have hd : 0 < d := by dsimp [d]; omega
  have hk3 : 3 ≤ k := by omega
  have hlimit : D + E + a₀*k < d := by
    have hka := Nat.mul_le_mul_right k hgap
    have hdecomp : a*(k-3) + 3*a = a*k := by
      rw [Nat.mul_comm 3 a, ← Nat.mul_add, Nat.sub_add_cancel hk3]
    rw [Nat.add_mul, show 2*k = k+k by omega] at hka
    dsimp [d]
    omega
  have hker : p ∈ ker := hz
  rw [← hg] at hker
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R m)).mp hker
  suffices hbd : p ∈ boundaries m from hbd
  rw [← project_homogeneous k d hp, ← hf, map_sum]
  apply Submodule.sum_mem
  intro j hj
  have hsum : f j • g j = ∑ u ∈ (f j).support, (monomial u (coeff u (f j)) : R m) • g j := by
    rw [← Finset.sum_smul]
    rw [← MvPolynomial.as_sum]
  rw [hsum, map_sum]
  apply Submodule.sum_mem
  intro u hu
  by_cases hlarge : ∃ i : Fin (m+1), m ≤ 2*i.val ∧ N i ≤ u i
  · obtain ⟨i, hi, hni⟩ := hlarge
    have hpowB : (X i : R m) ^ N i • g j ∈ boundaries m := by
      have hmem := ideal_boundaries (g j) (hgzero j) (hN i hi)
      simpa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply] using hmem
    exact project_boundary (by omega)
      (monomial_from_power (g j) u (coeff u (f j)) i (N i) hni hpowB) k d hd
  · have hsmall (i : Fin (m+1)) (hi : m ≤ 2*i.val) : u i < N i :=
      lt_of_not_ge (fun h => hlarge ⟨i, hi, h⟩)
    rw [project_small_term D (hD j) a₀ rfl N u hsmall (coeff u (f j)) k d hlimit]
    exact Submodule.zero_mem _

end ConfigVanishing

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_16783.main := ConfigVanishing.vanishing
