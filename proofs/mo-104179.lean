import OMAStatements.S_mo_104179

open MvPolynomial

namespace Aux104179

variable {m : ℕ}

abbrev Rg (m : ℕ) := MvPolynomial (Fin m × Fin m) ℂ
abbrev Tg (m : ℕ) := MvPolynomial (Fin m ⊕ Fin m) ℂ

/-- the profile (row and column multiplicities) of a monomial -/
noncomputable def prof (m : ℕ) : (Fin m × Fin m →₀ ℕ) →ₗ[ℕ] (Fin m ⊕ Fin m →₀ ℕ) :=
  Finsupp.linearCombination ℕ (fun ij : Fin m × Fin m =>
    Finsupp.single (Sum.inl ij.1) 1 + Finsupp.single (Sum.inr ij.2) 1)

lemma prof_single (a : Fin m × Fin m) (k : ℕ) :
    prof m (Finsupp.single a k) =
      k • (Finsupp.single (Sum.inl a.1) 1 + Finsupp.single (Sum.inr a.2) 1) := by
  simp [prof]

lemma prof_single_one (a : Fin m × Fin m) :
    prof m (Finsupp.single a 1) =
      Finsupp.single (Sum.inl a.1) 1 + Finsupp.single (Sum.inr a.2) 1 := by
  rw [prof_single, one_smul]

lemma prof_inl (u : Fin m × Fin m →₀ ℕ) (i : Fin m) : prof m u (Sum.inl i) = ∑ j, u (i, j) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, Finset.sum_add_distrib]
  | single a k =>
    rw [prof_single]
    obtain ⟨a1, a2⟩ := a
    by_cases h : a1 = i <;> simp [Finsupp.single_apply, h]

lemma prof_inr (u : Fin m × Fin m →₀ ℕ) (j : Fin m) : prof m u (Sum.inr j) = ∑ i, u (i, j) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, Finset.sum_add_distrib]
  | single a k =>
    rw [prof_single]
    obtain ⟨a1, a2⟩ := a
    by_cases h : a2 = j <;> simp [Finsupp.single_apply, h]

noncomputable def phi (m : ℕ) : Rg m →ₐ[ℂ] Tg m :=
  aeval (fun ij => (X (Sum.inl ij.1) * X (Sum.inr ij.2) : Tg m))

noncomputable abbrev mon (s : Fin m × Fin m →₀ ℕ) : Rg m := monomial s 1

lemma phi_monomial (s : Fin m × Fin m →₀ ℕ) :
    phi m (monomial s 1) = monomial (prof m s) 1 := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have : (monomial (f + g) 1 : Rg m) = monomial f 1 * monomial g 1 := by
      simp [monomial_mul]
    rw [this, map_mul, hf, hg, map_add, monomial_mul]
    simp
  | single a k =>
    rw [← X_pow_eq_monomial, map_pow, prof_single]
    have : phi m (X a) = X (Sum.inl a.1) * X (Sum.inr a.2) := by simp [phi]
    rw [this, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, smul_add,
      Finsupp.smul_single, Finsupp.smul_single]
    simp

noncomputable def Iid (m : ℕ) : Ideal (Rg m) :=
  Ideal.span (Set.insert (∑ i : Fin m, (X (i, i) : Rg m))
    {p | ∃ i j k l : Fin m, p = (X (i, j) : Rg m) * (X (k, l) : Rg m) -
      (X (i, l) : Rg m) * (X (k, j) : Rg m)})

lemma trace_mem : (∑ i : Fin m, (X (i, i) : Rg m)) ∈ Iid m :=
  Ideal.subset_span (Or.inl rfl)

lemma minor_mem (i j k l : Fin m) :
    (X (i, j) : Rg m) * X (k, l) - X (i, l) * X (k, j) ∈ Iid m :=
  Ideal.subset_span (Or.inr ⟨i, j, k, l, rfl⟩)

lemma mon_add_single (r : Fin m × Fin m →₀ ℕ) (a : Fin m × Fin m) :
    mon (r + Finsupp.single a 1) = mon r * X a := by
  simp [monomial_add_single]

lemma exch (r : Fin m × Fin m →₀ ℕ) (i j i' j' : Fin m) :
    mon (r + Finsupp.single (i, j') 1 + Finsupp.single (i', j) 1) -
      mon (r + Finsupp.single (i, j) 1 + Finsupp.single (i', j') 1) ∈ Iid m := by
  have h : mon r * ((X (i, j') : Rg m) * X (i', j) - X (i, j) * X (i', j')) ∈ Iid m :=
    Ideal.mul_mem_left _ _ (minor_mem i j' i' j)
  convert h using 1
  rw [mon_add_single, mon_add_single, mon_add_single, mon_add_single]
  ring

lemma exch_prof (r : Fin m × Fin m →₀ ℕ) (i j i' j' : Fin m) :
    prof m (r + Finsupp.single (i, j') 1 + Finsupp.single (i', j) 1) =
      prof m (r + Finsupp.single (i, j) 1 + Finsupp.single (i', j') 1) := by
  simp only [map_add, prof_single_one]
  abel

lemma exists_split {u : Fin m × Fin m →₀ ℕ} {a : Fin m × Fin m} (h : u a ≠ 0) :
    ∃ r, u = r + Finsupp.single a 1 := by
  refine ⟨u - Finsupp.single a 1, ?_⟩
  ext c
  by_cases hc : c = a
  · subst hc
    simp
    omega
  · simp [Ne.symm hc]

lemma lemC (u t : _) (i j : Fin m) (h : prof m u = t + prof m (Finsupp.single (i, j) 1)) :
    ∃ s, prof m s = t ∧ mon u - X (i, j) * mon s ∈ Iid m := by
  have hrow : ∃ j', u (i, j') ≠ 0 := by
    have := congrArg (fun f => f (Sum.inl i)) h
    simp only [Finsupp.add_apply, prof_inl, Finsupp.single_apply] at this
    by_contra hcon
    push Not at hcon
    simp [hcon] at this
  have hcol : ∃ i', u (i', j) ≠ 0 := by
    have := congrArg (fun f => f (Sum.inr j)) h
    simp only [Finsupp.add_apply, prof_inr, Finsupp.single_apply] at this
    by_contra hcon
    push Not at hcon
    simp [hcon] at this
  by_cases hij : u (i, j) ≠ 0
  · obtain ⟨r, hr⟩ := exists_split hij
    refine ⟨r, ?_, ?_⟩
    · rw [hr, map_add] at h
      exact add_right_cancel h
    · rw [hr, mon_add_single, mul_comm (mon r), sub_self]
      exact Ideal.zero_mem _
  · push Not at hij
    obtain ⟨j', hj'⟩ := hrow
    obtain ⟨i', hi'⟩ := hcol
    have hne : (i, j') ≠ (i', j) := by
      intro e
      have := (Prod.mk.inj e).2
      subst this
      exact hj' hij
    obtain ⟨r1, hr1⟩ := exists_split hj'
    have hb : r1 (i', j) ≠ 0 := by
      have : u (i', j) = r1 (i', j) + (Finsupp.single (i, j') 1 : Fin m × Fin m →₀ ℕ) (i', j) := by
        rw [hr1]; rfl
      rw [Finsupp.single_apply, if_neg hne] at this
      rw [this] at hi'
      simpa using hi'
    obtain ⟨r, hr⟩ := exists_split hb
    have hu : u = r + Finsupp.single (i, j') 1 + Finsupp.single (i', j) 1 := by
      rw [hr1, hr]; abel
    have hp := exch_prof r i j i' j'
    rw [← hu] at hp
    rw [hp] at h
    simp only [map_add, prof_single_one] at h
    refine ⟨r + Finsupp.single (i', j') 1, ?_, ?_⟩
    · simp only [map_add, prof_single_one]
      have h2 : prof m r + (Finsupp.single (Sum.inl i') 1 + Finsupp.single (Sum.inr j') 1) +
          (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) =
          t + (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) := by
        rw [← h]; abel
      exact add_right_cancel h2
    · have e1 := exch r i j i' j'
      rw [← hu] at e1
      have e2 : (X (i, j) : Rg m) * mon (r + Finsupp.single (i', j') 1) =
          mon (r + Finsupp.single (i, j) 1 + Finsupp.single (i', j') 1) := by
        rw [mon_add_single, mon_add_single, mon_add_single]; ring
      rw [e2]
      exact e1

lemma lemA (N : ℕ) : ∀ u w : Fin m × Fin m →₀ ℕ, ∑ a, u a = N → prof m u = prof m w →
    mon u - mon w ∈ Iid m := by
  induction N with
  | zero =>
    intro u w hu hp
    have hu0 : u = 0 := by
      ext a
      simpa using (Finset.sum_eq_zero_iff.mp hu) a (Finset.mem_univ a)
    have hw0 : w = 0 := by
      ext ⟨i, j⟩
      have h1 := congrArg (fun f => f (Sum.inl i)) hp
      simp only [prof_inl, hu0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      have := (Finset.sum_eq_zero_iff.mp h1.symm) j (Finset.mem_univ j)
      simpa using this
    subst hu0; subst hw0
    simp
  | succ N ih =>
    intro u w hu hp
    obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hu
    obtain ⟨r, hr⟩ := exists_split ha
    obtain ⟨i, j⟩ := a
    have hrN : ∑ a, r a = N := by
      have : ∑ a, u a = ∑ a, r a + 1 := by
        rw [hr]; simp [Finsupp.single_apply, Finset.sum_add_distrib]
      omega
    have hp' : prof m w = prof m r + prof m (Finsupp.single (i, j) 1) := by
      rw [← hp, hr, map_add]
    obtain ⟨s, hs1, hs2⟩ := lemC w (prof m r) i j hp'
    have h3 := ih r s hrN hs1.symm
    have : mon u - mon w = X (i, j) * (mon r - mon s) - (mon w - X (i, j) * mon s) := by
      rw [hr, mon_add_single]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h3) hs2


open scoped Classical in
noncomputable def sig (m : ℕ) (t : Fin m ⊕ Fin m →₀ ℕ) : Rg m :=
  if h : ∃ s, prof m s = t then mon (Classical.choose h) else 0

lemma sig_prof (s : Fin m × Fin m →₀ ℕ) : sig m (prof m s) - mon s ∈ Iid m := by
  have h : ∃ s', prof m s' = prof m s := ⟨s, rfl⟩
  unfold sig
  rw [dif_pos h]
  obtain ⟨N, hN⟩ : ∃ N, ∑ a, (Classical.choose h) a = N := ⟨_, rfl⟩
  exact lemA N _ _ hN (Classical.choose_spec h)

lemma sig_prof' (s : Fin m × Fin m →₀ ℕ) : mon s - sig m (prof m s) ∈ Iid m := by
  have := Ideal.neg_mem_iff (I := Iid m) |>.mpr (sig_prof s)
  simpa using this

lemma sig_zero (t : Fin m ⊕ Fin m →₀ ℕ) (h : ¬ ∃ s, prof m s = t) : sig m t = 0 := by
  unfold sig
  rw [dif_neg h]

noncomputable def rho (m : ℕ) : Tg m →ₗ[ℂ] Rg m :=
  (basisMonomials (Fin m ⊕ Fin m) ℂ).constr ℂ (sig m)

lemma rho_monomial (t : Fin m ⊕ Fin m →₀ ℕ) (c : ℂ) : rho m (monomial t c) = c • sig m t := by
  have : (monomial t c : Tg m) = c • (basisMonomials (Fin m ⊕ Fin m) ℂ t) := by
    rw [coe_basisMonomials, smul_monomial]
    simp
  rw [this, map_smul, rho, Module.Basis.constr_basis]

lemma K1 (f : Rg m) : f - rho m (phi m f) ∈ Iid m := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have : (monomial s c : Rg m) = c • monomial s 1 := by
      rw [smul_monomial]; simp
    rw [this, map_smul, phi_monomial, map_smul, rho_monomial, one_smul, ← smul_sub,
      smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (sig_prof' s)
  | add p q hp hq =>
    rw [map_add, map_add]
    convert Ideal.add_mem _ hp hq using 1
    ring

lemma K3 (g : Tg m) :
    rho m ((∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)) * g) ∈ Iid m := by
  induction g using MvPolynomial.induction_on' with
  | monomial t c =>
    have e : (∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)) * monomial t c =
        ∑ i : Fin m, monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + t) c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [X, monomial_mul]
    rw [e, map_sum]
    simp only [rho_monomial]
    by_cases ht : ∃ s, prof m s = t
    · obtain ⟨s, rfl⟩ := ht
      have hterm : ∀ i : Fin m,
          sig m (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + prof m s) -
            X (i, i) * mon s ∈ Iid m := by
        intro i
        have h1 := sig_prof (Finsupp.single (i, i) 1 + s)
        rw [map_add, prof_single_one] at h1
        have h2 : mon (Finsupp.single (i, i) 1 + s) = X (i, i) * mon s := by
          rw [add_comm, mon_add_single, mul_comm]
        rw [h2] at h1
        exact h1
      have hsum : ∑ i : Fin m, c • sig m (Finsupp.single (Sum.inl i) 1 +
          Finsupp.single (Sum.inr i) 1 + prof m s) =
          ∑ i : Fin m, C c * (sig m (Finsupp.single (Sum.inl i) 1 +
          Finsupp.single (Sum.inr i) 1 + prof m s) - X (i, i) * mon s) +
          C c * ((∑ i : Fin m, (X (i, i) : Rg m)) * mon s) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_eq_C_mul]; ring
      rw [hsum]
      refine Ideal.add_mem _ (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hterm i))) ?_
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ trace_mem)
    · have hz : ∀ i : Fin m, sig m (Finsupp.single (Sum.inl i) 1 +
          Finsupp.single (Sum.inr i) 1 + t) = 0 := by
        intro i
        apply sig_zero
        rintro ⟨u, hu⟩
        apply ht
        have hu' : prof m u = t + prof m (Finsupp.single (i, i) 1) := by
          rw [hu, prof_single_one, add_comm]
        obtain ⟨s, hs, -⟩ := lemC u t i i hu'
        exact ⟨s, hs⟩
      simp [hz]
  | add p q hp hq =>
    rw [mul_add, map_add]
    exact Ideal.add_mem _ hp hq

lemma ker_le (f : Rg m)
    (hf : phi m f ∈ Ideal.span {∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)}) :
    f ∈ Iid m := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hf
  have h1 := K1 f
  have h2 := K3 g
  have : f = (f - rho m (phi m f)) + rho m (phi m f) := by abel
  rw [this]
  refine Ideal.add_mem _ h1 ?_
  rw [← hg, mul_comm]
  exact h2

lemma le_ker (m : ℕ) : Iid m ≤ Ideal.comap (phi m)
    (Ideal.span {∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)}) := by
  unfold Iid
  rw [Ideal.span_le]
  intro p hp
  rcases hp with rfl | ⟨i, j, k, l, rfl⟩
  · rw [SetLike.mem_coe, Ideal.mem_comap]
    have : phi m (∑ i : Fin m, (X (i, i) : Rg m)) =
        ∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m) := by
      simp [phi]
    rw [this]
    exact Ideal.subset_span rfl
  · rw [SetLike.mem_coe, Ideal.mem_comap]
    have : phi m ((X (i, j) : Rg m) * X (k, l) - X (i, l) * X (k, j)) = 0 := by
      simp [phi]
      ring
    rw [this]
    exact Ideal.zero_mem _

theorem main_aux (m : ℕ) :
    Nonempty ((Rg m ⧸ Iid m) ≃ₐ[ℂ] ↥(Algebra.adjoin ℂ (Set.range (fun ij : Fin m × Fin m =>
      (Ideal.Quotient.mk (Ideal.span {∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)})
        ((X (Sum.inl ij.1) : Tg m) * X (Sum.inr ij.2))))))) := by
  let J : Ideal (Tg m) := Ideal.span {∑ i : Fin m, (X (Sum.inl i) * X (Sum.inr i) : Tg m)}
  let ψ : Rg m →ₐ[ℂ] (Tg m ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).comp (phi m)
  have hψ : ψ = aeval (fun ij : Fin m × Fin m =>
      (Ideal.Quotient.mk J ((X (Sum.inl ij.1) : Tg m) * X (Sum.inr ij.2)))) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [ψ, phi]
  have hA : Algebra.adjoin ℂ (Set.range (fun ij : Fin m × Fin m =>
      (Ideal.Quotient.mk J ((X (Sum.inl ij.1) : Tg m) * X (Sum.inr ij.2))))) = ψ.range := by
    rw [Algebra.adjoin_range_eq_range_aeval, hψ]
  have hker : RingHom.ker ψ = Iid m := by
    ext f
    rw [RingHom.mem_ker]
    have : ψ f = Ideal.Quotient.mk J (phi m f) := rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨ker_le f, fun hf => le_ker m hf⟩
  exact ⟨(Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    ((Ideal.quotientKerEquivRange ψ).trans (Subalgebra.equivOfEq _ _ hA.symm))⟩

end Aux104179

theorem OMA.solution : type_of% @OMA.S_mo_104179.main := by
  intro n hn
  exact Aux104179.main_aux (n + 1)
