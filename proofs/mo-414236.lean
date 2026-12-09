import OMAStatements.S_mo_414236

open scoped Classical

/-- A polynomial in `n` variables without zeros is constant along every coordinate line. -/
lemma mo414236_line {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : ∀ z, MvPolynomial.eval z p ≠ 0)
    (a : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    MvPolynomial.eval (Function.update a i t) p = MvPolynomial.eval a p := by
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Polynomial ℂ,
      g = Function.update (fun j => Polynomial.C (a j)) i Polynomial.X := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, q = MvPolynomial.aeval g p := ⟨_, rfl⟩
  have key : ∀ u : ℂ, q.eval u = MvPolynomial.eval (Function.update a i u) p := by
    intro u
    rw [hq, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
      MvPolynomial.aeval_eq_eval]
    congr 2
    funext j
    rw [hg]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  have hq0 : ∀ u, q.eval u ≠ 0 := fun u => by rw [key]; exact hp _
  have hdeg : q.degree ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := Complex.exists_root hcon
    exact hq0 z hz
  have hconst : ∀ u v : ℂ, q.eval u = q.eval v := by
    intro u v
    rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    simp
  rw [← key t, hconst t (a i), key (a i), Function.update_eq_self]

/-- A polynomial in `n` variables without zeros has constant evaluation. -/
lemma mo414236_const {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : ∀ z, MvPolynomial.eval z p ≠ 0)
    (x : Fin n → ℂ) : MvPolynomial.eval x p = MvPolynomial.eval 0 p := by
  have hT : ∀ T : Finset (Fin n),
      MvPolynomial.eval (fun j => if j ∈ T then x j else 0) p = MvPolynomial.eval 0 p := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · congr 1
    · intro i T _ ih
      have e : (fun j => if j ∈ insert i T then x j else 0) =
          Function.update (fun j => if j ∈ T then x j else 0) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Finset.mem_insert, hj]
      rw [e, mo414236_line p hp _ i (x i), ih]
  have h := hT Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  exact h

/-- Finite products of differentiable functions are differentiable. -/
lemma mo414236_prod_diff {n : ℕ} {α : Type*} (T : Finset α) (φ : α → (Fin n → ℂ) → ℂ)
    (hφ : ∀ t, Differentiable ℂ (φ t)) :
    Differentiable ℂ (fun x => ∏ t ∈ T, φ t x) := by
  refine Finset.induction_on T ?_ ?_
  · simp only [Finset.prod_empty]
    exact differentiable_const 1
  · intro i T hi ih
    have e : (fun x => ∏ t ∈ insert i T, φ t x) = fun x => φ i x * ∏ t ∈ T, φ t x := by
      funext x
      rw [Finset.prod_insert hi]
    rw [e]
    exact (hφ i).mul ih

theorem OMA.solution : type_of% @OMA.S_mo_414236.main := by
  intro n S f hf
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨p, hp0, hpS⟩
      refine ⟨MvPolynomial.eval 0 p, fun z hz => ?_⟩
      rw [← hpS z hz]
      exact mo414236_const p hp0 z
    · rintro ⟨c, hc⟩
      by_cases hS : S.Nonempty
      · obtain ⟨z0, hz0⟩ := hS
        refine ⟨MvPolynomial.C c, fun z => ?_, fun z hz => ?_⟩
        · rw [MvPolynomial.eval_C, ← hc z0 hz0]
          exact hf z0 hz0
        · rw [MvPolynomial.eval_C, hc z hz]
      · refine ⟨MvPolynomial.C 1, fun z => ?_, fun z hz => ?_⟩
        · rw [MvPolynomial.eval_C]
          exact one_ne_zero
        · exact absurd ⟨z, hz⟩ hS
  · intro hSfin
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n → ℂ), T = hSfin.toFinset := ⟨_, rfl⟩
    have hmem : ∀ z, z ∈ T ↔ z ∈ S := by
      intro z
      rw [hT, Set.Finite.mem_toFinset]
    choose idx hidx using (fun (s t : Fin n → ℂ) (h : s ≠ t) => Function.ne_iff.mp h)
    -- the elementary factors
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
        φ = fun s t x => if h : s = t then 1 else
          (x (idx s t h) - t (idx s t h)) / (s (idx s t h) - t (idx s t h)) := ⟨_, rfl⟩
    have hφd : ∀ s t, Differentiable ℂ (φ s t) := by
      intro s t
      by_cases h : s = t
      · have e : φ s t = fun _ => 1 := by
          funext x
          rw [hφ]
          simp only [dif_pos h]
        rw [e]
        exact differentiable_const 1
      · have e : φ s t = fun x =>
            (x (idx s t h) - t (idx s t h)) / (s (idx s t h) - t (idx s t h)) := by
          funext x
          rw [hφ]
          simp only [dif_neg h]
        rw [e]
        fun_prop
    have hφself : ∀ s t, s ≠ t → φ s t s = 1 := by
      intro s t h
      rw [hφ]
      simp only [dif_neg h]
      exact div_self (sub_ne_zero.mpr (hidx s t h))
    have hφzero : ∀ s t, s ≠ t → φ s t t = 0 := by
      intro s t h
      rw [hφ]
      simp only [dif_neg h, sub_self, zero_div]
    -- Lagrange-type basis functions
    obtain ⟨e, he⟩ : ∃ e : (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
        e = fun s x => ∏ t ∈ T.erase s, φ s t x := ⟨_, rfl⟩
    have hed : ∀ s, Differentiable ℂ (e s) := by
      intro s
      rw [he]
      exact mo414236_prod_diff (T.erase s) (φ s) (hφd s)
    have heself : ∀ s, e s s = 1 := by
      intro s
      rw [he]
      refine Finset.prod_eq_one fun t ht => ?_
      exact hφself s t (Finset.ne_of_mem_erase ht).symm
    have heother : ∀ s s0, s0 ∈ T → s ≠ s0 → e s s0 = 0 := by
      intro s s0 hs0 hne
      rw [he]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hs0⟩) (hφzero s s0 hne)
    -- the interpolating entire function
    obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℂ) → ℂ,
        g = fun x => ∑ s ∈ T, Complex.log (f s) * e s x := ⟨_, rfl⟩
    have hgd : Differentiable ℂ g := by
      rw [hg]
      have : ∀ s ∈ T, Differentiable ℂ (fun x => Complex.log (f s) * e s x) :=
        fun s _ => (differentiable_const _).mul (hed s)
      exact Differentiable.fun_sum this
    have hgval : ∀ s0 ∈ T, g s0 = Complex.log (f s0) := by
      intro s0 hs0
      rw [hg]
      simp only
      rw [Finset.sum_eq_single s0]
      · rw [heself, mul_one]
      · intro s _ hne
        rw [heother s s0 hs0 hne, mul_zero]
      · intro hn
        exact absurd hs0 hn
    refine ⟨fun x => Complex.exp (g x), ?_, ?_, ?_, ?_⟩
    · exact Complex.continuous_exp.comp hgd.continuous
    · exact Complex.differentiable_exp.comp hgd
    · intro z
      exact Complex.exp_ne_zero _
    · intro z hz
      simp only
      rw [hgval z ((hmem z).mpr hz), Complex.exp_log (hf z hz)]
