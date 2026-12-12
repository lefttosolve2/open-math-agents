import OMAStatements.S_mo_485444

open OMA.S_mo_485444

private lemma chebyshevU_eval_two_pair {K : Type*} [CommRing K] :
    ∀ n : ℕ, (chebyshevU K n).eval 2 = (n + 1 : K) ∧
      (chebyshevU K (n + 1)).eval 2 = (n + 2 : K)
  | 0 => by simp [chebyshevU]
  | n + 1 => by
      obtain ⟨h0, h1⟩ := chebyshevU_eval_two_pair (K := K) n
      refine ⟨by rw [h1]; push_cast; ring, ?_⟩
      simp only [chebyshevU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h0, h1]
      push_cast
      ring

private lemma chebyshevU_eval_two {K : Type*} [CommRing K] (n : ℕ) :
    (chebyshevU K n).eval 2 = (n + 1 : K) :=
  (chebyshevU_eval_two_pair n).1

private lemma chebyshevU_monic_deg_pair {K : Type*} [Field K] :
    ∀ n : ℕ, ((chebyshevU K n).Monic ∧ (chebyshevU K n).natDegree = n) ∧
      ((chebyshevU K (n + 1)).Monic ∧ (chebyshevU K (n + 1)).natDegree = n + 1)
  | 0 => ⟨⟨Polynomial.monic_one, Polynomial.natDegree_one⟩,
          ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩⟩
  | n + 1 => by
      obtain ⟨⟨hm0, hd0⟩, ⟨hm1, hd1⟩⟩ := chebyshevU_monic_deg_pair (K := K) n
      refine ⟨⟨hm1, hd1⟩, ?_⟩
      have hmul_monic : (Polynomial.X * chebyshevU K (n + 1)).Monic :=
        Polynomial.monic_X.mul hm1
      have hmul_deg : (Polynomial.X * chebyshevU K (n + 1)).natDegree = n + 2 := by
        rw [Polynomial.natDegree_X_mul hm1.ne_zero, hd1]
      have hlt : (chebyshevU K n).natDegree < (Polynomial.X * chebyshevU K (n + 1)).natDegree := by
        omega
      have hdeg_lt : (chebyshevU K n).degree < (Polynomial.X * chebyshevU K (n + 1)).degree :=
        Polynomial.degree_lt_degree hlt
      refine ⟨?_, ?_⟩
      · simpa [chebyshevU] using hmul_monic.sub_of_left hdeg_lt
      · simp only [chebyshevU]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]

private lemma chebyshevU_monic {K : Type*} [Field K] (n : ℕ) : (chebyshevU K n).Monic :=
  (chebyshevU_monic_deg_pair n).1.1

private lemma chebyshevU_natDegree {K : Type*} [Field K] (n : ℕ) :
    (chebyshevU K n).natDegree = n :=
  (chebyshevU_monic_deg_pair n).1.2

private lemma chebyshevU_deriv_pair {K : Type*} [CommRing K] :
    ∀ n : ℕ,
      (Polynomial.X ^ 2 - 4) * (chebyshevU K (n + 1)).derivative =
        ((n + 1 : ℕ) : Polynomial K) * Polynomial.X * chebyshevU K (n + 1) -
          (2 * (n + 2 : ℕ) : Polynomial K) * chebyshevU K n ∧
      (Polynomial.X ^ 2 - 4) * (chebyshevU K (n + 2)).derivative =
        ((n + 2 : ℕ) : Polynomial K) * Polynomial.X * chebyshevU K (n + 2) -
          (2 * (n + 3 : ℕ) : Polynomial K) * chebyshevU K (n + 1)
  | 0 => by
      constructor
      · simp [chebyshevU]; ring
      · simp [chebyshevU, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  | n + 1 => by
      obtain ⟨h1, h2⟩ := chebyshevU_deriv_pair (K := K) n
      refine ⟨h2, ?_⟩
      have hrec3 : chebyshevU K (n + 3) =
          Polynomial.X * chebyshevU K (n + 2) - chebyshevU K (n + 1) := rfl
      have hrec2 : chebyshevU K (n + 2) =
          Polynomial.X * chebyshevU K (n + 1) - chebyshevU K n := rfl
      have hd3 : (chebyshevU K (n + 3)).derivative =
          chebyshevU K (n + 2) + Polynomial.X * (chebyshevU K (n + 2)).derivative -
            (chebyshevU K (n + 1)).derivative := by
        rw [hrec3, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
          one_mul]
      rw [hd3]
      have hstep :
          (Polynomial.X ^ 2 - 4) *
            (chebyshevU K (n + 2) + Polynomial.X * (chebyshevU K (n + 2)).derivative -
              (chebyshevU K (n + 1)).derivative) =
          (Polynomial.X ^ 2 - 4) * chebyshevU K (n + 2) +
            Polynomial.X * ((Polynomial.X ^ 2 - 4) * (chebyshevU K (n + 2)).derivative) -
            (Polynomial.X ^ 2 - 4) * (chebyshevU K (n + 1)).derivative := by ring
      rw [hstep, h2, h1, hrec3]
      have hUn : chebyshevU K n = Polynomial.X * chebyshevU K (n + 1) - chebyshevU K (n + 2) := by
        rw [hrec2]; ring
      rw [hUn]
      push_cast
      ring

private lemma chebyshevU_two_zeros_absurd {K : Type*} [Field K] (lam : K) :
    ∀ n : ℕ, (chebyshevU K n).eval lam = 0 → (chebyshevU K (n + 1)).eval lam = 0 → False
  | 0, h0, _ => by
      simp [chebyshevU] at h0
  | n + 1, h1, h2 => by
      have h0 : (chebyshevU K n).eval lam = 0 := by
        have hrec : (chebyshevU K (n + 2)).eval lam =
            lam * (chebyshevU K (n + 1)).eval lam - (chebyshevU K n).eval lam := by
          simp [chebyshevU]
        rw [h2, h1, mul_zero, zero_sub] at hrec
        exact neg_eq_zero.mp hrec.symm
      exact chebyshevU_two_zeros_absurd lam n h0 h1

private lemma chebyshevU_no_double_root {K : Type*} [Field K] [CharZero K] (n : ℕ) (lam : K)
    (h0 : (chebyshevU K n).eval lam = 0)
    (h1 : (chebyshevU K n).derivative.eval lam = 0) : False := by
  cases n with
  | zero =>
      simp [chebyshevU] at h0
  | succ m =>
      have hid := congr_arg (Polynomial.eval lam) (chebyshevU_deriv_pair (K := K) m).1
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_natCast, h0, h1, mul_zero, zero_sub] at hid
      have hc : (2 * ((m + 2 : ℕ) : K)) ≠ 0 := by
        have hm : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero two_ne_zero hm
      have hprev : (chebyshevU K m).eval lam = 0 := by
        have hneg : (2 * ((m + 2 : ℕ) : K)) * (chebyshevU K m).eval lam = 0 :=
          neg_eq_zero.mp hid.symm
        exact (mul_eq_zero.mp hneg).resolve_left hc
      exact chebyshevU_two_zeros_absurd lam m hprev h0

private lemma chebyshevU_roots_nodup {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (chebyshevU K n).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro lam
  rw [Polynomial.count_roots]
  by_contra hgt
  have h2 : 2 ≤ (chebyshevU K n).rootMultiplicity lam := by omega
  have hne : chebyshevU K n ≠ 0 := (chebyshevU_monic n).ne_zero
  have hdvd : (Polynomial.X - Polynomial.C lam) ^ 2 ∣ chebyshevU K n :=
    (Polynomial.le_rootMultiplicity_iff hne).mp h2
  rcases hdvd with ⟨q, hq⟩
  have h0 : (chebyshevU K n).eval lam = 0 := by
    rw [hq]
    simp
  have h1 : (chebyshevU K n).derivative.eval lam = 0 := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp
  exact chebyshevU_no_double_root n lam h0 h1

private lemma chebyshevU_finset_roots {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ) :
    ∃ S : Finset K, S.card = n ∧ ∀ lam : K, lam ∈ S ↔ (chebyshevU K n).eval lam = 0 := by
  classical
  refine ⟨(chebyshevU K n).roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (chebyshevU_roots_nodup n)]
    rw [← (IsAlgClosed.splits (chebyshevU K n)).natDegree_eq_card_roots, chebyshevU_natDegree]
  · intro lam
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (chebyshevU_monic n).ne_zero,
      Polynomial.IsRoot.def]

private lemma cyclicGreen_algHom_mk {K : Type*} [Field K] (p : ℕ)
    (t : cyclicGreenRing K p →ₐ[K] K) (f : Polynomial K) :
    t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) f) = f.eval (t (cyclicIndec K p 2)) := by
  have hcomp : t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)) =
      Polynomial.aeval (t (cyclicIndec K p 2)) := by
    apply Polynomial.algHom_ext
    simp [cyclicIndec, chebyshevU]
  have h := AlgHom.congr_fun hcomp f
  simpa [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Polynomial.map_id] using h

private lemma cyclicGreen_exists_species {K : Type*} [Field K] (p : ℕ) (lam : K)
    (hlam : (chebyshevU K (p - 1)).eval lam = 0) :
    ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam := by
  have hker : ∀ a ∈ cyclicGreenIdeal K p, Polynomial.aeval lam a = 0 := by
    intro a ha
    rw [cyclicGreenIdeal, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id, hlam]
  refine ⟨Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (Polynomial.aeval lam) hker, ?_, ?_⟩
  · simp [cyclicIndec, chebyshevU]
  · intro t ht
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) f) =
      Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (Polynomial.aeval lam) hker
        (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) f)
    rw [cyclicGreen_algHom_mk, ht, Ideal.Quotient.liftₐ_apply]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  intro K _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: General Green ring AR-sequence and iterated Heller syzygy evaluation formulae
    intro A _ _ t
    refine ⟨?_, ?_⟩
    · intro T τT E hAR
      rw [map_sub, map_add, sub_eq_zero] at hAR
      exact hAR.symm
    · intro P hP Ω Ωk d hΩ hd
      have hpow : t Ωk ^ d = 1 := by
        have h := hP _ hd
        rw [map_sub, map_pow, map_one, sub_eq_zero] at h
        exact h
      have hiter : ∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M := by
        intro n
        induction n with
        | zero =>
            intro M
            simp
        | succ n ih =>
            intro M
            rw [Function.iterate_succ_apply']
            have hstep := hP _ (hΩ (Ω^[n] M))
            rw [map_sub, map_mul, sub_eq_zero] at hstep
            rw [hstep, ih M, pow_succ']
            ring
      refine ⟨hpow, hiter, ?_⟩
      intro M
      rw [hiter d M, hpow, one_mul]
  · -- Part 2: Exact Green-Srinivasan multiplication in A(C_p)
    intro p hp
    refine ⟨?_, ?_⟩
    · intro r hr _
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      simp only [cyclicIndec, ← map_mul, ← map_add]
      congr 1
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      have h3 : m + 2 + 1 - 1 = m + 2 := by omega
      rw [h1, h2, h3]
      change chebyshevU K 1 * chebyshevU K (m + 1) = chebyshevU K m + chebyshevU K (m + 2)
      simp only [chebyshevU]
      ring
    · intro r hr _
      simp only [cyclicIndec, ← map_mul, ← map_smul]
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      have hsmul : (r : K) • chebyshevU K (p - 1) = Polynomial.C (r : K) * chebyshevU K (p - 1) := by
        rw [Polynomial.smul_eq_C_mul]
      rw [hsmul, ← sub_mul]
      have hev : (chebyshevU K (r - 1)).eval 2 = (r : K) := by
        rw [chebyshevU_eval_two]
        have hr1 : ((r - 1 : ℕ) : K) + 1 = (r : K) := by
          have : r - 1 + 1 = r := by omega
          exact_mod_cast this
        exact hr1
      have hdvd : Polynomial.X - 2 ∣ chebyshevU K (r - 1) - Polynomial.C (r : K) := by
        have h2 : (2 : Polynomial K) = Polynomial.C 2 := rfl
        rw [h2, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hev, sub_self]
      rcases hdvd with ⟨q, hq⟩
      rw [cyclicGreenIdeal, Ideal.mem_span_singleton]
      refine ⟨q, ?_⟩
      rw [hq]
      ring
  · -- Part 3: Complete species classification on A(C_p)
    intro p hp
    refine ⟨?_, ?_⟩
    · intro t
      have heval : ∀ r : ℕ, 1 ≤ r →
          t (cyclicIndec K p r) = (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) := by
        intro r _
        exact cyclicGreen_algHom_mk p t (chebyshevU K (r - 1))
      refine ⟨heval, ?_⟩
      have hmem : (Polynomial.X - 2) * chebyshevU K (p - 1) ∈ cyclicGreenIdeal K p :=
        Ideal.subset_span rfl
      have hzero :
          t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)
            ((Polynomial.X - 2) * chebyshevU K (p - 1))) = 0 := by
        have hq0 : Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)
            ((Polynomial.X - 2) * chebyshevU K (p - 1)) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hmem
        rw [hq0, map_zero]
      rw [cyclicGreen_algHom_mk] at hzero
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat] at hzero
      have hJ1 : t (cyclicIndec K p 1) = 1 := by
        rw [heval 1 le_rfl]
        simp [chebyshevU]
      rcases mul_eq_zero.mp hzero with h2 | hU
      · left
        have ht2 : t (cyclicIndec K p 2) = 2 := sub_eq_zero.mp h2
        refine ⟨ht2, ?_, ?_⟩
        · intro r hr _
          rw [heval r hr, ht2, chebyshevU_eval_two]
          have : r - 1 + 1 = r := by omega
          exact_mod_cast this
        · rw [map_sub, map_add, hJ1, ht2]
          ring
      · right
        have hne2 : t (cyclicIndec K p 2) ≠ 2 := by
          intro heq
          rw [heq, chebyshevU_eval_two] at hU
          have hp0 : ((p - 1 + 1 : ℕ) : K) = 0 := by exact_mod_cast hU
          have hp1 : (p : K) = 0 := by
            have : p - 1 + 1 = p := by omega
            rwa [this] at hp0
          exact (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hp1
        refine ⟨hU, ?_, ?_⟩
        · rw [heval p (by omega), hU]
        · rw [map_sub, map_add, hJ1]
          intro h0
          apply hne2
          linear_combination -h0
    · intro lam hlam
      exact cyclicGreen_exists_species p lam hlam
  · -- Part 4: Sharp (p - 1)-fold extension non-uniqueness obstruction for every p ≥ 3
    intro p hp
    obtain ⟨S, hScard, hSmem⟩ := chebyshevU_finset_roots (K := K) (p - 1)
    refine ⟨⟨S, hScard, hSmem⟩, ?_⟩
    have hgt1 : 1 < S.card := by omega
    obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨t₁, ht₁, _⟩ := cyclicGreen_exists_species p lam₁ ((hSmem lam₁).mp hlam₁)
    obtain ⟨t₂, ht₂, _⟩ := cyclicGreen_exists_species p lam₂ ((hSmem lam₂).mp hlam₂)
    have ht₁p : t₁ (cyclicIndec K p p) = 0 := by
      rw [cyclicIndec, cyclicGreen_algHom_mk, ht₁]
      exact (hSmem lam₁).mp hlam₁
    have ht₂p : t₂ (cyclicIndec K p p) = 0 := by
      rw [cyclicIndec, cyclicGreen_algHom_mk, ht₂]
      exact (hSmem lam₂).mp hlam₂
    refine ⟨t₁, t₂, ?_, ht₁p, ?_⟩
    · intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy, ht₁p, ht₂p]
      · intro c
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro a b _ _ ha hb
        rw [map_add, map_add, ha, hb]
      · intro a b _ _ ha hb
        rw [map_mul, map_mul, ha, hb]
    · rw [ht₁, ht₂]
      exact hne
