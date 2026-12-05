import OMAStatements.S_mo_346180

private lemma mem_finset_inf_iff {R : Type*} [CommRing R] (Q : Finset (Ideal R)) (x : R) :
    x ∈ Q.inf id ↔ ∀ J ∈ Q, x ∈ J := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert J Q hJQ ih =>
    simp only [Finset.inf_insert, id_eq, Ideal.mem_inf, Finset.mem_insert, forall_eq_or_imp, ih]

private lemma my_pow_eq_zero {k : Type*} [Field k] {a : k} {n : ℕ} (h : a ^ n = 0) : a = 0 := by
  induction n with
  | zero => simp at h
  | succ m ih =>
    rw [pow_succ, mul_eq_zero] at h
    rcases h with hm | ha
    · exact ih hm
    · exact ha

private lemma primary_sat_iff {R : Type*} [CommRing R] (I : Ideal R) (Q : Finset (Ideal R))
    (f : R) (hQ : Q.inf id = I) (hprim : ∀ J ∈ Q, J.IsPrimary) (g : R) :
    (∃ n : ℕ, f ^ n * g ∈ I) ↔ ∀ J ∈ Q, f ∉ J.radical → g ∈ J := by
  classical
  constructor
  · rintro ⟨n, hn⟩ J hJQ hf
    have hnJ : f ^ n * g ∈ J := by
      rw [← hQ] at hn
      exact (mem_finset_inf_iff Q (f ^ n * g)).mp hn J hJQ
    rcases (hprim J hJQ).mem_or_mem hnJ with hg | hfn
    · exact hg
    · exfalso
      apply hf
      rcases Ideal.mem_radical_iff.mp hfn with ⟨m, hm⟩
      have hmJ : (f ^ n) ^ m ∈ J := by
        have hcol := (Submodule.mem_colon.mp hm) 1 (Set.mem_univ _)
        simpa [smul_eq_mul] using hcol
      rw [← pow_mul] at hmJ
      exact Ideal.mem_radical_iff.mpr ⟨n * m, hmJ⟩
  · intro hg
    let nOf : Ideal R → ℕ := fun J =>
      if h : f ∈ J.radical then Classical.choose (Ideal.mem_radical_iff.mp h) else 0
    refine ⟨Q.sum nOf, ?_⟩
    rw [← hQ, mem_finset_inf_iff]
    intro J hJQ
    by_cases hf : f ∈ J.radical
    · have hpow : f ^ nOf J ∈ J := by
        simp only [nOf, dif_pos hf]
        exact Classical.choose_spec (Ideal.mem_radical_iff.mp hf)
      have hle : nOf J ≤ Q.sum nOf := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hJQ
      have hsplit : f ^ Q.sum nOf * g = (f ^ (Q.sum nOf - nOf J) * g) * f ^ nOf J := by
        rw [mul_assoc, mul_comm g (f ^ nOf J), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      exact Ideal.mul_mem_left J _ hpow
    · exact Ideal.mul_mem_left J _ (hg J hJQ hf)

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hQ hprim g
    exact primary_sat_iff I Q f hQ hprim g
  · intro k σ _ _ _ I f
    ext x
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx g ⟨n, hn⟩
      have hg_van : g ∈ MvPolynomial.vanishingIdeal k
          (MvPolynomial.zeroLocus k I \ {y | MvPolynomial.aeval y f = 0}) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        have hy_mul : MvPolynomial.aeval y (f ^ n * g) = 0 :=
          (MvPolynomial.mem_zeroLocus_iff.mp hy.1) (f ^ n * g) hn
        simp only [map_mul, map_pow, mul_eq_zero] at hy_mul
        rcases hy_mul with hyf | hyg
        · exact absurd (my_pow_eq_zero hyf) hy.2
        · exact hyg
      exact hx g hg_van
    · intro hx h hh
      have hfh_van : f * h ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        by_cases hyf : MvPolynomial.aeval y f = 0
        · simp [map_mul, hyf]
        · have hy' : y ∈ MvPolynomial.zeroLocus k I \ {z | MvPolynomial.aeval z f = 0} := ⟨hy, hyf⟩
          have hh0 : MvPolynomial.aeval y h = 0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hh) y hy'
          simp [map_mul, hh0]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hfh_van
      rcases Ideal.mem_radical_iff.mp hfh_van with ⟨n, hn⟩
      rw [mul_pow] at hn
      have hxn : MvPolynomial.aeval x (h ^ n) = 0 := hx (h ^ n) ⟨n, hn⟩
      rw [map_pow] at hxn
      exact my_pow_eq_zero hxn
