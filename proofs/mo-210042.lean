import OMAStatements.S_mo_210042

namespace OMA.P_mo_210042

open OMA.S_mo_210042 Polynomial Set

theorem solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  dsimp only
  let t : k[X] := X
  let locus : Set (PrimeSpectrum k[X]) :=
    {p | Function.Surjective
      (fun f : p.asIdeal.ResidueField[X] =>
        (C (algebraMap k[X] p.asIdeal.ResidueField t) * X - 1) * f)}
  have hlocus : locus = {p | t ∈ p.asIdeal} := by
    ext p
    simp only [locus, Set.mem_ofPred_eq]
    set c : p.asIdeal.ResidueField := algebraMap k[X] p.asIdeal.ResidueField t
    have hc_zero : c = 0 ↔ t ∈ p.asIdeal := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    rw [← hc_zero]
    constructor
    · intro hsurj
      by_contra hc_ne
      obtain ⟨f, hf⟩ := hsurj 1
      dsimp only at hf
      have hdeg1 : (C c * X - 1 : p.asIdeal.ResidueField[X]).natDegree = 1 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · rw [natDegree_C_mul hc_ne, natDegree_X]
        · rw [natDegree_one, natDegree_C_mul hc_ne, natDegree_X]; norm_num
      have hne_g : (C c * X - 1 : p.asIdeal.ResidueField[X]) ≠ 0 := fun h0 => by
        rw [h0, natDegree_zero] at hdeg1; norm_num at hdeg1
      have hne_f : f ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hf; exact zero_ne_one hf
      have hdeg_mul := natDegree_mul hne_g hne_f
      rw [hf, natDegree_one, hdeg1] at hdeg_mul
      omega
    · intro hc0 f
      refine ⟨-f, ?_⟩
      dsimp only
      rw [hc0, map_zero, zero_mul, zero_sub, neg_one_mul, neg_neg]
  have hne : locus.Nonempty := by
    rw [hlocus]
    have hprime : (Ideal.span ({X} : Set k[X])).IsPrime :=
      (Ideal.span_singleton_prime (X_ne_zero (R := k))).mpr Polynomial.prime_X
    exact ⟨⟨Ideal.span {X}, hprime⟩, Ideal.subset_span rfl⟩
  have hnot_open : ¬ IsOpen locus := by
    intro hopen
    rw [hlocus] at hopen
    -- In PrimeSpectrum of an integral domain, the generic point ⊥ belongs to every nonempty open set!
    let p0 : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
    have hdense : Dense ({p0} : Set (PrimeSpectrum k[X])) := by
      rw [dense_iff_closure_eq]
      have hcl : closure ({p0} : Set (PrimeSpectrum k[X])) =
          PrimeSpectrum.zeroLocus (p0.asIdeal : Set k[X]) :=
        PrimeSpectrum.closure_singleton p0
      rw [hcl]
      ext q
      simp [p0]
    have hne' : ({p : PrimeSpectrum k[X] | t ∈ p.asIdeal}).Nonempty := by rwa [← hlocus]
    obtain ⟨q, hq_mem, hq_eq⟩ := hdense.inter_open_nonempty _ hopen hne'
    rw [Set.mem_singleton_iff] at hq_eq
    subst hq_eq
    have ht0 : t = 0 := Ideal.mem_bot.mp hq_mem
    exact X_ne_zero ht0
  exact ⟨hlocus, hne, hnot_open⟩

end OMA.P_mo_210042

theorem OMA.solution : type_of% @OMA.S_mo_210042.main :=
  OMA.P_mo_210042.solution
