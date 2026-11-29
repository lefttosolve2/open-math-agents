import OMAStatements.S_mo_492198

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial NumberField

noncomputable section

namespace MO492198Disproof

private def PZ : Polynomial ℤ := X ^ 3 - C 10 * X ^ 2 + C 7 * X - 1

private def PQ : Polynomial ℚ := PZ.map (algebraMap ℤ ℚ)

private lemma PZ_eq : PZ = X ^ 3 + (-C 10 * X ^ 2 + C 7 * X - 1) := by
  unfold PZ; ring

private lemma PZ_monic : PZ.Monic := by
  rw [PZ_eq]
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 3)
  compute_degree!

private lemma PZ_natDegree : PZ.natDegree = 3 := by
  unfold PZ; compute_degree!

private lemma PQ_monic : PQ.Monic := PZ_monic.map (algebraMap ℤ ℚ)

private lemma PQ_natDegree : PQ.natDegree = 3 := by
  rw [PQ, PZ_monic.natDegree_map, PZ_natDegree]

private lemma PQ_eq : PQ = X ^ 3 - 10 * X ^ 2 + 7 * X - 1 := by
  unfold PQ PZ
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma PZ_irred_mod2 : Irreducible (PZ.map (Int.castRingHom (ZMod 2))) := by
  set f := PZ.map (Int.castRingHom (ZMod 2))
  have hf_monic : f.Monic := PZ_monic.map (Int.castRingHom (ZMod 2))
  have hf_deg : f.natDegree = 3 := by
    rw [PZ_monic.natDegree_map]; exact PZ_natDegree
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_no_root : ∀ x : ZMod 2, f.eval x ≠ 0 := by
    intro x
    have hfe : f.eval x = x ^ 3 - 10 * x ^ 2 + 7 * x - 1 := by
      simp [f, PZ, eval_sub, eval_add, eval_mul, eval_pow, eval_X]
    rw [hfe]
    fin_cases x <;> decide
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hf_ne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hf_ne (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with h | h
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree ha0, h]; rfl)
          apply hf_no_root r
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hb0, h]; rfl)
          apply hf_no_root r
          rw [hab, Polynomial.eval_mul, hr, mul_zero]

private lemma PZ_irred : Irreducible PZ := by
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) PZ
    PZ_monic PZ_irred_mod2

private lemma PQ_irred : Irreducible PQ := by
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map PZ_monic).mp PZ_irred

private instance : Fact (Irreducible PQ) := ⟨PQ_irred⟩

private def K : Type := AdjoinRoot PQ

private instance : Field K := inferInstanceAs (Field (AdjoinRoot PQ))

private instance : CharZero K :=
  haveI : CharZero (AdjoinRoot PQ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot PQ)).injective
  inferInstanceAs (CharZero (AdjoinRoot PQ))

private def ε : K := AdjoinRoot.root PQ

private lemma algebraMap_Q_K_eq_of :
    (algebraMap ℚ K : ℚ →+* AdjoinRoot PQ) = AdjoinRoot.of PQ :=
  Subsingleton.elim _ _

private lemma aeval_ε_PQ : Polynomial.aeval ε PQ = 0 := by
  rw [Polynomial.aeval_def]
  change Polynomial.eval₂ (algebraMap ℚ K : ℚ →+* AdjoinRoot PQ) (AdjoinRoot.root PQ) PQ = 0
  rw [algebraMap_Q_K_eq_of]
  exact AdjoinRoot.eval₂_root PQ

private lemma ε_eq : ε ^ 3 - 10 * ε ^ 2 + 7 * ε - 1 = 0 := by
  have h := aeval_ε_PQ
  rw [PQ_eq] at h
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] at h
  exact h

private lemma ε_ne_zero : ε ≠ 0 := by
  intro h
  have h0 := ε_eq
  rw [h] at h0
  norm_num at h0

private lemma finrank_Q_K : Module.finrank ℚ K = 3 := by
  have h := (AdjoinRoot.powerBasis PQ_monic.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, PQ_natDegree] at h
  have heq : (inferInstance : Algebra ℚ K) = (inferInstanceAs (Algebra ℚ (AdjoinRoot PQ))) := by
    apply Algebra.algebra_ext
    intro r
    exact RingHom.congr_fun algebraMap_Q_K_eq_of r
  change @Module.finrank ℚ K _ _ (inferInstance : Algebra ℚ K).toModule = 3
  rw [heq]
  exact h

private instance : FiniteDimensional ℚ K := by
  exact Module.finite_of_finrank_pos (by rw [finrank_Q_K]; norm_num)

private instance : NumberField K where

private lemma PR_roots_exist :
    ∃ r1 r2 r3 : ℝ, 0 < r1 ∧ r1 < 1 / 3 ∧ 1 / 3 < r2 ∧ r2 < 1 ∧ 1 < r3 ∧ r3 < 10 ∧
      (PQ.map (algebraMap ℚ ℝ)).eval r1 = 0 ∧
      (PQ.map (algebraMap ℚ ℝ)).eval r2 = 0 ∧
      (PQ.map (algebraMap ℚ ℝ)).eval r3 = 0 := by
  set f := PQ.map (algebraMap ℚ ℝ)
  have hf_eval : ∀ x : ℝ, f.eval x = x ^ 3 - 10 * x ^ 2 + 7 * x - 1 := by
    intro x
    simp [f, PQ_eq, eval_sub, eval_add, eval_mul, eval_pow, eval_X]
  have hcont : Continuous (fun x => f.eval x) := f.continuous
  have h0 : f.eval 0 < 0 := by rw [hf_eval]; norm_num
  have h13 : 0 < f.eval (1 / 3) := by rw [hf_eval]; norm_num
  have h1 : f.eval 1 < 0 := by rw [hf_eval]; norm_num
  have h10 : 0 < f.eval 10 := by rw [hf_eval]; norm_num
  have ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_z⟩ : ∃ x ∈ Set.Icc (0 : ℝ) (1 / 3), f.eval x = 0 := by
    apply intermediate_value_Icc (by norm_num) hcont.continuousOn
    exact ⟨le_of_lt h0, le_of_lt h13⟩
  have ⟨r2, ⟨hr2_lo, hr2_hi⟩, hr2_z⟩ : ∃ x ∈ Set.Icc (1 / 3 : ℝ) 1, f.eval x = 0 := by
    apply intermediate_value_Icc' (by norm_num) hcont.continuousOn
    exact ⟨le_of_lt h1, le_of_lt h13⟩
  have ⟨r3, ⟨hr3_lo, hr3_hi⟩, hr3_z⟩ : ∃ x ∈ Set.Icc (1 : ℝ) 10, f.eval x = 0 := by
    apply intermediate_value_Icc (by norm_num) hcont.continuousOn
    exact ⟨le_of_lt h1, le_of_lt h10⟩
  refine ⟨r1, r2, r3, ?_, ?_, ?_, ?_, ?_, ?_, hr1_z, hr2_z, hr3_z⟩
  · exact lt_of_le_of_ne hr1_lo (fun h => by rw [← h] at hr1_z; linarith)
  · exact lt_of_le_of_ne hr1_hi (fun h => by rw [h] at hr1_z; linarith)
  · exact lt_of_le_of_ne hr2_lo (fun h => by rw [← h] at hr2_z; linarith)
  · exact lt_of_le_of_ne hr2_hi (fun h => by rw [h] at hr2_z; linarith)
  · exact lt_of_le_of_ne hr3_lo (fun h => by rw [← h] at hr3_z; linarith)
  · exact lt_of_le_of_ne hr3_hi (fun h => by rw [h] at hr3_z; linarith)

private lemma complex_root_is_real_pos (z : ℂ) (hz : (PQ.map (algebraMap ℚ ℂ)).eval z = 0) :
    z.im = 0 ∧ 0 < z.re := by
  obtain ⟨r1, r2, r3, h01, h12a, h12b, h23a, h23b, _, hr1, hr2, hr3⟩ := PR_roots_exist
  set PC := PQ.map (algebraMap ℚ ℂ)
  have hPC_monic : PC.Monic := PQ_monic.map (algebraMap ℚ ℂ)
  have hPC_ne : PC ≠ 0 := hPC_monic.ne_zero
  have hPC_deg : PC.natDegree = 3 := by
    rw [PQ_monic.natDegree_map, PQ_natDegree]
  have hlift : ∀ r : ℝ, (PQ.map (algebraMap ℚ ℝ)).eval r = 0 → PC.IsRoot (r : ℂ) := by
    intro r hr
    rw [Polynomial.IsRoot.def]
    have hcomp : PC = (PQ.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
      simp [PC, Polynomial.map_map]
      rfl
    rw [hcomp]
    change Polynomial.eval (algebraMap ℝ ℂ r) _ = 0
    rw [Polynomial.eval_map_apply, hr, map_zero]
  have h12 : (r1 : ℂ) ≠ (r2 : ℂ) := by
    intro h; have := Complex.ofReal_injective h; linarith
  have h13 : (r1 : ℂ) ≠ (r3 : ℂ) := by
    intro h; have := Complex.ofReal_injective h; linarith
  have h23 : (r2 : ℂ) ≠ (r3 : ℂ) := by
    intro h; have := Complex.ofReal_injective h; linarith
  set s : Finset ℂ := {(r1 : ℂ), (r2 : ℂ), (r3 : ℂ)}
  have hs_card : s.card = 3 := by
    simp [s, h12, h13, h23]
  have hs_sub : s ⊆ PC.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPC_ne]
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hlift r1 hr1
    · exact hlift r2 hr2
    · exact hlift r3 hr3
  have hcard_le : PC.roots.toFinset.card ≤ s.card := by
    calc PC.roots.toFinset.card ≤ PC.roots.card := Multiset.toFinset_card_le _
      _ ≤ PC.natDegree := Polynomial.card_roots' _
      _ = 3 := hPC_deg
      _ = s.card := hs_card.symm
  have heq : s = PC.roots.toFinset := Finset.eq_of_subset_of_card_le hs_sub hcard_le
  have hz_mem : z ∈ s := by
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hPC_ne]
    exact hz
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz_mem
  rcases hz_mem with rfl | rfl | rfl
  · exact ⟨Complex.ofReal_im r1, by simpa using h01⟩
  · exact ⟨Complex.ofReal_im r2, by simpa using lt_trans (by linarith) h12b⟩
  · exact ⟨Complex.ofReal_im r3, by simpa using lt_trans (by linarith) h23b⟩

private lemma embedding_ε_real_pos (σ : K →+* ℂ) : (σ ε).im = 0 ∧ 0 < (σ ε).re := by
  apply complex_root_is_real_pos
  have h := congrArg σ ε_eq
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] at h
  have hPQ : (PQ.map (algebraMap ℚ ℂ)).eval (σ ε) =
      (σ ε) ^ 3 - 10 * (σ ε) ^ 2 + 7 * (σ ε) - 1 := by
    simp [PQ_eq, eval_sub, eval_add, eval_mul, eval_pow, eval_X]
  rw [hPQ, h]

private lemma K_ringHom_ext {R : Type*} [CommRing R] (f g : K →+* R) (h : f ε = g ε) :
    f = g := by
  have h' : (f : AdjoinRoot PQ →+* R) = (g : AdjoinRoot PQ →+* R) := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      exact RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ (AdjoinRoot PQ)))
        (g.comp (algebraMap ℚ (AdjoinRoot PQ)))) x
    · exact h
  exact h'

private lemma K_isTotallyReal : IsTotallyReal K := by
  refine ⟨fun w => ?_⟩
  refine ⟨w.embedding, ?_, InfinitePlace.mk_embedding w⟩
  change ComplexEmbedding.conjugate w.embedding = w.embedding
  apply K_ringHom_ext
  have ⟨him, _⟩ := embedding_ε_real_pos w.embedding
  simp [ComplexEmbedding.conjugate, Complex.conj_eq_iff_im.mpr him]

private lemma exists_real_embedding_K : ∃ σ : K →+* ℝ, 0 < σ ε := by
  obtain ⟨r1, _, _, h01, _, _, _, _, _, hr1, _, _⟩ := PR_roots_exist
  let σ : AdjoinRoot PQ →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r1 (by
    rw [← Polynomial.eval_map]
    exact hr1)
  refine ⟨σ, ?_⟩
  change AdjoinRoot.lift (algebraMap ℚ ℝ) r1 _ (AdjoinRoot.root PQ) > 0
  rw [AdjoinRoot.lift_root]
  exact h01

private def QK : Polynomial K := X ^ 2 + C ε

private lemma QK_monic : QK.Monic := by
  unfold QK
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
  compute_degree!

private lemma QK_natDegree : QK.natDegree = 2 := by
  unfold QK; compute_degree!

private lemma QK_irred : Irreducible QK := by
  have hno_root : ∀ a : K, QK.eval a ≠ 0 := by
    intro a ha
    obtain ⟨σ, hσε⟩ := exists_real_embedding_K
    have h0 : a ^ 2 + ε = 0 := by
      simpa [QK, eval_add, eval_pow, eval_X, eval_C] using ha
    have h1 := congrArg σ h0
    simp only [map_add, map_pow, map_zero] at h1
    nlinarith [sq_nonneg (σ a)]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [QK_natDegree] at h0; omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => QK_monic.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => QK_monic.ne_zero (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, QK_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
        apply hno_root r
        rw [hab, Polynomial.eval_mul, hr, zero_mul]

private instance : Fact (Irreducible QK) := ⟨QK_irred⟩

private def L : Type := AdjoinRoot QK

private instance : Field L := inferInstanceAs (Field (AdjoinRoot QK))

private instance : Algebra K L := inferInstanceAs (Algebra K (AdjoinRoot QK))

private instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap K L).injective

private def v : L := AdjoinRoot.root QK

private lemma v_sq : v ^ 2 = -algebraMap K L ε := by
  have h : Polynomial.eval₂ (AdjoinRoot.of QK) (AdjoinRoot.root QK) QK = 0 :=
    AdjoinRoot.eval₂_root QK
  change Polynomial.eval₂ (algebraMap K L) v (X ^ 2 + C ε) = 0 at h
  simp only [eval₂_add, eval₂_X_pow, eval₂_C] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma finrank_K_L : Module.finrank K L = 2 := by
  have h := (AdjoinRoot.powerBasis QK_monic.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, QK_natDegree] at h
  exact h

private instance : FiniteDimensional K L :=
  Module.finite_of_finrank_pos (by rw [finrank_K_L]; norm_num)

private instance : IsScalarTower ℚ K L :=
  IsScalarTower.of_algebraMap_eq (fun x => by
    exact RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ L)
      ((algebraMap K L).comp (algebraMap ℚ K))) x)

private instance : FiniteDimensional ℚ L :=
  Module.Finite.trans K L

private instance : NumberField L where

private lemma L_isTotallyComplex : IsTotallyComplex L := by
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  rintro ⟨τ, hreal, _⟩
  let σ : K →+* ℂ := τ.comp (algebraMap K L)
  have ⟨him, hre⟩ := embedding_ε_real_pos σ
  have hv_sq := congrArg τ v_sq
  simp only [map_pow, map_neg] at hv_sq
  have hconj : starRingEnd ℂ (τ v) = τ v := by
    have := RingHom.congr_fun hreal v
    exact this
  have hvim : (τ v).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hre_sq : ((τ v) ^ 2).re = ((τ v).re) ^ 2 := by
    rw [sq, Complex.mul_re, hvim]; ring
  have hneg : ((τ v) ^ 2).re = -(σ ε).re := by
    rw [hv_sq]
    simp [σ]
  nlinarith [sq_nonneg (τ v).re]

private lemma exists_unit_norm_neg_one :
    ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 := by
  refine ⟨(-1 : (𝓞 K)ˣ), ?_⟩
  have hval : (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K (-1) := by
    simp
  rw [hval, Algebra.norm_algebraMap, finrank_Q_K]
  norm_num

private lemma ε_isIntegral : IsIntegral ℤ ε := by
  refine ⟨PZ, PZ_monic, ?_⟩
  simp [PZ]
  exact ε_eq

private lemma v_isIntegral : IsIntegral ℤ v := by
  refine ⟨X ^ 6 + C 10 * X ^ 4 + C 7 * X ^ 2 + 1, ?_, ?_⟩
  · have heq : (X ^ 6 + C 10 * X ^ 4 + C 7 * X ^ 2 + 1 : Polynomial ℤ) =
        X ^ 6 + (C 10 * X ^ 4 + C 7 * X ^ 2 + 1) := by ring
    rw [heq]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 6)
    compute_degree!
  · simp
    have hε0 : (algebraMap K L ε) ^ 3 - 10 * (algebraMap K L ε) ^ 2 +
        7 * algebraMap K L ε - 1 = 0 := by
      have h := congrArg (algebraMap K L) ε_eq
      simpa [map_ofNat] using h
    have hv4 : v ^ 4 = (algebraMap K L ε) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, v_sq]; ring
    have hv6 : v ^ 6 = -(algebraMap K L ε) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, v_sq]; ring
    linear_combination hv6 + 10 * hv4 + 7 * v_sq - hε0

private lemma v_inv_isIntegral : IsIntegral ℤ (-v * algebraMap K L (ε ^ 2 - 10 * ε + 7)) := by
  have h1 : IsIntegral ℤ (-v) := v_isIntegral.neg
  have hε : IsIntegral ℤ (algebraMap K L ε) := by
    refine ⟨PZ, PZ_monic, ?_⟩
    simp [PZ]
    have h := congrArg (algebraMap K L) ε_eq
    simpa [map_ofNat] using h
  have h10 : IsIntegral ℤ (10 : L) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (10 : ℤ)))
  have h7 : IsIntegral ℤ (7 : L) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (7 : ℤ)))
  have h2 : IsIntegral ℤ (algebraMap K L (ε ^ 2 - 10 * ε + 7)) := by
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat]
    exact ((hε.pow 2).sub (h10.mul hε)).add h7
  exact h1.mul h2

private lemma v_mul_inv : v * (-v * algebraMap K L (ε ^ 2 - 10 * ε + 7)) = 1 := by
  have hε_inv : ε * (ε ^ 2 - 10 * ε + 7) = 1 := by
    linear_combination ε_eq
  calc v * (-v * algebraMap K L (ε ^ 2 - 10 * ε + 7))
      = -(v ^ 2) * algebraMap K L (ε ^ 2 - 10 * ε + 7) := by ring
    _ = -(-algebraMap K L ε) * algebraMap K L (ε ^ 2 - 10 * ε + 7) := by rw [v_sq]
    _ = algebraMap K L (ε * (ε ^ 2 - 10 * ε + 7)) := by
        rw [neg_neg, ← map_mul]
    _ = algebraMap K L 1 := by rw [hε_inv]
    _ = 1 := map_one _

private def vUnit : (𝓞 L)ˣ where
  val := ⟨v, v_isIntegral⟩
  inv := ⟨-v * algebraMap K L (ε ^ 2 - 10 * ε + 7), v_inv_isIntegral⟩
  val_inv := Subtype.ext v_mul_inv
  inv_val := Subtype.ext (show (-v * algebraMap K L (ε ^ 2 - 10 * ε + 7)) * v = 1 by
    rw [mul_comm]; exact v_mul_inv)

private lemma ε_not_sq : ¬ ∃ w : K, w ^ 2 = ε := by
  rintro ⟨w, hw⟩
  have hw_int : IsIntegral ℤ w := by
    refine ⟨X ^ 6 - C 10 * X ^ 4 + C 7 * X ^ 2 - 1, ?_, ?_⟩
    · have heq : (X ^ 6 - C 10 * X ^ 4 + C 7 * X ^ 2 - 1 : Polynomial ℤ) =
          X ^ 6 + (-C 10 * X ^ 4 + C 7 * X ^ 2 - 1) := by ring
      rw [heq]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 6)
      compute_degree!
    · simp
      have hw4 : w ^ 4 = ε ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw]
      have hw6 : w ^ 6 = ε ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hw]
      linear_combination hw6 - 10 * hw4 + 7 * hw + ε_eq
  set q := minpoly ℤ w
  have hq_monic : q.Monic := minpoly.monic hw_int
  have hq_map : q.map (algebraMap ℤ ℚ) = minpoly ℚ w :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw_int).symm
  have hw_deg : (minpoly ℚ w).natDegree = 3 := by
    have hdvd : (minpoly ℚ w).natDegree ∣ Module.finrank ℚ K := by
      have h1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({w} : Set K)) =
          (minpoly ℚ w).natDegree :=
        IntermediateField.adjoin.finrank hw_int.tower_top
      rw [← h1]
      exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({w} : Set K)) K,
        (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({w} : Set K)) K).symm⟩
    rw [finrank_Q_K] at hdvd
    have hne1 : (minpoly ℚ w).natDegree ≠ 1 := by
      intro h1
      have hmem : w ∈ (algebraMap ℚ K).range := by
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
        have hmon : (minpoly ℚ w).Monic := minpoly.monic hw_int.tower_top
        have hlc : (minpoly ℚ w).coeff 1 = 1 := by
          rw [← h1]; exact hmon.leadingCoeff
        have hroot := minpoly.aeval ℚ w
        rw [hlin, hlc] at hroot
        simp only [map_add, aeval_X, aeval_C, map_one, one_mul] at hroot
        exact ⟨-(minpoly ℚ w).coeff 0, by
          rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩
      rcases hmem with ⟨a, ha⟩
      have hε_rat : ε = algebraMap ℚ K (a ^ 2) := by
        rw [← hw, ← ha, map_pow]
      have hroot : PQ.eval (a ^ 2) = 0 := by
        apply (algebraMap ℚ K).injective
        have h1 : algebraMap ℚ K (PQ.eval (a ^ 2)) = Polynomial.aeval (algebraMap ℚ K (a ^ 2)) PQ := by
          rw [Polynomial.aeval_algebraMap_apply]; simp
        rw [h1, ← hε_rat, map_zero]
        exact aeval_ε_PQ
      have hfactor : (X - C (a ^ 2)) ∣ PQ := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hfactor with ⟨g, hg⟩
      have hu := PQ_irred.isUnit_or_isUnit hg
      rcases hu with hlin | hg_u
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hlin
        rw [Polynomial.natDegree_X_sub_C] at h0; omega
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hg_u
        have hne : g ≠ 0 := hg_u.ne_zero
        have hdeg := congrArg Polynomial.natDegree hg
        rw [PQ_natDegree, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne,
          Polynomial.natDegree_X_sub_C, h0] at hdeg
        omega
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hq_deg : q.natDegree = 3 := by
    rw [← hq_monic.natDegree_map (algebraMap ℤ ℚ), hq_map, hw_deg]
  set c : ℤ := q.coeff 2
  set d : ℤ := q.coeff 1
  set e : ℤ := q.coeff 0
  have hq_form : q = X ^ 3 + C c * X ^ 2 + C d * X + C e := by
    ext n
    by_cases hn3 : n = 3
    · subst hn3
      have hlc : q.coeff 3 = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
      simp only [hlc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    · by_cases hn2 : n = 2
      · subst hn2
        simp only [c, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      · by_cases hn1 : n = 1
        · subst hn1
          simp only [d, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        · by_cases hn0 : n = 0
          · subst hn0
            simp only [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C]
            norm_num
          · have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp only [hq0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C, hn3, hn2, hn0, Ne.symm hn1,
              ↓reduceIte, mul_zero, add_zero]
  have hqw : w ^ 3 + (c : K) * w ^ 2 + (d : K) * w + (e : K) = 0 := by
    have h0 := minpoly.aeval ℤ w
    change Polynomial.aeval w q = 0 at h0
    rw [hq_form] at h0
    simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using h0
  have hsq : (w ^ 3 + (d : K) * w) ^ 2 = (-((c : K) * w ^ 2 + (e : K))) ^ 2 := by
    congr 1
    linear_combination hqw
  have hε_rel :
      (((2 * d - c ^ 2 + 10 : ℤ) : ℚ) : K) * ε ^ 2 +
      (((d ^ 2 - 2 * c * e - 7 : ℤ) : ℚ) : K) * ε +
      (((1 - e ^ 2 : ℤ) : ℚ) : K) = 0 := by
    have h1 : ε ^ 3 + (2 * (d : K) - (c : K) ^ 2) * ε ^ 2 +
        ((d : K) ^ 2 - 2 * (c : K) * (e : K)) * ε - (e : K) ^ 2 = 0 := by
      have hw2 : w ^ 2 = ε := hw
      have hw4 : w ^ 4 = ε ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw2]
      have hw6 : w ^ 6 = ε ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hw2]
      linear_combination hsq - hw6 - 2 * (d : K) * hw4 + (c : K) ^ 2 * hw4
        - (d : K) ^ 2 * hw2 + 2 * (c : K) * (e : K) * hw2
    push_cast
    linear_combination h1 - ε_eq
  have hpoly_zero :
      (C ((2 * d - c ^ 2 + 10 : ℤ) : ℚ) * X ^ 2 +
       C ((d ^ 2 - 2 * c * e - 7 : ℤ) : ℚ) * X +
       C ((1 - e ^ 2 : ℤ) : ℚ)) = 0 := by
    set R : Polynomial ℚ :=
      C ((2 * d - c ^ 2 + 10 : ℤ) : ℚ) * X ^ 2 +
      C ((d ^ 2 - 2 * c * e - 7 : ℤ) : ℚ) * X +
      C ((1 - e ^ 2 : ℤ) : ℚ)
    have hR_eval : Polynomial.aeval ε R = 0 := by
      simp only [R, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      exact hε_rel
    have hmin : minpoly ℚ ε = PQ :=
      (minpoly.eq_of_irreducible_of_monic PQ_irred aeval_ε_PQ PQ_monic).symm
    have hdvd : PQ ∣ R := by
      rw [← hmin]; exact minpoly.dvd ℚ ε hR_eval
    by_contra hR_ne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hR_ne
    have hR_deg : R.natDegree ≤ 2 := by
      unfold R; compute_degree!
    rw [PQ_natDegree] at hle
    omega
  have hc2 : (2 * d - c ^ 2 + 10 : ℤ) = 0 := by
    have h := congrArg (fun p => p.coeff 2) hpoly_zero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
    exact_mod_cast h
  have hc1 : (d ^ 2 - 2 * c * e - 7 : ℤ) = 0 := by
    have h := congrArg (fun p => p.coeff 1) hpoly_zero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
    exact_mod_cast h
  have hc0 : (1 - e ^ 2 : ℤ) = 0 := by
    have h := congrArg (fun p => p.coeff 0) hpoly_zero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
    norm_num at h
    exact_mod_cast h
  have he : e = 1 ∨ e = -1 := by
    have : (e - 1) * (e + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hmain : (c ^ 2 - 10) ^ 2 - 8 * c * e = 28 := by
    have h2d : 2 * d = c ^ 2 - 10 := by linarith
    nlinarith
  have hno : ∀ c0 e0 : ℤ, (e0 = 1 ∨ e0 = -1) → (c0 ^ 2 - 10) ^ 2 - 8 * c0 * e0 = 28 → False := by
    intro c0 e0 he0 hm
    by_cases hbig : c0 ≥ 5 ∨ c0 ≤ -5
    · have h25 : c0 ^ 2 ≥ 25 := by rcases hbig with h5 | h5 <;> nlinarith
      have h15 : (c0 ^ 2 - 10) ^ 2 ≥ 15 * (c0 ^ 2 - 10) := by nlinarith
      rcases hbig with h5 | h5 <;> rcases he0 with rfl | rfl <;> nlinarith
    · have hlo : -4 ≤ c0 := by omega
      have hhi : c0 ≤ 4 := by omega
      interval_cases c0 <;> rcases he0 with rfl | rfl <;> omega
  exact hno c e he hmain

private lemma vUnit_not_mem : vUnit ∉ OMA.S_mo_492198.muTimesUnits K L := by
  intro hv
  unfold OMA.S_mo_492198.muTimesUnits at hv
  rw [Subgroup.mem_sup] at hv
  rcases hv with ⟨ζ, hζ, u, hu, hmul⟩
  rw [CommGroup.mem_torsion] at hζ
  obtain ⟨m, hm_pos, hζm⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  rcases hu with ⟨w, rfl⟩
  set ζL : L := ((ζ : 𝓞 L) : L)
  set wK : K := ((w : 𝓞 K) : K)
  have hmul_L : ζL * algebraMap K L wK = v := by
    have h1 := congrArg (fun x : (𝓞 L)ˣ => ((x : 𝓞 L) : L)) hmul
    simp [vUnit] at h1
    change ζL * algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) (w : 𝓞 K)) = v at h1
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L] at h1
    exact h1
  have hwK_ne : wK ≠ 0 := by
    intro h0
    have h1 : (w : 𝓞 K) = 0 := Subtype.ext h0
    exact Units.ne_zero w h1
  have hsq : ζL ^ 2 * algebraMap K L (wK ^ 2) = algebraMap K L (-ε) := by
    calc ζL ^ 2 * algebraMap K L (wK ^ 2)
        = (ζL * algebraMap K L wK) ^ 2 := by rw [mul_pow, map_pow]
      _ = v ^ 2 := by rw [hmul_L]
      _ = -algebraMap K L ε := v_sq
      _ = algebraMap K L (-ε) := by rw [map_neg]
  set z : K := -ε / wK ^ 2
  have hz_map : algebraMap K L z = ζL ^ 2 := by
    have hw2_ne : algebraMap K L (wK ^ 2) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero 2 ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hwK_ne)
    apply mul_right_cancel₀ hw2_ne
    rw [← map_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hwK_ne), ← hsq]
  have hζL_pow : ζL ^ m = 1 := by
    have h1 := congrArg (fun x : (𝓞 L)ˣ => ((x : 𝓞 L) : L)) hζm
    simpa [ζL] using h1
  have hz_pow : z ^ m = 1 := by
    apply (algebraMap K L).injective
    rw [map_pow, hz_map, map_one, ← pow_mul, mul_comm, pow_mul, hζL_pow, one_pow]
  obtain ⟨σ, hσε⟩ := exists_real_embedding_K
  have hσz_pow : (σ z) ^ m = 1 := by
    rw [← map_pow, hz_pow, map_one]
  have hσz_abs : |σ z| = 1 := by
    have h1 : |σ z| ^ m = 1 ^ m := by
      rw [← abs_pow, hσz_pow, abs_one, one_pow]
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_one (Nat.ne_of_gt hm_pos)).mp h1
  have hσz : σ z = 1 ∨ σ z = -1 := (abs_eq (by norm_num)).mp hσz_abs
  have hz_pm : z = 1 ∨ z = -1 := by
    rcases hσz with h | h
    · left; exact σ.injective (by rw [h, map_one])
    · right; exact σ.injective (by rw [h, map_neg, map_one])
  rcases hz_pm with hz1 | hzm1
  · have hneg : -ε = wK ^ 2 := by
      have := (div_eq_one_iff_eq (pow_ne_zero 2 hwK_ne)).mp hz1
      exact this
    have hσ := congrArg σ hneg
    simp only [map_neg, map_pow] at hσ
    nlinarith [sq_nonneg (σ wK)]
  · have hpos : ε = wK ^ 2 := by
      have h1 : -ε = (-1) * wK ^ 2 := (div_eq_iff (pow_ne_zero 2 hwK_ne)).mp hzm1
      linear_combination -h1
    exact ε_not_sq ⟨wK, hpos.symm⟩

end MO492198Disproof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492198.main) := by
  intro hmain
  have hidx := hmain MO492198Disproof.K MO492198Disproof.L
    MO492198Disproof.K_isTotallyReal
    MO492198Disproof.L_isTotallyComplex
    MO492198Disproof.finrank_K_L
    MO492198Disproof.exists_unit_norm_neg_one
  have htop := Subgroup.index_eq_one.mp hidx
  exact MO492198Disproof.vUnit_not_mem (htop.symm ▸ Subgroup.mem_top _)
