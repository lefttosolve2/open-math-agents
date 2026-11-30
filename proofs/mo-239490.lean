import OMAStatements.S_mo_239490

-- Problem: mo-239490: Primitive element for a number field, and ramification (disproof)
-- Upstream: formal-conjectures statements/mo-239490.lean:0 (declaration OMA.S_mo_239490.main)
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Dedekind's cubic field refutes the statement with p = 2 (the example of K. Conrad's comment on the source page).
K = Q(alpha), alpha^3 = alpha^2 + 2 alpha + 8, beta = (alpha^2 + alpha)/2. The trace matrix of (1, alpha, beta) has
determinant -503. With P the integer coordinate matrix in an integral basis this is det(P)^2 * discr K, so discr K is odd
and det P is a unit: (1, alpha, beta) is an integral basis. For theta = a + b alpha + c beta the discriminant of
(1, theta, theta^2) is -503 (2 b^3 + 5 b^2 c + 3 b c^2 - 2 c^3)^2, and that form is even because b c (b + c) is even.
-/

namespace Ded
open Polynomial Matrix NumberField

lemma int_root (g : ℤ[X]) (hg : g.Monic) (hd : g.natDegree = 3) (hr : ∀ n : ℤ, g.eval n ≠ 0) :
    Irreducible (g.map (algebraMap ℤ ℚ)) := by
  have hm : (g.map (algebraMap ℤ ℚ)).Monic := hg.map _
  have hd' : (g.map (algebraMap ℤ ℚ)).natDegree = 3 := by rw [hg.natDegree_map, hd]
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [mem_roots hm.ne_zero, IsRoot.def, eval_map_algebraMap] at hx
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic hg hx
  rw [← hn, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℤ ℚ).injective_int] at hx
  exact hr n (by simpa using hx)

noncomputable def g1 : ℤ[X] := X ^ 3 - X ^ 2 - 2 * X - 8
noncomputable def g2 : ℤ[X] := X ^ 3 - 5 * X ^ 2 - 12 * X - 64

lemma g1_monic : g1.Monic := by unfold g1; monicity!
lemma g2_monic : g2.Monic := by unfold g2; monicity!
lemma g1_deg : g1.natDegree = 3 := by unfold g1; compute_degree!
lemma g2_deg : g2.natDegree = 3 := by unfold g2; compute_degree!

lemma g1_irr : Irreducible (g1.map (algebraMap ℤ ℚ)) := by
  refine int_root g1 g1_monic g1_deg fun n h => ?_
  simp [g1] at h
  have h1 : n < 5 := by nlinarith [sq_nonneg (n - 2), sq_nonneg n]
  have h2 : -5 < n := by nlinarith [sq_nonneg (n + 2), sq_nonneg n]
  interval_cases n <;> omega

lemma g2_irr : Irreducible (g2.map (algebraMap ℤ ℚ)) := by
  refine int_root g2 g2_monic g2_deg fun n h => ?_
  simp [g2] at h
  have h1 : n < 10 := by nlinarith [sq_nonneg (n - 2), sq_nonneg n]
  have h2 : -10 < n := by nlinarith [sq_nonneg (n + 2), sq_nonneg n]
  interval_cases n <;> omega

lemma exists_K : ∃ (K : Type) (_ : Field K) (_ : CharZero K), Module.finrank ℚ K = 3 ∧
    ∃ α : K, α ^ 3 = α ^ 2 + 2 * α + 8 := by
  have hi : Fact (Irreducible (g1.map (algebraMap ℤ ℚ))) := ⟨g1_irr⟩
  set f : ℚ[X] := g1.map (algebraMap ℤ ℚ) with hf
  have hm : f.Monic := g1_monic.map _
  have hd : f.natDegree = 3 := by rw [hf, g1_monic.natDegree_map, g1_deg]
  have hch : CharZero (AdjoinRoot f) := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f)).injective
  refine ⟨AdjoinRoot f, inferInstance, hch, ?_, AdjoinRoot.root f, ?_⟩
  · have h := (AdjoinRoot.powerBasis hm.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim, hd] at h
    convert! h
  · have hfe : (X ^ 3 - X ^ 2 - 2 * X - 8 : ℚ[X]) = f := by simp [hf, g1]
    have h : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (X ^ 3 - X ^ 2 - 2 * X - 8 : ℚ[X]) = 0 := by
      rw [hfe]; exact AdjoinRoot.eval₂_root f
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] at h
    linear_combination h

variable {K : Type} [Field K] [NumberField K]

lemma tr3 (h3 : Module.finrank ℚ K = 3) (g : ℤ[X]) (hg : g.Monic) (hd : g.natDegree = 3)
    (hi : Irreducible (g.map (algebraMap ℤ ℚ))) (x : K) (hx : aeval x g = 0) :
    Algebra.trace ℚ K x = -(g.coeff 2 : ℚ) := by
  have hmin : minpoly ℚ x = g.map (algebraMap ℤ ℚ) := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hi (by rw [aeval_map_algebraMap]; exact hx) (hg.map _)
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hf : Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hg.natDegree_map, hd]
  have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {x}) K
  rw [hf, h3] at hmul
  have h1 : Module.finrank (IntermediateField.adjoin ℚ {x}) K = 1 := by omega
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, h1, hmin, Nat.cast_one, one_mul, nextCoeff_of_natDegree_pos (by rw [hg.natDegree_map, hd]; norm_num),
    hg.natDegree_map, hd, coeff_map]
  rfl

end Ded

namespace Ded
open Polynomial Matrix NumberField

variable {K : Type} [Field K] [NumberField K]

theorem bad (h3 : Module.finrank ℚ K = 3) (α : K) (hα : α ^ 3 = α ^ 2 + 2 * α + 8) :
    (¬ (2 : ℤ) ∣ discr K) ∧ ∀ θ : 𝓞 K, (2 : ℤ) ∣ Algebra.discr ℤ (fun i : Fin 3 => θ ^ (i : ℕ)) := by
  classical
  have t0 : Algebra.trace ℚ K 1 = 3 := by
    have := Algebra.trace_algebraMap (R := ℚ) (S := K) 1
    rw [map_one, h3] at this
    simpa using this
  have t1 : Algebra.trace ℚ K α = 1 := by
    have := tr3 h3 g1 g1_monic g1_deg g1_irr α (by
      simp only [g1, map_sub, map_mul, map_pow, aeval_X, map_ofNat]; linear_combination hα)
    rw [this]
    have : g1.coeff 2 = -1 := by unfold g1; simp [coeff_X, coeff_ofNat_succ]
    rw [this]; norm_num
  have t2 : Algebra.trace ℚ K (α ^ 2) = 5 := by
    have := tr3 h3 g2 g2_monic g2_deg g2_irr (α ^ 2) (by
      simp only [g2, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination (α ^ 3 + α ^ 2 - 2 * α + 8) * hα)
    rw [this]
    have : g2.coeff 2 = -5 := by unfold g2; simp [coeff_X, coeff_ofNat_succ]
    rw [this]; norm_num
  set β : K := (α ^ 2 + α) / 2 with hβ
  have hαi : IsIntegral ℤ α := ⟨g1, g1_monic, by
    rw [← aeval_def]
    simp only [g1, map_sub, map_mul, map_pow, aeval_X, map_ofNat]; linear_combination hα⟩
  have hβi : IsIntegral ℤ β := by
    refine ⟨X ^ 3 - 3 * X ^ 2 - 10 * X - 8, by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, hβ]
    linear_combination ((α ^ 3 + 4 * α ^ 2 + 3 * α + 8) / 8) * hα
  set A : 𝓞 K := ⟨α, hαi⟩ with hA
  set B : 𝓞 K := ⟨β, hβi⟩ with hB
  have inj : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  have cA : algebraMap (𝓞 K) K A = α := rfl
  have cB : algebraMap (𝓞 K) K B = β := rfl
  have hAA : A * A = -A + 2 * B := by
    apply inj; simp only [map_mul, map_add, map_neg, map_ofNat, cA, cB, hβ]; ring
  have hAB : A * B = 4 + 2 * B := by
    apply inj; simp only [map_mul, map_add, map_ofNat, cA, cB, hβ]; linear_combination (1 / 2 : K) * hα
  have hBB : B * B = 6 + 2 * A + 3 * B := by
    apply inj; simp only [map_mul, map_add, map_ofNat, cA, cB, hβ]
    linear_combination ((α + 3) / 4) * hα
  have trZ : ∀ x : 𝓞 K, ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℚ) = Algebra.trace ℚ K (algebraMap (𝓞 K) K x) := fun x => Algebra.coe_trace_int x
  have tb : Algebra.trace ℚ K β = 3 := by
    have : β = (1 / 2 : ℚ) • (α ^ 2 + α) := by rw [hβ, Algebra.smul_def]; simp; ring
    rw [this, map_smul, map_add, t1, t2]; norm_num
  have T1 : Algebra.trace ℤ (𝓞 K) 1 = 3 := by
    have := trZ 1; rw [map_one (algebraMap (𝓞 K) K), t0] at this; exact_mod_cast this
  have TA : Algebra.trace ℤ (𝓞 K) A = 1 := by
    have := trZ A; rw [cA, t1] at this; exact_mod_cast this
  have TB : Algebra.trace ℤ (𝓞 K) B = 3 := by
    have := trZ B; rw [cB, tb] at this; exact_mod_cast this
  have Tn : ∀ n : ℤ, Algebra.trace ℤ (𝓞 K) (n : 𝓞 K) = n * 3 := by
    intro n
    have : (n : 𝓞 K) = n • (1 : 𝓞 K) := by simp
    rw [this, map_smul, T1, smul_eq_mul]
  have Tlin : ∀ a b c : ℤ, Algebra.trace ℤ (𝓞 K) ((a : 𝓞 K) + b * A + c * B) = 3 * a + b + 3 * c := by
    intro a b c
    have e1 : (b : 𝓞 K) * A = b • A := by simp
    have e2 : (c : 𝓞 K) * B = c • B := by simp
    rw [map_add, map_add, Tn, e1, e2, map_smul, map_smul, TA, TB, smul_eq_mul, smul_eq_mul]; ring
  have TAA : Algebra.trace ℤ (𝓞 K) (A * A) = 5 := by
    have := Tlin 0 (-1) 2
    have e : A * A = ((0 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * A + ((2 : ℤ) : 𝓞 K) * B := by rw [hAA]; push_cast; ring
    rw [e, this]; norm_num
  have TAB : Algebra.trace ℤ (𝓞 K) (A * B) = 18 := by
    have := Tlin 4 0 2
    have e : A * B = ((4 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * A + ((2 : ℤ) : 𝓞 K) * B := by rw [hAB]; push_cast; ring
    rw [e, this]; norm_num
  have TBB : Algebra.trace ℤ (𝓞 K) (B * B) = 29 := by
    have := Tlin 6 2 3
    have e : B * B = ((6 : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * A + ((3 : ℤ) : 𝓞 K) * B := by rw [hBB]; push_cast; ring
    rw [e, this]; norm_num
  have TBA : Algebra.trace ℤ (𝓞 K) (B * A) = 18 := by rw [mul_comm, TAB]
  set e : Fin 3 → 𝓞 K := ![1, A, B] with he
  have hdisc : Algebra.discr ℤ e = -503 := by
    rw [Algebra.discr_def]
    have hM : Algebra.traceMatrix ℤ e = !![3, 1, 3; 1, 5, 18; 3, 18, 29] := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      fin_cases i <;> fin_cases j <;> simp [he, T1, TA, TB, TAA, TAB, TBB, TBA]
    rw [hM, det_fin_three]
    simp
  -- integral basis
  set ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card ι = 3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, h3]
  set w : Module.Basis (Fin 3) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)
  have hw : Algebra.discr ℤ w = discr K := NumberField.discr_eq_discr K w
  set P := w.toMatrix e with hP
  have hPe : w ᵥ* P.map (algebraMap ℤ (𝓞 K)) = e := by
    rw [hP, Module.Basis.toMatrix_map_vecMul]
  have hrel : P.det ^ 2 * discr K = -503 := by
    rw [← hw, ← Algebra.discr_of_matrix_vecMul, hPe, hdisc]
  have hodd : ¬ (2 : ℤ) ∣ discr K := by
    intro h
    have : (2 : ℤ) ∣ -503 := hrel ▸ h.mul_left _
    omega
  refine ⟨hodd, fun θ => ?_⟩
  have hdet : IsUnit P.det := by
    have h503 : Prime (503 : ℤ) := by
      rw [Int.prime_iff_natAbs_prime]; norm_num
    have hd : P.det ^ 2 ∣ 503 := ⟨-discr K, by linear_combination hrel⟩
    by_contra hu
    have h1 : P.det ∣ 503 := (dvd_pow_self _ two_ne_zero).trans hd
    have hass : Associated 503 P.det := (h503.irreducible.dvd_iff.1 h1).resolve_left hu
    have h2 : (503 : ℤ) ^ 2 ∣ 503 := (hass.pow_pow.dvd).trans hd
    norm_num at h2
  set v : Fin 3 → ℤ := P⁻¹ *ᵥ (w.repr θ) with hv
  have hθ : θ = (v 0 : 𝓞 K) + v 1 * A + v 2 * B := by
    have e1 : ∑ j, v j • e j = θ := by
      have e2 : ∀ j, e j = ∑ i, P i j • w i := fun j => (w.sum_toMatrix_smul_self e j).symm
      have e3 : P *ᵥ v = w.repr θ := by
        rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
      calc ∑ j, v j • e j = ∑ i, (P *ᵥ v) i • w i := by
            simp only [e2, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
        _ = ∑ i, w.repr θ i • w i := by rw [e3]
        _ = θ := w.sum_repr θ
    rw [← e1, Fin.sum_univ_three]
    simp [he]
  obtain ⟨a, b, c, hθ2⟩ : ∃ a b c : ℤ, θ = (a : 𝓞 K) + b * A + c * B := ⟨_, _, _, hθ⟩
  set M : Matrix (Fin 3) (Fin 3) ℤ := !![1, a, a ^ 2 + 8 * b * c + 6 * c ^ 2; 0, b, 2 * a * b - b ^ 2 + 2 * c ^ 2;
    0, c, 2 * a * c + 2 * b ^ 2 + 4 * b * c + 3 * c ^ 2] with hM
  have hsq : θ ^ 2 = ((a ^ 2 + 8 * b * c + 6 * c ^ 2 : ℤ) : 𝓞 K) + ((2 * a * b - b ^ 2 + 2 * c ^ 2 : ℤ) : 𝓞 K) * A +
      ((2 * a * c + 2 * b ^ 2 + 4 * b * c + 3 * c ^ 2 : ℤ) : 𝓞 K) * B := by
    rw [hθ2]; push_cast
    linear_combination (b : 𝓞 K) ^ 2 * hAA + 2 * (b : 𝓞 K) * c * hAB + (c : 𝓞 K) ^ 2 * hBB
  have hfam : (fun i : Fin 3 => θ ^ (i : ℕ)) = e ᵥ* M.map (algebraMap ℤ (𝓞 K)) := by
    ext1 i
    simp only [vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases i
    · simp [he, hM]
    · simp [he, hM, hθ2]; ring
    · have : θ ^ ((⟨2, by norm_num⟩ : Fin 3) : ℕ) = θ ^ 2 := rfl
      simp only [hsq]
      simp [he, hM]; ring
  rw [hfam, Algebra.discr_of_matrix_vecMul, hdisc]
  apply Dvd.dvd.mul_right
  apply dvd_pow _ two_ne_zero
  have hMd : M.det = 2 * b ^ 3 + 5 * b ^ 2 * c + 3 * b * c ^ 2 - 2 * c ^ 3 := by
    rw [hM, det_fin_three]
    simp
    ring
  have key : (2 : ℤ) ∣ b * c * (b + c) := by
    rcases Int.even_or_odd b with h | h
    · exact (h.two_dvd.mul_right _).mul_right _
    · rcases Int.even_or_odd c with h2 | h2
      · exact (h2.two_dvd.mul_left _).mul_right _
      · exact (h.add_odd h2).two_dvd.mul_left _
  obtain ⟨k, hk⟩ := key
  rw [hMd]
  exact ⟨k + b ^ 3 + 2 * b ^ 2 * c + b * c ^ 2 - c ^ 3, by linear_combination hk⟩

end Ded

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239490.main) := by
  intro h
  obtain ⟨K, _, _, h3, α, hα⟩ := Ded.exists_K
  have hf : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [h3]; norm_num)
  have hK : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hf }
  obtain ⟨hodd, hall⟩ := Ded.bad h3 α hα
  obtain ⟨θ, -, hθ⟩ := h K 2 Nat.prime_two (by exact_mod_cast hodd)
  apply hθ
  have : ∀ n : ℕ, n = 3 → (2 : ℤ) ∣ Algebra.discr ℤ (fun i : Fin n => θ ^ (i : ℕ)) := by
    rintro n rfl; exact hall θ
  exact_mod_cast this _ h3
