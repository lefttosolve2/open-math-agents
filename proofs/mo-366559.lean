import OMAStatements.S_mo_366559
import Mathlib

namespace OMA.MO366559

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The rank-one operator `x ↦ ⟨u, x⟩ v`. -/
noncomputable def r1 (u v : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight v

lemma r1_apply (u v x : H) : r1 u v x = inner ℂ u x • v := by
  simp [r1]

/-- The weighted shift `e_n ↦ 2^{-n} e_{n+1}` relative to a Hilbert basis. -/
noncomputable def S (b : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  ∑' n : ℕ, ((1 / 2 : ℂ) ^ n) • r1 (b n) (b (n + 1))

lemma norm_term (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    ‖((1 / 2 : ℂ) ^ n) • r1 (b n) (b (n + 1))‖ = (1 / 2 : ℝ) ^ n := by
  rw [norm_smul, r1, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
    b.orthonormal.1, b.orthonormal.1]
  simp

lemma summable_S (b : HilbertBasis ℕ ℂ H) :
    Summable (fun n : ℕ => ((1 / 2 : ℂ) ^ n) • r1 (b n) (b (n + 1))) := by
  apply Summable.of_norm
  simp_rw [norm_term]
  exact summable_geometric_two

lemma hasSum_S_apply (b : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun n : ℕ => ((1 / 2 : ℂ) ^ n) • (inner ℂ (b n) x • b (n + 1))) (S b x) := by
  have h := (ContinuousLinearMap.apply ℂ H x).hasSum (summable_S b).hasSum
  simpa [S, r1_apply] using h

lemma compact_r1 (u v : H) : IsCompactOperator (r1 u v) := by
  have h : IsCompactOperator (innerSL ℂ u : H → ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have h2 := h.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ v)
  have he : (r1 u v : H → H) = (ContinuousLinearMap.toSpanSingleton ℂ v) ∘ (innerSL ℂ u) := by
    funext x
    simp [r1_apply]
  rw [he]
  exact h2

lemma compact_S (b : HilbertBasis ℕ ℂ H) : IsCompactOperator (S b) := by
  have h := (summable_S b).hasSum.tendsto_sum_nat
  refine isCompactOperator_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  have : (∑ n ∈ Finset.range s, ((1 / 2 : ℂ) ^ n) • r1 (b n) (b (n + 1))) ∈
      compactOperator (RingHom.id ℂ) H H :=
    Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (compact_r1 _ _))
  exact this

variable (b : HilbertBasis ℕ ℂ H)

lemma S_basis (n : ℕ) : S b (b n) = ((1 / 2 : ℂ) ^ n) • b (n + 1) := by
  have h := hasSum_S_apply b (b n)
  have h2 : HasSum (fun k : ℕ => ((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) (b n) • b (k + 1)))
      (((1 / 2 : ℂ) ^ n) • b (n + 1)) := by
    have := hasSum_single (f := fun k : ℕ => ((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) (b n) • b (k + 1)))
      n (fun k hk => by simp [b.orthonormal.2 hk])
    simpa [inner_self_eq_norm_sq_to_K, b.orthonormal.1] using this
  exact h.unique h2

lemma inner_S_zero (x : H) : inner ℂ (b 0) (S b x) = 0 := by
  have h := (innerSL ℂ (b 0)).hasSum (hasSum_S_apply b x)
  have h2 : HasSum (fun k : ℕ => innerSL ℂ (b 0)
      (((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) x • b (k + 1)))) 0 := by
    have : (fun k : ℕ => innerSL ℂ (b 0)
        (((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) x • b (k + 1)))) = fun _ => 0 := by
      funext k
      simp [inner_smul_right, b.orthonormal.2 (show (0 : ℕ) ≠ k + 1 by omega)]
    rw [this]
    exact hasSum_zero
  simpa using h.unique h2

lemma inner_S_succ (m : ℕ) (x : H) :
    inner ℂ (b (m + 1)) (S b x) = (1 / 2 : ℂ) ^ m * inner ℂ (b m) x := by
  have h := (innerSL ℂ (b (m + 1))).hasSum (hasSum_S_apply b x)
  have h2 : HasSum (fun k : ℕ => innerSL ℂ (b (m + 1))
      (((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) x • b (k + 1))))
      ((1 / 2 : ℂ) ^ m * inner ℂ (b m) x) := by
    have := hasSum_single (f := fun k : ℕ => innerSL ℂ (b (m + 1))
      (((1 / 2 : ℂ) ^ k) • (inner ℂ (b k) x • b (k + 1)))) m (fun k hk => by
        simp [inner_smul_right, b.orthonormal.2 (show m + 1 ≠ k + 1 by omega)])
    simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1] using this
  simpa using h.unique h2

lemma rel_zero (A : H →L[ℂ] H) (hc : A * S b = S b * A) (n : ℕ) :
    inner ℂ (b 0) (A (b (n + 1))) = 0 := by
  have h := congrArg (fun F : H →L[ℂ] H => inner ℂ (b 0) (F (b n))) hc
  simp only [mul_apply_eq_comp, S_basis, map_smul, inner_smul_right,
    inner_S_zero] at h
  have hw : ((1 / 2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h).resolve_left hw

lemma rel_succ (A : H →L[ℂ] H) (hc : A * S b = S b * A) (m n : ℕ) :
    (1 / 2 : ℂ) ^ n * inner ℂ (b (m + 1)) (A (b (n + 1)))
      = (1 / 2 : ℂ) ^ m * inner ℂ (b m) (A (b n)) := by
  have h := congrArg (fun F : H →L[ℂ] H => inner ℂ (b (m + 1)) (F (b n))) hc
  simpa only [mul_apply_eq_comp, S_basis, map_smul, inner_smul_right,
    inner_S_succ] using h

lemma upper_zero (A : H →L[ℂ] H) (hc : A * S b = S b * A) :
    ∀ m n : ℕ, m < n → inner ℂ (b m) (A (b n)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact rel_zero b A hc k
  | succ m ih =>
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := rel_succ b A hc m k
    rw [ih k (by omega), mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

lemma diag_const (A : H →L[ℂ] H) (hc : A * S b = S b * A) :
    ∀ n : ℕ, inner ℂ (b n) (A (b n)) = inner ℂ (b 0) (A (b 0)) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := rel_succ b A hc n n
    rw [← ih]
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

lemma prod_formula (A : H →L[ℂ] H) (hid : A * A = A) (m n : ℕ) :
    inner ℂ (b m) (A (b n))
      = ∑' j : ℕ, inner ℂ (b m) (A (b j)) * inner ℂ (b j) (A (b n)) := by
  have h := b.tsum_inner_mul_inner (ContinuousLinearMap.adjoint A (b m)) (A (b n))
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  rw [h, ← mul_apply_eq_comp, hid]

lemma diag_idem (A : H →L[ℂ] H) (hc : A * S b = S b * A) (hid : A * A = A) :
    inner ℂ (b 0) (A (b 0)) * inner ℂ (b 0) (A (b 0)) = inner ℂ (b 0) (A (b 0)) := by
  have h := prod_formula b A hid 0 0
  rw [tsum_eq_single 0 (fun j hj => by
    rw [upper_zero b A hc 0 j (by omega), zero_mul])] at h
  exact h.symm

lemma strict_zero (A : H →L[ℂ] H) (hc : A * S b = S b * A) (hid : A * A = A)
    (h0 : inner ℂ (b 0) (A (b 0)) = 0) :
    ∀ k m n : ℕ, m < n + k → inner ℂ (b m) (A (b n)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro m n h
    exact upper_zero b A hc m n (by omega)
  | succ k ih =>
    intro m n h
    rw [prod_formula b A hid m n]
    have hz : ∀ j : ℕ, inner ℂ (b m) (A (b j)) * inner ℂ (b j) (A (b n)) = 0 := by
      intro j
      rcases Nat.lt_or_ge n j with hj | hj
      · rw [ih m j (by omega), zero_mul]
      · rcases Nat.lt_or_eq_of_le hj with hj | hj
        · rw [upper_zero b A hc j n hj, mul_zero]
        · subst hj
          rw [diag_const b A hc j, h0, mul_zero]
    simp [hz]

lemma eq_zero_of (A : H →L[ℂ] H) (hc : A * S b = S b * A) (hid : A * A = A)
    (h0 : inner ℂ (b 0) (A (b 0)) = 0) : A = 0 := by
  have hz : ∀ m n : ℕ, inner ℂ (b m) (A (b n)) = 0 := fun m n =>
    strict_zero b A hc hid h0 (m + 1) m n (by omega)
  have hadj : ∀ m : ℕ, ContinuousLinearMap.adjoint A (b m) = 0 := by
    intro m
    apply b.repr.injective
    ext n
    rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    simp [inner_eq_zero_symm.mp (hz m n)]
  ext x
  apply b.repr.injective
  ext m
  rw [b.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left, hadj]
  simp

lemma strongly_irreducible (A : H →L[ℂ] H) (hc : A * S b = S b * A) (hid : A * A = A) :
    A = 0 ∨ A = 1 := by
  have h := diag_idem b A hc hid
  have hc01 : inner ℂ (b 0) (A (b 0)) = 0 ∨ inner ℂ (b 0) (A (b 0)) = 1 := by
    have h' : inner ℂ (b 0) (A (b 0)) * (inner ℂ (b 0) (A (b 0)) - 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; exact h1
    · right; linear_combination h1
  rcases hc01 with h0 | h1
  · left; exact eq_zero_of b A hc hid h0
  · right
    have hB : (1 - A) = 0 := by
      refine eq_zero_of b (1 - A) ?_ ?_ ?_
      · rw [sub_mul, mul_sub, hc, one_mul, mul_one]
      · simp [sub_mul, mul_sub, hid]
      · simp [inner_sub_right, h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    exact (sub_eq_zero.mp hB).symm

lemma P0_idem : IsIdempotentElem (r1 (b 0) (b 0)) := by
  show r1 (b 0) (b 0) * r1 (b 0) (b 0) = r1 (b 0) (b 0)
  ext x
  simp [r1_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]

lemma inj_of_isUnit (F : H →L[ℂ] H) (hF : IsUnit F) : Function.Injective F := by
  obtain ⟨u, rfl⟩ := hF
  intro x y hxy
  have h := congrArg (fun z => (↑u⁻¹ : H →L[ℂ] H) z) hxy
  simpa [← mul_apply_eq_comp] using h

lemma zero_mem : (0 : ℂ) ∈ spectrum ℂ (r1 (b 0) (b 0)) := by
  rw [spectrum.zero_mem_iff]
  intro hu
  have h1 : r1 (b 0) (b 0) (b 1) = r1 (b 0) (b 0) 0 := by
    simp [r1_apply, b.orthonormal.2 (show (0 : ℕ) ≠ 1 by omega)]
  have h2 := inj_of_isUnit _ hu h1
  have hn := b.orthonormal.1 1
  rw [h2, norm_zero] at hn
  exact zero_ne_one hn

lemma one_mem : (1 : ℂ) ∈ spectrum ℂ (r1 (b 0) (b 0)) := by
  rw [spectrum.mem_iff]
  intro hu
  have h1 : (algebraMap ℂ (H →L[ℂ] H) 1 - r1 (b 0) (b 0)) (b 0)
      = (algebraMap ℂ (H →L[ℂ] H) 1 - r1 (b 0) (b 0)) 0 := by
    simp [r1_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
  have h2 := inj_of_isUnit _ hu h1
  have hn := b.orthonormal.1 0
  rw [h2, norm_zero] at hn
  exact zero_ne_one hn

lemma not_conn : ¬ IsConnected (spectrum ℂ (r1 (b 0) (b 0))) := by
  intro hconn
  have hsub := (P0_idem b).spectrum_subset ℂ
  have himg : IsPreconnected (Complex.re '' spectrum ℂ (r1 (b 0) (b 0))) :=
    hconn.isPreconnected.image _ Complex.continuous_re.continuousOn
  have h0 : (0 : ℝ) ∈ Complex.re '' spectrum ℂ (r1 (b 0) (b 0)) := ⟨0, zero_mem b, rfl⟩
  have h1 : (1 : ℝ) ∈ Complex.re '' spectrum ℂ (r1 (b 0) (b 0)) := ⟨1, one_mem b, rfl⟩
  have h2 := himg.Icc_subset h0 h1 (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  obtain ⟨z, hz, hre⟩ := h2
  rcases hsub hz with rfl | rfl <;> norm_num at hre

lemma sep (b : HilbertBasis ℕ ℂ H) : TopologicalSpace.SeparableSpace H := by
  have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have h2 := h1.span (R := ℂ)
  have h3 := h2.closure
  have h4 : closure (Submodule.span ℂ (Set.range b) : Set H) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  rw [h4] at h3
  exact TopologicalSpace.isSeparable_univ_iff.mp h3

lemma notfin (b : HilbertBasis ℕ ℂ H) : ¬ FiniteDimensional ℂ H := by
  intro hf
  have h1 := b.orthonormal.linearIndependent
  have h2 := h1.finite_of_isNoetherian
  exact not_finite ℕ

lemma counter (b : HilbertBasis ℕ ℂ H) : ¬ (∀ T : H →L[ℂ] H, ¬ IsConnected (spectrum ℂ T) →
    ∀ K : H →L[ℂ] H, IsCompactOperator K →
    ∃ P : H →L[ℂ] H, P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ P * (T + K) = (T + K) * P) := by
  intro h
  have hK : IsCompactOperator (S b - r1 (b 0) (b 0)) := by
    have := (compact_S b).sub (compact_r1 (b 0) (b 0))
    simpa using this
  obtain ⟨P, hP, hP0, hP1, hPc⟩ := h (r1 (b 0) (b 0)) (not_conn b) (S b - r1 (b 0) (b 0)) hK
  rw [add_sub_cancel] at hPc
  rcases strongly_irreducible b P hPc hP with h | h
  · exact hP0 h
  · exact hP1 h

end OMA.MO366559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366559.main) := by
  intro h
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℂ) 2) := OMA.MO366559.sep b
  exact OMA.MO366559.counter b (h (lp (fun _ : ℕ => ℂ) 2) (OMA.MO366559.notfin b))
