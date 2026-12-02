import OMAStatements.S_mo_239490
import Mathlib

namespace OMA.W251B

open Polynomial NumberField Matrix

noncomputable def fZ : ℤ[X] := X ^ 3 - X ^ 2 - 2 * X - 8

noncomputable def f : ℚ[X] := X ^ 3 - X ^ 2 - 2 * X - 8

lemma fZ_monic : fZ.Monic := by unfold fZ; monicity!

lemma fZ_map : fZ.map (algebraMap ℤ ℚ) = f := by
  simp [fZ, f]

lemma fZ_irr : Irreducible fZ := by
  apply fZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3))
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (fZ.map (Int.castRingHom (ZMod 3))).natDegree = 3 := by
      unfold fZ; simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_ofNat]
      compute_degree!
    rw [this]; decide
  · intro x
    unfold fZ
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_ofNat, IsRoot, eval_sub, eval_pow, eval_mul, eval_X,
        eval_ofNat]
    fin_cases x <;> decide

lemma f_irr : Irreducible f := by
  rw [← fZ_map]
  exact (fZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 fZ_irr

instance factIrr : Fact (Irreducible f) := ⟨f_irr⟩

abbrev K := AdjoinRoot f

lemma f_ne : f ≠ 0 := f_irr.ne_zero

lemma f_deg : f.natDegree = 3 := by unfold f; compute_degree!

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis f_ne

instance : FiniteDimensional ℚ K := pb.finite

instance : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := inferInstance

lemma fin3 : Module.finrank ℚ K = 3 := by
  rw [pb.finrank]; exact f_deg

noncomputable def α : K := AdjoinRoot.root f

lemma hα : α ^ 3 - α ^ 2 - 2 * α - 8 = 0 := by
  have h0 : aeval α f = 0 := by
    rw [α]; exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  have h1 : aeval α (X ^ 3 - X ^ 2 - 2 * X - 8 : ℚ[X]) = 0 := h0
  simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat] at h1
  exact h1

noncomputable def b3 : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr f_deg)

lemma b3_apply (i : Fin 3) : b3 i = α ^ (i : ℕ) := by
  simp [b3, pb, α, PowerBasis.coe_basis]; rfl

lemma rep (c0 c1 c2 : ℚ) : b3.repr (algebraMap ℚ K c0 + algebraMap ℚ K c1 * α
    + algebraMap ℚ K c2 * α ^ 2) = ![c0, c1, c2] := by
  have : algebraMap ℚ K c0 + algebraMap ℚ K c1 * α + algebraMap ℚ K c2 * α ^ 2
      = ∑ i, (![c0, c1, c2] : Fin 3 → ℚ) i • b3 i := by
    simp [Fin.sum_univ_three, b3_apply, Algebra.smul_def]
  rw [this, b3.repr_sum_self]

lemma tr_eq (x : K) : Algebra.trace ℚ K x = ∑ i, b3.repr (x * b3 i) i := by
  rw [Algebra.trace_eq_matrix_trace b3, Matrix.trace]
  simp [Algebra.leftMulMatrix_eq_repr_mul]

lemma tr_a : Algebra.trace ℚ K α = 1 := by
  rw [tr_eq, Fin.sum_univ_three, b3_apply, b3_apply, b3_apply]
  have e0 : α * α ^ ((0 : Fin 3) : ℕ) = algebraMap ℚ K 0 + algebraMap ℚ K 1 * α
      + algebraMap ℚ K 0 * α ^ 2 := by simp
  have e1 : α * α ^ ((1 : Fin 3) : ℕ) = algebraMap ℚ K 0 + algebraMap ℚ K 0 * α
      + algebraMap ℚ K 1 * α ^ 2 := by simp; ring
  have e2 : α * α ^ ((2 : Fin 3) : ℕ) = algebraMap ℚ K 8 + algebraMap ℚ K 2 * α
      + algebraMap ℚ K 1 * α ^ 2 := by
    simp; linear_combination hα
  rw [e0, e1, e2, rep, rep, rep]
  simp

lemma tr_a2 : Algebra.trace ℚ K (α ^ 2) = 5 := by
  rw [tr_eq, Fin.sum_univ_three, b3_apply, b3_apply, b3_apply]
  have e0 : α ^ 2 * α ^ ((0 : Fin 3) : ℕ) = algebraMap ℚ K 0 + algebraMap ℚ K 0 * α
      + algebraMap ℚ K 1 * α ^ 2 := by simp
  have e1 : α ^ 2 * α ^ ((1 : Fin 3) : ℕ) = algebraMap ℚ K 8 + algebraMap ℚ K 2 * α
      + algebraMap ℚ K 1 * α ^ 2 := by simp; linear_combination hα
  have e2 : α ^ 2 * α ^ ((2 : Fin 3) : ℕ) = algebraMap ℚ K 8 + algebraMap ℚ K 10 * α
      + algebraMap ℚ K 3 * α ^ 2 := by
    simp; linear_combination (α + 1) * hα
  rw [e0, e1, e2, rep, rep, rep]
  simp
  norm_num

lemma tr_gen (a b c : ℚ) : Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * α
    + algebraMap ℚ K c * α ^ 2) = 3 * a + b + 5 * c := by
  rw [map_add, map_add, ← Algebra.smul_def, ← Algebra.smul_def, LinearMap.map_smul,
    LinearMap.map_smul, Algebra.trace_algebraMap, fin3, tr_a, tr_a2]
  simp; ring

noncomputable def γ : K := (α ^ 2 + α) / 2

lemma α_int : IsIntegral ℤ α := by
  refine ⟨fZ, fZ_monic, ?_⟩
  simp [fZ]; linear_combination hα

noncomputable def gZ : ℤ[X] := X ^ 3 - 3 * X ^ 2 - 10 * X - 8

lemma γ_int : IsIntegral ℤ γ := by
  refine ⟨gZ, by unfold gZ; monicity!, ?_⟩
  simp [gZ, γ]
  linear_combination (α ^ 3 / 8 + α ^ 2 / 2 + 3 * α / 8 + 1) * hα

noncomputable def AI : 𝓞 K := ⟨α, α_int⟩
noncomputable def GI : 𝓞 K := ⟨γ, γ_int⟩

lemma AI_coe : ((AI : 𝓞 K) : K) = α := rfl
lemma GI_coe : ((GI : 𝓞 K) : K) = γ := rfl

noncomputable def v : Fin 3 → 𝓞 K := ![1, AI, GI]

lemma htr (x : 𝓞 K) (q : ℤ) (h : Algebra.trace ℚ K (x : K) = q) :
    Algebra.trace ℤ (𝓞 K) x = q := by
  have := Algebra.coe_trace_int x
  rw [h] at this
  exact_mod_cast this

lemma discr_v : Algebra.discr ℤ v = -503 := by
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
  have t1 : Algebra.trace ℤ (𝓞 K) 1 = 3 := htr _ _ (by
    have := tr_gen 1 0 0; simp at this; simpa using this)
  have t2 : Algebra.trace ℤ (𝓞 K) AI = 1 := htr _ _ (by
    have := tr_gen 0 1 0; simp at this; simpa [AI_coe] using this)
  have t3 : Algebra.trace ℤ (𝓞 K) GI = 3 := htr _ _ (by
    have := tr_gen 0 (1/2) (1/2)
    have e : γ = algebraMap ℚ K 0 + algebraMap ℚ K (1/2) * α + algebraMap ℚ K (1/2) * α ^ 2 := by
      simp [γ]; ring
    rw [GI_coe, e, this]; norm_num)
  have t4 : Algebra.trace ℤ (𝓞 K) (AI * AI) = 5 := htr _ _ (by
    have := tr_gen 0 0 1
    have e : ((AI * AI : 𝓞 K) : K) = algebraMap ℚ K 0 + algebraMap ℚ K 0 * α + algebraMap ℚ K 1 * α ^ 2 := by
      push_cast [AI_coe]; simp; ring
    rw [e, this]; norm_num)
  have t5 : Algebra.trace ℤ (𝓞 K) (AI * GI) = 18 := htr _ _ (by
    have := tr_gen 4 1 1
    have e : ((AI * GI : 𝓞 K) : K) = algebraMap ℚ K 4 + algebraMap ℚ K 1 * α + algebraMap ℚ K 1 * α ^ 2 := by
      push_cast [AI_coe, GI_coe]; simp [γ]; linear_combination (1/2 : K) * hα
    rw [e, this]; norm_num)
  have t6 : Algebra.trace ℤ (𝓞 K) (GI * GI) = 29 := htr _ _ (by
    have := tr_gen 6 (7/2) (3/2)
    have e : ((GI * GI : 𝓞 K) : K) = algebraMap ℚ K 6 + algebraMap ℚ K (7/2) * α + algebraMap ℚ K (3/2) * α ^ 2 := by
      push_cast [GI_coe]; simp [γ]; linear_combination (α / 4 + 3 / 4) * hα
    rw [e, this]; norm_num)
  rw [mul_comm GI AI, t1, t2, t3, t4, t5, t6]
  norm_num

lemma arith (d k : ℤ) (h : d ^ 2 * k = -503) : IsUnit d ∧ ¬ (2 : ℤ) ∣ k := by
  have h1 : d.natAbs ^ 2 * k.natAbs = 503 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hp : Nat.Prime 503 := by norm_num
  have hd : d.natAbs ^ 2 ∣ 503 := Dvd.intro _ h1
  rcases hp.eq_one_or_self_of_dvd _ hd with e | e
  · have hd1 : d.natAbs = 1 := by
      exact (Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0)) (e.trans (one_pow 2).symm)
    refine ⟨Int.isUnit_iff_natAbs_eq.mpr hd1, ?_⟩
    rw [e, one_mul] at h1
    intro ⟨c, hc⟩
    rw [hc] at h1
    omega
  · exfalso
    have : d.natAbs ≤ 23 := by nlinarith
    interval_cases (d.natAbs) <;> omega

noncomputable def B3 : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, fin3]))

lemma B3_vec : B3 ᵥ* (B3.toMatrix v).map (algebraMap ℤ (𝓞 K)) = v := by
  funext j
  rw [← B3.sum_toMatrix_smul_self v j]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def, mul_comm]

lemma main_rel : (B3.toMatrix v).det ^ 2 * discr K = -503 := by
  rw [← discr_v, ← discr_eq_discr K B3, ← Algebra.discr_of_matrix_vecMul, B3_vec]

lemma span_top : Submodule.span ℤ (Set.range v) = ⊤ := by
  have := (arith _ _ main_rel).1
  rw [← Module.Basis.det_apply] at this
  exact ((Module.Basis.is_basis_iff_det B3).mpr this).2

lemma disc_odd : ¬ (2 : ℤ) ∣ discr K := (arith _ _ main_rel).2

lemma c2 : ((2 : 𝓞 K) : K) = 2 := by
  show algebraMap (𝓞 K) K 2 = 2
  exact map_ofNat _ 2

lemma c3 : ((3 : 𝓞 K) : K) = 3 := by
  show algebraMap (𝓞 K) K 3 = 3
  exact map_ofNat _ 3

lemma boolean (x : 𝓞 K) : ∃ y, x ^ 2 = x + 2 * y := by
  have hx : x ∈ Submodule.span ℤ (Set.range v) := by rw [span_top]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    fin_cases i
    · exact ⟨0, by simp [v]⟩
    · refine ⟨GI - AI, ?_⟩
      apply RingOfIntegers.ext
      simp only [v]
      push_cast [AI_coe, GI_coe]
      simp [γ, c2]; ring
    · refine ⟨GI + AI + 3, ?_⟩
      apply RingOfIntegers.ext
      simp only [v]
      push_cast [AI_coe, GI_coe]
      simp [γ, c2, c3]; linear_combination (α / 4 + 3 / 4) * hα
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y1, h1⟩ := ha
    obtain ⟨y2, h2⟩ := hb
    exact ⟨y1 + y2 + a * b, by linear_combination h1 + h2⟩
  | smul n a _ ha =>
    obtain ⟨y, h⟩ := ha
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
    refine ⟨(n : 𝓞 K) ^ 2 * y + (m : 𝓞 K) * a, ?_⟩
    rw [zsmul_eq_mul]
    have hm' : ((n : 𝓞 K) * ((n : 𝓞 K) - 1)) = (m : 𝓞 K) + (m : 𝓞 K) := by
      exact_mod_cast hm
    linear_combination (n : 𝓞 K) ^ 2 * h + a * hm'

lemma key (θ : 𝓞 K) : ∀ n : ℕ, n = 3 →
    (2 : ℤ) ∣ Algebra.discr ℤ (fun i : Fin n => θ ^ (i : ℕ)) := by
  intro n hn
  subst hn
  obtain ⟨y, hy⟩ := boolean θ
  let P : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 1; 0, 0, 2]
  have e : (fun i : Fin 3 => θ ^ (i : ℕ)) = ![1, θ, y] ᵥ* P.map (algebraMap ℤ (𝓞 K)) := by
    funext i
    fin_cases i <;> simp [P, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hy] <;> ring
  rw [e, Algebra.discr_of_matrix_vecMul]
  have : P.det = 2 := by simp [P, Matrix.det_fin_three]
  rw [this]
  exact ⟨2 * Algebra.discr ℤ ![1, θ, y], by ring⟩

end OMA.W251B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239490.main) := by
  intro h
  obtain ⟨θ, -, hθ⟩ := h OMA.W251B.K 2 Nat.prime_two (by
    have := OMA.W251B.disc_odd
    exact_mod_cast this)
  exact hθ (by exact_mod_cast OMA.W251B.key θ _ OMA.W251B.fin3)
