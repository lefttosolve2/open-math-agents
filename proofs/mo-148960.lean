import OMAStatements.S_mo_148960
import Mathlib


namespace OMA.MO148960

open Polynomial NumberField OMA.S_mo_148960

noncomputable abbrev f : ℚ[X] := X ^ 3 - C 2

lemma f_irred : Irreducible f := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro b hb
  have hx : ((b : ℝ)) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast hb
  have hirr := irrational_nrt_of_notint_nrt 3 2 hx ?_ (by norm_num)
  · exact hirr ⟨b, rfl⟩
  · rintro ⟨y, hy⟩
    have h3 : (y : ℝ) ^ 3 = 2 := by rw [← hy]; exact_mod_cast hb
    have hy3 : y ^ 3 = 2 := by exact_mod_cast h3
    rcases le_or_gt y 1 with h | h
    · nlinarith [sq_nonneg (2 * y + 1), sq_nonneg y]
    · nlinarith [sq_nonneg y]

instance : Fact (Irreducible f) := ⟨f_irred⟩

abbrev K := AdjoinRoot f

lemma f_ne : f ≠ 0 := f_irred.ne_zero

instance : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis f_ne).finite

instance : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective

instance : NumberField K := ⟨⟩

lemma finrank_K : Module.finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis f_ne).finrank]
  simp [AdjoinRoot.powerBasis, f]

/-- The real cube root of `2`. -/
noncomputable def c : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

lemma c_cube : c ^ 3 = 2 := by
  unfold c
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma c_pos : 0 < c := by unfold c; positivity

/-- A real embedding of `K`. -/
noncomputable def ψ : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) c (by simp [f, c_cube])

lemma not_CM : ¬ IsCMField K := by
  intro hcm
  have htc : IsTotallyComplex K := hcm.to_isTotallyComplex
  set φ : K →+* ℂ := Complex.ofRealHom.comp ψ
  have hreal : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    refine RingHom.ext (fun x => ?_)
    rw [ComplexEmbedding.conjugate_coe_eq]
    simp [φ, Complex.conj_ofReal]
  have h1 : (InfinitePlace.mk φ).IsReal := InfinitePlace.isReal_mk_iff.2 hreal
  exact (InfinitePlace.not_isReal_iff_isComplex.2 (htc.isComplex _)) h1

/-- The companion matrix of `X^3 - 2`. -/
def A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 1; 2, 0, 0]

lemma aeval_A : aeval A f = 0 := by
  simp only [f, map_sub, map_pow, aeval_X, aeval_C]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, pow_succ, Matrix.algebraMap_matrix_apply]

/-- The embedding of `K = ℚ(∛2)` into `M_3(ℚ)`. -/
noncomputable def φK : K →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) (aeval A) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, aeval_A, mul_zero])

lemma φK_mk (g : ℚ[X]) : φK (AdjoinRoot.mk f g) = aeval A g := rfl

/-- The eigenvector `(1, λ, λ²)`. -/
def v (l : ℂ) : Fin 3 → ℂ := ![1, l, l ^ 2]

lemma mapc (M : Matrix (Fin 3) (Fin 3) ℚ) :
    M.map (fun a : ℚ => (a : ℂ)) = (Rat.castHom ℂ).mapMatrix M := rfl

lemma A_mulVec (l : ℂ) (hl : l ^ 3 = 2) :
    ((Rat.castHom ℂ).mapMatrix A).mulVec (v l) = l • v l := by
  ext i
  fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination hl | linear_combination -hl | linear_combination (-2) * hl | linear_combination 2 * hl

lemma aeval_mulVec (l : ℂ) (hl : l ^ 3 = 2) (g : ℚ[X]) :
    ((Rat.castHom ℂ).mapMatrix (aeval A g)).mulVec (v l) = (aeval l g) • v l := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_smul, Matrix.add_mulVec, hp, hq]
  | monomial k a =>
    induction k with
    | zero =>
      simp only [monomial_zero_left, aeval_C]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply, v]
    | succ k ih =>
      rw [← C_mul_X_pow_eq_monomial] at ih ⊢
      have e1 : aeval A (C a * X ^ (k + 1)) = aeval A (C a * X ^ k) * A := by
        simp [pow_succ, mul_assoc]
      have e2 : aeval l (C a * X ^ (k + 1)) = aeval l (C a * X ^ k) * l := by
        simp [pow_succ, mul_assoc]
      rw [e1, e2, map_mul, ← Matrix.mulVec_mulVec, A_mulVec l hl, Matrix.mulVec_smul,
        ih, smul_smul, mul_comm]

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma ω_cube : ω ^ 3 = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_succ, Complex.mul_re, Complex.mul_im] <;>
    first | linear_combination (3 / 8) * h3 | linear_combination (-√3 / 8) * h3

noncomputable def l1 : ℂ := (c : ℂ)
noncomputable def l2 : ℂ := (c : ℂ) * ω
noncomputable def l3 : ℂ := (c : ℂ) * (starRingEnd ℂ) ω

lemma cube_c : ((c : ℂ)) ^ 3 = 2 := by exact_mod_cast c_cube
lemma l1_cube : l1 ^ 3 = 2 := cube_c
lemma l2_cube : l2 ^ 3 = 2 := by rw [l2, mul_pow, cube_c, ω_cube, mul_one]
lemma l3_cube : l3 ^ 3 = 2 := by rw [l3, mul_pow, ← map_pow, ω_cube, map_one, cube_c, mul_one]

noncomputable def Λ : Fin 3 → ℂ := ![l1, l2, l3]

lemma Λ_inj : Function.Injective Λ := by
  have hc := c_pos
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hp : 0 < c * (√3 / 2) := by positivity
  have i1 : l1.im = 0 := by simp [l1]
  have i2 : l2.im = c * (√3 / 2) := by simp [l2, ω]
  have i3 : l3.im = -(c * (√3 / 2)) := by simp [l3, ω]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Λ] at h ⊢ <;>
    (have := congrArg Complex.im h; simp only [i1, i2, i3] at this; linarith)

/-- The Hodge decomposition: `V^{2,0} = ℂ v(cω)`, `V^{1,1} = ℂ v(c)`, `V^{0,2} = ℂ v(cω̄)`. -/
noncomputable def Hs : ℤ → Submodule ℂ (Fin 3 → ℂ) := fun p =>
  if p = 2 then ℂ ∙ v l2 else if p = 1 then ℂ ∙ v l1 else if p = 0 then ℂ ∙ v l3 else ⊥

lemma star_v (l : ℂ) : star (v l) = v (starRingEnd ℂ l) := by
  ext i; fin_cases i <;> simp [v]

lemma conj_l1 : starRingEnd ℂ l1 = l1 := by simp [l1]
lemma conj_l2 : starRingEnd ℂ l2 = l3 := by simp [l2, l3]
lemma conj_l3 : starRingEnd ℂ l3 = l2 := by simp [l2, l3]

lemma star_mem {a b : ℂ} (hb : starRingEnd ℂ a = b) (S : Submodule ℂ (Fin 3 → ℂ))
    (hS : v b ∈ S) : ∀ w ∈ ℂ ∙ v a, star w ∈ S := by
  intro w hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [star_smul, star_v, hb]
  exact S.smul_mem _ hS

lemma Hs_conj : ∀ p : ℤ, ∀ w ∈ Hs p, star w ∈ Hs (2 - p) := by
  intro p w hw
  unfold Hs at hw ⊢
  split_ifs at hw with h2 h1 h0
  · subst h2
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    exact star_mem conj_l2 _ (Submodule.mem_span_singleton_self _) w hw
  · subst h1
    rw [if_neg (by norm_num), if_pos (by norm_num)]
    exact star_mem conj_l1 _ (Submodule.mem_span_singleton_self _) w hw
  · subst h0
    rw [if_pos (by norm_num)]
    exact star_mem conj_l3 _ (Submodule.mem_span_singleton_self _) w hw
  · rw [Submodule.mem_bot] at hw
    rw [hw, star_zero]
    exact Submodule.zero_mem _

noncomputable def w3 : Fin 3 → (Fin 3 → ℂ) := fun i => v (Λ i)

def τ : Fin 3 → ℤ := ![1, 2, 0]

lemma w3_li : LinearIndependent ℂ w3 := by
  have hU : IsUnit (Matrix.vandermonde Λ) :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 Λ_inj))
  have := Matrix.linearIndependent_rows_iff_isUnit.2 hU
  have e : w3 = (Matrix.vandermonde Λ).row := by
    funext i j
    fin_cases j <;> simp [w3, v, Matrix.vandermonde_apply, Matrix.row]
  rw [e]; exact this

lemma Hs_le (j : ℤ) : Hs j ≤ Submodule.span ℂ (w3 '' {k | τ k = j}) := by
  unfold Hs
  split_ifs with h2 h1 h0
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨1, by simp [τ, h2], by simp [w3, Λ]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨0, by simp [τ, h1], by simp [w3, Λ]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨2, by simp [τ, h0], by simp [w3, Λ]⟩
  · exact bot_le

lemma mem_Hs (i : Fin 3) : w3 i ∈ Hs (τ i) := by
  fin_cases i <;> simp [Hs, τ, w3, Λ, Submodule.mem_span_singleton_self]

lemma Hs_internal : DirectSum.IsInternal Hs := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun p => ?_, ?_⟩
  · refine Disjoint.mono (Hs_le p) ?_ (w3_li.disjoint_span_image
      (s := {k | τ k = p}) (t := {k | τ k ≠ p}) (Set.disjoint_left.2 fun k h1 h2 => h2 h1))
    refine iSup₂_le fun j hj => (Hs_le j).trans (Submodule.span_mono (Set.image_mono ?_))
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    rw [hk]; exact hj
  · have hspan : Submodule.span ℂ (Set.range w3) = ⊤ :=
      w3_li.span_eq_top_of_card_eq_finrank (by simp)
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (le_iSup Hs (τ i)) (mem_Hs i)

lemma endo (x : K) : IsHodgeEndo 3 Hs (φK x) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  intro p w hw
  rw [φK_mk, mapc]
  have key : ∀ l : ℂ, l ^ 3 = 2 → w ∈ ℂ ∙ v l →
      ((Rat.castHom ℂ).mapMatrix (aeval A g)).mulVec w ∈ ℂ ∙ v l := by
    intro l hl hwl
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hwl
    rw [Matrix.mulVec_smul, aeval_mulVec l hl, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  unfold Hs at hw ⊢
  split_ifs at hw ⊢ with h2 h1 h0
  · exact key l2 l2_cube hw
  · exact key l1 l1_cube hw
  · exact key l3 l3_cube hw
  · rw [Submodule.mem_bot] at hw ⊢
    rw [hw, Matrix.mulVec_zero]

end OMA.MO148960

open OMA.MO148960 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148960.main) := by
  intro h
  exact not_CM (h 3 2 Hs ⟨Hs_internal, Hs_conj⟩ K finrank_K ⟨φK, endo⟩)
