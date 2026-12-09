import OMAStatements.S_mo_364861

open OMA.S_mo_364861

namespace MO364861

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Conjugation `X ↦ g X g*` as a linear endomorphism of the matrix space. -/
noncomputable def Tc (g : Mat n) : Module.End ℂ (Mat n) :=
  LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulRight ℂ (star g)

lemma Tc_apply (g X : Mat n) : Tc g X = g * (X * star g) := rfl

lemma Tc_pow (g : Mat n) (j : ℕ) :
    Tc g ^ j = LinearMap.mulLeft ℂ (g ^ j) ∘ₗ LinearMap.mulRight ℂ (star g ^ j) := by
  induction j with
  | zero => ext X : 1; simp
  | succ j ih =>
    ext X : 1
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [Tc_apply, pow_succ, pow_succ' (star g), Matrix.mul_assoc]

lemma stdBasis_repr (X : Mat n) (i j : Fin n) :
    (Matrix.stdBasis ℂ (Fin n) (Fin n)).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

lemma sand_entry (P Q : Mat n) (i j : Fin n) :
    (P * (Matrix.single i j (1 : ℂ) * Q)) i j = P i i * Q j j := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

lemma trace_sandwich (P Q : Mat n) :
    LinearMap.trace ℂ (Mat n) (LinearMap.mulLeft ℂ P ∘ₗ LinearMap.mulRight ℂ Q) =
      P.trace * Q.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin n) (Fin n))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [Matrix.stdBasis_eq_single, stdBasis_repr, sand_entry]

lemma star_mul_self_scalar (hn : 0 < n) (μ : ℂ)
    (h : star ((μ • 1 : Mat n)) * (μ • 1 : Mat n) = 1) : star μ * μ = 1 := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  rw [mul_comm]
  simpa [Matrix.star_eq_conjTranspose, Matrix.one_apply] using this

lemma cent_bound (hn : 0 < n) (g : Mat n) (hu : star g * g = 1) (k : ℕ) (hk : 0 < k)
    (μ : ℂ) (hg : g ^ k = μ • 1) :
    n * n ≤ k * Module.finrank ℂ (LinearMap.ker (Tc g - 1)) := by
  set T := Tc g with hTdef
  have hu' : g * star g = 1 := mul_eq_one_comm.1 hu
  have hcomm : Commute (star g) g := by
    show star g * g = g * star g
    rw [hu, hu']
  have hs : star g ^ k = star μ • 1 := by rw [← star_pow, hg, star_smul, star_one]
  have hμ : star μ * μ = 1 := by
    apply star_mul_self_scalar hn μ
    rw [← hg, star_pow, ← hcomm.mul_pow, hu, one_pow]
  have hTk : T ^ k = 1 := by
    rw [hTdef, Tc_pow]
    ext X : 1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hg, hs,
      Module.End.one_apply]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm, hμ,
      one_smul]
  set P : Module.End ℂ (Mat n) := (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, T ^ j with hPdef
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsum : ∑ j ∈ Finset.range k, T ^ (j + 1) = ∑ j ∈ Finset.range k, T ^ j := by
    have h1 := Finset.sum_range_succ' (fun j => T ^ j) k
    have h2 := Finset.sum_range_succ (fun j => T ^ j) k
    rw [hTk] at h2
    simp only [pow_zero] at h1
    rw [h1] at h2
    exact add_right_cancel h2
  have hTP : T * P = P := by
    rw [hPdef, mul_smul_comm, Finset.mul_sum]
    simp only [← pow_succ']
    rw [hsum]
  have hproj : LinearMap.IsProj (LinearMap.ker (T - 1)) P := by
    constructor
    · intro X
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← Module.End.mul_apply,
        hTP, sub_self]
    · intro X hX
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hX
      have hpow : ∀ j : ℕ, (T ^ j) X = X := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, Module.End.mul_apply, hX, ih]
      rw [hPdef, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [hpow, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hkC, one_smul]
  have htr := hproj.trace
  have htrP : LinearMap.trace ℂ (Mat n) P =
      (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, ((Complex.normSq ((g ^ j).trace) : ℝ) : ℂ) := by
    rw [hPdef, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hTdef, Tc_pow, trace_sandwich, ← star_pow, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.mul_conj]
  rw [htrP] at htr
  have hreal : (Module.finrank ℂ (LinearMap.ker (T - 1)) : ℝ) =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, Complex.normSq ((g ^ j).trace) := by
    apply Complex.ofReal_injective
    have := htr.symm
    push_cast at this ⊢
    exact this
  have hge : ((n : ℝ) * n) ≤ ∑ j ∈ Finset.range k, Complex.normSq ((g ^ j).trace) := by
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.2 hk
    have := Finset.single_le_sum (f := fun j => Complex.normSq ((g ^ j).trace))
      (fun j _ => Complex.normSq_nonneg _) h0
    simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Complex.normSq_natCast] at this
    exact this
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : ((n : ℝ) * n) ≤ k * (Module.finrank ℂ (LinearMap.ker (T - 1)) : ℝ) := by
    rw [hreal, ← mul_assoc, mul_inv_cancel₀ hkR.ne', one_mul]
    exact hge
  exact_mod_cast this

lemma commute_of_Tc (g X : Mat n) (hu : star g * g = 1) (h : Tc g X = X) : Commute g X := by
  rw [Tc_apply] at h
  show g * X = X * g
  calc g * X = g * (X * star g) * g := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hu,
        Matrix.mul_one]
    _ = X * g := by rw [h]

lemma trace_Tc_mul (g Z N : Mat n) :
    (Tc g Z * N).trace = (Z * (star g * N * g)).trace := by
  rw [Tc_apply, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- From `trace ((T_g X - X) N) = 0` for all `X` we get `g* N g = N`. -/
lemma fix_of_trace (g N : Mat n) (h : ∀ X : Mat n, ((Tc g X - X) * N).trace = 0) :
    star g * N * g = N := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro X
  have := h X
  rw [Matrix.sub_mul, Matrix.trace_sub, trace_Tc_mul, sub_eq_zero] at this
  exact this

lemma commute_of_fix (g N : Mat n) (hu : star g * g = 1) (h : star g * N * g = N) :
    Commute g N := by
  have hu' : g * star g = 1 := mul_eq_one_comm.1 hu
  show g * N = N * g
  calc g * N = g * (star g * N * g) := by rw [h]
    _ = N * g := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul]

end MO364861

open MO364861

theorem OMA.solution : type_of% @OMA.S_mo_364861.main := by
  intro n hn ρ
  by_contra hcon
  push Not at hcon
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  -- unitarity of all images
  have hU : ∀ g : PoincareGroup, star (ρ g : Mat n) * (ρ g : Mat n) = 1 := fun g =>
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ g).2).1
  -- commuting with the generators gives commuting with everything
  have hgen : ∀ X : Mat n, (∀ i : Fin 3, Commute (ρ (PresentedGroup.of i) : Mat n) X) →
      ∀ g : PoincareGroup, Commute (ρ g : Mat n) X := by
    intro X h g
    have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 3 → PoincareGroup)) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | one => simp
    | mul x y _ _ hx hy =>
      rw [map_mul, Submonoid.coe_mul]
      exact hx.mul_left hy
    | inv x _ hx =>
      have h1 : (ρ x⁻¹ : Mat n) * (ρ x : Mat n) = 1 := by
        rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]
      have h2 : (ρ x : Mat n) * (ρ x⁻¹ : Mat n) = 1 := by
        rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
      show (ρ x⁻¹ : Mat n) * X = X * (ρ x⁻¹ : Mat n)
      calc (ρ x⁻¹ : Mat n) * X = (ρ x⁻¹ : Mat n) * (X * ((ρ x : Mat n) * (ρ x⁻¹ : Mat n))) := by
            rw [h2, Matrix.mul_one]
        _ = (ρ x⁻¹ : Mat n) * ((X * (ρ x : Mat n)) * (ρ x⁻¹ : Mat n)) := by
            rw [Matrix.mul_assoc X]
        _ = (ρ x⁻¹ : Mat n) * (((ρ x : Mat n) * X) * (ρ x⁻¹ : Mat n)) := by rw [← hx.eq]
        _ = X * (ρ x⁻¹ : Mat n) := by simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  -- Schur's lemma
  have schur : ∀ X : Mat n, (∀ g : PoincareGroup, Commute (ρ g : Mat n) X) →
      X ∈ Submodule.span ℂ {(1 : Mat n)} := by
    intro X hX
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
    set W := Module.End.eigenspace (Matrix.toLin' X) μ with hW
    by_cases htop : W = ⊤
    · have hXμ : X = μ • 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => ?_
        have hv : v ∈ W := by rw [htop]; trivial
        rw [hW, Module.End.mem_eigenspace_iff] at hv
        rw [hv]
        simp
      rw [Submodule.mem_span_singleton]
      exact ⟨μ, hXμ.symm⟩
    · exfalso
      obtain ⟨g, v, hv, hnot⟩ := hcon W (Module.End.hasEigenvalue_iff.1 hμ) htop
      apply hnot
      rw [hW, Module.End.mem_eigenspace_iff] at hv ⊢
      rw [Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← (hX g).eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have schur3 : ∀ X : Mat n, Commute (ρ (PresentedGroup.of 0) : Mat n) X →
      Commute (ρ (PresentedGroup.of 1) : Mat n) X → Commute (ρ (PresentedGroup.of 2) : Mat n) X →
      X ∈ Submodule.span ℂ {(1 : Mat n)} := by
    intro X h0 h1 h2
    apply schur X
    apply hgen X
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  -- the relations
  set A : Mat n := (ρ (PresentedGroup.of 0) : Mat n) with hAdef
  set B : Mat n := (ρ (PresentedGroup.of 1) : Mat n) with hBdef
  set C : Mat n := (ρ (PresentedGroup.of 2) : Mat n) with hCdef
  have hrel : ∀ x ∈ rels, PresentedGroup.mk rels x = 1 := fun x hx => PresentedGroup.one_of_mem hx
  have r1 : (PresentedGroup.of 0 : PoincareGroup) ^ 2 = PresentedGroup.of 1 ^ 3 := by
    have := hrel _ (Set.mem_insert _ _)
    rw [map_mul, map_inv, map_pow, map_pow] at this
    exact mul_inv_eq_one.1 this
  have r2 : (PresentedGroup.of 1 : PoincareGroup) ^ 3 = PresentedGroup.of 2 ^ 5 := by
    have := hrel _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [map_mul, map_inv, map_pow, map_pow] at this
    exact mul_inv_eq_one.1 this
  have r3 : (PresentedGroup.of 2 : PoincareGroup) ^ 5 =
      PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2 := by
    have := hrel _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [map_mul, map_inv, map_pow, map_mul, map_mul] at this
    exact mul_inv_eq_one.1 this
  have hAB : A ^ 2 = B ^ 3 := by
    have := congrArg (fun g => (ρ g : Mat n)) r1
    simpa [hAdef, hBdef] using this
  have hBC : B ^ 3 = C ^ 5 := by
    have := congrArg (fun g => (ρ g : Mat n)) r2
    simpa [hBdef, hCdef] using this
  have hCABC : C ^ 5 = A * B * C := by
    have := congrArg (fun g => (ρ g : Mat n)) r3
    simpa [hAdef, hBdef, hCdef] using this
  have hA : star A * A = 1 := hU _
  have hB : star B * B = 1 := hU _
  have hC : star C * C = 1 := hU _
  -- the central element a² is a scalar
  have hsc : A ^ 2 ∈ Submodule.span ℂ {(1 : Mat n)} := by
    apply schur3
    · exact (Commute.self_pow A 2)
    · rw [hAB]; exact (Commute.self_pow B 3)
    · rw [hAB, hBC]; exact (Commute.self_pow C 5)
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.1 hsc
  have hA2 : A ^ 2 = lam • 1 := hlam.symm
  have hB3 : B ^ 3 = lam • 1 := by rw [← hAB, hA2]
  have hC5 : C ^ 5 = lam • 1 := by rw [← hBC, hB3]
  have hABC : A * B * C = lam • 1 := by rw [← hCABC, hC5]
  have hlam1 : star lam * lam = 1 := by
    apply star_mul_self_scalar hn0 lam
    rw [← hABC, star_mul, star_mul]
    have hB' : B * star B = 1 := mul_eq_one_comm.1 hB
    have hC' : C * star C = 1 := mul_eq_one_comm.1 hC
    calc star C * (star B * star A) * (A * B * C)
        = star C * (star B * (star A * A) * B) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.mul_one, hB, Matrix.mul_one, hC]
  -- the three conjugation operators and Scott's inequality
  have hprod : ∀ X : Mat n, (Tc A) ((Tc B) ((Tc C) X)) = X := by
    intro X
    have e : (Tc A) ((Tc B) ((Tc C) X)) = (A * B * C) * (X * star (A * B * C)) := by
      simp only [Tc_apply, star_mul, Matrix.mul_assoc]
    rw [e, hABC, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, mul_comm, hlam1, one_smul]
  set UA := LinearMap.range ((Tc A) - 1)
  set UB := LinearMap.range ((Tc B) - 1)
  set UC := LinearMap.range ((Tc C) - 1)
  let F : (UA × UB × UC) →ₗ[ℂ] Mat n :=
    UA.subtype.coprod (((Tc A) ∘ₗ UB.subtype).coprod ((Tc A) ∘ₗ (Tc B) ∘ₗ UC.subtype))
  let δ : Mat n →ₗ[ℂ] (UA × UB × UC) :=
    ((Tc A) - 1).rangeRestrict.prod (((Tc B) - 1).rangeRestrict.prod ((Tc C) - 1).rangeRestrict)
  have hFδ : ∀ X, F (δ X) = 0 := by
    intro X
    have e1 : ((δ X).1 : Mat n) = Tc A X - X := rfl
    have e2 : ((δ X).2.1 : Mat n) = Tc B X - X := rfl
    have e3 : ((δ X).2.2 : Mat n) = Tc C X - X := rfl
    show ((δ X).1 : Mat n) + (Tc A ((δ X).2.1 : Mat n) + Tc A (Tc B ((δ X).2.2 : Mat n))) = 0
    rw [e1, e2, e3, map_sub, map_sub, map_sub, hprod]
    abel
  have hrn := LinearMap.finrank_range_add_finrank_ker F
  have hrnδ := LinearMap.finrank_range_add_finrank_ker δ
  have hδF : Module.finrank ℂ (LinearMap.range δ) ≤ Module.finrank ℂ (LinearMap.ker F) := by
    apply Submodule.finrank_mono
    rintro _ ⟨X, rfl⟩
    exact hFδ X
  have hspan : Module.finrank ℂ (Submodule.span ℂ {(1 : Mat n)}) ≤ 1 := by
    have := finrank_span_le_card (R := ℂ) ({(1 : Mat n)} : Set (Mat n))
    simpa using this
  have hkerδ : Module.finrank ℂ (LinearMap.ker δ) ≤ 1 := by
    refine le_trans (Submodule.finrank_mono ?_) hspan
    intro X hX
    have hX' : δ X = 0 := hX
    have h1 : Tc A X = X := by
      rw [← sub_eq_zero, ← show ((δ X).1 : Mat n) = Tc A X - X from rfl, hX']
      rfl
    have h2 : Tc B X = X := by
      rw [← sub_eq_zero, ← show ((δ X).2.1 : Mat n) = Tc B X - X from rfl, hX']
      rfl
    have h3 : Tc C X = X := by
      rw [← sub_eq_zero, ← show ((δ X).2.2 : Mat n) = Tc C X - X from rfl, hX']
      rfl
    exact schur3 X (commute_of_Tc A X hA h1) (commute_of_Tc B X hB h2)
      (commute_of_Tc C X hC h3)
  let Bf : LinearMap.BilinForm ℂ (Mat n) :=
    (LinearMap.mul ℂ (Mat n)).compr₂ (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hBf : ∀ X Y : Mat n, Bf X Y = (X * Y).trace := fun X Y => rfl
  have hort := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Bf) (LinearMap.range F)
  have horth : Module.finrank ℂ (Bf.orthogonal (LinearMap.range F)) ≤ 1 := by
    refine le_trans (Submodule.finrank_mono ?_) hspan
    intro N hN
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hN
    have k1 : ∀ X : Mat n, (((Tc A) X - X) * N).trace = 0 := by
      intro X
      have hm : ((Tc A) - 1) X ∈ UA := LinearMap.mem_range_self _ X
      have := hN (F (⟨((Tc A) - 1) X, hm⟩, 0, 0)) (LinearMap.mem_range_self _ _)
      rw [Matrix.sub_mul, Matrix.trace_sub]
      simpa [F, hBf] using this
    have e1 := fix_of_trace A N k1
    have k2 : ∀ X : Mat n, (((Tc B) X - X) * N).trace = 0 := by
      intro X
      have hm : ((Tc B) - 1) X ∈ UB := LinearMap.mem_range_self _ X
      have := hN (F (0, ⟨((Tc B) - 1) X, hm⟩, 0)) (LinearMap.mem_range_self _ _)
      simp only [F, hBf, LinearMap.coprod_apply, map_zero, zero_add, add_zero,
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
        Module.End.one_apply] at this
      rw [trace_Tc_mul, e1] at this
      exact this
    have e2 := fix_of_trace B N k2
    have k3 : ∀ X : Mat n, (((Tc C) X - X) * N).trace = 0 := by
      intro X
      have hm : ((Tc C) - 1) X ∈ UC := LinearMap.mem_range_self _ X
      have := hN (F (0, 0, ⟨((Tc C) - 1) X, hm⟩)) (LinearMap.mem_range_self _ _)
      simp only [F, hBf, LinearMap.coprod_apply, map_zero, zero_add,
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
        Module.End.one_apply] at this
      rw [trace_Tc_mul, e1, trace_Tc_mul, e2] at this
      exact this
    have e3 := fix_of_trace C N k3
    exact schur3 N (commute_of_fix A N hA e1) (commute_of_fix B N hB e2)
      (commute_of_fix C N hC e3)
  -- ranks and centralizers
  have rA : Module.finrank ℂ UA + Module.finrank ℂ (LinearMap.ker (Tc A - 1)) =
      Module.finrank ℂ (Mat n) := LinearMap.finrank_range_add_finrank_ker _
  have rB : Module.finrank ℂ UB + Module.finrank ℂ (LinearMap.ker (Tc B - 1)) =
      Module.finrank ℂ (Mat n) := LinearMap.finrank_range_add_finrank_ker _
  have rC : Module.finrank ℂ UC + Module.finrank ℂ (LinearMap.ker (Tc C - 1)) =
      Module.finrank ℂ (Mat n) := LinearMap.finrank_range_add_finrank_ker _
  have cA := cent_bound hn0 A hA 2 (by norm_num) lam hA2
  have cB := cent_bound hn0 B hB 3 (by norm_num) lam hB3
  have cC := cent_bound hn0 C hC 5 (by norm_num) lam hC5
  have hdim : Module.finrank ℂ (Mat n) = n * n := by
    simp [Module.finrank_matrix]
  rw [Module.finrank_prod, Module.finrank_prod] at hrn
  rw [hdim] at hrnδ rA rB rC hort
  have hnn : 64 ≤ n * n := Nat.mul_le_mul hn hn
  generalize n * n = N at *
  omega
