import OMAStatements.S_mo_370314
import Mathlib.Tactic.Ring

/- Crux, in its inductive form:
   ∀ (a : ℤ) (len : ℕ) (r : ℤ → ℤ),
     (∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) *
       (r (a + (k : ℤ) - 1) + r (a + (k : ℤ)))) =
       zSign a * r (a - 1) - zSign (a + (len : ℤ)) * r (a + (len : ℤ) - 1).
-/

open OMA.S_mo_370314

private theorem zSign_add_one (i : ℤ) : zSign (i + 1) = -zSign i := by
  by_cases even : i % 2 = 0
  · have next : (i + 1) % 2 ≠ 0 := by omega
    simp [zSign, even, next]
  · have next : (i + 1) % 2 = 0 := by omega
    simp [zSign, even, next]

private theorem sum_adjacent (a : ℤ) (len : ℕ) (r : ℤ → ℤ) :
    (∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) *
      (r (a + (k : ℤ) - 1) + r (a + (k : ℤ)))) =
      zSign a * r (a - 1) - zSign (a + (len : ℤ)) * r (a + (len : ℤ) - 1) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc, zSign_add_one]
    rw [show a + (len : ℤ) + 1 - 1 = a + (len : ℤ) by omega]
    ring

private theorem alternating_eq (a : ℤ) (len : ℕ) (x y r : ℤ → ℤ)
    (local_eq : ∀ i, x i - y i = r (i - 1) + r i)
    (left : r (a - 1) = 0) (right : r (a + (len : ℤ) - 1) = 0) :
    (∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) * x (a + (k : ℤ))) =
    (∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) * y (a + (k : ℤ))) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ Finset.range len, zSign (a + (k : ℤ)) *
        (r (a + (k : ℤ) - 1) + r (a + (k : ℤ))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_sub, local_eq]
    _ = 0 := by rw [sum_adjacent, left, right, mul_zero, mul_zero, sub_self]

private theorem range_dim_zero_of_source {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ A] (f : A →ₗ[ℚ] B) (h : Module.finrank ℚ A = 0) :
    Module.finrank ℚ f.range = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ f.finrank_range_le)

private theorem range_dim_zero_of_target {A B : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] (f : A →ₗ[ℚ] B) (h : Module.finrank ℚ B = 0) :
    Module.finrank ℚ f.range = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [finrank_top, h] using Submodule.finrank_mono (le_top : f.range ≤ ⊤)

private theorem exact_finrank {A B D : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ B]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] D) (h : IsExactAt f g) :
    Module.finrank ℚ B = Module.finrank ℚ f.range + Module.finrank ℚ g.range := by
  rw [IsExactAt] at h
  rw [h, add_comm]
  exact g.finrank_range_add_finrank_ker.symm

private theorem cochain_euler (C : CochainComplex) (a : ℤ) (len : ℕ)
    (h : IsSupportedIn C.toZGradedSpace a len) :
    cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len := by
  let r : ℤ → ℤ := fun i => (Module.finrank ℚ (C.d i).range : ℤ)
  symm
  unfold virtualDim cohomVirtualDim
  apply alternating_eq a len (fun i => (dimAt C.toZGradedSpace i : ℤ))
    (fun i => (cohomDim C i : ℤ)) r
  · intro i
    have hn := (C.d i).finrank_range_add_finrank_ker
    change _ + _ = dimAt C.toZGradedSpace i at hn
    have hle : Module.finrank ℚ (C.d (i - 1)).range ≤ Module.finrank ℚ (C.d i).ker :=
      calc
        _ ≤ Module.finrank ℚ (C.d (i - 1 + 1)).ker :=
          Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (C.d_comp_d (i - 1)))
        _ = _ := congrArg (fun j => Module.finrank ℚ (C.d j).ker) (sub_add_cancel i 1)
    dsimp only [cohomDim, r]
    omega
  · have hz := h (a - 1) (Or.inl (by omega))
    dsimp only [r]
    exact_mod_cast range_dim_zero_of_source (C.d (a - 1)) hz
  · have hz : dimAt C.toZGradedSpace (a + (len : ℤ) - 1 + 1) = 0 :=
      h _ (Or.inr (by omega))
    dsimp only [r]
    exact_mod_cast range_dim_zero_of_target (C.d (a + (len : ℤ) - 1)) hz

private theorem les_vanishing (n : ℤ) (HF HU HRel : ZGradedSpace)
    (hn : 1 ≤ n) (h : Nonempty (TransitivityLES HF HU HRel))
    (hU : ∀ i : ℤ, 0 < i → dimAt HU i = 0)
    (hR : ∀ i : ℤ, n - 1 < i → dimAt HRel i = 0)
    (i : ℤ) (hi : n < i) : dimAt HF i = 0 := by
  obtain ⟨L⟩ := h
  have hdelta := range_dim_zero_of_source (L.delta (i - 1)) (hR _ (by omega))
  have hf := range_dim_zero_of_target (L.f (i - 1 + 1)) (hU _ (by omega))
  have hF : dimAt HF (i - 1 + 1) = 0 := by
    change Module.finrank ℚ (HF.space (i - 1 + 1)) = 0
    rw [exact_finrank _ _ (L.exact_at_F (i - 1)), hdelta, hf, add_zero]
  simpa only [sub_add_cancel] using hF

private theorem les_euler (HF HU HRel : ZGradedSpace) (a : ℤ) (len : ℕ)
    (h : Nonempty (TransitivityLES HF HU HRel))
    (hSupportF : IsSupportedIn HF a len) (_hSupportU : IsSupportedIn HU a len)
    (hR : IsSupportedIn HRel a len) :
    virtualDim HF a len = virtualDim HU a len - virtualDim HRel a len := by
  obtain ⟨L⟩ := h
  let rf : ℤ → ℤ := fun i => (Module.finrank ℚ (L.f i).range : ℤ)
  let rg : ℤ → ℤ := fun i => (Module.finrank ℚ (L.g i).range : ℤ)
  let rd : ℤ → ℤ := fun i => (Module.finrank ℚ (L.delta i).range : ℤ)
  have hF (i : ℤ) : (dimAt HF (i + 1) : ℤ) = rd i + rf (i + 1) := by
    dsimp only [rd, rf]
    exact_mod_cast exact_finrank _ _ (L.exact_at_F i)
  have hU (i : ℤ) : (dimAt HU i : ℤ) = rf i + rg i := by
    dsimp only [rf, rg]
    exact_mod_cast exact_finrank _ _ (L.exact_at_U i)
  have hRel (i : ℤ) : (dimAt HRel i : ℤ) = rg i + rd i := by
    dsimp only [rg, rd]
    exact_mod_cast exact_finrank _ _ (L.exact_at_Rel i)
  have hloc (i : ℤ) : (dimAt HF i : ℤ) - ((dimAt HU i : ℤ) - (dimAt HRel i : ℤ)) =
      rd (i - 1) + rd i := by
    have hf := hF (i - 1)
    rw [sub_add_cancel] at hf
    rw [hf, hU i, hRel i]
    ring
  have left : rd (a - 1) = 0 := by
    have hz := hR (a - 1) (Or.inl (by omega))
    dsimp only [rd]
    exact_mod_cast range_dim_zero_of_source (L.delta (a - 1)) hz
  have right : rd (a + (len : ℤ) - 1) = 0 := by
    have hz : dimAt HF (a + (len : ℤ) - 1 + 1) = 0 :=
      hSupportF _ (Or.inr (by omega))
    dsimp only [rd]
    exact_mod_cast range_dim_zero_of_target (L.delta (a + (len : ℤ) - 1)) hz
  simpa only [virtualDim, mul_sub, Finset.sum_sub_distrib] using
    alternating_eq a len _ _ rd hloc left right

private def graded (dims : ℤ → ℕ) : ZGradedSpace where
  space i := Fin (dims i) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

private theorem dim_graded (dims : ℤ → ℕ) (i : ℤ) :
    dimAt (graded dims) i = dims i := by
  change Module.finrank ℚ (Fin (dims i) → ℚ) = dims i
  rw [Module.finrank_pi, Fintype.card_fin]

private def zeroDiff (H : ZGradedSpace) : CochainComplex where
  toZGradedSpace := H
  d _ := 0
  d_comp_d _ := by simp

private theorem cohomDim_zeroDiff (H : ZGradedSpace) (i : ℤ) :
    cohomDim (zeroDiff H) i = dimAt H i := by
  change Module.finrank ℚ (LinearMap.ker (0 : H.space i →ₗ[ℚ] H.space (i + 1))) -
    Module.finrank ℚ (LinearMap.range (0 : H.space (i - 1) →ₗ[ℚ] H.space (i - 1 + 1))) =
      Module.finrank ℚ (H.space i)
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot, Nat.sub_zero]

private theorem shifted_example (p : ℕ) : ∃ C : CochainComplex,
    IsSupportedIn C.toZGradedSpace (-(p : ℤ)) (p + 2) ∧
    cohomDim C (-(p : ℤ)) = 1 ∧
    (∀ i : ℤ, i ≠ -(p : ℤ) → cohomDim C i = 0) ∧
    cohomVirtualDim C (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p := by
  let a : ℤ := -(p : ℤ)
  let dims : ℤ → ℕ := fun i => if i = a then 1 else 0
  let C := zeroDiff (graded dims)
  have hcohom (i : ℤ) : cohomDim C i = dims i :=
    (cohomDim_zeroDiff (graded dims) i).trans (dim_graded dims i)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change dimAt (graded dims) i = 0
    have hne : i ≠ a := by
      intro he
      rcases hi with hl | hr <;> omega
    simp [dim_graded, dims, hne]
  · simp [hcohom, dims, a]
  · intro i hi
    simp [hcohom, dims, a, hi]
  · change cohomVirtualDim C a (p + 2) = (-1 : ℤ) ^ p
    unfold cohomVirtualDim
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · have hparity : ((p : ℤ) % 2 = 0) ↔ p % 2 = 0 := by omega
      simp [hcohom, dims, a, zSign, Int.neg_emod_two, neg_one_pow_eq_ite, Nat.even_iff, hparity]
    · intro k _ hk
      have hne : a + (k : ℤ) ≠ a := by omega
      simp [hcohom, dims, hne]

private theorem exact_of_zero_dim {A B D : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ B]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] D) (h : Module.finrank ℚ B = 0) :
    IsExactAt f g := by
  have : Subsingleton B := Module.finrank_zero_iff.mp h
  exact Subsingleton.elim f.range g.ker

private theorem les_example (d g : ℕ) : ∃ (HF HU HRel : ZGradedSpace),
    Nonempty (TransitivityLES HF HU HRel) ∧
    IsSupportedIn HF 0 2 ∧ IsSupportedIn HU 0 2 ∧ IsSupportedIn HRel 0 2 ∧
    dimAt HU 0 = d ∧ dimAt HU 1 = 0 ∧
    dimAt HRel 0 = g ∧ dimAt HRel 1 = 0 ∧
    dimAt HF 0 = d ∧ dimAt HF 1 = g ∧
    virtualDim HF 0 2 = (d : ℤ) - (g : ℤ) := by
  let F := graded (fun i => if i = 0 then d else if i = 1 then g else 0)
  let U := graded (fun i => if i = 0 then d else 0)
  let R := graded (fun i => if i = 0 then g else 0)
  have hF (i : ℤ) : dimAt F i = (if i = 0 then d else if i = 1 then g else 0) :=
    dim_graded _ _
  have hU (i : ℤ) : dimAt U i = (if i = 0 then d else 0) := dim_graded _ _
  have hR (i : ℤ) : dimAt R i = (if i = 0 then g else 0) := dim_graded _ _
  let eF (i : ℤ) (hi : i = 0) : F.space i ≃ₗ[ℚ] U.space i :=
    LinearEquiv.ofFinrankEq _ _ (by
      change dimAt F i = dimAt U i
      simp [hF, hU, hi])
  let eR (i : ℤ) (hi : i = 0) : R.space i ≃ₗ[ℚ] F.space (i + 1) :=
    LinearEquiv.ofFinrankEq _ _ (by
      change dimAt R i = dimAt F (i + 1)
      simp [hF, hR, hi])
  let f (i : ℤ) : F.space i →ₗ[ℚ] U.space i :=
    if hi : i = 0 then (eF i hi).toLinearMap else 0
  let delta (i : ℤ) : R.space i →ₗ[ℚ] F.space (i + 1) :=
    if hi : i = 0 then (eR i hi).toLinearMap else 0
  refine ⟨F, U, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{ f := f, g := fun _ => 0, delta := delta
              exact_at_U := ?_, exact_at_Rel := ?_, exact_at_F := ?_ }⟩
    · intro i
      by_cases hi : i = 0
      · simp [IsExactAt, f, hi]
      · exact exact_of_zero_dim _ _ (show dimAt U i = 0 by simp [hU, hi])
    · intro i
      by_cases hi : i = 0
      · simp [IsExactAt, delta, hi]
      · exact exact_of_zero_dim _ _ (show dimAt R i = 0 by simp [hR, hi])
    · intro i
      by_cases hi : i = 0
      · simp [IsExactAt, delta, f, hi]
      · by_cases hnext : i + 1 = 0
        · simp [IsExactAt, delta, f, hi, hnext]
        · have hnext' : i + 1 ≠ 1 := by omega
          exact exact_of_zero_dim _ _ (show dimAt F (i + 1) = 0 by simp [hF, hnext, hnext'])
  · intro i hi
    rcases hi with hi | hi <;>
      simp [hF, show i ≠ 0 by omega, show i ≠ 1 by omega]
  · intro i hi
    rcases hi with hi | hi <;> simp [hU, show i ≠ 0 by omega]
  · intro i hi
    rcases hi with hi | hi <;> simp [hR, show i ≠ 0 by omega]
  · simp [hU]
  · simp [hU]
  · simp [hR]
  · simp [hR]
  · simp [hF]
  · simp [hF]
  · norm_num [virtualDim, Finset.sum_range_succ, zSign, hF, sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_370314.main := by
  exact ⟨cochain_euler, les_vanishing, les_euler, shifted_example, les_example⟩

