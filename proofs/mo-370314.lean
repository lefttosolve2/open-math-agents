import OMAStatements.S_mo_370314
import Mathlib
-- Credit: @pankajarm

namespace OMA.X172W2A
open OMA.S_mo_370314

theorem zSign_succ (i : ℤ) : zSign (i + 1) = - zSign i := by
  unfold zSign
  rcases Int.emod_two_eq_zero_or_one i with h | h
  · have h' : (i + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

theorem telescope (a : ℤ) (r : ℤ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, zSign (a + k) * (r (a + k - 1) + r (a + k)) =
      zSign a * r (a - 1) - zSign (a + n) * r (a + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : zSign (a + ((n + 1 : ℕ) : ℤ)) = - zSign (a + n) := by
      rw [← zSign_succ]; congr 1; push_cast; ring
    have h2 : a + ((n + 1 : ℕ) : ℤ) - 1 = a + n := by push_cast; ring
    rw [h1, h2]; ring

theorem telescope0 (a : ℤ) (r : ℤ → ℤ) (n : ℕ) (h0 : r (a - 1) = 0)
    (h1 : r (a + n - 1) = 0) :
    ∑ k ∈ Finset.range n, zSign (a + k) * (r (a + k - 1) + r (a + k)) = 0 := by
  rw [telescope, h0, h1]; ring

theorem rangeLeKer (C : CochainComplex) (j i : ℤ) (h : j + 1 = i) :
    Module.finrank ℚ (LinearMap.range (C.d j)) ≤ Module.finrank ℚ (LinearMap.ker (C.d i)) := by
  subst h
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  exact LinearMap.congr_fun (C.d_comp_d j) x

theorem part1 (C : CochainComplex) (a : ℤ) (len : ℕ)
    (hs : IsSupportedIn C.toZGradedSpace a len) :
    cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len := by
  set r : ℤ → ℤ := fun i => (Module.finrank ℚ (LinearMap.range (C.d i)) : ℤ) with hr
  have hdim : ∀ i, (dimAt C.toZGradedSpace i : ℤ) =
      Module.finrank ℚ (LinearMap.ker (C.d i)) + r i := by
    intro i
    simp only [dimAt, hr]
    rw [← LinearMap.finrank_range_add_finrank_ker (C.d i)]
    push_cast; ring
  have hcoh : ∀ i, (cohomDim C i : ℤ) =
      Module.finrank ℚ (LinearMap.ker (C.d i)) - r (i - 1) := by
    intro i
    simp only [cohomDim, hr]
    rw [Nat.cast_sub (rangeLeKer C (i - 1) i (by ring))]
  have h0 : r (a - 1) = 0 := by
    have h1 := LinearMap.finrank_range_le (C.d (a - 1))
    have h2 := hs (a - 1) (Or.inl (by omega))
    unfold dimAt at h2
    simp only [hr]; omega
  have h1 : r (a + len - 1) = 0 := by
    have e1 := Submodule.finrank_le (LinearMap.range (C.d (a + len - 1)))
    have e2 := hs (a + len - 1 + 1) (Or.inr (by omega))
    unfold dimAt at e2
    simp only [hr]; omega
  have key := telescope0 a r len h0 h1
  unfold cohomVirtualDim virtualDim
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← key]
  apply Finset.sum_congr rfl
  intro k _
  rw [hcoh, hdim]; ring

theorem part2 (n : ℤ) (HF HU HRel : ZGradedSpace) (L : TransitivityLES HF HU HRel)
    (hU : ∀ i : ℤ, 0 < i → dimAt HU i = 0) (hR : ∀ i : ℤ, n - 1 < i → dimAt HRel i = 0)
    (hn : 1 ≤ n) (i : ℤ) (hi : n < i) : dimAt HF i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  unfold dimAt
  rw [← LinearMap.finrank_range_add_finrank_ker (L.f (j + 1))]
  have e1 : Module.finrank ℚ (LinearMap.range (L.f (j + 1))) = 0 := by
    have := Submodule.finrank_le (LinearMap.range (L.f (j + 1)))
    have h := hU (j + 1) (by omega); unfold dimAt at h; omega
  have e2 : Module.finrank ℚ (LinearMap.ker (L.f (j + 1))) = 0 := by
    have hx := L.exact_at_F j
    unfold IsExactAt at hx
    rw [← hx]
    have := LinearMap.finrank_range_le (L.delta j)
    have h := hR j (by omega); unfold dimAt at h; omega
  omega

theorem hfdim (HF HU HRel : ZGradedSpace) (L : TransitivityLES HF HU HRel) (j i : ℤ)
    (h : j + 1 = i) : (dimAt HF i : ℤ) =
      (Module.finrank ℚ (LinearMap.range (L.delta j)) : ℤ) +
        Module.finrank ℚ (LinearMap.range (L.f i)) := by
  subst h
  unfold dimAt
  rw [← LinearMap.finrank_range_add_finrank_ker (L.f (j + 1))]
  have hx := L.exact_at_F j
  unfold IsExactAt at hx
  rw [← hx]; push_cast; ring

theorem part3 (HF HU HRel : ZGradedSpace) (a : ℤ) (len : ℕ) (L : TransitivityLES HF HU HRel)
    (hF : IsSupportedIn HF a len) (hR : IsSupportedIn HRel a len) :
    virtualDim HF a len = virtualDim HU a len - virtualDim HRel a len := by
  set c : ℤ → ℤ := fun i => (Module.finrank ℚ (LinearMap.range (L.delta i)) : ℤ) with hc
  have hU : ∀ i, (dimAt HU i : ℤ) = Module.finrank ℚ (LinearMap.range (L.f i)) +
      Module.finrank ℚ (LinearMap.range (L.g i)) := by
    intro i
    unfold dimAt
    rw [← LinearMap.finrank_range_add_finrank_ker (L.g i)]
    have hx := L.exact_at_U i
    unfold IsExactAt at hx
    rw [← hx]; push_cast; ring
  have hRl : ∀ i, (dimAt HRel i : ℤ) = Module.finrank ℚ (LinearMap.range (L.g i)) + c i := by
    intro i
    unfold dimAt
    rw [← LinearMap.finrank_range_add_finrank_ker (L.delta i)]
    have hx := L.exact_at_Rel i
    unfold IsExactAt at hx
    rw [← hx]; simp only [hc]; push_cast; ring
  have h0 : c (a - 1) = 0 := by
    have h1 := LinearMap.finrank_range_le (L.delta (a - 1))
    have h2 := hR (a - 1) (Or.inl (by omega))
    unfold dimAt at h2
    simp only [hc]; omega
  have h1 : c (a + len - 1) = 0 := by
    have e1 := Submodule.finrank_le (LinearMap.range (L.delta (a + len - 1)))
    have e2 := hF (a + len - 1 + 1) (Or.inr (by omega))
    unfold dimAt at e2
    simp only [hc]; omega
  have key := telescope0 a c len h0 h1
  unfold virtualDim
  rw [← sub_eq_zero, sub_sub_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← key]
  apply Finset.sum_congr rfl
  intro k _
  rw [hU, hRl, hfdim HF HU HRel L (a + k - 1) (a + k) (by ring)]
  simp only [hc]; ring

def mkG (n : ℤ → ℕ) : ZGradedSpace where
  space i := Fin (n i) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

theorem dimAt_mkG (n : ℤ → ℕ) (i : ℤ) : dimAt (mkG n) i = n i := by
  show Module.finrank ℚ (Fin (n i) → ℚ) = n i
  exact Module.finrank_fin_fun ℚ

def zeroCx (n : ℤ → ℕ) : CochainComplex where
  toZGradedSpace := mkG n
  d _ := 0
  d_comp_d _ := LinearMap.comp_zero _

theorem cohomDim_zeroCx (n : ℤ → ℕ) (i : ℤ) : cohomDim (zeroCx n) i = n i := by
  unfold cohomDim
  show Module.finrank ℚ (LinearMap.ker (0 : (Fin (n i) → ℚ) →ₗ[ℚ] (Fin (n (i + 1)) → ℚ))) -
    Module.finrank ℚ (LinearMap.range (0 : (Fin (n (i - 1)) → ℚ) →ₗ[ℚ] (Fin (n (i - 1 + 1)) → ℚ)))
      = n i
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot,
    Module.finrank_fin_fun]
  simp

theorem zSign_neg_nat (p : ℕ) : zSign (-(p : ℤ)) = (-1) ^ p := by
  induction p with
  | zero => simp [zSign]
  | succ p ih =>
    have h := zSign_succ (-((p + 1 : ℕ) : ℤ))
    have e : -((p + 1 : ℕ) : ℤ) + 1 = -(p : ℤ) := by push_cast; ring
    rw [e, ih] at h
    rw [pow_succ]
    linarith

theorem part4 (p : ℕ) : ∃ C : CochainComplex,
      IsSupportedIn C.toZGradedSpace (-(p : ℤ)) (p + 2) ∧
      cohomDim C (-(p : ℤ)) = 1 ∧
      (∀ i : ℤ, i ≠ -(p : ℤ) → cohomDim C i = 0) ∧
      cohomVirtualDim C (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p := by
  refine ⟨zeroCx (fun i => if i = -(p : ℤ) then 1 else 0), ?_, ?_, ?_, ?_⟩
  · intro i hi
    show dimAt (mkG _) i = 0
    rw [dimAt_mkG]
    have : i ≠ -(p : ℤ) := by omega
    simp [this]
  · rw [cohomDim_zeroCx]; simp
  · intro i hi; rw [cohomDim_zeroCx]; simp [hi]
  · unfold cohomVirtualDim
    rw [Finset.sum_eq_single 0]
    · rw [cohomDim_zeroCx]; simp [zSign_neg_nat]
    · intro k _ hk
      rw [cohomDim_zeroCx]
      have : -(p : ℤ) + (k : ℤ) ≠ -(p : ℤ) := by omega
      simp [this]
    · intro h; simp at h

def pad (n m : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun x j := if h : (j : ℕ) < n then x ⟨j, h⟩ else 0
  map_add' x y := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem pad_range_top (n m : ℕ) (h : m ≤ n) : LinearMap.range (pad n m) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  refine ⟨fun j => if h' : (j : ℕ) < m then y ⟨j, h'⟩ else 0, ?_⟩
  funext j
  simp only [pad, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (j : ℕ) < n := by omega
  simp [h1, j.isLt]

theorem pad_ker_bot (n m : ℕ) (h : n ≤ m) : LinearMap.ker (pad n m) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  funext j
  have := congrFun hx ⟨j, by omega⟩
  simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, j.isLt] at this
  simpa using this

theorem pad_range_bot (n m : ℕ) (h : n = 0) : LinearMap.range (pad n m) = ⊥ := by
  subst h
  rw [LinearMap.range_eq_bot]
  ext x j
  simp [pad]

theorem pad_ker_top_cod (n m : ℕ) (h : m = 0) : LinearMap.ker (pad n m) = ⊤ := by
  subst h
  rw [LinearMap.ker_eq_top]
  ext x j
  exact j.elim0

theorem pad_ker_top_dom (n m : ℕ) (h : n = 0) : LinearMap.ker (pad n m) = ⊤ := by
  subst h
  rw [LinearMap.ker_eq_top]
  ext x j
  simp [pad]

theorem part5 (d g : ℕ) : ∃ (HF HU HRel : ZGradedSpace),
      Nonempty (TransitivityLES HF HU HRel) ∧
      IsSupportedIn HF 0 2 ∧ IsSupportedIn HU 0 2 ∧ IsSupportedIn HRel 0 2 ∧
      dimAt HU 0 = d ∧ dimAt HU 1 = 0 ∧
      dimAt HRel 0 = g ∧ dimAt HRel 1 = 0 ∧
      dimAt HF 0 = d ∧ dimAt HF 1 = g ∧
      virtualDim HF 0 2 = (d : ℤ) - (g : ℤ) := by
  let nF : ℤ → ℕ := fun i => if i = 0 then d else if i = 1 then g else 0
  let nU : ℤ → ℕ := fun i => if i = 0 then d else 0
  let nR : ℤ → ℕ := fun i => if i = 0 then g else 0
  have L : TransitivityLES (mkG nF) (mkG nU) (mkG nR) :=
    { f := fun i => pad (nF i) (nU i)
      g := fun _ => 0
      delta := fun i => pad (nR i) (nF (i + 1))
      exact_at_U := by
        intro i
        show LinearMap.range (pad (nF i) (nU i)) = LinearMap.ker (0 : (Fin (nU i) → ℚ) →ₗ[ℚ] (Fin (nR i) → ℚ))
        rw [LinearMap.ker_zero, pad_range_top]
        simp only [nF, nU]; split_ifs <;> omega
      exact_at_Rel := by
        intro i
        show LinearMap.range (0 : (Fin (nU i) → ℚ) →ₗ[ℚ] (Fin (nR i) → ℚ)) = LinearMap.ker (pad (nR i) (nF (i + 1)))
        rw [LinearMap.range_zero, pad_ker_bot]
        simp only [nF, nR]; split_ifs <;> omega
      exact_at_F := by
        intro i
        show LinearMap.range (pad (nR i) (nF (i + 1))) = LinearMap.ker (pad (nF (i + 1)) (nU (i + 1)))
        by_cases h0 : i = 0
        · rw [pad_range_top, pad_ker_top_cod]
          · simp only [nU]; split_ifs <;> omega
          · simp only [nF, nR]; split_ifs <;> omega
        by_cases h1 : i = -1
        · rw [pad_range_bot, pad_ker_bot]
          · simp only [nU, nF]; split_ifs <;> omega
          · simp only [nR]; split_ifs <;> omega
        · rw [pad_range_top, pad_ker_top_dom]
          · simp only [nF]; split_ifs <;> omega
          · simp only [nF]; split_ifs <;> omega }
  refine ⟨mkG nF, mkG nU, mkG nR, ⟨L⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [dimAt_mkG]; simp only [nF]; split_ifs <;> omega
  · intro i hi; rw [dimAt_mkG]; simp only [nU]; split_ifs <;> omega
  · intro i hi; rw [dimAt_mkG]; simp only [nR]; split_ifs <;> omega
  simp only [dimAt_mkG, nF, nU, nR, virtualDim, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [zSign]
  ring

end OMA.X172W2A

open OMA.X172W2A in
theorem OMA.solution : type_of% @OMA.S_mo_370314.main := by
  refine ⟨fun C a len hs => part1 C a len hs, ?_, ?_, fun p => part4 p, fun d g => part5 d g⟩
  · intro n HF HU HRel hn hL hU hR i hi
    exact part2 n HF HU HRel hL.some hU hR hn i hi
  · intro HF HU HRel a len hL hF _ hR
    exact part3 HF HU HRel a len hL.some hF hR
