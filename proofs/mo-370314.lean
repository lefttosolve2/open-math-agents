import OMAStatements.S_mo_370314
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

open OMA.S_mo_370314

namespace OMA.P_mo_370314

lemma sign_succ (i : ℤ) : zSign (i + 1) = -zSign i := by
  unfold zSign
  split <;> split <;> omega

lemma sign_neg_nat (p : ℕ) : zSign (-(p : ℤ)) = (-1 : ℤ) ^ p := by
  rw [neg_one_pow_eq_pow_mod_two]
  have h : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h with h | h
  · rw [h, pow_zero, zSign, if_pos (by omega)]
  · rw [h, pow_one, zSign, if_neg (by omega)]

def alt (a : ℤ) (n : ℕ) (v : ℤ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range n, zSign (a + (k : ℤ)) * v (a + (k : ℤ))

lemma alt_sub (a : ℤ) (n : ℕ) (v w : ℤ → ℤ) :
    alt a n (fun i => v i - w i) = alt a n v - alt a n w := by
  simp [alt, mul_sub, Finset.sum_sub_distrib]

lemma alt_adjacent (a : ℤ) (n : ℕ) (r : ℤ → ℤ) :
    alt a n (fun i => r i + r (i + 1)) =
      zSign a * r a - zSign (a + n) * r (a + n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    simp only [alt] at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc, sign_succ]
    ring

lemma exact_dim {A B D : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup D] [Module ℚ D] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] D}
    (h : IsExactAt f g) :
    Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.range g) =
      Module.finrank ℚ B := by
  rw [show LinearMap.range f = LinearMap.ker g from h, add_comm]
  exact g.finrank_range_add_finrank_ker

lemma cohom_calc (C : CochainComplex) (j i : ℤ) (h : j + 1 = i) :
    cohomDim C i + Module.finrank ℚ (LinearMap.range (C.d j)) +
      Module.finrank ℚ (LinearMap.range (C.d i)) = dimAt C.toZGradedSpace i := by
  subst i
  have hr := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (C.d_comp_d j))
  have hd := (C.d (j + 1)).finrank_range_add_finrank_ker
  have he := congrArg (fun k => Module.finrank ℚ (LinearMap.range (C.d k)))
    (show j + 1 - 1 = j by omega)
  change Module.finrank ℚ (LinearMap.ker (C.d (j + 1))) -
      Module.finrank ℚ (LinearMap.range (C.d (j + 1 - 1))) + _ + _ =
        Module.finrank ℚ (C.space (j + 1))
  omega

def single (j : ℤ) (m : ℕ) : ZGradedSpace where
  space i := Fin (if i = j then m else 0) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

@[simp] lemma dim_single (j : ℤ) (m : ℕ) (i : ℤ) :
    dimAt (single j m) i = if i = j then m else 0 := by
  exact Module.finrank_fin_fun ℚ

def zeroComplex (H : ZGradedSpace) : CochainComplex where
  toZGradedSpace := H
  d _ := 0
  d_comp_d _ := by simp

@[simp] lemma cohom_zero (H : ZGradedSpace) (i : ℤ) :
    cohomDim (zeroComplex H) i = dimAt H i := by
  change Module.finrank ℚ (LinearMap.ker (0 : H.space i →ₗ[ℚ] H.space (i + 1))) -
    Module.finrank ℚ (LinearMap.range (0 : H.space (i - 1) →ₗ[ℚ] H.space (i - 1 + 1))) =
      Module.finrank ℚ (H.space i)
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot, Nat.sub_zero]

def combined (U R : ZGradedSpace) : ZGradedSpace where
  space i := U.space i × R.space (i - 1)
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

@[simp] lemma dim_combined (U R : ZGradedSpace) (i : ℤ) :
    dimAt (combined U R) i = dimAt U i + dimAt R (i - 1) :=
  Module.finrank_prod

def degreeEquiv (R : ZGradedSpace) {i j : ℤ} (h : i = j) :
    R.space i ≃ₗ[ℚ] R.space j := by
  subst j
  exact LinearEquiv.refl ℚ _

def combinedLES (U R : ZGradedSpace) : TransitivityLES (combined U R) U R where
  f i := LinearMap.fst ℚ (U.space i) (R.space (i - 1))
  g _ := 0
  delta i := (LinearMap.inr ℚ (U.space (i + 1)) (R.space (i + 1 - 1))).comp
    (degreeEquiv R (by omega : i = i + 1 - 1)).toLinearMap
  exact_at_U i := by
    change LinearMap.range (LinearMap.fst ℚ (U.space i) (R.space (i - 1))) =
      LinearMap.ker (0 : U.space i →ₗ[ℚ] R.space i)
    rw [Submodule.range_fst, LinearMap.ker_zero]
  exact_at_Rel i := by
    change LinearMap.range (0 : U.space i →ₗ[ℚ] R.space i) =
      LinearMap.ker ((LinearMap.inr ℚ (U.space (i + 1)) (R.space (i + 1 - 1))).comp
        (degreeEquiv R (by omega : i = i + 1 - 1)).toLinearMap)
    rw [LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot]
    exact (by
      intro x y h
      exact (degreeEquiv R _).injective (congrArg Prod.snd h))
  exact_at_F i := by
    change LinearMap.range ((LinearMap.inr ℚ (U.space (i + 1)) (R.space (i + 1 - 1))).comp
      (degreeEquiv R (by omega : i = i + 1 - 1)).toLinearMap) =
        LinearMap.ker (LinearMap.fst ℚ (U.space (i + 1)) (R.space (i + 1 - 1)))
    rw [LinearMap.ker_fst]
    ext x
    simp only [LinearMap.mem_range, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := (degreeEquiv R (by omega : i = i + 1 - 1)).surjective y
      exact ⟨z, rfl⟩

end OMA.P_mo_370314

open OMA.P_mo_370314

theorem OMA.solution : type_of% @OMA.S_mo_370314.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C a n hs
    let r (i : ℤ) : ℤ := Module.finrank ℚ (LinearMap.range (C.d (i - 1)))
    have hr (i : ℤ) : (dimAt C.toZGradedSpace i : ℤ) - cohomDim C i =
        r i + r (i + 1) := by
      have h := cohom_calc C (i - 1) i (by omega)
      have he := congrArg (fun k => Module.finrank ℚ (LinearMap.range (C.d k)))
        (show i + 1 - 1 = i by omega)
      dsimp only [r]
      omega
    have hz (i : ℤ) (hi : dimAt C.toZGradedSpace (i - 1) = 0) : r i = 0 := by
      have h := (C.d (i - 1)).finrank_range_le
      change Module.finrank ℚ (LinearMap.range (C.d (i - 1))) ≤
        dimAt C.toZGradedSpace (i - 1) at h
      simp [r, show Module.finrank ℚ (LinearMap.range (C.d (i - 1))) = 0 by omega]
    have hb : r (a + n) = 0 := by
      have h := (LinearMap.range (C.d (a + n - 1))).finrank_le
      have heq : a + n - 1 + 1 = a + n := by omega
      have hh := h.trans_eq ((congrArg (dimAt C.toZGradedSpace) heq).trans
        (hs (a + n) (Or.inr le_rfl)))
      simp [r, Nat.eq_zero_of_le_zero hh]
    have ht := alt_adjacent a n r
    rw [hz a (hs _ (Or.inl (by omega))), hb] at ht
    simp only [mul_zero, sub_zero, ← hr, alt_sub] at ht
    exact (sub_eq_zero.mp ht).symm
  · intro n F U R hn ⟨L⟩ hu hr i hi
    have aux (j : ℤ) (hji : j + 1 = i) : dimAt F i = 0 := by
      subst i
      have h₁ := (L.delta j).finrank_range_le
      have h₂ := (LinearMap.range (L.f (j + 1))).finrank_le
      have h₃ := exact_dim (L.exact_at_F j)
      change _ ≤ dimAt R j at h₁
      change _ ≤ dimAt U (j + 1) at h₂
      change _ = dimAt F (j + 1) at h₃
      rw [hr j (by omega)] at h₁
      rw [hu (j + 1) (by omega)] at h₂
      omega
    exact aux (i - 1) (by omega)
  · intro F U R a n ⟨L⟩ hF _ hs
    let r (i : ℤ) : ℤ := Module.finrank ℚ (LinearMap.range (L.delta (i - 1)))
    have hr (i : ℤ) : (dimAt F i : ℤ) - (dimAt U i - (dimAt R i : ℤ)) =
        r i + r (i + 1) := by
      have aux (j : ℤ) (h : j + 1 = i) :
          (dimAt F i : ℤ) - (dimAt U i - (dimAt R i : ℤ)) = r i + r (i + 1) := by
        subst i
        have h₁ := exact_dim (L.exact_at_F j)
        have h₂ := exact_dim (L.exact_at_U (j + 1))
        have h₃ := exact_dim (L.exact_at_Rel (j + 1))
        change _ = dimAt F (j + 1) at h₁
        change _ = dimAt U (j + 1) at h₂
        change _ = dimAt R (j + 1) at h₃
        have he₁ := congrArg (fun k => Module.finrank ℚ (LinearMap.range (L.delta k)))
          (show j + 1 - 1 = j by omega)
        have he₂ := congrArg (fun k => Module.finrank ℚ (LinearMap.range (L.delta k)))
          (show j + 1 + 1 - 1 = j + 1 by omega)
        dsimp only [r]
        omega
      exact aux (i - 1) (by omega)
    have hz (i : ℤ) (hi : i - 1 < a ∨ a + (n : ℤ) ≤ i - 1) : r i = 0 := by
      have h := (L.delta (i - 1)).finrank_range_le
      change _ ≤ dimAt R (i - 1) at h
      rw [hs _ hi] at h
      simp [r, Nat.eq_zero_of_le_zero h]
    have hb : r (a + n) = 0 := by
      have h := (LinearMap.range (L.delta (a + n - 1))).finrank_le
      have heq : a + n - 1 + 1 = a + n := by omega
      have hh := h.trans_eq ((congrArg (dimAt F) heq).trans (hF (a + n) (Or.inr le_rfl)))
      simp [r, Nat.eq_zero_of_le_zero hh]
    have ht := alt_adjacent a n r
    rw [hz a (Or.inl (by omega)), hb] at ht
    simp only [mul_zero, sub_zero, ← hr, alt_sub] at ht
    exact sub_eq_zero.mp ht
  · intro p
    refine ⟨zeroComplex (single (-(p : ℤ)) 1), ?_, by simp, ?_, ?_⟩
    · intro i hi
      change dimAt (single (-(p : ℤ)) 1) i = 0
      have h : i ≠ -(p : ℤ) := by omega
      simp [h]
    · intro i hi
      simp [hi]
    · unfold cohomVirtualDim
      rw [Finset.sum_eq_single (0 : ℕ)]
      · simpa using sign_neg_nat p
      · intro k _ hk
        have h : -(p : ℤ) + (k : ℤ) ≠ -(p : ℤ) := by omega
        simp [h]
      · simp
  · intro d g
    let U := single 0 d
    let R := single 0 g
    refine ⟨combined U R, U, R, ⟨combinedLES U R⟩, ?_, ?_, ?_,
      by simp [U], by simp [U], by simp [R], by simp [R],
      by norm_num [U, R], by norm_num [U, R], ?_⟩
    · intro i hi
      have h₀ : i ≠ 0 := by omega
      have h₁ : i - 1 ≠ 0 := by omega
      simp [U, R, h₀, h₁]
    · intro i hi
      have h : i ≠ 0 := by omega
      simp [U, h]
    · intro i hi
      have h : i ≠ 0 := by omega
      simp [R, h]
    · unfold virtualDim
      norm_num [Finset.sum_range_succ, U, R, zSign, sub_eq_add_neg]
