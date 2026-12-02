import OMAStatements.S_mo_458595
import Mathlib
open OMA.S_mo_458595
private lemma smem (a : k) : cm a 0 ∈ splitLie := by
  have h := splitLie.smul_mem a (Submodule.subset_span (Set.mem_singleton (cm 1 0)) : cm 1 0 ∈ splitLie)
  convert h using 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cm]
private lemma nmem (a : k) : cm 0 a ∈ normLie := by
  constructor
  · have h := (Submodule.span k {cm 1 0, cm 0 1}).smul_mem a (Submodule.subset_span (by simp) : cm 0 1 ∈ Submodule.span k {cm 1 0, cm 0 1})
    rw [show cm 0 a = a • cm 0 1 by ext i j <;> fin_cases i <;> fin_cases j <;> simp [cm]]
    exact h
  · simp [LinearMap.mem_ker, Matrix.trace, Fin.sum_univ_two, cm]
private lemma sform (x : splitLie) : cm (x.val 0 0) 0 = x.val := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  rw [← ha]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cm]
private lemma nform (x : normLie) : cm 0 (x.val 1 0) = x.val := by
  have h : x.val ∈ Submodule.span k {cm 1 0, cm 0 1} := x.property.1
  rw [Submodule.mem_span_insert] at h
  obtain ⟨a,y,hy,he⟩ := h
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hy
  have ht := x.property.2
  change Matrix.trace x.val = 0 at ht
  rw [he, ← hb] at ht ⊢
  clear he hb hy x y
  revert ht; revert a b; decide
set_option maxHeartbeats 800000 in
private def iso : splitLie ≃ₗ[k] normLie where
  toFun x := ⟨_, nmem (x.val 0 0)⟩
  invFun x := ⟨_, smem (x.val 1 0)⟩
  left_inv x := Subtype.ext (sform x)
  right_inv x := Subtype.ext (nform x)
  map_add' x y := Subtype.ext ((by decide : ∀ a b : k, cm 0 (a+b) = cm 0 a + cm 0 b) (x.val 0 0) (y.val 0 0))
  map_smul' a x := Subtype.ext ((by decide : ∀ a b : k, cm 0 (a*b) = a • cm 0 b) a (x.val 0 0))
theorem OMA.solution : type_of% @OMA.S_mo_458595.main := by
  constructor
  · refine ⟨iso, fun x y => ⟨0, ?_, ?_⟩⟩
    · rw [← sform x, ← sform y]; generalize x.val 0 0 = a; generalize y.val 0 0 = b; revert a b; decide <;> ring
    · rw [map_zero, ← nform (iso x), ← nform (iso y)]; generalize (iso x).val 1 0 = a; generalize (iso y).val 1 0 = b; revert a b; decide
  · rintro ⟨f, -, hf⟩
    let x : splitLie := ⟨_, smem 1⟩
    obtain ⟨y,hy,he⟩ := hf x
    have hxy : y = x := Subtype.ext (hy.trans (by decide : (cm 1 0)^3 = cm 1 0))
    subst y
    have h := nform (f x)
    rw [← h] at he
    have hz : ∀ a : k, cm 0 a = (cm 0 a)^3 → cm 0 a = 0 := by decide
    have h0 : f x = 0 := Subtype.ext (h.symm.trans (hz _ he))
    have hx := f.injective (h0.trans f.map_zero.symm)
    exact (by decide : cm 1 0 ≠ 0) (congrArg Subtype.val hx)
