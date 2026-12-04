import OMAStatements.S_mo_196474
import Mathlib

namespace OMA.X_mo_196474
open OMA.S_mo_196474

lemma ua (a b : ℚ_[3]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := Padic.nonarchimedean a b

lemma lt_add {a b : ℚ_[3]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (ua a b) (max_lt ha hb)

lemma le_add {a b : ℚ_[3]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (ua a b) (max_le ha hb)

lemma mul_lt {a b : ℚ_[3]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ < 1 := by simpa using hb

lemma smul_le (c : ℤ_[3]) (y : ℚ_[3]) : ‖c • y‖ ≤ ‖y‖ := by
  rw [Algebra.smul_def, norm_mul]
  have h : ‖algebraMap ℤ_[3] ℚ_[3] c‖ ≤ 1 := by
    have e : algebraMap ℤ_[3] ℚ_[3] c = (c : ℚ_[3]) := rfl
    rw [e, ← PadicInt.norm_def]; exact c.norm_le_one
  calc ‖algebraMap ℤ_[3] ℚ_[3] c‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖y‖ := one_mul _

lemma n3 : ‖(3 : ℚ_[3])‖ < 1 := by
  have := Padic.norm_p_lt_one (p := 3)
  simpa using this


abbrev V := Fin 3 → ℚ_[3]

lemma sub_lt {a b : ℚ_[3]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]; exact lt_add ha (by rwa [norm_neg])

noncomputable def LA : Submodule ℤ_[3] V where
  carrier := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 - x 1‖ < 1 ∧ ‖x 1 - x 2‖ < 1}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun i => le_add (hx1 i) (hy1 i), ?_, ?_⟩
    · have e : (x + y) 0 - (x + y) 1 = (x 0 - x 1) + (y 0 - y 1) := by simp; ring
      rw [e]; exact lt_add hx2 hy2
    · have e : (x + y) 1 - (x + y) 2 = (x 1 - x 2) + (y 1 - y 2) := by simp; ring
      rw [e]; exact lt_add hx3 hy3
  zero_mem' := by refine ⟨fun i => by simp, by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun i => le_trans (smul_le c (x i)) (hx1 i), ?_, ?_⟩
    · have e : (c • x) 0 - (c • x) 1 = c • (x 0 - x 1) := by simp [smul_sub]
      rw [e]; exact lt_of_le_of_lt (smul_le _ _) hx2
    · have e : (c • x) 1 - (c • x) 2 = c • (x 1 - x 2) := by simp [smul_sub]
      rw [e]; exact lt_of_le_of_lt (smul_le _ _) hx3

noncomputable def LB : Submodule ℤ_[3] V where
  carrier := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 + x 1 + x 2‖ < 1}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i => le_add (hx1 i) (hy1 i), ?_⟩
    have e : (x + y) 0 + (x + y) 1 + (x + y) 2 = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by
      simp; ring
    rw [e]; exact lt_add hx2 hy2
  zero_mem' := by refine ⟨fun i => by simp, by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun i => le_trans (smul_le c (x i)) (hx1 i), ?_⟩
    have e : (c • x) 0 + (c • x) 1 + (c • x) 2 = c • (x 0 + x 1 + x 2) := by simp [smul_add]
    rw [e]; exact lt_of_le_of_lt (smul_le _ _) hx2

lemma memA (x : V) : x ∈ LA ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 - x 1‖ < 1 ∧ ‖x 1 - x 2‖ < 1 := Iff.rfl
lemma memB (x : V) : x ∈ LB ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 + x 1 + x 2‖ < 1 := Iff.rfl

noncomputable def intSub : Submodule ℤ_[3] V :=
  LinearMap.range (LinearMap.pi fun i : Fin 3 =>
    (Algebra.linearMap ℤ_[3] ℚ_[3]).comp (LinearMap.proj i))

lemma full_of (L : Submodule ℤ_[3] V) (h1 : ∀ x ∈ L, ∀ i, ‖x i‖ ≤ 1)
    (h2 : ∀ i, (Pi.single i (3 : ℚ_[3]) : V) ∈ L) : Full L := by
  constructor
  · have hle : L ≤ intSub := by
      intro x hx
      refine ⟨fun i => ⟨x i, h1 x hx i⟩, ?_⟩
      funext i
      rfl
    have hf : Module.Finite ℤ_[3] intSub := Module.Finite.range _
    have hr : IsNoetherianRing ℤ_[3] := inferInstance
    have hn : IsNoetherian ℤ_[3] intSub := isNoetherian_of_isNoetherianRing_of_finite _ _
    have hn2 := isNoetherian_of_le hle
    infer_instance
  · rw [eq_top_iff]
    intro v _
    have e : v = ∑ i, (v i / 3) • (Pi.single i (3 : ℚ_[3]) : V) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (h2 i))

lemma fullA : Full LA := by
  refine full_of LA (fun x hx => hx.1) ?_
  intro i
  have h3 := n3
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> (try intro j) <;> (try fin_cases j) <;>
    simp [h3.le, h3]

lemma fullB : Full LB := by
  refine full_of LB (fun x hx => hx.1) ?_
  intro i
  have h3 := n3
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> (try intro j) <;> (try fin_cases j) <;>
    simp [h3.le, h3]

def C (w : V) : Prop :=
  ‖w 0‖ = 1 ∧ ‖w 1‖ = 1 ∧ ‖w 2‖ = 1 ∧ ‖w 0 - w 1‖ < 1 ∧ ‖w 1 - w 2‖ < 1

lemma C_norm {w : V} (hw : C w) (i : Fin 3) : ‖w i‖ = 1 := by
  obtain ⟨h0, h1, h2, -, -⟩ := hw
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma C_ne {w : V} (hw : C w) (i : Fin 3) : w i ≠ 0 := by
  intro e; have := C_norm hw i; rw [e, norm_zero] at this; norm_num at this

lemma norm_one_of {a : ℚ_[3]} (ha : a ≠ 0) (h1 : ‖a‖ ≤ 1) (h2 : ‖a⁻¹‖ ≤ 1) : ‖a‖ = 1 := by
  rw [norm_inv] at h2
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have := (inv_le_one₀ hp).mp h2
  linarith

lemma C_inv {w : V} (hw : C w) : C (fun i => (w i)⁻¹) := by
  have n0 := C_ne hw 0
  have n1 := C_ne hw 1
  have n2 := C_ne hw 2
  obtain ⟨h0, h1, h2, h01, h12⟩ := hw
  refine ⟨by simp [h0], by simp [h1], by simp [h2], ?_, ?_⟩
  · show ‖(w 0)⁻¹ - (w 1)⁻¹‖ < 1
    rw [inv_sub_inv n0 n1, norm_div, norm_mul, h0, h1, norm_sub_rev]; simpa using h01
  · show ‖(w 1)⁻¹ - (w 2)⁻¹‖ < 1
    rw [inv_sub_inv n1 n2, norm_div, norm_mul, h1, h2, norm_sub_rev]; simpa using h12

lemma fwdA {w : V} (hw : C w) (x : V) (hx : x ∈ LA) : (fun i => w i * x i) ∈ LA := by
  have hn := C_norm hw
  obtain ⟨-, -, -, h01, h12⟩ := hw
  obtain ⟨x1, x01, x12⟩ := hx
  refine ⟨fun i => ?_, ?_, ?_⟩
  · show ‖w i * x i‖ ≤ 1
    rw [norm_mul, hn i, one_mul]; exact x1 i
  · show ‖w 0 * x 0 - w 1 * x 1‖ < 1
    have e : w 0 * x 0 - w 1 * x 1 = w 0 * (x 0 - x 1) + x 1 * (w 0 - w 1) := by ring
    rw [e]
    exact lt_add (by rw [norm_mul, hn 0, one_mul]; exact x01) (mul_lt (x1 1) h01)
  · show ‖w 1 * x 1 - w 2 * x 2‖ < 1
    have e : w 1 * x 1 - w 2 * x 2 = w 1 * (x 1 - x 2) + x 2 * (w 1 - w 2) := by ring
    rw [e]
    exact lt_add (by rw [norm_mul, hn 1, one_mul]; exact x12) (mul_lt (x1 2) h12)

lemma fwdB {w : V} (hw : C w) (x : V) (hx : x ∈ LB) : (fun i => w i * x i) ∈ LB := by
  have hn := C_norm hw
  obtain ⟨-, -, -, h01, h12⟩ := hw
  obtain ⟨x1, xs⟩ := hx
  refine ⟨fun i => ?_, ?_⟩
  · show ‖w i * x i‖ ≤ 1
    rw [norm_mul, hn i, one_mul]; exact x1 i
  · show ‖w 0 * x 0 + w 1 * x 1 + w 2 * x 2‖ < 1
    have e : w 0 * x 0 + w 1 * x 1 + w 2 * x 2 =
        w 0 * (x 0 + x 1 + x 2) + (x 1 * (-(w 0 - w 1)) + x 2 * (-((w 0 - w 1) + (w 1 - w 2)))) := by
      ring
    rw [e]
    refine lt_add (by rw [norm_mul, hn 0, one_mul]; exact xs) (lt_add ?_ ?_)
    · exact mul_lt (x1 1) (by rw [norm_neg]; exact h01)
    · exact mul_lt (x1 2) (by rw [norm_neg]; exact lt_add h01 h12)

lemma relA {w : V} (hw : C w) (x : V) : x ∈ LA ↔ (fun i => w i * x i) ∈ LA := by
  refine ⟨fwdA hw x, fun h => ?_⟩
  have := fwdA (C_inv hw) _ h
  have e : (fun i => (w i)⁻¹ * (w i * x i)) = x := by
    funext i; rw [← mul_assoc, inv_mul_cancel₀ (C_ne hw i), one_mul]
  exact e ▸ this

lemma relB {w : V} (hw : C w) (x : V) : x ∈ LB ↔ (fun i => w i * x i) ∈ LB := by
  refine ⟨fwdB hw x, fun h => ?_⟩
  have := fwdB (C_inv hw) _ h
  have e : (fun i => (w i)⁻¹ * (w i * x i)) = x := by
    funext i; rw [← mul_assoc, inv_mul_cancel₀ (C_ne hw i), one_mul]
  exact e ▸ this

lemma A_C (w : V) (hw : ∀ i, w i ≠ 0) (h : ∀ x, x ∈ LA ↔ (fun i => w i * x i) ∈ LA) : C w := by
  have h1 := (h (fun _ => 1)).1 ⟨fun i => by simp, by simp, by simp⟩
  have h2 := (h (fun i => (w i)⁻¹)).2
    ⟨fun i => by simp [hw i], by simp [hw 0, hw 1], by simp [hw 1, hw 2]⟩
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, -, -⟩ := h2
  have c : ∀ i, ‖w i‖ = 1 := fun i => norm_one_of (hw i) (by simpa using a1 i) (b1 i)
  exact ⟨c 0, c 1, c 2, by simpa using a2, by simpa using a3⟩

lemma B_C (w : V) (hw : ∀ i, w i ≠ 0) (h : ∀ x, x ∈ LB ↔ (fun i => w i * x i) ∈ LB) : C w := by
  have h1 := (h ![1, -1, 0]).1 ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have h2 := (h ![0, 1, -1]).1 ⟨fun i => by fin_cases i <;> simp, by simp⟩
  have h3 := (h ![(w 0)⁻¹, -(w 1)⁻¹, 0]).2
    ⟨fun i => by fin_cases i <;> simp [hw 0, hw 1], by simp [hw 0, hw 1]⟩
  have h4 := (h ![0, (w 1)⁻¹, -(w 2)⁻¹]).2
    ⟨fun i => by fin_cases i <;> simp [hw 1, hw 2], by simp [hw 1, hw 2]⟩
  have c0 : ‖w 0‖ = 1 := norm_one_of (hw 0) (by simpa using h1.1 0) (by simpa using h3.1 0)
  have c1 : ‖w 1‖ = 1 := norm_one_of (hw 1) (by simpa using h1.1 1) (by simpa using h3.1 1)
  have c2 : ‖w 2‖ = 1 := norm_one_of (hw 2) (by simpa using h2.1 2) (by simpa using h4.1 2)
  refine ⟨c0, c1, c2, ?_, ?_⟩
  · have := h1.2; simp at this; simpa [sub_eq_add_neg] using this
  · have := h2.2; simp at this; simpa [sub_eq_add_neg] using this

lemma stab (u : Fin 3 → ℚ_[3]ˣ) : Related u LA LA ↔ Related u LB LB := by
  have nz : ∀ i, (fun i => (u i : ℚ_[3])) i ≠ 0 := fun i => (u i).ne_zero
  constructor
  · intro h x; exact relB (A_C _ nz h) x
  · intro h x; exact relA (B_C _ nz h) x

lemma notRel (u : Fin 3 → ℚ_[3]ˣ) : ¬ Related u LA LB := by
  intro h
  have nz : ∀ i, (u i : ℚ_[3]) ≠ 0 := fun i => (u i).ne_zero
  have h1 := (h (fun _ => 1)).1 ⟨fun i => by simp, by simp, by simp⟩
  have h2 := (h ![(u 0 : ℚ_[3])⁻¹, -(u 1 : ℚ_[3])⁻¹, 0]).2
    ⟨fun i => by fin_cases i <;> simp [nz 0, nz 1], by simp [nz 0, nz 1]⟩
  have a : ‖(u 1 : ℚ_[3])‖ ≤ 1 := by simpa using h1.1 1
  have b : ‖(u 1 : ℚ_[3])‖⁻¹ < 1 := by simpa using h2.2.2
  have hp : 0 < ‖(u 1 : ℚ_[3])‖ := norm_pos_iff.mpr (nz 1)
  have := (inv_lt_one₀ hp).mp b
  linarith
end OMA.X_mo_196474

open OMA.S_mo_196474 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  obtain ⟨u, hu⟩ := h 3 (by norm_num) 3 OMA.X_mo_196474.LA OMA.X_mo_196474.LB OMA.X_mo_196474.fullA OMA.X_mo_196474.fullB OMA.X_mo_196474.stab
  exact OMA.X_mo_196474.notRel u hu
