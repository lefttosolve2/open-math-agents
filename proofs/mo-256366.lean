import OMAStatements.S_mo_256366
import Mathlib

open Matrix OMA.S_mo_256366
open scoped Matrix

private theorem necessary {n : ℕ} {lo hi B : ℤ} (hlh : lo ≤ hi) (hf : Feasible n lo hi B) :
    hi - lo ≤ 2 * B := by
  obtain ⟨A, b, j, hA, _, hbound⟩ := hf
  let e : Fin n → ℤ := Pi.single j 1
  have he : cramer A e ≠ 0 := by
    intro he
    have h := congrArg (fun v : Fin n → ℤ => (A *ᵥ v) j) he
    exact hA (by simpa [e] using h)
  obtain ⟨i, hci⟩ : ∃ i, cramer A e i ≠ 0 := by
    by_contra! hn
    exact he (funext hn)
  have hvec : Function.update b j hi - Function.update b j lo = (hi - lo) • e := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [e]
    · simp [e, hk, Function.update_of_ne, Pi.single_eq_of_ne]
  have hdiff := congrArg (fun v : Fin n → ℤ => cramer A v i) hvec
  have hdiff' : cramer A (Function.update b j hi) i - cramer A (Function.update b j lo) i =
      (hi - lo) * cramer A e i := by
    simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hdiff
  have hi' : 1 ≤ |cramer A e i| := by
    have : 0 < |cramer A e i| := abs_pos.mpr hci
    omega
  have hm : hi - lo ≤ |(hi - lo) * cramer A e i| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlh)]
    calc
      hi - lo = (hi - lo) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hlh)
  rw [← hdiff'] at hm
  have hu := abs_le.mp (hbound hi ⟨hlh, le_rfl⟩ i)
  have hl := abs_le.mp (hbound lo ⟨le_rfl, hlh⟩ i)
  have h := abs_le.mp (show
      |cramer A (Function.update b j hi) i - cramer A (Function.update b j lo) i| ≤ 2 * B from
    abs_le.mpr ⟨by linarith, by linarith⟩)
  exact hm.trans (abs_le.mpr h)

private theorem twoDimensional (lo hi B : ℤ) (hB : 1 ≤ B) (hw : hi - lo ≤ 2 * B) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ) (j : Fin 2),
      A.det = 1 ∧ Works A b j lo hi B := by
  let c := lo + B
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, c; 0, 1]
  let b : Fin 2 → ℤ := ![0, 1]
  have hA : A.det = 1 := by simp [A, det_fin_two]
  refine ⟨A, b, 0, hA, by simp [hA], by simpa [hA] using hB, ?_⟩
  intro a ha i
  have h0 : cramer A (Function.update b 0 a) 0 = a - c := by
    simp [cramer_apply, det_fin_two, A, b]
  have h1 : cramer A (Function.update b 0 a) 1 = 1 := by
    simp [cramer_apply, det_fin_two, A, b]
  fin_cases i
  · change |cramer A (Function.update b 0 a) 0| ≤ B
    rw [h0, abs_le]
    dsimp [c]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · change |cramer A (Function.update b 0 a) 1| ≤ B
    simpa [h1] using hB

theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro lo hi B hle hB
  refine ⟨⟨?_, ?_⟩, ?_, twoDimensional lo hi B hB⟩
  · rintro ⟨n, hn⟩
    exact necessary hle hn
  · intro hw
    obtain ⟨A, b, j, _, h⟩ := twoDimensional lo hi B hB hw
    exact ⟨2, A, b, j, h⟩
  · constructor
    · rintro ⟨A, b, j, _, _, hb⟩
      have h (a : ℤ) (ha : a ∈ Set.Icc lo hi) : |a| ≤ B := by
        simpa [cramer_subsingleton_apply] using hb a ha j
      exact ⟨h lo ⟨le_rfl, hle⟩, h hi ⟨hle, le_rfl⟩⟩
    · rintro ⟨hl, hu⟩
      refine ⟨1, 0, 0, by simp, by simpa using hB, ?_⟩
      intro a ha i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have hb : |a| ≤ B :=
        abs_le.mpr ⟨(abs_le.mp hl).1.trans ha.1, ha.2.trans (abs_le.mp hu).2⟩
      simpa [cramer_subsingleton_apply] using hb
