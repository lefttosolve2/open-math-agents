import OMAStatements.S_mo_334850
import Mathlib

namespace OMA.Sol334850

open OMA.S_mo_334850

def stepAux : ℕ → ℕ → List ℕ → List ℕ
  | _, prev, [] => [prev]
  | k, prev, x :: xs => (k * x + prev) :: stepAux (k + 1) x xs

def rowN : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stepAux 0 0 (rowN n)

def alt : ℕ → List ℕ → ℤ
  | _, [] => 0
  | k, x :: xs => (-1) ^ k * (x : ℤ) + alt (k + 1) xs

theorem stepAux_spec (n : ℕ) : ∀ m k : ℕ,
    stepAux (k + 1) (Nat.stirlingSecond n k)
        ((List.range' (k + 1) m).map (Nat.stirlingSecond n))
      = (List.range' (k + 1) m).map (Nat.stirlingSecond (n + 1))
        ++ [Nat.stirlingSecond n (k + m)]
  | 0, k => by simp [stepAux]
  | m + 1, k => by
    have ih := stepAux_spec n m (k + 1)
    have e : k + 1 + m = k + (m + 1) := by omega
    simp only [List.range'_succ, List.map_cons, stepAux, List.cons_append]
    rw [ih, e, ← Nat.stirlingSecond_succ_succ]

theorem rowN_spec : ∀ n : ℕ, rowN n = (List.range' 0 (n + 1)).map (Nat.stirlingSecond n)
  | 0 => by simp [rowN]
  | n + 1 => by
    have h0 : Nat.stirlingSecond (n + 1) 0 = 0 := rfl
    have e : 0 + 1 + n = n + 1 := by omega
    rw [rowN, rowN_spec n, List.range'_succ, List.map_cons, stepAux, stepAux_spec n n 0,
      List.range'_succ (n := n + 1), List.range'_1_concat, List.map_cons, List.map_append,
      List.map_singleton, h0, e, Nat.stirlingSecond_self, Nat.zero_add n,
      Nat.stirlingSecond_self, Nat.zero_mul, Nat.add_zero]

theorem alt_spec (f : ℕ → ℕ) : ∀ m k : ℕ,
    alt k ((List.range' k m).map f) = ∑ j ∈ Finset.Ico k (k + m), (-1 : ℤ) ^ j * (f j : ℤ)
  | 0, k => by simp [alt]
  | m + 1, k => by
    have e : k + 1 + m = k + (m + 1) := by omega
    rw [List.range'_succ, List.map_cons, alt, alt_spec f m (k + 1), e,
      Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := k + (m + 1)) (by omega)]

theorem Bpm_eq (n : ℕ) : Bpm n = alt 0 (rowN n) := by
  rw [Bpm, Finset.range_eq_Ico, rowN_spec, alt_spec, Nat.zero_add]

theorem val_of_mod (z : ℤ) (v : ℕ) (h : z % 2 ^ (v + 1) = 2 ^ v) : padicValInt 2 z = v := by
  have hq : z = 2 ^ v + 2 ^ (v + 1) * (z / 2 ^ (v + 1)) := by
    have := Int.emod_add_mul_ediv z (2 ^ (v + 1))
    rw [h] at this
    exact this.symm
  have h1 : (2 : ℤ) ^ v ∣ z := ⟨1 + 2 * (z / 2 ^ (v + 1)), by linear_combination hq⟩
  have h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ z := by
    intro hd
    rw [Int.emod_eq_zero_of_dvd hd] at h
    exact (pow_ne_zero v (by norm_num : (2 : ℤ) ≠ 0)) h.symm
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h2 (dvd_zero _)
  have a1 := (padicValInt_dvd_iff (p := 2) v z).mp (by exact_mod_cast h1)
  have a2 := mt (padicValInt_dvd_iff (p := 2) (v + 1) z).mpr (by exact_mod_cast h2)
  rcases a1 with a1 | a1
  · exact absurd a1 hz0
  · have a3 : ¬ (v + 1 ≤ padicValInt 2 z) := fun h3 => a2 (Or.inr h3)
    omega

end OMA.Sol334850

open OMA.S_mo_334850 OMA.Sol334850

theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  have v38 : padicValInt 2 (Bpm 38) = 7 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v62 : padicValInt 2 (Bpm 62) = 5 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v86 : padicValInt 2 (Bpm 86) = 6 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v110 : padicValInt 2 (Bpm 110) = 5 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v134 : padicValInt 2 (Bpm 134) = 8 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v158 : padicValInt 2 (Bpm 158) = 5 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have v182 : padicValInt 2 (Bpm 182) = 6 := val_of_mod _ _ (by rw [Bpm_eq]; decide +kernel)
  have c1 : Bpm 86 ≡ Bpm 38 + 64 [ZMOD 128] := by simp only [Bpm_eq]; decide +kernel
  have c2 : Bpm 134 ≡ Bpm 38 + 128 [ZMOD 256] := by simp only [Bpm_eq]; decide +kernel
  have c3 : Bpm 326 ≡ Bpm 134 + 256 [ZMOD 512] := by simp only [Bpm_eq]; decide +kernel
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, fun i hi hne => ?_, c1⟩
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_Icc.mp hi).2
    norm_num at h2
    omega
  · refine ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, fun i hi hne => ?_, c2⟩
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_Icc.mp hi).2
    norm_num at h2
    interval_cases i
    all_goals first
      | exact absurd rfl hne
      | norm_num [v38, v62, v86, v110, v134, v158, v182]
  · refine ⟨5, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, fun i hi hne => ?_, c3⟩
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_Icc.mp hi).2
    norm_num at h2
    interval_cases i
    all_goals first
      | exact absurd rfl hne
      | norm_num [v38, v62, v86, v110, v134, v158, v182]
