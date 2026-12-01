import OMAStatements.S_mo_223156
import Mathlib

namespace OMA.P223156
open OMA.S_mo_223156

lemma pow_mem (k M : ℕ) (hM : 0 < M) (P : List ℕ) (hP : ∀ r : Fin M, (r : ℕ) ^ k % M ∈ P)
    (x : ℤ) : ∃ u ∈ P, x ^ k ≡ (u : ℤ) [ZMOD M] := by
  have hr0 : 0 ≤ x % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have hr1 : x % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
  set r := (x % (M : ℤ)).toNat with hrdef
  have hr : ((r : ℕ) : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg hr0
  have hrM : r < M := by omega
  refine ⟨r ^ k % M, hP ⟨r, hrM⟩, ?_⟩
  have h1 : x ≡ (r : ℤ) [ZMOD M] := by rw [hr]; exact (Int.mod_modEq x M).symm
  have h2 : ((r ^ k % M : ℕ) : ℤ) ≡ (r : ℤ) ^ k [ZMOD M] := by
    push_cast
    exact Int.mod_modEq _ _
  exact (h1.pow k).trans h2.symm

lemma avoids_of (k M : ℕ) (hM : 0 < M) (bad : List ℤ) (P : List ℕ)
    (hP : ∀ r : Fin M, (r : ℕ) ^ k % M ∈ P)
    (hc : ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P, ∀ a ∈ [(1 : ℤ), -1], ∀ b ∈ [(1 : ℤ), -1],
      ∀ c ∈ [(1 : ℤ), -1], (a * u + b * v + c * w) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  rintro n ⟨x, y, z, a, b, c, ha, hb, hc', rfl⟩
  obtain ⟨u, hu, hxu⟩ := pow_mem k M hM P hP x
  obtain ⟨v, hv, hyv⟩ := pow_mem k M hM P hP y
  obtain ⟨w, hw, hzw⟩ := pow_mem k M hM P hP z
  have key : a * x ^ k + b * y ^ k + c * z ^ k ≡ a * u + b * v + c * w [ZMOD M] :=
    ((hxu.mul_left a).add (hyv.mul_left b)).add (hzw.mul_left c)
  rw [key]
  exact hc u hu v hv w hw a (by rcases ha with rfl | rfl <;> simp)
    b (by rcases hb with rfl | rfl <;> simp) c (by rcases hc' with rfl | rfl <;> simp)

end OMA.P223156

open OMA.S_mo_223156 OMA.P223156 in
theorem OMA.solution : type_of% @OMA.S_mo_223156.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_univ, iff_true]
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
    · exact ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, by rw [hm]; ring⟩
    · exact ⟨m + 1, m, 0, 1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by rw [hm]; ring⟩
  · exact avoids_of 3 9 (by norm_num) _ [0, 1, 8] (by decide) (by decide)
  · exact avoids_of 4 8 (by norm_num) _ [0, 1] (by decide) (by decide)
  · exact avoids_of 5 11 (by norm_num) _ [0, 1, 10] (by decide) (by decide)
  · exact avoids_of 6 9 (by norm_num) _ [0, 1] (by decide) (by decide)
  · exact avoids_of 6 13 (by norm_num) _ [0, 1, 12] (by decide) (by decide)
  · exact avoids_of 7 29 (by norm_num) _ [0, 1, 12, 17, 28] (by decide) (by decide)
  · exact avoids_of 7 43 (by norm_num) _ [0, 1, 6, 7, 36, 37, 42] (by decide) (by decide)
  · exact avoids_of 7 49 (by norm_num) _ [0, 1, 18, 19, 30, 31, 48] (by decide) (by decide)
