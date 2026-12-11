import OMAStatements.S_mo_469165
import Mathlib

namespace OMA.P469165

def g : Fin 4 → Fin 4 → ℤ := ![![1, 0, 1, -2], ![-1, -1, 1, 1], ![-1, 2, -1, 0], ![1, -1, -1, 1]]

lemma g_rect : ∀ S T : Finset (Fin 4), |∑ i ∈ S, ∑ j ∈ T, g i j| ≤ 2 := by
  decide +kernel

lemma g_tot : ∑ i : Fin 4, ∑ j : Fin 4, g i j = 0 := by decide +kernel

lemma g_T : ∑ p ∈ (Finset.univ.filter (fun p : Fin 4 × Fin 4 => 0 < g p.1 p.2)), g p.1 p.2 = 8 := by
  decide +kernel

end OMA.P469165

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf T
    have h1 : ∑ p ∈ T, f p.1 p.2 = ∑ p : Fin n × Fin n, if p ∈ T then f p.1 p.2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fintype.sum_prod_type]
    have h2 : ∀ i : Fin n, ∑ j : Fin n, (if (i, j) ∈ T then f i j else 0) ≤ 1 := by
      intro i
      have h3 := (hf.2 {i} (Finset.univ.filter (fun j => (i, j) ∈ T)))
      have h4 : OMA.S_mo_469165.rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T))
          = ∑ j : Fin n, (if (i, j) ∈ T then f i j else 0) := by
        simp [OMA.S_mo_469165.rectangle, Finset.sum_filter]
      rw [← h4]
      exact (le_abs_self _).trans h3
    calc ∑ i : Fin n, ∑ j : Fin n, (if (i, j) ∈ T then f i j else 0)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => h2 i)
      _ = n := by simp
  · refine ⟨fun i j => (OMA.P469165.g i j : ℝ) / 2,
      Finset.univ.filter (fun p : Fin 4 × Fin 4 => 0 < OMA.P469165.g p.1 p.2), ⟨?_, ?_⟩, ?_⟩
    · unfold OMA.S_mo_469165.rectangle
      simp only [← Finset.sum_div]
      have := OMA.P469165.g_tot
      have h : ((∑ i : Fin 4, ∑ j : Fin 4, OMA.P469165.g i j : ℤ) : ℝ) = 0 := by
        rw [this]; simp
      push_cast at h
      rw [h]; simp
    · intro S T
      unfold OMA.S_mo_469165.rectangle
      simp only [← Finset.sum_div]
      have := OMA.P469165.g_rect S T
      have h : |((∑ i ∈ S, ∑ j ∈ T, OMA.P469165.g i j : ℤ) : ℝ)| ≤ 2 := by
        rw [← Int.cast_abs]; exact_mod_cast this
      push_cast at h
      rw [abs_div, abs_two, div_le_one (by norm_num)]
      exact h
    · rw [← Finset.sum_div]
      have := OMA.P469165.g_T
      have h : ((∑ p ∈ (Finset.univ.filter (fun p : Fin 4 × Fin 4 => 0 < OMA.P469165.g p.1 p.2)),
          OMA.P469165.g p.1 p.2 : ℤ) : ℝ) = 8 := by
        rw [this]; simp
      push_cast at h
      rw [h]; norm_num
  · intro f hf
    have htot := hf.1
    have hb : ∀ a b : Fin 4, OMA.S_mo_469165.rectangle f {a, b} {a, b} ≤ 1 :=
      fun a b => (le_abs_self _).trans (hf.2 _ _)
    have h01 := hb 0 1
    have h02 := hb 0 2
    have h03 := hb 0 3
    have h12 := hb 1 2
    have h13 := hb 1 3
    have h23 := hb 2 3
    simp [OMA.S_mo_469165.rectangle, Finset.sum_pair, Fin.sum_univ_four] at htot h01 h02 h03 h12 h13 h23
    simp [Fin.sum_univ_four]
    linarith
