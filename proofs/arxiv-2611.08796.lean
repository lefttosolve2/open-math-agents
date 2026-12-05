import OMAStatements.S_arxiv_2611_08796

namespace OMA.Aux2611_08796
open OMA.S_arxiv_2611_08796

theorem entry_mem (n : ℕ) (q s : ℂ) (hc : s⁻¹ * (q - q⁻¹) ≠ 0) :
    ∀ d : ℕ, ∀ (i j : Fin n) (h : i < j), j.val = i.val + d + 1 →
      entry q s i j h ∈ Algebra.adjoin ℂ {a : Triangular n q s |
        ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h} := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i j h hd
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · exact Algebra.subset_adjoin ⟨i, j, h, by omega, rfl⟩
  · have hjn := j.isLt
    let k : Fin n := ⟨i.val + 1, by omega⟩
    have hik : i < k := by rw [Fin.lt_def]; simp [k]
    have hkj : k < j := by rw [Fin.lt_def]; simp [k]; omega
    have hrel := RingQuot.mkAlgHom_rel ℂ (Relations.chain (q := q) (s := s) i k j hik hkj)
    have h1 : entry q s i k hik ∈ Algebra.adjoin ℂ {a : Triangular n q s |
        ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h} :=
      Algebra.subset_adjoin ⟨i, k, hik, rfl, rfl⟩
    have h2 : entry q s k j hkj ∈ Algebra.adjoin ℂ {a : Triangular n q s |
        ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h} :=
      ih (d - 1) (by omega) k j hkj (by simp [k]; omega)
    have key : entry q s i j h = (s⁻¹ * (q - q⁻¹))⁻¹ •
        (entry q s i k hik * entry q s k j hkj -
          q⁻¹ • (entry q s k j hkj * entry q s i k hik)) := by
      rw [eq_comm, inv_smul_eq_iff₀ hc, sub_eq_iff_eq_add']
      simpa only [map_add, map_mul, map_smul] using hrel
    rw [key]
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2)
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ h2 h1) _)) _

end OMA.Aux2611_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq0 hq1 hqm1
  have hs0 : s ≠ 0 := by rintro rfl; apply hq0; rw [← hs]; ring
  have hqq : q - q⁻¹ ≠ 0 := by
    intro h
    have h3 : q = q⁻¹ := sub_eq_zero.mp h
    have h2 : q * q = 1 := by
      calc q * q = q * q⁻¹ := by rw [← h3]
        _ = 1 := mul_inv_cancel₀ hq0
    have : (q - 1) * (q + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact hq1 (sub_eq_zero.mp h)
    · exact hqm1 (eq_neg_of_add_eq_zero_left h)
  have hc : s⁻¹ * (q - q⁻¹) ≠ 0 := mul_ne_zero (inv_ne_zero hs0) hqq
  rw [eq_top_iff]
  intro x hx; clear hx
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (OMA.S_arxiv_2611_08796.Relations n q s) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 e =>
    obtain ⟨⟨i, j⟩, h⟩ := e
    have hl : i.val < j.val := h
    exact OMA.Aux2611_08796.entry_mem n q s hc (j.val - i.val - 1) i j h (by omega)
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
