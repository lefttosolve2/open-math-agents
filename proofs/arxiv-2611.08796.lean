import OMAStatements.S_arxiv_2611_08796
import Mathlib

open OMA.S_arxiv_2611_08796

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796.main := by
  intro n q s hs hq0 hq1 hqm1
  set S0 := Algebra.adjoin ℂ {a : Triangular n q s |
      ∃ (i j : Fin n) (h : i < j), i.val + 1 = j.val ∧ a = entry q s i j h} with hS0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    exact hq0 (by rw [← hs]; ring)
  have hqq : q - q⁻¹ ≠ 0 := by
    intro h
    have h2 : q * q = 1 := by
      have := congrArg (fun t => t * q) h
      simp only [sub_mul, inv_mul_cancel₀ hq0, zero_mul] at this
      linear_combination this
    have h3 : (q - 1) * (q + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hq1 (by linear_combination h4)
    · exact hqm1 (by linear_combination h4)
  have hc : s⁻¹ * (q - q⁻¹) ≠ 0 := mul_ne_zero (inv_ne_zero hs0) hqq
  have key : ∀ d : ℕ, ∀ (i j : Fin n) (h : i < j), j.val = i.val + d + 1 →
      entry q s i j h ∈ S0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro i j h hd
    rcases d with _ | d
    · exact Algebra.subset_adjoin ⟨i, j, h, by omega, rfl⟩
    · have hk : i.val + 1 < n := by omega
      let k : Fin n := ⟨i.val + 1, hk⟩
      have hik : i < k := by
        rw [Fin.lt_def]
        show i.val < i.val + 1
        omega
      have hkj : k < j := by
        rw [Fin.lt_def]
        show i.val + 1 < j.val
        omega
      have hrel := RingQuot.mkAlgHom_rel ℂ (Relations.chain (q := q) (s := s) i k j hik hkj)
      simp only [map_mul, map_add, map_smul] at hrel
      have hE : (s⁻¹ * (q - q⁻¹)) • entry q s i j h =
          entry q s i k hik * entry q s k j hkj - q⁻¹ • (entry q s k j hkj * entry q s i k hik) := by
        have e : entry q s i k hik * entry q s k j hkj =
            q⁻¹ • (entry q s k j hkj * entry q s i k hik) +
              (s⁻¹ * (q - q⁻¹)) • entry q s i j h := hrel
        rw [e]
        abel
      have hik_mem : entry q s i k hik ∈ S0 := Algebra.subset_adjoin ⟨i, k, hik, rfl, rfl⟩
      have hkj_mem : entry q s k j hkj ∈ S0 :=
        ih d (by omega) k j hkj (by show j.val = i.val + 1 + d + 1; omega)
      have hmem : (s⁻¹ * (q - q⁻¹)) • entry q s i j h ∈ S0 := by
        rw [hE]
        exact S0.sub_mem (S0.mul_mem hik_mem hkj_mem)
          (S0.smul_mem (S0.mul_mem hkj_mem hik_mem) _)
      have := S0.smul_mem hmem (s⁻¹ * (q - q⁻¹))⁻¹
      rwa [inv_smul_smul₀ hc] at this
  have hentry : ∀ (i j : Fin n) (h : i < j), entry q s i j h ∈ S0 := by
    intro i j h
    exact key (j.val - i.val - 1) i j h (by rw [Fin.lt_def] at h; omega)
  rw [eq_top_iff]
  intro a ha
  clear ha
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Relations n q s) a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact S0.algebraMap_mem r
  | grade1 e =>
    obtain ⟨⟨i, j⟩, h⟩ := e
    exact hentry i j h
  | mul a b ha hb =>
    rw [map_mul]
    exact S0.mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact S0.add_mem ha hb
