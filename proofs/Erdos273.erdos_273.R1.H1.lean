import OMAReductions.R_Erdos273_erdos_273_R1
import Mathlib

-- Step Erdos273.erdos_273.R1.H1: hypothesis H1 of reduction Erdos273.erdos_273.R1
-- Credit: @ehsanmok

open Pointwise

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1.H1 := by
  rintro ⟨P, a, _hne, hP, hcov⟩
  have hL : P.lcm (fun p => p - 1) ≠ 0 := by
    intro h
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨p, hp, hp0⟩ := h
    have := (hP p hp).2
    have h1 : p - 1 = 0 := hp0
    omega
  refine ⟨{ ι := P
            residue := fun i => ((a i.1 : ℕ) : ℤ)
            moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
            unionCovers := ?_
            ne_bot := ?_
            ne_top := ?_
            injective_moduli := ?_ }, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    set L := P.lcm (fun p => p - 1) with hLdef
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hL
    have h0 : 0 ≤ x % (L : ℤ) := Int.emod_nonneg _ hLpos.ne'
    have hlt : x % (L : ℤ) < L := Int.emod_lt_of_pos _ hLpos
    obtain ⟨p, hp, hpa⟩ := hcov (x % (L : ℤ)).toNat (by omega)
    refine ⟨⟨p, hp⟩, ?_⟩
    have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (L : ℤ) := by
      exact_mod_cast Finset.dvd_lcm hp
    have key : x % ((p - 1 : ℕ) : ℤ) = ((a p : ℕ) : ℤ) % ((p - 1 : ℕ) : ℤ) := by
      have e1 : (((x % (L : ℤ)).toNat % (p - 1) : ℕ) : ℤ) = (((a p % (p - 1)) : ℕ) : ℤ) := by
        rw [hpa]
      push_cast at e1
      rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ hdvd] at e1
      exact e1
    rw [Set.singleton_add]
    refine ⟨x - (a p : ℤ), ?_, by ring⟩
    simp only [SetLike.mem_coe]
    rw [Ideal.mem_span_singleton]
    exact Int.ModEq.dvd key.symm
  · intro i
    have := (hP i.1 i.2).2
    rw [Ne, Ideal.span_singleton_eq_bot]
    omega
  · intro i
    have := (hP i.1 i.2).2
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega
  · intro i j hij
    simp only at hij
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at hij
    simp only [Int.natAbs_natCast] at hij
    have := (hP i.1 i.2).2
    have := (hP j.1 j.2).2
    exact Subtype.ext (by omega)
  · intro i
    exact ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩
