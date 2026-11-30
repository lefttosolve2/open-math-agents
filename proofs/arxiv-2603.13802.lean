import OMAStatements.S_arxiv_2603_13802
import Mathlib

open OMA.S_arxiv_2603_13802 Polynomial

namespace OMA.P_arxiv_2603_13802
end OMA.P_arxiv_2603_13802

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13802.main := by
  intro p _ hp F _ _ _ hq D _ g hg hdvd
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  have : Module.Finite F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite F
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hg0).finrank,
      AdjoinRoot.powerBasis_dim]
  obtain ⟨y, hy⟩ : ∃ y : AdjoinRoot g, 4 + 27 * y ^ 2 = 0 := by
    refine ⟨aeval (AdjoinRoot.root g) D, ?_⟩
    obtain ⟨h, hh⟩ := hdvd
    have := congrArg (aeval (AdjoinRoot.root g)) hh
    simp only [map_add, map_mul, map_pow, map_ofNat] at this
    rw [AdjoinRoot.aeval_eq g, AdjoinRoot.mk_self, zero_mul] at this
    exact this
  have hcharK : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective p
  have h2 : (2 : AdjoinRoot g) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (AdjoinRoot g) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h3 : (3 : AdjoinRoot g) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (AdjoinRoot g) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4 : (4 : AdjoinRoot g) ≠ 0 := by
    have : (4 : AdjoinRoot g) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h16 : (16 : AdjoinRoot g) ≠ 0 := by
    have : (16 : AdjoinRoot g) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4 h4
  -- u = 9 y satisfies u ^ 2 = -12, and ω = (u - 2) / 4 is a primitive cube root of unity
  set ω : AdjoinRoot g := (9 * y - 2) * 4⁻¹ with hωdef
  have h4ω : 4 * ω = 9 * y - 2 := by
    rw [hωdef, mul_comm, mul_assoc, inv_mul_cancel₀ h4, mul_one]
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have : 16 * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination (4 * ω + 9 * y + 2) * h4ω + 3 * hy
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h16
    · exact h
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h] at hω; apply h3; linear_combination hω
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω3; simp at hω3
  have hpow : ω ^ Fintype.card (AdjoinRoot g) = ω := FiniteField.pow_card ω
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨d, hd⟩ := hodd
  have hmod : Fintype.card (AdjoinRoot g) % 3 = 2 := by
    rw [hcard, Nat.pow_mod, hq, hd, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card (AdjoinRoot g) = 3 * k + 2 :=
    ⟨Fintype.card (AdjoinRoot g) / 3, by omega⟩
  rw [hk, pow_add, pow_mul, hω3, one_pow, one_mul] at hpow
  apply hω1
  have : ω * (ω - 1) = 0 := by linear_combination hpow
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hω0
  · linear_combination h
