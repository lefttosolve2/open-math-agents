import OMAStatements.S_mo_506274

namespace OMA.X_mo_506274
open Polynomial

theorem le_span {k : Type} [Field k] (P : k[X]) (n : ℕ) (hn : n ≠ 0) :
    Ideal.span {P ^ n} ≤ Ideal.span {P} :=
  Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self P hn)

theorem unique {k : Type} [Field k] (P : k[X]) (hP : Irreducible P) (n : ℕ)
    (N : Ideal (k[X] ⧸ Ideal.span {P ^ n})) (hN : N.IsMaximal) :
    N = (Ideal.span {P}).map (Ideal.Quotient.mk (Ideal.span {P ^ n})) := by
  have hPm : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  have hJ : (N.comap (Ideal.Quotient.mk (Ideal.span {P ^ n}))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hPn : P ^ n ∈ N.comap (Ideal.Quotient.mk (Ideal.span {P ^ n})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact N.zero_mem
  have hPJ := hJ.isPrime.mem_of_pow_mem n hPn
  have hle : Ideal.span {P} ≤ N.comap (Ideal.Quotient.mk (Ideal.span {P ^ n})) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hPJ
  have heq := Ideal.IsMaximal.eq_of_le hPm hJ.ne_top hle
  rw [heq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem nontriv {k : Type} [Field k] (P : k[X]) (hP : Irreducible P) (n : ℕ) (hn : n ≠ 0) :
    Nontrivial (k[X] ⧸ Ideal.span {P ^ n}) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [Ne, Ideal.span_singleton_eq_top]
  exact fun h => hP.not_isUnit ((isUnit_pow_iff hn).mp h)

theorem res {k : Type} [Field k] (P : k[X]) (hP : Irreducible P) (n : ℕ) (hn : n ≠ 0)
    (N : Ideal (k[X] ⧸ Ideal.span {P ^ n})) (hN : N.IsMaximal) :
    Nonempty (((k[X] ⧸ Ideal.span {P ^ n}) ⧸ N) ≃+* (k[X] ⧸ Ideal.span {P})) :=
  ⟨(Ideal.quotEquivOfEq (unique P hP n N hN)).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (le_span P n hn))⟩

end OMA.X_mo_506274

open OMA.X_mo_506274 in
theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  intro k _ P₁ P₂ n h₁ h₂ hn ⟨e⟩
  have hn0 : n ≠ 0 := by omega
  haveI := nontriv P₁ h₁ n hn0
  obtain ⟨N₁, hN₁⟩ := Ideal.exists_maximal (Polynomial k ⧸ Ideal.span {P₁ ^ n})
  haveI := hN₁
  have hmax : (N₁.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
  obtain ⟨f₁⟩ := res P₁ h₁ n hn0 N₁ hN₁
  obtain ⟨f₂⟩ := res P₂ h₂ n hn0 _ hmax
  exact ⟨(f₁.symm.trans (Ideal.quotientEquiv N₁ (N₁.map e) e (Ideal.map_coe e N₁).symm)).trans f₂⟩
