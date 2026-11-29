import OMAStatements.S_mo_237535

/-!
# Weighted Counts of Linearly Independent Subsets via Möbius Inversion

We prove the two identities of Artsem Zhuk (MathOverflow 237535) relating weighted counts of
linearly independent subsets and bases of `Fin n → ZMod p` to Möbius inversion on the subspace
lattice `Spaces p n`.

The proof introduces `exactSpan a k W`, the sum of weights over `k`-element subsets whose span is
exactly `W`. Partitioning subsets of `U` by their span gives
`elementary a k U = ∑ W ∈ Finset.Iic U, exactSpan a k W`, so Möbius inversion in
`IncidenceAlgebra ℂ (Spaces p n)` yields `invert a k W = exactSpan a k W`. Finally, a finite subset
`s` is linearly independent if and only if its cardinality equals the finrank of its span, which
immediately yields both parts of the theorem.
-/

namespace OMA.P_mo_237535

open OMA.S_mo_237535
open scoped Classical
noncomputable section

local instance spacesFintype (p n : ℕ) [Fact p.Prime] : Fintype (Spaces p n) :=
  OMA.S_mo_237535.spacesFintype p n

local instance spacesOrder (p n : ℕ) [Fact p.Prime] : LocallyFiniteOrder (Spaces p n) :=
  OMA.S_mo_237535.spacesOrder p n

private def exactSpan {p n : ℕ} [Fact p.Prime] (a : V p n → ℂ) (k : ℕ) (W : Spaces p n) : ℂ :=
  ∑ s : Finset (V p n),
    if Submodule.span (ZMod p) (s : Set (V p n)) = W ∧ s.card = k then ∏ v ∈ s, a v else 0

private lemma elementary_eq_sum_exactSpan {p n : ℕ} [Fact p.Prime] (a : V p n → ℂ) (k : ℕ)
    (U : Spaces p n) :
    elementary a k U = ∑ W ∈ Finset.Iic U, exactSpan a k W := by
  unfold elementary exactSpan
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : (s : Set (V p n)) ⊆ U ∧ s.card = k
  · rw [if_pos hs]
    have hmem : Submodule.span (ZMod p) (s : Set (V p n)) ∈ Finset.Iic U :=
      Finset.mem_Iic.mpr (Submodule.span_le.mpr hs.1)
    rw [Finset.sum_eq_single (Submodule.span (ZMod p) (s : Set (V p n)))]
    · rw [if_pos ⟨rfl, hs.2⟩]
    · intro W _ hW
      rw [if_neg (fun h => hW h.1.symm)]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [if_neg]
    rintro ⟨hspan, hcard⟩
    apply hs
    refine ⟨?_, hcard⟩
    rw [← Submodule.span_le, hspan]
    exact Finset.mem_Iic.mp hW

private lemma sum_Icc_mu_eq {p n : ℕ} [Fact p.Prime] (T W : Spaces p n) :
    ∑ U ∈ Finset.Icc T W, IncidenceAlgebra.mu ℂ U W = if T = W then 1 else 0 := by
  have h := congr_arg (fun f => f T W) (IncidenceAlgebra.zeta_mul_mu (α := Spaces p n) (𝕜 := ℂ))
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun U hU => ?_
  simp [IncidenceAlgebra.zeta_apply, (Finset.mem_Icc.mp hU).1]

private lemma invert_eq_exactSpan {p n : ℕ} [Fact p.Prime] (a : V p n → ℂ) (k : ℕ)
    (W : Spaces p n) :
    invert a k W = exactSpan a k W := by
  unfold invert
  simp_rw [elementary_eq_sum_exactSpan, Finset.mul_sum]
  have hswap :
      ∑ U ∈ Finset.Iic W, ∑ T ∈ Finset.Iic U, IncidenceAlgebra.mu ℂ U W * exactSpan a k T =
      ∑ T ∈ Finset.Iic W, ∑ U ∈ Finset.Icc T W, IncidenceAlgebra.mu ℂ U W * exactSpan a k T := by
    have h1 :
        ∑ U ∈ Finset.Iic W, ∑ T ∈ Finset.Iic U, IncidenceAlgebra.mu ℂ U W * exactSpan a k T =
        ∑ U ∈ Finset.Iic W, ∑ T ∈ Finset.Iic W,
          if T ≤ U then IncidenceAlgebra.mu ℂ U W * exactSpan a k T else 0 := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_Iic, Finset.mem_filter]
      exact ⟨fun hTU => ⟨hTU.trans (Finset.mem_Iic.mp hU), hTU⟩, fun h => h.2⟩
    have h2 :
        ∑ T ∈ Finset.Iic W, ∑ U ∈ Finset.Icc T W, IncidenceAlgebra.mu ℂ U W * exactSpan a k T =
        ∑ T ∈ Finset.Iic W, ∑ U ∈ Finset.Iic W,
          if T ≤ U then IncidenceAlgebra.mu ℂ U W * exactSpan a k T else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext U
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic, and_comm]
    rw [h1, h2, Finset.sum_comm]
  rw [hswap]
  have hinner :
      ∑ T ∈ Finset.Iic W, ∑ U ∈ Finset.Icc T W, IncidenceAlgebra.mu ℂ U W * exactSpan a k T =
      ∑ T ∈ Finset.Iic W, (if T = W then 1 else 0) * exactSpan a k T := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_mul, sum_Icc_mu_eq T W]
  rw [hinner]
  rw [Finset.sum_eq_single W]
  · simp
  · intro T _ hTW
    simp [hTW]
  · intro hnot
    exact (hnot (Finset.mem_Iic.mpr le_rfl)).elim

private lemma independent_iff_card_eq_finrank_span {p n : ℕ} [Fact p.Prime] (s : Finset (V p n)) :
    independent s ↔ s.card = Module.finrank (ZMod p) (Submodule.span (ZMod p) (s : Set (V p n))) := by
  unfold independent
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_coe, Subtype.range_coe_subtype, Finset.setOfPred_mem]
  rfl

private lemma independent_and_card_eq_n_iff {p n : ℕ} [Fact p.Prime] (s : Finset (V p n)) :
    (independent s ∧ s.card = n) ↔
      (Submodule.span (ZMod p) (s : Set (V p n)) = ⊤ ∧ s.card = n) := by
  have htop : Module.finrank (ZMod p) (⊤ : Spaces p n) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  constructor
  · rintro ⟨hind, hcard⟩
    refine ⟨?_, hcard⟩
    rw [independent_iff_card_eq_finrank_span] at hind
    apply Submodule.eq_top_of_finrank_eq
    rw [← hind, hcard, Module.finrank_fin_fun]
  · rintro ⟨hspan, hcard⟩
    refine ⟨?_, hcard⟩
    rw [independent_iff_card_eq_finrank_span, hspan, htop, hcard]

end
end OMA.P_mo_237535

open OMA.S_mo_237535 OMA.P_mo_237535 in
theorem OMA.solution : type_of% @OMA.S_mo_237535.main := by
  intro p n _ a
  let _ := OMA.S_mo_237535.spacesFintype p n
  let _ := OMA.S_mo_237535.spacesOrder p n
  constructor
  · simp_rw [invert_eq_exactSpan]
    unfold exactSpan
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (Submodule.span (ZMod p) (s : Set (V p n)))]
    · by_cases hind : independent s
      · rw [if_pos hind, if_pos ⟨rfl, (independent_iff_card_eq_finrank_span s).mp hind⟩]
      · rw [if_neg hind, if_neg]
        rintro ⟨_, hcard⟩
        exact hind ((independent_iff_card_eq_finrank_span s).mpr hcard)
    · intro W _ hW
      rw [if_neg (fun h => hW h.1.symm)]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · rw [invert_eq_exactSpan]
    unfold exactSpan
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [independent_and_card_eq_n_iff]
