import OMAStatements.S_mo_375620
import Mathlib

namespace OMA.P_mo_375620

open scoped MvPowerSeries.WithPiTopology

def pair (j : ℕ) : {J : Finset ℕ // J.card = 1 + 1} :=
  ⟨{0, j + 1}, by
    rw [Finset.card_pair]
    omega⟩

lemma pair_injective : Function.Injective pair := by
  intro a b h
  have h2 : ({0, a + 1} : Finset ℕ) = {0, b + 1} := congrArg Subtype.val h
  have h3 : a + 1 ∈ ({0, b + 1} : Finset ℕ) := by
    rw [← h2]
    simp
  simp at h3
  exact h3

lemma coeff_pair (j : ℕ) :
    MvPowerSeries.coeff (R := ℤ) (Finsupp.single 0 1) (OMA.S_mo_375620.term 1 (pair j)) = -1 := by
  have hne : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ Finsupp.single (j + 1) 1 := by
    intro h
    have := (Finsupp.single_left_inj (one_ne_zero)).mp h
    omega
  have h0 : (0 : ℕ) ≠ j + 1 := by omega
  simp [OMA.S_mo_375620.term, pair, Finset.sum_pair h0, MvPowerSeries.coeff_X, hne]

end OMA.P_mo_375620

open scoped MvPowerSeries.WithPiTopology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  rintro ⟨inner, e₁, h, -, -⟩
  have h1 := h 1
  have h2 := h1.map (MvPowerSeries.coeff (R := ℤ) (Finsupp.single 0 1))
    (MvPowerSeries.WithPiTopology.continuous_coeff ℤ _)
  have h3 := h2.summable.tendsto_cofinite_zero
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_cofinite] at h3
  have h4 : (Set.range OMA.P_mo_375620.pair).Infinite :=
    Set.infinite_range_of_injective OMA.P_mo_375620.pair_injective
  apply h4
  apply h3.subset
  rintro _ ⟨j, rfl⟩
  simp only [Set.mem_setOf_eq, Function.comp_apply]
  rw [OMA.P_mo_375620.coeff_pair]
  decide
