import OMAStatements.S_arxiv_2104_11713

open scoped BigOperators
open OMA.S_arxiv_2104_11713

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  classical
  intro n a ha b₀ b
  have weight (m : Fin (n + 1) → ℤ) (hm : ∀ i, b₀ = b i + m i * a i) :
      CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
    intro t₀ t ht
    let χ := t₀ * ∏ i, t i
    change (∀ i, t i ^ a i = χ) at ht
    have factor (i : Fin (n + 1)) : t i ^ b₀ = t i ^ b i * χ ^ m i := by
      conv_lhs => rw [hm i]
      rw [zpow_add, zpow_mul', zpow_natCast, ht i]
    have prodPowers (s : Finset (Fin (n + 1))) :
        (∏ i ∈ s, χ ^ m i) = χ ^ (∑ i ∈ s, m i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
    have charPow : χ ^ b₀ = (t₀ ^ b₀ * ∏ i, t i ^ b i) * χ ^ (∑ i, m i) := by
      calc
        χ ^ b₀ = t₀ ^ b₀ * ∏ i, t i ^ b₀ := by
          simp only [χ, mul_zpow, Finset.prod_zpow]
        _ = _ := by
          simp only [factor, Finset.prod_mul_distrib, prodPowers, mul_assoc]
    change t₀ ^ b₀ * (∏ i, t i ^ b i) = χ ^ (b₀ - ∑ i, m i)
    rw [zpow_sub, charPow, mul_inv_cancel_right]
  refine ⟨⟨?_, ?_⟩, weight⟩
  · rintro ⟨u, hu⟩ i
    have hai : a i ≠ 0 := by have := ha i; omega
    have hroot := Complex.isPrimitiveRoot_exp (a i) hai
    let ζ := (hroot.isUnit hai).unit
    have hζ : IsPrimitiveRoot ζ (a i) := hroot.isUnit_unit hai
    let t : Fin (n + 1) → ℂˣ := fun j => if j = i then ζ else 1
    have ht_self : t i = ζ := if_pos rfl
    have ht_other (j : Fin (n + 1)) (hj : j ≠ i) : t j = 1 := if_neg hj
    have hp : (∏ j, t j) = ζ := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ht_other j hj),
        ht_self]
    have hw : (∏ j, t j ^ b j) = ζ ^ b i := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
        rw [ht_other j hj, one_zpow]), ht_self]
    have hc : ζ⁻¹ * (∏ j, t j) = 1 := by rw [hp, inv_mul_cancel]
    have ht (j : Fin (n + 1)) : t j ^ a j = ζ⁻¹ * ∏ k, t k := by
      rw [hc]
      by_cases hj : j = i
      · subst j
        rw [ht_self, hζ.pow_eq_one]
      · rw [ht_other j hj, one_pow]
    have eqn := hu ζ⁻¹ t ht
    rw [hc, one_zpow, hw, inv_zpow] at eqn
    apply dvd_sub_comm.mp
    apply (hζ.zpow_eq_one_iff_dvd (b i - b₀)).mp
    rw [zpow_sub, mul_comm, eqn]
  · intro h
    choose m hm using h
    refine ⟨b₀ - ∑ i, m i, weight m (fun i => ?_)⟩
    calc
      b₀ = b i + (b₀ - b i) := by omega
      _ = b i + m i * a i := by rw [hm i, mul_comm]
