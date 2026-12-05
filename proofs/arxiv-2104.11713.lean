import OMAStatements.S_arxiv_2104_11713
import Mathlib

open OMA.S_arxiv_2104_11713

namespace OMA.X_arxiv_2104_11713

theorem part2 (n : ℕ) (a : Fin (n + 1) → ℕ) (b₀ : ℤ) (b : Fin (n + 1) → ℤ)
    (m : Fin (n + 1) → ℤ) (hm : ∀ i, b₀ = b i + m i * a i) :
    CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
  intro t₀ t ht
  set s := t₀ * ∏ j, t j with hs
  have hb : ∀ i, t i ^ b i = t i ^ b₀ * s ^ (-m i) := by
    intro i
    have : b i = b₀ + (a i : ℤ) * (-m i) := by rw [hm i]; ring
    rw [this, zpow_add, zpow_mul, zpow_natCast, ht i]
  simp only [hb, Finset.prod_mul_distrib]
  rw [Finset.prod_zpow, ← mul_assoc, ← mul_zpow, ← hs]
  rw [sub_eq_add_neg, zpow_add, ← Finset.sum_neg_distrib]
  congr 1
  induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]

end OMA.X_arxiv_2104_11713

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  refine ⟨⟨?_, ?_⟩, OMA.X_arxiv_2104_11713.part2 n a b₀ b⟩
  · rintro ⟨u, hu⟩ i
    have hai : a i ≠ 0 := by have := ha i; omega
    have hprim := Complex.isPrimitiveRoot_exp (a i) hai
    set ζ : ℂˣ := Units.mk0 _ (hprim.ne_zero hai) with hζ
    have hζp : IsPrimitiveRoot ζ (a i) := by
      rw [← IsPrimitiveRoot.coe_units_iff]; exact hprim
    let t : Fin (n + 1) → ℂˣ := fun j => if j = i then ζ else 1
    have hprod : ∏ j, t j = ζ := by
      rw [Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hj; simp [t, hj]
      · simp
    have hs : ζ⁻¹ * ∏ j, t j = 1 := by rw [hprod]; simp
    have key := hu ζ⁻¹ t (by
      intro j
      rw [hs]
      by_cases hj : j = i
      · subst hj; simp [t, hζp.pow_eq_one]
      · simp [t, hj])
    rw [hs, one_zpow] at key
    have hprod2 : ∏ j, t j ^ b j = ζ ^ b i := by
      rw [Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hj; simp [t, hj]
      · simp
    rw [hprod2, inv_zpow', ← zpow_add] at key
    have := (hζp.zpow_eq_one_iff_dvd _).mp key
    have h2 : (a i : ℤ) ∣ -(-b₀ + b i) := this.neg_right
    have h3 : -(-b₀ + b i) = b₀ - b i := by ring
    rwa [h3] at h2
  · intro h
    choose m hm using h
    refine ⟨b₀ - ∑ i, m i, OMA.X_arxiv_2104_11713.part2 n a b₀ b m fun i => ?_⟩
    linear_combination hm i
