import OMAStatements.S_arxiv_2104_11713
import Mathlib

open OMA.S_arxiv_2104_11713 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  have P2 : ∀ m : Fin (n + 1) → ℤ, (∀ i, b₀ = b i + m i * a i) →
      CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
    intro m hm t₀ t ht
    set s := t₀ * ∏ j, t j with hs
    have hti : ∀ i, t i ^ b i = t i ^ b₀ * s ^ (-m i) := by
      intro i
      rw [← ht i, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      linarith [hm i]
    have hsum : ∀ S : Finset (Fin (n + 1)), ∏ i ∈ S, s ^ (-m i) = s ^ (∑ i ∈ S, -m i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, zpow_add]
    rw [Finset.prod_congr rfl (fun i _ => hti i), Finset.prod_mul_distrib, Finset.prod_zpow,
      hsum, zpow_sub, ← mul_assoc, ← mul_zpow, ← hs, Finset.sum_neg_distrib,
      zpow_neg]
  refine ⟨⟨?_, ?_⟩, P2⟩
  · rintro ⟨u, hu⟩ i
    have hai : 0 < a i := by linarith [ha i]
    obtain ⟨ζ0, hζ0⟩ : ∃ z : ℂ, IsPrimitiveRoot z (a i) :=
      ⟨_, Complex.isPrimitiveRoot_exp (a i) (by omega)⟩
    set ζ : ℂˣ := (hζ0.isUnit hai.ne').unit
    have hζ : IsPrimitiveRoot ζ (a i) := hζ0.isUnit_unit hai.ne'
    classical
    let t : Fin (n + 1) → ℂˣ := fun j => if j = i then ζ else 1
    have hprod : ∏ j, t j = ζ := by
      rw [Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hj; simp [t, hj]
      · simp
    have hpb : ∏ j, t j ^ b j = ζ ^ b i := by
      rw [Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hj; simp [t, hj]
      · simp
    have key := hu ζ⁻¹ t (by
      intro j
      rw [hprod, inv_mul_cancel]
      by_cases hj : j = i
      · subst hj; simp [t, hζ.pow_eq_one]
      · simp [t, hj])
    rw [hprod, inv_mul_cancel, one_zpow, hpb, inv_zpow', ← zpow_add] at key
    have := (hζ.zpow_eq_one_iff_dvd _).mp key
    have h2 : (a i : ℤ) ∣ -(-b₀ + b i) := dvd_neg.mpr this
    convert h2 using 1; ring
  · intro hd
    choose m hm using hd
    exact ⟨_, P2 m (fun i => by linarith [hm i])⟩
