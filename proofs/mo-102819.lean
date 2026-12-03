import OMAStatements.S_mo_102819

namespace OMA.S_mo_102819

open Polynomial KaehlerDifferential

private theorem coeff_derivative_dvd {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    {n : ℕ} (hn : p ∣ n + 1) : f.derivative.coeff n = 0 := by
  have h : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  simpa [coeff_derivative] using congrArg (fun t : ZMod p => f.coeff (n + 1) * t) h

private theorem decomposes {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) :
    ∃ r : (ZMod p)[X], (∀ n : ℕ, ¬ p ∣ n + 1 → r.coeff n = 0) ∧
      ∃ f : (ZMod p)[X], g = derivative f + r := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨r, hr, f, hf⟩ := ha
    obtain ⟨s, hs, k, hk⟩ := hb
    refine ⟨r + s, ?_, f + k, ?_⟩
    · intro n hn
      simp [hr n hn, hs n hn]
    · rw [hf, hk, derivative_add]
      ac_rfl
  | monomial n a =>
    by_cases hn : p ∣ n + 1
    · refine ⟨monomial n a, ?_, 0, by simp⟩
      intro m hm
      have hmn : n ≠ m := fun h => hm (h ▸ hn)
      simp [coeff_monomial, hmn]
    · have hcast : ((n + 1 : ℕ) : ZMod p) ≠ 0 := fun he =>
        hn ((ZMod.natCast_eq_zero_iff _ _).mp he)
      refine ⟨0, by simp, monomial (n + 1) (a / ((n + 1 : ℕ) : ZMod p)), ?_⟩
      rw [add_zero, derivative_monomial_succ, ← Nat.cast_succ]
      rw [div_mul_cancel₀ _ hcast]

end OMA.S_mo_102819

open Polynomial KaehlerDifferential OMA.S_mo_102819

theorem OMA.solution : type_of% @OMA.S_mo_102819.main := by
  intro p hp
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hFrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext a
    change a ^ p = a
    simp
  have hexpand (f : (ZMod p)[X]) : expand (ZMod p) p f = f ^ p := by
    simpa only [hFrob, Polynomial.map_id] using map_frobenius_expand (p := p) f
  constructor
  · intro f
    rw [← (polynomialEquiv (ZMod p)).injective.eq_iff, map_zero, polynomialEquiv_D]
    constructor
    · intro hf
      exact ⟨contract p f, (expand_contract p hf hp0).symm.trans (hexpand _)⟩
    · rintro ⟨g, rfl⟩
      rw [← hexpand, derivative_expand]
      simp
  · intro g
    obtain ⟨r, hr, f, hf⟩ := decomposes g
    refine ⟨r, ⟨hr, f, hf⟩, ?_⟩
    rintro s ⟨hs, k, hk⟩
    ext n
    by_cases hn : p ∣ n + 1
    · have he := congrArg (fun q : (ZMod p)[X] => q.coeff n) (hk.symm.trans hf)
      simpa only [coeff_add, coeff_derivative_dvd k hn, coeff_derivative_dvd f hn, zero_add] using he
    · rw [hs n hn, hr n hn]
