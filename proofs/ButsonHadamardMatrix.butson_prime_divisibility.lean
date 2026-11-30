import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-! Direct `Fin p`-indexed fiberwise proof of Butson's prime divisibility theorem using
`IsPrimitiveRoot.sum_eq_zero_iff_forall_eq`. -/

open Finset

theorem OMA.solution : type_of% @ButsonHadamardMatrix.butson_prime_divisibility := by
  intro p n hp hn ⟨M, _, hpow, horth⟩
  have hsum : ∑ j : Fin n, M ⟨0, by omega⟩ j * star (M ⟨1, by omega⟩ j) = 0 := by
    have hr : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hr] using
      congr_fun (congr_fun horth ⟨0, by omega⟩) ⟨1, by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hex (j : Fin n) : ∃ r : Fin p, ζ ^ r.1 = M ⟨0, by omega⟩ j * star (M ⟨1, by omega⟩ j) := by
    obtain ⟨r, hr, h⟩ := hζ.eq_pow_of_pow_eq_one
      (ξ := M ⟨0, by omega⟩ j * star (M ⟨1, by omega⟩ j)) (by
      rw [mul_pow, ← star_pow, hpow, hpow, star_one, one_mul])
    exact ⟨⟨r, hr⟩, h⟩
  choose f hf using hex
  let c (r : Fin p) : ℕ := (univ.filter (f · = r)).card
  have hζ_sum : ∑ r : Fin p, ((c r : ℚ) : ℂ) * ζ ^ r.1 = 0 := by
    rw [← hsum, ← sum_fiberwise (s := univ) f]
    refine sum_congr rfl fun r _ => ?_
    calc ((c r : ℚ) : ℂ) * ζ ^ r.1 = ∑ _j ∈ univ.filter (f · = r), ζ ^ r.1 := by
          simp [c, nsmul_eq_mul]
      _ = ∑ j ∈ univ.filter (f · = r), M ⟨0, by omega⟩ j * star (M ⟨1, by omega⟩ j) :=
          sum_congr rfl fun j hj => by rw [← hf j, (mem_filter.mp hj).2]
  have hc := (hζ.sum_eq_zero_iff_forall_eq hp fun i => (c i : ℚ)).mp hζ_sum
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  have hcard : ∑ r : Fin p, c r = n := by
    simpa [c] using sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin n))) (t := univ) f
  rw [← hcard, sum_congr rfl fun r _ => (Nat.cast_inj (R := ℚ)).1 (hc r ⟨0, hp.pos⟩),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
