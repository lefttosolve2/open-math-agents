import OMAStatements.S_mo_303923

open scoped Padic
open OMA.S_mo_303923

private theorem cancelPower {R : Type} [CommRing R] {b : R}
    (h : Function.Injective (fun z : R => b * z)) (n : ℕ) :
    Function.Injective (fun z : R => b ^ n * z) := by
  induction n with
  | zero => intro x y hxy; simpa using hxy
  | succ n ih =>
    intro x y e
    simp only [pow_succ', mul_assoc] at e
    exact ih (h e)

private theorem constantUnit (p : ℕ) [Fact p.Prime] (r : ℕ) :
    IsUnit (1 + (p : ℤ_[p]) ^ (r + 1)) := by
  by_contra hn
  have hm : 1 + (p : ℤ_[p]) ^ (r + 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  simp at hm

theorem OMA.solution : type_of% @OMA.S_mo_303923.main := by
  intro p hp R inst ι β N hβ sep reg F G a expansion
  obtain ⟨c, hc⟩ := hβ
  constructor
  · intro h
    have coeff : ∀ (u : ℤ_[p]ˣ) (i : ℕ), a u i = 0 := by
      intro u d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        have lim : a u d * c ^ d = 0 := by
          apply sep
          intro m
          -- At X = c p^k the torus parameter is the constant u(1 + p^(N+k)).
          let k := m + 1
          let x := c * (p : R) ^ k
          let q := k * d + k
          obtain ⟨L, hL⟩ := expansion R sep (RingHom.id R) u x q
          let l := max L (d + 1)
          have e := hL l (le_max_left _ _)
          have ht : ι (↑(u * (constantUnit p (N + m)).unit) : ℤ_[p]) =
              ι u * (1 + β * x) := by
            simp only [Units.val_mul, IsUnit.unit_spec, map_mul, map_add, map_one,
              map_pow, map_natCast]
            rw [Nat.add_assoc, pow_add, hc, mul_assoc]
          have he := h (u * (constantUnit p (N + m)).unit)
          rw [ht] at he
          simp only [RingHom.id_apply, he, sub_self, zero_sub, dvd_neg] at e
          rw [← Finset.sum_range_add_sum_Ico _ (show d + 1 ≤ l from le_max_right _ _),
            Finset.sum_range_succ] at e
          have low : ∑ i ∈ Finset.range d, a u i * x ^ i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
          rw [low, zero_add] at e
          -- Work modulo p^(k(d+1)). Only the term of degree d can survive.
          have tail : (p : R) ^ q ∣ ∑ i ∈ Finset.Ico (d + 1) l, a u i * x ^ i := by
            apply Finset.dvd_sum
            intro i hi
            unfold x
            rw [mul_pow, ← pow_mul]
            have hqi : q ≤ k * i := by
              simpa [q, Nat.mul_add] using Nat.mul_le_mul_left k (Finset.mem_Ico.mp hi).1
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ hqi) _) _
          have mid := (dvd_add_left tail).mp e
          unfold x q at mid
          rw [mul_pow, ← pow_mul, ← mul_assoc, mul_comm _ ((p : R) ^ (k * d)),
            pow_add] at mid
          obtain ⟨z, hz⟩ := mid
          rw [mul_assoc] at hz
          exact dvd_trans (pow_dvd_pow _ (show m ≤ k by omega))
            ⟨z, cancelPower reg (k * d) hz⟩
        -- Multiplying by β^d allows cancellation using only p-torsion-freeness.
        apply cancelPower reg (N * d)
        dsimp
        rw [pow_mul, hc, mul_pow, mul_assoc, mul_comm (c ^ d), lim, mul_zero, mul_zero]
    refine ⟨coeff, ?_⟩
    intro S _ hs φ t ht
    obtain ⟨u, x, rfl⟩ := ht
    apply sub_eq_zero.mp
    apply hs
    intro m
    obtain ⟨L, hL⟩ := expansion S hs φ u x m
    simpa only [coeff, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] using hL L le_rfl
  · rintro ⟨_, hall⟩ u
    exact hall R sep (RingHom.id R) (ι u) ⟨u, 0, by simp⟩
