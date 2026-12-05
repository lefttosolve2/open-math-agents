import OMAStatements.S_mo_143522
import Mathlib

/-!
Part I: take d the product of the denominators and a i = d * q i (an integer). The covering
orbit of t is the integral orbit of z = exp (t / d), and conversely t = d * log z. On a slice
the equation at j forces z ^ a j = 1. Part II: s = 2 pi I, t = 0 forces exp (2 pi I w i) = 1,
so w i is an integer; conversely integral weights give exp (a s) = (exp s) ^ a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143522.main := by
  refine ⟨fun {n} q hq => ?_, fun {n} w => ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ k, (q k).den := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin n → ℤ,
        ∀ i, a i = (q i).num * ∏ k ∈ Finset.univ.erase i, ((q k).den : ℤ) := ⟨_, fun _ => rfl⟩
    have hdpos : 0 < d := hd ▸ Finset.prod_pos fun k _ => (q k).den_pos
    have hreal : ∀ i, (a i : ℝ) = (d : ℝ) * (q i : ℝ) := by
      intro i
      have hden : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (q i).den_ne_zero
      have h1 : (d : ℝ) = (q i).den * ∏ k ∈ Finset.univ.erase i, ((q k).den : ℝ) := by
        rw [hd, Nat.cast_prod]
        exact (Finset.mul_prod_erase _ (fun k => ((q k).den : ℝ)) (Finset.mem_univ i)).symm
      rw [ha i, h1, Rat.cast_def]
      push_cast
      linear_combination (-((q i).num * ∏ k ∈ Finset.univ.erase i, ((q k).den : ℝ))) *
        mul_inv_cancel₀ hden
    have ha0 : ∀ i, a i ≠ 0 := by
      intro i
      rw [ha i]
      exact mul_ne_zero (Rat.num_ne_zero.2 (hq i))
        (Finset.prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 (q k).den_ne_zero)
    have hc : ∀ i, (a i : ℂ) = (d : ℂ) * ((q i : ℝ) : ℂ) := by
      intro i
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hreal i)
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hdpos.ne'
    have haC : ∀ i, (a i : ℂ) ≠ 0 := fun i => Int.cast_ne_zero.2 (ha0 i)
    refine ⟨d, a, hdpos, fun i => ⟨hreal i, ha0 i⟩, ?_, ?_, ?_⟩
    · intro x y
      show (∃ t : ℂ, ∀ i, y i = Complex.exp (((q i : ℝ) : ℂ) * t) * x i) ↔
        ∃ z : ℂ, z ≠ 0 ∧ ∀ i, y i = z ^ a i * x i
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨Complex.exp (t / d), Complex.exp_ne_zero _, fun i => ?_⟩
        have key : ((q i : ℝ) : ℂ) * t = (a i : ℂ) * (t / d) := by
          rw [hc i]
          linear_combination (-(((q i : ℝ) : ℂ) * t)) * mul_inv_cancel₀ hdC
        rw [ht i, ← Complex.exp_int_mul, key]
      · rintro ⟨z, hz, hy⟩
        refine ⟨d * Complex.log z, fun i => ?_⟩
        have key : ((q i : ℝ) : ℂ) * (d * Complex.log z) = (a i : ℂ) * Complex.log z := by
          rw [hc i]
          ring
        rw [hy i, key, Complex.exp_int_mul, Complex.exp_log hz]
    · intro j x hx
      have e : (a j : ℂ) * (-(Complex.log (x j)) / a j) = -(Complex.log (x j)) := by
        linear_combination (-(Complex.log (x j))) * mul_inv_cancel₀ (haC j)
      refine ⟨(⟨fun i => Complex.exp (-(Complex.log (x j)) / a j) ^ a i * x i, ?_⟩ :
        {x : Fin n → ℂ // x j = 1}), ?_⟩
      · show Complex.exp (-(Complex.log (x j)) / a j) ^ a j * x j = 1
        rw [← Complex.exp_int_mul, e, Complex.exp_neg, Complex.exp_log hx, inv_mul_cancel₀ hx]
      · exact ⟨_, Complex.exp_ne_zero _, fun i => rfl⟩
    · intro j x y
      constructor
      · rintro ⟨z, -, h⟩
        refine ⟨z, ?_, h⟩
        have hzj : z ^ a j = 1 := by
          have h2 := h j
          rw [y.2, x.2, mul_one] at h2
          exact h2.symm
        rcases Int.natAbs_eq (a j) with h' | h'
        · rw [h', zpow_natCast] at hzj
          exact hzj
        · rw [h', zpow_neg, zpow_natCast, inv_eq_one] at hzj
          exact hzj
      · rintro ⟨z, hz, h⟩
        refine ⟨z, ?_, h⟩
        rintro rfl
        rw [zero_pow (Int.natAbs_ne_zero.2 (ha0 j))] at hz
        exact zero_ne_one hz
  · constructor
    · intro h
      have hm : ∀ i, ∃ m : ℤ, w i = m := by
        intro i
        have h1 := h (2 * (Real.pi : ℂ) * Complex.I) 0
          (by rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]) i
        rw [mul_zero, Complex.exp_zero, Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        exact ⟨m, by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hm⟩
      choose a ha using hm
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ s t hst i
      rw [ha i, Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_int_mul, hst]
