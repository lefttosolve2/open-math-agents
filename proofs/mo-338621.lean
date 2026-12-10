import OMAStatements.S_mo_338621

open scoped BigOperators
open OMA.S_mo_338621

namespace OMA.P_mo_338621

private lemma exp_two_pi_I_mul_nat_div_eq {N : ℕ} [NeZero N] {m n : ℕ} (h : m % N = n % N) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : (N : ℤ) ∣ ((m : ℤ) - (n : ℤ)) := by
    rw [Int.dvd_iff_emod_eq_zero]
    have hm : (m : ℤ) % (N : ℤ) = ((m % N : ℕ) : ℤ) := by norm_cast
    have hn : (n : ℤ) % (N : ℤ) = ((n % N : ℕ) : ℤ) := by norm_cast
    rw [Int.sub_emod, hm, hn, h, sub_self, Int.zero_emod]
  rcases hdiv with ⟨q, hq⟩
  have hqC : (m : ℂ) - (n : ℂ) = (N : ℂ) * (q : ℂ) := by exact_mod_cast hq
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q, ?_⟩
  have hdiff : 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) -
      2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ) = (q : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) -
          2 * Real.pi * Complex.I * (n : ℂ) / (N : ℂ)
        = 2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) / (N : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) := by rw [hqC]
      _ = (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN]
  linear_combination hdiff

private lemma fourierChar_add_left {N : ℕ} [NeZero N] (j₁ j₂ k : ZMod N) :
    fourierChar N (j₁ + j₂) k = fourierChar N j₁ k * fourierChar N j₂ k := by
  unfold fourierChar
  rw [← Complex.exp_add]
  have hsum : 2 * Real.pi * Complex.I * ((j₁.val * k.val : ℕ) : ℂ) / (N : ℂ) +
      2 * Real.pi * Complex.I * ((j₂.val * k.val : ℕ) : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (((j₁.val * k.val + j₂.val * k.val : ℕ)) : ℂ) / (N : ℂ) := by
    push_cast
    ring
  rw [hsum]
  apply exp_two_pi_I_mul_nat_div_eq
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  simp [add_mul]

private lemma fourierChar_zero_left {N : ℕ} [NeZero N] (k : ZMod N) :
    fourierChar N 0 k = 1 := by
  simp [fourierChar]

private lemma fourierChar_neg_right {N : ℕ} [NeZero N] (j k : ZMod N) :
    fourierChar N j (-k) = fourierChar N (-j) k := by
  unfold fourierChar
  apply exp_two_pi_I_mul_nat_div_eq
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  simp

private lemma sum_fourierChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ k : ZMod N, fourierChar N x k = if x = 0 then (N : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [fourierChar_zero_left, ZMod.card]
  · simp only [hx, ↓reduceIte]
    set ζ : ℂ := fourierChar N x 1
    have hpow : ∀ n : ℕ, fourierChar N x (n : ZMod N) = ζ ^ n := by
      intro n
      induction n with
      | zero => simp [fourierChar]
      | succ n ih =>
        have hstep : fourierChar N x ((n + 1 : ℕ) : ZMod N) =
            fourierChar N x (n : ZMod N) * ζ := by
          dsimp only [ζ]
          unfold fourierChar
          rw [← Complex.exp_add]
          have hsum : 2 * Real.pi * Complex.I * ((x.val * ((n : ZMod N)).val : ℕ) : ℂ) / (N : ℂ) +
              2 * Real.pi * Complex.I * ((x.val * (1 : ZMod N).val : ℕ) : ℂ) / (N : ℂ) =
              2 * Real.pi * Complex.I * (((x.val * ((n : ZMod N)).val + x.val * (1 : ZMod N).val : ℕ)) : ℂ) / (N : ℂ) := by
            push_cast; ring
          rw [hsum]
          apply exp_two_pi_I_mul_nat_div_eq
          rw [← ZMod.natCast_eq_natCast_iff']
          push_cast
          simp [mul_add]
        rw [hstep, ih, pow_succ]
    have hsum_eq : ∑ k : ZMod N, fourierChar N x k = ∑ n ∈ Finset.range N, ζ ^ n := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => ζ ^ n)]
      symm
      refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun i => ?_
      have hcoe : (ZMod.finEquiv N).toEquiv i = (i.val : ZMod N) := by
        rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨m, rfl⟩
        exact (Fin.cast_val_eq_self i).symm
      rw [hcoe, hpow i.val]
    rw [hsum_eq]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      unfold ζ fourierChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hval1 : (1 : ZMod N).val = 1 := by
        have hN_gt : 1 < N := by
          by_contra hle
          have hN1 : N = 1 := by have := NeZero.pos N; omega
          subst hN1
          exact hx (Subsingleton.elim x 0)
        have : Fact (1 < N) := ⟨hN_gt⟩
        exact ZMod.val_one N
      rw [hval1, mul_one] at hm
      have hmul : (x.val : ℂ) = (m : ℂ) * (N : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * (x.val : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
          calc 2 * Real.pi * Complex.I * (x.val : ℂ)
              = (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN]
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hm]
        apply mul_left_cancel₀ h2pi
        linear_combination h'
      have hmulZ : (x.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hmul
      have hlt : x.val < N := x.val_lt
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
      have hm_pos : 0 < m := by nlinarith
      nlinarith
    have hζ_pow : ζ ^ N = 1 := by
      rw [← hpow N]
      simp [fourierChar]
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma conv_thm {N d : ℕ} [NeZero N] (U V : ZMod N → Fin d → ℂ) (k : ZMod N) :
    dftMat (vecConv U V) k = Matrix.of (fun a b => dftVec U k a * dftVec V k b) := by
  ext a b
  simp only [dftMat, vecConv, dftVec, Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun t => ?_
  simp only [Equiv.subRight_apply]
  have hchar : fourierChar N t (-k) = fourierChar N j (-k) * fourierChar N (t - j) (-k) := by
    have ht : t = j + (t - j) := by ring
    conv_lhs => rw [ht]
    exact fourierChar_add_left j (t - j) (-k)
  rw [hchar]
  ring

private lemma inv_thm {N d : ℕ} [NeZero N] (U V : ZMod N → Fin d → ℂ) (t : ZMod N) :
    idftMat (fun k => Matrix.of (fun a b => dftVec U k a * dftVec V k b)) t = vecConv U V t := by
  ext a b
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [idftMat, Matrix.of_apply]
  have hconv : ∀ k : ZMod N, dftVec U k a * dftVec V k b = dftMat (vecConv U V) k a b := fun k => by
    rw [conv_thm U V k, Matrix.of_apply]
  simp_rw [hconv, dftMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ s : ZMod N,
      ∑ k : ZMod N, vecConv U V s a b * fourierChar N s (-k) * fourierChar N t k =
        vecConv U V s a b * (if t - s = 0 then (N : ℂ) else 0) := by
    intro s
    have hmul : ∀ k : ZMod N,
        vecConv U V s a b * fourierChar N s (-k) * fourierChar N t k =
          vecConv U V s a b * fourierChar N (t - s) k := by
      intro k
      rw [mul_assoc]
      congr 1
      rw [fourierChar_neg_right, mul_comm, ← fourierChar_add_left, sub_eq_add_neg]
    simp_rw [hmul, ← Finset.mul_sum, sum_fourierChar]
  simp_rw [hinner]
  have hsum : ∑ s : ZMod N, vecConv U V s a b * (if t - s = 0 then (N : ℂ) else 0) =
      vecConv U V t a b * (N : ℂ) := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hsum]
  field_simp [hN]

end OMA.P_mo_338621

theorem OMA.solution : type_of% @OMA.S_mo_338621.main := by
  intro N d _ U V
  exact ⟨OMA.P_mo_338621.conv_thm U V, OMA.P_mo_338621.inv_thm U V⟩
