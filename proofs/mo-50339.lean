import OMAStatements.S_mo_50339

section S1
open Polynomial Finset

lemma esymm2_aux (s : Multiset ℝ) : (s.sum)^2 = (s.map (fun x => x^2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.esymm]
    rw [Multiset.powersetCard_eq_empty 2 (by simp)]; simp
  | cons a s ih =>
    have h1 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.esymm 1 := by
      simp [Multiset.esymm, Multiset.powersetCard_cons]
      rw [Multiset.sum_map_mul_left]
    have h2 : s.esymm 1 = s.sum := by simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [h1, h2]
    simp only [Multiset.sum_cons, Multiset.map_cons]
    nlinarith [ih]

lemma vieta_sums (m : ℕ) (c : ℕ → ℝ) (S : Finset ℝ) (hS : S.card = m) (hm : 0 < m)
    (hc : c m ≠ 0) (hroot : ∀ s ∈ S, ∑ j ∈ range (m+1), c j * s^j = 0) :
    ∑ s ∈ S, s = - c (m-1) / c m ∧
    (2 ≤ m → ∑ s ∈ S, s^2 = (c (m-1) / c m)^2 - 2 * (c (m-2) / c m)) := by
  set p : ℝ[X] := ∑ j ∈ range (m+1), C (c j) * X^j with hp
  have hcoeff : ∀ k, p.coeff k = if k ≤ m then c k else 0 := by
    intro k
    simp only [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    simp [Finset.sum_ite_eq', Nat.lt_succ_iff]
  have hdeg : p.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro k hk
      rw [hcoeff]; simp; omega
    · rw [hcoeff]; simpa using hc
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  have hev : ∀ s, p.eval s = ∑ j ∈ range (m+1), c j * s^j := by
    intro s; simp [hp, eval_finsetSum]
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro s hs
    rw [mem_roots hp0, IsRoot, hev]
    exact hroot s hs
  have hcard : Multiset.card p.roots = p.natDegree := by
    apply le_antisymm (card_roots' p)
    rw [hdeg, ← hS]
    exact Multiset.card_le_card hle
  have hroots : p.roots = S.val := by
    symm
    apply Multiset.eq_of_le_of_card_le hle
    rw [hcard, hdeg]; simp [hS]
  have hlead : p.leadingCoeff = c m := by
    rw [leadingCoeff, hdeg, hcoeff]; simp
  have v1 := coeff_eq_esymm_roots_of_card hcard (k := m - 1) (by omega)
  rw [hroots, hlead, hdeg, hcoeff] at v1
  have e1 : (S.val).esymm 1 = ∑ s ∈ S, s := by
    simp [Multiset.esymm, Multiset.powersetCard_one]
  have hm1 : m - 1 ≤ m := by omega
  have hsub : m - (m - 1) = 1 := by omega
  rw [if_pos hm1, hsub, e1] at v1
  refine ⟨?_, ?_⟩
  · field_simp at v1 ⊢
    linarith
  · intro h2
    have v2 := coeff_eq_esymm_roots_of_card hcard (k := m - 2) (by omega)
    rw [hroots, hlead, hdeg, hcoeff] at v2
    have hm2 : m - 2 ≤ m := by omega
    have hsub2 : m - (m - 2) = 2 := by omega
    rw [if_pos hm2, hsub2] at v2
    have h3 := esymm2_aux S.val
    have h4 : (S.val.map (fun x => x^2)).sum = ∑ s ∈ S, s^2 := Finset.sum_map_val S (fun x => x^2)
    have h5 : (S.val).sum = ∑ s ∈ S, s := by simpa using Finset.sum_map_val S (fun x => x)
    rw [h4, h5] at h3
    have hS1 : ∑ s ∈ S, s = - c (m-1) / c m := by
      field_simp at v1 ⊢; linarith
    have hS2 : S.val.esymm 2 = c (m-2) / c m := by
      field_simp
      norm_num at v2
      linarith
    rw [hS1, hS2] at h3
    have : ∑ s ∈ S, s^2 = (- c (m-1) / c m)^2 - 2 * (c (m-2) / c m) := by linarith
    rw [this]; ring

end S1

section S2
open Finset Complex

lemma sum_range_two_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ range (2*M), f k = ∑ j ∈ range M, (f (2*j) + f (2*j+1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2*(M+1) = 2*M+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma one_add_I_mul_pow (n : ℕ) (t : ℝ) :
    (1 + I * (t:ℂ))^n =
      ∑ j ∈ range (n+1), (((-1:ℝ)^j * (n.choose (2*j)) * t^(2*j) : ℝ) : ℂ)
        + I * ∑ j ∈ range (n+1), (((-1:ℝ)^j * (n.choose (2*j+1)) * t^(2*j+1) : ℝ) : ℂ) := by
  have h1 : (1 + I * (t:ℂ))^n = ∑ k ∈ range (n+1), (I * (t:ℂ))^k * (n.choose k) := by
    rw [add_comm, add_pow]; simp
  have h2 : ∑ k ∈ range (n+1), (I * (t:ℂ))^k * (n.choose k)
      = ∑ k ∈ range (2*(n+1)), (I * (t:ℂ))^k * (n.choose k) := by
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1, h2, sum_range_two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e1 : (I * (t:ℂ))^(2*j) = ((-1:ℝ)^j * t^(2*j) : ℝ) := by
    rw [mul_pow, pow_mul, I_sq]; push_cast; ring
  have e2 : (I * (t:ℂ))^(2*j+1) = I * (((-1:ℝ)^j * t^(2*j+1) : ℝ) : ℂ) := by
    rw [pow_succ, mul_pow, pow_mul, I_sq]; push_cast; ring
  rw [e1, e2]; push_cast; ring

lemma re_pow (n : ℕ) (t : ℝ) :
    ((1 + I * (t:ℂ))^n).re = ∑ j ∈ range (n+1), (-1:ℝ)^j * (n.choose (2*j)) * t^(2*j) := by
  rw [one_add_I_mul_pow, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.im_sum]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero]
  ring

lemma im_pow (n : ℕ) (t : ℝ) :
    ((1 + I * (t:ℂ))^n).im = ∑ j ∈ range (n+1), (-1:ℝ)^j * (n.choose (2*j+1)) * t^(2*j+1) := by
  rw [one_add_I_mul_pow, Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_sum]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Finset.sum_const_zero]
  ring

lemma trig_expand (n : ℕ) (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    Real.cos (n*θ) = Real.cos θ ^ n * ∑ j ∈ range (n+1), (-1:ℝ)^j * (n.choose (2*j)) * (Real.tan θ)^(2*j) ∧
    Real.sin (n*θ) = Real.cos θ ^ n * ∑ j ∈ range (n+1), (-1:ℝ)^j * (n.choose (2*j+1)) * (Real.tan θ)^(2*j+1) := by
  have h := Complex.cos_add_sin_mul_I_pow n (θ:ℂ)
  have e : Complex.cos (θ:ℂ) + Complex.sin (θ:ℂ) * I = (Real.cos θ : ℂ) * (1 + I * (Real.tan θ : ℂ)) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.tan_eq_sin_div_cos]
    push_cast
    have : Complex.cos (θ:ℂ) ≠ 0 := by rw [← Complex.ofReal_cos]; exact_mod_cast hc
    field_simp
  rw [e, mul_pow] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have c1 : Complex.cos ((n:ℂ) * θ) = ((Real.cos (n*θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]; push_cast; ring_nf
  have c2 : Complex.sin ((n:ℂ) * θ) = ((Real.sin (n*θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]; push_cast; ring_nf
  rw [c1, c2] at hre him
  have hpow : ((Real.cos θ : ℂ))^n = ((Real.cos θ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow] at hre him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_re] at hre him
  rw [re_pow] at hre
  rw [im_pow] at him
  constructor <;> linarith

end S2

section S3
open Finset

lemma gen (m : ℕ) (hm : 0 < m) (θ : ℕ → ℝ)
    (hθ : ∀ k ∈ Icc 1 m, 0 < θ k ∧ θ k < Real.pi / 2)
    (hinj : ∀ k ∈ Icc 1 m, ∀ l ∈ Icc 1 m, θ k = θ l → k = l)
    (c : ℕ → ℝ) (hc : c m ≠ 0)
    (hroot : ∀ k ∈ Icc 1 m, ∑ j ∈ range (m+1), c j * (Real.tan (θ k) ^ 2)^j = 0) :
    ∑ k ∈ Icc 1 m, Real.tan (θ k) ^ 2 = - c (m-1) / c m ∧
    (2 ≤ m → ∑ k ∈ Icc 1 m, Real.tan (θ k) ^ 4 = (c (m-1) / c m)^2 - 2 * (c (m-2) / c m)) := by
  have hpos : ∀ k ∈ Icc 1 m, 0 < Real.tan (θ k) := fun k hk =>
    Real.tan_pos_of_pos_of_lt_pi_div_two (hθ k hk).1 (hθ k hk).2
  have hinj2 : Set.InjOn (fun k => Real.tan (θ k) ^ 2) (Icc 1 m : Set ℕ) := by
    intro k hk l hl h
    simp only at h
    have hk' : k ∈ Icc 1 m := hk
    have hl' : l ∈ Icc 1 m := hl
    have h1 : Real.tan (θ k) = Real.tan (θ l) := by
      have := hpos k hk'; have := hpos l hl'
      nlinarith [sq_nonneg (Real.tan (θ k) - Real.tan (θ l)), sq_nonneg (Real.tan (θ k) + Real.tan (θ l))]
    have h2 : θ k = θ l := by
      apply Real.strictMonoOn_tan.injOn
      · constructor <;> linarith [(hθ k hk').1, (hθ k hk').2, Real.pi_pos]
      · constructor <;> linarith [(hθ l hl').1, (hθ l hl').2, Real.pi_pos]
      · exact h1
    exact hinj k hk' l hl' h2
  have key := vieta_sums m c ((Icc 1 m).image (fun k => Real.tan (θ k) ^ 2))
    (by rw [Finset.card_image_of_injOn hinj2]; simp) hm hc (by
      intro s hs
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      exact hroot k hk)
  rw [Finset.sum_image hinj2] at key
  refine ⟨key.1, fun h2 => ?_⟩
  have := key.2 h2
  rw [Finset.sum_image hinj2] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro k _; ring

lemma caseA (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k:ℝ) - 1) / (4 * m)) ^ 2
        = - ((-1:ℝ)^(m-1) * ((2*m).choose (2*(m-1)))) / ((-1:ℝ)^m * ((2*m).choose (2*m))) ∧
    (2 ≤ m → ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k:ℝ) - 1) / (4 * m)) ^ 4
        = (((-1:ℝ)^(m-1) * ((2*m).choose (2*(m-1)))) / ((-1:ℝ)^m * ((2*m).choose (2*m))))^2
          - 2 * (((-1:ℝ)^(m-2) * ((2*m).choose (2*(m-2)))) / ((-1:ℝ)^m * ((2*m).choose (2*m))))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have key := gen m hm (fun k => Real.pi * (2 * (k:ℝ) - 1) / (4 * m))
    (by
      intro k hk
      have hk1 := (Finset.mem_Icc.1 hk).1
      have hk2 := (Finset.mem_Icc.1 hk).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
      have h2 : (k:ℝ) ≤ m := by exact_mod_cast hk2
      constructor
      · apply div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos])
    (by
      intro k _ l _ h
      have : (k:ℝ) = l := by
        field_simp at h
        have := Real.pi_pos
        nlinarith
      exact_mod_cast this)
    (fun j => (-1:ℝ)^j * ((2*m).choose (2*j))) (by simp)
    (by
      intro k hk
      have hk1 := (Finset.mem_Icc.1 hk).1
      have hk2 := (Finset.mem_Icc.1 hk).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
      have h2 : (k:ℝ) ≤ m := by exact_mod_cast hk2
      set θ := Real.pi * (2 * (k:ℝ) - 1) / (4 * m) with hθ
      have hcos : 0 < Real.cos θ := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · have : 0 < θ := div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
          linarith [Real.pi_pos]
        · rw [hθ, div_lt_iff₀ (by linarith)]
          nlinarith [Real.pi_pos]
      have h := (trig_expand (2*m) θ hcos.ne').1
      have hz : Real.cos (((2*m : ℕ):ℝ) * θ) = 0 := by
        rw [Real.cos_eq_zero_iff]
        refine ⟨(k:ℤ) - 1, ?_⟩
        rw [hθ]; push_cast
        field_simp
        ring
      rw [hz] at h
      have hs : ∑ j ∈ range (2*m+1), (-1:ℝ)^j * ((2*m).choose (2*j)) * (Real.tan θ)^(2*j) = 0 := by
        rcases mul_eq_zero.1 h.symm with h0 | h0
        · exact absurd h0 (pow_ne_zero _ hcos.ne')
        · exact h0
      have hsub : ∑ j ∈ range (m+1), (-1:ℝ)^j * ((2*m).choose (2*j)) * (Real.tan θ)^(2*j)
          = ∑ j ∈ range (2*m+1), (-1:ℝ)^j * ((2*m).choose (2*j)) * (Real.tan θ)^(2*j) := by
        apply Finset.sum_subset
        · intro j hj; simp at hj ⊢; omega
        · intro j hj hj'
          simp at hj hj'
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [← hsub] at hs
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_mul])
  exact key

lemma caseB (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Icc 1 m, Real.tan (Real.pi * k / (2 * m + 1)) ^ 2
        = - ((-1:ℝ)^(m-1) * ((2*m+1).choose (2*(m-1)+1))) / ((-1:ℝ)^m * ((2*m+1).choose (2*m+1))) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have key := gen m hm (fun k => Real.pi * k / (2 * m + 1))
    (by
      intro k hk
      have hk1 := (Finset.mem_Icc.1 hk).1
      have hk2 := (Finset.mem_Icc.1 hk).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
      have h2 : (k:ℝ) ≤ m := by exact_mod_cast hk2
      constructor
      · apply div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos])
    (by
      intro k _ l _ h
      have : (k:ℝ) = l := by
        field_simp at h
        have := Real.pi_pos
        nlinarith
      exact_mod_cast this)
    (fun j => (-1:ℝ)^j * ((2*m+1).choose (2*j+1))) (by simp)
    (by
      intro k hk
      have hk1 := (Finset.mem_Icc.1 hk).1
      have hk2 := (Finset.mem_Icc.1 hk).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
      have h2 : (k:ℝ) ≤ m := by exact_mod_cast hk2
      set θ := Real.pi * k / (2 * m + 1) with hθ
      have hθ0 : 0 < θ := div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
      have hcos : 0 < Real.cos θ := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · linarith [Real.pi_pos]
        · rw [hθ, div_lt_iff₀ (by linarith)]
          nlinarith [Real.pi_pos]
      have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 (by
        rw [hθ, div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos])
      have h := (trig_expand (2*m+1) θ hcos.ne').2
      have hz : Real.sin (((2*m+1 : ℕ):ℝ) * θ) = 0 := by
        have : ((2*m+1 : ℕ):ℝ) * θ = (k:ℤ) * Real.pi := by
          rw [hθ]; push_cast
          field_simp
        rw [this]
        exact Real.sin_int_mul_pi k
      rw [hz] at h
      have hs : ∑ j ∈ range (2*m+1+1), (-1:ℝ)^j * ((2*m+1).choose (2*j+1)) * (Real.tan θ)^(2*j+1) = 0 := by
        rcases mul_eq_zero.1 h.symm with h0 | h0
        · exact absurd h0 (pow_ne_zero _ hcos.ne')
        · exact h0
      have hsub : ∑ j ∈ range (m+1), (-1:ℝ)^j * ((2*m+1).choose (2*j+1)) * (Real.tan θ)^(2*j+1)
          = ∑ j ∈ range (2*m+1+1), (-1:ℝ)^j * ((2*m+1).choose (2*j+1)) * (Real.tan θ)^(2*j+1) := by
        apply Finset.sum_subset
        · intro j hj; simp at hj ⊢; omega
        · intro j hj hj'
          simp at hj hj'
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [← hsub] at hs
      have hs2 : Real.tan θ * ∑ j ∈ range (m+1), (-1:ℝ)^j * ((2*m+1).choose (2*j+1)) * (Real.tan θ ^ 2)^j = 0 := by
        rw [← hs, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have e : Real.tan θ ^ (2*j+1) = Real.tan θ * (Real.tan θ ^ 2)^j := by
          rw [← pow_mul, ← pow_succ']
        rw [e]; ring
      rcases mul_eq_zero.1 hs2 with h0 | h0
      · exact absurd h0 htan.ne'
      · exact h0)
  exact key.1

lemma choose2R (n : ℕ) : (2:ℝ) * ((n+2).choose 2) = (n+2)*(n+1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n+2) 2
  have h2 : (n+2).descFactorial 2 = (n+2)*(n+1) := by
    simp [Nat.descFactorial_succ]
    ring
  rw [h2] at this
  have h3 : (n+2)*(n+1) = 2 * (n+2).choose 2 := by simpa [Nat.factorial] using this
  exact_mod_cast h3.symm

lemma choose4R (n : ℕ) : (24:ℝ) * ((n+4).choose 4) = (n+4)*(n+3)*(n+2)*(n+1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (n+4) 4
  have h2 : (n+4).descFactorial 4 = (n+4)*(n+3)*(n+2)*(n+1) := by
    simp [Nat.descFactorial_succ]
    ring
  rw [h2] at this
  have h3 : (n+4)*(n+3)*(n+2)*(n+1) = 24 * (n+4).choose 4 := by simpa [Nat.factorial] using this
  exact_mod_cast h3.symm

end S3

lemma part1 (m : ℕ) : ∑ k ∈ Finset.Icc 1 m,
    Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 = (m : ℝ) * (2 * (m : ℝ) - 1) := by
  rcases m with _ | m'
  · simp
  · rw [(caseA (m'+1) (by omega)).1]
    have hu : ((-1:ℝ)^m') ≠ 0 := pow_ne_zero _ (by norm_num)
    have e1 : (2*(m'+1)).choose (2*(m'+1-1)) = (2*m'+2).choose 2 := by
      have : m'+1-1 = m' := by omega
      rw [this]
      exact Nat.choose_symm_of_eq_add (by ring)
    have e2 := choose2R (2*m')
    rw [e1, Nat.choose_self]
    have e3 : m'+1-1 = m' := by omega
    rw [e3]
    push_cast
    rw [pow_succ]
    field_simp
    push_cast at e2
    nlinarith [e2]

lemma part2 (m : ℕ) : ∑ k ∈ Finset.Icc 1 m,
    Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2 = (m : ℝ) * (2 * (m : ℝ) + 1) := by
  rcases m with _ | m'
  · simp
  · rw [caseB (m'+1) (by omega)]
    have hu : ((-1:ℝ)^m') ≠ 0 := pow_ne_zero _ (by norm_num)
    have e3 : m'+1-1 = m' := by omega
    have e1 : (2*(m'+1)+1).choose (2*(m'+1-1)+1) = (2*m'+1+2).choose 2 := by
      rw [e3]
      exact Nat.choose_symm_of_eq_add (by ring)
    have e2 := choose2R (2*m'+1)
    rw [e1, Nat.choose_self, e3]
    push_cast
    rw [pow_succ]
    field_simp
    push_cast at e2
    nlinarith [e2]

lemma part3 (m : ℕ) : ∑ k ∈ Finset.Icc 1 m,
    Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4 =
      (1 / 3) * (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) := by
  rcases m with _ | m'
  · simp
  rcases m' with _ | m'
  · have : Real.pi * (2 * ((1:ℕ):ℝ) - 1) / (4 * (((0:ℕ)+1 : ℕ) : ℝ)) = Real.pi / 4 := by
      push_cast; ring
    simp [this, Real.tan_pi_div_four]
    norm_num
  · rw [(caseA (m'+1+1) (by omega)).2 (by omega)]
    have hu : ((-1:ℝ)^m') ≠ 0 := pow_ne_zero _ (by norm_num)
    have e1 : (2*(m'+1+1)).choose (2*(m'+1+1-1)) = (2*m'+2+2).choose 2 := by
      have : m'+1+1-1 = m'+1 := by omega
      rw [this]
      rw [show 2*(m'+1+1) = 2*m'+2+2 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    have e4 : (2*(m'+1+1)).choose (2*(m'+1+1-2)) = (2*m'+4).choose 4 := by
      have : m'+1+1-2 = m' := by omega
      rw [this]
      rw [show 2*(m'+1+1) = 2*m'+4 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    have e2 := choose2R (2*m'+2)
    have e5 := choose4R (2*m')
    have e3 : m'+1+1-1 = m'+1 := by omega
    have e6 : m'+1+1-2 = m' := by omega
    rw [e1, e4, Nat.choose_self, e3, e6]
    push_cast
    push_cast at e2 e5
    have hp1 : (-1:ℝ)^(m'+1) = -(-1)^m' := by rw [pow_succ]; ring
    have hp2 : (-1:ℝ)^(m'+1+1) = (-1)^m' := by rw [pow_succ, pow_succ]; ring
    rw [hp1, hp2]
    field_simp
    nlinarith [e2, e5]

theorem OMA.solution : type_of% @OMA.S_mo_50339.main := by
  exact ⟨part1, part2, part3⟩
