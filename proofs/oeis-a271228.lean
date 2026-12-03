import OMAStatements.S_oeis_a271228

/-
Proof for A271228 (Conjecture WL): for a prime p = 1 mod 3 the trace a = p - N(p) of
y^2 = x^3 + 17 satisfies a^2 = 4p - 3q^2 with q one of 2B, A - B, A + B.
Idea: with psi the quadratic and chi a cubic character, counting square roots and cube
roots gives a = -(w + conj w) where w = sum chi(y) psi(y + 17), a twisted Jacobi sum,
so w * conj w = p (Mathlib jacobiSum_mul_jacobiSum_inv) and w = s + t mu in Z[mu],
mu a primitive sixth root of unity. Hence a^2 + 3 t^2 = 4p, and uniqueness of the
representation p = x^2 + 3 y^2 pins t^2 to (2B)^2, (A - B)^2 or (A + B)^2.
-/

namespace A271228

open Finset
open scoped ComplexConjugate

lemma numSol_eq (p : ℕ) [NeZero p] :
    OMA.S_oeis_a271228.numSol p = (univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card := by
  unfold OMA.S_oeis_a271228.numSol
  apply Finset.card_bij (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
  · intro xy hxy
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_filter] at hxy
    have h := (ZMod.natCast_eq_natCast_iff' (xy.2 ^ 2) (xy.1 ^ 3 + 17) p).mpr hxy.2
    push_cast at h
    exact h
  · intro a ha b hb hab
    simp only [mem_filter, mem_product, mem_range] at ha hb
    simp only [Prod.mk.injEq] at hab
    have h1 := congrArg ZMod.val hab.1
    have h2 := congrArg ZMod.val hab.2
    rw [ZMod.val_cast_of_lt ha.1.1, ZMod.val_cast_of_lt hb.1.1] at h1
    rw [ZMod.val_cast_of_lt ha.1.2, ZMod.val_cast_of_lt hb.1.2] at h2
    exact Prod.ext h1 h2
  · intro b hb
    refine ⟨(b.1.val, b.2.val), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_range]
      refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact (mem_filter.mp hb).2
    · simp

noncomputable def phi (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

lemma phi_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    phi F a = (quadraticChar F a : ℂ) := rfl

section Chars

variable {p : ℕ} [Fact p.Prime]

lemma phi_ne_one (hp2 : p ≠ 2) : phi (ZMod p) ≠ 1 := by
  apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
  apply quadraticChar_ne_one
  rw [ZMod.ringChar_zmod_n]; exact hp2

lemma phi_sq : phi (ZMod p) ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, phi_apply, MulChar.one_apply x.isUnit]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

lemma cube_count (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = 3) (y : ZMod p) :
    ((univ.filter (fun x : ZMod p => x ^ 3 = y)).card : ℂ) = 1 + χ y + (χ ^ 2) y := by
  classical
  have h3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have h1 : χ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hχ; norm_num at hχ
  have h2 : χ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this; norm_num at this
  let r : ZMod p → ℕ := fun y => if y = 0 then 1 else if χ y = 1 then 3 else 0
  have hr : ∀ y, ((r y : ℕ) : ℂ) = 1 + χ y + (χ ^ 2) y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp only [r, if_true, MulChar.map_zero]
      norm_num
    · have hu : IsUnit y := isUnit_iff_ne_zero.mpr hy
      have hc3 : χ y ^ 3 = 1 := by
        rw [← MulChar.pow_apply' χ (by norm_num : 3 ≠ 0), h3, MulChar.one_apply hu]
      rw [MulChar.pow_apply' χ (by norm_num : 2 ≠ 0)]
      by_cases hc : χ y = 1
      · simp only [r, hy, hc, if_false, if_true]
        norm_num
      · simp only [r, hy, hc, if_false, Nat.cast_zero]
        have : (χ y - 1) * (1 + χ y + χ y ^ 2) = 0 := by linear_combination hc3
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hc
        · exact h.symm
  have hle : ∀ y ∈ (univ : Finset (ZMod p)),
      (univ.filter (fun x : ZMod p => x ^ 3 = y)).card ≤ r y := by
    intro y _
    by_cases hy : y = 0
    · simp only [r, hy, if_true]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [pow_eq_zero_iff (by norm_num)] at ha hb
      rw [ha, hb]
    · by_cases hc : χ y = 1
      · simp only [r, hy, hc, if_false, if_true]
        calc (univ.filter (fun x : ZMod p => x ^ 3 = y)).card
            ≤ (Polynomial.nthRoots 3 y).toFinset.card := by
              apply Finset.card_le_card
              intro x hx
              simp only [mem_filter, mem_univ, true_and] at hx
              rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
              exact hx
          _ ≤ Multiset.card (Polynomial.nthRoots 3 y) := Multiset.toFinset_card_le _
          _ ≤ 3 := Polynomial.card_nthRoots 3 y
      · simp only [r, hy, hc, if_false]
        apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        apply hc
        have hx0 : x ≠ 0 := by
          rintro rfl; apply hy; rw [← hx]; ring
        rw [← hx, map_pow, ← MulChar.pow_apply' χ (by norm_num : 3 ≠ 0), h3,
          MulChar.one_apply hx0.isUnit]
  have hsum1 : ∑ y : ZMod p, (univ.filter (fun x : ZMod p => x ^ 3 = y)).card = p := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (x ^ 3))]
    simp [ZMod.card]
  have hsum2 : ∑ y : ZMod p, r y = p := by
    have : ((∑ y : ZMod p, r y : ℕ) : ℂ) = p := by
      push_cast
      simp_rw [hr]
      rw [sum_add_distrib, sum_add_distrib, MulChar.sum_eq_zero_of_ne_one h1,
        MulChar.sum_eq_zero_of_ne_one h2]
      simp [ZMod.card]
    exact_mod_cast this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum1.trans hsum2.symm) y (mem_univ y)
  rw [heq, hr]

lemma cube_grouping (χ : MulChar (ZMod p) ℂ) (hχ : orderOf χ = 3) (f : ZMod p → ℂ) :
    ∑ x : ZMod p, f (x ^ 3) = ∑ y : ZMod p, (1 + χ y + (χ ^ 2) y) * f y := by
  classical
  calc
    _ = ∑ y : ZMod p, ∑ x ∈ univ.filter (fun x : ZMod p => x ^ 3 = y), f (x ^ 3) := by
      rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (x ^ 3))]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : ∑ x ∈ univ.filter (fun x : ZMod p => x ^ 3 = y), f (x ^ 3) =
          ∑ _x ∈ univ.filter (fun x : ZMod p => x ^ 3 = y), f y :=
        sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      rw [he, sum_const, nsmul_eq_mul, cube_count χ hχ y]

lemma count_eq (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card : ℂ) =
      p + ∑ x : ZMod p, phi (ZMod p) (x ^ 3 + 17) := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : ZMod p, (∑ y : ZMod p, if y ^ 2 = x ^ 3 + 17 then (1:ℂ) else 0) =
      1 + phi (ZMod p) (x ^ 3 + 17) := by
    intro x
    rw [Finset.sum_boole]
    have h := quadraticChar_card_sqrts hc (x ^ 3 + 17)
    rw [Set.toFinset_ofPred] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at h'
    rw [phi_apply, add_comm (1 : ℂ)]
    exact h'
  simp_rw [h1]
  rw [sum_add_distrib]
  simp [ZMod.card]

end Chars


lemma rep_unique (p : ℕ) (hp : p.Prime) (A B : ℕ) (hAB : p = A ^ 2 + 3 * B ^ 2) (x y : ℤ)
    (hxy : x ^ 2 + 3 * y ^ 2 = p) : y ^ 2 = (B : ℤ) ^ 2 ∧ x ^ 2 = (A : ℤ) ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hAB' : (p : ℤ) = (A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2 := by exact_mod_cast hAB
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have key : ((A : ℤ) * y - B * x) * ((A : ℤ) * y + B * x) = p * (y ^ 2 - B ^ 2) := by
    linear_combination (-(y : ℤ) ^ 2) * hAB' - (B : ℤ) ^ 2 * hxy
  have e1 : ((A : ℤ) * x + 3 * B * y) ^ 2 + 3 * ((A : ℤ) * y - B * x) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination ((A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2) * hxy - (p : ℤ) * hAB'
  have e2 : ((A : ℤ) * x - 3 * B * y) ^ 2 + 3 * ((A : ℤ) * y + B * x) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination ((A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2) * hxy - (p : ℤ) * hAB'
  have small : ∀ u v k : ℤ, u ^ 2 + 3 * ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 → k = 0 := by
    intro u v k h
    by_contra hk
    have hk1 : 1 ≤ k ^ 2 := by
      rcases lt_trichotomy k 0 with h' | h' | h'
      · nlinarith
      · exact absurd h' hk
      · nlinarith
    have hp2 : 0 < (p : ℤ) ^ 2 := by positivity
    nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_left hk1 hp2.le]
  have hz : ((A : ℤ) * y - B * x) * ((A : ℤ) * y + B * x) = 0 := by
    rcases hpZ.dvd_or_dvd ⟨y ^ 2 - B ^ 2, key⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : k = 0 := small _ 0 k (by rw [← hk]; exact e1)
      rw [hk, this]; ring
    · have : k = 0 := small _ 0 k (by rw [← hk]; exact e2)
      rw [hk, this]; ring
  have h0 : (p : ℤ) * (y ^ 2 - B ^ 2) = 0 := by rw [← key, hz]
  have hy : y ^ 2 = (B : ℤ) ^ 2 := by
    have := (mul_eq_zero.mp h0).resolve_left hpos.ne'
    linarith
  exact ⟨hy, by linarith⟩

lemma final (p : ℕ) (hp : p.Prime) (A B : ℕ) (hAB : p = A ^ 2 + 3 * B ^ 2) (a t : ℤ)
    (h : a ^ 2 + 3 * t ^ 2 = 4 * p) :
    ∃ q : ℤ, (q = 2 * (B : ℤ) ∨ q = (A : ℤ) - B ∨ q = (A : ℤ) + B) ∧
      a ^ 2 = 4 * (p : ℤ) - 3 * q ^ 2 := by
  have key : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p ∧ (t ^ 2 = 4 * y ^ 2 ∨ t ^ 2 = (x - y) ^ 2) := by
    rcases Int.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rcases Int.even_or_odd t with ⟨n, hn⟩ | ⟨n, hn⟩
    · refine ⟨m, n, ?_, Or.inl (by rw [hn]; ring)⟩
      have : 4 * (m ^ 2 + 3 * n ^ 2) = 4 * (p : ℤ) := by
        rw [hm, hn] at h; linear_combination h
      exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    · exfalso
      rw [hm, hn] at h
      have : (2 : ℤ) ∣ 1 := ⟨2 * p - 2 * m ^ 2 - 6 * n ^ 2 - 6 * n - 1, by linear_combination h⟩
      omega
    · exfalso
      rw [hm, hn] at h
      have : (2 : ℤ) ∣ 1 := ⟨2 * p - 2 * m ^ 2 - 2 * m - 6 * n ^ 2, by linear_combination h⟩
      omega
    · rcases Int.even_or_odd (m - n) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have ha : a = t + 4 * k := by omega
        refine ⟨k + t, k, ?_, Or.inr (by ring)⟩
        have : 4 * ((k + t) ^ 2 + 3 * k ^ 2) = 4 * (p : ℤ) := by
          rw [ha] at h; linear_combination h
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
      · have ha : a = 4 * (k + n + 1) - t := by omega
        refine ⟨(k + n + 1) - t, k + n + 1, ?_, Or.inr (by ring)⟩
        have : 4 * (((k + n + 1) - t) ^ 2 + 3 * (k + n + 1) ^ 2) = 4 * (p : ℤ) := by
          rw [ha] at h; linear_combination h
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
  obtain ⟨x, y, hxy, ht⟩ := key
  obtain ⟨hy, hx⟩ := rep_unique p hp A B hAB x y hxy
  rcases ht with ht | ht
  · exact ⟨2 * B, Or.inl rfl, by linear_combination h - 3 * ht - 12 * hy⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with rfl | rfl <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | rfl
    · exact ⟨A - B, Or.inr (Or.inl rfl), by linear_combination h - 3 * ht⟩
    · exact ⟨A + B, Or.inr (Or.inr rfl), by linear_combination h - 3 * ht⟩
    · exact ⟨A + B, Or.inr (Or.inr rfl), by linear_combination h - 3 * ht⟩
    · exact ⟨A - B, Or.inr (Or.inl rfl), by linear_combination h - 3 * ht⟩

lemma mu_val : Complex.exp (2 * ↑Real.pi * Complex.I / ↑(6 : ℕ)) = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  have : (2 * ↑Real.pi * Complex.I / ↑(6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp

lemma mu_sq : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [sq] <;> nlinarith

lemma adjoin_rep {μ : ℂ} (hμ2 : μ ^ 2 = μ - 1) :
    ∀ z ∈ Algebra.adjoin ℤ ({μ} : Set ℂ), ∃ s t : ℤ, z = s + t * μ := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by rw [hx]; push_cast; ring⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, t, rfl⟩ := hx
    obtain ⟨s', t', rfl⟩ := hy
    exact ⟨s + s', t + t', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, t, rfl⟩ := hx
    obtain ⟨s', t', rfl⟩ := hy
    exact ⟨s * s' - t * t', s * t' + t * s' + t * t', by
      push_cast; linear_combination ((t : ℂ) * (t' : ℂ)) * hμ2⟩

lemma int_conclude (N : ℤ) (p : ℕ) (w : ℂ) (s t : ℤ)
    (htr : ((p : ℂ) - (N : ℂ)) = -(w + conj w)) (hn : w * conj w = p)
    (hw : w = s + t * (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ)) :
    ((p : ℤ) - N) ^ 2 + 3 * t ^ 2 = 4 * p := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hre := congrArg Complex.re htr
  have hnre := congrArg Complex.re hn
  rw [hw] at hre hnre
  simp at hre hnre
  have e1 : ((p : ℝ) - (N : ℝ)) = -(2 * s + t) := by linarith
  have e2 : (p : ℝ) = s ^ 2 + s * t + t ^ 2 := by nlinarith
  have e1' : (p : ℤ) - N = -(2 * s + t) := by exact_mod_cast e1
  have e2' : (p : ℤ) = s ^ 2 + s * t + t ^ 2 := by exact_mod_cast e2
  rw [e1', e2']; ring

section Trace

variable {p : ℕ} [Fact p.Prime]

lemma trace_formula (hp3 : p % 3 = 1) :
    ∃ t : ℤ, ((p : ℤ) - ((univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + 17)).card : ℤ)) ^ 2 + 3 * t ^ 2 = 4 * p := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hpp : p.Prime := Fact.out
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd
    (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  have h3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have h1 : χ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hχ; norm_num at hχ
  have h2 : χ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this; norm_num at this
  have hψ1 : phi (ZMod p) ≠ 1 := phi_ne_one hp2
  have hψ2 : phi (ZMod p) ^ 2 = 1 := phi_sq
  have hψinv : (phi (ZMod p))⁻¹ = phi (ZMod p) := by
    symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_two]; exact hψ2
  have hχinv : χ⁻¹ = χ ^ 2 := by
    symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h3
  have hχψ : χ * phi (ZMod p) ≠ 1 := by
    intro h
    have : χ = (phi (ZMod p))⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [hψinv] at this
    apply h2; rw [this]; exact hψ2
  have h17 : (17 : ZMod p) ≠ 0 := by
    intro h
    have : ((17 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hpp (by norm_num : Nat.Prime 17)).mp this
    omega
  have hsub : ∀ η φ : MulChar (ZMod p) ℂ,
      ∑ y : ZMod p, η y * φ (y + 17) = η (-17) * φ 17 * jacobiSum η φ := by
    intro η φ
    rw [jacobiSum, mul_sum]
    have e := Fintype.sum_equiv (Equiv.mulLeft₀ (-17 : ZMod p) (neg_ne_zero.mpr h17))
      (fun t => η (-17 * t) * φ (-17 * t + 17)) (fun y => η y * φ (y + 17)) (fun t => rfl)
    rw [← e]
    apply sum_congr rfl
    intro t _
    rw [show (-17 * t + 17 : ZMod p) = 17 * (1 - t) by ring, map_mul, map_mul]
    ring
  have hunit : ∀ (η : MulChar (ZMod p) ℂ) (a : ZMod p), a ≠ 0 → η a * η⁻¹ a = 1 := by
    intro η a ha
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ∑ y : ZMod p, χ y * phi (ZMod p) (y + 17) := ⟨_, rfl⟩
  have hconj : conj w = ∑ y : ZMod p, χ⁻¹ y * (phi (ZMod p))⁻¹ (y + 17) := by
    rw [hw, map_sum]
    apply sum_congr rfl
    intro y _
    rw [map_mul]
    exact congrArg₂ (· * ·) (χ.star_apply' _) ((phi (ZMod p)).star_apply' _)
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hpp.ne_zero.symm
  have hnorm : w * conj w = p := by
    rw [hconj, hw, hsub χ (phi (ZMod p)), hsub χ⁻¹ (phi (ZMod p))⁻¹]
    have hJ := jacobiSum_mul_jacobiSum_inv (F' := ℂ) hc h1 hψ1 hχψ
    rw [ZMod.card] at hJ
    have e1 := hunit χ (-17) (neg_ne_zero.mpr h17)
    have e2 := hunit (phi (ZMod p)) 17 h17
    calc _ = (χ (-17) * χ⁻¹ (-17)) * (phi (ZMod p) 17 * (phi (ZMod p))⁻¹ 17) *
          (jacobiSum χ (phi (ZMod p)) * jacobiSum χ⁻¹ (phi (ZMod p))⁻¹) := by ring
      _ = p := by rw [e1, e2, hJ]; ring
  have hsum : ∑ x : ZMod p, phi (ZMod p) (x ^ 3 + 17) = w + conj w := by
    have hg := cube_grouping χ hχ (fun y => phi (ZMod p) (y + 17))
    rw [hg, hconj, hχinv, hψinv, hw]
    simp only [add_mul, one_mul, sum_add_distrib]
    have e := Fintype.sum_equiv (Equiv.addRight (17 : ZMod p))
      (fun y => phi (ZMod p) (y + 17)) (fun y => phi (ZMod p) y) (fun y => rfl)
    rw [e, MulChar.sum_eq_zero_of_ne_one hψ1, zero_add]
  have htr : ((p : ℂ) - ((((univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + 17)).card : ℕ) : ℤ) : ℂ)) = -(w + conj w) := by
    rw [Int.cast_natCast, count_eq hp2, hsum]; ring
  have hμ := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  rw [mu_val] at hμ
  have hχ6 : χ ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
  have hψ6 : phi (ZMod p) ^ 6 = 1 := by
    rw [show 6 = 2 * 3 by rfl, pow_mul, hψ2, one_pow]
  have hmem : w ∈ Algebra.adjoin ℤ ({(⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ)} : Set ℂ) := by
    rw [hw]
    apply Subalgebra.sum_mem
    intro y _
    exact Subalgebra.mul_mem _ (MulChar.apply_mem_algebraAdjoin_of_pow_eq_one hχ6 hμ y)
      (MulChar.apply_mem_algebraAdjoin_of_pow_eq_one hψ6 hμ _)
  obtain ⟨s, t, hst⟩ := adjoin_rep mu_sq w hmem
  exact ⟨t, int_conclude _ p w s t htr hnorm hst⟩

end Trace

theorem solution_aux : ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ A B : ℕ, p = A ^ 2 + 3 * B ^ 2 →
      ∃ q : ℤ, (q = 2 * (B : ℤ) ∨ q = (A : ℤ) - B ∨ q = (A : ℤ) + B) ∧
        ((p : ℤ) - (OMA.S_oeis_a271228.numSol p : ℤ)) ^ 2 = 4 * (p : ℤ) - 3 * q ^ 2 := by
  intro p hp hp3 A B hAB
  have := Fact.mk hp
  obtain ⟨t, ht⟩ := trace_formula (p := p) hp3
  rw [← numSol_eq] at ht
  exact final p hp A B hAB _ t ht

end A271228

theorem OMA.solution : type_of% @OMA.S_oeis_a271228.main := A271228.solution_aux
